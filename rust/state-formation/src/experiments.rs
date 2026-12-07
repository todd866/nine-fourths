use serde::Serialize;

use crate::{Equilibrium, Model, Parameters, Stability, State};

const GRID: [f64; 22] = [
    0.0,
    1.0,
    1.2,
    1.25,
    1.3,
    1.4,
    1.45,
    1.5,
    1.55,
    1.6,
    1.64,
    1.66,
    5.0 / 3.0,
    1.668,
    1.67,
    1.7,
    1.75,
    1.8,
    2.0,
    2.5,
    3.0,
    4.0,
];
const SHORT_TIME: f64 = 2.0;
const PEAK_WINDOW: f64 = 256.0;
const DEPLETION_THRESHOLD: f64 = 2.0;

/// A measured cycle after the transient has decayed.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Cycle {
    /// Time between consecutive upward crossings of equilibrium complexity.
    pub period: f64,
    /// Peak-to-trough differences for the three stocks.
    pub amplitude: State,
    /// Minimum of each stock over one complete cycle.
    pub minimum: State,
    /// Maximum of each stock over one complete cycle.
    pub maximum: State,
}

/// Deterministic measures for one tightness.
#[derive(Debug, Serialize)]
pub struct SweepRow {
    /// Tightness of the legible layer.
    pub tightness: f64,
    /// Equilibrium and its stability, even when trajectories cycle.
    pub equilibrium: Equilibrium,
    /// Monument stock at the common short-run observation time.
    pub short_monument: f64,
    /// Highest monument stock on the common finite observation window.
    pub peak_monument: f64,
    /// Time-averaged monument stock at equilibrium or over a mature cycle.
    pub long_run_monument: f64,
    /// Time-averaged total draw at equilibrium or over a mature cycle.
    pub long_run_draw: f64,
    /// First downward crossing of the complexity threshold in the observation window.
    pub depletion_time: Option<f64>,
    /// Mature cycle measures when the coexistence equilibrium is unstable.
    pub cycle: Option<Cycle>,
}

/// Deterministic sweep with timings and model parameters.
#[derive(Debug, Serialize)]
pub struct Sweep {
    /// Fixed model parameters.
    pub parameters: Parameters,
    /// Common initial condition.
    pub initial: State,
    /// Integration step.
    pub dt: f64,
    /// Time at which the short-run monument stock is observed.
    pub short_time: f64,
    /// End time of the finite observation window.
    pub peak_window: f64,
    /// Complexity level used for the depletion check.
    pub depletion_threshold: f64,
    /// Tightness at which the extracting population can invade.
    pub invasion_threshold: f64,
    /// Closed-form Hopf tightness.
    pub hopf_closed: f64,
    /// Hopf tightness located from the Jacobian trace.
    pub hopf_numeric: f64,
    /// One result for each tightness in the sweep.
    pub rows: Vec<SweepRow>,
}

/// Run the deterministic grid with RK4 step size 0.02 divided by the refinement factor.
///
/// The refinement factor must be between one and eight.
pub fn run_sweep(refinement: u32) -> Result<Sweep, &'static str> {
    if !(1..=8).contains(&refinement) {
        return Err("sweep refinement must be between 1 and 8");
    }
    let dt = 0.02 / f64::from(refinement);
    let rows = GRID
        .into_iter()
        .map(|tightness| sweep_row(tightness, dt))
        .collect::<Result<_, _>>()?;
    Ok(Sweep {
        parameters: Model::PARAMETERS,
        initial: Model::INITIAL,
        dt,
        short_time: SHORT_TIME,
        peak_window: PEAK_WINDOW,
        depletion_threshold: DEPLETION_THRESHOLD,
        invasion_threshold: Model::invasion_threshold(),
        hopf_closed: Model::closed_form_hopf(),
        hopf_numeric: Model::numerical_hopf(),
        rows,
    })
}

fn sweep_row(tightness: f64, dt: f64) -> Result<SweepRow, &'static str> {
    let model = Model::new(tightness)?;
    let equilibrium = model.equilibrium();
    let mut state = Model::INITIAL;
    let mut short_monument = state.m;
    let mut peak_monument = state.m;
    let mut depletion_time = None;
    for index in 1..=(PEAK_WINDOW / dt).round() as u32 {
        let next = model.step(state, dt)?;
        if index == (SHORT_TIME / dt).round() as u32 {
            short_monument = next.m;
        }
        peak_monument = peak_monument.max(next.m);
        if depletion_time.is_none()
            && state.c > DEPLETION_THRESHOLD
            && next.c <= DEPLETION_THRESHOLD
        {
            let fraction = (state.c - DEPLETION_THRESHOLD) / (state.c - next.c);
            depletion_time = Some((f64::from(index - 1) + fraction) * dt);
        }
        state = next;
    }
    let (cycle, long_run_draw, long_run_monument) = if equilibrium.stability == Stability::Unstable
    {
        let (cycle, draw, monument) = measure_cycle(model, equilibrium, state, dt)?;
        (Some(cycle), draw, monument)
    } else {
        (None, model.draw(equilibrium.state), equilibrium.state.m)
    };
    Ok(SweepRow {
        tightness,
        equilibrium,
        short_monument,
        peak_monument,
        long_run_monument,
        long_run_draw,
        depletion_time,
        cycle,
    })
}

#[derive(Clone, Copy)]
struct Point {
    time: f64,
    state: State,
}

fn measure_cycle(
    model: Model,
    equilibrium: Equilibrium,
    mut state: State,
    dt: f64,
) -> Result<(Cycle, f64, f64), &'static str> {
    let growth_rate = equilibrium.eigenvalues[0].re;
    let burn = (24.0 / growth_rate).max(1024.0);
    for _ in 0..(burn / dt).ceil() as u32 {
        state = model.step(state, dt)?;
    }

    let mut previous = Point { time: 0.0, state };
    let mut points = Vec::new();
    let mut measurements = Vec::new();
    let section = equilibrium.state.c;
    for index in 1..=(2048.0 / dt).ceil() as u32 {
        let next = Point {
            time: f64::from(index) * dt,
            state: model.step(previous.state, dt)?,
        };
        if previous.state.c < section && next.state.c >= section {
            let weight = (section - previous.state.c) / (next.state.c - previous.state.c);
            let crossing = Point {
                time: previous.time + weight * dt,
                state: State {
                    c: section,
                    e: previous.state.e + weight * (next.state.e - previous.state.e),
                    m: previous.state.m + weight * (next.state.m - previous.state.m),
                },
            };
            if !points.is_empty() {
                points.push(crossing);
                let (cycle, draw, monument) = summarize_cycle(model, &points);
                measurements.push((cycle, draw, monument, crossing.state));
                if measurements.len() == 4 {
                    for (earlier, _, _, earlier_crossing) in &measurements[..3] {
                        let difference = [
                            (earlier.period / cycle.period - 1.0).abs(),
                            ((earlier_crossing.e - crossing.state.e) / cycle.amplitude.e).abs(),
                            ((earlier_crossing.m - crossing.state.m) / cycle.amplitude.m).abs(),
                        ];
                        if !difference.into_iter().all(|value| value <= 1e-4) {
                            return Err("cycle period or section point failed to converge");
                        }
                    }
                    return Ok((cycle, draw, monument));
                }
                points.clear();
            }
            points.push(crossing);
        }
        if !points.is_empty() {
            points.push(next);
        }
        previous = next;
    }
    Err("could not observe four complete cycles")
}

fn summarize_cycle(model: Model, points: &[Point]) -> (Cycle, f64, f64) {
    // The caller supplies a complete interval with a section crossing at each end.
    let first = points[0];
    let last = points[points.len() - 1];
    let period = last.time - first.time;
    let mut minimum = first.state;
    let mut maximum = first.state;
    let mut draw_integral = 0.0;
    let mut monument_integral = 0.0;
    for window in points.windows(2) {
        let (previous, next) = (window[0], window[1]);
        let duration = next.time - previous.time;
        draw_integral += duration * (model.draw(previous.state) + model.draw(next.state)) / 2.0;
        monument_integral += duration * (previous.state.m + next.state.m) / 2.0;
        minimum.c = minimum.c.min(next.state.c);
        minimum.e = minimum.e.min(next.state.e);
        minimum.m = minimum.m.min(next.state.m);
        maximum.c = maximum.c.max(next.state.c);
        maximum.e = maximum.e.max(next.state.e);
        maximum.m = maximum.m.max(next.state.m);
    }
    let cycle = Cycle {
        period,
        amplitude: maximum.add_scaled(minimum, -1.0),
        minimum,
        maximum,
    };
    (cycle, draw_integral / period, monument_integral / period)
}
