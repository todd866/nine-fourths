use serde::Serialize;

use crate::{Equilibrium, Model, Stability};

const GRID: [f64; 12] = [
    1.45, 1.5, 1.52, 1.54, 1.56, 1.58, 1.6, 1.62, 1.64, 1.65, 1.66, 1.665,
];
const INTERVAL: f64 = 1.0;
const SAMPLES: usize = 512;
const REPLICATES: usize = 1024;
const KICK: f64 = 1e-4;
const TARGET_POWER: f64 = 0.8;

/// Fractions of records exceeding the baseline thresholds.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Detection {
    /// Sample lag-1 autocorrelation exceeds the baseline cutoff.
    pub autocorrelation: f64,
    /// Sample variance exceeds the baseline cutoff.
    pub variance: f64,
    /// Both statistics exceed their cutoffs on the same record.
    pub both: f64,
}

/// Warning measures at one stable focus.
#[derive(Debug, Serialize)]
pub struct WarningRow {
    /// Tightness of the legible layer.
    pub tightness: f64,
    /// Distance in tightness from the Hopf point.
    pub distance_to_hopf: f64,
    /// Linear e-fold return time of the complex mode.
    pub linear_return_time: f64,
    /// Measured e-fold return time after a single kick to complexity in the nonlinear model.
    pub measured_return_time: f64,
    /// Stationary lag-1 autocorrelation of complexity under the sampled kicks.
    pub autocorrelation: f64,
    /// Stationary variance of complexity under the sampled kicks.
    pub variance: f64,
    /// Empirical detection rates in finite records.
    pub detection: Detection,
}

/// Sampled perturbation protocol, calibration, and warning curves.
#[derive(Debug, Serialize)]
pub struct Warnings {
    /// SplitMix64 seed.
    pub seed: u64,
    /// Time between observations and between kicks.
    pub sample_interval: f64,
    /// Samples in each record.
    pub samples: usize,
    /// Records per tightness, plus a separate baseline calibration ensemble of this size.
    pub replicates: usize,
    /// Magnitude of each independent signed complexity kick.
    pub kick: f64,
    /// Reference tightness used to calibrate both cutoffs.
    pub baseline: f64,
    /// Empirical 95th percentile of the baseline sample autocorrelation.
    pub autocorrelation_cutoff: f64,
    /// Empirical 95th percentile of the baseline sample variance.
    pub variance_cutoff: f64,
    /// Minimum joint detection rate defining a detectable difference.
    pub target_power: f64,
    /// Earliest tested tightness at or above the baseline meeting the target power.
    pub first_detectable: Option<f64>,
    /// Distance from the first detectable grid point to the Hopf tightness.
    pub detectable_distance_to_hopf: Option<f64>,
    /// Measures at each tested tightness, including an independent baseline evaluation.
    pub rows: Vec<WarningRow>,
}

#[derive(Clone, Copy)]
struct Focus {
    alpha: f64,
    omega: f64,
    jacobian: [[f64; 2]; 2],
}

impl Focus {
    fn new(model: Model, equilibrium: Equilibrium) -> Result<Self, &'static str> {
        let lambda = equilibrium.eigenvalues[0];
        if equilibrium.stability != Stability::Stable || lambda.im <= 0.0 {
            return Err("the warning protocol requires a stable focus");
        }
        Ok(Self {
            alpha: lambda.re,
            omega: lambda.im,
            jacobian: model.planar_jacobian(equilibrium.state),
        })
    }

    fn return_time(self) -> f64 {
        -self.alpha.recip()
    }

    fn propagator(self) -> [[f64; 2]; 2] {
        // exp(J t) = exp(alpha t) [I cos(omega t) + (J - alpha I) sin(omega t)/omega].
        let decay = (self.alpha * INTERVAL).exp();
        let (sin, cos) = (self.omega * INTERVAL).sin_cos();
        let [[a, b], [c, d]] = self.jacobian;
        let factor = decay * sin / self.omega;
        [
            [decay * cos + factor * (a - self.alpha), factor * b],
            [factor * c, decay * cos + factor * (d - self.alpha)],
        ]
    }

    fn measured_return(self, model: Model, equilibrium: Equilibrium) -> Result<f64, &'static str> {
        let [[a, b], _] = self.jacobian;
        let base = equilibrium.state;
        let envelope = |c: f64, e: f64| c.hypot(((a - self.alpha) * c + b * e) / self.omega);
        let mut state = base;
        state.c += KICK;
        let mut amplitude = envelope(state.c - base.c, 0.0);
        let target = amplitude * (-1.0_f64).exp();
        let dt = 0.05;
        for step in 0..(2.0 * self.return_time() / dt).ceil() as u32 {
            state = model.step(state, dt)?;
            let next = envelope(state.c - base.c, state.e - base.e);
            if next <= target {
                let fraction = (amplitude - target) / (amplitude - next);
                return Ok((f64::from(step) + fraction) * dt);
            }
            amplitude = next;
        }
        Err("complexity did not return to the e-fold envelope in two linear return times")
    }
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn kick(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut bits = self.0;
        bits = (bits ^ (bits >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        bits = (bits ^ (bits >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        if (bits ^ (bits >> 31)) >> 63 == 0 {
            KICK
        } else {
            -KICK
        }
    }
}

fn advance([[a, b], [c, d]]: [[f64; 2]; 2], [x, y]: [f64; 2]) -> [f64; 2] {
    [a * x + b * y, c * x + d * y]
}

fn stationary_statistics(matrix: [[f64; 2]; 2], terms: usize) -> (f64, f64) {
    let mut impulse = [KICK, 0.0];
    let mut variance = 0.0;
    let mut covariance = 0.0;
    for _ in 0..terms {
        let next = advance(matrix, impulse);
        variance += impulse[0] * impulse[0];
        covariance += next[0] * impulse[0];
        impulse = next;
    }
    (covariance / variance, variance)
}

fn record(matrix: [[f64; 2]; 2], burn: usize, rng: &mut SplitMix64) -> (f64, f64) {
    let mut state = [0.0; 2];
    for _ in 0..burn {
        state = advance(matrix, state);
        state[0] += rng.kick();
    }
    let mut first = 0.0;
    let mut previous = 0.0;
    let mut sum = 0.0;
    let mut squares = 0.0;
    let mut products = 0.0;
    for index in 0..SAMPLES {
        state = advance(matrix, state);
        state[0] += rng.kick();
        let value = state[0];
        if index == 0 {
            first = value;
        }
        sum += value;
        squares += value * value;
        products += previous * value;
        previous = value;
    }
    let pairs = (SAMPLES - 1) as f64;
    let (left, right) = (sum - previous, sum - first);
    let left_ss = squares - previous.powi(2) - left.powi(2) / pairs;
    let right_ss = squares - first.powi(2) - right.powi(2) / pairs;
    let correlation = (products - left * right / pairs) / (left_ss * right_ss).sqrt();
    let variance = (squares - sum.powi(2) / SAMPLES as f64) / pairs;
    (correlation, variance)
}

fn ensemble(focus: Focus, rng: &mut SplitMix64) -> Vec<(f64, f64)> {
    let matrix = focus.propagator();
    let burn = (20.0 * focus.return_time() / INTERVAL).ceil() as usize;
    (0..REPLICATES).map(|_| record(matrix, burn, rng)).collect()
}

/// Run the seeded warning experiment around stable coexistence equilibria.
///
/// The nonlinear model measures the return from one kick. Stationary statistics
/// and detection power use the sampled linearization with independent signed kicks.
pub fn run_warnings(seed: u64) -> Result<Warnings, &'static str> {
    let baseline = GRID[1];
    let mut rng = SplitMix64(seed);
    let base_model = Model::new(baseline)?;
    let calibration = ensemble(Focus::new(base_model, base_model.equilibrium())?, &mut rng);
    let (mut correlations, mut variances): (Vec<_>, Vec<_>) = calibration.into_iter().unzip();
    correlations.sort_by(f64::total_cmp);
    variances.sort_by(f64::total_cmp);
    let rank = (0.95 * REPLICATES as f64).ceil() as usize - 1;
    let autocorrelation_cutoff = correlations[rank];
    let variance_cutoff = variances[rank];

    let hopf = Model::closed_form_hopf();
    let mut rows = Vec::with_capacity(GRID.len());
    for tightness in GRID {
        let model = Model::new(tightness)?;
        let equilibrium = model.equilibrium();
        let focus = Focus::new(model, equilibrium)?;
        let terms = (24.0 * focus.return_time() / INTERVAL).ceil() as usize;
        let (autocorrelation, variance) = stationary_statistics(focus.propagator(), terms);
        let mut count = [0; 3];
        for (correlation, variation) in ensemble(focus, &mut rng) {
            let high_correlation = correlation > autocorrelation_cutoff;
            let high_variation = variation > variance_cutoff;
            count[0] += u32::from(high_correlation);
            count[1] += u32::from(high_variation);
            count[2] += u32::from(high_correlation && high_variation);
        }
        let [correlation_rate, variance_rate, joint_rate] =
            count.map(|value| f64::from(value) / REPLICATES as f64);
        rows.push(WarningRow {
            tightness,
            distance_to_hopf: hopf - tightness,
            linear_return_time: focus.return_time(),
            measured_return_time: focus.measured_return(model, equilibrium)?,
            autocorrelation,
            variance,
            detection: Detection {
                autocorrelation: correlation_rate,
                variance: variance_rate,
                both: joint_rate,
            },
        });
    }
    let first_detectable = rows
        .iter()
        .find(|row| row.tightness >= baseline && row.detection.both >= TARGET_POWER)
        .map(|row| row.tightness);
    Ok(Warnings {
        seed,
        sample_interval: INTERVAL,
        samples: SAMPLES,
        replicates: REPLICATES,
        kick: KICK,
        baseline,
        autocorrelation_cutoff,
        variance_cutoff,
        target_power: TARGET_POWER,
        first_detectable,
        detectable_distance_to_hopf: first_detectable.map(|tightness| hopf - tightness),
        rows,
    })
}
