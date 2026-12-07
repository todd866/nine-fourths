use std::mem;

use serde::Serialize;

use crate::{
    Error, Game, Ladder, Learning,
    ladder::{History, LadderCollector, counts, mode},
    model::{Kernel, center},
    rng::Rng,
};

const FIXED_WINDOW: usize = 256;
const LOGIT_TOLERANCE: f64 = 1e-7;
const MIN_CYCLE_SPAN: f64 = 1e-5;
const EXPANSION_THRESHOLD: f64 = 5e-4;

/// A finite observation of the learning dynamics.
#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Regime {
    /// The final logit window is stationary within tolerance.
    FixedPoint,
    /// A nonconstant orbit repeats at an integer period in the final window.
    LimitCycle,
    /// Both measurement halves show positive finite-time expansion above tolerance.
    Chaos,
    /// The trajectory did not meet any of the finite-window criteria.
    Unresolved,
}

/// The largest Lyapunov estimate in natural logarithms per update.
#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Exponent {
    /// A finite mean of logarithmic tangent stretching.
    Finite {
        /// Mean over the observation window.
        mean: f64,
        /// Means over the two consecutive halves of that window.
        halves: [f64; 2],
    },
    /// The tangent product annihilated the initialized direction exactly.
    Collapsed,
}

/// Held-out next-action scores for one player.
#[derive(Debug, Serialize)]
pub struct Prediction {
    /// Number of scored targets in the chronological test partition.
    pub test_count: usize,
    /// Fraction predicted correctly from that player's preceding actions.
    pub accuracy: f64,
    /// Fraction predicted correctly by the most frequent training action.
    pub base_rate: f64,
    /// Accuracy minus base rate on the same test targets.
    pub gain: f64,
    /// Fraction of test targets whose context appeared at least once in training.
    pub context_coverage: f64,
    /// Mean largest action probability at the test times, given the full policy.
    pub policy_oracle: f64,
}

/// Settings for one trajectory and action-prediction experiment.
#[derive(Clone, Copy, Serialize)]
pub struct Run {
    /// Seed for initial mixed strategies.
    pub initial_seed: u64,
    /// Seed for the initial tangent and observational action draws.
    pub measurement_seed: u64,
    /// Pre-observation steps for the orbit and tangent to settle.
    pub burn: usize,
    /// Steps for the Lyapunov estimate and the action sequence.
    pub samples: usize,
    /// Maximum integer period tested for recurrence.
    pub max_period: usize,
    /// Number of preceding actions in a predictor context.
    pub history: usize,
}

/// Measurements for one game and one starting point.
#[derive(Debug, Serialize)]
pub struct Observation {
    /// Finite-time trajectory classification.
    pub regime: Regime,
    /// Period in steps for an observed limit cycle.
    pub period: Option<usize>,
    /// Approximate period from repeated section crossings for a near-neutral
    /// unresolved orbit, where the return time need not be an integer.
    pub oscillation_period: Option<f64>,
    /// Largest Lyapunov estimate after burn-in.
    pub lyapunov: Exponent,
    /// Maximum logit distance from the endpoint in the final 257 states.
    pub tail_span: f64,
    /// Prediction scores for Alice and Bob in that order.
    pub prediction: [Prediction; 2],
    /// Final mixed strategies, Alice followed by Bob.
    pub final_probabilities: Vec<f64>,
}

/// Advance the batch map and measure tangent growth, recurrence and predictability.
///
/// Action draws observe the two policies without feeding back into the map.
/// A mixed strategy starts from normalized independent exponential weights
/// when intensity is positive. At zero intensity both policies are uniform.
///
/// # Errors
///
/// Returns an error for an invalid observation window or an overflow or
/// non-finite computation.
pub fn observe(game: &Game, learning: Learning, run: Run) -> Result<Observation, Error> {
    let (observation, _) = measure(game, learning, run, None)?;
    Ok(observation)
}

/// Observe the batch map and score the full resolution ladder on the same actions.
///
/// The random projection is fixed for a given action count and player across runs.
/// The result contains Alice's ladder followed by Bob's.
///
/// # Errors
/// Returns an error for an invalid observation window or a failed computation.
pub fn observe_ladder(
    game: &Game,
    learning: Learning,
    run: Run,
) -> Result<(Observation, [Ladder; 2]), Error> {
    let collectors = [
        LadderCollector::new(game.n, 20261207, 0x0592_e277_ef9d_56b0)?,
        LadderCollector::new(game.n, 20261207, 0xff72_db04_f221_36ce)?,
    ];
    let (observation, ladders) = measure(game, learning, run, Some(collectors))?;
    Ok((observation, ladders.ok_or(Error("missing ladder scores"))?))
}

fn measure(
    game: &Game,
    learning: Learning,
    run: Run,
    mut collectors: Option<[LadderCollector; 2]>,
) -> Result<(Observation, Option<[Ladder; 2]>), Error> {
    let split = run.samples / 2;
    if run.samples < FIXED_WINDOW || run.history == 0 || run.history >= split {
        return Err(Error(
            "samples must be at least 256 and 0 < history < samples/2",
        ));
    }
    if run.max_period < 2 || run.max_period > run.samples / 3 {
        return Err(Error("max-period must be at least 2 and at most samples/3"));
    }
    let steps = run
        .burn
        .checked_add(run.samples)
        .ok_or(Error("step count overflow"))?;
    let n = game.n;
    let mut kernel = Kernel::new(game, learning);
    let mut starting = Rng::new(run.initial_seed, 0x3679_df90_5dda_f381);
    let mut logits = vec![0.0; 2 * n];
    if learning.beta > 0.0 {
        for entry in &mut logits {
            *entry = (-(-starting.uniform()).ln_1p())
                .max(f64::EPSILON / 2.0)
                .ln();
        }
        center(&mut logits, n);
    }
    let mut direction = Rng::new(run.measurement_seed, 0xb753_672a_9f35_48b9);
    let mut tangent: Vec<_> = (0..2 * n).map(|_| direction.uniform() - 0.5).collect();
    center(&mut tangent, n);
    if normalize(&mut tangent).is_none() {
        return Err(Error("initial tangent is zero after centering"));
    }

    let mut samplers = [
        Rng::new(run.measurement_seed, 0x94f0_3a63_2bea_0517),
        Rng::new(run.measurement_seed, 0x38a5_555e_5371_50c7),
    ];
    let mut actions = [
        Vec::with_capacity(run.samples),
        Vec::with_capacity(run.samples),
    ];
    let mut oracle_hits = [0.0; 2];
    let mut growth = [0.0; 2];
    let mut collapsed = false;
    let tail_steps = FIXED_WINDOW.max(3 * run.max_period);
    let mut tail = Vec::new();
    for t in 0..steps {
        if t >= steps - tail_steps {
            tail.extend_from_slice(&logits);
        }
        kernel.advance(&logits, (!collapsed).then_some(tangent.as_slice()))?;
        mem::swap(&mut logits, &mut kernel.next);
        if !collapsed {
            mem::swap(&mut tangent, &mut kernel.next_tangent);
            if let Some(log_norm) = normalize(&mut tangent) {
                if t >= run.burn {
                    growth[usize::from(t - run.burn >= split)] += log_norm;
                }
            } else {
                collapsed = true;
            }
        }
        if t >= run.burn {
            for (player, policy) in kernel.probabilities.chunks_exact(n).enumerate() {
                let actual = sample(policy, samplers[player].uniform());
                actions[player].push(actual);
                if t - run.burn >= split {
                    oracle_hits[player] += policy.iter().copied().fold(0.0, f64::max);
                    if let Some(collectors) = &mut collectors {
                        // After the swap, kernel.next retains the logits that produced policy.
                        let before = &kernel.next[player * n..(player + 1) * n];
                        collectors[player].record(before, policy, actual);
                    }
                }
            }
        }
    }
    tail.extend_from_slice(&logits);
    let halves = [
        growth[0] / split as f64,
        growth[1] / (run.samples - split) as f64,
    ];
    let lyapunov = if collapsed {
        Exponent::Collapsed
    } else {
        Exponent::Finite {
            mean: growth.iter().sum::<f64>() / run.samples as f64,
            halves,
        }
    };
    let (regime, period, tail_span) =
        classify(&tail, 2 * n, run.max_period, (!collapsed).then_some(halves));
    if !tail_span.is_finite() {
        return Err(Error("trajectory distance overflow"));
    }
    let oscillation_period = if regime == Regime::Unresolved
        && !collapsed
        && halves.iter().all(|rate| rate.abs() <= EXPANSION_THRESHOLD)
    {
        oscillation_period(&tail, 2 * n)
    } else {
        None
    };
    kernel.advance(&logits, None)?;
    let observation = Observation {
        regime,
        period,
        oscillation_period,
        lyapunov,
        tail_span,
        prediction: std::array::from_fn(|player| {
            predict(&actions[player], run.history, oracle_hits[player])
        }),
        final_probabilities: kernel.probabilities,
    };
    let ladders = collectors.map(|[alice, bob]| {
        [
            alice.finish(&actions[0], &actions[1]),
            bob.finish(&actions[1], &actions[0]),
        ]
    });
    Ok((observation, ladders))
}

fn normalize(values: &mut [f64]) -> Option<f64> {
    let scale = values.iter().map(|v| v.abs()).fold(0.0, f64::max);
    if scale == 0.0 {
        return None;
    }
    let norm = values
        .iter()
        .map(|v| (v / scale).powi(2))
        .sum::<f64>()
        .sqrt();
    for value in values {
        *value = (*value / scale) / norm;
    }
    Some(scale.ln() + norm.ln())
}

fn distance(first: &[f64], second: &[f64]) -> f64 {
    first
        .iter()
        .zip(second)
        .map(|(a, b)| (a - b).abs())
        .fold(0.0, f64::max)
}

fn classify(
    tail: &[f64],
    width: usize,
    max_period: usize,
    halves: Option<[f64; 2]>,
) -> (Regime, Option<usize>, f64) {
    let states = tail.chunks_exact(width);
    let end = states.len() - 1;
    let last = &tail[end * width..];
    let span = states
        .clone()
        .rev()
        .take(FIXED_WINDOW + 1)
        .map(|state| distance(state, last))
        .fold(0.0, f64::max);
    if halves.is_none_or(|[_, late]| late <= EXPANSION_THRESHOLD) {
        if span <= LOGIT_TOLERANCE {
            return (Regime::FixedPoint, None, span);
        }
        for lag in 2..=max_period {
            let block = lag * width;
            let final_three = &tail[tail.len() - 3 * block..];
            if distance(last, &tail[(end - lag) * width..(end - lag + 1) * width])
                <= LOGIT_TOLERANCE
                && distance(&final_three[..2 * block], &final_three[block..]) <= LOGIT_TOLERANCE
                && final_three[2 * block..]
                    .chunks_exact(width)
                    .any(|state| distance(state, last) >= MIN_CYCLE_SPAN)
            {
                return (Regime::LimitCycle, Some(lag), span);
            }
        }
    }
    if halves.is_some_and(|pair| pair.iter().all(|&rate| rate > EXPANSION_THRESHOLD)) {
        (Regime::Chaos, None, span)
    } else {
        (Regime::Unresolved, None, span)
    }
}

fn oscillation_period(tail: &[f64], width: usize) -> Option<f64> {
    const RETURN_TOLERANCE: f64 = 1e-3;
    let mut extrema = vec![(f64::INFINITY, f64::NEG_INFINITY); width];
    for state in tail.chunks_exact(width) {
        for ((min, max), &value) in extrema.iter_mut().zip(state) {
            *min = min.min(value);
            *max = max.max(value);
        }
    }
    let (axis, &(min, max)) = extrema
        .iter()
        .enumerate()
        .max_by(|(_, a), (_, b)| (a.1 - a.0).total_cmp(&(b.1 - b.0)))?;
    let amplitude = max - min;
    if amplitude < MIN_CYCLE_SPAN || !amplitude.is_finite() {
        return None;
    }
    let section = min + amplitude / 2.0;
    let mut crossings = Vec::with_capacity(5);
    for (t, pair) in tail.windows(2 * width).step_by(width).enumerate().rev() {
        let (before, after) = pair.split_at(width);
        if before[axis] < section && after[axis] >= section {
            let phase = (section - before[axis]) / (after[axis] - before[axis]);
            let point: Vec<_> = before
                .iter()
                .zip(after)
                .map(|(&a, &b)| (1.0 - phase) * a + phase * b)
                .collect();
            crossings.push((t as f64 + phase, point));
            if crossings.len() == 5 {
                break;
            }
        }
    }
    let [last, _, _, _, first] = crossings.as_slice() else {
        return None;
    };
    let period = (last.0 - first.0) / 4.0;
    let stable = crossings
        .windows(2)
        .all(|pair| ((pair[0].0 - pair[1].0) / period - 1.0).abs() <= RETURN_TOLERANCE)
        && crossings
            .iter()
            .all(|crossing| distance(&crossing.1, &last.1) <= RETURN_TOLERANCE * amplitude);
    stable.then_some(period)
}

pub(crate) fn sample(policy: &[f64], uniform: f64) -> usize {
    let mut cumulative = 0.0;
    let mut last_positive = 0;
    for (action, probability) in policy.iter().enumerate() {
        if *probability > 0.0 {
            last_positive = action;
        }
        cumulative += probability;
        if uniform < cumulative {
            return action;
        }
    }
    // Floating summation can leave the cumulative mass slightly below one.
    last_positive
}

fn predict(actions: &[usize], history: usize, oracle_hits: f64) -> Prediction {
    let split = actions.len() / 2;
    let baseline = mode(&counts(&actions[..split]));
    let history = History::train(actions, None, history);
    let (mut correct, mut base_correct, mut known) = (0, 0, 0);
    for (t, &action) in actions.iter().enumerate().skip(split) {
        let predicted = match history.choice(t) {
            Some(choice) => {
                known += 1;
                choice
            }
            None => baseline,
        };
        correct += usize::from(predicted == action);
        base_correct += usize::from(baseline == action);
    }
    let test_count = actions.len() - split;
    let accuracy = correct as f64 / test_count as f64;
    let base_rate = base_correct as f64 / test_count as f64;
    Prediction {
        test_count,
        accuracy,
        base_rate,
        gain: accuracy - base_rate,
        context_coverage: known as f64 / test_count as f64,
        policy_oracle: oracle_hits / test_count as f64,
    }
}

#[cfg(test)]
mod tests {
    use super::{Regime, classify, oscillation_period};

    #[test]
    fn tiny_damped_oscillation_does_not_count_as_an_integer_cycle() {
        let tail: Vec<_> = (0..257).map(|t| (-0.999_f64).powi(t) * 3e-7).collect();
        assert_eq!(
            classify(&tail, 1, 16, Some([-0.001; 2])).0,
            Regime::Unresolved
        );
    }

    #[test]
    fn section_crossings_resolve_noninteger_return_times() {
        let period = 110.3;
        let tail: Vec<_> = (0..1200)
            .flat_map(|t| {
                let (sine, cosine) = (std::f64::consts::TAU * t as f64 / period).sin_cos();
                [sine, cosine]
            })
            .collect();
        assert!(oscillation_period(&tail, 2).is_some_and(|value| (value - period).abs() < 0.001));
    }
}
