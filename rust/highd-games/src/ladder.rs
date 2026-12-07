use std::{cmp::Reverse, collections::HashMap};

use serde::Serialize;

use crate::{Error, model::dot, rng::Rng};

/// Held-out scores for a single information level.
#[derive(Clone, Copy, Default, Debug, Serialize)]
pub struct Score {
    /// Fraction of sampled test actions predicted correctly.
    pub accuracy: f64,
    /// Mean true probability of the predicted action at the same test times.
    pub expected_accuracy: f64,
    /// Sampled accuracy minus the sampled accuracy of the training mode.
    pub gain: f64,
    /// Expected accuracy minus the expected accuracy of the training mode.
    pub expected_gain: f64,
}

/// Projection scores at one width.
#[derive(Debug, Serialize)]
pub struct Projected {
    /// Number of coordinates supplied to the predictor.
    pub m: usize,
    /// Largest current attractions with their action indices.
    pub top: Score,
    /// Fixed orthogonal projection with a minimum-norm reconstruction.
    pub random: Score,
}

/// The held-out resolution ladder for one player.
#[derive(Debug, Serialize)]
pub struct Ladder {
    /// Number of test targets shared by all rungs.
    pub test_count: usize,
    /// Stationary training mode (r0).
    pub base: Score,
    /// Total variation between the training action frequencies and mean test policy.
    pub marginal_tv: f64,
    /// Own last 1, 2, 3 and 4 actions (r1).
    pub own: [Score; 4],
    /// Both players' last 1, 2, 3 and 4 actions (r2).
    pub joint: [Score; 4],
    /// Fraction of test contexts seen in training for each own-history length.
    pub own_coverage: [f64; 4],
    /// Fraction of test contexts seen in training for each joint-history length.
    pub joint_coverage: [f64; 4],
    /// Current attraction projections (r3).
    pub projected: Vec<Projected>,
    /// Mode of the full current policy (r4).
    pub oracle: Score,
}

#[derive(Default, Clone, Copy)]
pub(crate) struct Hits {
    correct: usize,
    expected: f64,
}

impl Hits {
    pub(crate) fn record(&mut self, chosen: usize, actual: usize, policy: &[f64]) {
        self.correct += usize::from(chosen == actual);
        self.expected += policy[chosen];
    }

    pub(crate) fn score(self, base: Self, count: usize) -> Score {
        let count = count as f64;
        Score {
            accuracy: self.correct as f64 / count,
            expected_accuracy: self.expected / count,
            gain: (self.correct as f64 - base.correct as f64) / count,
            expected_gain: (self.expected - base.expected) / count,
        }
    }
}

type Counts = HashMap<usize, usize>;
type Context<'a> = (&'a [usize], Option<&'a [usize]>);

pub(crate) fn counts(actions: &[usize]) -> Counts {
    let mut counts = Counts::new();
    for &action in actions {
        *counts.entry(action).or_default() += 1;
    }
    counts
}

pub(crate) fn mode(counts: &Counts) -> usize {
    counts
        .iter()
        .max_by_key(|&(&action, &count)| (count, Reverse(action)))
        .map_or(0, |(&action, _)| action)
}

pub(crate) struct History<'a> {
    actions: &'a [usize],
    opponent: Option<&'a [usize]>,
    k: usize,
    choices: HashMap<Context<'a>, usize>,
}

impl<'a> History<'a> {
    pub(crate) fn train(actions: &'a [usize], opponent: Option<&'a [usize]>, k: usize) -> Self {
        let mut history = Self {
            actions,
            opponent,
            k,
            choices: HashMap::new(),
        };
        let mut counts: HashMap<_, Counts> = HashMap::new();
        for (t, &action) in actions[..actions.len() / 2].iter().enumerate().skip(k) {
            *counts
                .entry(history.context(t))
                .or_default()
                .entry(action)
                .or_default() += 1;
        }
        history.choices = counts
            .into_iter()
            .map(|(context, counts)| (context, mode(&counts)))
            .collect();
        history
    }

    fn context(&self, t: usize) -> Context<'a> {
        let span = t - self.k..t;
        (
            &self.actions[span.clone()],
            self.opponent.map(|actions| &actions[span]),
        )
    }

    pub(crate) fn choice(&self, t: usize) -> Option<usize> {
        self.choices.get(&self.context(t)).copied()
    }
}

pub(crate) fn argmax(values: &[f64]) -> usize {
    (1..values.len()).fold(0, |best, i| if values[i] > values[best] { i } else { best })
}

struct Projection {
    basis: Vec<Vec<f64>>,
    reconstructed: Vec<f64>,
    widths: Vec<usize>,
}

impl Projection {
    fn new(n: usize, seed: u64, stream: u64) -> Result<Self, Error> {
        let mut rng = Rng::new(seed, stream);
        // Include N even when it is not a power of two.
        let widths: Vec<_> = (0..)
            .map(|power| 1 << power)
            .take_while(|&m| m < n)
            .chain(std::iter::once(n))
            .collect();
        let mut basis: Vec<Vec<f64>> = Vec::new();
        for _ in 0..widths[widths.len() - 2] {
            let mut row: Vec<_> = (0..n.div_ceil(2))
                .flat_map(|_| {
                    let (a, b) = rng.normal_pair();
                    [a, b]
                })
                .take(n)
                .collect();
            // A second pass limits loss of orthogonality as the basis fills.
            for _ in 0..2 {
                for previous in &basis {
                    let component = dot(previous, &row);
                    for (x, axis) in row.iter_mut().zip(previous) {
                        *x -= component * axis;
                    }
                }
            }
            let norm = dot(&row, &row).sqrt();
            if norm < 1e-12 {
                return Err(Error("random projection basis lost rank"));
            }
            for x in &mut row {
                *x /= norm;
            }
            basis.push(row);
        }
        Ok(Self {
            basis,
            reconstructed: vec![0.0; n],
            widths,
        })
    }

    fn choices(&mut self, logits: &[f64], mut record: impl FnMut(usize, usize)) {
        self.reconstructed.fill(0.0);
        let mut rows = self.basis.iter();
        let mut previous = 0;
        for (index, &m) in self.widths.iter().enumerate() {
            if m == logits.len() {
                // The full projection is invertible. Use the exact argmax to break ties.
                record(index, argmax(logits));
                break;
            }
            for row in rows.by_ref().take(m - previous) {
                let component = dot(row, logits);
                for (estimate, direction) in self.reconstructed.iter_mut().zip(row) {
                    *estimate += direction * component;
                }
            }
            record(index, argmax(&self.reconstructed));
            previous = m;
        }
    }
}

pub(crate) struct LadderCollector {
    policies: Vec<f64>,
    projection: Projection,
    projected: Vec<Hits>,
    oracle: Hits,
}

impl LadderCollector {
    pub(crate) fn new(n: usize, seed: u64, stream: u64) -> Result<Self, Error> {
        let projection = Projection::new(n, seed, stream)?;
        Ok(Self {
            policies: Vec::new(),
            projected: vec![Hits::default(); projection.widths.len()],
            projection,
            oracle: Hits::default(),
        })
    }

    pub(crate) fn record(&mut self, logits: &[f64], policy: &[f64], actual: usize) {
        self.policies.extend_from_slice(policy);
        self.oracle.record(argmax(logits), actual, policy);
        self.projection.choices(logits, |index, chosen| {
            self.projected[index].record(chosen, actual, policy);
        });
    }

    pub(crate) fn finish(self, actions: &[usize], opponent: &[usize]) -> Ladder {
        let n = self.projection.reconstructed.len();
        let split = actions.len() / 2;
        let test_count = actions.len() - split;
        let policies = || self.policies.chunks_exact(n);
        let marginal = counts(&actions[..split]);
        let baseline = mode(&marginal);
        let mut base = Hits::default();
        let mut mean = vec![0.0; n];
        for (&actual, policy) in actions[split..].iter().zip(policies()) {
            base.record(baseline, actual, policy);
            for (sum, probability) in mean.iter_mut().zip(policy) {
                *sum += probability;
            }
        }
        let marginal_tv = mean
            .iter()
            .enumerate()
            .map(|(i, sum)| {
                let training = marginal.get(&i).copied().unwrap_or_default() as f64 / split as f64;
                (training - sum / test_count as f64).abs()
            })
            .sum::<f64>()
            / 2.0;
        let score = |hits: Hits| hits.score(base, test_count);
        let histories = |opponent| {
            let mut coverage = [0.0; 4];
            let scores = std::array::from_fn(|k| {
                let history = History::train(actions, opponent, k + 1);
                let mut hits = Hits::default();
                let mut known = 0;
                for ((t, &actual), policy) in actions.iter().enumerate().skip(split).zip(policies())
                {
                    let choice = history.choice(t);
                    known += usize::from(choice.is_some());
                    hits.record(choice.unwrap_or(baseline), actual, policy);
                }
                coverage[k] = known as f64 / test_count as f64;
                score(hits)
            });
            (scores, coverage)
        };
        let (own, own_coverage) = histories(None);
        let (joint, joint_coverage) = histories(Some(opponent));
        let oracle = score(self.oracle);
        let projected = self
            .projection
            .widths
            .into_iter()
            .zip(self.projected)
            .map(|(m, random)| Projected {
                m,
                // Every labeled top-m projection supplies the true argmax, even at m=1.
                top: oracle,
                random: score(random),
            })
            .collect();
        Ladder {
            test_count,
            base: score(base),
            marginal_tv,
            own,
            joint,
            own_coverage,
            joint_coverage,
            projected,
            oracle,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{History, Projection, dot};

    #[test]
    fn joint_history_can_use_the_opponents_last_action() {
        let own = [0, 0, 1, 1, 0, 0, 1, 1];
        let opponent = [0, 1, 1, 0, 0, 1, 1, 0];
        let own_only = History::train(&own, None, 1);
        let joint = History::train(&own, Some(&opponent), 1);
        assert_eq!(own_only.choice(6), Some(0));
        assert_eq!(joint.choice(6), Some(1));
        assert_eq!(joint.choice(7), Some(1));
    }

    #[test]
    fn random_projection_is_nested_and_full_width_is_exact() -> Result<(), crate::Error> {
        let mut projection = Projection::new(7, 42, 17)?;
        assert_eq!(projection.widths, [1, 2, 4, 7]);
        for (i, row) in projection.basis.iter().enumerate() {
            for (j, other) in projection.basis.iter().enumerate() {
                assert!((dot(row, other) - f64::from(i == j)).abs() < 1e-12);
            }
        }
        let mut choices = Vec::new();
        projection.choices(&[0., -1., 0., -2., 3., 3., -3.], |_, i| choices.push(i));
        assert_eq!(choices.len(), 4);
        assert_eq!(choices[3], 4);
        Ok(())
    }
}
