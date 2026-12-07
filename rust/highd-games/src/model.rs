use serde::Serialize;

use crate::{Error, rng::Rng};

/// A two-player game with row-major matrices in each player's own orientation.
pub struct Game {
    pub(crate) n: usize,
    pub(crate) alice: Vec<f64>,
    pub(crate) bob: Vec<f64>,
}

/// Validated parameters for simultaneous batch updates.
#[derive(Clone, Copy, Serialize)]
pub struct Learning {
    alpha: f64,
    pub(crate) beta: f64,
}

impl Learning {
    /// Set per-step memory loss in `[0, 1]` and finite nonnegative intensity.
    ///
    /// # Errors
    ///
    /// Returns an error for parameters outside those ranges.
    pub fn new(alpha: f64, beta: f64) -> Result<Self, Error> {
        if !(0.0..=1.0).contains(&alpha) || !beta.is_finite() || beta < 0.0 {
            return Err(Error(
                "alpha must be in [0,1] and beta finite and nonnegative",
            ));
        }
        Ok(Self { alpha, beta })
    }
}

/// One simultaneous update and, optionally, its Jacobian-vector product.
#[derive(Serialize)]
pub struct Step {
    /// Strategy probabilities before the update, Alice followed by Bob.
    pub probabilities: Vec<f64>,
    /// Updated, centered choice logits, Alice followed by Bob.
    pub logits: Vec<f64>,
    /// Centered tangent after the update, when a tangent was supplied.
    pub tangent: Option<Vec<f64>>,
}

impl Game {
    /// Build a game with entries `alice[i*n+j]` and `bob[j*n+i]` for play `(i,j)`.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid dimensions, lengths or non-finite payoffs.
    pub fn new(n: usize, alice: Vec<f64>, bob: Vec<f64>) -> Result<Self, Error> {
        let cells = cells(n)?;
        if alice.len() != cells || bob.len() != cells || !finite(&alice) || !finite(&bob) {
            return Err(Error("each payoff matrix must contain n*n finite entries"));
        }
        Ok(Self { n, alice, bob })
    }

    /// Draw independent outcome pairs of standard Gaussian payoffs with correlation
    /// `gamma`. At the endpoints the games are zero-sum and identical-interest.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid dimensions or correlation outside `[-1, 1]`.
    pub fn gaussian(n: usize, gamma: f64, seed: u64) -> Result<Self, Error> {
        let cells = cells(n)?;
        if !(-1.0..=1.0).contains(&gamma) {
            return Err(Error("gamma must be in [-1,1]"));
        }
        let mut alice = vec![0.0; cells];
        let mut bob = vec![0.0; cells];
        let mut rng = Rng::new(seed, 0x1fe2_5861_d3aa_0775);
        let independent = (1.0 - gamma * gamma).sqrt();
        for i in 0..n {
            for j in 0..n {
                let (a, b) = rng.normal_pair();
                alice[i * n + j] = a;
                bob[j * n + i] = gamma * a + independent * b;
            }
        }
        Ok(Self { n, alice, bob })
    }

    /// Evaluate the map on two concatenated logit vectors. If provided, a
    /// tangent of the same shape is projected onto the mean-zero subspace.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid inputs or non-finite results.
    pub fn step(
        &self,
        learning: Learning,
        logits: &[f64],
        tangent: Option<&[f64]>,
    ) -> Result<Step, Error> {
        if logits.len() != 2 * self.n || !finite(logits) {
            return Err(Error("logits must contain 2*n finite entries"));
        }
        if tangent.is_some_and(|v| v.len() != logits.len() || !finite(v)) {
            return Err(Error("tangent must contain 2*n finite entries"));
        }
        let tangent = tangent.map(|input| {
            let mut centered = input.to_vec();
            center(&mut centered, self.n);
            centered
        });
        let mut kernel = Kernel::new(self, learning);
        kernel.advance(logits, tangent.as_deref())?;
        Ok(Step {
            probabilities: kernel.probabilities,
            logits: kernel.next,
            tangent: tangent.map(|_| kernel.next_tangent),
        })
    }
}

fn cells(n: usize) -> Result<usize, Error> {
    n.checked_mul(n)
        .filter(|&size| n >= 2 && size <= isize::MAX as usize / size_of::<f64>())
        .ok_or(Error(
            "n must be at least 2 and n*n entries must fit in memory",
        ))
}

pub(crate) fn finite(values: &[f64]) -> bool {
    values.iter().all(|value| value.is_finite())
}

pub(crate) fn center(values: &mut [f64], n: usize) {
    for player in values.chunks_exact_mut(n) {
        let mean = player.iter().map(|value| value / n as f64).sum::<f64>();
        for value in player {
            *value -= mean;
        }
    }
}

pub(crate) struct Kernel<'a> {
    game: &'a Game,
    learning: Learning,
    pub(crate) probabilities: Vec<f64>,
    probability_tangent: Vec<f64>,
    pub(crate) next: Vec<f64>,
    pub(crate) next_tangent: Vec<f64>,
}

impl<'a> Kernel<'a> {
    pub(crate) fn new(game: &'a Game, learning: Learning) -> Self {
        let zero = vec![0.0; 2 * game.n];
        Self {
            game,
            learning,
            probabilities: zero.clone(),
            probability_tangent: zero.clone(),
            next: zero.clone(),
            next_tangent: zero,
        }
    }

    pub(crate) fn advance(&mut self, logits: &[f64], tangent: Option<&[f64]>) -> Result<(), Error> {
        let n = self.game.n;
        for (logits, probabilities) in logits
            .chunks_exact(n)
            .zip(self.probabilities.chunks_exact_mut(n))
        {
            softmax(logits, probabilities);
        }
        if let Some(tangent) = tangent {
            for ((p, v), dp) in self
                .probabilities
                .chunks_exact(n)
                .zip(tangent.chunks_exact(n))
                .zip(self.probability_tangent.chunks_exact_mut(n))
            {
                let mean = dot(p, v);
                for ((dp, p), v) in dp.iter_mut().zip(p).zip(v) {
                    *dp = p * (v - mean);
                }
            }
            self.update(tangent, true);
        }
        self.update(logits, false);
        if !finite(&self.next) || (tangent.is_some() && !finite(&self.next_tangent)) {
            return Err(Error("map or Jacobian produced a non-finite value"));
        }
        Ok(())
    }

    fn update(&mut self, input: &[f64], tangent: bool) {
        let (output, signal) = if tangent {
            (&mut self.next_tangent, &self.probability_tangent)
        } else {
            (&mut self.next, &self.probabilities)
        };
        let n = self.game.n;
        let (alice, bob) = signal.split_at(n);
        let (output_a, output_b) = output.split_at_mut(n);
        let (input_a, input_b) = input.split_at(n);
        for (matrix, opposite, before, after) in [
            (&self.game.alice, bob, input_a, output_a),
            (&self.game.bob, alice, input_b, output_b),
        ] {
            for ((row, before), after) in matrix.chunks_exact(n).zip(before).zip(after) {
                *after =
                    (1.0 - self.learning.alpha) * before + self.learning.beta * dot(row, opposite);
            }
        }
        center(output, n);
    }
}

pub(crate) fn softmax(logits: &[f64], probabilities: &mut [f64]) {
    let max = logits.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    for (p, z) in probabilities.iter_mut().zip(logits) {
        *p = (z - max).exp();
    }
    let sum: f64 = probabilities.iter().sum();
    for p in probabilities {
        *p /= sum;
    }
}

pub(crate) fn dot(a: &[f64], b: &[f64]) -> f64 {
    // Independent sums let the compiler vectorize the dominant matrix products.
    let mut sums = [0.0; 4];
    let (a_chunks, a_rest) = a.as_chunks::<4>();
    let (b_chunks, b_rest) = b.as_chunks::<4>();
    for (a, b) in a_chunks.iter().zip(b_chunks) {
        for lane in 0..4 {
            sums[lane] += a[lane] * b[lane];
        }
    }
    sums.iter().sum::<f64>() + a_rest.iter().zip(b_rest).map(|(a, b)| a * b).sum::<f64>()
}

#[cfg(test)]
mod tests {
    use super::Game;

    #[test]
    fn gaussian_correlates_payoffs_at_the_same_outcome() -> Result<(), crate::Error> {
        let n = 64;
        for gamma in [-1.0, 1.0] {
            let game = Game::gaussian(n, gamma, 42)?;
            for i in 0..n {
                for j in 0..n {
                    assert_eq!(game.alice[i * n + j] * gamma, game.bob[j * n + i]);
                }
            }
        }
        let game = Game::gaussian(n, -0.7, 42)?;
        let paired_product = (0..n)
            .flat_map(|i| (0..n).map(move |j| (i, j)))
            .map(|(i, j)| game.alice[i * n + j] * game.bob[j * n + i])
            .sum::<f64>()
            / (n * n) as f64;
        assert!((paired_product + 0.7).abs() < 0.08);
        Ok(())
    }
}
