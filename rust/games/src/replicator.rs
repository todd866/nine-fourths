//! Replicator dynamics (continuous and discrete), Evolutionarily Stable Strategies (ESS),
//! KL-divergence Lyapunov descent, and finite exact potential games matching
//! `Games/Replicator.lean`.
//!
//! All players are individuals. Rational computations are exact over `ℚ`; KL divergence and
//! continuous-time trajectories use IEEE 754 `f64` with explicit tolerance checks.

use std::collections::BTreeSet;

use crate::core::{MixedStrategy, SymmetricGame};
use crate::{Error, Rational, Result};

/// Continuous-time replicator vector field `F_i(x) = x_i ((A x)_i - xᵀ A x)` over `ℚ`.
///
/// Mirrors `Games.Replicator.replicatorRHS`. By `replicatorRHS_sum_zero`, entries sum to `0`.
pub fn replicator_rhs(game: &SymmetricGame, x: &MixedStrategy) -> Result<Vec<Rational>> {
    if x.len() != game.dim() {
        return Err(Error::DimensionMismatch(format!(
            "expected strategy dimension {}, got {}",
            game.dim(),
            x.len()
        )));
    }
    let mean = game.expected_payoff(x, x)?;
    let mut out = Vec::with_capacity(game.dim());
    for (i, &xi) in x.probs().iter().enumerate() {
        let diff = game.pure_payoff(i, x)?.checked_sub(mean)?;
        out.push(xi.checked_mul(diff)?);
    }
    Ok(out)
}

/// Floating-point replicator vector field `F_i(x) = x_i ((A x)_i - xᵀ A x)`.
pub fn replicator_rhs_f64(payoff: &[Vec<f64>], x: &[f64]) -> Result<Vec<f64>> {
    let n = payoff.len();
    if n == 0 || x.len() != n || payoff.iter().any(|row| row.len() != n) {
        return Err(Error::InvalidInput(
            "replicator_rhs_f64 requires a nonempty square matrix matching state dimension".into(),
        ));
    }
    let mut ax = vec![0.0; n];
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n {
            s += payoff[i][j] * x[j];
        }
        ax[i] = s;
    }
    let mean: f64 = x.iter().zip(ax.iter()).map(|(&xi, &ai)| xi * ai).sum();
    Ok(x.iter()
        .zip(ax.iter())
        .map(|(&xi, &ai)| xi * (ai - mean))
        .collect())
}

/// Exact discrete-time Maynard Smith replicator update `x'_i = x_i (A x)_i / (xᵀ A x)`.
///
/// Requires a strictly positive payoff matrix (`∀ i j, M_{i,j} > 0`), matching
/// `Games.Replicator.discreteReplicatorStep`.
pub fn discrete_replicator_step(game: &SymmetricGame, x: &MixedStrategy) -> Result<MixedStrategy> {
    if x.len() != game.dim() {
        return Err(Error::DimensionMismatch(format!(
            "expected strategy dimension {}, got {}",
            game.dim(),
            x.len()
        )));
    }
    if !game.is_strictly_positive() {
        return Err(Error::InvalidInput(
            "discrete replicator step requires strictly positive payoffs".into(),
        ));
    }
    let mean = game.expected_payoff(x, x)?;
    let mut next = Vec::with_capacity(game.dim());
    for (i, &xi) in x.probs().iter().enumerate() {
        let w_i = game.pure_payoff(i, x)?;
        let num = xi.checked_mul(w_i)?;
        next.push(num.checked_div(mean)?);
    }
    MixedStrategy::new(next)
}

/// Exact discrete-time replicator trajectory `[x_0, x_1, ..., x_steps]` over `ℚ`.
pub fn discrete_replicator_orbit(
    game: &SymmetricGame,
    start: &MixedStrategy,
    steps: usize,
) -> Result<Vec<MixedStrategy>> {
    let mut orbit = Vec::with_capacity(steps + 1);
    let mut cur = start.clone();
    orbit.push(cur.clone());
    for _ in 0..steps {
        cur = discrete_replicator_step(game, &cur)?;
        orbit.push(cur.clone());
    }
    Ok(orbit)
}

/// Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_i p_i ln(p_i / q_i)` in natural-log nats.
///
/// Mirrors `Unification.FeedbackBound.klDiv`. Rejects non-finite inputs, negative entries,
/// length mismatches, and support violations (`p_i > 0` with `q_i ≤ 0`).
pub fn kl_div(p: &[f64], q: &[f64]) -> Result<f64> {
    if p.is_empty() || p.len() != q.len() {
        return Err(Error::InvalidInput(
            "kl_div requires nonempty slices of equal length".into(),
        ));
    }
    let mut total = 0.0;
    for (&pi, &qi) in p.iter().zip(q.iter()) {
        if !pi.is_finite() || !qi.is_finite() || pi < 0.0 || qi < 0.0 {
            return Err(Error::InvalidInput(
                "kl_div requires finite nonnegative probabilities".into(),
            ));
        }
        if pi == 0.0 {
            continue;
        }
        if qi <= 0.0 {
            return Err(Error::InvalidInput(
                "kl_div requires absolute continuity (p_i > 0 implies q_i > 0)".into(),
            ));
        }
        total += pi * (pi / qi).ln();
    }
    Ok(total)
}

/// KL divergence `D_KL(p ‖ q)` between two rational [`MixedStrategy`] values in `f64` nats.
pub fn kl_div_strategies(p: &MixedStrategy, q: &MixedStrategy) -> Result<f64> {
    kl_div(&p.to_f64(), &q.to_f64())
}

/// Exact time derivative `d/dt D_KL(x* ‖ x(t)) = -((x*)ᵀ A x - xᵀ A x)` along a replicator flow.
///
/// Mirrors `Games.Replicator.klDiv_hasDerivAt_replicator`.
pub fn kl_div_deriv_replicator(
    game: &SymmetricGame,
    x_star: &MixedStrategy,
    x: &MixedStrategy,
) -> Result<Rational> {
    let u_star_x = game.expected_payoff(x_star, x)?;
    let u_x_x = game.expected_payoff(x, x)?;
    u_x_x.checked_sub(u_star_x)
}

/// Floating-point time derivative `d/dt D_KL(x* ‖ x(t)) = -((x*)ᵀ A x - xᵀ A x)`.
pub fn kl_div_deriv_replicator_f64(payoff: &[Vec<f64>], x_star: &[f64], x: &[f64]) -> Result<f64> {
    let n = payoff.len();
    if n == 0 || x_star.len() != n || x.len() != n || payoff.iter().any(|row| row.len() != n) {
        return Err(Error::InvalidInput(
            "kl_div_deriv_replicator_f64 dimension mismatch".into(),
        ));
    }
    let mut ax = vec![0.0; n];
    for i in 0..n {
        let mut s = 0.0;
        for j in 0..n {
            s += payoff[i][j] * x[j];
        }
        ax[i] = s;
    }
    let u_star_x: f64 = x_star.iter().zip(ax.iter()).map(|(&a, &b)| a * b).sum();
    let u_x_x: f64 = x.iter().zip(ax.iter()).map(|(&a, &b)| a * b).sum();
    Ok(-(u_star_x - u_x_x))
}

/// Exact check whether an interior mixed strategy `x_star` is an Evolutionarily Stable Strategy
/// (ESS) of `game` (`Games.Replicator.IsESS` and `interior_ess_strict_global`).
///
/// For an interior symmetric Nash equilibrium `x*`, `(x*)ᵀ A x - xᵀ A x = -(1/2) vᵀ (A + Aᵀ) v`
/// for `v = x - x*` with `∑ v_i = 0`. Thus `x*` is an interior ESS iff it is an interior
/// symmetric Nash equilibrium and `-Pᵀ (A + Aᵀ) P` is strictly positive definite on the
/// `(n - 1)`-dimensional tangent space `{v : ∑ v_i = 0}`, checked exactly via Sylvester's
/// criterion (exact rational Gaussian elimination without pivoting).
pub fn is_interior_ess(game: &SymmetricGame, x_star: &MixedStrategy) -> Result<bool> {
    if x_star.len() != game.dim() {
        return Err(Error::DimensionMismatch(format!(
            "expected strategy dimension {}, got {}",
            game.dim(),
            x_star.len()
        )));
    }
    if !x_star.is_interior() || !game.is_symmetric_nash(x_star)? {
        return Ok(false);
    }
    let n = game.dim();
    if n == 1 {
        return Ok(true);
    }
    let m = n - 1;
    let a = game.payoff();
    let sym = |i: usize, j: usize| -> Result<Rational> { a.get(i, j)?.checked_add(a.get(j, i)?) };
    let s_last = sym(m, m)?;
    let mut q = vec![vec![Rational::ZERO; m]; m];
    for (r, row) in q.iter_mut().enumerate() {
        let s_r_last = sym(r, m)?;
        for (c, cell) in row.iter_mut().enumerate() {
            let s_rc = sym(r, c)?;
            let s_last_c = sym(m, c)?;
            // vᵀ (A + Aᵀ) v entry = s_rc - s_r_last - s_last_c + s_last; negate for PD check.
            let val = s_rc
                .checked_sub(s_r_last)?
                .checked_sub(s_last_c)?
                .checked_add(s_last)?;
            *cell = val.checked_neg()?;
        }
    }
    // Exact Sylvester criterion via unpivoted Gaussian elimination on symmetric matrix Q.
    for k in 0..m {
        let pivot = q[k][k];
        if pivot <= Rational::ZERO {
            return Ok(false);
        }
        let pivot_row = q[k].clone();
        for row in q.iter_mut().skip(k + 1) {
            let factor = row[k].checked_div(pivot)?;
            if factor.is_zero() {
                continue;
            }
            for (cell, &p_val) in row.iter_mut().zip(pivot_row.iter()).skip(k) {
                let sub = factor.checked_mul(p_val)?;
                *cell = cell.checked_sub(sub)?;
            }
        }
    }
    Ok(true)
}

/// One sample along a continuous-time replicator trajectory integrated with RK4.
#[derive(Debug, Clone, PartialEq)]
pub struct ContinuousTrajectoryPoint {
    /// Time `t = step * dt`.
    pub t: f64,
    /// Population state `x(t)` on the interior of the simplex.
    pub state: Vec<f64>,
    /// Relative entropy `D_KL(x* ‖ x(t))` in nats.
    pub kl_div: f64,
    /// Exact analytical derivative `d/dt D_KL(x* ‖ x(t)) = -((x*)ᵀ A x - xᵀ A x)` at `x(t)`.
    pub kl_deriv: f64,
    /// Mean population payoff `x(t)ᵀ A x(t)`.
    pub mean_payoff: f64,
}

/// Integrate the continuous-time replicator ODE `dx/dt = x_i ((Ax)_i - xᵀ A x)` with classical
/// 4th-order Runge–Kutta (RK4) and track `D_KL(x* ‖ x(t))` along the trajectory.
pub fn integrate_replicator_rk4(
    game: &SymmetricGame,
    x_star: &MixedStrategy,
    x0: &[f64],
    dt: f64,
    steps: usize,
) -> Result<Vec<ContinuousTrajectoryPoint>> {
    let n = game.dim();
    if x_star.len() != n || x0.len() != n {
        return Err(Error::DimensionMismatch(format!(
            "expected dimension {n}, got x_star={} and x0={}",
            x_star.len(),
            x0.len()
        )));
    }
    if !dt.is_finite() || dt <= 0.0 {
        return Err(Error::InvalidInput(
            "integration step dt must be finite and positive".into(),
        ));
    }
    let sum0: f64 = x0.iter().sum();
    if x0.iter().any(|&v| !v.is_finite() || v <= 0.0) || (sum0 - 1.0).abs() > 1e-9 {
        return Err(Error::InvalidInput(
            "initial state x0 must be an interior probability vector summing to 1".into(),
        ));
    }
    let mut payoff = vec![vec![0.0; n]; n];
    for (i, row) in payoff.iter_mut().enumerate() {
        for (j, cell) in row.iter_mut().enumerate() {
            *cell = game.payoff().get(i, j)?.to_f64();
        }
    }
    let x_star_f64 = x_star.to_f64();

    let eval_point = |t: f64, state: &[f64]| -> Result<ContinuousTrajectoryPoint> {
        let mut mean = 0.0;
        for i in 0..n {
            let mut row_s = 0.0;
            for j in 0..n {
                row_s += payoff[i][j] * state[j];
            }
            mean += state[i] * row_s;
        }
        Ok(ContinuousTrajectoryPoint {
            t,
            state: state.to_vec(),
            kl_div: kl_div(&x_star_f64, state)?,
            kl_deriv: kl_div_deriv_replicator_f64(&payoff, &x_star_f64, state)?,
            mean_payoff: mean,
        })
    };

    let mut out = Vec::with_capacity(steps + 1);
    let mut cur = x0.to_vec();
    out.push(eval_point(0.0, &cur)?);

    for step in 1..=steps {
        let k1 = replicator_rhs_f64(&payoff, &cur)?;
        let y2: Vec<f64> = cur
            .iter()
            .zip(k1.iter())
            .map(|(&x, &d)| x + 0.5 * dt * d)
            .collect();
        let k2 = replicator_rhs_f64(&payoff, &y2)?;
        let y3: Vec<f64> = cur
            .iter()
            .zip(k2.iter())
            .map(|(&x, &d)| x + 0.5 * dt * d)
            .collect();
        let k3 = replicator_rhs_f64(&payoff, &y3)?;
        let y4: Vec<f64> = cur
            .iter()
            .zip(k3.iter())
            .map(|(&x, &d)| x + dt * d)
            .collect();
        let k4 = replicator_rhs_f64(&payoff, &y4)?;

        for i in 0..n {
            cur[i] += (dt / 6.0) * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
            if !cur[i].is_finite() || cur[i] <= 0.0 {
                return Err(Error::InvalidInput(format!(
                    "RK4 replicator step {step} left simplex interior (decrease dt)"
                )));
            }
        }
        let s: f64 = cur.iter().sum();
        for v in &mut cur {
            *v /= s;
        }
        out.push(eval_point((step as f64) * dt, &cur)?);
    }
    Ok(out)
}

/// Verification record for the Baum–Eagon / Kingman discrete fitness-KL inequality
/// `(xᵀ A x) · exp(2 D_KL(x' ‖ x)) ≤ (x')ᵀ A x'` (`discrete_replicator_symmetric_fitness_increase`).
#[derive(Debug, Clone, PartialEq)]
pub struct BaumEagonCheck {
    /// Strategy after one exact discrete replicator step.
    pub next: MixedStrategy,
    /// Exact mean fitness `xᵀ A x` before the step.
    pub fitness_before: Rational,
    /// Exact mean fitness `(x')ᵀ A x'` after the step.
    pub fitness_after: Rational,
    /// Relative entropy `D_KL(x' ‖ x)` in nats.
    pub kl_step: f64,
    /// Baum–Eagon lower bound `(xᵀ A x) · exp(2 D_KL(x' ‖ x))`.
    pub lower_bound: f64,
    /// Whether `lower_bound ≤ fitness_after` holds (up to `1e-12` floating-point tolerance).
    pub inequality_holds: bool,
}

/// Evaluate one discrete replicator step and verify the Baum–Eagon fitness-KL bound for a
/// doubly symmetric strictly positive game.
pub fn check_baum_eagon_step(game: &SymmetricGame, x: &MixedStrategy) -> Result<BaumEagonCheck> {
    if !game.is_doubly_symmetric() {
        return Err(Error::InvalidInput(
            "Baum-Eagon fitness inequality requires a doubly symmetric payoff matrix".into(),
        ));
    }
    let fitness_before = game.expected_payoff(x, x)?;
    let next = discrete_replicator_step(game, x)?;
    let fitness_after = game.expected_payoff(&next, &next)?;
    let kl_step = kl_div_strategies(&next, x)?;
    let lower_bound = fitness_before.to_f64() * (2.0 * kl_step).exp();
    let after_f64 = fitness_after.to_f64();
    let inequality_holds = lower_bound <= after_f64 + 1e-12 * after_f64.abs().max(1.0);
    Ok(BaumEagonCheck {
        next,
        fitness_before,
        fitness_after,
        kl_step,
        lower_bound,
        inequality_holds,
    })
}

/// A finite exact potential game among `k` individual players with exact rational payoffs and
/// exact potential `Φ` (`Games.Replicator.ExactPotentialGame`).
///
/// Pure profiles `a = (a_0, ..., a_{k-1})` are indexed in row-major (lexicographic) order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactPotentialGame {
    action_counts: Vec<usize>,
    payoffs: Vec<Vec<Rational>>,
    potential: Vec<Rational>,
}

/// Result of running potential-improving steps from a starting pure profile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PotentialOrbit {
    /// Sequence of pure profiles visited through the first pure Nash equilibrium.
    pub profiles: Vec<Vec<usize>>,
    /// Exact potential value `Φ(a)` at each visited profile.
    pub potentials: Vec<Rational>,
    /// Uniform step bound `|image(-Φ)| - 1` (`potentialImproving_reaches_nash_at_bound`).
    pub step_bound: usize,
    /// Number of transitions taken (`profiles.len() - 1`).
    pub steps_taken: usize,
    /// Confirmed `true` when the terminal profile is a pure-strategy Nash equilibrium.
    pub reached_pure_nash: bool,
}

impl ExactPotentialGame {
    /// Construct an exact potential game after validating dimensions and verifying the exact
    /// potential identity `u_i(update(a, i, a'_i)) - u_i(a) == Φ(update(a, i, a'_i)) - Φ(a)`
    /// for every individual player `i`, every profile `a`, and every deviation `a'_i`.
    pub fn new(
        action_counts: Vec<usize>,
        payoffs: Vec<Vec<Rational>>,
        potential: Vec<Rational>,
    ) -> Result<Self> {
        if action_counts.is_empty() || action_counts.contains(&0) {
            return Err(Error::InvalidInput(
                "exact potential game requires at least one individual with nonempty actions"
                    .into(),
            ));
        }
        let mut total_profiles = 1usize;
        for &count in &action_counts {
            total_profiles = total_profiles
                .checked_mul(count)
                .ok_or(Error::ArithmeticOverflow(
                    "ExactPotentialGame profile count",
                ))?;
        }
        if payoffs.len() != action_counts.len() {
            return Err(Error::DimensionMismatch(format!(
                "expected {} payoff tables, got {}",
                action_counts.len(),
                payoffs.len()
            )));
        }
        if potential.len() != total_profiles {
            return Err(Error::DimensionMismatch(format!(
                "expected {total_profiles} potential entries, got {}",
                potential.len()
            )));
        }
        for row in &payoffs {
            if row.len() != total_profiles {
                return Err(Error::DimensionMismatch(format!(
                    "expected {total_profiles} payoff entries, got {}",
                    row.len()
                )));
            }
        }
        let game = Self {
            action_counts,
            payoffs,
            potential,
        };
        // Verify exact potential identity across every player, profile, and unilateral deviation.
        for idx in 0..total_profiles {
            let profile = game.decode_profile(idx);
            let phi_a = game.potential[idx];
            for (player, &n_actions) in game.action_counts.iter().enumerate() {
                let u_a = game.payoffs[player][idx];
                for alt in 0..n_actions {
                    let mut dev = profile.clone();
                    dev[player] = alt;
                    let dev_idx = game.encode_profile(&dev)?;
                    let du = game.payoffs[player][dev_idx].checked_sub(u_a)?;
                    let dphi = game.potential[dev_idx].checked_sub(phi_a)?;
                    if du != dphi {
                        return Err(Error::InvalidInput(format!(
                            "exact potential identity violated for individual {player} at {profile:?} -> {alt}: du={du}, dphi={dphi}"
                        )));
                    }
                }
            }
        }
        Ok(game)
    }

    /// Construct a 2-player exact potential game from `m × n` payoff matrices `u1`, `u2` and
    /// `m × n` potential matrix `phi`.
    pub fn from_bimatrix(
        u1: &crate::RationalMatrix,
        u2: &crate::RationalMatrix,
        phi: &crate::RationalMatrix,
    ) -> Result<Self> {
        if u1.rows() != u2.rows()
            || u1.cols() != u2.cols()
            || u1.rows() != phi.rows()
            || u1.cols() != phi.cols()
        {
            return Err(Error::InvalidInput(
                "bimatrix potential game matrices must have identical dimensions".into(),
            ));
        }
        Self::new(
            vec![u1.rows(), u1.cols()],
            vec![u1.data().to_vec(), u2.data().to_vec()],
            phi.data().to_vec(),
        )
    }

    /// Action counts `[|A_0|, ..., |A_{k-1}|]` for each individual player.
    #[must_use]
    pub fn action_counts(&self) -> &[usize] {
        &self.action_counts
    }

    /// Total number of pure strategy profiles `∏_i |A_i|`.
    #[must_use]
    pub fn total_profiles(&self) -> usize {
        self.potential.len()
    }

    /// Encode a pure strategy profile to its lexicographic flat index.
    pub fn encode_profile(&self, profile: &[usize]) -> Result<usize> {
        if profile.len() != self.action_counts.len() {
            return Err(Error::DimensionMismatch(format!(
                "expected profile of {} players, got {}",
                self.action_counts.len(),
                profile.len()
            )));
        }
        let mut idx = 0usize;
        for (&a, &bound) in profile.iter().zip(self.action_counts.iter()) {
            if a >= bound {
                return Err(Error::InvalidInput(format!(
                    "action {a} out of bounds for action count {bound}"
                )));
            }
            idx = idx * bound + a;
        }
        Ok(idx)
    }

    /// Decode a flat index into its pure strategy profile.
    #[must_use]
    pub fn decode_profile(&self, mut idx: usize) -> Vec<usize> {
        let mut profile = vec![0usize; self.action_counts.len()];
        for (slot, &bound) in profile.iter_mut().zip(self.action_counts.iter()).rev() {
            *slot = idx % bound;
            idx /= bound;
        }
        profile
    }

    /// Exact potential value `Φ(a)` at pure profile `profile`.
    pub fn potential_at(&self, profile: &[usize]) -> Result<Rational> {
        let idx = self.encode_profile(profile)?;
        Ok(self.potential[idx])
    }

    /// Exact payoff `u_i(a)` to individual `player` at pure profile `profile`.
    pub fn payoff_at(&self, player: usize, profile: &[usize]) -> Result<Rational> {
        if player >= self.action_counts.len() {
            return Err(Error::InvalidInput(format!(
                "player index {player} out of bounds"
            )));
        }
        let idx = self.encode_profile(profile)?;
        Ok(self.payoffs[player][idx])
    }

    /// Check whether `profile` is a pure-strategy Nash equilibrium.
    pub fn is_pure_nash(&self, profile: &[usize]) -> Result<bool> {
        let idx = self.encode_profile(profile)?;
        for (player, &n_actions) in self.action_counts.iter().enumerate() {
            let cur_u = self.payoffs[player][idx];
            for alt in 0..n_actions {
                if alt == profile[player] {
                    continue;
                }
                let mut dev = profile.to_vec();
                dev[player] = alt;
                let dev_idx = self.encode_profile(&dev)?;
                if self.payoffs[player][dev_idx] > cur_u {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Uniform finite-time entrance bound `|image(-Φ)| - 1` (`potentialImproving_reaches_nash_at_bound`).
    #[must_use]
    pub fn nash_step_bound(&self) -> usize {
        let distinct: BTreeSet<Rational> = self.potential.iter().copied().collect();
        distinct.len().saturating_sub(1)
    }

    /// Deterministic strict best-response improving step (`PotentialImprovingStep`).
    ///
    /// Finds the first individual player with a strictly profitable unilateral deviation and
    /// switches them to their highest-payoff action (ties broken by smallest action index).
    /// Pure Nash equilibria are fixed points.
    pub fn improving_step(&self, profile: &[usize]) -> Result<Vec<usize>> {
        let idx = self.encode_profile(profile)?;
        for (player, &n_actions) in self.action_counts.iter().enumerate() {
            let cur_u = self.payoffs[player][idx];
            let mut best_alt: Option<(usize, Rational)> = None;
            for alt in 0..n_actions {
                if alt == profile[player] {
                    continue;
                }
                let mut dev = profile.to_vec();
                dev[player] = alt;
                let dev_idx = self.encode_profile(&dev)?;
                let u_dev = self.payoffs[player][dev_idx];
                if u_dev > cur_u {
                    let take = match best_alt {
                        None => true,
                        Some((_, best_u)) => u_dev > best_u,
                    };
                    if take {
                        best_alt = Some((alt, u_dev));
                    }
                }
            }
            if let Some((alt, _)) = best_alt {
                let mut next = profile.to_vec();
                next[player] = alt;
                return Ok(next);
            }
        }
        Ok(profile.to_vec())
    }

    /// Trace deterministic potential-improving steps from `start` until a pure Nash equilibrium
    /// is reached, verifying entrance at or before `nash_step_bound()`.
    pub fn improving_orbit(&self, start: &[usize]) -> Result<PotentialOrbit> {
        let bound = self.nash_step_bound();
        let mut cur = start.to_vec();
        let mut profiles = vec![cur.clone()];
        let mut potentials = vec![self.potential_at(&cur)?];

        for _ in 0..bound {
            if self.is_pure_nash(&cur)? {
                break;
            }
            let next = self.improving_step(&cur)?;
            let next_phi = self.potential_at(&next)?;
            profiles.push(next.clone());
            potentials.push(next_phi);
            cur = next;
        }
        let reached_pure_nash = self.is_pure_nash(&cur)?;
        let steps_taken = profiles.len().saturating_sub(1);
        Ok(PotentialOrbit {
            profiles,
            potentials,
            step_bound: bound,
            steps_taken,
            reached_pure_nash,
        })
    }
}
