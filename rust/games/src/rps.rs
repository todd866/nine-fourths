//! Rock–Paper–Scissors (RPS) replicator dynamics and KL-divergence regime classification
//! matching `Games/RockPaperScissors.lean`.
//!
//! Any ecological or empirical identification (such as side-blotched lizard morph cycles or
//! colicinogenic *E. coli* strains) is a **CONJECTURE** beyond the mathematical theorems
//! implemented here; see `Games/RockPaperScissors.lean` Section 3 and the crate README.

use crate::core::{MixedStrategy, SymmetricGame};
use crate::replicator::{integrate_replicator_rk4, kl_div};
use crate::{Error, Rational, RationalMatrix, Result};

/// Dynamical stability regime of `cyclicRPS t a b` classified by the sign of `2t - (a - b)`
/// (equivalently the tie payoff `ε` when `a = b = 1`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RpsRegime {
    /// `2t < a - b` (e.g. `ε < 0`): `rpsCenter` is a global interior ESS and `d/dτ D_KL < 0`
    /// off center (trajectories spiral inward).
    ConvergentEss,
    /// `2t = a - b` (e.g. `ε = 0`): `D_KL(x* ‖ x(τ))` and `x₀ x₁ x₂` are exact constants of
    /// motion (closed periodic orbits).
    ZeroSumConserved,
    /// `2t > a - b` (e.g. `ε > 0`): `rpsCenter` fails ESS and `d/dτ D_KL > 0` off center
    /// (trajectories cycle outward toward the heteroclinic boundary).
    DivergentBoundary,
}

impl RpsRegime {
    /// Canonical snake_case identifier used in JSON output and golden fixtures.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConvergentEss => "convergent_ess",
            Self::ZeroSumConserved => "zero_sum_conserved",
            Self::DivergentBoundary => "divergent_boundary",
        }
    }
}

/// Construct the parametrized 3-strategy cyclic RPS game `cyclicRPS t a b`.
///
/// - Diagonal `(i, i)` has tie payoff `t`;
/// - Cyclic wins `(0, 2), (1, 0), (2, 1)` have payoff `a`;
/// - Cyclic losses `(0, 1), (1, 2), (2, 0)` have payoff `-b`.
///
/// Mirrors `Games.RockPaperScissors.cyclicRPS`.
pub fn cyclic_rps(t: Rational, a: Rational, b: Rational) -> Result<SymmetricGame> {
    let neg_b = b.checked_neg()?;
    let matrix = RationalMatrix::from_row_major(3, 3, vec![t, neg_b, a, a, t, neg_b, neg_b, a, t])?;
    SymmetricGame::new(matrix)
}

/// Standard tie-payoff RPS `tieRPS ε = cyclicRPS ε 1 1`.
///
/// Mirrors `Games.RockPaperScissors.tieRPS`.
pub fn tie_rps(eps: Rational) -> Result<SymmetricGame> {
    cyclic_rps(eps, Rational::ONE, Rational::ONE)
}

/// Standard zero-sum RPS `zeroSumRPS = tieRPS 0`.
///
/// Mirrors `Games.RockPaperScissors.zeroSumRPS`.
pub fn zero_sum_rps() -> Result<SymmetricGame> {
    tie_rps(Rational::ZERO)
}

/// Interior uniform equilibrium `rpsCenter = (1/3, 1/3, 1/3)`.
///
/// Mirrors `Games.RockPaperScissors.rpsCenter`.
pub fn rps_center() -> Result<MixedStrategy> {
    MixedStrategy::uniform(3)
}

/// Exact squared Euclidean distance `∑_{i=0}^2 (x_i - 1/3)²` from `rpsCenter`.
///
/// Mirrors `Games.RockPaperScissors.rpsDistSq`.
pub fn rps_dist_sq(x: &MixedStrategy) -> Result<Rational> {
    if x.len() != 3 {
        return Err(Error::DimensionMismatch(format!(
            "expected 3 strategies for RPS, got {}",
            x.len()
        )));
    }
    let third = Rational::new(1, 3)?;
    let mut total = Rational::ZERO;
    for &xi in x.probs() {
        let diff = xi.checked_sub(third)?;
        total = total.checked_add(diff.checked_sq()?)?;
    }
    Ok(total)
}

/// Floating-point squared Euclidean distance `∑_{i=0}^2 (x_i - 1/3)²` from `rpsCenter`.
#[must_use]
pub fn rps_dist_sq_f64(x: [f64; 3]) -> f64 {
    let third = 1.0 / 3.0;
    let d0 = x[0] - third;
    let d1 = x[1] - third;
    let d2 = x[2] - third;
    d0 * d0 + d1 * d1 + d2 * d2
}

/// Exact equilibrium pure-action payoff `(t + a - b) / 3` against `rpsCenter`.
///
/// Mirrors `Games.RockPaperScissors.cyclicRPS_rowPayoff_center`.
pub fn rps_center_payoff(t: Rational, a: Rational, b: Rational) -> Result<Rational> {
    let num = t.checked_add(a)?.checked_sub(b)?;
    num.checked_div(Rational::from_int(3))
}

/// Exact KL-derivative coefficient `t - (a - b) / 2` from `cyclicRPS_klDiv_hasDerivAt`.
pub fn rps_kl_deriv_coeff(t: Rational, a: Rational, b: Rational) -> Result<Rational> {
    let half_diff = a.checked_sub(b)?.checked_div(Rational::from_int(2))?;
    t.checked_sub(half_diff)
}

/// Classify the dynamical KL regime of `cyclicRPS t a b` by the sign of `2t - (a - b)`.
pub fn classify_rps_regime(t: Rational, a: Rational, b: Rational) -> Result<RpsRegime> {
    let lhs = Rational::from_int(2).checked_mul(t)?;
    let rhs = a.checked_sub(b)?;
    Ok(match lhs.cmp(&rhs) {
        std::cmp::Ordering::Less => RpsRegime::ConvergentEss,
        std::cmp::Ordering::Equal => RpsRegime::ZeroSumConserved,
        std::cmp::Ordering::Greater => RpsRegime::DivergentBoundary,
    })
}

/// Classify the dynamical KL regime of `tieRPS ε` by the sign of the tie payoff `ε`.
#[must_use]
pub fn classify_tie_rps_regime(eps: Rational) -> RpsRegime {
    match eps.cmp(&Rational::ZERO) {
        std::cmp::Ordering::Less => RpsRegime::ConvergentEss,
        std::cmp::Ordering::Equal => RpsRegime::ZeroSumConserved,
        std::cmp::Ordering::Greater => RpsRegime::DivergentBoundary,
    }
}

/// Exact payoff gap `(x*)ᵀ A x - xᵀ A x = -(t - (a - b) / 2) * rpsDistSq(x)`.
///
/// Mirrors `Games.RockPaperScissors.cyclicRPS_payoff_gap`.
pub fn rps_payoff_gap(
    t: Rational,
    a: Rational,
    b: Rational,
    x: &MixedStrategy,
) -> Result<Rational> {
    let coeff = rps_kl_deriv_coeff(t, a, b)?.checked_neg()?;
    coeff.checked_mul(rps_dist_sq(x)?)
}

/// Exact KL-divergence time derivative `d/dτ D_KL(x* ‖ x) = (t - (a - b) / 2) * rpsDistSq(x)`.
///
/// Mirrors `Games.RockPaperScissors.cyclicRPS_klDiv_hasDerivAt`.
pub fn rps_kl_deriv(t: Rational, a: Rational, b: Rational, x: &MixedStrategy) -> Result<Rational> {
    let coeff = rps_kl_deriv_coeff(t, a, b)?;
    coeff.checked_mul(rps_dist_sq(x)?)
}

/// One sample along a continuous-time RPS replicator trajectory.
#[derive(Debug, Clone, PartialEq)]
pub struct RpsTrajectoryPoint {
    /// Time `τ = step * dt`.
    pub t: f64,
    /// Population frequencies `[x₀, x₁, x₂]`.
    pub state: [f64; 3],
    /// Relative entropy `D_KL(rpsCenter ‖ x(τ))` in nats.
    pub kl_div: f64,
    /// Exact derivative `(t - (a - b)/2) * rpsDistSq(x(τ))`.
    pub kl_deriv: f64,
    /// Squared Euclidean distance `∑ (x_i - 1/3)²` from `rpsCenter`.
    pub dist_sq: f64,
    /// Strategy product `x₀ x₁ x₂` (exact invariant in the zero-sum regime).
    pub product: f64,
}

/// Integrate a continuous-time replicator trajectory for `cyclicRPS t a b` starting from `x0`
/// using 4th-order Runge–Kutta, tracking `D_KL(x* ‖ x(τ))`, `d/dτ D_KL`, `rpsDistSq`, and the
/// strategy product `x₀ x₁ x₂`.
pub fn rps_trajectory(
    t: Rational,
    a: Rational,
    b: Rational,
    x0: [f64; 3],
    dt: f64,
    steps: usize,
) -> Result<Vec<RpsTrajectoryPoint>> {
    let game = cyclic_rps(t, a, b)?;
    let center = rps_center()?;
    let coeff = rps_kl_deriv_coeff(t, a, b)?.to_f64();
    let raw = integrate_replicator_rk4(&game, &center, &x0, dt, steps)?;
    let center_f64 = [1.0 / 3.0; 3];
    let mut out = Vec::with_capacity(raw.len());
    for pt in raw {
        let state = [pt.state[0], pt.state[1], pt.state[2]];
        let dist_sq = rps_dist_sq_f64(state);
        let kl = kl_div(&center_f64, &state)?;
        out.push(RpsTrajectoryPoint {
            t: pt.t,
            state,
            kl_div: kl,
            kl_deriv: coeff * dist_sq,
            dist_sq,
            product: state[0] * state[1] * state[2],
        });
    }
    Ok(out)
}
