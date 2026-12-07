//! Finite normal-form games, mixed strategies, best responses, 2×2 Nash equilibria,
//! and exact zero-sum minimax values matching `Games/Core.lean`.
//!
//! Players are individuals with finite pure action spaces and exact rational payoffs.

use crate::{Error, Rational, RationalMatrix, Result};

/// A mixed strategy on a finite action space: nonnegative rational probabilities summing to `1`.
///
/// Mirrors `Games.Core.MixedStrategy`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MixedStrategy {
    probs: Vec<Rational>,
}

impl MixedStrategy {
    /// Construct a mixed strategy after validating nonemptiness, nonnegativity, and unit sum.
    pub fn new(probs: Vec<Rational>) -> Result<Self> {
        if probs.is_empty() {
            return Err(Error::InvalidInput(
                "mixed strategy must have at least one action".into(),
            ));
        }
        let mut sum = Rational::ZERO;
        for &p in &probs {
            if p < Rational::ZERO {
                return Err(Error::InvalidInput(
                    "mixed strategy probabilities must be nonnegative".into(),
                ));
            }
            sum = sum.checked_add(p)?;
        }
        if sum != Rational::ONE {
            return Err(Error::InvalidInput(format!(
                "mixed strategy probabilities must sum to 1, got {sum}"
            )));
        }
        Ok(Self { probs })
    }

    /// Pure strategy playing `action` with probability `1` out of `len` actions.
    ///
    /// Mirrors `Games.Core.MixedStrategy.pure`.
    pub fn pure(len: usize, action: usize) -> Result<Self> {
        if len == 0 || action >= len {
            return Err(Error::InvalidInput(format!(
                "pure action {action} out of bounds for action space of size {len}"
            )));
        }
        let mut probs = vec![Rational::ZERO; len];
        probs[action] = Rational::ONE;
        Ok(Self { probs })
    }

    /// Two-action Bernoulli mixture playing action `0` with probability `p0` and `1` with `1 - p0`.
    ///
    /// Mirrors `Games.Core.MixedStrategy.bernoulli`.
    pub fn bernoulli(p0: Rational) -> Result<Self> {
        if p0 < Rational::ZERO || p0 > Rational::ONE {
            return Err(Error::InvalidInput(format!(
                "bernoulli probability must lie in [0, 1], got {p0}"
            )));
        }
        let p1 = Rational::ONE.checked_sub(p0)?;
        Ok(Self {
            probs: vec![p0, p1],
        })
    }

    /// Uniform mixture assigning `1 / len` to each action.
    pub fn uniform(len: usize) -> Result<Self> {
        if len == 0 {
            return Err(Error::InvalidInput(
                "uniform strategy requires at least one action".into(),
            ));
        }
        let denom =
            i128::try_from(len).map_err(|_| Error::ArithmeticOverflow("MixedStrategy::uniform"))?;
        let w = Rational::new(1, denom)?;
        Ok(Self {
            probs: vec![w; len],
        })
    }

    /// Borrow the underlying probability weights.
    #[must_use]
    pub fn probs(&self) -> &[Rational] {
        &self.probs
    }

    /// Number of pure actions in the strategy's support space.
    #[must_use]
    pub fn len(&self) -> usize {
        self.probs.len()
    }

    /// Always `false` for a valid strategy, provided alongside [`Self::len`].
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.probs.is_empty()
    }

    /// Returns `true` iff every pure action has strictly positive probability.
    ///
    /// Mirrors `Games.Core.MixedStrategy.IsInterior`.
    #[must_use]
    pub fn is_interior(&self) -> bool {
        self.probs.iter().all(|&p| p > Rational::ZERO)
    }

    /// Returns `true` iff some single pure action has probability `1`.
    #[must_use]
    pub fn is_pure(&self) -> bool {
        self.probs.contains(&Rational::ONE)
    }

    /// Convert all probability weights to `f64`.
    #[must_use]
    pub fn to_f64(&self) -> Vec<f64> {
        self.probs.iter().map(|p| p.to_f64()).collect()
    }
}

/// Pure-action payoff `(M q)_i = ∑_j M_{i,j} q_j` to row action `row` against column mixture `q`.
///
/// Mirrors `Games.Core.rowPayoff`.
pub fn row_payoff(
    matrix: &RationalMatrix,
    row: usize,
    col_mix: &MixedStrategy,
) -> Result<Rational> {
    if row >= matrix.rows() {
        return Err(Error::InvalidInput(format!(
            "row index {row} out of bounds for {} rows",
            matrix.rows()
        )));
    }
    if col_mix.len() != matrix.cols() {
        return Err(Error::DimensionMismatch(format!(
            "expected {} column actions, got {}",
            matrix.cols(),
            col_mix.len()
        )));
    }
    let mut total = Rational::ZERO;
    for (j, &qj) in col_mix.probs().iter().enumerate() {
        let term = matrix.get(row, j)?.checked_mul(qj)?;
        total = total.checked_add(term)?;
    }
    Ok(total)
}

/// Pure-action payoff `(pᵀ M)_j = ∑_i p_i M_{i,j}` to column action `col` against row mixture `p`.
///
/// Mirrors `Games.Core.colPayoff`.
pub fn col_payoff(
    matrix: &RationalMatrix,
    row_mix: &MixedStrategy,
    col: usize,
) -> Result<Rational> {
    if col >= matrix.cols() {
        return Err(Error::InvalidInput(format!(
            "column index {col} out of bounds for {} columns",
            matrix.cols()
        )));
    }
    if row_mix.len() != matrix.rows() {
        return Err(Error::DimensionMismatch(format!(
            "expected {} row actions, got {}",
            matrix.rows(),
            row_mix.len()
        )));
    }
    let mut total = Rational::ZERO;
    for (i, &pi) in row_mix.probs().iter().enumerate() {
        let term = pi.checked_mul(matrix.get(i, col)?)?;
        total = total.checked_add(term)?;
    }
    Ok(total)
}

/// Bilinear expected payoff `pᵀ M q = ∑_i ∑_j p_i M_{i,j} q_j`.
///
/// Mirrors `Games.Core.bilinearPayoff`.
pub fn bilinear_payoff(
    matrix: &RationalMatrix,
    row_mix: &MixedStrategy,
    col_mix: &MixedStrategy,
) -> Result<Rational> {
    if row_mix.len() != matrix.rows() {
        return Err(Error::DimensionMismatch(format!(
            "expected {} row actions, got {}",
            matrix.rows(),
            row_mix.len()
        )));
    }
    if col_mix.len() != matrix.cols() {
        return Err(Error::DimensionMismatch(format!(
            "expected {} column actions, got {}",
            matrix.cols(),
            col_mix.len()
        )));
    }
    let mut total = Rational::ZERO;
    for (i, &pi) in row_mix.probs().iter().enumerate() {
        let r = row_payoff(matrix, i, col_mix)?;
        total = total.checked_add(pi.checked_mul(r)?)?;
    }
    Ok(total)
}

/// A finite two-player bimatrix game between two individuals with payoff matrices `u1` and `u2`.
///
/// Mirrors `Games.Core.BimatrixGame`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BimatrixGame {
    u1: RationalMatrix,
    u2: RationalMatrix,
}

impl BimatrixGame {
    /// Construct a bimatrix game after checking matching positive dimensions.
    pub fn new(u1: RationalMatrix, u2: RationalMatrix) -> Result<Self> {
        if u1.rows() == 0 || u1.cols() == 0 {
            return Err(Error::InvalidInput(
                "bimatrix game must have positive dimensions".into(),
            ));
        }
        if u1.rows() != u2.rows() || u1.cols() != u2.cols() {
            return Err(Error::InvalidInput(format!(
                "bimatrix payoff matrices must share dimensions, got {}x{} and {}x{}",
                u1.rows(),
                u1.cols(),
                u2.rows(),
                u2.cols()
            )));
        }
        Ok(Self { u1, u2 })
    }

    /// Number of pure actions for the row individual.
    #[must_use]
    pub const fn rows(&self) -> usize {
        self.u1.rows()
    }

    /// Number of pure actions for the column individual.
    #[must_use]
    pub const fn cols(&self) -> usize {
        self.u1.cols()
    }

    /// Row individual's payoff matrix.
    #[must_use]
    pub const fn u1(&self) -> &RationalMatrix {
        &self.u1
    }

    /// Column individual's payoff matrix.
    #[must_use]
    pub const fn u2(&self) -> &RationalMatrix {
        &self.u2
    }

    /// Expected payoff `pᵀ u₁ q` to the row individual.
    pub fn row_expected_payoff(
        &self,
        row_mix: &MixedStrategy,
        col_mix: &MixedStrategy,
    ) -> Result<Rational> {
        bilinear_payoff(&self.u1, row_mix, col_mix)
    }

    /// Expected payoff `pᵀ u₂ q` to the column individual.
    pub fn col_expected_payoff(
        &self,
        row_mix: &MixedStrategy,
        col_mix: &MixedStrategy,
    ) -> Result<Rational> {
        bilinear_payoff(&self.u2, row_mix, col_mix)
    }

    /// Vector of pure row payoffs `(u₁ q)_i` for every row action `i`.
    pub fn row_pure_payoffs(&self, col_mix: &MixedStrategy) -> Result<Vec<Rational>> {
        (0..self.rows())
            .map(|i| row_payoff(&self.u1, i, col_mix))
            .collect()
    }

    /// Vector of pure column payoffs `(pᵀ u₂)_j` for every column action `j`.
    pub fn col_pure_payoffs(&self, row_mix: &MixedStrategy) -> Result<Vec<Rational>> {
        (0..self.cols())
            .map(|j| col_payoff(&self.u2, row_mix, j))
            .collect()
    }

    /// Check whether `row_mix` is a best response to `col_mix`.
    ///
    /// Uses the support / pure-action characterization `isRowBestResponse_iff_forall_pure`.
    pub fn is_row_best_response(
        &self,
        row_mix: &MixedStrategy,
        col_mix: &MixedStrategy,
    ) -> Result<bool> {
        let achieved = self.row_expected_payoff(row_mix, col_mix)?;
        for i in 0..self.rows() {
            if row_payoff(&self.u1, i, col_mix)? > achieved {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Check whether `col_mix` is a best response to `row_mix`.
    ///
    /// Uses `isColBestResponse_iff_forall_pure`.
    pub fn is_col_best_response(
        &self,
        row_mix: &MixedStrategy,
        col_mix: &MixedStrategy,
    ) -> Result<bool> {
        let achieved = self.col_expected_payoff(row_mix, col_mix)?;
        for j in 0..self.cols() {
            if col_payoff(&self.u2, row_mix, j)? > achieved {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Check whether `(row_mix, col_mix)` is a mixed-strategy Nash equilibrium.
    ///
    /// Mirrors `Games.Core.BimatrixGame.IsNash`.
    pub fn is_nash(&self, row_mix: &MixedStrategy, col_mix: &MixedStrategy) -> Result<bool> {
        Ok(self.is_row_best_response(row_mix, col_mix)?
            && self.is_col_best_response(row_mix, col_mix)?)
    }

    /// Check whether pure profile `(row, col)` is a pure-strategy Nash equilibrium.
    ///
    /// Mirrors `Games.Core.BimatrixGame.IsPureNash`.
    pub fn is_pure_nash(&self, row: usize, col: usize) -> Result<bool> {
        if row >= self.rows() || col >= self.cols() {
            return Err(Error::InvalidInput(format!(
                "pure profile ({row}, {col}) out of bounds for {}x{} game",
                self.rows(),
                self.cols()
            )));
        }
        let u1_ij = self.u1.get(row, col)?;
        for i in 0..self.rows() {
            if self.u1.get(i, col)? > u1_ij {
                return Ok(false);
            }
        }
        let u2_ij = self.u2.get(row, col)?;
        for j in 0..self.cols() {
            if self.u2.get(row, j)? > u2_ij {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A symmetric two-player finite game with payoff matrix `M`: action `i` against `j` earns `M_{i,j}`.
///
/// Mirrors `Games.Core.SymmetricGame`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymmetricGame {
    payoff: RationalMatrix,
}

impl SymmetricGame {
    /// Construct a symmetric game from a nonempty square payoff matrix.
    pub fn new(payoff: RationalMatrix) -> Result<Self> {
        if payoff.rows() == 0 || payoff.rows() != payoff.cols() {
            return Err(Error::InvalidInput(format!(
                "symmetric game requires a nonempty square matrix, got {}x{}",
                payoff.rows(),
                payoff.cols()
            )));
        }
        Ok(Self { payoff })
    }

    /// Number of pure strategies.
    #[must_use]
    pub const fn dim(&self) -> usize {
        self.payoff.rows()
    }

    /// Underlying payoff matrix.
    #[must_use]
    pub const fn payoff(&self) -> &RationalMatrix {
        &self.payoff
    }

    /// View this symmetric game as a bimatrix game `(M, Mᵀ)`.
    ///
    /// Mirrors `Games.Core.SymmetricGame.toBimatrix`.
    pub fn to_bimatrix(&self) -> Result<BimatrixGame> {
        BimatrixGame::new(self.payoff.clone(), self.payoff.transpose())
    }

    /// Expected payoff `pᵀ M q` to strategy `p` playing against `q`.
    pub fn expected_payoff(&self, p: &MixedStrategy, q: &MixedStrategy) -> Result<Rational> {
        bilinear_payoff(&self.payoff, p, q)
    }

    /// Pure-action payoff `(M q)_i` against population state `q`.
    pub fn pure_payoff(&self, i: usize, q: &MixedStrategy) -> Result<Rational> {
        row_payoff(&self.payoff, i, q)
    }

    /// Check whether `p` is a symmetric Nash equilibrium (`p` is a best response to `p`).
    ///
    /// Mirrors `Games.Core.SymmetricGame.IsSymmetricNash`.
    pub fn is_symmetric_nash(&self, p: &MixedStrategy) -> Result<bool> {
        let achieved = self.expected_payoff(p, p)?;
        for i in 0..self.dim() {
            if self.pure_payoff(i, p)? > achieved {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Returns `true` iff `M_{i,j} == M_{j,i}` for all `i, j` (doubly symmetric / partnership game).
    #[must_use]
    pub fn is_doubly_symmetric(&self) -> bool {
        let n = self.dim();
        for i in 0..n {
            for j in (i + 1)..n {
                if self.payoff.get(i, j).ok() != self.payoff.get(j, i).ok() {
                    return false;
                }
            }
        }
        true
    }

    /// Returns `true` iff every payoff entry is strictly positive (`M_{i,j} > 0`).
    #[must_use]
    pub fn is_strictly_positive(&self) -> bool {
        self.payoff.data().iter().all(|&v| v > Rational::ZERO)
    }
}

/// An exact Nash equilibrium of a two-player bimatrix game.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NashEquilibrium {
    /// Row individual's equilibrium mixed strategy.
    pub row: MixedStrategy,
    /// Column individual's equilibrium mixed strategy.
    pub col: MixedStrategy,
    /// Equilibrium expected payoff to the row individual.
    pub row_payoff: Rational,
    /// Equilibrium expected payoff to the column individual.
    pub col_payoff: Rational,
    /// `true` when both equilibrium strategies are point masses.
    pub is_pure: bool,
}

fn build_nash(
    game: &BimatrixGame,
    row: MixedStrategy,
    col: MixedStrategy,
) -> Result<NashEquilibrium> {
    let row_payoff = game.row_expected_payoff(&row, &col)?;
    let col_payoff = game.col_expected_payoff(&row, &col)?;
    let is_pure = row.is_pure() && col.is_pure();
    Ok(NashEquilibrium {
        row,
        col,
        row_payoff,
        col_payoff,
        is_pure,
    })
}

/// Compute the unique completely-mixed indifference candidate of a 2×2 bimatrix game, if one exists.
fn indifference_mixed_2x2(game: &BimatrixGame) -> Result<Option<NashEquilibrium>> {
    let u1 = game.u1();
    let u2 = game.u2();
    let a0 = u1.get(0, 0)?.checked_sub(u1.get(1, 0)?)?;
    let a1 = u1.get(1, 1)?.checked_sub(u1.get(0, 1)?)?;
    let b0 = u2.get(0, 0)?.checked_sub(u2.get(0, 1)?)?;
    let b1 = u2.get(1, 1)?.checked_sub(u2.get(1, 0)?)?;
    let denom_a = a0.checked_add(a1)?;
    let denom_b = b0.checked_add(b1)?;
    if denom_a.is_zero() || denom_b.is_zero() {
        return Ok(None);
    }
    let q0 = a1.checked_div(denom_a)?;
    let p0 = b1.checked_div(denom_b)?;
    if p0 > Rational::ZERO && p0 < Rational::ONE && q0 > Rational::ZERO && q0 < Rational::ONE {
        let p = MixedStrategy::bernoulli(p0)?;
        let q = MixedStrategy::bernoulli(q0)?;
        if game.is_nash(&p, &q)? {
            return Ok(Some(build_nash(game, p, q)?));
        }
    }
    Ok(None)
}

/// Constructive Nash equilibrium for any 2×2 bimatrix game matching `bimatrix_2x2_exists_nash`.
///
/// Checks pure profiles in order `(0,0), (0,1), (1,0), (1,1)` and otherwise returns the unique
/// strictly-mixed indifference equilibrium `p0 = b1 / (b0 + b1)`, `q0 = a1 / (a0 + a1)`.
pub fn canonical_2x2_nash(game: &BimatrixGame) -> Result<NashEquilibrium> {
    if game.rows() != 2 || game.cols() != 2 {
        return Err(Error::InvalidInput(format!(
            "canonical_2x2_nash requires a 2x2 game, got {}x{}",
            game.rows(),
            game.cols()
        )));
    }
    for (i, j) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        if game.is_pure_nash(i, j)? {
            let p = MixedStrategy::pure(2, i)?;
            let q = MixedStrategy::pure(2, j)?;
            return build_nash(game, p, q);
        }
    }
    indifference_mixed_2x2(game)?.ok_or_else(|| {
        Error::InvalidInput("unexpected failure constructing 2x2 mixed Nash equilibrium".into())
    })
}

/// Enumerate all pure Nash equilibria and any isolated completely-mixed Nash equilibrium of a
/// 2×2 bimatrix game.
///
/// Nondegenerate 2×2 games have 1 or 3 equilibria (matching the odd-number property).
pub fn all_2x2_nash(game: &BimatrixGame) -> Result<Vec<NashEquilibrium>> {
    if game.rows() != 2 || game.cols() != 2 {
        return Err(Error::InvalidInput(format!(
            "all_2x2_nash requires a 2x2 game, got {}x{}",
            game.rows(),
            game.cols()
        )));
    }
    let mut out = Vec::new();
    for (i, j) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
        if game.is_pure_nash(i, j)? {
            let p = MixedStrategy::pure(2, i)?;
            let q = MixedStrategy::pure(2, j)?;
            out.push(build_nash(game, p, q)?);
        }
    }
    if let Some(mixed) = indifference_mixed_2x2(game)? {
        out.push(mixed);
    }
    Ok(out)
}

/// A finite two-player zero-sum game (`u₂ = -u₁`) where the row individual maximizes `payoff`
/// and the column individual minimizes `payoff`.
///
/// Mirrors `Games.Core.ZeroSumGame`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ZeroSumGame {
    payoff: RationalMatrix,
}

/// Exact saddle-point solution `(p*, q*, v)` of a finite zero-sum game.
///
/// Satisfies `pᵀ M q* ≤ v ≤ (p*)ᵀ M q` for all mixed strategies `p, q`
/// (`Games.Core.ZeroSumGame.minimax`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MinimaxSolution {
    /// Optimal (maximin) mixed strategy for the row individual.
    pub row: MixedStrategy,
    /// Optimal (minimax) mixed strategy for the column individual.
    pub col: MixedStrategy,
    /// Exact game value `v = (p*)ᵀ M q*`.
    pub value: Rational,
}

impl ZeroSumGame {
    /// Construct a finite nonempty zero-sum game.
    pub fn new(payoff: RationalMatrix) -> Result<Self> {
        if payoff.rows() == 0 || payoff.cols() == 0 {
            return Err(Error::InvalidInput(
                "zero-sum game must have positive dimensions".into(),
            ));
        }
        Ok(Self { payoff })
    }

    /// Number of row actions.
    #[must_use]
    pub const fn rows(&self) -> usize {
        self.payoff.rows()
    }

    /// Number of column actions.
    #[must_use]
    pub const fn cols(&self) -> usize {
        self.payoff.cols()
    }

    /// Underlying payoff matrix.
    #[must_use]
    pub const fn payoff(&self) -> &RationalMatrix {
        &self.payoff
    }

    /// View this zero-sum game as a bimatrix game `(M, -M)`.
    ///
    /// Mirrors `Games.Core.ZeroSumGame.toBimatrix`.
    pub fn to_bimatrix(&self) -> Result<BimatrixGame> {
        let neg_data: Vec<Rational> = self
            .payoff
            .data()
            .iter()
            .map(|&v| v.checked_neg())
            .collect::<Result<_>>()?;
        let u2 = RationalMatrix::from_row_major(self.rows(), self.cols(), neg_data)?;
        BimatrixGame::new(self.payoff.clone(), u2)
    }

    /// Compute an exact rational saddle point `(p*, q*)` and minimax value `v`.
    ///
    /// Shifts the matrix by `c ≥ 0` so `M' = M + c ≥ 1` everywhere, solves the exact rational
    /// LP `maximize 1ᵀ z` subject to `M' z ≤ 1, z ≥ 0` via the simplex method with Bland's
    /// anti-cycling rule, extracts primal `q*` and dual `p*`, shifts `v = v' - c`, and verifies
    /// the exact saddle-point inequalities `row_payoff(M, i, q*) ≤ v ≤ col_payoff(M, p*, j)`.
    pub fn minimax(&self) -> Result<MinimaxSolution> {
        let m = self.rows();
        let n = self.cols();
        let mut min_entry = self.payoff.get(0, 0)?;
        for &v in self.payoff.data() {
            if v < min_entry {
                min_entry = v;
            }
        }
        let shift = if min_entry <= Rational::ZERO {
            Rational::ONE.checked_sub(min_entry)?
        } else {
            Rational::ZERO
        };

        // Tableau dimensions: (m + 1) rows × (n + m + 1) columns.
        // Columns 0..n: z_0..z_{n-1}; columns n..n+m: slack s_0..s_{m-1}; column n+m: RHS.
        let total_vars = n + m;
        let rhs_col = total_vars;
        let mut tableau = vec![vec![Rational::ZERO; total_vars + 1]; m + 1];
        let mut basis = vec![0usize; m];

        for (i, row) in tableau.iter_mut().enumerate().take(m) {
            for (j, cell) in row.iter_mut().enumerate().take(n) {
                *cell = self.payoff.get(i, j)?.checked_add(shift)?;
            }
            row[n + i] = Rational::ONE;
            row[rhs_col] = Rational::ONE;
            basis[i] = n + i;
        }
        for cell in tableau[m].iter_mut().take(n) {
            *cell = Rational::from_int(-1);
        }

        // Simplex iterations with Bland's rule (finite termination guaranteed since feasible set
        // is compact and nonempty).
        let max_iters = 10_000usize;
        let mut converged = false;
        for _ in 0..max_iters {
            // Entering variable: smallest index with negative reduced cost in objective row.
            let entering = tableau[m]
                .iter()
                .take(total_vars)
                .position(|&v| v < Rational::ZERO);
            let Some(enter_col) = entering else {
                converged = true;
                break;
            };

            // Leaving row: minimum ratio rhs / coeff for coeff > 0, ties broken by smallest basis[i].
            let mut leaving: Option<(usize, Rational)> = None;
            for i in 0..m {
                let coeff = tableau[i][enter_col];
                if coeff > Rational::ZERO {
                    let ratio = tableau[i][rhs_col].checked_div(coeff)?;
                    let take = match leaving {
                        None => true,
                        Some((best_row, best_ratio)) => {
                            ratio < best_ratio
                                || (ratio == best_ratio && basis[i] < basis[best_row])
                        }
                    };
                    if take {
                        leaving = Some((i, ratio));
                    }
                }
            }
            let Some((leave_row, _)) = leaving else {
                return Err(Error::InvalidInput(
                    "zero-sum simplex encountered unbounded pivot".into(),
                ));
            };

            // Pivot on (leave_row, enter_col).
            let pivot = tableau[leave_row][enter_col];
            for cell in &mut tableau[leave_row] {
                *cell = cell.checked_div(pivot)?;
            }
            let pivot_row = tableau[leave_row].clone();
            for (r, row) in tableau.iter_mut().enumerate() {
                if r == leave_row {
                    continue;
                }
                let factor = row[enter_col];
                if !factor.is_zero() {
                    for (cell, &p_val) in row.iter_mut().zip(pivot_row.iter()) {
                        let sub = factor.checked_mul(p_val)?;
                        *cell = cell.checked_sub(sub)?;
                    }
                }
            }
            basis[leave_row] = enter_col;
        }
        if !converged {
            return Err(Error::InvalidInput(
                "zero-sum simplex exceeded iteration limit".into(),
            ));
        }

        let obj = tableau[m][rhs_col];
        if obj <= Rational::ZERO {
            return Err(Error::InvalidInput(
                "zero-sum simplex produced non-positive shifted objective".into(),
            ));
        }
        let v_shifted = Rational::ONE.checked_div(obj)?;
        let value = v_shifted.checked_sub(shift)?;

        // Primal column strategy q* = v_shifted * z*.
        let mut q_probs = vec![Rational::ZERO; n];
        for i in 0..m {
            if basis[i] < n {
                q_probs[basis[i]] = tableau[i][rhs_col].checked_mul(v_shifted)?;
            }
        }
        let col = MixedStrategy::new(q_probs)?;

        // Dual row strategy p* = v_shifted * y*, where y*_i = tableau[m][n + i].
        let mut p_probs = Vec::with_capacity(m);
        for i in 0..m {
            p_probs.push(tableau[m][n + i].checked_mul(v_shifted)?);
        }
        let row = MixedStrategy::new(p_probs)?;

        // Exact certificate check: ∀ i, (M q*)_i ≤ v and ∀ j, v ≤ ((p*)ᵀ M)_j.
        for i in 0..m {
            if row_payoff(&self.payoff, i, &col)? > value {
                return Err(Error::InvalidInput(
                    "zero-sum certificate violation on row payoff".into(),
                ));
            }
        }
        for j in 0..n {
            if col_payoff(&self.payoff, &row, j)? < value {
                return Err(Error::InvalidInput(
                    "zero-sum certificate violation on column payoff".into(),
                ));
            }
        }

        Ok(MinimaxSolution { row, col, value })
    }
}
