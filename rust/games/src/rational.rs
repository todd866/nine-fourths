//! Exact rational (`ℚ`) and Gaussian rational (`ℚ[i]`) estimators matching
//! `Unification.NeuroMeasure` computable definitions bit-for-bit.
//!
//! Every [`Rational`] is stored in canonical reduced form `(num, den)` with `den > 0`
//! and `gcd(|num|, den) = 1`. All arithmetic uses checked `i128` operations so overflow
//! returns [`EstimatorError::ArithmeticOverflow`] instead of panicking or wrapping.

use std::cmp::Ordering;
use std::fmt;

use crate::error::{EstimatorError, Result};

/// Canonical reduced rational number `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rational {
    num: i128,
    den: i128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Rational {
    /// Rational zero `0 / 1`.
    pub const ZERO: Self = Self { num: 0, den: 1 };
    /// Rational one `1 / 1`.
    pub const ONE: Self = Self { num: 1, den: 1 };

    /// Construct a canonical reduced rational `num / den`.
    ///
    /// Returns [`EstimatorError::InvalidInput`] if `den == 0` or
    /// [`EstimatorError::ArithmeticOverflow`] if negation overflows `i128`.
    pub fn new(num: i128, den: i128) -> Result<Self> {
        if den == 0 {
            return Err(EstimatorError::InvalidInput(
                "rational denominator must be nonzero".to_string(),
            ));
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let (n, d) = if den < 0 {
            let neg_n = num
                .checked_neg()
                .ok_or(EstimatorError::ArithmeticOverflow("Rational::new neg num"))?;
            let neg_d = den
                .checked_neg()
                .ok_or(EstimatorError::ArithmeticOverflow("Rational::new neg den"))?;
            (neg_n, neg_d)
        } else {
            (num, den)
        };
        let g = gcd_u128(n.unsigned_abs(), d.unsigned_abs());
        let g_i = i128::try_from(g)
            .map_err(|_| EstimatorError::ArithmeticOverflow("Rational::new gcd"))?;
        Ok(Self {
            num: n / g_i,
            den: d / g_i,
        })
    }

    /// Construct a rational integer `n / 1`.
    pub const fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    /// Numerator in canonical reduced form.
    pub const fn num(self) -> i128 {
        self.num
    }

    /// Strictly positive denominator in canonical reduced form.
    pub const fn den(self) -> i128 {
        self.den
    }

    /// Returns `true` when this rational equals zero.
    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    /// Checked negation `-self`.
    pub fn checked_neg(self) -> Result<Self> {
        let num = self
            .num
            .checked_neg()
            .ok_or(EstimatorError::ArithmeticOverflow("Rational::checked_neg"))?;
        Ok(Self { num, den: self.den })
    }

    /// Checked addition `self + rhs`.
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        let g = gcd_u128(self.den.unsigned_abs(), rhs.den.unsigned_abs());
        let g_i = i128::try_from(g)
            .map_err(|_| EstimatorError::ArithmeticOverflow("Rational::checked_add gcd"))?;
        let d1 = self.den / g_i;
        let d2 = rhs.den / g_i;
        let lhs_term = self
            .num
            .checked_mul(d2)
            .ok_or(EstimatorError::ArithmeticOverflow(
                "Rational::checked_add lhs",
            ))?;
        let rhs_term = rhs
            .num
            .checked_mul(d1)
            .ok_or(EstimatorError::ArithmeticOverflow(
                "Rational::checked_add rhs",
            ))?;
        let num = lhs_term
            .checked_add(rhs_term)
            .ok_or(EstimatorError::ArithmeticOverflow(
                "Rational::checked_add sum",
            ))?;
        let den = self
            .den
            .checked_mul(d2)
            .ok_or(EstimatorError::ArithmeticOverflow(
                "Rational::checked_add den",
            ))?;
        Self::new(num, den)
    }

    /// Checked subtraction `self - rhs`.
    pub fn checked_sub(self, rhs: Self) -> Result<Self> {
        self.checked_add(rhs.checked_neg()?)
    }

    /// Checked multiplication `self * rhs` with cross-cancellation before multiplying.
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den.unsigned_abs());
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den.unsigned_abs());
        let g1_i = i128::try_from(g1)
            .map_err(|_| EstimatorError::ArithmeticOverflow("Rational::checked_mul g1"))?;
        let g2_i = i128::try_from(g2)
            .map_err(|_| EstimatorError::ArithmeticOverflow("Rational::checked_mul g2"))?;
        let num = (self.num / g1_i).checked_mul(rhs.num / g2_i).ok_or(
            EstimatorError::ArithmeticOverflow("Rational::checked_mul num"),
        )?;
        let den = (self.den / g2_i).checked_mul(rhs.den / g1_i).ok_or(
            EstimatorError::ArithmeticOverflow("Rational::checked_mul den"),
        )?;
        Self::new(num, den)
    }

    /// Checked division `self / rhs`. Returns [`EstimatorError::Degenerate`] if `rhs == 0`.
    pub fn checked_div(self, rhs: Self) -> Result<Self> {
        if rhs.is_zero() {
            return Err(EstimatorError::Degenerate("division by zero rational"));
        }
        let inv = Self::new(rhs.den, rhs.num)?;
        self.checked_mul(inv)
    }

    /// Total division matching Lean's `ℚ` convention (`x / 0 = 0`).
    pub fn lean_div(self, rhs: Self) -> Result<Self> {
        if rhs.is_zero() {
            Ok(Self::ZERO)
        } else {
            self.checked_div(rhs)
        }
    }

    /// Checked square `self * self`.
    pub fn checked_sq(self) -> Result<Self> {
        self.checked_mul(self)
    }

    /// Convert to `f64` as `(num as f64) / (den as f64)`.
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        if let (Some(lhs), Some(rhs)) = (
            self.num.checked_mul(other.den),
            other.num.checked_mul(self.den),
        ) {
            return lhs.cmp(&rhs);
        }
        // Fallback for extreme 128-bit values via continued-fraction / f64 sign-safe comparison.
        let sign_cmp = self.num.signum().cmp(&other.num.signum());
        if sign_cmp != Ordering::Equal {
            return sign_cmp;
        }
        // Both have the same sign and nonzero denominators; compare unsigned 256-bit products.
        let (lh_hi, lh_lo) = mul_u128_wide(self.num.unsigned_abs(), other.den.unsigned_abs());
        let (rh_hi, rh_lo) = mul_u128_wide(other.num.unsigned_abs(), self.den.unsigned_abs());
        let mag_cmp = (lh_hi, lh_lo).cmp(&(rh_hi, rh_lo));
        if self.num < 0 {
            mag_cmp.reverse()
        } else {
            mag_cmp
        }
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let a_lo = a & 0xFFFF_FFFF_FFFF_FFFF;
    let a_hi = a >> 64;
    let b_lo = b & 0xFFFF_FFFF_FFFF_FFFF;
    let b_hi = b >> 64;

    let ll = a_lo * b_lo;
    let lh = a_lo * b_hi;
    let hl = a_hi * b_lo;
    let hh = a_hi * b_hi;

    let mid = (ll >> 64) + (lh & 0xFFFF_FFFF_FFFF_FFFF) + (hl & 0xFFFF_FFFF_FFFF_FFFF);
    let hi = hh + (lh >> 64) + (hl >> 64) + (mid >> 64);
    let lo = (ll & 0xFFFF_FFFF_FFFF_FFFF) | (mid << 64);
    (hi, lo)
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// Computable Gaussian rational `re + i * im ∈ ℚ[i]`, matching `Unification.NeuroMeasure.QComplex`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct QComplex {
    /// Real part in `ℚ`.
    pub re: Rational,
    /// Imaginary part in `ℚ`.
    pub im: Rational,
}

impl QComplex {
    /// Gaussian rational zero `0 + 0i`.
    pub const ZERO: Self = Self {
        re: Rational::ZERO,
        im: Rational::ZERO,
    };

    /// Construct a Gaussian rational from real and imaginary parts.
    pub const fn new(re: Rational, im: Rational) -> Self {
        Self { re, im }
    }

    /// Embed a rational number into `ℚ[i]`.
    pub const fn of_rat(q: Rational) -> Self {
        Self {
            re: q,
            im: Rational::ZERO,
        }
    }

    /// Complex addition.
    pub fn checked_add(self, rhs: Self) -> Result<Self> {
        Ok(Self {
            re: self.re.checked_add(rhs.re)?,
            im: self.im.checked_add(rhs.im)?,
        })
    }

    /// Complex multiplication `(a + bi)(c + di) = (ac - bd) + (ad + bc)i`.
    pub fn checked_mul(self, rhs: Self) -> Result<Self> {
        let re = self
            .re
            .checked_mul(rhs.re)?
            .checked_sub(self.im.checked_mul(rhs.im)?)?;
        let im = self
            .re
            .checked_mul(rhs.im)?
            .checked_add(self.im.checked_mul(rhs.re)?)?;
        Ok(Self { re, im })
    }

    /// Complex conjugation `a - bi`.
    pub fn checked_conj(self) -> Result<Self> {
        Ok(Self {
            re: self.re,
            im: self.im.checked_neg()?,
        })
    }

    /// Scalar multiplication by a rational `c`.
    pub fn checked_smul(self, c: Rational) -> Result<Self> {
        Ok(Self {
            re: c.checked_mul(self.re)?,
            im: c.checked_mul(self.im)?,
        })
    }

    /// Squared modulus `re² + im² ∈ ℚ`.
    pub fn norm_sq(self) -> Result<Rational> {
        self.re.checked_sq()?.checked_add(self.im.checked_sq()?)
    }
}

/// Exact row-major matrix over `ℚ` mirroring `Matrix (Fin M) (Fin N) ℚ` in Lean.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RationalMatrix {
    rows: usize,
    cols: usize,
    data: Vec<Rational>,
}

impl RationalMatrix {
    /// Construct a `rows × cols` rational matrix from row-major data.
    pub fn from_row_major(rows: usize, cols: usize, data: Vec<Rational>) -> Result<Self> {
        let expected = rows
            .checked_mul(cols)
            .ok_or(EstimatorError::ArithmeticOverflow(
                "RationalMatrix dimensions",
            ))?;
        if data.len() != expected {
            return Err(EstimatorError::DimensionMismatch(format!(
                "expected {expected} entries for {rows}x{cols} matrix, got {}",
                data.len()
            )));
        }
        Ok(Self { rows, cols, data })
    }

    /// Construct from nested row slices.
    pub fn from_rows(rows_data: &[Vec<Rational>]) -> Result<Self> {
        let rows = rows_data.len();
        if rows == 0 {
            return Ok(Self {
                rows: 0,
                cols: 0,
                data: Vec::new(),
            });
        }
        let cols = rows_data[0].len();
        let mut data = Vec::with_capacity(rows.saturating_mul(cols));
        for (r, row) in rows_data.iter().enumerate() {
            if row.len() != cols {
                return Err(EstimatorError::DimensionMismatch(format!(
                    "row {r} has length {}, expected {cols}",
                    row.len()
                )));
            }
            data.extend_from_slice(row);
        }
        Ok(Self { rows, cols, data })
    }

    /// Number of rows.
    pub const fn rows(&self) -> usize {
        self.rows
    }

    /// Number of columns.
    pub const fn cols(&self) -> usize {
        self.cols
    }

    /// Element access at `(r, c)`.
    pub fn get(&self, r: usize, c: usize) -> Result<Rational> {
        if r >= self.rows || c >= self.cols {
            return Err(EstimatorError::DimensionMismatch(format!(
                "index ({r}, {c}) out of bounds for {}x{} matrix",
                self.rows, self.cols
            )));
        }
        Ok(self.data[r * self.cols + c])
    }

    /// Row-major entries slice.
    pub fn data(&self) -> &[Rational] {
        &self.data
    }

    /// Matrix transpose `Aᵀ`.
    pub fn transpose(&self) -> Self {
        let mut out = vec![Rational::ZERO; self.rows * self.cols];
        for r in 0..self.rows {
            for c in 0..self.cols {
                out[c * self.rows + r] = self.data[r * self.cols + c];
            }
        }
        Self {
            rows: self.cols,
            cols: self.rows,
            data: out,
        }
    }

    /// Exact matrix multiplication `self * rhs`.
    pub fn checked_mul(&self, rhs: &Self) -> Result<Self> {
        if self.cols != rhs.rows {
            return Err(EstimatorError::DimensionMismatch(format!(
                "cannot multiply {}x{} by {}x{}",
                self.rows, self.cols, rhs.rows, rhs.cols
            )));
        }
        let mut out = vec![Rational::ZERO; self.rows * rhs.cols];
        for i in 0..self.rows {
            for j in 0..rhs.cols {
                let mut acc = Rational::ZERO;
                for k in 0..self.cols {
                    let prod =
                        self.data[i * self.cols + k].checked_mul(rhs.data[k * rhs.cols + j])?;
                    acc = acc.checked_add(prod)?;
                }
                out[i * rhs.cols + j] = acc;
            }
        }
        Ok(Self {
            rows: self.rows,
            cols: rhs.cols,
            data: out,
        })
    }

    /// Exact matrix-vector product `self * x`.
    pub fn checked_mul_vec(&self, x: &[Rational]) -> Result<Vec<Rational>> {
        if self.cols != x.len() {
            return Err(EstimatorError::DimensionMismatch(format!(
                "cannot multiply {}x{} matrix by length-{} vector",
                self.rows,
                self.cols,
                x.len()
            )));
        }
        let mut out = Vec::with_capacity(self.rows);
        for i in 0..self.rows {
            let mut acc = Rational::ZERO;
            for (k, &xk) in x.iter().enumerate() {
                let prod = self.data[i * self.cols + k].checked_mul(xk)?;
                acc = acc.checked_add(prod)?;
            }
            out.push(acc);
        }
        Ok(out)
    }

    /// Scalar multiplication `c • self`.
    pub fn checked_smul(&self, c: Rational) -> Result<Self> {
        let mut data = Vec::with_capacity(self.data.len());
        for &x in &self.data {
            data.push(c.checked_mul(x)?);
        }
        Ok(Self {
            rows: self.rows,
            cols: self.cols,
            data,
        })
    }

    /// Matrix trace `∑_i A_{ii}` (requires square matrix).
    pub fn trace(&self) -> Result<Rational> {
        if self.rows != self.cols {
            return Err(EstimatorError::DimensionMismatch(format!(
                "trace requires square matrix, got {}x{}",
                self.rows, self.cols
            )));
        }
        let mut acc = Rational::ZERO;
        for i in 0..self.rows {
            acc = acc.checked_add(self.data[i * self.cols + i])?;
        }
        Ok(acc)
    }

    /// Squared Frobenius norm `∑_{i,j} A_{ij}²`, matching `Unification.NeuroMeasure.frobNormSqQ`.
    pub fn frob_norm_sq(&self) -> Result<Rational> {
        let mut acc = Rational::ZERO;
        for &x in &self.data {
            acc = acc.checked_add(x.checked_sq()?)?;
        }
        Ok(acc)
    }
}

/// Exact rational participation ratio on a list of eigenvalues, matching
/// `Unification.NeuroMeasure.prListQ` (`(∑ λ_i)² / ∑ λ_i²`, returning `0` if denominator is `0`).
pub fn pr_list_q(lam: &[Rational]) -> Result<Rational> {
    let mut s1 = Rational::ZERO;
    let mut s2 = Rational::ZERO;
    for &x in lam {
        s1 = s1.checked_add(x)?;
        s2 = s2.checked_add(x.checked_sq()?)?;
    }
    s1.checked_sq()?.lean_div(s2)
}

/// Exact rational residual participation ratio, matching
/// `Unification.NeuroMeasure.residualPrListQ` (drops the leading entry `lam[0]`).
pub fn residual_pr_list_q(lam: &[Rational]) -> Result<Rational> {
    match lam.split_first() {
        None => Ok(Rational::ZERO),
        Some((_, tail)) => pr_list_q(tail),
    }
}

/// Exact rational top-mode variance share, matching
/// `Unification.NeuroMeasure.topShareListQ` (`lam[0] / ∑ lam_i`, `0` if empty or zero sum).
pub fn top_share_list_q(lam: &[Rational]) -> Result<Rational> {
    let Some((&head, _)) = lam.split_first() else {
        return Ok(Rational::ZERO);
    };
    let mut s1 = Rational::ZERO;
    for &x in lam {
        s1 = s1.checked_add(x)?;
    }
    head.lean_div(s1)
}

/// Exact rational matrix participation ratio `(tr C)² / tr(C²)`, matching
/// `Unification.NeuroMeasure.prMatrixQ`.
pub fn pr_matrix_q(c: &RationalMatrix) -> Result<Rational> {
    if c.rows() != c.cols() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "pr_matrix_q requires square matrix, got {}x{}",
            c.rows(),
            c.cols()
        )));
    }
    let tr = c.trace()?;
    let c2 = c.checked_mul(c)?;
    let tr2 = c2.trace()?;
    tr.checked_sq()?.lean_div(tr2)
}

/// Column-centering over `ℚ`, matching `Unification.NeuroMeasure.centerColsQ`.
pub fn center_cols_q(x: &RationalMatrix) -> Result<RationalMatrix> {
    let t = x.rows();
    let p = x.cols();
    if t == 0 {
        return Ok(x.clone());
    }
    let inv_t = Rational::new(
        1,
        i128::try_from(t).map_err(|_| EstimatorError::ArithmeticOverflow("center_cols_q T"))?,
    )?;
    let mut means = vec![Rational::ZERO; p];
    for (col, mean_slot) in means.iter_mut().enumerate() {
        let mut s = Rational::ZERO;
        for row in 0..t {
            s = s.checked_add(x.get(row, col)?)?;
        }
        *mean_slot = inv_t.checked_mul(s)?;
    }
    let mut out = Vec::with_capacity(t * p);
    for row in 0..t {
        for (col, &m) in means.iter().enumerate() {
            out.push(x.get(row, col)?.checked_sub(m)?);
        }
    }
    RationalMatrix::from_row_major(t, p, out)
}

/// Unnormalized spatial Gram matrix `Xᵀ X` over `ℚ`, matching `Unification.NeuroMeasure.spatialGramQ`.
pub fn spatial_gram_q(x: &RationalMatrix) -> Result<RationalMatrix> {
    x.transpose().checked_mul(x)
}

/// Unnormalized temporal Gram matrix `X Xᵀ` over `ℚ`, matching `Unification.NeuroMeasure.temporalGramQ`.
pub fn temporal_gram_q(x: &RationalMatrix) -> Result<RationalMatrix> {
    x.checked_mul(&x.transpose())
}

/// Centered rational sample covariance `(1 / T) • (Xcᵀ Xc)`, matching `Unification.NeuroMeasure.sampleCovQ`.
pub fn sample_cov_q(x: &RationalMatrix) -> Result<RationalMatrix> {
    let t = x.rows();
    if t == 0 {
        return Err(EstimatorError::EmptyInput("sample_cov_q requires T >= 1"));
    }
    let xc = center_cols_q(x)?;
    let inv_t = Rational::new(
        1,
        i128::try_from(t).map_err(|_| EstimatorError::ArithmeticOverflow("sample_cov_q T"))?,
    )?;
    spatial_gram_q(&xc)?.checked_smul(inv_t)
}

/// Circular LTI convolution matrix `K_{t,s} = h[(t - s) mod T]`, matching
/// `Unification.NeuroMeasure.circConvMatrixQ`.
pub fn circ_conv_matrix_q(h: &[Rational]) -> Result<RationalMatrix> {
    let t = h.len();
    if t == 0 {
        return Err(EstimatorError::EmptyInput(
            "circ_conv_matrix_q requires nonempty kernel",
        ));
    }
    let mut data = Vec::with_capacity(t * t);
    for row in 0..t {
        for col in 0..t {
            let idx = (row + t - col) % t;
            data.push(h[idx]);
        }
    }
    RationalMatrix::from_row_major(t, t, data)
}

/// Causal finite-horizon LTI convolution matrix `K_{t,s} = h[t - s]` for `s <= t` else `0`,
/// matching `Unification.NeuroMeasure.causalConvMatrixQ`.
pub fn causal_conv_matrix_q(h: &[Rational]) -> Result<RationalMatrix> {
    let t = h.len();
    if t == 0 {
        return Err(EstimatorError::EmptyInput(
            "causal_conv_matrix_q requires nonempty kernel",
        ));
    }
    let mut data = Vec::with_capacity(t * t);
    for row in 0..t {
        for col in 0..t {
            if col <= row {
                data.push(h[row - col]);
            } else {
                data.push(Rational::ZERO);
            }
        }
    }
    RationalMatrix::from_row_major(t, t, data)
}

/// Temporal subsampling matrix selecting rows `indices` from `T` rows, matching
/// `Unification.NeuroMeasure.subsampleMatrixQ`.
pub fn subsample_matrix_q(indices: &[usize], total_rows: usize) -> Result<RationalMatrix> {
    let t_prime = indices.len();
    let mut data = vec![Rational::ZERO; t_prime * total_rows];
    for (r, &idx) in indices.iter().enumerate() {
        if idx >= total_rows {
            return Err(EstimatorError::InvalidInput(format!(
                "subsample index {idx} out of range for T={total_rows}"
            )));
        }
        data[r * total_rows + idx] = Rational::ONE;
    }
    RationalMatrix::from_row_major(t_prime, total_rows, data)
}

/// Split-half rational cross-covariance `(1 / T) • (X₁ᵀ X₂)`, matching
/// `Unification.NeuroMeasure.crossCovQ`.
pub fn cross_cov_q(x1: &RationalMatrix, x2: &RationalMatrix) -> Result<RationalMatrix> {
    if x1.rows() != x2.rows() || x1.cols() != x2.cols() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "cross_cov_q requires equal shapes, got {}x{} and {}x{}",
            x1.rows(),
            x1.cols(),
            x2.rows(),
            x2.cols()
        )));
    }
    if x1.rows() == 0 {
        return Err(EstimatorError::EmptyInput("cross_cov_q requires T >= 1"));
    }
    let inv_t = Rational::new(
        1,
        i128::try_from(x1.rows())
            .map_err(|_| EstimatorError::ArithmeticOverflow("cross_cov_q T"))?,
    )?;
    x1.transpose().checked_mul(x2)?.checked_smul(inv_t)
}

/// Split-half cross-validated variance along projection vector `u`, matching
/// `Unification.NeuroMeasure.cvVarQ`.
pub fn cv_var_q(x1: &RationalMatrix, x2: &RationalMatrix, u: &[Rational]) -> Result<Rational> {
    if x1.rows() != x2.rows() || x1.cols() != x2.cols() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "cv_var_q requires equal shapes, got {}x{} and {}x{}",
            x1.rows(),
            x1.cols(),
            x2.rows(),
            x2.cols()
        )));
    }
    if x1.rows() == 0 {
        return Err(EstimatorError::EmptyInput("cv_var_q requires T >= 1"));
    }
    if u.len() != x1.cols() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "projection vector length {} != columns {}",
            u.len(),
            x1.cols()
        )));
    }
    let inv_t = Rational::new(
        1,
        i128::try_from(x1.rows()).map_err(|_| EstimatorError::ArithmeticOverflow("cv_var_q T"))?,
    )?;
    let mut sum = Rational::ZERO;
    for t in 0..x1.rows() {
        let mut p1 = Rational::ZERO;
        let mut p2 = Rational::ZERO;
        for (c, &uc) in u.iter().enumerate() {
            p1 = p1.checked_add(x1.get(t, c)?.checked_mul(uc)?)?;
            p2 = p2.checked_add(x2.get(t, c)?.checked_mul(uc)?)?;
        }
        sum = sum.checked_add(p1.checked_mul(p2)?)?;
    }
    inv_t.checked_mul(sum)
}

/// Exact 4th root of unity `(-i)^m ∈ ℚ[i]`, matching `Unification.NeuroMeasure.dft4RootQ`.
pub const fn dft4_root_q(m: usize) -> QComplex {
    match m % 4 {
        0 => QComplex::new(Rational::ONE, Rational::ZERO),
        1 => QComplex::new(Rational::ZERO, Rational { num: -1, den: 1 }),
        2 => QComplex::new(Rational { num: -1, den: 1 }, Rational::ZERO),
        _ => QComplex::new(Rational::ZERO, Rational::ONE),
    }
}

/// Exact 4-point DFT over `ℚ` / `ℚ[i]`, matching `Unification.NeuroMeasure.dft4Q`.
pub fn dft4_q(x: &[Rational; 4]) -> Result<[QComplex; 4]> {
    let mut out = [QComplex::ZERO; 4];
    for (f, slot) in out.iter_mut().enumerate() {
        let mut acc = QComplex::ZERO;
        for (t, &xt) in x.iter().enumerate() {
            let term = dft4_root_q(t * f).checked_smul(xt)?;
            acc = acc.checked_add(term)?;
        }
        *slot = acc;
    }
    Ok(out)
}

/// Exact 4-point inverse DFT over `ℚ[i]`, matching `Unification.NeuroMeasure.idft4Q`.
pub fn idft4_q(spectrum: &[QComplex; 4]) -> Result<[QComplex; 4]> {
    let inv4 = Rational::new(1, 4)?;
    let mut out = [QComplex::ZERO; 4];
    for (t, slot) in out.iter_mut().enumerate() {
        let mut acc = QComplex::ZERO;
        for (f, &xf) in spectrum.iter().enumerate() {
            let root_conj = dft4_root_q(t * f).checked_conj()?;
            acc = acc.checked_add(xf.checked_mul(root_conj)?)?;
        }
        *slot = acc.checked_smul(inv4)?;
    }
    Ok(out)
}

/// Exact 4-point phase-randomised surrogate over `ℚ`, matching
/// `Unification.NeuroMeasure.phaseSurrogate4Q`.
pub fn phase_surrogate4_q(phi: &[QComplex; 4], x: &[Rational; 4]) -> Result<[Rational; 4]> {
    let spec = dft4_q(x)?;
    let mut rotated = [QComplex::ZERO; 4];
    for f in 0..4 {
        rotated[f] = phi[f].checked_mul(spec[f])?;
    }
    let inv = idft4_q(&rotated)?;
    Ok([inv[0].re, inv[1].re, inv[2].re, inv[3].re])
}

/// Exact circular autocorrelation `∑_t x[(t + τ) mod T] * x[t]` over `ℚ`, matching
/// `Unification.NeuroMeasure.circAutocorrQ`.
pub fn circ_autocorr_q(x: &[Rational]) -> Result<Vec<Rational>> {
    circ_cross_corr_q(x, x)
}

/// Exact circular cross-correlation `∑_t x[(t + τ) mod T] * y[t]` over `ℚ`.
pub fn circ_cross_corr_q(x: &[Rational], y: &[Rational]) -> Result<Vec<Rational>> {
    let t = x.len();
    if t == 0 || t != y.len() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "circ_cross_corr_q requires equal nonempty lengths, got {} and {}",
            x.len(),
            y.len()
        )));
    }
    let mut out = Vec::with_capacity(t);
    for tau in 0..t {
        let mut acc = Rational::ZERO;
        for (s, &ys) in y.iter().enumerate() {
            let idx = (s + tau) % t;
            acc = acc.checked_add(x[idx].checked_mul(ys)?)?;
        }
        out.push(acc);
    }
    Ok(out)
}

/// Exact rational correlation sum `C(√r_sq)` over `ℚ^D`, matching
/// `Unification.NeuroMeasure.correlationSumQ` and `Unification.DimensionEstimateLimit.correlationSum`.
pub fn correlation_sum_q(points: &[Vec<Rational>], r_sq: Rational) -> Result<Rational> {
    let n = points.len();
    if n == 0 {
        return Ok(Rational::ZERO);
    }
    let dim = points[0].len();
    for (i, pt) in points.iter().enumerate() {
        if pt.len() != dim {
            return Err(EstimatorError::DimensionMismatch(format!(
                "point {i} has dimension {}, expected {dim}",
                pt.len()
            )));
        }
    }
    let mut close_count: i128 = 0;
    for i in 0..n {
        for j in 0..n {
            if points[i] == points[j] {
                continue;
            }
            let mut dist_sq = Rational::ZERO;
            for (&pi_d, &pj_d) in points[i].iter().zip(points[j].iter()) {
                let diff = pi_d.checked_sub(pj_d)?;
                dist_sq = dist_sq.checked_add(diff.checked_sq()?)?;
            }
            if dist_sq <= r_sq {
                close_count =
                    close_count
                        .checked_add(1)
                        .ok_or(EstimatorError::ArithmeticOverflow(
                            "correlation_sum_q count",
                        ))?;
            }
        }
    }
    let n_i =
        i128::try_from(n).map_err(|_| EstimatorError::ArithmeticOverflow("correlation_sum_q N"))?;
    let den = n_i
        .checked_mul(n_i)
        .ok_or(EstimatorError::ArithmeticOverflow("correlation_sum_q N^2"))?;
    Rational::new(close_count, den)
}

/// Validated finite rational probability distribution, matching `Unification.NeuroMeasure.ProbDistQ`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbDistQ {
    probs: Vec<Rational>,
}

impl ProbDistQ {
    /// Construct a validated rational distribution (nonempty, all entries `≥ 0`, sum `== 1`).
    pub fn new(probs: Vec<Rational>) -> Result<Self> {
        if probs.is_empty() {
            return Err(EstimatorError::EmptyInput(
                "ProbDistQ requires at least one state",
            ));
        }
        let mut sum = Rational::ZERO;
        for &p in &probs {
            if p < Rational::ZERO {
                return Err(EstimatorError::InvalidInput(format!(
                    "negative probability weight {p}"
                )));
            }
            sum = sum.checked_add(p)?;
        }
        if sum != Rational::ONE {
            return Err(EstimatorError::InvalidInput(format!(
                "probabilities must sum to 1, got {sum}"
            )));
        }
        Ok(Self { probs })
    }

    /// Underlying probability weights.
    pub fn probs(&self) -> &[Rational] {
        &self.probs
    }

    /// Exact rational expectation `∑_ω p(ω) f(ω)`, matching `Unification.NeuroMeasure.expectQ`.
    pub fn expect(&self, values: &[Rational]) -> Result<Rational> {
        if values.len() != self.probs.len() {
            return Err(EstimatorError::DimensionMismatch(format!(
                "expect_q value length {} != distribution length {}",
                values.len(),
                self.probs.len()
            )));
        }
        let mut acc = Rational::ZERO;
        for (&p, &v) in self.probs.iter().zip(values.iter()) {
            acc = acc.checked_add(p.checked_mul(v)?)?;
        }
        Ok(acc)
    }
}

/// Exact rational combinatorial graph Laplacian `L = D - W` for a symmetric non-negative weight
/// matrix `W` with zero diagonal, matching `Unification.NeuroDynamics.WeightedGraphQ.lapMatrix`
/// and `Unification.GraphConsensus`.
pub fn graph_laplacian_q(weights: &RationalMatrix) -> Result<RationalMatrix> {
    let n = validate_weight_matrix_q(weights)?;
    let mut data = vec![Rational::ZERO; n * n];
    for i in 0..n {
        let mut deg = Rational::ZERO;
        for j in 0..n {
            if i == j {
                continue;
            }
            let wij = weights.get(i, j)?;
            deg = deg.checked_add(wij)?;
            data[i * n + j] = wij.checked_neg()?;
        }
        data[i * n + i] = deg;
    }
    RationalMatrix::from_row_major(n, n, data)
}

fn validate_weight_matrix_q(weights: &RationalMatrix) -> Result<usize> {
    let n = weights.rows();
    if n == 0 {
        return Err(EstimatorError::EmptyInput(
            "rational graph weight matrix requires at least one vertex",
        ));
    }
    if n != weights.cols() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "weight matrix must be square, got {}x{}",
            weights.rows(),
            weights.cols()
        )));
    }
    for i in 0..n {
        if !weights.get(i, i)?.is_zero() {
            return Err(EstimatorError::InvalidInput(format!(
                "graph weight matrix must have zero diagonal at ({i}, {i})"
            )));
        }
        for j in (i + 1)..n {
            let wij = weights.get(i, j)?;
            let wji = weights.get(j, i)?;
            if wij != wji {
                return Err(EstimatorError::InvalidInput(format!(
                    "graph weight matrix is not symmetric at ({i}, {j})"
                )));
            }
            if wij < Rational::ZERO {
                return Err(EstimatorError::InvalidInput(format!(
                    "graph weight must be non-negative at ({i}, {j})"
                )));
            }
        }
    }
    Ok(n)
}

/// Exact rational uniform gap-junction scaling `w ↦ α w` (`α ≥ 0`), matching
/// `Unification.NeuroDynamics.WeightedGraphQ.scaleWeights`.
pub fn scale_weights_q(weights: &RationalMatrix, alpha: Rational) -> Result<RationalMatrix> {
    let _ = validate_weight_matrix_q(weights)?;
    if alpha < Rational::ZERO {
        return Err(EstimatorError::InvalidInput(format!(
            "scale_weights_q requires alpha >= 0, got {alpha}"
        )));
    }
    weights.checked_smul(alpha)
}

/// Exact rational Dirichlet energy `(1/2) ∑_{i,j} w_{ij} (x_i - x_j)²`, matching
/// `Unification.NeuroDynamics.WeightedGraphQ.dirichletEnergy` and `quadForm_eq_dirichletEnergy`.
pub fn dirichlet_energy_q(weights: &RationalMatrix, x: &[Rational]) -> Result<Rational> {
    let n = validate_weight_matrix_q(weights)?;
    if x.len() != n {
        return Err(EstimatorError::DimensionMismatch(format!(
            "dirichlet_energy_q vector length {} != vertices {n}",
            x.len()
        )));
    }
    let mut sum = Rational::ZERO;
    for (i, &xi) in x.iter().enumerate() {
        for (j, &xj) in x.iter().enumerate() {
            let wij = weights.get(i, j)?;
            if wij.is_zero() {
                continue;
            }
            let diff = xi.checked_sub(xj)?;
            let term = wij.checked_mul(diff.checked_sq()?)?;
            sum = sum.checked_add(term)?;
        }
    }
    sum.checked_div(Rational::from_int(2))
}

/// Exact rational Rayleigh quotient `(xᵀ L x) / (xᵀ x)` (returns `0` when `xᵀ x = 0`), matching
/// `Unification.NeuroDynamics.WeightedGraphQ.rayleighQuotient`.
pub fn rayleigh_quotient_q(weights: &RationalMatrix, x: &[Rational]) -> Result<Rational> {
    let lap = graph_laplacian_q(weights)?;
    let lx = lap.checked_mul_vec(x)?;
    let mut num = Rational::ZERO;
    let mut den = Rational::ZERO;
    for (&xi, &lxi) in x.iter().zip(lx.iter()) {
        num = num.checked_add(xi.checked_mul(lxi)?)?;
        den = den.checked_add(xi.checked_sq()?)?;
    }
    num.lean_div(den)
}

/// Exact rational slow-mode count for a list of decay rates at timescale `τ > 0`:
/// counts modes strictly satisfying `r < 1 / τ`.
///
/// Lean anchor: `Unification.NeuroDynamics.slowModeCountQ`.
pub fn slow_mode_count_q(rates: &[Rational], tau: Rational) -> Result<usize> {
    if tau <= Rational::ZERO {
        return Err(EstimatorError::InvalidInput(format!(
            "slow_mode_count_q requires tau > 0, got {tau}"
        )));
    }
    let threshold = Rational::ONE.checked_div(tau)?;
    Ok(rates.iter().filter(|&&r| r < threshold).count())
}

/// Exact rational first-order smooth haemodynamic low-pass gain `1 / (1 + (τ · r)²)`,
/// matching `Unification.NeuroDynamics.firstOrderHrfGain` over `ℚ`.
pub fn first_order_hrf_gain_q(tau: Rational, rate: Rational) -> Result<Rational> {
    if tau <= Rational::ZERO {
        return Err(EstimatorError::InvalidInput(format!(
            "first_order_hrf_gain_q requires tau > 0, got {tau}"
        )));
    }
    if rate < Rational::ZERO {
        return Err(EstimatorError::InvalidInput(format!(
            "first_order_hrf_gain_q requires rate >= 0, got {rate}"
        )));
    }
    let prod = tau.checked_mul(rate)?;
    let denom = Rational::ONE.checked_add(prod.checked_sq()?)?;
    Rational::ONE.checked_div(denom)
}

/// Exact rational soft low-pass attenuation bound `1 / (1 + M²)` for modes with `r ≥ M / τ`,
/// matching `Unification.NeuroDynamics.bold_soft_lowpass_bounds`.
pub fn soft_lowpass_bound_q(m: Rational) -> Result<Rational> {
    if m < Rational::ZERO {
        return Err(EstimatorError::InvalidInput(format!(
            "soft_lowpass_bound_q requires M >= 0, got {m}"
        )));
    }
    let denom = Rational::ONE.checked_add(m.checked_sq()?)?;
    Rational::ONE.checked_div(denom)
}

/// Exact rational BOLD modal spectrum `b_k = firstOrderHrfGain(τ, λ_k) · σ_k`, matching
/// `Unification.NeuroDynamics.NeurovascularLinkHypothesis.boldSpectrum` under the first-order HRF.
pub fn bold_spectrum_q(
    rates: &[Rational],
    mode_powers: &[Rational],
    tau: Rational,
) -> Result<Vec<Rational>> {
    if rates.len() != mode_powers.len() {
        return Err(EstimatorError::DimensionMismatch(format!(
            "bold_spectrum_q rates length {} != mode_powers length {}",
            rates.len(),
            mode_powers.len()
        )));
    }
    let mut out = Vec::with_capacity(rates.len());
    for (&r, &p) in rates.iter().zip(mode_powers.iter()) {
        if p < Rational::ZERO {
            return Err(EstimatorError::InvalidInput(format!(
                "bold_spectrum_q requires mode_power >= 0, got {p}"
            )));
        }
        let g = first_order_hrf_gain_q(tau, r)?;
        out.push(g.checked_mul(p)?);
    }
    Ok(out)
}
