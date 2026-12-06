//! Functional MRI computations: BOLD optimal TE, multi-echo separation, OLS GLM,
//! participation ratio (PR), split-half cross-validated PCA (cvPCA), and phase-randomised
//! surrogates.

use std::f64::consts::TAU;

use crate::rat::Rat;

/// Gradient-echo BOLD sensitivity `S₀ TE exp(-TE / T₂*)` (maximised at `TE = T₂*`).
pub fn bold_sensitivity(s0: f64, t2_star: f64, te: f64) -> f64 {
    s0 * te * (-te / t2_star).exp()
}

/// Two-echo mono-exponential fit returning `(R₂*, S₀)` from `(TE₁, S₁)` and `(TE₂, S₂)`.
pub fn two_echo_fit(te1: f64, te2: f64, s1: f64, s2: f64) -> (f64, f64) {
    let r2_star = (s1 / s2).ln() / (te2 - te1);
    let s0 = s1 * (r2_star * te1).exp();
    (r2_star, s0)
}

/// Sample Pearson correlation coefficient on equal-length slices `x` and `y`.
pub fn pearson_corr(x: &[f64], y: &[f64]) -> f64 {
    assert_eq!(x.len(), y.len(), "pearson_corr requires equal lengths");
    if x.is_empty() {
        return 0.0;
    }
    let n = x.len() as f64;
    let mx = x.iter().sum::<f64>() / n;
    let my = y.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut sx = 0.0;
    let mut sy = 0.0;
    for (&xi, &yi) in x.iter().zip(y.iter()) {
        let dx = xi - mx;
        let dy = yi - my;
        num += dx * dy;
        sx += dx * dx;
        sy += dy * dy;
    }
    let denom = (sx * sy).sqrt();
    if denom == 0.0 {
        0.0
    } else {
        num / denom
    }
}

/// Exact rational participation ratio `PR(λ) = (∑ λ_i)² / (∑ λ_i²)`
/// (`NeuroImaging.Radiology.participationRatioQ`).
pub fn participation_ratio_rat(lambdas: &[Rat]) -> Rat {
    let sum = lambdas.iter().copied().fold(Rat::ZERO, |a, b| a + b);
    let sum_sq = lambdas.iter().copied().fold(Rat::ZERO, |a, b| a + b * b);
    (sum * sum) / sum_sq
}

/// Floating-point participation ratio `PR(λ) = (∑ λ_i)² / (∑ λ_i²)`.
pub fn participation_ratio(lambdas: &[f64]) -> f64 {
    let sum: f64 = lambdas.iter().sum();
    let sum_sq: f64 = lambdas.iter().map(|v| v * v).sum();
    if sum_sq == 0.0 {
        0.0
    } else {
        (sum * sum) / sum_sq
    }
}

/// Split-half cross-validated PCA (cvPCA) projected cross-covariance estimator
/// `(1 / N) ∑_i ⟨x1_i, u⟩ ⟨x2_i, u⟩`, unbiased for shared signal variance under independent
/// repeat-half perturbations (`NeuroImaging.Radiology.cvpca_unbiased_shared_variance`).
pub fn cv_pca_shared_variance(half1: &[Vec<f64>], half2: &[Vec<f64>], u: &[f64]) -> f64 {
    assert_eq!(
        half1.len(),
        half2.len(),
        "split halves must have equal trial count"
    );
    if half1.is_empty() {
        return 0.0;
    }
    let total: f64 = half1
        .iter()
        .zip(half2.iter())
        .map(|(a, b)| {
            let pa: f64 = a.iter().zip(u.iter()).map(|(x, ui)| x * ui).sum();
            let pb: f64 = b.iter().zip(u.iter()).map(|(x, ui)| x * ui).sum();
            pa * pb
        })
        .sum();
    total / (half1.len() as f64)
}

/// Same-half projected variance `(1 / N) ∑_i ⟨x1_i, u⟩²` (biased upward by unshared variance).
pub fn same_half_variance(half1: &[Vec<f64>], u: &[f64]) -> f64 {
    cv_pca_shared_variance(half1, half1, u)
}

/// Solve ordinary least squares normal equations `(Xᵀ X) β = Xᵀ y` via Gaussian elimination with
/// partial pivoting. `design` is a slice of `T` rows each of length `p`.
pub fn ols_solve(design: &[Vec<f64>], y: &[f64]) -> Option<Vec<f64>> {
    let t = design.len();
    if t == 0 || y.len() != t {
        return None;
    }
    let p = design[0].len();
    if p == 0 {
        return Some(Vec::new());
    }
    // Form normal equations A = Xᵀ X (p x p) and b = Xᵀ y (p)
    let mut aug = vec![vec![0.0; p + 1]; p];
    for i in 0..p {
        for j in 0..p {
            let mut s = 0.0;
            for row in design {
                s += row[i] * row[j];
            }
            aug[i][j] = s;
        }
        let mut rhs = 0.0;
        for (row, &yi) in design.iter().zip(y.iter()) {
            rhs += row[i] * yi;
        }
        aug[i][p] = rhs;
    }
    // Gaussian elimination with partial pivoting
    for col in 0..p {
        let mut pivot_row = col;
        let mut max_val = aug[col][col].abs();
        for (r, row) in aug.iter().enumerate().skip(col + 1) {
            let v = row[col].abs();
            if v > max_val {
                max_val = v;
                pivot_row = r;
            }
        }
        if max_val < 1e-14 {
            return None;
        }
        aug.swap(col, pivot_row);
        let pivot = aug[col][col];
        let pivot_vals: Vec<f64> = aug[col][col..=p].to_vec();
        for row in aug.iter_mut().skip(col + 1) {
            let factor = row[col] / pivot;
            for (dst, &src) in row[col..=p].iter_mut().zip(pivot_vals.iter()) {
                *dst -= factor * src;
            }
        }
    }
    let mut beta = vec![0.0; p];
    for i in (0..p).rev() {
        let mut sum = aug[i][p];
        for j in (i + 1)..p {
            sum -= aug[i][j] * beta[j];
        }
        beta[i] = sum / aug[i][i];
    }
    Some(beta)
}

/// Complex number `(re, im)` used for 1D DFT and phase-randomised surrogates.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Complex64 {
    /// Real part.
    pub re: f64,
    /// Imaginary part.
    pub im: f64,
}

impl Complex64 {
    /// Construct `re + i im`.
    pub const fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    /// Squared modulus `re² + im²`.
    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Unit-modulus complex exponential `exp(i phi)`.
    pub fn exp_i(phi: f64) -> Self {
        Self::new(phi.cos(), phi.sin())
    }
}

impl std::ops::Mul for Complex64 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self::new(
            self.re * rhs.re - self.im * rhs.im,
            self.re * rhs.im + self.im * rhs.re,
        )
    }
}

/// Exact 1D discrete Fourier transform matching `NeuroImaging.KSpace.kSpaceSignal1D`:
/// `X[k] = ∑_{t = 0}^{N - 1} x[t] exp(-2π i t k / N)`.
pub fn dft_1d(x: &[f64]) -> Vec<Complex64> {
    let n = x.len();
    let nf = n as f64;
    (0..n)
        .map(|k| {
            let mut re = 0.0;
            let mut im = 0.0;
            for (t, &xt) in x.iter().enumerate() {
                let angle = -TAU * ((t * k) as f64) / nf;
                re += xt * angle.cos();
                im += xt * angle.sin();
            }
            Complex64::new(re, im)
        })
        .collect()
}

/// Exact 1D inverse discrete Fourier transform matching `NeuroImaging.KSpace.reconstructImage1D`:
/// `x[t] = (1 / N) ∑_{k = 0}^{N - 1} X[k] exp(+2π i t k / N)`.
pub fn idft_1d(spec: &[Complex64]) -> Vec<Complex64> {
    let n = spec.len();
    let nf = n as f64;
    (0..n)
        .map(|t| {
            let mut re = 0.0;
            let mut im = 0.0;
            for (k, &sk) in spec.iter().enumerate() {
                let angle = TAU * ((t * k) as f64) / nf;
                let prod = sk * Complex64::exp_i(angle);
                re += prod.re;
                im += prod.im;
            }
            Complex64::new(re / nf, im / nf)
        })
        .collect()
}

/// Power spectrum `|X[k]|²` of a real-valued time series.
pub fn power_spectrum(x: &[f64]) -> Vec<f64> {
    dft_1d(x).into_iter().map(Complex64::norm_sq).collect()
}

/// Deterministic SplitMix64 generator producing uniform `[0, 2π)` phases for surrogate testing.
fn next_phase(state: &mut u64) -> f64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    let unit = ((z >> 11) as f64) / ((1u64 << 53) as f64);
    unit * TAU
}

/// Construct a real-valued phase-randomised surrogate preserving the exact DFT power spectrum
/// (`NeuroImaging.Radiology.phaseRandomised_preserves_powerSpectrum` and
/// `phaseRandomised_real_if_antisymmetric`).
pub fn phase_randomised_surrogate(x: &[f64], seed: u64) -> Vec<f64> {
    let n = x.len();
    if n == 0 {
        return Vec::new();
    }
    let mut spec = dft_1d(x);
    let mut rng = seed;
    let half = n / 2;
    // Keep DC (k = 0) and Nyquist (k = n/2 when n even) real; randomise conjugate pairs.
    for k in 1..=half {
        if n.is_multiple_of(2) && k == half {
            continue;
        }
        let phi = next_phase(&mut rng);
        let nk = n - k;
        spec[k] = spec[k] * Complex64::exp_i(phi);
        spec[nk] = spec[nk] * Complex64::exp_i(-phi);
    }
    idft_1d(&spec).into_iter().map(|c| c.re).collect()
}
