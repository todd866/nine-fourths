//! Exact-arithmetic checks for the reviewer-objection theorems (`Whole/Objections.lean`).

use crate::rat::Rat;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Exact complex rational `re + i * im` over `Rat` (`i128` fractions).
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct CplxRat {
    pub re: Rat,
    pub im: Rat,
}

impl CplxRat {
    pub const ZERO: Self = Self {
        re: Rat::ZERO,
        im: Rat::ZERO,
    };
    pub const ONE: Self = Self {
        re: Rat::ONE,
        im: Rat::ZERO,
    };

    pub const fn new(re: Rat, im: Rat) -> Self {
        Self { re, im }
    }

    pub fn from_int(re: i128, im: i128) -> Self {
        Self {
            re: Rat::from_int(re),
            im: Rat::from_int(im),
        }
    }

    pub fn is_zero(self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    pub fn inv(self) -> Self {
        let norm_sq = self.re * self.re + self.im * self.im;
        assert!(!norm_sq.is_zero(), "CplxRat::inv division by zero");
        Self {
            re: self.re / norm_sq,
            im: -self.im / norm_sq,
        }
    }
}

impl Add for CplxRat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl Sub for CplxRat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl Neg for CplxRat {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            re: -self.re,
            im: -self.im,
        }
    }
}

impl Mul for CplxRat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

impl Div for CplxRat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self * rhs.inv()
    }
}

/// Apply gauge rescaling `Y[i][j] = u[i] * X[i][j] / u[j]`.
pub fn gauge_rescale(x: &[Vec<CplxRat>], u: &[CplxRat]) -> Vec<Vec<CplxRat>> {
    let n = x.len();
    (0..n)
        .map(|i| (0..n).map(|j| u[i] * x[i][j] / u[j]).collect())
        .collect()
}

/// Check whether two everywhere-nonzero pair arrays share diagonals and all triangles through 0.
pub fn same_diag_and_triangles(x: &[Vec<CplxRat>], y: &[Vec<CplxRat>]) -> bool {
    let n = x.len();
    assert_eq!(n, y.len());
    if n == 0 {
        return true;
    }
    for i in 0..n {
        if x[i][i] != y[i][i] {
            return false;
        }
    }
    for i in 0..n {
        for j in 0..n {
            if x[0][i] * x[i][j] * x[j][0] != y[0][i] * y[i][j] * y[j][0] {
                return false;
            }
        }
    }
    true
}

/// Rung 2: Side-length exponent `s = 3 / (6 * alpha - 2)`.
pub fn side_exp(alpha: Rat) -> Rat {
    Rat::from_int(3) / (Rat::from_int(6) * alpha - Rat::from_int(2))
}

/// Rung 2: Kolmogorov resolved-cell exponent `d * 3 / (6 * alpha - 2)`.
pub fn cell_exp(d: u32, alpha: Rat) -> Rat {
    Rat::from_int(d as i128) * Rat::from_int(3) / (Rat::from_int(6) * alpha - Rat::from_int(2))
}

/// Rung 3: Evaluate bilinear map `B(x, y)` with `B(x, y)_k = sum_{i, j} b[k][i][j] * x[i] * y[j]`.
pub fn eval_bilin(b: &[Vec<Vec<Rat>>], x: &[Rat], y: &[Rat]) -> Vec<Rat> {
    let d = x.len();
    (0..d)
        .map(|k| {
            let mut acc = Rat::ZERO;
            for i in 0..d {
                for j in 0..d {
                    acc += b[k][i][j] * x[i] * y[j];
                }
            }
            acc
        })
        .collect()
}

/// Rung 3: Evaluate `F(x) = B(x, x) + L x`.
pub fn eval_quad_plus_linear(b: &[Vec<Vec<Rat>>], l: &[Vec<Rat>], x: &[Rat]) -> Vec<Rat> {
    let d = x.len();
    let quad = eval_bilin(b, x, x);
    (0..d)
        .map(|k| {
            let mut lin = Rat::ZERO;
            for i in 0..d {
                lin += l[k][i] * x[i];
            }
            quad[k] + lin
        })
        .collect()
}

/// Rung 3: Polarisation `F(x + y) - F(x) - F(y)`.
pub fn polarize_quad_plus_linear(
    b: &[Vec<Vec<Rat>>],
    l: &[Vec<Rat>],
    x: &[Rat],
    y: &[Rat],
) -> Vec<Rat> {
    let d = x.len();
    let xy: Vec<Rat> = (0..d).map(|i| x[i] + y[i]).collect();
    let fxy = eval_quad_plus_linear(b, l, &xy);
    let fx = eval_quad_plus_linear(b, l, x);
    let fy = eval_quad_plus_linear(b, l, y);
    (0..d).map(|k| fxy[k] - fx[k] - fy[k]).collect()
}

/// Rung 4: Direct triple sum `sum_{i,j,k} X[i][j] * Y[j][k] * Z[k][i]` for arbitrary pair arrays.
pub fn closed_triangle_sum(x: &[Vec<Rat>], y: &[Vec<Rat>], z: &[Vec<Rat>]) -> Rat {
    let n = x.len();
    let mut acc = Rat::ZERO;
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                acc += x[i][j] * y[j][k] * z[k][i];
            }
        }
    }
    acc
}

/// Rung 4: Explicit 8-term single-index factored expansion for ohmic differences.
pub fn ohmic_triangle_factored(u: &[Rat], v: &[Rat], w: &[Rat]) -> Rat {
    let n = u.len();
    let sum_1 = Rat::from_int(n as i128);
    let sum_u: Rat = u.iter().copied().fold(Rat::ZERO, |a, b| a + b);
    let sum_v: Rat = v.iter().copied().fold(Rat::ZERO, |a, b| a + b);
    let sum_w: Rat = w.iter().copied().fold(Rat::ZERO, |a, b| a + b);
    let sum_uv: Rat = (0..n).fold(Rat::ZERO, |a, i| a + u[i] * v[i]);
    let sum_vw: Rat = (0..n).fold(Rat::ZERO, |a, i| a + v[i] * w[i]);
    let sum_wu: Rat = (0..n).fold(Rat::ZERO, |a, i| a + u[i] * w[i]);

    sum_u * sum_v * sum_w
        - sum_wu * sum_v * sum_1
        - sum_u * sum_1 * sum_vw
        + sum_wu * sum_1 * sum_v
        - sum_1 * sum_uv * sum_w
        + sum_w * sum_uv * sum_1
        + sum_1 * sum_u * sum_vw
        - sum_w * sum_u * sum_v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::SplitMix64;

    fn rand_rat(rng: &mut SplitMix64, bound: i128) -> Rat {
        let num = rng.gen_range_i128(-bound, bound);
        let den = rng.gen_range_i128(1, bound);
        Rat::new(num, den)
    }

    fn rand_nonzero_cplx(rng: &mut SplitMix64, bound: i128) -> CplxRat {
        loop {
            let z = CplxRat::new(rand_rat(rng, bound), rand_rat(rng, bound));
            if !z.is_zero() {
                return z;
            }
        }
    }

    #[test]
    fn rung1_clock_equiv_triangles_and_offdiag_non_invariance() {
        let mut rng = SplitMix64::new(0x0B1E_C701);
        for n in 1..=6 {
            for _trial in 0..10 {
                let x: Vec<Vec<CplxRat>> = (0..n)
                    .map(|_| (0..n).map(|_| rand_nonzero_cplx(&mut rng, 4)).collect())
                    .collect();
                let u: Vec<CplxRat> = (0..n).map(|_| rand_nonzero_cplx(&mut rng, 4)).collect();
                let y = gauge_rescale(&x, &u);

                // (a) Forward: clock-equivalent arrays preserve diagonals and all triangles through 0.
                assert!(same_diag_and_triangles(&x, &y));

                // (a) Backward: the canonical gauge u_rec[i] = X[0][i] / Y[0][i] reconstructs Y from X.
                let u_rec: Vec<CplxRat> = (0..n).map(|i| x[0][i] / y[0][i]).collect();
                for z in &u_rec {
                    assert!(!z.is_zero());
                }
                assert_eq!(gauge_rescale(&x, &u_rec), y);

                if n >= 2 {
                    // Negative control: altering a single off-diagonal entry breaks triangle invariance.
                    let mut y_bad = y.clone();
                    y_bad[0][1] = y_bad[0][1] * CplxRat::from_int(2, 0);
                    assert!(!same_diag_and_triangles(&x, &y_bad));

                    // (b) Every off-diagonal entry (i != j) can be changed within the same ~-class.
                    for i in 0..n {
                        for j in 0..n {
                            if i != j {
                                let mut w = vec![CplxRat::ONE; n];
                                w[i] = CplxRat::from_int(2, 0);
                                let y_shifted = gauge_rescale(&x, &w);
                                assert!(same_diag_and_triangles(&x, &y_shifted));
                                assert_ne!(y_shifted[i][j], x[i][j]);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn rung2_dimension_and_diffusive_damping_selection() {
        let mut rng = SplitMix64::new(0x0B1E_C702);
        let nine_fourths = Rat::new(9, 4);
        let one_third = Rat::new(1, 3);
        let two_thirds = Rat::new(2, 3);

        // Derivation step at alpha = 1.
        assert_eq!(side_exp(Rat::ONE), Rat::new(3, 4));
        assert_eq!(
            (Rat::from_int(2) * Rat::ONE - two_thirds) * side_exp(Rat::ONE),
            Rat::ONE
        );

        // (a) Diffusive damping (alpha = 1) selects d = 3 uniquely.
        for d in 0u32..=25 {
            let val = cell_exp(d, Rat::ONE);
            assert_eq!(val, Rat::from_int(3 * d as i128) / Rat::from_int(4));
            assert_eq!(val == nine_fourths, d == 3);
        }

        // (b) 3D (d = 3) selects alpha = 1 uniquely among random rationals alpha > 1/3.
        assert_eq!(cell_exp(3, Rat::ONE), nine_fourths);
        for _ in 0..200 {
            let extra_num = rng.gen_range_i128(1, 50);
            let extra_den = rng.gen_range_i128(1, 30);
            let alpha = one_third + Rat::new(extra_num, extra_den);
            let s = side_exp(alpha);
            assert_eq!((Rat::from_int(2) * alpha - two_thirds) * s, Rat::ONE);
            assert_eq!(cell_exp(3, alpha), Rat::from_int(3) * s);
            assert_eq!(
                cell_exp(3, alpha),
                Rat::from_int(9) / (Rat::from_int(6) * alpha - Rat::from_int(2))
            );
            assert_eq!(cell_exp(3, alpha) == nine_fourths, alpha == Rat::ONE);
        }

        // (c) Explicit counterexample witnesses.
        assert_eq!(cell_exp(3, Rat::from_int(2)), Rat::new(9, 10));
        assert_ne!(cell_exp(3, Rat::from_int(2)), nine_fourths);
        assert_eq!(cell_exp(2, Rat::ONE), Rat::new(3, 2));
        assert_ne!(cell_exp(2, Rat::ONE), nine_fourths);
    }

    #[test]
    fn rung3_polarisation_independent_of_linear_damping() {
        let mut rng = SplitMix64::new(0x0B1E_C703);
        let half = Rat::new(1, 2);

        for d in 1..=4 {
            for _trial in 0..8 {
                let b: Vec<Vec<Vec<Rat>>> = (0..d)
                    .map(|_| {
                        (0..d)
                            .map(|_| (0..d).map(|_| rand_rat(&mut rng, 5)).collect())
                            .collect()
                    })
                    .collect();
                let l1: Vec<Vec<Rat>> = (0..d)
                    .map(|_| (0..d).map(|_| rand_rat(&mut rng, 5)).collect())
                    .collect();
                let l2: Vec<Vec<Rat>> = (0..d)
                    .map(|_| (0..d).map(|_| rand_rat(&mut rng, 5)).collect())
                    .collect();

                // Polarisation identity on random vectors x, y.
                for _pair in 0..5 {
                    let x: Vec<Rat> = (0..d).map(|_| rand_rat(&mut rng, 5)).collect();
                    let y: Vec<Rat> = (0..d).map(|_| rand_rat(&mut rng, 5)).collect();
                    let p1 = polarize_quad_plus_linear(&b, &l1, &x, &y);
                    let p2 = polarize_quad_plus_linear(&b, &l2, &x, &y);
                    let bxy = eval_bilin(&b, &x, &y);
                    let byx = eval_bilin(&b, &y, &x);
                    let expected: Vec<Rat> = (0..d).map(|k| bxy[k] + byx[k]).collect();
                    assert_eq!(p1, expected);
                    assert_eq!(p2, expected);
                }

                // Reconstructed symmetric tensor from basis polarisations is identical for L1 and L2.
                for i in 0..d {
                    let mut ei = vec![Rat::ZERO; d];
                    ei[i] = Rat::ONE;
                    for j in 0..d {
                        let mut ej = vec![Rat::ZERO; d];
                        ej[j] = Rat::ONE;
                        let s1: Vec<Rat> = polarize_quad_plus_linear(&b, &l1, &ei, &ej)
                            .into_iter()
                            .map(|v| half * v)
                            .collect();
                        let s2: Vec<Rat> = polarize_quad_plus_linear(&b, &l2, &ei, &ej)
                            .into_iter()
                            .map(|v| half * v)
                            .collect();
                        let sym_b: Vec<Rat> =
                            (0..d).map(|k| half * (b[k][i][j] + b[k][j][i])).collect();
                        assert_eq!(s1, sym_b);
                        assert_eq!(s2, sym_b);
                    }
                }
            }
        }
    }

    #[test]
    fn rung4_ohmic_differences_factor_and_vanish() {
        let mut rng = SplitMix64::new(0x0B1E_C704);
        for n in 2..=8 {
            for _trial in 0..10 {
                let u: Vec<Rat> = (0..n).map(|_| rand_rat(&mut rng, 6)).collect();
                let v: Vec<Rat> = (0..n).map(|_| rand_rat(&mut rng, 6)).collect();
                let w: Vec<Rat> = (0..n).map(|_| rand_rat(&mut rng, 6)).collect();

                let x: Vec<Vec<Rat>> = (0..n)
                    .map(|i| (0..n).map(|j| u[i] - u[j]).collect())
                    .collect();
                let y: Vec<Vec<Rat>> = (0..n)
                    .map(|j| (0..n).map(|k| v[j] - v[k]).collect())
                    .collect();
                let z: Vec<Vec<Rat>> = (0..n)
                    .map(|k| (0..n).map(|i| w[k] - w[i]).collect())
                    .collect();

                let direct = closed_triangle_sum(&x, &y, &z);
                let factored = ohmic_triangle_factored(&u, &v, &w);
                assert_eq!(direct, factored);
                assert_eq!(direct, Rat::ZERO);
            }
        }

        // Positive control (n = 3): non-ohmic skew-symmetric pair arrays have nonzero triangle sum.
        let mut x = vec![vec![Rat::ZERO; 3]; 3];
        let mut y = vec![vec![Rat::ZERO; 3]; 3];
        let mut z = vec![vec![Rat::ZERO; 3]; 3];
        x[0][1] = Rat::ONE;
        x[1][0] = Rat::NEG_ONE;
        y[1][2] = Rat::ONE;
        y[2][1] = Rat::NEG_ONE;
        z[2][0] = Rat::ONE;
        z[0][2] = Rat::NEG_ONE;
        assert_eq!(closed_triangle_sum(&x, &y, &z), Rat::ONE);
    }
}
