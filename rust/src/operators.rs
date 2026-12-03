//! Sphere (Hoppe-Yau) and torus (fuzzy-torus) Laplacians, bilinear form B',
//! and an exact trace-free inverse Laplacian solver.

use crate::fp::Fp;
use crate::mat::{Mat, Scalar};
use crate::rat::Rat;

/// Rational-basis su(2) generators for spin s = (N - 1) / 2:
///   S3 = diag(m_i),  m_i = i - (N - 1)/2,
///   S+ e_i = e_{i+1},
///   S- e_i = i (N - i) e_{i-1}.
pub struct SphereOpsRat {
    pub n: usize,
    pub m: Vec<Rat>,
    pub s3: Mat<Rat>,
    pub sp: Mat<Rat>,
    pub sm: Mat<Rat>,
}

impl SphereOpsRat {
    pub fn new(n: usize) -> Self {
        let mut m = Vec::with_capacity(n);
        let mut s3 = Mat::zeros(n);
        let mut sp = Mat::zeros(n);
        let mut sm = Mat::zeros(n);
        let n_i = n as i128;
        for i in 0..n {
            let mi = Rat::new(2 * (i as i128) - (n_i - 1), 2);
            m.push(mi);
            s3.set(i, i, mi);
            if i + 1 < n {
                sp.set(i + 1, i, Rat::ONE);
            }
            if i >= 1 {
                let coeff = (i as i128) * (n_i - (i as i128));
                sm.set(i - 1, i, Rat::from_int(coeff));
            }
        }
        SphereOpsRat { n, m, s3, sp, sm }
    }

    /// Hoppe-Yau Laplacian:
    ///   Lap(W) = [S3, [S3, W]] + (1/2)([S+, [S-, W]] + [S-, [S+, W]]).
    pub fn lap(&self, w: &Mat<Rat>) -> Mat<Rat> {
        let t3 = Mat::comm(&self.s3, &Mat::comm(&self.s3, w));
        let tpm = Mat::comm(&self.sp, &Mat::comm(&self.sm, w));
        let tmp = Mat::comm(&self.sm, &Mat::comm(&self.sp, w));
        let half = Rat::new(1, 2);
        let transverse = Mat::lin(&tpm, &tmp, Rat::ONE, Rat::ONE);
        Mat::lin(&t3, &transverse, Rat::ONE, half)
    }
}

/// Doubled-integer sphere operators reduced modulo p = 2^61 - 1.
///
/// Half-integer handling:
/// When N is even, m_i = i - (N - 1)/2 is a half-integer, and Lap carries a
/// factor of 1/2 in front of the transverse double commutators. To keep every
/// operator entry an exact integer before reducing mod p, we work with the
/// doubled diagonal generator
///     T3 = 2 * S3 = diag(M_i),   M_i = 2*i - (N - 1) in Z,
/// alongside the integer raising/lowering matrices S+ and S-. Then
///     L4(W) = 4 * Lap(W) = [T3, [T3, W]] + 2 * ([S+, [S-, W]] + [S-, [S+, W]])
/// has purely integer coefficients before reduction mod p. Because p = 2^61 - 1
/// is odd, 2 and 4 are units in Z/pZ, so Lap(W) = 4^{-1} * L4(W) and solving
/// Lap(P) = W with trace(P) = 0 is equivalent to solving L4(P) = 4 * W with
/// trace(P) = 0.
pub struct SphereOpsMod {
    pub n: usize,
    /// Exact integer doubled weights M_i = 2 * m_i = 2*i - (N - 1).
    pub two_m_int: Vec<i128>,
    /// Doubled weights M_i reduced mod p.
    pub two_m: Vec<Fp>,
    pub t3: Mat<Fp>,
    pub sp: Mat<Fp>,
    pub sm: Mat<Fp>,
    pub inv4: Fp,
}

impl SphereOpsMod {
    pub fn new(n: usize) -> Self {
        let mut two_m_int = Vec::with_capacity(n);
        let mut two_m = Vec::with_capacity(n);
        let mut t3 = Mat::zeros(n);
        let mut sp = Mat::zeros(n);
        let mut sm = Mat::zeros(n);
        let n_i = n as i128;
        for i in 0..n {
            let mi2 = 2 * (i as i128) - (n_i - 1);
            let mi2_fp = Fp::from_i128(mi2);
            two_m_int.push(mi2);
            two_m.push(mi2_fp);
            t3.set(i, i, mi2_fp);
            if i + 1 < n {
                sp.set(i + 1, i, Fp::ONE);
            }
            if i >= 1 {
                let coeff = (i as i128) * (n_i - (i as i128));
                sm.set(i - 1, i, Fp::from_i128(coeff));
            }
        }
        let inv4 = Fp::from_i128(4).inv();
        SphereOpsMod {
            n,
            two_m_int,
            two_m,
            t3,
            sp,
            sm,
            inv4,
        }
    }

    /// Integer-coefficient operator L4(W) = 4 * Lap(W) over Z/pZ.
    pub fn lap4(&self, w: &Mat<Fp>) -> Mat<Fp> {
        let t3 = Mat::comm(&self.t3, &Mat::comm(&self.t3, w));
        let tpm = Mat::comm(&self.sp, &Mat::comm(&self.sm, w));
        let tmp = Mat::comm(&self.sm, &Mat::comm(&self.sp, w));
        let transverse = Mat::lin(&tpm, &tmp, Fp::ONE, Fp::ONE);
        Mat::lin(&t3, &transverse, Fp::ONE, Fp::from_i128(2))
    }

    /// True Laplacian Lap(W) = 4^{-1} * L4(W) over Z/pZ.
    pub fn lap(&self, w: &Mat<Fp>) -> Mat<Fp> {
        self.lap4(w).scale(self.inv4)
    }

    /// Solve Lap(P_r) = W_r with trace(P_r) = 0 for a batch of right-hand sides
    /// using exact Gauss-Jordan elimination over Z/pZ on the integer-built
    /// system L4(P_r) = 4 * W_r, trace(P_r) = 0.
    pub fn solve_tracefree_batch(&self, rhs_list: &[Mat<Fp>]) -> Result<Vec<Mat<Fp>>, String> {
        let four = Fp::from_i128(4);
        let scaled: Vec<_> = rhs_list.iter().map(|w| w.scale(four)).collect();
        solve_tracefree_batch(self.n, |p| self.lap4(p), &scaled)
    }
}

/// Solve Lap(P) = W, trace(P) = 0 exactly for each right-hand side.
pub(crate) fn solve_tracefree_batch<T: Scalar>(
    n: usize,
    lap: impl Fn(&Mat<T>) -> Mat<T>,
    rhs_list: &[Mat<T>],
) -> Result<Vec<Mat<T>>, String> {
    let nn = n * n;
    let k = rhs_list.len();
    let num_rows = nn + 1;
    let num_cols = nn + k;
    let mut rows = vec![vec![T::ZERO; num_cols]; num_rows];

    // Fill columns of Lap on basis matrices E_{a,b}.
    for col in 0..nn {
        let e = Mat::unit(n, col / n, col % n);
        let le = lap(&e);
        for r in 0..nn {
            rows[r][col] = le.get(r / n, r % n);
        }
        if col / n == col % n {
            rows[nn][col] = T::ONE;
        }
    }

    // Fill right-hand sides W_r (with trace constraint RHS = 0).
    for (rhs_idx, w) in rhs_list.iter().enumerate() {
        for r in 0..nn {
            rows[r][nn + rhs_idx] = w.get(r / n, r % n);
        }
        rows[nn][nn + rhs_idx] = T::ZERO;
    }

    let piv_cols = row_reduce(&mut rows, nn);

    if piv_cols.len() != nn {
        return Err(format!(
            "N={n}: Lap + trace constraint did not have full rank ({} < {nn})",
            piv_cols.len()
        ));
    }
    for q in piv_cols.len()..num_rows {
        for rhs_idx in 0..k {
            if !rows[q][nn + rhs_idx].is_zero() {
                return Err(format!(
                    "N={n}: inconsistent system for RHS #{rhs_idx} (W not in range of Lap)"
                ));
            }
        }
    }

    let mut sols = Vec::with_capacity(k);
    for rhs_idx in 0..k {
        let mut p = Mat::zeros(n);
        for (q, &c) in piv_cols.iter().enumerate() {
            p.set(c / n, c % n, rows[q][nn + rhs_idx]);
        }
        // Independently verify the Laplacian equation and the trace constraint.
        if lap(&p) != rhs_list[rhs_idx] {
            return Err(format!(
                "N={n}: residual check failed for RHS #{rhs_idx} (Lap(P) != W)"
            ));
        }
        if !p.trace().is_zero() {
            return Err(format!(
                "N={n}: trace-free check failed for RHS #{rhs_idx} (trace(P) = {})",
                p.trace()
            ));
        }
        sols.push(p);
    }
    Ok(sols)
}

/// Gauss–Jordan elimination on an augmented matrix, pivoting only in the first `width` columns.
pub(crate) fn row_reduce<T: Scalar>(rows: &mut [Vec<T>], width: usize) -> Vec<usize> {
    let mut pivots = Vec::with_capacity(width.min(rows.len()));
    for col in 0..width {
        let rank = pivots.len();
        let Some(pivot) = (rank..rows.len()).find(|&r| !rows[r][col].is_zero()) else {
            continue;
        };
        rows.swap(rank, pivot);
        let inverse = rows[rank][col].inv();
        for value in &mut rows[rank][col..] {
            if !value.is_zero() {
                *value = *value * inverse;
            }
        }
        let pivot_row = rows[rank].clone();
        for (r, row) in rows.iter_mut().enumerate() {
            let factor = row[col];
            if r != rank && !factor.is_zero() {
                for (value, &p) in row[col..].iter_mut().zip(&pivot_row[col..]) {
                    if !p.is_zero() {
                        *value -= factor * p;
                    }
                }
            }
        }
        pivots.push(col);
        if pivots.len() == rows.len() {
            break;
        }
    }
    pivots
}

/// Fuzzy-torus Laplacian:
///   (Lap W)_{i,j} = sigma[(j - i) mod N] * W_{i,j}
///                 + c * (W_{(i+1) mod N, (j+1) mod N} + W_{(i-1) mod N, (j-1) mod N}).
pub struct TorusOpsRat {
    pub n: usize,
    pub sigma: Vec<Rat>,
    pub c: Rat,
}

impl TorusOpsRat {
    pub fn new(sigma: Vec<Rat>, c: Rat) -> Self {
        let n = sigma.len();
        assert!(n >= 1, "TorusOpsRat requires N >= 1");
        TorusOpsRat { n, sigma, c }
    }

    pub fn lap(&self, w: &Mat<Rat>) -> Mat<Rat> {
        let n = self.n;
        let mut out = Mat::zeros(n);
        for i in 0..n {
            let ip = (i + 1) % n;
            let im = (i + n - 1) % n;
            for j in 0..n {
                let jp = (j + 1) % n;
                let jm = (j + n - 1) % n;
                let diag_off = (j + n - i) % n;
                let mut v = self.sigma[diag_off] * w.get(i, j);
                let shift_sum = w.get(ip, jp) + w.get(im, jm);
                if !shift_sum.is_zero() {
                    v += self.c * shift_sum;
                }
                out.set(i, j, v);
            }
        }
        out
    }
}

/// Bilinear form B'(A, C) = [A, Lap(C)] - [Lap(A), C] given precomputed Lap(A) and Lap(C).
pub fn b_prime_with_laps<T: Scalar>(
    a: &Mat<T>,
    lap_a: &Mat<T>,
    c: &Mat<T>,
    lap_c: &Mat<T>,
) -> Mat<T> {
    let t1 = Mat::comm(a, lap_c);
    let t2 = Mat::comm(lap_a, c);
    Mat::lin(&t1, &t2, T::ONE, -T::ONE)
}
