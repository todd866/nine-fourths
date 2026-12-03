//! Exact algebraic checks for "the whole versus its cuts" (items A through E).
//!
//! Covers:
//! - A: Tripod arithmetic and arithmetic-harmonic mean gap over `Rat`.
//! - B: Rectangular excess law and comparison with `(3/4)(x + y + z)` over `Rat`.
//! - C: Exact flattening ranks and slice-rank separation for `T_n` vs `D_{n^2}` over `Rat` and `Fp`.
//! - D: 3x3 block commutator containing integer matrix multiplication up to block size 6.
//! - E: Exact Fourier-space verification of Pass T's 3-torus construction for `m = 1` and `m = 3`
//!      in `Q(i, sqrt(3))`, checking `(curl N)_3(s) = a_s b_s`, Leray pairing, and `|k|_inf <= 4m-1`.

use std::collections::BTreeMap;
use std::ops::{Add, AddAssign, Mul, Neg, Sub};

use crate::fp::Fp;
use crate::mat::{Mat, Scalar};
use crate::rat::Rat;
use crate::rng::SplitMix64;

/// Summary report returned by `check_whole_and_cuts()`.
#[derive(Debug)]
pub struct WholeReport {
    pub tripod_triples: usize,
    pub rect_triples: usize,
    pub rect_active: usize,
    pub rect_flat: usize,
    pub cut_ranks_n2: ([usize; 3], [usize; 3]),
    pub cut_ranks_n3: ([usize; 3], [usize; 3]),
    pub comm_trials: usize,
    pub torus_m1_support: [i32; 3],
    pub torus_m1_modes: usize,
    pub torus_m3_support: [i32; 3],
    pub torus_m3_modes: usize,
    pub torus_m3_trials: usize,
}

// ============================================================================
// A. Tripod arithmetic over the rationals
// ============================================================================

/// Tripod price `D(a, b, c) = (a + b + c) - (1/a + 1/b + 1/c)^(-1)` for positive rationals.
pub fn tripod_price(a: Rat, b: Rat, c: Rat) -> Rat {
    (a + b + c) - (a.inv() + b.inv() + c.inv()).inv()
}

/// Check item A1 and A2: AM-HM tripod bound, equality iff equal arms, 3/8 arms, and unit arms.
pub fn check_tripod_arithmetic() -> Result<usize, String> {
    let grid = [
        Rat::new(1, 5),
        Rat::new(1, 3),
        Rat::new(3, 8),
        Rat::new(1, 2),
        Rat::new(2, 3),
        Rat::ONE,
        Rat::new(3, 2),
        Rat::from_int(2),
        Rat::from_int(3),
        Rat::from_int(5),
    ];
    let eight_ninths = Rat::new(8, 9);
    let nine = Rat::from_int(9);
    let mut count = 0usize;

    for &a in &grid {
        for &b in &grid {
            for &c in &grid {
                let price = tripod_price(a, b, c);
                let bound = eight_ninths * (a + b + c);
                let gap = price - bound;
                let expected_gap = (a * (b - c) * (b - c)
                    + b * (c - a) * (c - a)
                    + c * (a - b) * (a - b))
                    / (nine * (a * b + b * c + c * a));
                if gap != expected_gap {
                    return Err(format!("A1 gap identity failed at ({a}, {b}, {c})"));
                }
                if price < bound {
                    return Err(format!("A1 inequality failed at ({a}, {b}, {c})"));
                }
                let equal = a == b && b == c;
                if (price == bound) != equal {
                    return Err(format!("A1 equality iff failed at ({a}, {b}, {c})"));
                }
                count += 1;
            }
        }
    }

    // A1 instance and A2: arms 3/8 give price 1, wires 3/4, three wires 9/4.
    let a = Rat::new(3, 8);
    if tripod_price(a, a, a) != Rat::ONE {
        return Err("A1/A2: tripod_price(3/8, 3/8, 3/8) != 1".into());
    }
    let wire = a + a;
    if wire != Rat::new(3, 4) || wire + wire + wire != Rat::new(9, 4) {
        return Err("A2: 3/8 arms wire arithmetic failed".into());
    }

    // A2: unit-arm tripod has D(1,1,1) = 3 - 1/3 = 8/3 and ratio 6/(8/3) = 9/4.
    let d111 = tripod_price(Rat::ONE, Rat::ONE, Rat::ONE);
    if d111 != Rat::from_int(3) - Rat::new(1, 3) || d111 != Rat::new(8, 3) {
        return Err(format!("A2: D(1,1,1) = {d111}, expected 8/3"));
    }
    if Rat::from_int(6) / d111 != Rat::new(9, 4) {
        return Err("A2: 6 / D(1,1,1) != 9/4".into());
    }

    Ok(count)
}

// ============================================================================
// B. The rectangular law over the rationals
// ============================================================================

/// Rectangular excess `max(0, (x+y)z - xy)^2 / (4xyz)` for positive rationals.
pub fn rect_excess(x: Rat, y: Rat, z: Rat) -> Rat {
    let raw = (x + y) * z - x * y;
    let pos = if raw > Rat::ZERO { raw } else { Rat::ZERO };
    (pos * pos) / (Rat::from_int(4) * x * y * z)
}

/// Rectangular exponent `x + y + excess(x, y, z)`.
pub fn rect_exponent(x: Rat, y: Rat, z: Rat) -> Rat {
    x + y + rect_excess(x, y, z)
}

/// Extremal-price value `(3/4)(x + y + z)`.
pub fn extremal_price(x: Rat, y: Rat, z: Rat) -> Rat {
    Rat::new(3, 4) * (x + y + z)
}

/// Check items B1, B2, B3 densely over sorted positive rational triples `x >= y >= z > 0`.
pub fn check_rectangular_law() -> Result<(usize, usize, usize), String> {
    // B1 specific exact points and square-base formula.
    if rect_excess(Rat::ONE, Rat::ONE, Rat::ONE) != Rat::new(1, 4) {
        return Err("B1: excess(1,1,1) != 1/4".into());
    }
    if rect_excess(Rat::ONE, Rat::ONE, Rat::new(1, 2)) != Rat::ZERO {
        return Err("B1: excess(1,1,1/2) != 0".into());
    }
    for num in 10..=20i128 {
        let t = Rat::new(num, 20);
        let got = rect_excess(Rat::ONE, Rat::ONE, t);
        let two_t_m1 = Rat::from_int(2) * t - Rat::ONE;
        let expected = (two_t_m1 * two_t_m1) / (Rat::from_int(4) * t);
        if got != expected {
            return Err(format!("B1: excess(1,1,{t}) = {got}, expected {expected}"));
        }
    }

    // Dense grid of positive rationals (sorted triples x >= y >= z > 0).
    let vals = [
        Rat::new(1, 10),
        Rat::new(1, 6),
        Rat::new(1, 4),
        Rat::new(1, 3),
        Rat::new(2, 5),
        Rat::new(1, 2),
        Rat::new(3, 5),
        Rat::new(2, 3),
        Rat::new(3, 4),
        Rat::new(4, 5),
        Rat::ONE,
        Rat::new(5, 4),
        Rat::new(3, 2),
        Rat::from_int(2),
        Rat::new(5, 2),
        Rat::from_int(3),
        Rat::from_int(4),
        Rat::from_int(6),
    ];

    let mut total = 0usize;
    let mut active = 0usize;
    let mut flat = 0usize;

    let mut check_triple = |x: Rat, y: Rat, z: Rat| -> Result<(), String> {
        let ex = rect_excess(x, y, z);
        let threshold = (x * y) / (x + y);
        // B1: excess = 0 iff z <= xy/(x+y).
        if (ex == Rat::ZERO) != (z <= threshold) {
            return Err(format!("B1 threshold failed at ({x}, {y}, {z})"));
        }
        // B2: reciprocal identity when (x+y)z >= xy.
        if (x + y) * z >= x * y {
            active += 1;
            let s = x.inv() + y.inv() - z.inv();
            let rhs = (x * y * z / Rat::from_int(4)) * s * s;
            if ex != rhs {
                return Err(format!("B2 reciprocal identity failed at ({x}, {y}, {z})"));
            }
        } else {
            flat += 1;
        }
        // B3: x + y + excess(x,y,z) >= (3/4)(x+y+z) with equality iff x = y = z.
        let exp = rect_exponent(x, y, z);
        let bench = extremal_price(x, y, z);
        if exp < bench {
            return Err(format!(
                "B3 bound failed at ({x}, {y}, {z}): exp={exp} < bench={bench}"
            ));
        }
        let is_cube = x == y && y == z;
        if (exp == bench) != is_cube {
            return Err(format!("B3 equality iff failed at ({x}, {y}, {z})"));
        }
        total += 1;
        Ok(())
    };

    for i in 0..vals.len() {
        for j in 0..=i {
            for k in 0..=j {
                check_triple(vals[i], vals[j], vals[k])?;
            }
        }
    }

    // Also test exact threshold points z = xy/(x+y) for every pair x >= y.
    for i in 0..vals.len() {
        for j in 0..=i {
            let x = vals[i];
            let y = vals[j];
            let z_star = (x * y) / (x + y);
            check_triple(x, y, z_star)?;
        }
    }

    Ok((total, active, flat))
}

// ============================================================================
// C. Cuts do not fix the whole (T_n vs D_{n^2})
// ============================================================================

/// A 0/1 three-tensor of side `d` stored in row-major order `a * d^2 + b * d + c`.
#[derive(Clone, Debug)]
pub struct BinTensor3 {
    pub d: usize,
    pub data: Vec<u8>,
}

impl BinTensor3 {
    /// Build the `n x n` matrix multiplication tensor `T_n` on `(n^2)^3`.
    pub fn mul_tensor(n: usize) -> Self {
        let d = n * n;
        let mut data = vec![0u8; d * d * d];
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    let a = i * n + j;
                    let b = j * n + k;
                    let c = k * n + i;
                    data[(a * d + b) * d + c] = 1;
                }
            }
        }
        Self { d, data }
    }

    /// Build the diagonal tensor `D_d` on `d^3`.
    pub fn diag_tensor(d: usize) -> Self {
        let mut data = vec![0u8; d * d * d];
        for a in 0..d {
            data[(a * d + a) * d + a] = 1;
        }
        Self { d, data }
    }

    #[inline]
    pub fn get(&self, a: usize, b: usize, c: usize) -> u8 {
        self.data[(a * self.d + b) * self.d + c]
    }

    /// Mode-`mode` flattening (`mode` in 0, 1, 2) as a `d x d^2` matrix over scalar field `T`.
    pub fn flatten<T: Scalar>(&self, mode: usize) -> Vec<Vec<T>> {
        let d = self.d;
        let mut mat = vec![vec![T::ZERO; d * d]; d];
        for a in 0..d {
            for b in 0..d {
                for c in 0..d {
                    let v = self.get(a, b, c);
                    if v != 0 {
                        let (row, col) = match mode {
                            0 => (a, b * d + c),
                            1 => (b, c * d + a),
                            2 => (c, a * d + b),
                            _ => panic!("invalid flattening mode {mode}"),
                        };
                        mat[row][col] = T::ONE;
                    }
                }
            }
        }
        mat
    }

    /// Mode-`mode` slice contracted with dual vector `alpha` of length `d`, as a `d x d` matrix.
    pub fn slice<T: Scalar>(&self, mode: usize, alpha: &[T]) -> Vec<Vec<T>> {
        let d = self.d;
        assert_eq!(alpha.len(), d);
        let mut mat = vec![vec![T::ZERO; d]; d];
        for a in 0..d {
            for b in 0..d {
                for c in 0..d {
                    if self.get(a, b, c) != 0 {
                        match mode {
                            0 => mat[b][c] += alpha[a],
                            1 => mat[c][a] += alpha[b],
                            2 => mat[a][b] += alpha[c],
                            _ => panic!("invalid slice mode {mode}"),
                        }
                    }
                }
            }
        }
        mat
    }
}

/// Exact Gaussian elimination rank of an `r x c` matrix over any exact `Scalar` field (`Rat` or `Fp`).
pub fn matrix_rank<T: Scalar>(mut mat: Vec<Vec<T>>) -> usize {
    if mat.is_empty() || mat[0].is_empty() {
        return 0;
    }
    let rows = mat.len();
    let cols = mat[0].len();
    let mut rank = 0usize;
    for col in 0..cols {
        let Some(pivot) = (rank..rows).find(|&r| !mat[r][col].is_zero()) else {
            continue;
        };
        mat.swap(rank, pivot);
        let inv_piv = mat[rank][col].inv();
        let (used, rest) = mat.split_at_mut(rank + 1);
        let pivot_row = &used[rank];
        for row in rest {
            if !row[col].is_zero() {
                let factor = row[col] * inv_piv;
                for (entry, &piv_entry) in row[col..].iter_mut().zip(&pivot_row[col..]) {
                    *entry -= factor * piv_entry;
                }
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
}

/// Check item C for `n = 2` and `n = 3`: equal flattening ranks and slice-rank separation over `Rat` and `Fp`.
pub fn check_cuts_vs_whole() -> Result<(([usize; 3], [usize; 3]), ([usize; 3], [usize; 3])), String> {
    let mut rng = SplitMix64::new(0xC007_5000_0001);
    let mut results = Vec::new();

    for n in [2usize, 3usize] {
        let d = n * n;
        let t_n = BinTensor3::mul_tensor(n);
        let d_n2 = BinTensor3::diag_tensor(d);

        let mut t_ranks = [0usize; 3];
        let mut d_ranks = [0usize; 3];

        for mode in 0..3 {
            let rt_q = matrix_rank(t_n.flatten::<Rat>(mode));
            let rt_p = matrix_rank(t_n.flatten::<Fp>(mode));
            let rd_q = matrix_rank(d_n2.flatten::<Rat>(mode));
            let rd_p = matrix_rank(d_n2.flatten::<Fp>(mode));
            if rt_q != d || rt_p != d || rd_q != d || rd_p != d {
                return Err(format!(
                    "C flattening rank mismatch at n={n}, mode={mode}: T=({rt_q},{rt_p}), D=({rd_q},{rd_p}), expected {d}"
                ));
            }
            t_ranks[mode] = rt_q;
            d_ranks[mode] = rd_q;

            // Every basis slice of D_{n^2} has exact rank 1 over Rat and Fp.
            for idx in 0..d {
                let mut e_q = vec![Rat::ZERO; d];
                let mut e_p = vec![Fp::ZERO; d];
                e_q[idx] = Rat::ONE;
                e_p[idx] = Fp::ONE;
                if matrix_rank(d_n2.slice(mode, &e_q)) != 1
                    || matrix_rank(d_n2.slice(mode, &e_p)) != 1
                {
                    return Err(format!(
                        "C: D_{d} basis slice {idx} mode {mode} did not have rank 1"
                    ));
                }

                // Every basis slice of T_n has exact rank n over Rat and Fp.
                if matrix_rank(t_n.slice(mode, &e_q)) != n
                    || matrix_rank(t_n.slice(mode, &e_p)) != n
                {
                    return Err(format!(
                        "C: T_{n} basis slice {idx} mode {mode} did not have rank {n}"
                    ));
                }
            }

            // Random nonzero slices of T_n always have rank >= n (and equal n * rank(A)).
            for _ in 0..25 {
                let mut alpha_q = Vec::with_capacity(d);
                let mut alpha_p = Vec::with_capacity(d);
                for _ in 0..d {
                    let v = rng.gen_range_i128(-5, 5);
                    alpha_q.push(Rat::from_int(v));
                    alpha_p.push(Fp::from_i128(v));
                }
                if alpha_q.iter().all(|x| x.is_zero()) {
                    alpha_q[0] = Rat::ONE;
                    alpha_p[0] = Fp::ONE;
                }
                let rk_q = matrix_rank(t_n.slice(mode, &alpha_q));
                let rk_p = matrix_rank(t_n.slice(mode, &alpha_p));
                // Build the n x n matrix represented by alpha to verify rank(slice) == n * rank(A).
                let mut a_mat = vec![vec![Rat::ZERO; n]; n];
                for i in 0..n {
                    for j in 0..n {
                        a_mat[i][j] = alpha_q[i * n + j];
                    }
                }
                let rk_a = matrix_rank(a_mat);
                if rk_q < n || rk_q != n * rk_a || rk_p != rk_q {
                    return Err(format!(
                        "C: T_{n} random slice mode {mode} had rank ({rk_q}, {rk_p}), expected {}",
                        n * rk_a
                    ));
                }
            }
        }
        results.push((t_ranks, d_ranks));
    }

    Ok((results[0], results[1]))
}

// ============================================================================
// D. The commutator contains matrix multiplication
// ============================================================================

/// Embed an `m x m` matrix `A` into block `(1, 2)` (0-based `(0, 1)`) of a `3m x 3m` matrix.
pub fn embed_block12(a: &Mat<Rat>) -> Mat<Rat> {
    let m = a.dim();
    let mut out = Mat::<Rat>::zeros(3 * m);
    for i in 0..m {
        for j in 0..m {
            out.set(i, m + j, a.get(i, j));
        }
    }
    out
}

/// Embed an `m x m` matrix `B` into block `(2, 3)` (0-based `(1, 2)`) of a `3m x 3m` matrix.
pub fn embed_block23(b: &Mat<Rat>) -> Mat<Rat> {
    let m = b.dim();
    let mut out = Mat::<Rat>::zeros(3 * m);
    for i in 0..m {
        for j in 0..m {
            out.set(m + i, 2 * m + j, b.get(i, j));
        }
    }
    out
}

/// Extract block `(1, 3)` (0-based `(0, 2)`) of a `3m x 3m` matrix.
pub fn extract_block13(big: &Mat<Rat>, m: usize) -> Mat<Rat> {
    let mut out = Mat::<Rat>::zeros(m);
    for i in 0..m {
        for k in 0..m {
            out.set(i, k, big.get(i, 2 * m + k));
        }
    }
    out
}

/// Check item D: 3x3 block commutator and general `alpha XY + beta YX` for random integer blocks up to size 6.
pub fn check_block_commutator() -> Result<usize, String> {
    let mut rng = SplitMix64::new(0xD000_C0AA_0001);
    let mut trials = 0usize;

    for m in 1..=6usize {
        for _ in 0..10 {
            let mut a = Mat::<Rat>::zeros(m);
            let mut b = Mat::<Rat>::zeros(m);
            for i in 0..m {
                for j in 0..m {
                    a.set(i, j, Rat::from_int(rng.gen_range_i128(-9, 9)));
                    b.set(i, j, Rat::from_int(rng.gen_range_i128(-9, 9)));
                }
            }
            let ab = Mat::mul(&a, &b);
            let u12 = embed_block12(&a);
            let u23 = embed_block23(&b);

            // Commutator [U12(A), U23(B)] has AB in block (1,3) and zeros everywhere else.
            let comm = Mat::comm(&u12, &u23);
            if extract_block13(&comm, m) != ab {
                return Err(format!("D: block (1,3) of [U12(A), U23(B)] != AB at m={m}"));
            }
            for r in 0..(3 * m) {
                for c in 0..(3 * m) {
                    if !(r < m && c >= 2 * m) && !comm.get(r, c).is_zero() {
                        return Err(format!(
                            "D: unexpected nonzero outside block (1,3) at ({r},{c}), m={m}"
                        ));
                    }
                }
            }

            // Reversing gives -AB in block (1,3).
            let rev = Mat::comm(&u23, &u12);
            if extract_block13(&rev, m) != ab.scale(Rat::NEG_ONE) {
                return Err(format!("D: block (1,3) of [U23(B), U12(A)] != -AB at m={m}"));
            }

            // General combination alpha*XY + beta*YX isolates alpha*AB and (reversed) beta*AB.
            let alpha = Rat::from_int(rng.gen_range_i128(-7, 7));
            let beta = Rat::from_int(rng.gen_range_i128(-7, 7));
            let fwd = Mat::lin(&Mat::mul(&u12, &u23), &Mat::mul(&u23, &u12), alpha, beta);
            let bwd = Mat::lin(&Mat::mul(&u23, &u12), &Mat::mul(&u12, &u23), alpha, beta);
            if extract_block13(&fwd, m) != ab.scale(alpha) {
                return Err(format!("D: forward combo failed at m={m}"));
            }
            if extract_block13(&bwd, m) != ab.scale(beta) {
                return Err(format!("D: reversed combo failed at m={m}"));
            }
            trials += 1;
        }
    }

    Ok(trials)
}

// ============================================================================
// E. Exact Fourier-space check of Pass T's 3-torus construction (m = 1 and m = 3)
// ============================================================================

/// Exact element of the cyclotomic field `Q(i, sqrt(3)) = Q(zeta_12)`:
/// represents `a + b*i + c*sqrt(3) + d*i*sqrt(3)`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct Q12 {
    pub a: Rat,
    pub b: Rat,
    pub c: Rat,
    pub d: Rat,
}

impl Q12 {
    pub const ZERO: Self = Self {
        a: Rat::ZERO,
        b: Rat::ZERO,
        c: Rat::ZERO,
        d: Rat::ZERO,
    };
    pub const ONE: Self = Self {
        a: Rat::ONE,
        b: Rat::ZERO,
        c: Rat::ZERO,
        d: Rat::ZERO,
    };
    pub const I: Self = Self {
        a: Rat::ZERO,
        b: Rat::ONE,
        c: Rat::ZERO,
        d: Rat::ZERO,
    };

    pub const fn from_rat(r: Rat) -> Self {
        Self {
            a: r,
            b: Rat::ZERO,
            c: Rat::ZERO,
            d: Rat::ZERO,
        }
    }

    pub const fn from_int(n: i128) -> Self {
        Self::from_rat(Rat::from_int(n))
    }

    /// Primitive cube root of unity `zeta_3 = e^(2*pi*i/3) = -1/2 + (1/2)*i*sqrt(3)`.
    pub fn zeta3() -> Self {
        Self {
            a: Rat::new(-1, 2),
            b: Rat::ZERO,
            c: Rat::ZERO,
            d: Rat::new(1, 2),
        }
    }

    /// Exact value of `e^(2*pi*i * exp / m)` for `m = 1` or `m = 3`.
    pub fn root_of_unity(m: i32, exp: i32) -> Self {
        match m {
            1 => Self::ONE,
            3 => match exp.rem_euclid(3) {
                0 => Self::ONE,
                1 => Self::zeta3(),
                2 => Self {
                    a: Rat::new(-1, 2),
                    b: Rat::ZERO,
                    c: Rat::ZERO,
                    d: Rat::new(-1, 2),
                },
                _ => unreachable!(),
            },
            _ => panic!("root_of_unity only implemented for m = 1 or m = 3, got {m}"),
        }
    }

    pub fn is_zero(self) -> bool {
        self.a.is_zero() && self.b.is_zero() && self.c.is_zero() && self.d.is_zero()
    }

    /// Complex conjugate `a - b*i + c*sqrt(3) - d*i*sqrt(3)`.
    pub fn conj(self) -> Self {
        Self {
            a: self.a,
            b: -self.b,
            c: self.c,
            d: -self.d,
        }
    }

    pub fn scale_rat(self, s: Rat) -> Self {
        Self {
            a: self.a * s,
            b: self.b * s,
            c: self.c * s,
            d: self.d * s,
        }
    }
}

impl Add for Q12 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
            c: self.c + rhs.c,
            d: self.d + rhs.d,
        }
    }
}

impl AddAssign for Q12 {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Q12 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            a: self.a - rhs.a,
            b: self.b - rhs.b,
            c: self.c - rhs.c,
            d: self.d - rhs.d,
        }
    }
}

impl Neg for Q12 {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            a: -self.a,
            b: -self.b,
            c: -self.c,
            d: -self.d,
        }
    }
}

impl Mul for Q12 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let three = Rat::from_int(3);
        Self {
            a: self.a * rhs.a - self.b * rhs.b + three * self.c * rhs.c - three * self.d * rhs.d,
            b: self.a * rhs.b + self.b * rhs.a + three * self.c * rhs.d + three * self.d * rhs.c,
            c: self.a * rhs.c + self.c * rhs.a - self.b * rhs.d - self.d * rhs.b,
            d: self.a * rhs.d + self.d * rhs.a + self.b * rhs.c + self.c * rhs.b,
        }
    }
}

/// Exact 3D trigonometric polynomial `sum_k c_k e^(i k . x)` with `Q12` coefficients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TrigPoly {
    pub modes: BTreeMap<[i32; 3], Q12>,
}

impl TrigPoly {
    pub fn zero() -> Self {
        Self {
            modes: BTreeMap::new(),
        }
    }

    pub fn add_mode(&mut self, k: [i32; 3], c: Q12) {
        if c.is_zero() {
            return;
        }
        let next = match self.modes.get(&k) {
            Some(&old) => old + c,
            None => c,
        };
        if next.is_zero() {
            self.modes.remove(&k);
        } else {
            self.modes.insert(k, next);
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (&k, &c) in &other.modes {
            out.add_mode(k, c);
        }
        out
    }

    pub fn sub(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (&k, &c) in &other.modes {
            out.add_mode(k, -c);
        }
        out
    }

    pub fn scale_rat(&self, s: Rat) -> Self {
        if s.is_zero() {
            return Self::zero();
        }
        let mut out = Self::zero();
        for (&k, &c) in &self.modes {
            out.add_mode(k, c.scale_rat(s));
        }
        out
    }

    /// Exact Fourier convolution (pointwise product on `T^3`).
    pub fn mul(&self, other: &Self) -> Self {
        let mut out = Self::zero();
        for (&k1, &c1) in &self.modes {
            for (&k2, &c2) in &other.modes {
                let k = [k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2]];
                out.add_mode(k, c1 * c2);
            }
        }
        out
    }

    /// Partial derivative `d/dx_axis`, multiplying each mode `k` by `i * k[axis]`.
    pub fn deriv(&self, axis: usize) -> Self {
        let mut out = Self::zero();
        for (&k, &c) in &self.modes {
            let ka = k[axis];
            if ka != 0 {
                let ik = Q12::I.scale_rat(Rat::from_int(ka as i128));
                out.add_mode(k, c * ik);
            }
        }
        out
    }

    /// Exact evaluation at grid point `s = (2*pi/m) * j` for `m = 1` or `m = 3`.
    pub fn eval_grid(&self, m: i32, j: [i32; 3]) -> Q12 {
        let mut acc = Q12::ZERO;
        for (&k, &c) in &self.modes {
            let dot = k[0] * j[0] + k[1] * j[1] + k[2] * j[2];
            acc += c * Q12::root_of_unity(m, dot);
        }
        acc
    }

    /// Check reality condition `hat(p)(-k) = conj(hat(p)(k))` for every mode `k`.
    pub fn is_real(&self) -> bool {
        for (&k, &c) in &self.modes {
            let neg_k = [-k[0], -k[1], -k[2]];
            let other = self.modes.get(&neg_k).copied().unwrap_or(Q12::ZERO);
            if other != c.conj() {
                return false;
            }
        }
        true
    }

    /// Componentwise maximum `(|k1|, |k2|, |k3|)` over the exact nonzero Fourier support.
    pub fn max_abs_coords(&self) -> [i32; 3] {
        let mut m = [0i32; 3];
        for &k in self.modes.keys() {
            for a in 0..3 {
                m[a] = m[a].max(k[a].abs());
            }
        }
        m
    }
}

/// Build the exact degree-`(m-1)/2` trigonometric interpolant of grid values `vals` on `{0..m-1}^3`.
pub fn trig_interpolant(m: i32, vals: &[Rat]) -> TrigPoly {
    let mu = m as usize;
    assert_eq!(vals.len(), mu * mu * mu);
    let half = (m - 1) / 2;
    let inv_vol = Rat::new(1, (mu * mu * mu) as i128);
    let mut poly = TrigPoly::zero();
    for k0 in -half..=half {
        for k1 in -half..=half {
            for k2 in -half..=half {
                let mut sum = Q12::ZERO;
                for j0 in 0..m {
                    for j1 in 0..m {
                        for j2 in 0..m {
                            let idx = ((j0 as usize) * mu + (j1 as usize)) * mu + (j2 as usize);
                            let dot = k0 * j0 + k1 * j1 + k2 * j2;
                            let phase = Q12::root_of_unity(m, -dot);
                            sum += phase.scale_rat(vals[idx]);
                        }
                    }
                }
                poly.add_mode([k0, k1, k2], sum.scale_rat(inv_vol));
            }
        }
    }
    poly
}

/// Build `h_axis(x) = sin(m * x_axis) / m = (-i / (2m)) e^(i m x_axis) + (i / (2m)) e^(-i m x_axis)`.
fn trig_h(m: i32, axis: usize) -> TrigPoly {
    let mut p = TrigPoly::zero();
    let coeff = Q12::I.scale_rat(Rat::new(1, (2 * m) as i128));
    let mut kp = [0i32; 3];
    let mut km = [0i32; 3];
    kp[axis] = m;
    km[axis] = -m;
    p.add_mode(kp, -coeff);
    p.add_mode(km, coeff);
    p
}

/// Apply `D = (d_2, -d_1, 0)` (0-based axes 1 and 0) to a scalar trigonometric polynomial.
fn apply_d(phi: &TrigPoly) -> [TrigPoly; 3] {
    [
        phi.deriv(1),
        phi.deriv(0).scale_rat(Rat::NEG_ONE),
        TrigPoly::zero(),
    ]
}

/// Exact pass-T verification for one `(m, a, b, c)` instance: returns `(max_coords, mode_count)`.
pub fn verify_pass_t_instance(
    m: i32,
    a_grid: &[Rat],
    b_grid: &[Rat],
    c_grid: &[Rat],
) -> Result<([i32; 3], usize), String> {
    let mu = m as usize;
    let n_sites = mu * mu * mu;
    assert_eq!(a_grid.len(), n_sites);
    assert_eq!(b_grid.len(), n_sites);
    assert_eq!(c_grid.len(), n_sites);

    let f = trig_interpolant(m, a_grid);
    let g = trig_interpolant(m, b_grid);

    // Check interpolants recover a_s and b_s exactly at every grid point.
    for j0 in 0..m {
        for j1 in 0..m {
            for j2 in 0..m {
                let idx = ((j0 as usize) * mu + (j1 as usize)) * mu + (j2 as usize);
                if f.eval_grid(m, [j0, j1, j2]) != Q12::from_rat(a_grid[idx]) {
                    return Err(format!("E(m={m}): f interpolant mismatch at ({j0},{j1},{j2})"));
                }
                if g.eval_grid(m, [j0, j1, j2]) != Q12::from_rat(b_grid[idx]) {
                    return Err(format!("E(m={m}): g interpolant mismatch at ({j0},{j1},{j2})"));
                }
            }
        }
    }

    let h1 = trig_h(m, 0);
    let h2 = trig_h(m, 1);
    let h1_cubed = h1.mul(&h1).mul(&h1);

    // u = D(f h_2), v = -D(g h_1^3) / 6.
    let u = apply_d(&f.mul(&h2));
    let v_raw = apply_d(&g.mul(&h1_cubed));
    let neg_sixth = Rat::new(-1, 6);
    let v = [
        v_raw[0].scale_rat(neg_sixth),
        v_raw[1].scale_rat(neg_sixth),
        v_raw[2].scale_rat(neg_sixth),
    ];

    // Verify reality, mean-zero, and divergence-free on both u and v.
    for (name, field) in [("u", &u), ("v", &v)] {
        for comp in field {
            if !comp.is_real() {
                return Err(format!("E(m={m}): {name} failed reality check"));
            }
            if comp.modes.contains_key(&[0, 0, 0]) {
                return Err(format!("E(m={m}): {name} is not mean-zero"));
            }
        }
        let div = field[0].deriv(0).add(&field[1].deriv(1)).add(&field[2].deriv(2));
        if !div.modes.is_empty() {
            return Err(format!("E(m={m}): {name} is not divergence-free"));
        }
    }

    // Compute N = (u . grad) v + (v . grad) u exactly in Fourier space.
    let mut n_field = [TrigPoly::zero(), TrigPoly::zero(), TrigPoly::zero()];
    for comp in 0..3 {
        let mut acc = TrigPoly::zero();
        for axis in 0..3 {
            acc = acc.add(&u[axis].mul(&v[comp].deriv(axis)));
            acc = acc.add(&v[axis].mul(&u[comp].deriv(axis)));
        }
        n_field[comp] = acc;
    }

    // Compute exact Fourier support bounds of N and verify |k|_inf <= 4m - 1.
    let mut max_coords = [0i32; 3];
    let mut all_modes = BTreeMap::<[i32; 3], ()>::new();
    for comp in &n_field {
        let mc = comp.max_abs_coords();
        for a in 0..3 {
            max_coords[a] = max_coords[a].max(mc[a]);
        }
        for &k in comp.modes.keys() {
            all_modes.insert(k, ());
        }
    }
    let max_inf = max_coords[0].max(max_coords[1]).max(max_coords[2]);
    if max_inf > 4 * m - 1 {
        return Err(format!(
            "E(m={m}): Fourier support |k|_inf = {max_inf} exceeds 4m-1 = {}",
            4 * m - 1
        ));
    }

    // Verify (curl N)_3(s) = a_s * b_s with exact zero residual at every grid point s.
    let curl_n3 = n_field[1].deriv(0).sub(&n_field[0].deriv(1));
    for j0 in 0..m {
        for j1 in 0..m {
            for j2 in 0..m {
                let idx = ((j0 as usize) * mu + (j1 as usize)) * mu + (j2 as usize);
                let got = curl_n3.eval_grid(m, [j0, j1, j2]);
                let expected = Q12::from_rat(a_grid[idx] * b_grid[idx]);
                let residual = got - expected;
                if !residual.is_zero() {
                    return Err(format!(
                        "E(m={m}): nonzero curl residual at ({j0},{j1},{j2}): {residual:?}"
                    ));
                }
            }
        }
    }

    // Also verify the Leray-projected Riesz pairing -<w(c), P[N]> = sum_s a_s b_s c_s exactly.
    let mut pairing = Q12::ZERO;
    for &k in all_modes.keys() {
        let k_sq = (k[0] as i128).pow(2) + (k[1] as i128).pow(2) + (k[2] as i128).pow(2);
        if k_sq == 0 {
            continue;
        }
        let nk = [
            n_field[0].modes.get(&k).copied().unwrap_or(Q12::ZERO),
            n_field[1].modes.get(&k).copied().unwrap_or(Q12::ZERO),
            n_field[2].modes.get(&k).copied().unwrap_or(Q12::ZERO),
        ];
        // P[N](k) = N(k) - ((k . N(k)) / |k|^2) * k
        let k_dot_n = nk[0].scale_rat(Rat::from_int(k[0] as i128))
            + nk[1].scale_rat(Rat::from_int(k[1] as i128))
            + nk[2].scale_rat(Rat::from_int(k[2] as i128));
        let inv_ksq = Rat::new(1, k_sq);
        let pnk = [
            nk[0] - k_dot_n.scale_rat(Rat::from_int(k[0] as i128) * inv_ksq),
            nk[1] - k_dot_n.scale_rat(Rat::from_int(k[1] as i128) * inv_ksq),
            nk[2] - k_dot_n.scale_rat(Rat::from_int(k[2] as i128) * inv_ksq),
        ];
        // hat(w)(k) = i * (-k_2, k_1, 0) * sum_s c_s e^(-i k . s)
        let mut c_sum = Q12::ZERO;
        for j0 in 0..m {
            for j1 in 0..m {
                for j2 in 0..m {
                    let idx = ((j0 as usize) * mu + (j1 as usize)) * mu + (j2 as usize);
                    let dot = k[0] * j0 + k[1] * j1 + k[2] * j2;
                    c_sum += Q12::root_of_unity(m, -dot).scale_rat(c_grid[idx]);
                }
            }
        }
        let wk0 = Q12::I.scale_rat(Rat::from_int(-(k[1] as i128))) * c_sum;
        let wk1 = Q12::I.scale_rat(Rat::from_int(k[0] as i128)) * c_sum;
        // -<w, P[N]> = - sum_k conj(hat(w)(k)) . hat(P[N])(k)
        pairing = pairing - (wk0.conj() * pnk[0] + wk1.conj() * pnk[1]);
    }
    let mut expected_sum = Rat::ZERO;
    for idx in 0..n_sites {
        expected_sum += a_grid[idx] * b_grid[idx] * c_grid[idx];
    }
    if !(pairing - Q12::from_rat(expected_sum)).is_zero() {
        return Err(format!(
            "E(m={m}): Leray Riesz pairing residual nonzero: got {pairing:?}, expected {expected_sum}"
        ));
    }

    Ok((max_coords, all_modes.len()))
}

/// Check item E for `m = 1` (plus explicit mode verification) and `m = 3` (multiple arbitrary grids).
pub fn check_pass_t_torus() -> Result<([i32; 3], usize, [i32; 3], usize, usize), String> {
    // m = 1 with arbitrary rational values.
    let (m1_sup, m1_modes) = verify_pass_t_instance(
        1,
        &[Rat::new(7, 3)],
        &[Rat::new(-5, 2)],
        &[Rat::new(11, 4)],
    )?;
    if m1_sup != [3, 1, 0] {
        return Err(format!("E(m=1): expected support [3,1,0], got {m1_sup:?}"));
    }

    // m = 3 across 3 distinct arbitrary grids (asymmetric integer and rational values).
    let mut rng = SplitMix64::new(0xE003_7040_0001);
    let mut m3_sup = [0i32; 3];
    let mut m3_modes = 0usize;
    let trials = 3usize;
    for trial in 0..trials {
        let mut a = Vec::with_capacity(27);
        let mut b = Vec::with_capacity(27);
        let mut c = Vec::with_capacity(27);
        for s in 0..27 {
            if trial == 0 {
                // Non-symmetric small integers.
                a.push(Rat::from_int(rng.gen_range_i128(-5, 5)));
                b.push(Rat::from_int(rng.gen_range_i128(-5, 5)));
                c.push(Rat::from_int(rng.gen_range_i128(-5, 5)));
            } else if trial == 1 {
                // Exact rationals with small denominators.
                a.push(Rat::new(rng.gen_range_i128(-7, 7), 2));
                b.push(Rat::new(rng.gen_range_i128(-7, 7), 3));
                c.push(Rat::new(rng.gen_range_i128(-7, 7), 5));
            } else {
                // Sparse impulse + dense grid mix to test site isolation.
                a.push(if s == 13 || s == 4 { Rat::from_int(3) } else { Rat::from_int((s as i128) - 10) });
                b.push(if s == 13 { Rat::new(-5, 2) } else { Rat::from_int(1 - (s as i128 % 4)) });
                c.push(Rat::from_int((s as i128 % 5) - 2));
            }
        }
        let (sup, modes) = verify_pass_t_instance(3, &a, &b, &c)?;
        for ax in 0..3 {
            m3_sup[ax] = m3_sup[ax].max(sup[ax]);
        }
        m3_modes = m3_modes.max(modes);
    }
    if m3_sup[0] > 11 || m3_sup[1] > 5 || m3_sup[2] > 2 {
        return Err(format!("E(m=3): support {m3_sup:?} exceeded [11, 5, 2]"));
    }

    Ok((m1_sup, m1_modes, m3_sup, m3_modes, trials))
}

/// Run all checks A through E and return a structured summary report.
pub fn check_whole_and_cuts() -> Result<WholeReport, String> {
    let tripod_triples = check_tripod_arithmetic()?;
    let (rect_triples, rect_active, rect_flat) = check_rectangular_law()?;
    let (cut_ranks_n2, cut_ranks_n3) = check_cuts_vs_whole()?;
    let comm_trials = check_block_commutator()?;
    let (torus_m1_support, torus_m1_modes, torus_m3_support, torus_m3_modes, torus_m3_trials) =
        check_pass_t_torus()?;

    Ok(WholeReport {
        tripod_triples,
        rect_triples,
        rect_active,
        rect_flat,
        cut_ranks_n2,
        cut_ranks_n3,
        comm_trials,
        torus_m1_support,
        torus_m1_modes,
        torus_m3_support,
        torus_m3_modes,
        torus_m3_trials,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    // A1 & A2: tripod arithmetic-harmonic bound, equality iff equal arms, 3/8 and unit arms.
    #[test]
    fn exact_tripod_amhm_and_instances() {
        let count = check_tripod_arithmetic().expect("item A failed");
        assert_eq!(count, 1000);
        assert_eq!(
            tripod_price(Rat::new(3, 8), Rat::new(3, 8), Rat::new(3, 8)),
            Rat::ONE
        );
        assert_eq!(tripod_price(Rat::ONE, Rat::ONE, Rat::ONE), Rat::new(8, 3));
    }

    // B1, B2, B3: rectangular excess threshold, reciprocal form, and extremal-price comparison.
    #[test]
    fn exact_rectangular_law_and_extremal_comparison() {
        let (total, active, flat) = check_rectangular_law().expect("item B failed");
        assert!(total > 1000);
        assert!(active > 0 && flat > 0);
        assert_eq!(rect_excess(Rat::ONE, Rat::ONE, Rat::ONE), Rat::new(1, 4));
        assert_eq!(rect_excess(Rat::ONE, Rat::ONE, Rat::new(1, 2)), Rat::ZERO);
    }

    // C: T_n and D_{n^2} share all three flattening ranks (n^2) over Rat and Fp, but slices separate them.
    #[test]
    fn exact_cuts_do_not_fix_whole() {
        let ((t2, d4), (t3, d9)) = check_cuts_vs_whole().expect("item C failed");
        assert_eq!(t2, [4, 4, 4]);
        assert_eq!(d4, [4, 4, 4]);
        assert_eq!(t3, [9, 9, 9]);
        assert_eq!(d9, [9, 9, 9]);
    }

    // D: 3x3 block commutator isolates AB in block (1,3), and reversing isolates the other coefficient.
    #[test]
    fn exact_commutator_contains_multiplication() {
        let trials = check_block_commutator().expect("item D failed");
        assert_eq!(trials, 60);
    }

    // E (field sanity): exact cyclotomic arithmetic in Q(i, sqrt(3)) satisfies zeta_3^3 = 1 and 1 + zeta + zeta^2 = 0.
    #[test]
    fn exact_q12_cyclotomic_identities() {
        let z = Q12::zeta3();
        let z2 = z * z;
        let z3 = z2 * z;
        assert_eq!(z3, Q12::ONE);
        assert_eq!(Q12::ONE + z + z2, Q12::ZERO);
        assert_eq!(Q12::I * Q12::I, -Q12::ONE);
        assert_eq!(z.conj(), z2);
    }

    // E: Pass T's 3-torus Fourier construction gives zero curl and Leray residuals and |k|_inf <= 4m-1 for m=1,3.
    #[test]
    fn exact_pass_t_torus_m1_and_m3() {
        let (m1_sup, m1_modes, m3_sup, m3_modes, trials) =
            check_pass_t_torus().expect("item E failed");
        assert_eq!(m1_sup, [3, 1, 0]);
        assert_eq!(m1_modes, 8);
        assert!(m3_sup[0] <= 11 && m3_sup[1] <= 5 && m3_sup[2] <= 2);
        assert!(m3_modes > 0);
        assert_eq!(trials, 3);
    }
}
