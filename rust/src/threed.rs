//! Exact integer, Gaussian-integer, and rational checks mirroring
//! `lean/core/ThreeD.lean` (three-dimensional results from pass AE).
//!
//! Covers items 1–4 without floating point or external crates:
//! 1. Disjoint-block commutator identity: for disjoint blocks `I, J` of size `m`
//!    inside `n >= 2m` (sizes up to `n = 8`), `P` supported on `(I, J)` carrying `A`
//!    and `Z` supported on `(J, I)` carrying `B` satisfy `[P, Z]|_{I,I} = A B` and
//!    `tr(P) = 0`.
//! 2. Real-form recovery over Gaussian integers (`su(n) x u(n)`): with real traceless
//!    skew-symmetric `P` (`P_{I,J} = A, P_{J,I} = -A^T`) and skew-Hermitian `Z`
//!    (`Z_{J,I} = (1+i)B, Z_{I,J} = -(1-i)B^T`), `C = [P, Z]|_{I,I}` equals
//!    `(1+i)AB - (1-i)(AB)^T`, with `Re C = AB - (AB)^T`, `Im C = AB + (AB)^T`,
//!    and `Re C + Im C = 2 AB` entrywise.
//! 3. Upper side: the 2.5D product-manifold field `([P, W], [P, Z])`, signed field
//!    `(-[P, W], -[P, Z])`, and Hopf field `([P, W + Z], [P, Z])` are computed linearly
//!    from the four matrix products `PW, WP, PZ, ZP`.
//! 4. Exact rational 3D exponent bookkeeping: `K = Re^(3/4)` per direction gives
//!    `9/4` cells and `9/4` equal-time cut (zero excess); the group-convolution route
//!    gives `3(omega + 1)/4 = 39/16` at `omega = 9/4`, overshooting `9/4` by `3/16`
//!    (the route that FAILS).

use crate::rat::Rat;
use crate::rng::SplitMix64;

/// Summary report returned by `check_threed()`.
#[derive(Debug)]
pub struct ThreeDReport {
    pub block_cases: usize,
    pub real_form_cases: usize,
    pub upper_cases: usize,
    pub cells_exp: Rat,
    pub cut_exp: Rat,
    pub group_conv_exp: Rat,
    pub group_conv_overshoot: Rat,
    pub omega_grid_checked: usize,
}

// ============================================================================
// Exact integer and Gaussian-integer matrix primitives
// ============================================================================

/// Exact integer square matrix (row-major `n x n`).
pub type IntMat = Vec<Vec<i128>>;

/// Exact Gaussian integer `re + i * im`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct GaussInt {
    pub re: i128,
    pub im: i128,
}

impl GaussInt {
    pub const ZERO: Self = Self { re: 0, im: 0 };

    pub const fn new(re: i128, im: i128) -> Self {
        Self { re, im }
    }

    pub const fn of_int(re: i128) -> Self {
        Self { re, im: 0 }
    }

    pub const fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }

    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }

    pub const fn neg(self) -> Self {
        Self {
            re: -self.re,
            im: -self.im,
        }
    }

    pub const fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }

    pub const fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }
}

/// Exact Gaussian-integer square matrix (row-major `n x n`).
pub type GaussMat = Vec<Vec<GaussInt>>;

fn int_zeros(n: usize) -> IntMat {
    vec![vec![0i128; n]; n]
}

fn int_add(a: &IntMat, b: &IntMat) -> IntMat {
    let n = a.len();
    (0..n)
        .map(|i| (0..n).map(|j| a[i][j] + b[i][j]).collect())
        .collect()
}

fn int_sub(a: &IntMat, b: &IntMat) -> IntMat {
    let n = a.len();
    (0..n)
        .map(|i| (0..n).map(|j| a[i][j] - b[i][j]).collect())
        .collect()
}

fn int_neg(a: &IntMat) -> IntMat {
    let n = a.len();
    (0..n)
        .map(|i| (0..n).map(|j| -a[i][j]).collect())
        .collect()
}

pub fn int_mul(a: &IntMat, b: &IntMat) -> IntMat {
    let n = a.len();
    let mut out = int_zeros(n);
    for i in 0..n {
        for k in 0..n {
            let mut acc = 0i128;
            for j in 0..n {
                acc += a[i][j] * b[j][k];
            }
            out[i][k] = acc;
        }
    }
    out
}

pub fn int_comm(a: &IntMat, b: &IntMat) -> IntMat {
    int_sub(&int_mul(a, b), &int_mul(b, a))
}

fn int_trace(a: &IntMat) -> i128 {
    (0..a.len()).map(|i| a[i][i]).sum()
}

fn int_embed_block(n: usize, rows: &[usize], cols: &[usize], block: &IntMat) -> IntMat {
    let mut out = int_zeros(n);
    for (a, &r) in rows.iter().enumerate() {
        for (b, &c) in cols.iter().enumerate() {
            out[r][c] = block[a][b];
        }
    }
    out
}

fn int_read_block(m: &IntMat, rows: &[usize], cols: &[usize]) -> IntMat {
    rows.iter()
        .map(|&r| cols.iter().map(|&c| m[r][c]).collect())
        .collect()
}

fn gauss_zeros(n: usize) -> GaussMat {
    vec![vec![GaussInt::ZERO; n]; n]
}

fn gauss_sub(a: &GaussMat, b: &GaussMat) -> GaussMat {
    let n = a.len();
    (0..n)
        .map(|i| (0..n).map(|j| a[i][j].sub(b[i][j])).collect())
        .collect()
}

pub fn gauss_mul(a: &GaussMat, b: &GaussMat) -> GaussMat {
    let n = a.len();
    let mut out = gauss_zeros(n);
    for i in 0..n {
        for k in 0..n {
            let mut acc = GaussInt::ZERO;
            for j in 0..n {
                acc = acc.add(a[i][j].mul(b[j][k]));
            }
            out[i][k] = acc;
        }
    }
    out
}

pub fn gauss_comm(a: &GaussMat, b: &GaussMat) -> GaussMat {
    gauss_sub(&gauss_mul(a, b), &gauss_mul(b, a))
}

fn gauss_trace(a: &GaussMat) -> GaussInt {
    let mut acc = GaussInt::ZERO;
    for i in 0..a.len() {
        acc = acc.add(a[i][i]);
    }
    acc
}

fn gauss_is_real(a: &GaussMat) -> bool {
    a.iter().all(|row| row.iter().all(|z| z.im == 0))
}

fn gauss_is_skew_hermitian(a: &GaussMat) -> bool {
    let n = a.len();
    for r in 0..n {
        for c in 0..n {
            if a[c][r].conj() != a[r][c].neg() {
                return false;
            }
        }
    }
    true
}

fn gauss_read_block(m: &GaussMat, rows: &[usize], cols: &[usize]) -> GaussMat {
    rows.iter()
        .map(|&r| cols.iter().map(|&c| m[r][c]).collect())
        .collect()
}

fn random_int_mat(n: usize, rng: &mut SplitMix64) -> IntMat {
    (0..n)
        .map(|_| (0..n).map(|_| rng.gen_range_i128(-9, 9)).collect())
        .collect()
}

fn random_gauss_mat(n: usize, rng: &mut SplitMix64) -> GaussMat {
    (0..n)
        .map(|_| {
            (0..n)
                .map(|_| GaussInt::new(rng.gen_range_i128(-9, 9), rng.gen_range_i128(-9, 9)))
                .collect()
        })
        .collect()
}

/// Real skew-symmetric embedding `P`: `P_{I,J} = A`, `P_{J,I} = -A^T` (zero elsewhere).
pub fn embed_skew_real(n: usize, blk_i: &[usize], blk_j: &[usize], a: &IntMat) -> GaussMat {
    let mut p = gauss_zeros(n);
    for (r_idx, &r) in blk_i.iter().enumerate() {
        for (c_idx, &c) in blk_j.iter().enumerate() {
            let val = a[r_idx][c_idx];
            p[r][c] = GaussInt::of_int(val);
            p[c][r] = GaussInt::of_int(-val);
        }
    }
    p
}

/// Skew-Hermitian phase embedding `Z`: `Z_{J,I} = (1+i)B`, `Z_{I,J} = -(1-i)B^T` (zero elsewhere).
pub fn embed_skew_phase(n: usize, blk_i: &[usize], blk_j: &[usize], b: &IntMat) -> GaussMat {
    let mut z = gauss_zeros(n);
    for (r_idx, &r) in blk_j.iter().enumerate() {
        for (c_idx, &c) in blk_i.iter().enumerate() {
            let val = b[r_idx][c_idx];
            // (1 + i) * val = (val, val)
            z[r][c] = GaussInt::new(val, val);
            // -(1 - i) * val = (-val, val)
            z[c][r] = GaussInt::new(-val, val);
        }
    }
    z
}

fn disjoint_block_layouts(n: usize, m: usize) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut layouts = Vec::new();
    // Canonical contiguous blocks I = [0..m), J = [m..2m).
    let contig_i: Vec<usize> = (0..m).collect();
    let contig_j: Vec<usize> = (m..2 * m).collect();
    layouts.push((contig_i, contig_j));
    // Interleaved disjoint blocks I = [0, 2, ...], J = [1, 3, ...].
    let inter_i: Vec<usize> = (0..m).map(|k| 2 * k).collect();
    let inter_j: Vec<usize> = (0..m).map(|k| 2 * k + 1).collect();
    if inter_i != layouts[0].0 || inter_j != layouts[0].1 {
        layouts.push((inter_i, inter_j));
    }
    // Tail-shifted disjoint blocks when n > 2m.
    if n > 2 * m {
        let shift = n - 2 * m;
        let tail_i: Vec<usize> = (0..m).map(|k| shift + k).collect();
        let tail_j: Vec<usize> = (0..m).map(|k| shift + m + k).collect();
        layouts.push((tail_i, tail_j));
    }
    layouts
}

// ============================================================================
// Item 1: Disjoint-block commutator identity [P, Z]|_{I,I} = AB
// ============================================================================

/// Exact integer verification of item 1 for sizes `n = 2..=8`, `m = 1..=n/2`,
/// across contiguous, interleaved, and shifted disjoint blocks, plus an overlap control.
pub fn check_item1_block_commutator() -> Result<usize, String> {
    let mut rng = SplitMix64::new(0x3D00_0001);
    let mut cases = 0usize;

    for n in 2..=8usize {
        for m in 1..=(n / 2) {
            for (blk_i, blk_j) in disjoint_block_layouts(n, m) {
                for trial in 0..3usize {
                    let a = random_int_mat(m, &mut rng);
                    let b = random_int_mat(m, &mut rng);
                    let p = int_embed_block(n, &blk_i, &blk_j, &a);
                    let z = int_embed_block(n, &blk_j, &blk_i, &b);

                    if int_trace(&p) != 0 {
                        return Err(format!("item1 n={n} m={m} trial={trial}: tr(P) != 0"));
                    }
                    let ab = int_mul(&a, &b);
                    let pz_ii = int_read_block(&int_mul(&p, &z), &blk_i, &blk_i);
                    let zp_ii = int_read_block(&int_mul(&z, &p), &blk_i, &blk_i);
                    let comm_ii = int_read_block(&int_comm(&p, &z), &blk_i, &blk_i);

                    if pz_ii != ab {
                        return Err(format!("item1 n={n} m={m} trial={trial}: (PZ)_{{I,I}} != AB"));
                    }
                    if zp_ii != int_zeros(m) {
                        return Err(format!("item1 n={n} m={m} trial={trial}: (ZP)_{{I,I}} != 0"));
                    }
                    if comm_ii != ab {
                        return Err(format!("item1 n={n} m={m} trial={trial}: [P,Z]_{{I,I}} != AB"));
                    }
                    cases += 1;
                }
            }
        }
    }

    // Negative control: overlapping I = [0, 1], J = [1, 2] in n = 3 breaks [P, Z]|_{I,I} = AB.
    let a = vec![vec![1, 0], vec![0, 0]];
    let b = vec![vec![1, 0], vec![0, 0]];
    let blk_i = [0usize, 1];
    let blk_j = [1usize, 2];
    let p = int_embed_block(3, &blk_i, &blk_j, &a);
    let z = int_embed_block(3, &blk_j, &blk_i, &b);
    let comm_ii = int_read_block(&int_comm(&p, &z), &blk_i, &blk_i);
    if comm_ii == int_mul(&a, &b) {
        return Err("item1 overlap control unexpectedly matched AB".into());
    }

    Ok(cases)
}

// ============================================================================
// Item 2: Real-form recovery C = (1+i)AB - (1-i)(AB)^T, Re C + Im C = 2 AB
// ============================================================================

fn verify_real_form_case(
    label: &str,
    n: usize,
    blk_i: &[usize],
    blk_j: &[usize],
    a: &IntMat,
    b: &IntMat,
) -> Result<(), String> {
    let m = a.len();
    let p = embed_skew_real(n, blk_i, blk_j, a);
    let z = embed_skew_phase(n, blk_i, blk_j, b);

    if !gauss_is_real(&p) || !gauss_is_skew_hermitian(&p) || gauss_trace(&p) != GaussInt::ZERO {
        return Err(format!("{label}: P failed real traceless skew-Hermitian check"));
    }
    if !gauss_is_skew_hermitian(&z) {
        return Err(format!("{label}: Z failed skew-Hermitian check"));
    }

    let c = gauss_read_block(&gauss_comm(&p, &z), blk_i, blk_i);
    let ab = int_mul(a, b);
    let one_plus_i = GaussInt::new(1, 1);
    let one_minus_i = GaussInt::new(1, -1);

    for i in 0..m {
        for j in 0..m {
            let direct = ab[i][j];
            let trans = ab[j][i];
            let target = one_plus_i
                .mul(GaussInt::of_int(direct))
                .sub(one_minus_i.mul(GaussInt::of_int(trans)));
            if c[i][j] != target {
                return Err(format!("{label}: C[{i}][{j}] != (1+i)AB - (1-i)(AB)^T"));
            }
            if c[i][j].re != direct - trans {
                return Err(format!("{label}: Re C[{i}][{j}] != AB - (AB)^T"));
            }
            if c[i][j].im != direct + trans {
                return Err(format!("{label}: Im C[{i}][{j}] != AB + (AB)^T"));
            }
            if c[i][j].re + c[i][j].im != 2 * direct {
                return Err(format!("{label}: Re C + Im C != 2 AB at ({i},{j})"));
            }
        }
    }
    Ok(())
}

/// Exact Gaussian-integer verification of item 2 on fixed explicit and deterministic
/// random-looking integer matrices across sizes `n = 2..=8`, `m = 1..=n/2`.
pub fn check_item2_real_form_recovery() -> Result<usize, String> {
    let mut cases = 0usize;

    // Fixed explicit asymmetric 2x2 witness inside n = 4.
    let a_fix = vec![vec![1, 2], vec![3, 4]];
    let b_fix = vec![vec![5, -1], vec![2, 7]];
    verify_real_form_case("item2-fixed-2x2", 4, &[0, 1], &[2, 3], &a_fix, &b_fix)?;
    cases += 1;

    let mut rng = SplitMix64::new(0x3D00_0002);
    for n in 2..=8usize {
        for m in 1..=(n / 2) {
            for (blk_i, blk_j) in disjoint_block_layouts(n, m) {
                for trial in 0..3usize {
                    let a = random_int_mat(m, &mut rng);
                    let b = random_int_mat(m, &mut rng);
                    verify_real_form_case(
                        &format!("item2 n={n} m={m} trial={trial}"),
                        n,
                        &blk_i,
                        &blk_j,
                        &a,
                        &b,
                    )?;
                    cases += 1;
                }
            }
        }
    }
    Ok(cases)
}

// ============================================================================
// Item 3: Upper side — 2.5D field ([P, W], [P, Z]) from four matrix products
// ============================================================================

/// Exact integer & Gaussian-integer verification of item 3 for sizes `n = 2..=8`:
/// both `([P, W], [P, Z])`, `-([P, W], [P, Z])`, and the Hopf field `([P, W + Z], [P, Z])`
/// are assembled linearly from the four products `PW, WP, PZ, ZP`.
pub fn check_item3_upper_four_products() -> Result<usize, String> {
    let mut rng = SplitMix64::new(0x3D00_0003);
    let mut cases = 0usize;

    for n in 2..=8usize {
        for trial in 0..4usize {
            let p = random_int_mat(n, &mut rng);
            let w = random_int_mat(n, &mut rng);
            let z = random_int_mat(n, &mut rng);

            let pw = int_mul(&p, &w);
            let wp = int_mul(&w, &p);
            let pz = int_mul(&p, &z);
            let zp = int_mul(&z, &p);

            let field = (int_comm(&p, &w), int_comm(&p, &z));
            let from4 = (int_sub(&pw, &wp), int_sub(&pz, &zp));
            if field != from4 {
                return Err(format!("item3 int n={n} trial={trial}: ([P,W],[P,Z]) mismatch"));
            }

            let signed = (int_neg(&field.0), int_neg(&field.1));
            let signed_from4 = (int_sub(&wp, &pw), int_sub(&zp, &pz));
            if signed != signed_from4 {
                return Err(format!("item3 signed n={n} trial={trial}: -([P,W],[P,Z]) mismatch"));
            }

            let hopf = (int_comm(&p, &int_add(&w, &z)), int_comm(&p, &z));
            let hopf_from4 = (
                int_sub(&int_add(&pw, &pz), &int_add(&wp, &zp)),
                int_sub(&pz, &zp),
            );
            if hopf != hopf_from4 {
                return Err(format!("item3 hopf n={n} trial={trial}: ([P,W+Z],[P,Z]) mismatch"));
            }
            cases += 1;
        }

        // Same 4-product identity on Gaussian-integer matrices.
        for trial in 0..2usize {
            let p = random_gauss_mat(n, &mut rng);
            let w = random_gauss_mat(n, &mut rng);
            let z = random_gauss_mat(n, &mut rng);
            let pw = gauss_mul(&p, &w);
            let wp = gauss_mul(&w, &p);
            let pz = gauss_mul(&p, &z);
            let zp = gauss_mul(&z, &p);
            if (gauss_comm(&p, &w), gauss_comm(&p, &z)) != (gauss_sub(&pw, &wp), gauss_sub(&pz, &zp)) {
                return Err(format!("item3 gauss n={n} trial={trial}: ([P,W],[P,Z]) mismatch"));
            }
            cases += 1;
        }
    }

    Ok(cases)
}

// ============================================================================
// Item 4: Exact rational 3D exponent bookkeeping (including the FAILING route)
// ============================================================================

/// Exact rational verification of item 4:
/// - `K = Re^(3/4)` per direction gives `9/4` cells and `9/4` equal-time cut (excess `0`),
/// - group convolution route gives `3(omega + 1)/4 = 39/16` at `omega = 9/4`,
/// - `39/16 - 9/4 = 3/16 > 0` (the route that FAILS),
/// - general gap `(3/4)(omega - 2)` vanishes iff `omega = 2`.
pub fn check_item4_3d_exponents() -> Result<(Rat, Rat, Rat, Rat, usize), String> {
    let kappa = Rat::new(3, 4);
    let cells = Rat::from_int(3) * kappa;
    let cut = Rat::from_int(3) * kappa;
    let omega = Rat::new(9, 4);
    let group_conv = kappa * (omega + Rat::ONE);
    let overshoot = group_conv - cells;

    if cells != Rat::new(9, 4) || cut != Rat::new(9, 4) || cells - cut != Rat::ZERO {
        return Err(format!(
            "item4: expected cells=9/4, cut=9/4, excess=0; got cells={cells}, cut={cut}"
        ));
    }
    if group_conv != Rat::new(39, 16) {
        return Err(format!(
            "item4: expected group_conv(9/4)=39/16, got {group_conv}"
        ));
    }
    if overshoot != Rat::new(3, 16) || !(cells < group_conv) {
        return Err(format!(
            "item4: expected overshoot 39/16 - 9/4 = 3/16 > 0, got {overshoot}"
        ));
    }

    let mut checked = 0usize;
    for den in [1i128, 2, 4, 8] {
        for num in 0..=(4 * den) {
            let w = Rat::new(num, den);
            let gc = kappa * (w + Rat::ONE);
            let expected_gap = kappa * (w - Rat::from_int(2));
            if gc - cells != expected_gap {
                return Err(format!("item4: gap identity failed at omega={w}"));
            }
            if (gc == cells) != (w == Rat::from_int(2)) {
                return Err(format!("item4: equality iff omega=2 failed at omega={w}"));
            }
            checked += 1;
        }
    }

    Ok((cells, cut, group_conv, overshoot, checked))
}

/// Run all three-dimensional checks (items 1–4) and return a summary report.
pub fn check_threed() -> Result<ThreeDReport, String> {
    let block_cases = check_item1_block_commutator()?;
    let real_form_cases = check_item2_real_form_recovery()?;
    let upper_cases = check_item3_upper_four_products()?;
    let (cells_exp, cut_exp, group_conv_exp, group_conv_overshoot, omega_grid_checked) =
        check_item4_3d_exponents()?;

    Ok(ThreeDReport {
        block_cases,
        real_form_cases,
        upper_cases,
        cells_exp,
        cut_exp,
        group_conv_exp,
        group_conv_overshoot,
        omega_grid_checked,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threed_item1_block_commutator_sizes_up_to_8() {
        let cases = check_item1_block_commutator().expect("item 1 failed");
        assert!(cases >= 60);
    }

    #[test]
    fn threed_item2_real_form_recovery_sizes_up_to_8() {
        let cases = check_item2_real_form_recovery().expect("item 2 failed");
        assert!(cases >= 61);
    }

    #[test]
    fn threed_item3_upper_four_products_sizes_up_to_8() {
        let cases = check_item3_upper_four_products().expect("item 3 failed");
        assert_eq!(cases, 42);
    }

    #[test]
    fn threed_item4_exponents_and_failing_convolution_route() {
        let (cells, cut, group_conv, overshoot, checked) =
            check_item4_3d_exponents().expect("item 4 failed");
        assert_eq!(cells, Rat::new(9, 4));
        assert_eq!(cut, Rat::new(9, 4));
        assert_eq!(cells - cut, Rat::ZERO);
        assert_eq!(group_conv, Rat::new(39, 16));
        assert_eq!(overshoot, Rat::new(3, 16));
        assert!(checked >= 50);
    }

    #[test]
    fn threed_full_report_passes() {
        let r = check_threed().expect("check_threed failed");
        assert_eq!(r.cells_exp, Rat::new(9, 4));
        assert_eq!(r.group_conv_exp, Rat::new(39, 16));
        assert_eq!(r.group_conv_overshoot, Rat::new(3, 16));
    }
}
