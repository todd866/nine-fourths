//! Exact arithmetic checks mirroring Steps S1–S6 of `lean/core/Chain.lean`.
//!
//! Covers:
//! - S1/S2: `T_2` vs `D_4` equal cut ranks `[4, 4, 4]` over `Rat`, rank-1 slices on `D_4`,
//!          rank-2 basis slices on `T_2` (no rank-1 slices).
//! - S3: Separated-product records (`ProductTerm2`), Strassen 7-term and naive 8-term
//!       reproduction of `2x2` integer matrix multiplication on all 16 basis pairs and 200
//!       random integer pairs, exact exponent inequalities `2 < 9/4 < 3`, and recursion
//!       counts `4^k <= 7^k <= 8^k` (strict for `k >= 1`).
//! - S4: Over `Rat` (`n = 3..=6`), `has_common_clock(X) <=> triangles_close(X) <=>
//!       all_triangle_products_one(X)` on random flat, general, and perturbed arrays;
//!       general outer-product and common-clock triangle-sum factorisation; and the
//!       explicit `n = 3` non-flat counterexample (`triangle_product = 1/2 != 1`,
//!       actual `triangle_sum = 57/2 != 27` predicted by the flat formula).
//! - S5: Exact `Rat` scaling arithmetic: `3h = 1 <=> h = 1/3`, `1 + h = 4/3`,
//!       `kappa = 3/4`, `3*kappa = 9/4`, `arm = 3/8`, and `tripod_price(kappa/2) = 4*kappa/3 = 1
//!       <=> h = 1/3` across a grid of `h > -1`.
//! - S6: Conditional assembly mirroring `WholeHypotheses` (`9/4` vs `2`, excess `1/4`).

use crate::rat::Rat;
use crate::rng::SplitMix64;
use crate::whole::{matrix_rank, tripod_price, BinTensor3};

/// Summary report returned by `check_chain()`.
#[derive(Debug)]
pub struct ChainReport {
    pub s1_s2_cut_ranks_t2: [usize; 3],
    pub s1_s2_cut_ranks_d4: [usize; 3],
    pub s3_basis_pairs: usize,
    pub s3_random_pairs: usize,
    pub s3_recursion_depths: usize,
    pub s4_arrays_checked: usize,
    pub s4_factorisation_triples: usize,
    pub s4_nonflat_triangle_product: Rat,
    pub s4_nonflat_actual_sum: Rat,
    pub s4_nonflat_factorised_sum: Rat,
    pub s5_h_grid_checked: usize,
    pub s6_whole_exp: Rat,
    pub s6_cut_exp: Rat,
    pub s6_excess_exp: Rat,
}

// ============================================================================
// S1 & S2: Cuts do not fix the whole (T_2 vs D_4)
// ============================================================================

/// Verify S1/S2 over `Rat`: `T_2` and `D_4` share cut ranks `[4, 4, 4]`, while `D_4`
/// has rank-1 basis slices and every basis slice of `T_2` has rank 2.
pub fn check_s1_s2_cuts_and_whole() -> Result<([usize; 3], [usize; 3]), String> {
    let t2 = BinTensor3::mul_tensor(2);
    let d4 = BinTensor3::diag_tensor(4);
    let mut t_ranks = [0usize; 3];
    let mut d_ranks = [0usize; 3];

    for mode in 0..3 {
        let rt = matrix_rank(t2.flatten::<Rat>(mode));
        let rd = matrix_rank(d4.flatten::<Rat>(mode));
        if rt != 4 || rd != 4 {
            return Err(format!(
                "S1: cut rank mismatch in mode {mode}: T_2={rt}, D_4={rd}, expected 4"
            ));
        }
        t_ranks[mode] = rt;
        d_ranks[mode] = rd;

        for idx in 0..4 {
            let mut e = vec![Rat::ZERO; 4];
            e[idx] = Rat::ONE;
            let r_d = matrix_rank(d4.slice(mode, &e));
            let r_t = matrix_rank(t2.slice(mode, &e));
            if r_d != 1 {
                return Err(format!(
                    "S1/S2: D_4 basis slice {idx} mode {mode} has rank {r_d}, expected 1"
                ));
            }
            if r_t != 2 {
                return Err(format!(
                    "S1/S2: T_2 basis slice {idx} mode {mode} has rank {r_t}, expected 2"
                ));
            }
        }
    }
    Ok((t_ranks, d_ranks))
}

// ============================================================================
// S3: Registration — Strassen 7-term vs naive 8-term records & recursion counts
// ============================================================================

pub type Mat2 = [[i128; 2]; 2];

/// One separated product term `(u, v, w)` for `2x2` integer matrices.
#[derive(Copy, Clone, Debug)]
pub struct ProductTerm2 {
    pub u: Mat2,
    pub v: Mat2,
    pub w: Mat2,
}

fn mat_dot2(u: &Mat2, a: &Mat2) -> i128 {
    u[0][0] * a[0][0] + u[0][1] * a[0][1] + u[1][0] * a[1][0] + u[1][1] * a[1][1]
}

/// Standard `2x2` integer matrix multiplication.
pub fn mat_mul2(a: &Mat2, b: &Mat2) -> Mat2 {
    [
        [
            a[0][0] * b[0][0] + a[0][1] * b[1][0],
            a[0][0] * b[0][1] + a[0][1] * b[1][1],
        ],
        [
            a[1][0] * b[0][0] + a[1][1] * b[1][0],
            a[1][0] * b[0][1] + a[1][1] * b[1][1],
        ],
    ]
}

/// Evaluate a record of separated products on `(A, B)`.
pub fn eval_record2(record: &[ProductTerm2], a: &Mat2, b: &Mat2) -> Mat2 {
    let mut out = [[0i128; 2]; 2];
    for term in record {
        let prod = mat_dot2(&term.u, a) * mat_dot2(&term.v, b);
        for i in 0..2 {
            for k in 0..2 {
                out[i][k] += prod * term.w[i][k];
            }
        }
    }
    out
}

/// Naive 8-product record for `2x2` matrix multiplication.
pub fn naive_record2() -> Vec<ProductTerm2> {
    vec![
        ProductTerm2 { u: [[1, 0], [0, 0]], v: [[1, 0], [0, 0]], w: [[1, 0], [0, 0]] },
        ProductTerm2 { u: [[0, 1], [0, 0]], v: [[0, 0], [1, 0]], w: [[1, 0], [0, 0]] },
        ProductTerm2 { u: [[1, 0], [0, 0]], v: [[0, 1], [0, 0]], w: [[0, 1], [0, 0]] },
        ProductTerm2 { u: [[0, 1], [0, 0]], v: [[0, 0], [0, 1]], w: [[0, 1], [0, 0]] },
        ProductTerm2 { u: [[0, 0], [1, 0]], v: [[1, 0], [0, 0]], w: [[0, 0], [1, 0]] },
        ProductTerm2 { u: [[0, 0], [0, 1]], v: [[0, 0], [1, 0]], w: [[0, 0], [1, 0]] },
        ProductTerm2 { u: [[0, 0], [1, 0]], v: [[0, 1], [0, 0]], w: [[0, 0], [0, 1]] },
        ProductTerm2 { u: [[0, 0], [0, 1]], v: [[0, 0], [0, 1]], w: [[0, 0], [0, 1]] },
    ]
}

/// Strassen's 7-product record for `2x2` matrix multiplication.
pub fn strassen_record2() -> Vec<ProductTerm2> {
    vec![
        // M1 = (a00 + a11)(b00 + b11) -> +c00, +c11
        ProductTerm2 { u: [[1, 0], [0, 1]], v: [[1, 0], [0, 1]], w: [[1, 0], [0, 1]] },
        // M2 = (a10 + a11)(b00) -> +c10, -c11
        ProductTerm2 { u: [[0, 0], [1, 1]], v: [[1, 0], [0, 0]], w: [[0, 0], [1, -1]] },
        // M3 = (a00)(b01 - b11) -> +c01, +c11
        ProductTerm2 { u: [[1, 0], [0, 0]], v: [[0, 1], [0, -1]], w: [[0, 1], [0, 1]] },
        // M4 = (a11)(b10 - b00) -> +c00, +c10
        ProductTerm2 { u: [[0, 0], [0, 1]], v: [[-1, 0], [1, 0]], w: [[1, 0], [1, 0]] },
        // M5 = (a00 + a01)(b11) -> -c00, +c01
        ProductTerm2 { u: [[1, 1], [0, 0]], v: [[0, 0], [0, 1]], w: [[-1, 1], [0, 0]] },
        // M6 = (a10 - a00)(b00 + b01) -> +c11
        ProductTerm2 { u: [[-1, 0], [1, 0]], v: [[1, 1], [0, 0]], w: [[0, 0], [0, 1]] },
        // M7 = (a01 - a11)(b10 + b11) -> +c00
        ProductTerm2 { u: [[0, 1], [0, -1]], v: [[0, 0], [1, 1]], w: [[1, 0], [0, 0]] },
    ]
}

/// Check S3: Strassen 7-term and naive 8-term records on all 16 basis pairs and 200 random
/// integer matrix pairs, exact exponent ordering `2 < 9/4 < 3`, and recursion counts `4^k..7^k..8^k`.
pub fn check_s3_registration_records() -> Result<(usize, usize, usize), String> {
    let naive = naive_record2();
    let strassen = strassen_record2();
    if naive.len() != 8 {
        return Err(format!("S3: expected 8 naive terms, got {}", naive.len()));
    }
    if strassen.len() != 7 {
        return Err(format!("S3: expected 7 Strassen terms, got {}", strassen.len()));
    }

    // All 4 x 4 = 16 pairs of 2x2 basis matrices.
    let basis = [
        [[1, 0], [0, 0]],
        [[0, 1], [0, 0]],
        [[0, 0], [1, 0]],
        [[0, 0], [0, 1]],
    ];
    let mut basis_pairs = 0usize;
    for a in &basis {
        for b in &basis {
            let expected = mat_mul2(a, b);
            let got_n = eval_record2(&naive, a, b);
            let got_s = eval_record2(&strassen, a, b);
            if got_n != expected {
                return Err(format!("S3: naive record failed on basis pair ({a:?}, {b:?})"));
            }
            if got_s != expected {
                return Err(format!("S3: Strassen record failed on basis pair ({a:?}, {b:?})"));
            }
            basis_pairs += 1;
        }
    }

    // 200 deterministic random integer matrix pairs.
    let mut rng = SplitMix64::new(0xC4A1_0003);
    let random_pairs = 200usize;
    for trial in 0..random_pairs {
        let a = [
            [rng.gen_range_i128(-50, 50), rng.gen_range_i128(-50, 50)],
            [rng.gen_range_i128(-50, 50), rng.gen_range_i128(-50, 50)],
        ];
        let b = [
            [rng.gen_range_i128(-50, 50), rng.gen_range_i128(-50, 50)],
            [rng.gen_range_i128(-50, 50), rng.gen_range_i128(-50, 50)],
        ];
        let expected = mat_mul2(&a, &b);
        if eval_record2(&naive, &a, &b) != expected {
            return Err(format!("S3: naive record failed on random trial {trial}"));
        }
        if eval_record2(&strassen, &a, &b) != expected {
            return Err(format!("S3: Strassen record failed on random trial {trial}"));
        }
    }

    // Exact Rat exponent arithmetic: 2 < 9/4 < 3 and 9/4 - 2 = 1/4.
    let cut_exp = Rat::from_int(2);
    let whole_exp = Rat::new(9, 4);
    let naive_exp = Rat::from_int(3);
    if !(cut_exp < whole_exp && whole_exp < naive_exp) {
        return Err("S3: exponent ordering 2 < 9/4 < 3 failed".into());
    }
    if whole_exp - cut_exp != Rat::new(1, 4) {
        return Err("S3: 9/4 - 2 != 1/4".into());
    }

    // Log-free recursion counts for side 2^k, k = 0..=15.
    let depths = 16usize;
    for k in 0..depths as u32 {
        let side = 2u128.pow(k);
        let cut = 4u128.pow(k);
        let strass = 7u128.pow(k);
        let naive_c = 8u128.pow(k);
        if side * side != cut || side * side * side != naive_c {
            return Err(format!("S3: side power identity failed at k={k}"));
        }
        if !(cut <= strass && strass <= naive_c) {
            return Err(format!("S3: recursion count inequality failed at k={k}"));
        }
        if k >= 1 && !(cut < strass && strass < naive_c) {
            return Err(format!("S3: strict recursion inequality failed at k={k}"));
        }
    }

    Ok((basis_pairs, random_pairs, depths))
}

// ============================================================================
// S4: Common clock <=> triangles close, and triangle-sum factorisation
// ============================================================================

/// Returns `Some(u)` with `u_i = X[i][0]` if all entries of `X` are nonzero and
/// `X[i][j] == u[i] / u[j]` for all `i, j`; otherwise `None`.
pub fn find_common_clock(x: &[Vec<Rat>]) -> Option<Vec<Rat>> {
    let n = x.len();
    if n == 0 {
        return Some(Vec::new());
    }
    for row in x {
        if row.len() != n || row.iter().any(|v| v.is_zero()) {
            return None;
        }
    }
    let u: Vec<Rat> = (0..n).map(|i| x[i][0]).collect();
    for i in 0..n {
        for j in 0..n {
            if x[i][j] != u[i] / u[j] {
                return None;
            }
        }
    }
    Some(u)
}

/// Returns `true` iff `X[i][i] == 1` for all `i` and `X[i][j] * X[j][k] == X[i][k]` for all `i, j, k`.
pub fn triangles_close(x: &[Vec<Rat>]) -> bool {
    let n = x.len();
    for i in 0..n {
        if x[i][i] != Rat::ONE {
            return false;
        }
    }
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                if x[i][j] * x[j][k] != x[i][k] {
                    return false;
                }
            }
        }
    }
    true
}

/// Returns `true` iff `X[i][j] * X[j][k] * X[k][i] == 1` for all `i, j, k`.
pub fn all_triangle_products_one(x: &[Vec<Rat>]) -> bool {
    let n = x.len();
    for i in 0..n {
        for j in 0..n {
            for k in 0..n {
                if x[i][j] * x[j][k] * x[k][i] != Rat::ONE {
                    return false;
                }
            }
        }
    }
    true
}

/// Cyclic triangle sum `sum_{i,j,k} X[i][j] * Y[j][k] * Z[k][i]`.
pub fn triangle_sum(x: &[Vec<Rat>], y: &[Vec<Rat>], z: &[Vec<Rat>]) -> Rat {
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

/// Factorised triangle sum for three common-clock arrays `u, v, w`:
/// `(sum_j v_j / u_j) * (sum_k w_k / v_k) * (sum_i u_i / w_i)`.
pub fn factorised_clock_sum(u: &[Rat], v: &[Rat], w: &[Rat]) -> Rat {
    let n = u.len();
    let mut s1 = Rat::ZERO;
    let mut s2 = Rat::ZERO;
    let mut s3 = Rat::ZERO;
    for idx in 0..n {
        s1 += v[idx] / u[idx];
        s2 += w[idx] / v[idx];
        s3 += u[idx] / w[idx];
    }
    s1 * s2 * s3
}

/// Factorised triangle sum for general outer products `X = u u'^T`, `Y = v v'^T`, `Z = w w'^T`.
pub fn factorised_outer_sum(
    u: &[Rat],
    u_p: &[Rat],
    v: &[Rat],
    v_p: &[Rat],
    w: &[Rat],
    w_p: &[Rat],
) -> Rat {
    let n = u.len();
    let mut s_i = Rat::ZERO;
    let mut s_j = Rat::ZERO;
    let mut s_k = Rat::ZERO;
    for idx in 0..n {
        s_i += w_p[idx] * u[idx];
        s_j += u_p[idx] * v[idx];
        s_k += v_p[idx] * w[idx];
    }
    s_i * s_j * s_k
}

/// Build the flat array `X[i][j] = u[i] / u[j]`.
pub fn flat_array_from_clock(u: &[Rat]) -> Vec<Vec<Rat>> {
    let n = u.len();
    (0..n)
        .map(|i| (0..n).map(|j| u[i] / u[j]).collect())
        .collect()
}

/// Build the outer-product array `X[i][j] = u[i] * u_p[j]`.
pub fn outer_array(u: &[Rat], u_p: &[Rat]) -> Vec<Vec<Rat>> {
    let n = u.len();
    (0..n)
        .map(|i| (0..n).map(|j| u[i] * u_p[j]).collect())
        .collect()
}

/// The explicit `3x3` non-flat counterexample matching `Chain.nonFlatExample3`:
/// diagonal is 1, `X[0][2] = 2`, `X[2][0] = 1/2`, all other entries 1.
pub fn nonflat_example_3() -> Vec<Vec<Rat>> {
    vec![
        vec![Rat::ONE, Rat::ONE, Rat::from_int(2)],
        vec![Rat::ONE, Rat::ONE, Rat::ONE],
        vec![Rat::new(1, 2), Rat::ONE, Rat::ONE],
    ]
}

fn rand_nonzero_rat(rng: &mut SplitMix64) -> Rat {
    let mut num = rng.gen_range_i128(-7, 7);
    if num == 0 {
        num = 1;
    }
    let den = rng.gen_range_i128(1, 5);
    Rat::new(num, den)
}

/// Check S4 on random rational arrays for `n = 3..=6` plus the explicit `n = 3` non-flat witness.
pub fn check_s4_clocks_and_triangles() -> Result<(usize, usize, Rat, Rat, Rat), String> {
    let mut rng = SplitMix64::new(0xC4A1_0004);
    let mut arrays_checked = 0usize;
    let mut fact_triples = 0usize;

    for n in 3..=6usize {
        // 1. Flat arrays built from random nonzero clocks u.
        for _ in 0..20 {
            let u: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let x = flat_array_from_clock(&u);
            if find_common_clock(&x).is_none()
                || !triangles_close(&x)
                || !all_triangle_products_one(&x)
            {
                return Err(format!("S4: flat array failed closure check at n={n}"));
            }
            arrays_checked += 1;

            // Perturb pair (0, 2) by factor 2 (and (2, 0) by 1/2) -> breaks triangle (0, 1, 2).
            let mut x_pert = x.clone();
            x_pert[0][2] = x_pert[0][2] * Rat::from_int(2);
            x_pert[2][0] = x_pert[2][0] / Rat::from_int(2);
            let tri_prod = x_pert[0][1] * x_pert[1][2] * x_pert[2][0];
            if tri_prod == Rat::ONE {
                return Err(format!("S4: perturbed array unexpectedly had unit triangle product at n={n}"));
            }
            if find_common_clock(&x_pert).is_some()
                || triangles_close(&x_pert)
                || all_triangle_products_one(&x_pert)
            {
                return Err(format!("S4: perturbed non-flat array wrongly passed closure at n={n}"));
            }
            arrays_checked += 1;
        }

        // 2. General random nonzero rational arrays: equivalence holds in both directions.
        for _ in 0..20 {
            let x: Vec<Vec<Rat>> = (0..n)
                .map(|_| (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect())
                .collect();
            let flat = find_common_clock(&x).is_some();
            let closes = triangles_close(&x);
            let prods_one = all_triangle_products_one(&x);
            if flat != closes || closes != prods_one {
                return Err(format!(
                    "S4: equivalence mismatch at n={n}: flat={flat}, closes={closes}, prods_one={prods_one}"
                ));
            }
            arrays_checked += 1;
        }

        // 3. Triangle-sum factorisation for both common-clock arrays and general outer products.
        for _ in 0..10 {
            let u: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let v: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let w: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let x = flat_array_from_clock(&u);
            let y = flat_array_from_clock(&v);
            let z = flat_array_from_clock(&w);
            let direct = triangle_sum(&x, &y, &z);
            let fact = factorised_clock_sum(&u, &v, &w);
            if direct != fact {
                return Err(format!(
                    "S4: clock triangle-sum factorisation failed at n={n}: direct={direct}, fact={fact}"
                ));
            }

            let u_p: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let v_p: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let w_p: Vec<Rat> = (0..n).map(|_| rand_nonzero_rat(&mut rng)).collect();
            let xo = outer_array(&u, &u_p);
            let yo = outer_array(&v, &v_p);
            let zo = outer_array(&w, &w_p);
            let direct_o = triangle_sum(&xo, &yo, &zo);
            let fact_o = factorised_outer_sum(&u, &u_p, &v, &v_p, &w, &w_p);
            if direct_o != fact_o {
                return Err(format!(
                    "S4: outer-product factorisation failed at n={n}: direct={direct_o}, fact={fact_o}"
                ));
            }
            fact_triples += 2;
        }
    }

    // 4. Explicit n = 3 non-flat counterexample.
    let x_bad = nonflat_example_3();
    let tri_prod = x_bad[0][1] * x_bad[1][2] * x_bad[2][0];
    if tri_prod != Rat::new(1, 2) {
        return Err(format!("S4: nonflat_example_3 triangle product = {tri_prod}, expected 1/2"));
    }
    if find_common_clock(&x_bad).is_some()
        || triangles_close(&x_bad)
        || all_triangle_products_one(&x_bad)
    {
        return Err("S4: nonflat_example_3 should fail common-clock and triangle-closure checks".into());
    }
    let actual_sum = triangle_sum(&x_bad, &x_bad, &x_bad);
    // Naive clock guess u[i] = x_bad[i][0] gives the flat factorised value 3^3 = 27.
    let u_guess: Vec<Rat> = (0..3).map(|i| x_bad[i][0]).collect();
    let factorised_guess = factorised_clock_sum(&u_guess, &u_guess, &u_guess);
    if actual_sum != Rat::new(57, 2) || factorised_guess != Rat::from_int(27) {
        return Err(format!(
            "S4: nonflat_example_3 sums mismatch: actual={actual_sum} (exp 57/2), guess={factorised_guess} (exp 27)"
        ));
    }
    if actual_sum == factorised_guess {
        return Err("S4: factorised formula should fail on nonflat_example_3".into());
    }
    arrays_checked += 1;

    Ok((arrays_checked, fact_triples, tri_prod, actual_sum, factorised_guess))
}

// ============================================================================
// S5: Viscosity synchronises — Kolmogorov scaling and tripod contact
// ============================================================================

/// Check S5 over `Rat`: `h = 1/3`, `1 + h = 4/3`, `kappa = 3/4`, `3*kappa = 9/4`,
/// `arm = 3/8`, and `tripod_price(kappa/2) = 4*kappa/3 = 1 <=> h = 1/3` for `h > -1`.
pub fn check_s5_viscosity_scaling() -> Result<usize, String> {
    let h_k41 = Rat::new(1, 3);
    if Rat::from_int(3) * h_k41 != Rat::ONE {
        return Err("S5: 3 * (1/3) != 1".into());
    }
    let local_re_exp = Rat::ONE + h_k41;
    let kappa = Rat::ONE / local_re_exp;
    let vol_exp = Rat::from_int(3) * kappa;
    let arm = kappa / Rat::from_int(2);
    if local_re_exp != Rat::new(4, 3)
        || kappa != Rat::new(3, 4)
        || vol_exp != Rat::new(9, 4)
        || arm != Rat::new(3, 8)
    {
        return Err("S5: K41 scaling exponents mismatch".into());
    }
    if tripod_price(arm, arm, arm) != Rat::ONE {
        return Err("S5: tripod_price(3/8, 3/8, 3/8) != 1".into());
    }

    // Grid of rationals h > -1 (testing denominators 1, 2, 3, 4, 6).
    let mut checked = 0usize;
    for den in [1i128, 2, 3, 4, 6] {
        for num in (-den + 1)..=(3 * den) {
            let h = Rat::new(num, den);
            let k = Rat::ONE / (Rat::ONE + h);
            let a = k / Rat::from_int(2);
            let price = tripod_price(a, a, a);
            let contact = Rat::from_int(4) * k / Rat::from_int(3);
            if price != contact {
                return Err(format!("S5: tripod_price({a}) = {price} != 4*kappa/3 = {contact} at h={h}"));
            }
            if (contact == Rat::ONE) != (h == h_k41) {
                return Err(format!("S5: contact iff h=1/3 failed at h={h}"));
            }
            checked += 1;
        }
    }

    Ok(checked)
}

// ============================================================================
// S6: Conditional assembly mirroring `WholeHypotheses`
// ============================================================================

/// Mirror `Chain.WholeHypotheses`: conditional derivation of `9/4`, `2`, and excess `1/4`.
pub fn check_s6_conditional_assembly() -> Result<(Rat, Rat, Rat), String> {
    let label_exp = Rat::ONE;
    let pair_exp = Rat::from_int(2) * label_exp;
    let omega = Rat::new(9, 4);
    let cut_exp = pair_exp;
    let whole_exp = omega * label_exp;
    let excess_exp = whole_exp - cut_exp;
    let witness = nonflat_example_3();

    if whole_exp != Rat::new(9, 4)
        || cut_exp != Rat::from_int(2)
        || excess_exp != Rat::new(1, 4)
        || !(cut_exp < whole_exp)
        || find_common_clock(&witness).is_some()
        || triangles_close(&witness)
    {
        return Err("S6: conditional assembly check failed".into());
    }
    Ok((whole_exp, cut_exp, excess_exp))
}

/// Run all S1–S6 checks and return a summary report.
pub fn check_chain() -> Result<ChainReport, String> {
    let (s1_s2_cut_ranks_t2, s1_s2_cut_ranks_d4) = check_s1_s2_cuts_and_whole()?;
    let (s3_basis_pairs, s3_random_pairs, s3_recursion_depths) = check_s3_registration_records()?;
    let (
        s4_arrays_checked,
        s4_factorisation_triples,
        s4_nonflat_triangle_product,
        s4_nonflat_actual_sum,
        s4_nonflat_factorised_sum,
    ) = check_s4_clocks_and_triangles()?;
    let s5_h_grid_checked = check_s5_viscosity_scaling()?;
    let (s6_whole_exp, s6_cut_exp, s6_excess_exp) = check_s6_conditional_assembly()?;

    Ok(ChainReport {
        s1_s2_cut_ranks_t2,
        s1_s2_cut_ranks_d4,
        s3_basis_pairs,
        s3_random_pairs,
        s3_recursion_depths,
        s4_arrays_checked,
        s4_factorisation_triples,
        s4_nonflat_triangle_product,
        s4_nonflat_actual_sum,
        s4_nonflat_factorised_sum,
        s5_h_grid_checked,
        s6_whole_exp,
        s6_cut_exp,
        s6_excess_exp,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn s1_s2_cuts_vs_whole() {
        let (t2, d4) = check_s1_s2_cuts_and_whole().expect("S1/S2 failed");
        assert_eq!(t2, [4, 4, 4]);
        assert_eq!(d4, [4, 4, 4]);
    }

    #[test]
    fn s3_strassen_and_naive_records() {
        let (basis, rand, depths) = check_s3_registration_records().expect("S3 failed");
        assert_eq!(basis, 16);
        assert_eq!(rand, 200);
        assert_eq!(depths, 16);
    }

    #[test]
    fn s4_flat_iff_triangles_close_and_factorisation() {
        let (arrays, triples, tri_prod, actual, guess) =
            check_s4_clocks_and_triangles().expect("S4 failed");
        assert!(arrays >= 241);
        assert_eq!(triples, 80);
        assert_eq!(tri_prod, Rat::new(1, 2));
        assert_eq!(actual, Rat::new(57, 2));
        assert_eq!(guess, Rat::from_int(27));
    }

    #[test]
    fn s4_nonflat_counterexample_breaks_factorisation() {
        let x = nonflat_example_3();
        assert_eq!(x[0][1] * x[1][2] * x[2][0], Rat::new(1, 2));
        assert!(!triangles_close(&x));
        assert!(find_common_clock(&x).is_none());
        let u_guess: Vec<Rat> = (0..3).map(|i| x[i][0]).collect();
        assert_eq!(triangle_sum(&x, &x, &x), Rat::new(57, 2));
        assert_eq!(factorised_clock_sum(&u_guess, &u_guess, &u_guess), Rat::from_int(27));
        assert_ne!(
            triangle_sum(&x, &x, &x),
            factorised_clock_sum(&u_guess, &u_guess, &u_guess)
        );
    }

    #[test]
    fn s5_viscosity_kolmogorov_and_tripod_contact() {
        let checked = check_s5_viscosity_scaling().expect("S5 failed");
        assert!(checked >= 50);
    }

    #[test]
    fn s6_conditional_chain_assembly() {
        let (whole, cut, excess) = check_s6_conditional_assembly().expect("S6 failed");
        assert_eq!(whole, Rat::new(9, 4));
        assert_eq!(cut, Rat::from_int(2));
        assert_eq!(excess, Rat::new(1, 4));
    }
}
