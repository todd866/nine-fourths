//! Exact algebraic and combinatorial checks for the clock theorem (items A through F).
//!
//! Covers:
//! - A: Gauge criterion on trilinear monomials `X_{i1 j1} Y_{i2 j2} Z_{i3 j3}` (exact weight
//!      vector `out_deg - in_deg` and off-diagonal triangle classification for `n = 3..=6`).
//! - B: Exhaustive counts `n^3 + 3 n^2 (n - 1) + 2 n (n - 1) (n - 2)` and exact `S_n`-orbit
//!      enumeration (`16 = 5 + 9 + 2`) for `n = 3..=6` (with brute-force `S_n` orbit cross-check
//!      for `n = 3, 4`).
//! - C: Block restriction on disjoint index sets `I, J, K` of size `m` inside `n >= 3m`:
//!      `Delta_+ = tr(ABC)`, `Delta_- = 0`, all 14 loop and two-cycle orbits vanish, and swapped
//!      blocks isolate `Delta_-`.
//! - D: Counterexample 1 (`M` cells × `q` ticks under independent cyclic shifts and `S_M`, equal
//!      to `D_{Mq}` with flattening ranks `Mq` and rank-1 basis slices) and Counterexample 2
//!      (rank-1 arrays `X_{ij} = u_i ubar_j` factorising `tr(XYZ) = (ubar.v)(vbar.w)(wbar.u)`).
//! - E: Entrywise check of `4 D = (n - 2) s^{x 3} - sum_i (s - 2 e_i)^{x 3}` for `n = 3..=6`,
//!      trilinear evaluation check, and exact flattening cut ranks `C = n`.
//! - F: Rational-exponent slot arithmetic over `Rat`.

use std::collections::{BTreeMap, BTreeSet};

use crate::rat::Rat;
use crate::rng::SplitMix64;
use crate::whole::{matrix_rank, BinTensor3};

/// Summary report returned by `check_clock_theorem()`.
#[derive(Debug)]
pub struct ClockReport {
    /// For each `n` in `3..=6`: `(n, total_balanced, offdiag_balanced, orbit_counts [loops, twocyc, tri])`.
    pub counts: Vec<(usize, usize, usize, [usize; 3])>,
    /// Number of block-restriction trials checked across `n = 3..=9`.
    pub block_trials: usize,
    /// Number of `(M, q)` configurations checked for Counterexample 1.
    pub ce1_configs: usize,
    /// Number of trials checked for Counterexample 2 across `n = 3..=6`.
    pub ce2_trials: usize,
    /// Total entries checked for `4 D = (n-2) s^{x3} - sum_i (s - 2 e_i)^{x3}` across `n = 3..=6`.
    pub loop_d_entries: usize,
    /// Exact cut ranks `[C1, C2, C3]` of the all-distinct loop tensor `D` for `n = 3..=6`.
    pub loop_d_cut_ranks: Vec<(usize, [usize; 3])>,
}

/// A tridegree-`(1,1,1)` monomial `X_{i1 j1} Y_{i2 j2} Z_{i3 j3}` represented by 6 vertex indices.
pub type Monomial = [usize; 6];

/// Out-degree minus in-degree weight vector on `n` vertices.
pub fn weight_vector(n: usize, m: Monomial) -> Vec<i32> {
    let mut w = vec![0i32; n];
    w[m[0]] += 1;
    w[m[1]] -= 1;
    w[m[2]] += 1;
    w[m[3]] -= 1;
    w[m[4]] += 1;
    w[m[5]] -= 1;
    w
}

/// Total phase shift `(s_{i1} - s_{j1}) + (s_{i2} - s_{j2}) + (s_{i3} - s_{j3})`.
pub fn phase_shift(m: Monomial, s: &[i64]) -> i64 {
    (s[m[0]] - s[m[1]]) + (s[m[2]] - s[m[3]]) + (s[m[4]] - s[m[5]])
}

/// True iff `m` has zero weight vector at every vertex.
pub fn is_balanced(n: usize, m: Monomial) -> bool {
    weight_vector(n, m).into_iter().all(|v| v == 0)
}

/// True iff all three factors lie off the diagonal (`i_r != j_r`).
pub fn is_off_diag(m: Monomial) -> bool {
    m[0] != m[1] && m[2] != m[3] && m[4] != m[5]
}

/// Forward distinct-triangle `X_{ij} Y_{jk} Z_{ki}` with `i, j, k` pairwise distinct.
pub fn is_triangle_plus(m: Monomial) -> bool {
    let [i1, j1, i2, j2, i3, j3] = m;
    i1 != j1 && j1 != j2 && j2 != i1 && i2 == j1 && i3 == j2 && j3 == i1
}

/// Reverse distinct-triangle `X_{ij} Z_{jk} Y_{ki}` with `i, j, k` pairwise distinct.
pub fn is_triangle_minus(m: Monomial) -> bool {
    let [i1, j1, i2, j2, i3, j3] = m;
    i1 != j1 && j1 != j3 && j3 != i1 && i3 == j1 && i2 == j3 && j2 == i1
}

/// Canonical `S_n`-orbit signature of a monomial obtained by first-appearance numbering of vertices.
pub fn canonical_orbit_sig(m: Monomial) -> [u8; 6] {
    let mut map: Vec<(usize, u8)> = Vec::with_capacity(6);
    let mut out = [0u8; 6];
    for (idx, &v) in m.iter().enumerate() {
        if let Some(&(_, code)) = map.iter().find(|&&(k, _)| k == v) {
            out[idx] = code;
        } else {
            let code = map.len() as u8;
            map.push((v, code));
            out[idx] = code;
        }
    }
    out
}

/// Structural class of a balanced monomial: `0` = three loops, `1` = two-cycle + loop, `2` = triangle.
pub fn balanced_class(m: Monomial) -> Result<usize, String> {
    let [i1, j1, i2, j2, i3, j3] = m;
    if i1 == j1 && i2 == j2 && i3 == j3 {
        Ok(0)
    } else if (i1 != j1 && i2 == j1 && j2 == i1 && i3 == j3)
        || (i1 != j1 && i3 == j1 && j3 == i1 && i2 == j2)
        || (i2 != j2 && i3 == j2 && j3 == i2 && i1 == j1)
    {
        Ok(1)
    } else if is_triangle_plus(m) || is_triangle_minus(m) {
        Ok(2)
    } else {
        Err(format!("balanced monomial {m:?} fell outside all 3 classes"))
    }
}

/// Generate all permutations of `0..n` (for brute-force `S_n` cross-checks at small `n`).
fn all_permutations(n: usize) -> Vec<Vec<usize>> {
    let mut res = Vec::new();
    let mut cur: Vec<usize> = (0..n).collect();
    fn heap(k: usize, a: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == 1 {
            out.push(a.clone());
            return;
        }
        heap(k - 1, a, out);
        for i in 0..(k - 1) {
            if k % 2 == 0 {
                a.swap(i, k - 1);
            } else {
                a.swap(0, k - 1);
            }
            heap(k - 1, a, out);
        }
    }
    if n > 0 {
        heap(n, &mut cur, &mut res);
    }
    res
}

/// Exact closed-form count `n^3 + 3 n^2 (n - 1) + 2 n (n - 1) (n - 2)`.
pub fn expected_balanced_count(n: usize) -> usize {
    let loops = n * n * n;
    let two_cycles = 3 * n * n * n.saturating_sub(1);
    let triangles = 2 * n * n.saturating_sub(1) * n.saturating_sub(2);
    loops + two_cycles + triangles
}

/// Items A & B: exhaustive check of the gauge criterion, off-diagonal triangle classification,
/// exact invariant monomial counts, and exact 16 `S_n`-orbits (`5 + 9 + 2`) for `n = 3..=6`.
pub fn check_gauge_and_counts() -> Result<Vec<(usize, usize, usize, [usize; 3])>, String> {
    let mut rng = SplitMix64::new(0xC10C_A00B_0001);
    let mut summary = Vec::new();

    for n in 3..=6usize {
        // Build `n` basis clock shifts plus 4 random integer clock shifts to test invariance directly.
        let mut shifts: Vec<Vec<i64>> = Vec::with_capacity(n + 4);
        for v in 0..n {
            let mut e = vec![0i64; n];
            e[v] = 1;
            shifts.push(e);
        }
        for _ in 0..4 {
            let mut s = Vec::with_capacity(n);
            for _ in 0..n {
                s.push(rng.gen_range_i128(-50, 50) as i64);
            }
            shifts.push(s);
        }

        let mut total_balanced = 0usize;
        let mut offdiag_balanced = 0usize;
        let mut balanced_list: Vec<Monomial> = Vec::new();
        let mut orbits: BTreeMap<[u8; 6], (usize, usize)> = BTreeMap::new(); // sig -> (class, count)

        for i1 in 0..n {
            for j1 in 0..n {
                for i2 in 0..n {
                    for j2 in 0..n {
                        for i3 in 0..n {
                            for j3 in 0..n {
                                let m = [i1, j1, i2, j2, i3, j3];
                                let w_zero = is_balanced(n, m);
                                let inv_basis = shifts[..n].iter().all(|s| phase_shift(m, s) == 0);
                                let inv_all = shifts.iter().all(|s| phase_shift(m, s) == 0);
                                if w_zero != inv_basis || w_zero != inv_all {
                                    return Err(format!(
                                        "A(n={n}): gauge criterion mismatch at {m:?}: w_zero={w_zero}, inv_basis={inv_basis}, inv_all={inv_all}"
                                    ));
                                }
                                if is_off_diag(m) {
                                    let is_tri = is_triangle_plus(m) || is_triangle_minus(m);
                                    if is_triangle_plus(m) && is_triangle_minus(m) {
                                        return Err(format!("A(n={n}): triangle orientations overlapped at {m:?}"));
                                    }
                                    if w_zero != is_tri {
                                        return Err(format!(
                                            "A(n={n}): off-diagonal classification mismatch at {m:?}: w_zero={w_zero}, is_tri={is_tri}"
                                        ));
                                    }
                                    if w_zero {
                                        offdiag_balanced += 1;
                                    }
                                }
                                if w_zero {
                                    total_balanced += 1;
                                    let cls = balanced_class(m)?;
                                    let sig = canonical_orbit_sig(m);
                                    let entry = orbits.entry(sig).or_insert((cls, 0));
                                    if entry.0 != cls {
                                        return Err(format!(
                                            "B(n={n}): orbit signature {sig:?} spanned multiple classes"
                                        ));
                                    }
                                    entry.1 += 1;
                                    if n <= 4 {
                                        balanced_list.push(m);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        let exp_total = expected_balanced_count(n);
        let exp_offdiag = 2 * n * (n - 1) * (n - 2);
        if total_balanced != exp_total {
            return Err(format!(
                "B(n={n}): balanced count {total_balanced} != expected {exp_total}"
            ));
        }
        if offdiag_balanced != exp_offdiag {
            return Err(format!(
                "A/B(n={n}): off-diagonal balanced count {offdiag_balanced} != expected {exp_offdiag}"
            ));
        }

        // Verify orbit counts: 5 three-loop + 9 two-cycle+loop + 2 triangles = 16.
        let mut class_orbit_counts = [0usize; 3];
        let mut class_monomial_counts = [0usize; 3];
        for &(cls, cnt) in orbits.values() {
            class_orbit_counts[cls] += 1;
            class_monomial_counts[cls] += cnt;
        }
        if class_orbit_counts != [5, 9, 2] || orbits.len() != 16 {
            return Err(format!(
                "B(n={n}): orbit counts {class_orbit_counts:?} (total {}) != [5, 9, 2] (16)",
                orbits.len()
            ));
        }
        if class_monomial_counts != [n * n * n, 3 * n * n * (n - 1), 2 * n * (n - 1) * (n - 2)] {
            return Err(format!(
                "B(n={n}): class monomial counts {class_monomial_counts:?} mismatch"
            ));
        }

        // For n = 3 and n = 4, cross-check orbits by brute-force action of every permutation in S_n.
        if n <= 4 {
            let perms = all_permutations(n);
            let mut visited: BTreeSet<Monomial> = BTreeSet::new();
            let mut brute_orbits = 0usize;
            for &m in &balanced_list {
                if visited.contains(&m) {
                    continue;
                }
                let sig0 = canonical_orbit_sig(m);
                let mut orb: BTreeSet<Monomial> = BTreeSet::new();
                for p in &perms {
                    let pm = [p[m[0]], p[m[1]], p[m[2]], p[m[3]], p[m[4]], p[m[5]]];
                    if !is_balanced(n, pm) {
                        return Err(format!("B(n={n}): S_n did not preserve balance on {m:?}"));
                    }
                    if canonical_orbit_sig(pm) != sig0 {
                        return Err(format!("B(n={n}): canonical sig not S_n-invariant on {m:?}"));
                    }
                    orb.insert(pm);
                }
                if orb.len() != orbits[&sig0].1 {
                    return Err(format!(
                        "B(n={n}): brute S_n orbit size {} != canonical class size {}",
                        orb.len(),
                        orbits[&sig0].1
                    ));
                }
                for x in orb {
                    visited.insert(x);
                }
                brute_orbits += 1;
            }
            if brute_orbits != 16 {
                return Err(format!("B(n={n}): brute-force S_n orbit count {brute_orbits} != 16"));
            }
        }

        summary.push((n, total_balanced, offdiag_balanced, class_orbit_counts));
    }

    // Negative control (referee gap check): with unequal weights (1, 1, -2),
    // the off-diagonal monomial X_{ij} Y_{ij} Z_{ij} (i != j) IS gauge invariant!
    for i in 0..3usize {
        for j in 0..3usize {
            if i != j {
                for v in 0..3usize {
                    let mut e = [0i64; 3];
                    e[v] = 1;
                    let phase = (e[i] - e[j]) + (e[i] - e[j]) - 2 * (e[i] - e[j]);
                    if phase != 0 {
                        return Err("A negative control: (1,1,-2) weight did not cancel".into());
                    }
                }
            }
        }
    }

    Ok(summary)
}

// ============================================================================
// C. Block restriction on disjoint index sets I, J, K of size m inside n >= 3m
// ============================================================================

/// Evaluate all 16 `H_n`-orbit sums on three `n x n` rational matrices `(X, Y, Z)`.
/// Order: `[5 three-loop orbits, 9 two-cycle+loop orbits, Delta_+, Delta_-]`.
pub fn eval_all_16_orbits(
    n: usize,
    x: &[Vec<Rat>],
    y: &[Vec<Rat>],
    z: &[Vec<Rat>],
) -> [Rat; 16] {
    let mut out = [Rat::ZERO; 16];

    // 0..5: three loops
    for i in 0..n {
        out[0] += x[i][i] * y[i][i] * z[i][i];
        for j in 0..n {
            if j != i {
                out[1] += x[i][i] * y[i][i] * z[j][j];
                out[2] += x[i][i] * y[j][j] * z[i][i];
                out[3] += x[j][j] * y[i][i] * z[i][i];
                for k in 0..n {
                    if k != i && k != j {
                        out[4] += x[i][i] * y[j][j] * z[k][k];
                    }
                }
            }
        }
    }

    // 5..14: two-cycle + loop (3 loop legs × 3 positions k=i, k=j, k∉{i,j})
    for i in 0..n {
        for j in 0..n {
            if i != j {
                out[5] += x[i][j] * y[j][i] * z[i][i];
                out[6] += x[i][j] * y[j][i] * z[j][j];
                out[8] += x[i][j] * y[i][i] * z[j][i];
                out[9] += x[i][j] * y[j][j] * z[j][i];
                out[11] += x[i][i] * y[i][j] * z[j][i];
                out[12] += x[j][j] * y[i][j] * z[j][i];
                for k in 0..n {
                    if k != i && k != j {
                        out[7] += x[i][j] * y[j][i] * z[k][k];
                        out[10] += x[i][j] * y[k][k] * z[j][i];
                        out[13] += x[k][k] * y[i][j] * z[j][i];
                    }
                }
            }
        }
    }

    // 14, 15: distinct triangles Delta_+ and Delta_-
    for i in 0..n {
        for j in 0..n {
            if i != j {
                for k in 0..n {
                    if k != i && k != j {
                        out[14] += x[i][j] * y[j][k] * z[k][i];
                        out[15] += x[i][j] * y[k][i] * z[j][k];
                    }
                }
            }
        }
    }

    out
}

/// Embed an `m x m` matrix `a` into `rows x cols` of an `n x n` matrix.
fn embed_on_sets(n: usize, rows: &[usize], cols: &[usize], a: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    let mut big = vec![vec![Rat::ZERO; n]; n];
    for (ri, &r) in rows.iter().enumerate() {
        for (ci, &c) in cols.iter().enumerate() {
            big[r][c] = a[ri][ci];
        }
    }
    big
}

/// Matrix multiplication trilinear form `sum_{a,b,c} A_{ab} B_{bc} C_{ca}` of side `m`.
pub fn mat_mul_trilinear(m: usize, a: &[Vec<Rat>], b: &[Vec<Rat>], c: &[Vec<Rat>]) -> Rat {
    let mut acc = Rat::ZERO;
    for i in 0..m {
        for j in 0..m {
            for k in 0..m {
                acc += a[i][j] * b[j][k] * c[k][i];
            }
        }
    }
    acc
}

/// Item C: check block restriction across `n = 3..=9` (`m = n / 3`) for both contiguous and
/// interleaved disjoint index sets `I, J, K`.
pub fn check_block_restriction() -> Result<usize, String> {
    let mut rng = SplitMix64::new(0xC10C_C000_0001);
    let mut trials = 0usize;

    for n in 3..=9usize {
        let m = n / 3;
        // Two disjoint placements: contiguous blocks and residue-class (interleaved) blocks.
        let placements = [
            (
                (0..m).collect::<Vec<_>>(),
                (m..2 * m).collect::<Vec<_>>(),
                (2 * m..3 * m).collect::<Vec<_>>(),
            ),
            (
                (0..m).map(|t| 3 * t).collect::<Vec<_>>(),
                (0..m).map(|t| 3 * t + 1).collect::<Vec<_>>(),
                (0..m).map(|t| 3 * t + 2).collect::<Vec<_>>(),
            ),
        ];

        for (set_i, set_j, set_k) in &placements {
            for _ in 0..3 {
                let mut a = vec![vec![Rat::ZERO; m]; m];
                let mut b = vec![vec![Rat::ZERO; m]; m];
                let mut c = vec![vec![Rat::ZERO; m]; m];
                for r in 0..m {
                    for col in 0..m {
                        a[r][col] = Rat::new(rng.gen_range_i128(-7, 7), 2);
                        b[r][col] = Rat::new(rng.gen_range_i128(-7, 7), 3);
                        c[r][col] = Rat::new(rng.gen_range_i128(-7, 7), 5);
                    }
                }
                let expected = mat_mul_trilinear(m, &a, &b, &c);

                // Forward placement: X on I x J, Y on J x K, Z on K x I.
                let x = embed_on_sets(n, set_i, set_j, &a);
                let y = embed_on_sets(n, set_j, set_k, &b);
                let z = embed_on_sets(n, set_k, set_i, &c);
                let vals = eval_all_16_orbits(n, &x, &y, &z);

                for idx in 0..14 {
                    if !vals[idx].is_zero() {
                        return Err(format!(
                            "C(n={n}, m={m}): loop/2-cycle orbit {idx} did not vanish: got {}",
                            vals[idx]
                        ));
                    }
                }
                if vals[14] != expected {
                    return Err(format!(
                        "C(n={n}, m={m}): Delta_+ = {}, expected tr(ABC) = {expected}",
                        vals[14]
                    ));
                }
                if !vals[15].is_zero() {
                    return Err(format!(
                        "C(n={n}, m={m}): Delta_- = {}, expected 0",
                        vals[15]
                    ));
                }

                // Arbitrary nonzero linear combination of all 16 orbits isolates coeff[14] * tr(ABC).
                let mut coeffs = [Rat::ZERO; 16];
                for ci in &mut coeffs {
                    *ci = Rat::from_int(rng.gen_range_i128(-9, 9));
                }
                if coeffs[14].is_zero() {
                    coeffs[14] = Rat::from_int(3);
                }
                if coeffs[15].is_zero() {
                    coeffs[15] = Rat::from_int(-5);
                }
                let mut combo_fwd = Rat::ZERO;
                for idx in 0..16 {
                    combo_fwd += coeffs[idx] * vals[idx];
                }
                if combo_fwd != coeffs[14] * expected {
                    return Err(format!(
                        "C(n={n}, m={m}): linear combo forward mismatch: got {combo_fwd}, expected {}",
                        coeffs[14] * expected
                    ));
                }

                // Swapped placement: X on I x J, Y on K x I (C), Z on J x K (B) isolates Delta_-.
                let y_sw = embed_on_sets(n, set_k, set_i, &c);
                let z_sw = embed_on_sets(n, set_j, set_k, &b);
                let vals_sw = eval_all_16_orbits(n, &x, &y_sw, &z_sw);
                for idx in 0..15 {
                    if !vals_sw[idx].is_zero() {
                        return Err(format!(
                            "C(n={n}, m={m}): swapped placement orbit {idx} did not vanish: {}",
                            vals_sw[idx]
                        ));
                    }
                }
                if vals_sw[15] != expected {
                    return Err(format!(
                        "C(n={n}, m={m}): swapped Delta_- = {}, expected {expected}",
                        vals_sw[15]
                    ));
                }
                let mut combo_sw = Rat::ZERO;
                for idx in 0..16 {
                    combo_sw += coeffs[idx] * vals_sw[idx];
                }
                if combo_sw != coeffs[15] * expected {
                    return Err(format!("C(n={n}, m={m}): linear combo swapped mismatch"));
                }

                trials += 1;
            }
        }
    }

    Ok(trials)
}

// ============================================================================
// D. Counterexamples 1 and 2
// ============================================================================

/// Evaluate Counterexample 1 observable `sum_{i=0..M} sum_{a=0..q} u[i][a] v[i][a] w[i][a]`.
pub fn cell_diag_eval(u: &[Vec<Rat>], v: &[Vec<Rat>], w: &[Vec<Rat>]) -> Rat {
    let mut acc = Rat::ZERO;
    for i in 0..u.len() {
        for a in 0..u[i].len() {
            acc += u[i][a] * v[i][a] * w[i][a];
        }
    }
    acc
}

/// Apply cell permutation `pi` and per-cell cyclic shifts `shifts` to a cell-tick array.
fn shift_cells(arr: &[Vec<Rat>], pi: &[usize], shifts: &[usize]) -> Vec<Vec<Rat>> {
    let m = arr.len();
    let q = arr[0].len();
    let mut out = vec![vec![Rat::ZERO; q]; m];
    for i in 0..m {
        let src = pi[i];
        let s = shifts[i] % q;
        for a in 0..q {
            out[i][a] = arr[src][(a + s) % q];
        }
    }
    out
}

/// Item D1: Counterexample 1 (`M` cells × `q` local ticks under independent cyclic shifts and `S_M`).
pub fn check_counterexample1() -> Result<usize, String> {
    let mut rng = SplitMix64::new(0xC10C_D001_0001);
    let configs = [(2usize, 2usize), (2, 3), (3, 2), (3, 3)];

    for &(m, q) in &configs {
        let mut u = vec![vec![Rat::ZERO; q]; m];
        let mut v = vec![vec![Rat::ZERO; q]; m];
        let mut w = vec![vec![Rat::ZERO; q]; m];
        for i in 0..m {
            for a in 0..q {
                u[i][a] = Rat::new(rng.gen_range_i128(-7, 7), 2);
                v[i][a] = Rat::new(rng.gen_range_i128(-7, 7), 3);
                w[i][a] = Rat::new(rng.gen_range_i128(-7, 7), 5);
            }
        }
        let base = cell_diag_eval(&u, &v, &w);

        // Exhaustively verify invariance over all `q^M` cyclic shifts and all `M!` cell permutations.
        let perms = all_permutations(m);
        let total_shifts = q.pow(m as u32);
        for s_code in 0..total_shifts {
            let mut shifts = vec![0usize; m];
            let mut tmp = s_code;
            for s in &mut shifts {
                *s = tmp % q;
                tmp /= q;
            }
            for pi in &perms {
                let su = shift_cells(&u, pi, &shifts);
                let sv = shift_cells(&v, pi, &shifts);
                let sw = shift_cells(&w, pi, &shifts);
                let val = cell_diag_eval(&su, &sv, &sw);
                if val != base {
                    return Err(format!(
                        "D1(M={m}, q={q}): not invariant under pi={pi:?}, shifts={shifts:?}"
                    ));
                }
            }
        }

        // Verify the observable is the diagonal tensor D_{Mq}: flattening ranks all equal M*q
        // and every basis slice has rank 1.
        let d = m * q;
        let diag = BinTensor3::diag_tensor(d);
        let mut flat_u = Vec::with_capacity(d);
        let mut flat_v = Vec::with_capacity(d);
        let mut flat_w = Vec::with_capacity(d);
        for i in 0..m {
            for a in 0..q {
                flat_u.push(u[i][a]);
                flat_v.push(v[i][a]);
                flat_w.push(w[i][a]);
            }
        }
        let mut contracted = Rat::ZERO;
        for a in 0..d {
            for b in 0..d {
                for c in 0..d {
                    if diag.get(a, b, c) != 0 {
                        contracted += flat_u[a] * flat_v[b] * flat_w[c];
                    }
                }
            }
        }
        if contracted != base {
            return Err(format!("D1(M={m}, q={q}): contraction with D_{d} mismatch"));
        }
        for mode in 0..3 {
            let rk = matrix_rank(diag.flatten::<Rat>(mode));
            if rk != d {
                return Err(format!("D1(M={m}, q={q}): mode-{mode} flattening rank {rk} != {d}"));
            }
            for idx in 0..d {
                let mut e = vec![Rat::ZERO; d];
                e[idx] = Rat::ONE;
                if matrix_rank(diag.slice(mode, &e)) != 1 {
                    return Err(format!(
                        "D1(M={m}, q={q}): basis slice {idx} mode {mode} did not have rank 1"
                    ));
                }
            }
        }
    }

    Ok(configs.len())
}

/// Item D2: Counterexample 2 — rank-1 arrays `X_{ij} = u_i ubar_j`, `Y_{jk} = v_j vbar_k`,
/// `Z_{ki} = w_k wbar_i` satisfy `sum_{ijk} X_{ij} Y_{jk} Z_{ki} = (ubar.v)(vbar.w)(wbar.u)`.
pub fn check_counterexample2() -> Result<usize, String> {
    let mut rng = SplitMix64::new(0xC10C_D002_0001);
    let mut trials = 0usize;

    for n in 3..=6usize {
        for _ in 0..5 {
            let mut gen_vec = || -> Vec<Rat> {
                (0..n)
                    .map(|_| Rat::new(rng.gen_range_i128(-9, 9), rng.gen_range_i128(1, 5)))
                    .collect()
            };
            let u = gen_vec();
            let ubar = gen_vec();
            let v = gen_vec();
            let vbar = gen_vec();
            let w = gen_vec();
            let wbar = gen_vec();

            let mut x = vec![vec![Rat::ZERO; n]; n];
            let mut y = vec![vec![Rat::ZERO; n]; n];
            let mut z = vec![vec![Rat::ZERO; n]; n];
            for i in 0..n {
                for j in 0..n {
                    x[i][j] = u[i] * ubar[j];
                    y[i][j] = v[i] * vbar[j];
                    z[i][j] = w[i] * wbar[j];
                }
            }

            // Full trace sum_{i,j,k} X_ij Y_jk Z_ki
            let full = mat_mul_trilinear(n, &x, &y, &z);
            let dot = |a: &[Rat], b: &[Rat]| -> Rat {
                a.iter().zip(b).fold(Rat::ZERO, |acc, (&ai, &bi)| acc + ai * bi)
            };
            let factorised = dot(&ubar, &v) * dot(&vbar, &w) * dot(&wbar, &u);
            if full != factorised {
                return Err(format!(
                    "D2(n={n}): rank-1 full trace {full} != factorised product {factorised}"
                ));
            }

            // Also verify that even the distinct-triangle sum Delta_+(X, Y, Z) on rank-1 arrays
            // reduces to the all-distinct loop tensor D on (wbar*u, ubar*v, vbar*w).
            let mut delta_plus = Rat::ZERO;
            let mut loop_d_val = Rat::ZERO;
            for i in 0..n {
                for j in 0..n {
                    if i != j {
                        for k in 0..n {
                            if k != i && k != j {
                                delta_plus += x[i][j] * y[j][k] * z[k][i];
                                loop_d_val += (wbar[i] * u[i]) * (ubar[j] * v[j]) * (vbar[k] * w[k]);
                            }
                        }
                    }
                }
            }
            if delta_plus != loop_d_val {
                return Err(format!(
                    "D2(n={n}): rank-1 Delta_+ {delta_plus} != loop-D value {loop_d_val}"
                ));
            }

            trials += 1;
        }
    }

    Ok(trials)
}

// ============================================================================
// E. All-distinct loop tensor: 4 D = (n - 2) s^{x3} - sum_i (s - 2 e_i)^{x3}
// ============================================================================

/// Item E: exact entrywise verification of `4 D = (n - 2) s^{x3} - sum_t (s - 2 e_t)^{x3}`
/// for `n = 3..=6`, trilinear evaluation check, and exact flattening cut ranks `C = n`.
pub fn check_all_distinct_loop_tensor() -> Result<(usize, Vec<(usize, [usize; 3])>), String> {
    let mut rng = SplitMix64::new(0xC10C_E000_0001);
    let mut total_entries = 0usize;
    let mut cut_ranks = Vec::new();

    for n in 3..=6usize {
        let ni = n as i64;
        // 1. Entrywise check over all n^3 triples (i, j, k).
        let mut tensor_data = vec![0u8; n * n * n];
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    let d_ijk: i64 = if i != j && j != k && k != i { 1 } else { 0 };
                    tensor_data[(i * n + j) * n + k] = d_ijk as u8;
                    let mut sum_t: i64 = 0;
                    for t in 0..n {
                        let si: i64 = if t == i { -1 } else { 1 };
                        let sj: i64 = if t == j { -1 } else { 1 };
                        let sk: i64 = if t == k { -1 } else { 1 };
                        sum_t += si * sj * sk;
                    }
                    let rhs = (ni - 2) - sum_t;
                    if 4 * d_ijk != rhs {
                        return Err(format!(
                            "E(n={n}): entry ({i},{j},{k}) failed: 4*D={} != rhs={rhs}",
                            4 * d_ijk
                        ));
                    }
                    total_entries += 1;
                }
            }
        }

        // 2. Trilinear evaluation check on random rational vectors x, y, z.
        for _ in 0..5 {
            let x: Vec<Rat> = (0..n).map(|_| Rat::new(rng.gen_range_i128(-9, 9), 2)).collect();
            let y: Vec<Rat> = (0..n).map(|_| Rat::new(rng.gen_range_i128(-9, 9), 3)).collect();
            let z: Vec<Rat> = (0..n).map(|_| Rat::new(rng.gen_range_i128(-9, 9), 5)).collect();

            let mut d_val = Rat::ZERO;
            for i in 0..n {
                for j in 0..n {
                    if i != j {
                        for k in 0..n {
                            if k != i && k != j {
                                d_val += x[i] * y[j] * z[k];
                            }
                        }
                    }
                }
            }
            let sx: Rat = x.iter().copied().fold(Rat::ZERO, |a, b| a + b);
            let sy: Rat = y.iter().copied().fold(Rat::ZERO, |a, b| a + b);
            let sz: Rat = z.iter().copied().fold(Rat::ZERO, |a, b| a + b);
            let two = Rat::from_int(2);
            let mut sum_shifted = Rat::ZERO;
            for t in 0..n {
                sum_shifted += (sx - two * x[t]) * (sy - two * y[t]) * (sz - two * z[t]);
            }
            let rhs = Rat::from_int((n as i128) - 2) * sx * sy * sz - sum_shifted;
            if Rat::from_int(4) * d_val != rhs {
                return Err(format!(
                    "E(n={n}): trilinear identity failed: 4*D={} != rhs={rhs}",
                    Rat::from_int(4) * d_val
                ));
            }
        }

        // 3. Verify all three flattening ranks of D equal n (cut rank C = n).
        let d_tensor = BinTensor3 {
            d: n,
            data: tensor_data,
        };
        let mut rks = [0usize; 3];
        for mode in 0..3 {
            let rk = matrix_rank(d_tensor.flatten::<Rat>(mode));
            if rk != n {
                return Err(format!("E(n={n}): mode-{mode} flattening rank {rk} != {n}"));
            }
            rks[mode] = rk;
        }
        cut_ranks.push((n, rks));
    }

    Ok((total_entries, cut_ranks))
}

// ============================================================================
// F. Slot arithmetic as rational-exponent identities over Rat
// ============================================================================

/// Item F: exact rational-exponent identities for slot counts, cost exponents, and excess.
pub fn check_slot_arithmetic() -> Result<(), String> {
    let e_tnu_tl = Rat::ONE; // T_nu / T_L = R^1
    let e_tl_eta = Rat::new(1, 2); // T_L / tau_eta = R^(1/2)
    let e_tnu_eta = Rat::new(3, 2); // T_nu / tau_eta = R^(3/2)
    let omega = Rat::new(9, 4);
    let pairs = Rat::from_int(2);

    if e_tnu_tl + e_tl_eta != e_tnu_eta {
        return Err("F: slot exponent composition 1 + 1/2 != 3/2".into());
    }
    if Rat::new(2, 3) * Rat::new(3, 4) != e_tl_eta {
        return Err("F: K41 octave turnover ratio (2/3)*(3/4) != 1/2".into());
    }
    if Rat::from_int(3) * Rat::new(3, 4) != omega {
        return Err("F: K41 box count exponent 3*(3/4) != 9/4".into());
    }
    if omega * e_tnu_tl != Rat::new(9, 4)
        || omega * e_tl_eta != Rat::new(9, 8)
        || omega * e_tnu_eta != Rat::new(27, 8)
    {
        return Err("F: cost exponents (9/4)*{1, 1/2, 3/2} mismatch".into());
    }
    if omega - pairs != Rat::new(1, 4) {
        return Err("F: excess 9/4 - 2 != 1/4".into());
    }
    for e in [e_tnu_tl, e_tl_eta, e_tnu_eta] {
        if (omega * e - pairs * e) / e != Rat::new(1, 4) {
            return Err(format!("F: relative excess at e={e} != 1/4"));
        }
    }

    Ok(())
}

/// Run all clock-theorem checks A through F and return a structured report.
pub fn check_clock_theorem() -> Result<ClockReport, String> {
    let counts = check_gauge_and_counts()?;
    let block_trials = check_block_restriction()?;
    let ce1_configs = check_counterexample1()?;
    let ce2_trials = check_counterexample2()?;
    let (loop_d_entries, loop_d_cut_ranks) = check_all_distinct_loop_tensor()?;
    check_slot_arithmetic()?;

    Ok(ClockReport {
        counts,
        block_trials,
        ce1_configs,
        ce2_trials,
        loop_d_entries,
        loop_d_cut_ranks,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    // A & B: gauge criterion, off-diagonal triangle classification, exact counts & 16 orbits for n=3..6.
    #[test]
    fn exact_gauge_criterion_counts_and_16_orbits() {
        let rows = check_gauge_and_counts().expect("items A/B failed");
        assert_eq!(
            rows,
            vec![
                (3, 93, 12, [5, 9, 2]),
                (4, 256, 48, [5, 9, 2]),
                (5, 545, 120, [5, 9, 2]),
                (6, 996, 240, [5, 9, 2]),
            ]
        );
    }

    // C: block restriction on disjoint I, J, K isolates Delta_+ = tr(ABC) and kills all other 15 orbits.
    #[test]
    fn exact_block_restriction_isolates_matmul() {
        let trials = check_block_restriction().expect("item C failed");
        assert_eq!(trials, 42);
    }

    // D1: Counterexample 1 — M cells with q local ticks stay invariant and match D_{Mq}.
    #[test]
    fn exact_counterexample1_cyclic_cells_diagonal() {
        let configs = check_counterexample1().expect("item D1 failed");
        assert_eq!(configs, 4);
    }

    // D2: Counterexample 2 — rank-1 arrays factorise tr(XYZ) into three inner products.
    #[test]
    fn exact_counterexample2_rank_one_factorises() {
        let trials = check_counterexample2().expect("item D2 failed");
        assert_eq!(trials, 20);
    }

    // E: all-distinct loop tensor 4D = (n-2) s^{x3} - sum_i (s - 2 e_i)^{x3}, entrywise & cut ranks.
    #[test]
    fn exact_all_distinct_loop_tensor_identity() {
        let (entries, rks) = check_all_distinct_loop_tensor().expect("item E failed");
        assert_eq!(entries, 27 + 64 + 125 + 216);
        assert_eq!(
            rks,
            vec![
                (3, [3, 3, 3]),
                (4, [4, 4, 4]),
                (5, [5, 5, 5]),
                (6, [6, 6, 6]),
            ]
        );
    }

    // F: rational-exponent slot arithmetic over Rat.
    #[test]
    fn exact_slot_arithmetic_identities() {
        check_slot_arithmetic().expect("item F failed");
    }
}
