//! Proposition 13 part (a) and Remark 14: side about N/2 for the two local Laplacians
//! (Hoppe-Yau sphere and double-commutator torus), exact over Q.

use crate::mat::Mat;
use crate::operators::{row_reduce, SphereOpsRat, TorusOpsRat};
use crate::rat::Rat;
use crate::rng::SplitMix64;

fn random_rat_vec(len: usize, rng: &mut SplitMix64) -> Vec<Rat> {
    (0..len)
        .map(|_| {
            let num = rng.gen_range_i128(-9, 9);
            let den = rng.gen_range_i128(1, 5);
            Rat::new(num, den)
        })
        .collect()
}

fn random_rat_mat(dim: usize, rng: &mut SplitMix64) -> Mat<Rat> {
    let mut m = Mat::zeros(dim);
    for r in 0..dim {
        for c in 0..dim {
            let num = rng.gen_range_i128(-5, 5);
            let den = rng.gen_range_i128(1, 3);
            m.set(r, c, Rat::new(num, den));
        }
    }
    m
}

fn read_block(mat: &Mat<Rat>, set_i: &[usize], set_j: &[usize]) -> Mat<Rat> {
    let m = set_i.len();
    assert_eq!(m, set_j.len());
    let mut out = Mat::zeros(m);
    for (r, &i) in set_i.iter().enumerate() {
        for (c, &j) in set_j.iter().enumerate() {
            out.set(r, c, mat.get(i, j));
        }
    }
    out
}

fn embed_on_jj(n: usize, set_j: &[usize], y: &Mat<Rat>) -> Mat<Rat> {
    let mut c = Mat::zeros(n);
    for (r, &jr) in set_j.iter().enumerate() {
        for (col, &jc) in set_j.iter().enumerate() {
            c.set(jr, jc, y.get(r, col));
        }
    }
    c
}

/// Check properties (i)-(iii) of a lift matrix A for target block X on (I, J).
fn check_lift_properties(
    label: &str,
    n: usize,
    set_i: &[usize],
    set_j: &[usize],
    a: &Mat<Rat>,
    x: &Mat<Rat>,
    lap: &impl Fn(&Mat<Rat>) -> Mat<Rat>,
) -> Result<(), String> {
    // (i) Rows I of A(X) are zero.
    for &i in set_i {
        for col in 0..n {
            if !a.get(i, col).is_zero() {
                return Err(format!(
                    "{label}: property (i) failed at A[{i}][{col}] = {}",
                    a.get(i, col)
                ));
            }
        }
    }
    // (ii) Columns J of A(X) are zero.
    for &j in set_j {
        for row in 0..n {
            if !a.get(row, j).is_zero() {
                return Err(format!(
                    "{label}: property (ii) failed at A[{row}][{j}] = {}",
                    a.get(row, j)
                ));
            }
        }
    }
    // (iii) (Lap A(X))[I, J] == X.
    let lap_a = lap(a);
    let block = read_block(&lap_a, set_i, set_j);
    if block != *x {
        return Err(format!(
            "{label}: property (iii) failed: (Lap A)[I, J] != X"
        ));
    }
    Ok(())
}

/// One-evaluation matrix product check:
/// Put C = Y on J x J, S = C + A(X - (Lap C)[I, J]); then (-[S, Lap S])[I, J] == X * Y.
fn check_one_eval(
    label: &str,
    n: usize,
    set_i: &[usize],
    set_j: &[usize],
    lift: &impl Fn(&Mat<Rat>) -> Mat<Rat>,
    lap: &impl Fn(&Mat<Rat>) -> Mat<Rat>,
    x: &Mat<Rat>,
    y: &Mat<Rat>,
) -> Result<(), String> {
    let c = embed_on_jj(n, set_j, y);
    let lap_c = lap(&c);
    let delta = Mat::lin(x, &read_block(&lap_c, set_i, set_j), Rat::ONE, Rat::NEG_ONE);
    let s = Mat::lin(&c, &lift(&delta), Rat::ONE, Rat::ONE);
    let lap_s = lap(&s);
    let quad = Mat::comm(&s, &lap_s).scale(Rat::NEG_ONE);
    let got = read_block(&quad, set_i, set_j);
    let expected = Mat::mul(x, y);
    if got != expected {
        return Err(format!(
            "{label}: one-evaluation product (-[S, Lap S])[I, J] != X * Y"
        ));
    }
    Ok(())
}

/// Diagonal-recursion lift for part (a):
/// m = floor((N - 1)/2), I = {0, 2, ..., 2m - 2}, J = {1, 3, ..., 2m - 1}.
/// Reads cplus(i, j) and cminus(i, j) directly off the operator on matrix units.
struct LocalRecursionLift {
    n: usize,
    m: usize,
    set_i: Vec<usize>,
    set_j: Vec<usize>,
    cplus: Vec<Vec<Rat>>,
    cminus: Vec<Vec<Rat>>,
}

impl LocalRecursionLift {
    fn from_operator(
        label: &str,
        n: usize,
        lap: &impl Fn(&Mat<Rat>) -> Mat<Rat>,
    ) -> Result<Self, String> {
        let m = (n - 1) / 2;
        let set_i: Vec<usize> = (0..m).map(|r| 2 * r).collect();
        let set_j: Vec<usize> = (0..m).map(|c| 2 * c + 1).collect();
        let mut cplus = vec![vec![Rat::ZERO; m]; m];
        let mut cminus = vec![vec![Rat::ZERO; m]; m];

        for r in 0..m {
            let i = set_i[r];
            for c in 0..m {
                let j = set_j[c];
                let cp = lap(&Mat::unit(n, i + 1, j + 1)).get(i, j);
                if cp.is_zero() {
                    return Err(format!(
                        "{label} N={n}: cplus({i}, {j}) vanished"
                    ));
                }
                cplus[r][c] = cp;
                if r > 0 && c > 0 {
                    cminus[r][c] = lap(&Mat::unit(n, i - 1, j - 1)).get(i, j);
                }
            }
        }

        Ok(Self {
            n,
            m,
            set_i,
            set_j,
            cplus,
            cminus,
        })
    }

    fn lift(&self, x: &Mat<Rat>) -> Mat<Rat> {
        assert_eq!(x.dim(), self.m);
        let mut a = Mat::zeros(self.n);
        for r in 0..self.m {
            let i = self.set_i[r];
            for c in 0..self.m {
                let j = self.set_j[c];
                let prev = if r > 0 && c > 0 {
                    self.cminus[r][c] * a.get(i - 1, j - 1)
                } else {
                    Rat::ZERO
                };
                let val = (x.get(r, c) - prev) / self.cplus[r][c];
                a.set(i + 1, j + 1, val);
            }
        }
        a
    }
}

#[derive(Clone, Debug)]
pub struct LocalRecursionReport {
    pub n: usize,
    pub m: usize,
    pub units_checked: usize,
    pub eval_trials: usize,
}

/// Check Proposition 13(a) for both the Hoppe-Yau sphere and double-commutator torus
/// on N = n_min..=n_max.
pub fn check_part_a_recursion(
    n_min: usize,
    n_max: usize,
    eval_trials: usize,
) -> Result<Vec<LocalRecursionReport>, String> {
    let mut reports = Vec::new();
    for n in n_min..=n_max {
        let mut rng = SplitMix64::new(0x51DE_0A00_0000_0000 ^ (n as u64));
        let sphere = SphereOpsRat::new(n);
        let sigma = random_rat_vec(n, &mut rng);
        let torus = TorusOpsRat::new(sigma, Rat::NEG_ONE);

        let sphere_lap = |w: &Mat<Rat>| sphere.lap(w);
        let torus_lap = |w: &Mat<Rat>| torus.lap(w);

        let sphere_lift = LocalRecursionLift::from_operator("sphere", n, &sphere_lap)?;
        let torus_lift = LocalRecursionLift::from_operator("torus", n, &torus_lap)?;
        let m = sphere_lift.m;

        // Check properties (i)-(iii) on every matrix unit of I x J for both operators.
        let mut units_checked = 0usize;
        for r in 0..m {
            for c in 0..m {
                let x = Mat::unit(m, r, c);
                let a_sph = sphere_lift.lift(&x);
                check_lift_properties(
                    &format!("sphere N={n} E[{r},{c}]"),
                    n,
                    &sphere_lift.set_i,
                    &sphere_lift.set_j,
                    &a_sph,
                    &x,
                    &sphere_lap,
                )?;
                let a_tor = torus_lift.lift(&x);
                check_lift_properties(
                    &format!("torus N={n} E[{r},{c}]"),
                    n,
                    &torus_lift.set_i,
                    &torus_lift.set_j,
                    &a_tor,
                    &x,
                    &torus_lap,
                )?;
                units_checked += 1;
            }
        }

        // Check one-evaluation product on random X, Y for both operators.
        for trial in 0..eval_trials {
            let x = random_rat_mat(m, &mut rng);
            let y = random_rat_mat(m, &mut rng);
            check_one_eval(
                &format!("sphere N={n} trial={trial}"),
                n,
                &sphere_lift.set_i,
                &sphere_lift.set_j,
                &|mat| sphere_lift.lift(mat),
                &sphere_lap,
                &x,
                &y,
            )?;
            check_one_eval(
                &format!("torus N={n} trial={trial}"),
                n,
                &torus_lift.set_i,
                &torus_lift.set_j,
                &|mat| torus_lift.lift(mat),
                &torus_lap,
                &x,
                &y,
            )?;
        }

        reports.push(LocalRecursionReport {
            n,
            m,
            units_checked,
            eval_trials,
        });
    }
    Ok(reports)
}

#[derive(Clone, Debug)]
pub struct TorusInterleavedReport {
    pub n: usize,
    pub m: usize,
    pub units_checked: usize,
    pub eval_trials: usize,
}

/// Check that the double-commutator torus with N = 6, 10, 14 admits a lift for
/// interleaved I = evens, J = odds (m = N/2), solved exactly over Q.
pub fn check_torus_interleaved(
    ns: &[usize],
    eval_trials: usize,
) -> Result<Vec<TorusInterleavedReport>, String> {
    let mut reports = Vec::new();
    for &n in ns {
        assert!(n % 4 == 2, "interleaved torus lift requires N = 2 mod 4, got {n}");
        let m = n / 2;
        let set_i: Vec<usize> = (0..m).map(|r| 2 * r).collect();
        let set_j: Vec<usize> = (0..m).map(|c| 2 * c + 1).collect();
        let mut rng = SplitMix64::new(0x51DE_0B00_0000_0000 ^ (n as u64));
        let sigma = random_rat_vec(n, &mut rng);
        let torus = TorusOpsRat::new(sigma, Rat::NEG_ONE);
        let torus_lap = |w: &Mat<Rat>| torus.lap(w);

        // Solve exact m x m linear system on each odd diagonal b = (i - j) mod N.
        let mut unit_lifts = vec![Mat::zeros(n); m * m];
        for b in (1..n).step_by(2) {
            // Target rows are all i in I (even); cols are (i - b) mod N (odd, hence in J).
            // Free rows are all r odd (not in I); cols are (r - b) mod N (even, hence not in J).
            let targets: Vec<(usize, usize)> = (0..m)
                .map(|x_idx| {
                    let i = set_i[x_idx];
                    let j = (i + n - b) % n;
                    let y_idx = (j - 1) / 2;
                    assert_eq!(set_j[y_idx], j);
                    (x_idx, y_idx)
                })
                .collect();
            let free_rows: Vec<usize> = (0..m).map(|k| 2 * k + 1).collect();

            let mut aug = vec![vec![Rat::ZERO; 2 * m]; m];
            for (col_idx, &fr) in free_rows.iter().enumerate() {
                let fc = (fr + n - b) % n;
                let le = torus_lap(&Mat::unit(n, fr, fc));
                for (row_idx, &(x_idx, y_idx)) in targets.iter().enumerate() {
                    aug[row_idx][col_idx] = le.get(set_i[x_idx], set_j[y_idx]);
                }
            }
            for r in 0..m {
                aug[r][m + r] = Rat::ONE;
            }

            let pivots = row_reduce(&mut aug, m);
            if pivots.len() != m {
                return Err(format!(
                    "torus interleaved N={n}, b={b}: system not invertible (rank {} < {m})",
                    pivots.len()
                ));
            }
            for (t, &(x_idx, y_idx)) in targets.iter().enumerate() {
                let mut a = Mat::zeros(n);
                for (row_idx, &piv_col) in pivots.iter().enumerate() {
                    let fr = free_rows[piv_col];
                    let fc = (fr + n - b) % n;
                    a.set(fr, fc, aug[row_idx][m + t]);
                }
                unit_lifts[x_idx * m + y_idx] = a;
            }
        }

        // Check properties (i)-(iii) on every matrix unit of I x J.
        let mut units_checked = 0usize;
        for r in 0..m {
            for c in 0..m {
                let x = Mat::unit(m, r, c);
                check_lift_properties(
                    &format!("torus-interleaved N={n} E[{r},{c}]"),
                    n,
                    &set_i,
                    &set_j,
                    &unit_lifts[r * m + c],
                    &x,
                    &torus_lap,
                )?;
                units_checked += 1;
            }
        }

        let encode = |x: &Mat<Rat>| {
            let mut acc = Mat::zeros(n);
            for r in 0..m {
                for c in 0..m {
                    let coeff = x.get(r, c);
                    if !coeff.is_zero() {
                        acc = Mat::lin(&acc, &unit_lifts[r * m + c], Rat::ONE, coeff);
                    }
                }
            }
            acc
        };

        for trial in 0..eval_trials {
            let x = random_rat_mat(m, &mut rng);
            let y = random_rat_mat(m, &mut rng);
            check_one_eval(
                &format!("torus-interleaved N={n} trial={trial}"),
                n,
                &set_i,
                &set_j,
                &encode,
                &torus_lap,
                &x,
                &y,
            )?;
        }

        reports.push(TorusInterleavedReport {
            n,
            m,
            units_checked,
            eval_trials,
        });
    }
    Ok(reports)
}

#[derive(Clone, Debug)]
pub struct ExhaustiveRankReport {
    pub operator: &'static str,
    pub n: usize,
    pub m: usize,
    pub pairs_checked: usize,
    pub max_rank: usize,
    pub target_dim: usize,
}

fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        let need = k - cur.len();
        for x in start..=(n - need) {
            cur.push(x);
            rec(x + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    rec(0, n, k, &mut cur, &mut out);
    out
}

/// Exact rank over Q of the linear map from matrices A with rows I zero and columns J zero
/// to (Lap A)[I, J], given precomputed Lap(E_{r, c}) for all r, c in 0..N.
fn exact_lift_map_rank(
    n: usize,
    set_i: &[usize],
    set_j: &[usize],
    lap_units: &[Mat<Rat>],
) -> usize {
    let m = set_i.len();
    let mm = m * m;
    // Free entries of A: rows not in I, columns not in J.
    let mut free_positions = Vec::new();
    for r in 0..n {
        if set_i.contains(&r) {
            continue;
        }
        for c in 0..n {
            if set_j.contains(&c) {
                continue;
            }
            free_positions.push((r, c));
        }
    }
    let num_cols = free_positions.len();
    let mut matrix = vec![vec![Rat::ZERO; num_cols]; mm];
    for (col_idx, &(fr, fc)) in free_positions.iter().enumerate() {
        let le = &lap_units[fr * n + fc];
        for (ri, &i) in set_i.iter().enumerate() {
            for (cj, &j) in set_j.iter().enumerate() {
                let v = le.get(i, j);
                if !v.is_zero() {
                    matrix[ri * m + cj][col_idx] = v;
                }
            }
        }
    }
    row_reduce(&mut matrix, num_cols).len()
}

fn precompute_lap_units(n: usize, lap: &impl Fn(&Mat<Rat>) -> Mat<Rat>) -> Vec<Mat<Rat>> {
    let mut out = Vec::with_capacity(n * n);
    for r in 0..n {
        for c in 0..n {
            out.push(lap(&Mat::unit(n, r, c)));
        }
    }
    out
}

/// Exhaustively verify over Q that no complementary pair (I, J) of size N/2 admits a lift.
pub fn check_no_complementary_lift(
    operator: &'static str,
    n: usize,
    lap: &impl Fn(&Mat<Rat>) -> Mat<Rat>,
) -> Result<ExhaustiveRankReport, String> {
    assert!(n % 2 == 0, "complementary sets of size N/2 require even N");
    let m = n / 2;
    let target_dim = m * m;
    let lap_units = precompute_lap_units(n, lap);
    let subsets = combinations(n, m);
    let mut max_rank = 0usize;
    for set_i in &subsets {
        let set_j: Vec<usize> = (0..n).filter(|x| !set_i.contains(x)).collect();
        let rank = exact_lift_map_rank(n, set_i, &set_j, &lap_units);
        if rank > max_rank {
            max_rank = rank;
        }
        if rank >= target_dim {
            return Err(format!(
                "{operator} N={n}: complementary pair I={set_i:?}, J={set_j:?} unexpectedly has full rank {rank} == {target_dim}"
            ));
        }
    }
    Ok(ExhaustiveRankReport {
        operator,
        n,
        m,
        pairs_checked: subsets.len(),
        max_rank,
        target_dim,
    })
}

/// Run the exhaustive negative checks: sphere N = 4, 6, 8 and torus N = 4, 8.
pub fn check_exhaustive_negative() -> Result<Vec<ExhaustiveRankReport>, String> {
    let mut reports = Vec::new();
    for n in [4usize, 6, 8] {
        let sphere = SphereOpsRat::new(n);
        reports.push(check_no_complementary_lift("sphere", n, &|w| sphere.lap(w))?);
    }
    for n in [4usize, 8] {
        let mut rng = SplitMix64::new(0x51DE_0C00_0000_0000 ^ (n as u64));
        let sigma = random_rat_vec(n, &mut rng);
        let torus = TorusOpsRat::new(sigma, Rat::NEG_ONE);
        reports.push(check_no_complementary_lift("torus", n, &|w| torus.lap(w))?);
    }
    Ok(reports)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn part_a_recursion_small() {
        let reports = check_part_a_recursion(3, 8, 2).unwrap();
        assert_eq!(reports.len(), 6);
        for r in reports {
            assert_eq!(r.m, (r.n - 1) / 2);
            assert_eq!(r.units_checked, r.m * r.m);
        }
    }

    #[test]
    fn torus_interleaved_six_and_ten() {
        let reports = check_torus_interleaved(&[6, 10], 2).unwrap();
        assert_eq!(reports.len(), 2);
        assert_eq!(reports[0].units_checked, 9);
        assert_eq!(reports[1].units_checked, 25);
    }

    #[test]
    fn exhaustive_negative_and_positive_control() {
        // Negative cases: sphere N=4,6 and torus N=4 have no complementary lift.
        let sphere4 = SphereOpsRat::new(4);
        let r4 = check_no_complementary_lift("sphere", 4, &|w| sphere4.lap(w)).unwrap();
        assert_eq!(r4.pairs_checked, 6);
        assert!(r4.max_rank < r4.target_dim);

        let sphere6 = SphereOpsRat::new(6);
        let r6 = check_no_complementary_lift("sphere", 6, &|w| sphere6.lap(w)).unwrap();
        assert_eq!(r6.pairs_checked, 20);
        assert!(r6.max_rank < r6.target_dim);

        let torus4 = TorusOpsRat::new(vec![Rat::from_int(3); 4], Rat::NEG_ONE);
        let t4 = check_no_complementary_lift("torus", 4, &|w| torus4.lap(w)).unwrap();
        assert_eq!(t4.pairs_checked, 6);
        assert!(t4.max_rank < t4.target_dim);

        // Positive control: torus N=6 MUST have a complementary pair with full rank 9
        // (namely I = {0, 2, 4}, J = {1, 3, 5}), verifying our rank checker detects lifts.
        let torus6 = TorusOpsRat::new(vec![Rat::from_int(5); 6], Rat::NEG_ONE);
        let units6 = precompute_lap_units(6, &|w| torus6.lap(w));
        let rank6 = exact_lift_map_rank(6, &[0, 2, 4], &[1, 3, 5], &units6);
        assert_eq!(rank6, 9);
    }
}
