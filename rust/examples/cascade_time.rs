//! One-port samples of the continuous-time cascade in Unification.CascadeTime.
//! Run with cargo run --release --example cascade_time from rust/.
//! The matrix exponential and singular values are floating-point diagnostics.
//! The exact analytic and cutoff results are in Lean.

type Matrix = Vec<Vec<f64>>;

fn identity(n: usize) -> Matrix {
    let mut a = vec![vec![0.0; n]; n];
    for (i, row) in a.iter_mut().enumerate() {
        row[i] = 1.0;
    }
    a
}

fn product(a: &Matrix, b: &Matrix) -> Matrix {
    let mut out = vec![vec![0.0; a.len()]; a.len()];
    for (row, dst) in a.iter().zip(&mut out) {
        for (v, b_row) in row.iter().zip(b) {
            for (x, y) in dst.iter_mut().zip(b_row) {
                *x += v * y;
            }
        }
    }
    out
}

// In w_j = 2^{-j} v_j the off-diagonal terms are skew, and w_0 = v_0.
// Exponentiate h B by scaling to row norm <= 1/8, then Taylor and squaring.
// This is a finite-cut matrix exponential. The infinite pulse has zero
// Taylor radius at 0, so its power series would be the wrong algorithm.
fn propagator(n: usize, h: f64) -> Matrix {
    assert!(n > 0 && n <= 32 && (0.0..=1.0).contains(&h));
    let mut a = vec![vec![0.0; n]; n];
    for (j, row) in a.iter_mut().enumerate() {
        let rate = h * 2.0_f64.powi(j as i32);
        row[j] = -rate;
        if j > 0 {
            row[j - 1] = rate;
        }
        if j + 1 < n {
            row[j + 1] = -2.0 * rate;
        }
    }
    let mut norm = a
        .iter()
        .map(|r| r.iter().map(|v| v.abs()).sum())
        .fold(0.0, f64::max);
    let mut squarings = 0;
    while norm > 0.125 {
        norm *= 0.5;
        squarings += 1;
    }
    for v in a.iter_mut().flatten() {
        *v *= 2.0_f64.powi(-squarings);
    }
    let mut sum = identity(n);
    let mut term = sum.clone();
    for k in 1..=16 {
        term = product(&term, &a);
        for (x, v) in sum.iter_mut().flatten().zip(term.iter_mut().flatten()) {
            *v /= f64::from(k);
            *x += *v;
        }
    }
    for _ in 0..squarings {
        sum = product(&sum, &sum);
    }
    sum
}

fn samples(n: usize, h: f64, len: usize) -> Vec<f64> {
    let p = propagator(n, h);
    let mut w = vec![0.0; n];
    w[0] = 1.0;
    (0..len)
        .map(|_| {
            let y = w[0];
            w = p
                .iter()
                .map(|row| row.iter().zip(&w).map(|(a, b)| a * b).sum())
                .collect();
            y
        })
        .collect()
}

// Jacobi rotations on a symmetric Hankel matrix. Singular values are the
// absolute eigenvalues, including when the pulse changes sign.
fn spectrum(y: &[f64]) -> Vec<f64> {
    let m = y.len().div_ceil(2);
    assert!(m > 1 && y.len() == 2 * m - 1);
    singular_values(y.windows(m).map(<[f64]>::to_vec).collect())
}

fn singular_values(mut a: Matrix) -> Vec<f64> {
    let m = a.len();
    for _ in 0..100 * m * m {
        let (mut p, mut q, mut largest) = (0, 1, 0.0);
        for (i, row) in a.iter().enumerate() {
            for (j, x) in row.iter().enumerate().skip(i + 1) {
                if x.abs() > largest {
                    (p, q, largest) = (i, j, x.abs());
                }
            }
        }
        if largest < 1e-14 {
            let mut values: Vec<_> = a.iter().enumerate().map(|(i, row)| row[i].abs()).collect();
            values.sort_by(|u, v| v.total_cmp(u));
            return values;
        }
        let (u, v, b) = (a[p][p], a[q][q], a[p][q]);
        let (s, c) = (0.5 * (2.0 * b).atan2(v - u)).sin_cos();
        for i in (0..m).filter(|&i| i != p && i != q) {
            let (x, y) = (a[i][p], a[i][q]);
            a[i][p] = c * x - s * y;
            a[i][q] = s * x + c * y;
            a[p][i] = a[i][p];
            a[q][i] = a[i][q];
        }
        a[p][p] = c * c * u - 2.0 * c * s * b + s * s * v;
        a[q][q] = s * s * u + 2.0 * c * s * b + c * c * v;
        a[p][q] = 0.0;
        a[q][p] = 0.0;
    }
    panic!("Jacobi iteration failed to converge");
}

const M: usize = 16;
const LEN: usize = 2 * M - 1;
const FLOORS: [f64; 3] = [1e-3, 1e-6, 1e-9];

// Each sample perturbed by <= eps changes the matrix by at most m*eps
// in Frobenius norm, hence also in operator norm. No random noise assumed.
fn counts(y: &[f64]) -> [usize; 3] {
    above_floor(&spectrum(y))
}

// Choose 16 positive delays in each direction, reusing one grid of
// exponential samples. The latest observation is still 3.75.
fn quadratic(n: usize) -> Vec<f64> {
    let y = samples(n, 1.875 / (M * M) as f64, 2 * M * M + 1);
    singular_values(
        (1..=M)
            .map(|i| (1..=M).map(|j| y[i * i + j * j]).collect())
            .collect(),
    )
}

fn above_floor(vals: &[f64]) -> [usize; 3] {
    FLOORS.map(|eps| {
        vals.iter()
            .filter(|v| **v > vals.len() as f64 * eps)
            .count()
    })
}

fn control(h: f64) -> Vec<f64> {
    (0..LEN).map(|k| (-2.0 * h * k as f64).exp()).collect()
}

fn main() {
    println!("{}x{} Hankel from {} time samples, first at t=0", M, M, LEN);
    println!("N h  counts above m * [1e-3, 1e-6, 1e-9]   max |y_N - y_(N+1)|   bound vs infinite");
    let run = |n, h| {
        let y = samples(n, h, LEN);
        let next = samples(n + 1, h, LEN);
        let gap = y
            .iter()
            .zip(next)
            .map(|(u, v)| (u - v).abs())
            .fold(0.0, f64::max);
        let bound = (4.0 * h * (LEN - 1) as f64 / 2.0_f64.powi(n as i32)).sqrt();
        println!("{n:2} {h:.8}  {:?}  {gap:.4e}  {bound:.4e}", counts(&y));
    };
    for n in [1, 2, 4, 6, 8, 10, 12, 16] {
        run(n, 0.125);
    }
    for h in [1.0 / 512.0, 1.0 / 64.0, 1.0] {
        run(12, h);
    }
    let dense = samples(12, 3.75 / 120.0, 121);
    println!(
        "N=12 uniform grid, 121 readings, max time 3.75  {:?}",
        counts(&dense)
    );
    let q = quadratic(12);
    println!(
        "N=12 quadratic delays, max time 3.75  {:?}, fifth singular value {:.5e}",
        above_floor(&q),
        q[4]
    );
    println!("control exp(-2t) at h=1/8  {:?}", counts(&control(0.125)));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_cuts_match_closed_forms() {
        let root = 15.0_f64.sqrt();
        for n in [1, 2] {
            for (i, y) in samples(n, 0.125, LEN).iter().enumerate() {
                let t = 0.125 * i as f64;
                let u = root * t / 2.0;
                let exact = if n == 1 {
                    (-t).exp()
                } else {
                    (-1.5 * t).exp() * (u.cos() + u.sin() / root)
                };
                assert!((y - exact).abs() < 1e-13);
            }
        }
    }

    #[test]
    fn propagation_and_energy_agree_across_grids() {
        for n in [2, 5, 12, 16] {
            let coarse = samples(n, 0.125, LEN);
            let fine = samples(n, 0.125 / 3.0, 3 * LEN);
            for (i, y) in coarse.iter().enumerate() {
                assert!((y - fine[3 * i]).abs() < 1e-10);
            }
            // In these coordinates the Lean energy is sum_j 2^j w_j^2.
            let p = propagator(n, 0.125);
            let energy: f64 = p
                .iter()
                .enumerate()
                .map(|(j, row)| 2.0_f64.powi(j as i32) * row[0].powi(2))
                .sum();
            assert!(energy <= 1.0);
        }
    }

    #[test]
    fn jacobi_preserves_frobenius_norm_and_finds_geometric_control() {
        for y in [samples(12, 0.125, LEN), control(0.125)] {
            let before: f64 = y.windows(M).flatten().map(|v| v * v).sum();
            let after: f64 = spectrum(&y).iter().map(|v| v * v).sum();
            assert!((before - after).abs() < 1e-11);
        }
        assert_eq!(counts(&control(0.125)), [1, 1, 1]);
        assert_eq!(counts(&samples(2, 0.125, LEN)), [2, 2, 2]);
    }

    #[test]
    fn both_denser_designs_reveal_a_fifth_direction() {
        assert_eq!(counts(&samples(12, 3.75 / 120.0, 121)), [2, 4, 5]);
        assert_eq!(above_floor(&quadratic(12)), [2, 4, 5]);
        assert_eq!(above_floor(&quadratic(2)), [2, 2, 2]);
        let uniform = spectrum(&samples(12, 0.125, LEN));
        assert!(uniform[4] < M as f64 * FLOORS[2]);
    }

    #[test]
    fn precision_matters_at_fixed_depth() {
        let [low, medium, high] = counts(&samples(12, 1.0 / 64.0, LEN));
        assert!(low < medium && medium < high && high < 12);
        assert_eq!(counts(&samples(12, 0.125, LEN)), [2, 4, 4]);
    }
}
