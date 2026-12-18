//! Binary exchange and a continuum shear trace. One spatial harmonic is represented by
//! its cosine and negative sine coefficients (real and imaginary parts).
//! From rust/: cargo run --release --example kinetic_exchange
//! The time samples are diagnostics. See the Lean proofs for uniform bounds.

type Pair = [f64; 2];

fn speed(n: usize, j: usize) -> f64 {
    j as f64 - 0.5 * n as f64
}

fn alternating(n: usize) -> Vec<i128> {
    let mut w = 1_i128;
    (0..=n)
        .map(|j| {
            let answer = if (n - j).is_multiple_of(2) { w } else { -w };
            w = w * (n - j) as i128 / (j + 1) as i128;
            answer
        })
        .collect()
}

fn seed(n: usize) -> Vec<Pair> {
    alternating(n)
        .into_iter()
        .map(|w| [w as f64, 0.0])
        .collect()
}

fn norm(z: Pair) -> f64 {
    z[0].hypot(z[1])
}

fn mean(h: &[Pair]) -> Pair {
    let mut sum = [0.0; 2];
    for z in h {
        sum[0] += z[0];
        sum[1] += z[1];
    }
    [sum[0] / h.len() as f64, sum[1] / h.len() as f64]
}

fn energy(h: &[Pair]) -> f64 {
    h.iter().map(|[x, y]| x * x + y * y).sum()
}

fn viscosity(n: usize) -> f64 {
    (0..=n).map(|j| speed(n, j).powi(2)).sum::<f64>() / (n + 1) as f64
}

fn rhs(h: &[Pair], eps: f64, out: &mut [Pair]) {
    let g = mean(h);
    let rate = eps.powi(-2);
    for (j, (z, dz)) in h.iter().zip(out).enumerate() {
        let a = speed(h.len() - 1, j) / eps;
        dz[0] = a * z[1] + rate * (g[0] - z[0]);
        dz[1] = -a * z[0] + rate * (g[1] - z[1]);
    }
}

struct Run {
    peak_mean: f64,
    peak_error: f64,
    final_mean: Pair,
    final_energy: f64,
    largest: f64,
}

// Fixed-step RK4. Resolve the fast collision time even when the measured
// mode is already close to the slow, limiting heat equation.
fn solve(initial: &[Pair], eps: f64, end: f64, refinement: usize) -> Run {
    let n = initial.len() - 1;
    let mu = viscosity(n);
    let dt_inv = (32.0 * (eps.powi(-2) + 0.5 * n as f64 / eps)).max(512.0);
    let steps = ((end * dt_inv).ceil() as usize).max(64) * refinement;
    let dt = end / steps as f64;
    let m0 = mean(initial);
    let mut h = initial.to_vec();
    let mut y = h.clone();
    let mut k = h.clone();
    let mut acc = h.clone();
    let mut peak_mean = norm(m0);
    let mut peak_error = 0.0_f64;
    let mut largest = 0.0_f64;
    for i in 1..=steps {
        acc.fill([0.0; 2]);
        y.copy_from_slice(&h);
        for (next, weight) in [(0.5, 1.0), (0.5, 2.0), (1.0, 2.0), (0.0, 1.0)] {
            rhs(&y, eps, &mut k);
            for j in 0..=n {
                for q in 0..2 {
                    acc[j][q] += weight * k[j][q];
                    y[j][q] = h[j][q] + dt * next * k[j][q];
                }
            }
        }
        for (z, a) in h.iter_mut().zip(&acc) {
            z[0] += dt * a[0] / 6.0;
            z[1] += dt * a[1] / 6.0;
            largest = largest.max(norm(*z));
        }
        let u = mean(&h);
        peak_mean = peak_mean.max(norm(u));
        let decay = (-mu * (i as f64 * dt)).exp();
        peak_error = peak_error.max(norm([u[0] - m0[0] * decay, u[1] - m0[1] * decay]));
    }
    Run {
        peak_mean,
        peak_error,
        final_mean: mean(&h),
        final_energy: energy(&h),
        largest,
    }
}

// Continuum model with d=2. In the basis (-i)^k cos(k theta) the
// generator is integral for integral r. Starting in the constant mode,
// derivative k cannot have reached any index greater than k.
fn continuum_derivatives(count: usize, r: i128) -> Vec<i128> {
    let mut a = vec![1_i128];
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(a[0]);
        let mut next = vec![0; a.len() + 1];
        next[1] = 2 * a[0];
        for (k, &v) in a.iter().enumerate().skip(1) {
            next[k - 1] -= v;
            next[k] -= r * v;
            next[k + 1] += v;
        }
        a = next;
    }
    out
}

// Leading Hankel determinants by fraction-free (Bareiss) elimination.
// Only used at small orders with nonzero leading pivots. Every division
// is checked and the multiplication/subtraction use checked arithmetic.
fn hankel_determinants(m: usize, r: i128) -> Vec<i128> {
    assert!((1..=10).contains(&m) && (0..=3).contains(&r));
    let data = continuum_derivatives(2 * m - 1, r);
    let mut rows: Vec<_> = data.windows(m).map(<[i128]>::to_vec).collect();
    let mut last = 1;
    let mut out = Vec::with_capacity(m);
    for k in 0..m {
        let pivot = rows[k][k];
        out.push(pivot);
        for i in k + 1..m {
            for j in k + 1..m {
                let x = rows[i][j].checked_mul(pivot).unwrap();
                let y = rows[i][k].checked_mul(rows[k][j]).unwrap();
                let num = x.checked_sub(y).unwrap();
                assert_eq!(num % last, 0);
                rows[i][j] = num / last;
            }
        }
        last = pivot;
    }
    out
}

fn main() {
    let n = 4;
    let h = seed(n);
    let b = 1.0 + energy(&h).sqrt();
    let mu = viscosity(n);
    println!(
        "n={n}, {} velocities, viscosity={mu:.6}, B={b:.6}",
        2 * (n + 1)
    );
    println!("eps      |M0^(4)(0)|  peak velocity gap  peak heat error  final energy  positivity margin  gas at 1");
    for eps in [0.5_f64, 0.25, 0.125, 0.0625, 0.03125] {
        let hidden = solve(&h, eps, 1.0, 1);
        let common = solve(&vec![[1.0, 0.0]; n + 1], eps, 1.0, 1);
        println!(
            "{eps:<8.5} {:>12.0}  {:>17.6e}  {:>15.6e}  {:>12.4e}  {:>17.5}  {:>10.6}",
            24.0 / eps.powi(4),
            2.0 * hidden.peak_mean / b,
            common.peak_error,
            hidden.final_energy,
            b - hidden.largest,
            common.final_mean[0]
        );
    }
    println!("unit initial mean target at t=1 is {:.8}", (-mu).exp());
    println!("Continuum, d=2 r=1, leading Hankel determinants for sizes 1 to 10");
    println!("{:?}", hankel_determinants(10, 1));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_continuum_trace_has_growing_hankel_rank() {
        for r in 0..=3 {
            let dets = hankel_determinants(10, r);
            // Two triangular matrices contribute diagonals (-1)^j
            // and 1, 2, 2, ... independently of the damping rate.
            for (k, det) in dets.into_iter().enumerate() {
                let sign = if (k * (k + 1) / 2).is_multiple_of(2) {
                    1
                } else {
                    -1
                };
                assert_eq!(det, sign * (1_i128 << k));
            }
        }
    }

    #[test]
    fn all_lower_powers_cancel_exactly() {
        for n in 1..=16 {
            let c = alternating(n);
            let factorial: i128 = (1..=n as i128).product();
            for k in 0..=n {
                // Doubled velocities keep half-integer grids exact.
                let sum: i128 = c
                    .iter()
                    .enumerate()
                    .map(|(j, a)| a * (2 * j as i128 - n as i128).pow(k as u32))
                    .sum();
                assert_eq!(
                    sum,
                    if k == n {
                        factorial * 2_i128.pow(n as u32)
                    } else {
                        0
                    }
                );
            }
        }
    }

    #[test]
    fn binary_sum_matches_relaxation_and_conserves_transverse_momentum() {
        let mut h = seed(5);
        h[0] = [0.5, 1.0];
        let b = 1.0 + energy(&h).sqrt();
        let a: Vec<_> = h.iter().map(|z| z[0] * 0.6 - z[1] * 0.8).collect();
        let count = a.len() as f64;
        let mut total = 0.0;
        for u in &a {
            let exchange = a
                .iter()
                .map(|w| (b - u) * (b + w) - (b + u) * (b - w))
                .sum::<f64>()
                / (2.0 * b * count);
            assert!((exchange - (a.iter().sum::<f64>() / count - u)).abs() < 1e-12);
            total += exchange;
        }
        assert!(total.abs() < 1e-12);
    }

    #[test]
    fn only_collisions_damp_the_harmonic() {
        let h = vec![[1.0, -0.3], [-0.4, 2.0], [0.0, 0.4], [0.2, 1.5]];
        let eps = 0.125;
        let mut out = h.clone();
        rhs(&h, eps, &mut out);
        let dot: f64 = h
            .iter()
            .zip(out)
            .map(|(u, v)| u[0] * v[0] + u[1] * v[1])
            .sum();
        let g = mean(&h);
        let variance: f64 = h
            .iter()
            .map(|z| (z[0] - g[0]).powi(2) + (z[1] - g[1]).powi(2))
            .sum();
        assert!((dot + variance / eps.powi(2)).abs() < 1e-11);
    }

    #[test]
    fn hidden_signal_has_the_predicted_leading_coefficient() {
        // At t=1e-4 the fourth-order signal is only 1.6e-15, below
        // a reliable cancellation threshold for these O(1) populations.
        let t = 0.002;
        for n in 1..=4 {
            let r = solve(&seed(n), 0.5, t, 2);
            // Delta^n(v^n)=n! cancels the Taylor denominator.
            let measured = norm(r.final_mean) * (n + 1) as f64;
            assert!((measured / (t / 0.5).powi(n as i32) - 1.0).abs() < 0.03);
        }
    }

    #[test]
    fn repeated_generator_has_the_exact_delayed_response() {
        // At eps=1/2 all pre-arrival terms here are small integers.
        for n in 1..=8 {
            let mut h = seed(n);
            let mut next = h.clone();
            for _ in 0..n {
                assert_eq!(mean(&h), [0.0, 0.0]);
                rhs(&h, 0.5, &mut next);
                std::mem::swap(&mut h, &mut next);
            }
            let a: f64 = h.iter().map(|z| z[0]).sum();
            let b: f64 = h.iter().map(|z| z[1]).sum();
            let exact = (1..=n).fold(1.0, |a, k| a * 2.0 * k as f64);
            let phase = [[1.0, 0.0], [0.0, -1.0], [-1.0, 0.0], [0.0, 1.0]][n % 4];
            assert_eq!([a, b], [exact * phase[0], exact * phase[1]]);
        }
    }

    #[test]
    fn values_shrink_while_the_initial_derivative_grows() {
        let h = seed(4);
        let b = 1.0 + energy(&h).sqrt();
        let (mut previous, mut derivative) = (f64::INFINITY, 0.0);
        for eps in [0.5_f64, 0.25, 0.125, 0.0625, 0.03125] {
            let r = solve(&h, eps, 1.0, 1);
            let finer = solve(&h, eps, 1.0, 2);
            assert!((r.peak_mean - finer.peak_mean).abs() < 1e-4 * finer.peak_mean);
            assert!(r.peak_mean > 0.0 && r.peak_mean < previous);
            assert!(r.largest < b && r.final_energy < energy(&h));
            assert!(24.0 / eps.powi(4) > derivative);
            derivative = 24.0 / eps.powi(4);
            previous = r.peak_mean;
        }
    }

    #[test]
    fn nonzero_shear_approaches_heat_and_survives_grid_refinement() {
        let h = vec![[1.0, 0.0]; 5];
        let mut previous = f64::INFINITY;
        for eps in [0.5, 0.25, 0.125, 0.0625, 0.03125] {
            let coarse = solve(&h, eps, 1.0, 1);
            let fine = solve(&h, eps, 1.0, 2);
            assert!(fine.peak_error < previous);
            assert!((coarse.final_mean[0] - fine.final_mean[0]).abs() < 1e-9);
            assert!(fine.final_mean[1].abs() < 1e-12);
            previous = fine.peak_error;
        }
        assert!(previous < 0.003);
        assert_eq!(viscosity(4), 2.0);
    }
}
