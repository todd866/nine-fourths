//! Infinite shear hierarchy in collision time tau = r*t. The sole input
//! is q = d/r = epsilon*k. Compare the mean with exp(-q^2*tau/2).
//! Run with cargo run --release --example continuum_diffusion.
//! Uniform-in-time inequalities are in ContinuumDiffusion.lean.

const PER_UNIT: usize = 32;

// u_n = (-i)^n a_n. Omit the first absent harmonic at the far edge.
// No velocity grid is used in this integrator.
fn rhs<const N: usize>(q: f64, a: &[f64; N]) -> [f64; N] {
    let mut y = [0.0; N];
    y[0] = -q * a[1];
    for j in 1..N {
        let next = a.get(j + 1).copied().unwrap_or(0.0);
        y[j] = -a[j] + 0.5 * q * (a[j - 1] - next);
    }
    y
}

fn step<const N: usize>(q: f64, dt: f64, a: &mut [f64; N]) {
    let plus = |k: &[f64; N], weight: f64| -> [f64; N] {
        std::array::from_fn(|i| a[i] + weight * dt * k[i])
    };
    let k1 = rhs(q, a);
    let k2 = rhs(q, &plus(&k1, 0.5));
    let k3 = rhs(q, &plus(&k2, 0.5));
    let k4 = rhs(q, &plus(&k3, 1.0));
    for i in 0..N {
        a[i] += dt / 6.0 * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
    }
}

#[derive(Debug)]
struct Run {
    half_gap: f64,
    peak: f64,
    peak_time: f64,
    final_mean: f64,
}

fn solve<const N: usize>(q: f64, per_unit: usize) -> Run {
    assert!(N >= 2 && (1.0 / 64.0..=1.0).contains(&q));
    assert!(per_unit > 0 && per_unit.is_multiple_of(2));
    let mut a = [0.0; N];
    a[0] = 1.0;
    let dt = 1.0 / per_unit as f64;
    let mut half_gap = 0.0;
    let mut peak = 0.0;
    let mut peak_time = 0.0;
    let steps = (8.0 / (q * q * dt)).ceil() as usize;
    for i in 1..=steps {
        step(q, dt, &mut a);
        let tau = dt * i as f64;
        let gap = (a[0] - (-0.5 * q * q * tau).exp()).abs();
        if i == per_unit / 2 {
            half_gap = gap;
        }
        if gap > peak {
            peak = gap;
            peak_time = tau;
        }
    }
    Run {
        half_gap,
        peak,
        peak_time,
        final_mean: a[0],
    }
}

fn main() {
    println!("Fixed k=1 and epsilon=q, from tau=0 to tau=8/q^2");
    println!(
        "       q   half-time gap   gap/q^2   sampled peak   peak/q^2   peak tau   final mean"
    );
    for j in 0..=6 {
        let q = 0.5_f64.powi(j);
        let s = solve::<16>(q, PER_UNIT);
        println!(
            "{q:8.6}   {:13.6e}   {:7.5}   {:12.6e}   {:8.5}   {:8.3}   {:10.7}",
            s.half_gap,
            s.half_gap / q.powi(2),
            s.peak,
            s.peak / q.powi(2),
            s.peak_time,
            s.final_mean
        );
    }
    let s = solve::<16>(1.0, PER_UNIT);
    println!("Moving k=1/epsilon, tau=1/2, all k have q=1");
    println!("     k          t    unit gap    gap at amplitude 1/k    gradient gap");
    for k in [1.0_f64, 4.0, 16.0, 64.0, 256.0] {
        println!(
            "{k:6.0}   {:9.3e}   {:9.6}    {:20.6e}    {:12.6}",
            0.5 / k.powi(2),
            s.half_gap,
            s.half_gap / k,
            s.half_gap
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent angular calculation. At order p the generator has
    // produced a trigonometric polynomial of degree at most p. Uniform
    // 64-point quadrature therefore integrates every term through 32.
    // The omitted Taylor tail at tau=0.5 and q<=1 is bounded in exact
    // arithmetic by exp(1.5) * 1.5^33 / 33! since ||G|| <= 3.
    fn angular_half(q: f64) -> f64 {
        let cosines: Vec<_> = (0..64)
            .map(|i| (std::f64::consts::TAU * i as f64 / 64.0).cos())
            .collect();
        let mut h = [[1.0, 0.0]; 64];
        let mut sum = 1.0;
        let average = |h: &[[f64; 2]; 64]| -> [f64; 2] {
            std::array::from_fn(|j| h.iter().map(|a| a[j]).sum::<f64>() / 64.0)
        };
        for p in 1..=32 {
            let m = average(&h);
            let dt = 0.5 / p as f64;
            for (a, &c) in h.iter_mut().zip(&cosines) {
                *a = [
                    dt * (m[0] - a[0] + q * c * a[1]),
                    dt * (m[1] - a[1] - q * c * a[0]),
                ];
            }
            let new = average(&h);
            assert!(new[1].abs() < 1e-14);
            sum += new[0];
        }
        sum
    }

    #[test]
    fn streaming_transfers_energy_without_creating_it() {
        let a = [1.0, 2.0, -1.0, 0.5, 3.0];
        let z = rhs(0.5, &a);
        let p: f64 = (1..a.len()).map(|j| a[j] * z[j]).sum();
        let loss: f64 = a[1..].iter().map(|x| x * x).sum();
        assert_eq!(a[0] * z[0] + 2.0 * p, -2.0 * loss);
    }

    #[test]
    fn exact_generator_starts_flat_with_large_curvature() {
        for q in [1.0, 0.5, 0.125] {
            let first = rhs(q, &[1.0, 0.0, 0.0]);
            assert_eq!(first[0], 0.0);
            assert_eq!(rhs(q, &first)[0], -0.5 * q * q);
        }
    }

    #[test]
    fn check_both_bounds_with_an_independent_angular_series() {
        for j in 0..=6 {
            let q = 0.5_f64.powi(j);
            let exact_heat = (-q * q / 4.0).exp();
            let reference = (angular_half(q) - exact_heat).abs();
            let s = solve::<16>(q, PER_UNIT);
            assert!(reference >= 3.0 / 40.0 * q * q);
            assert!((s.half_gap - reference).abs() < 1e-8 * q * q);
            assert!(s.peak >= s.half_gap && s.peak <= 3.0 * q * q);
        }
    }

    #[test]
    fn peak_survives_separate_time_and_mode_refinement() {
        for q in [1.0, 0.5, 0.25, 0.125, 0.0625] {
            let base = solve::<16>(q, PER_UNIT);
            let modes = solve::<32>(q, PER_UNIT);
            let fine = solve::<16>(q, 2 * PER_UNIT);
            assert!((modes.peak - base.peak).abs() < 1e-10);
            assert!((fine.peak - base.peak).abs() < 1e-4 * q * q);
            assert!((fine.final_mean - base.final_mean).abs() < 1e-8);
        }
    }
}
