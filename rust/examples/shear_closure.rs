//! Free transport and the delayed return of a hidden shear wave.
//! Run with cargo run --release --example shear_closure.
//! Time integration and finite cutoffs are diagnostics. Neither is a
//! singularity test for general three-dimensional Navier–Stokes.

#[derive(Clone, Copy)]
struct Shear {
    nu: f64,
    n: i32,
    radius: usize,
}

struct Run {
    probe: f64,
    peak: f64,
    energy: f64,
}

impl Shear {
    // Index radius is the only observed mode j = 0. Missing neighbours
    // at the two ends of the Galerkin interval [-radius,radius] are zero.
    fn rhs(self, b: &[f64], t: f64, out: &mut [f64]) {
        let shear = (-self.nu * f64::from(self.n).powi(2) * t).exp();
        for (i, z) in out.iter_mut().enumerate() {
            let j = i as i32 - self.radius as i32;
            let rate = self.nu * (1.0 + f64::from(j * self.n).powi(2));
            let up = b.get(i + 1).copied().unwrap_or(0.0);
            let down = if i == 0 { 0.0 } else { b[i - 1] };
            *z = -rate * b[i] + shear * (up - down);
        }
    }

    fn run(self, m: usize, sign: f64, end: f64, refinement: usize) -> Run {
        assert!(m <= self.radius && refinement > 0 && end > 0.0);
        let len = 2 * self.radius + 1;
        let mut b = vec![0.0; len];
        b[self.radius + m] = sign;
        let mut v = b.clone();
        let mut k = b.clone();
        let mut sum = b.clone();
        let max_rate = self.nu * (1.0 + (f64::from(self.n) * self.radius as f64).powi(2));
        let steps = ((end * (max_rate * 3.0).max(500.0)).ceil() as usize).max(64) * refinement;
        let h = end / steps as f64;
        let mut peak: f64 = 0.0;
        for step in 0..steps {
            let t = step as f64 * h;
            v.copy_from_slice(&b);
            sum.fill(0.0);
            for (offset, advance, weight) in [
                (0.0, 0.5, 1.0),
                (0.5, 0.5, 2.0),
                (0.5, 1.0, 2.0),
                (1.0, 0.0, 1.0),
            ] {
                self.rhs(&v, t + h * offset, &mut k);
                for i in 0..len {
                    sum[i] += weight * k[i];
                    v[i] = b[i] + h * advance * k[i];
                }
            }
            for i in 0..len {
                b[i] += h * sum[i] / 6.0;
            }
            peak = peak.max(b[self.radius].abs());
        }
        Run {
            probe: b[self.radius],
            peak,
            energy: b.iter().map(|x| x * x).sum(),
        }
    }
}

// Repeated application of the lifted constant operator at t=0.
// p counts shear factors. No time differencing is used in this calculation.
fn derivative(order: usize, p: usize, j: i32, m: i32, nu: f64, n: i32) -> f64 {
    if order == 0 {
        return if m == j { 1.0 } else { 0.0 };
    }
    if (m - j).unsigned_abs() as usize > order {
        return 0.0;
    }
    let d = nu * (1.0 + (p as f64 + f64::from(j).powi(2)) * f64::from(n).powi(2));
    -d * derivative(order - 1, p, j, m, nu, n) + derivative(order - 1, p + 1, j + 1, m, nu, n)
        - derivative(order - 1, p + 1, j - 1, m, nu, n)
}

fn particle(a: f64, t: f64) -> (f64, f64) {
    let speed = -a.sin();
    (a + t * speed, speed)
}

fn main() {
    let a = std::f64::consts::FRAC_PI_2;
    println!(
        "At t=pi/2, (position,speed) for labels 0 and pi/2: {:?} {:?}",
        particle(0.0, a),
        particle(a, a)
    );
    let base = Shear {
        nu: 0.01,
        n: 8,
        radius: 12,
    };
    println!("nu=0.01, m=1, opposite signs, gap sampled on [0,1]");
    println!("N  slope gap   max sampled gap   upper bound  cutoff+step check at t=1");
    for n in [4, 8, 16, 32, 64] {
        let model = Shear { n, ..base };
        let pos = model.run(1, 1.0, 1.0, 1);
        let neg = model.run(1, -1.0, 1.0, 1);
        let check = Shear {
            radius: 16,
            ..model
        }
        .run(1, 1.0, 1.0, 2);
        let bound = 4.0 / (base.nu * f64::from(n).powi(2));
        println!(
            "{n:2}   {:5.1}       {:.6e}       {:.6e}  {:.3e}",
            2.0 * derivative(1, 0, 0, 1, base.nu, n),
            pos.peak + neg.peak,
            bound,
            (pos.probe - check.probe).abs()
        );
    }
    println!("N=8, nu=0.01, first nonzero derivative and difference at t=0.25");
    println!("m   derivative gap    observed gap    remaining coefficient energy (+)");
    for m in 1..=6 {
        let pos = base.run(m, 1.0, 0.25, 1);
        let neg = base.run(m, -1.0, 0.25, 1);
        println!(
            "{m}   {:.1}               {:.6e}    {:.6e}",
            2.0 * derivative(m, 0, 0, m as i32, base.nu, base.n),
            pos.probe - neg.probe,
            pos.energy
        );
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    const MODEL: Shear = Shear {
        nu: 0.01,
        n: 8,
        radius: 10,
    };

    #[test]
    fn crossing_does_not_identify_phase_states() {
        let t = std::f64::consts::FRAC_PI_2;
        let (x, v) = particle(t, t);
        let (y, w) = particle(0.0, t);
        assert!((x - y).abs() < 1e-15);
        assert!((v - w).abs() > 0.99);
        assert!((x - t * v - t).abs() < 1e-15);
    }

    #[test]
    fn arrival_is_independent_of_viscosity_and_frequency() {
        for (n, nu) in [(1, 0.0), (8, 0.01), (256, 2.0)] {
            for m in 1..=48 {
                for k in 0..m {
                    assert_eq!(derivative(k, 0, 0, m as i32, nu, n), 0.0);
                }
                assert_eq!(derivative(m, 0, 0, m as i32, nu, n), 1.0);
            }
        }
    }

    #[test]
    fn advection_is_skew_and_heat_dissipates() {
        let x: Vec<_> = (-10..=10)
            .map(|i| (1.3 * f64::from(i) + 0.4).sin())
            .collect();
        let mut dx = vec![0.0; x.len()];
        MODEL.rhs(&x, 0.7, &mut dx);
        let lhs: f64 = x.iter().zip(&dx).map(|(u, v)| u * v).sum();
        let rhs: f64 = x
            .iter()
            .enumerate()
            .map(|(i, u)| -MODEL.nu * (1.0 + ((i as f64 - 10.0) * 8.0).powi(2)) * u * u)
            .sum();
        assert!((lhs - rhs).abs() < 1e-11);
    }

    #[test]
    fn probe_starts_at_the_predicted_order() {
        let mut factorial = 1.0;
        let t: f64 = 0.0001;
        for m in 1..=5 {
            factorial *= m as f64;
            let signal = MODEL.run(m, 1.0, t, 4).probe;
            assert!((signal * factorial / t.powi(m as i32) - 1.0).abs() < 0.002);
        }
    }

    #[test]
    fn refining_each_cutoff_and_grid_preserves_the_signal() {
        for m in [1, 3, 6] {
            let coarse = MODEL.run(m, 1.0, 0.25, 1);
            let fine = MODEL.run(m, 1.0, 0.25, 2);
            let deep = Shear {
                radius: 16,
                ..MODEL
            }
            .run(m, 1.0, 0.25, 1);
            let neg = MODEL.run(m, -1.0, 0.25, 1);
            assert!((coarse.probe - fine.probe).abs() < 1e-10);
            assert!((coarse.probe - deep.probe).abs() < 1e-10);
            assert_eq!(coarse.probe, -neg.probe);
            assert!(coarse.energy <= 1.0);
        }
    }

    #[test]
    fn finer_shear_has_a_smaller_observed_effect_at_fixed_viscosity() {
        let mut prev = 2.0;
        for n in [4, 8, 16, 32, 64] {
            let r = Shear { n, ..MODEL }.run(1, 1.0, 1.0, 1);
            assert!(r.peak < prev);
            assert!(r.peak <= 2.0 / (MODEL.nu * f64::from(n).powi(2)));
            prev = r.peak;
        }
    }
}
