//! Integrate two complex amplitudes directly in polar coordinates.
//! No determinant is used by the detector or its background subtraction.
//! All radii, temperatures and cutoffs here are dimensionless examples.
use std::f64::consts::{PI, TAU};

type V = [f64; 4];
const UNIT: V = [1., 0., 0., 0.];
const BLIND: V = [1., 1., 0., 0.];
const FULL: V = [2., 0.8, -0.4, 0.6];
const TRAP: V = [2.5, 0.2, 0.4, 0.5];

fn copies(b: V, v: V, n: f64) -> V {
    std::array::from_fn(|i| b[i] + n * v[i])
}

// Gauss-Legendre in radius on [0,1] including the disk weight 2r dr.
fn radii(n: usize) -> Vec<(f64, f64)> {
    let mut nodes = Vec::new();
    for j in 0..n {
        let mut x = (PI * (j as f64 + 0.75) / (n as f64 + 0.5)).cos();
        for _ in 0..32 {
            let (mut p, mut prev) = (1., 0.);
            for k in 1..=n {
                let t = k as f64;
                (p, prev) = (((2. * t - 1.) * x * p - (t - 1.) * prev) / t, p);
            }
            let dp = n as f64 * (prev - x * p) / (1. - x * x);
            if (p / dp).abs() < 1e-15 {
                nodes.push(((x + 1.) / 2., (1. + x) / ((1. - x * x) * dp * dp)));
                break;
            }
            x -= p / dp;
        }
    }
    assert_eq!(n, nodes.len());
    nodes
}

struct Detector {
    radial: Vec<(f64, f64)>,
    phase: Vec<(f64, f64)>,
    cutoff: f64,
    beta: f64,
}

impl Detector {
    fn new(n: usize, cutoff: f64, beta: f64) -> Self {
        Self {
            radial: radii(n),
            phase: (0..2 * n)
                .map(|j| (TAU * j as f64 / (2 * n) as f64).sin_cos())
                .collect(),
            cutoff,
            beta,
        }
    }
    // Average over a product of two complex disks. Common phase cancels.
    fn mean(&self, [i, d, u, v]: V, r: f64) -> f64 {
        let mut sum = 0.;
        for &(s, ws) in &self.radial {
            for &(t, wt) in &self.radial {
                let base = ((i + d) * s * s + (i - d) * t * t) / 2.;
                let angle_sum: f64 = self
                    .phase
                    .iter()
                    .map(|&(sin, cos)| {
                        let e = base + s * t * (u * cos + v * sin);
                        (-self.beta * r * r * e).exp()
                    })
                    .sum();
                sum += ws * wt * angle_sum;
            }
        }
        sum / self.phase.len() as f64
    }

    fn mass(&self, v: V) -> f64 {
        (PI * self.cutoff.powi(2)).powi(2) * self.mean(v, self.cutoff)
    }
    // Radius zero evaluates the integrand at the origin, not a point probability.
    fn density(&self, v: V, r: f64) -> f64 {
        self.mean(v, r) / self.mass(v)
    }

    fn difference(&self, b: V, v: V, r: f64) -> f64 {
        let p = |n| self.density(copies(b, v, n), r);
        (p(2.) - 2. * p(1.) + p(0.)) / 2.
    }
    fn calibrated(&self, b: V, v: V, r: f64) -> f64 {
        self.difference(b, v, r) / self.difference(b, UNIT, r)
    }
}

fn main() {
    let d = Detector::new(48, 10., 1.);
    println!("radius,raw_blind_change,corrected_blind,corrected_full");
    for r in [0.2, 0.1, 0.05, 0.01, 0.] {
        let raw = d.density(copies(TRAP, BLIND, 1.), r) - d.density(TRAP, r);
        println!(
            "{r:.3},{raw:.9},{:.9},{:.9}",
            d.calibrated(TRAP, BLIND, r),
            d.calibrated(TRAP, FULL, r)
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn gap([t, x, y, z]: V) -> f64 {
        t * t - x * x - y * y - z * z
    }
    fn close(x: f64, y: f64, epsilon: f64) {
        assert!((x - y).abs() < epsilon, "{x} vs {y}");
    }

    #[test]
    fn repeat_law_and_free_mode() {
        let d = Detector::new(56, 9., 1.);
        close(d.mean([0.; 4], 3.), 1., 1e-12);
        close(d.mass(FULL) / d.mass(FULL.map(|t| 4. * t)), 16., 1e-7);
        let larger = Detector::new(56, 18., 1.);
        close(larger.mass(BLIND) / d.mass(BLIND), 4., 1e-7);
        close(larger.mass(FULL) / d.mass(FULL), 1., 1e-7);
    }
    #[test]
    fn two_backgrounds_and_temperatures() {
        for beta in [0.75, 1.5] {
            let d = Detector::new(56, 9., beta);
            for b in [UNIT, TRAP] {
                assert!(d.density(copies(b, BLIND, 1.), 0.) > d.density(b, 0.));
                for v in [BLIND, FULL, [2., 0., 0., 2.]] {
                    close(d.calibrated(b, v, 0.), gap(v), 1e-7);
                }
            }
        }
    }
    #[test]
    fn finite_window_bounds_and_convergence() {
        let d = Detector::new(48, 10., 1.);
        let mut prev = f64::INFINITY;
        for r in [0.2, 0.1, 0.05, 0.01] {
            for v in [TRAP, copies(TRAP, FULL, 1.), copies(TRAP, FULL, 2.)] {
                let p = d.density(v, r);
                let peak = gap(v) / (4. * PI * PI);
                assert!(p <= peak + 1e-8 && p >= peak * (-2. * v[0] * r * r).exp() - 1e-8);
            }
            let err = (d.calibrated(TRAP, FULL, r) - gap(FULL)).abs();
            assert!(err < prev);
            prev = err;
        }
        assert!(prev < 0.002);
    }
}
