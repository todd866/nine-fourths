//! Configuration tests for the common receiver. The label s has no time unit.
//! Uniform sign counts and samples on a prime-log line are different experiments.
use std::ops::{Add, Sub};

const PRIMES: [u32; 16] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53];
const SAMPLES: usize = 100_000;

#[derive(Clone, Copy, Debug, Default)]
struct Amp(f64, f64);

impl Add for Amp {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        Self(self.0 + b.0, self.1 + b.1)
    }
}
impl Sub for Amp {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        Self(self.0 - b.0, self.1 - b.1)
    }
}
impl Amp {
    fn phase(a: f64) -> Self {
        let (s, c) = a.sin_cos();
        Self(c, s)
    }
    fn scale(self, t: f64) -> Self {
        Self(t * self.0, t * self.1)
    }
    fn sq(self) -> f64 {
        self.0 * self.0 + self.1 * self.1
    }
}
fn mean(x: &[Amp]) -> Amp {
    assert!(!x.is_empty());
    x.iter()
        .fold(Amp::default(), |s, &a| s + a)
        .scale(1. / x.len() as f64)
}
fn cost(x: &[Amp], z: Amp) -> f64 {
    x.iter().map(|&a| (a - z).sq()).sum()
}
fn exchange(x: &mut [Amp], z: &mut Amp) {
    let m = mean(x);
    for a in x {
        *a = *a - m + *z;
    }
    *z = m;
}
fn capture(x: &[Amp]) -> f64 {
    x.len() as f64 * mean(x).sq()
}
fn relative_bit(a: Amp, z: Amp) -> bool {
    (a + z).sq() < (a - z).sq()
}
fn modes(n: usize, s: f64) -> Vec<Amp> {
    PRIMES[..n]
        .iter()
        .map(|&p| Amp::phase(s * f64::from(p).ln()))
        .collect()
}
fn sign_hits(x: &[Amp]) -> Vec<usize> {
    let n = x.len();
    assert!((1..=PRIMES.len()).contains(&n));
    let mut bank = x.to_vec();
    (0..1usize << (n - 1))
        .filter(|&mask| {
            for i in 1..n {
                bank[i] = if mask & (1 << (i - 1)) == 0 {
                    x[i]
                } else {
                    x[i].scale(-1.)
                };
            }
            capture(&bank) > n as f64 - 1.
        })
        .collect()
}

#[derive(Default)]
struct Scan {
    hits: usize,
    windows: usize,
    first: Option<usize>,
    peak: f64,
    label: usize,
}

// Scan a line of configurations with the first reunion excluded.
// A new window needs an intervening sample below the rearming level.
fn scan(n: usize, step: f64, samples: usize) -> Scan {
    scan_gates(n, step, samples, n as f64 - 2., n as f64 - 1., false)
}

// Frequency controls have the same endpoints. Equally spaced modes
// share one relative frequency, so the common orientation cancels.
fn template(n: usize, s: f64, regular: bool) -> Vec<Amp> {
    if !regular {
        return modes(n, s);
    }
    let lo = f64::from(PRIMES[0]).ln();
    let gap = (f64::from(PRIMES[n - 1]).ln() - lo) / (n - 1) as f64;
    (0..n)
        .map(|i| Amp::phase(s * (lo + i as f64 * gap)))
        .collect()
}
fn scan_gates(n: usize, step: f64, samples: usize, low: f64, high: f64, regular: bool) -> Scan {
    assert!(n >= 2 && low < high);
    let mut stats = Scan::default();
    let mut armed = false;
    for j in 1..=samples {
        let g = capture(&template(n, step * j as f64, regular));
        if g > stats.peak {
            stats.peak = g;
            stats.label = j;
        }
        if g <= low {
            armed = true;
        }
        if g > high {
            stats.hits += 1;
            if armed {
                stats.windows += 1;
                stats.first.get_or_insert(j);
                armed = false;
            }
        }
    }
    stats
}

// The analytic oscillation envelope is proved in CaptureResolution. The
// numerical evaluations here are ordinary f64 with a guard band. Abort
// if a threshold remains ambiguous instead of silently skipping a window.
struct Gates {
    slopes: Vec<f64>,
    span: f64,
    armed: bool,
    hits: usize,
}

impl Gates {
    fn read(&self, s: f64) -> f64 {
        let sum = self
            .slopes
            .iter()
            .fold(Amp::default(), |v, &w| v + Amp::phase(s * w));
        sum.sq() / (self.slopes.len() as f64).powi(2)
    }

    fn interval(&mut self, a: f64, b: f64, left: f64, right: f64, depth: u32) {
        const GUARD: f64 = 1e-9;
        let mid = (a + b) / 2.;
        let val = self.read(mid);
        let radius = self.span * (b - a) / 2. + GUARD;
        let can_low = val - radius <= 0.5;
        let can_high = val + radius > 0.75;
        // Until the opposite threshold becomes reachable, encountering
        // the current threshold more than once has no effect.
        if (!self.armed && !can_low) || (self.armed && !can_high) {
            return;
        }
        if !can_low && val.max(left).max(right) > 0.75 + GUARD {
            self.hits += 1;
            self.armed = false;
            return;
        }
        if !can_high && val.min(left).min(right) <= 0.5 - GUARD {
            self.armed = true;
            return;
        }
        assert!(
            depth < 40 && a < mid && mid < b,
            "unresolved interval {a} to {b}"
        );
        self.interval(a, mid, left, val, depth + 1);
        self.interval(mid, b, val, right, depth + 1);
    }
}

#[derive(Clone, Copy)]
enum Spacing {
    PrimeLog,
    Regular,
    PrimeRoot,
    Curved,
}
const FAMILIES: [Spacing; 4] = [
    Spacing::PrimeLog,
    Spacing::Regular,
    Spacing::PrimeRoot,
    Spacing::Curved,
];

// All four spectra have the same span at a given N. Removing their
// common offset makes no difference to the magnitude of the mean.
fn adaptive(n: usize, family: Spacing, end: usize, stride: usize) -> usize {
    assert!((2..=PRIMES.len()).contains(&n) && stride > 0);
    let hi = f64::from(PRIMES[n - 1]);
    let span = hi.ln() - 2_f64.ln();
    let slopes = (0..n)
        .map(|i| {
            let u = i as f64 / (n - 1) as f64;
            match family {
                Spacing::PrimeLog => f64::from(PRIMES[i]).ln() - 2_f64.ln(),
                Spacing::Regular => span * u,
                Spacing::PrimeRoot => {
                    span * (f64::from(PRIMES[i]).sqrt() - 2_f64.sqrt()) / (hi.sqrt() - 2_f64.sqrt())
                }
                Spacing::Curved => span * u.exp_m1() / 1_f64.exp_m1(),
            }
        })
        .collect();
    let mut g = Gates {
        slopes,
        span,
        armed: false,
        hits: 0,
    };
    let mut left = g.read(0.);
    for i in (0..end).step_by(stride) {
        let b = (i + stride).min(end) as f64;
        let right = g.read(b);
        g.interval(i as f64, b, left, right, 0);
        left = right;
    }
    g.hits
}

fn main() {
    println!(
        "modes,sign_patterns,accepted_at_origin,high_samples,rearmed_hits,first_index,peak_capture"
    );
    for n in [3usize, 4, 6, 8, 12, 16] {
        let stats = scan(n, 1., SAMPLES);
        let origin = sign_hits(&modes(n, 0.)).len();
        println!(
            "{n},{},{origin},{},{},{},{:.8}",
            1usize << (n - 1),
            stats.hits,
            stats.windows,
            stats
                .first
                .map_or_else(|| "NA".to_owned(), |j| j.to_string()),
            stats.peak
        );
    }
    println!(
        "modes,prime_75pct,equal_spacing_75pct,prime_75pct_half_step,equal_spacing_75pct_half_step"
    );
    for n in [3usize, 4, 6, 8, 12, 16] {
        let count = |h, samples, regular| {
            scan_gates(n, h, samples, 0.5 * n as f64, 0.75 * n as f64, regular).windows
        };
        println!(
            "{n},{},{},{},{}",
            count(1., SAMPLES, false),
            count(1., SAMPLES, true),
            count(0.5, 2 * SAMPLES, false),
            count(0.5, 2 * SAMPLES, true)
        );
    }
    println!("modes,log_prime,equal_spacing,sqrt_prime,curved");
    for n in [3usize, 4, 6, 8, 12, 16] {
        let [log, regular, root, curved] = FAMILIES.map(|family| {
            let count = adaptive(n, family, SAMPLES, 1);
            assert_eq!(
                count,
                adaptive(n, family, SAMPLES, 7),
                "initial grid sensitivity at N={n}"
            );
            count
        });
        println!("{n},{log},{regular},{root},{curved}");
    }
    // A relative sign, unreadable from port energy alone.
    let mut x = modes(4, scan(4, 1., SAMPLES).label as f64);
    let original = x.clone();
    let mut port = Amp::default();
    exchange(&mut x, &mut port);
    eprintln!(
        "four-mode example: captured={:.8}, residual={:.8}, opposite signs decoded as {} and {}",
        4. * port.sq(),
        cost(&x, Amp::default()),
        relative_bit(port, port),
        relative_bit(port, port.scale(-1.))
    );
    exchange(&mut x, &mut port);
    let error: f64 = x.iter().zip(original).map(|(&a, b)| (a - b).sq()).sum();
    eprintln!("reversal squared error={error:.2e}");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;
    fn close(a: f64, b: f64, t: f64) {
        assert!((a - b).abs() < t, "{a} vs {b}");
    }

    #[test]
    fn exchange_roundtrip_and_balance() {
        for n in 2..=12 {
            let x = modes(n, 5.3);
            for init in [Amp::default(), Amp(-0.2, 0.6)] {
                let mut bank = x.clone();
                let mut z = init;
                exchange(&mut bank, &mut z);
                close(
                    cost(&bank, Amp::default()) + n as f64 * z.sq(),
                    n as f64 * (1. + init.sq()),
                    1e-11,
                );
                close(
                    cost(&x, init),
                    cost(&x, mean(&x)) + n as f64 * (mean(&x) - init).sq(),
                    1e-11,
                );
                exchange(&mut bank, &mut z);
                for (&a, &b) in x.iter().zip(&bank) {
                    close((a - b).sq(), 0., 1e-25);
                }
                close((z - init).sq(), 0., 1e-25);
            }
        }
    }
    #[test]
    fn negative_gradient_is_sine_pull() {
        let u = [0., 0.25, 0.7, 1.1];
        let residual = |a: f64| {
            let mut x = u.map(Amp::phase);
            x[0] = Amp::phase(a);
            cost(&x, mean(&x))
        };
        let h = 1e-5;
        let force = (residual(-h) - residual(h)) / (2. * h);
        assert!(force > 0.);
        close(force, 0.5 * u.iter().map(|a| a.sin()).sum::<f64>(), 1e-8);
        close(capture(&modes(4, 0.)), 4., 1e-12);
    }
    #[test]
    fn opposite_pair_and_reversal() {
        let gap = (3_f64 / 2.).ln();
        for n in 2..=10 {
            for j in 0..30 {
                let s = (2 * j + 1) as f64 * PI / gap;
                assert!(capture(&modes(n, s)) <= n as f64 - 2. + 1e-10);
                close(capture(&modes(n, s)), capture(&modes(n, -s)), 1e-10);
            }
        }
    }
    #[test]
    fn signs_and_threshold() {
        for n in 2..=12 {
            assert_eq!(sign_hits(&modes(n, 0.)), vec![0]);
            for j in 1..=24 {
                let mut x = modes(n, j as f64 / 3.);
                x[n - 1] = x[n - 1].scale(-1.);
                let winners = sign_hits(&x);
                assert!(winners.len() <= 1);
                for mask in winners {
                    for i in 1..n {
                        assert_eq!(relative_bit(x[0], x[i]), mask & (1 << (i - 1)) != 0);
                    }
                }
            }
        }
        // At the boundary for two quadrature phases both choices tie.
        let x = [Amp(1., 0.), Amp(0., 1.)];
        assert!(sign_hits(&x).is_empty());
        assert_eq!(capture(&x), 1.);
    }
    #[test]
    fn distinct_windows_and_grid() {
        let fine = scan(3, 0.01, 25_000);
        assert!(fine.hits > fine.windows && fine.windows > 1);
        let coarse = scan(4, 1., 20_000);
        assert!(coarse.windows > 1 && coarse.peak < 4.);
        let x = modes(4, coarse.label as f64);
        assert_eq!(sign_hits(&x), vec![0]);
    }
    #[test]
    fn matched_span_and_reunion() {
        for n in [3usize, 4, 6, 8, 12, 16] {
            let regular = template(n, 1., true);
            let primes = modes(n, 1.);
            for i in [0, n - 1] {
                close((regular[i] - primes[i]).sq(), 0., 1e-23);
            }
            let gap = (f64::from(PRIMES[n - 1]).ln() - 2_f64.ln()) / (n - 1) as f64;
            close(capture(&template(n, 2. * PI / gap, true)), n as f64, 1e-11);
        }
    }
    #[test]
    fn resolution_and_grid_origin() {
        for n in [3usize, 6, 8, 12] {
            for family in FAMILIES {
                let count = adaptive(n, family, 10_000, 1);
                assert_eq!(count, adaptive(n, family, 10_000, 7));
                if matches!(family, Spacing::Regular | Spacing::PrimeLog) {
                    let coarse = scan_gates(
                        n,
                        1.,
                        10_000,
                        n as f64 * 0.5,
                        n as f64 * 0.75,
                        matches!(family, Spacing::Regular),
                    );
                    assert!(count >= coarse.windows);
                }
            }
        }
    }
    #[test]
    #[should_panic(expected = "unresolved interval")]
    fn ambiguous_threshold_is_reported() {
        let mut g = Gates {
            slopes: vec![0., 1.],
            span: 1.,
            armed: true,
            hits: 0,
        };
        let t = std::f64::consts::PI / 3.;
        g.interval(t, t, 0.75, 0.75, 0);
    }
    #[test]
    fn copy_then_undo() {
        for a in [Amp(1., 0.), Amp(-0.3, 0.4)] {
            for bit in [false, true] {
                let z = if bit { a.scale(-1.) } else { a };
                assert_eq!(a.sq(), z.sq());
                let observed = relative_bit(a, z);
                let mut memory = false;
                memory ^= observed;
                assert_eq!(memory, bit);
                memory ^= observed;
                assert!(!memory);
            }
        }
    }
}
