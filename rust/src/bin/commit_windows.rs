//! Deterministic numerical checks of CommitClock and CommitUpdate.
//! Each sample is a fresh preparation. No simulated dynamics or read/write policy.
use std::f64::consts::{PI, TAU};
const G: f64 = 1.0 / 16.0;
const DELTA: f64 = 1.0 / 16.0;
const ANGLES: usize = 4096;
const LEVELS: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Verdict {
    Ready,
    Uncertain,
    Blocked,
}

// At fixed first angle a, all available undriven energies form an interval
// with lower endpoint E0 and upper endpoint >= 4. Minimize over the
// second angle analytically. The lowest energy of a bad preparation
// comes from either the wrong sign or insufficient release headroom.
fn margin(q: f64, angles: &[(f64, f64)]) -> f64 {
    let u = 1.0 + q;
    let mut best = f64::INFINITY;
    let mut bad = f64::INFINITY;
    for &(s, c) in angles {
        let radius = (1.0 + u * u - 2.0 * u * c).max(0.0).sqrt();
        let e0 = 4.0 - (1.0 - q).powi(2) + (radius - 1.0).powi(2);
        let tilt = 4.0 * G * q * s;
        best = best.min(e0 - tilt);
        bad = bad.min(e0 + tilt).min(e0.max(4.0 - DELTA) - tilt);
    }
    bad - best - DELTA
}

fn table() -> Vec<Verdict> {
    let angles: Vec<_> = (0..=ANGLES)
        .map(|i| (PI * i as f64 / ANGLES as f64).sin_cos())
        .collect();
    // Each angle minimum is overestimated by <= 6.25 * half an angle cell.
    // Each of the two minima varies by <= 8.25 * half a power cell.
    // This padding accounts for discretization. Arithmetic is floating point.
    let pad = (6.0 + 4.0 * G) * PI / (2 * ANGLES) as f64 + (8.0 + 4.0 * G) / LEVELS as f64 + 1e-10;
    (0..=LEVELS)
        .map(|i| {
            let gap = margin(i as f64 / LEVELS as f64, &angles);
            if gap > pad {
                Verdict::Ready
            } else if gap < -pad {
                Verdict::Blocked
            } else {
                Verdict::Uncertain
            }
        })
        .collect()
}

fn classify(lookup: &[Verdict], q: f64) -> Verdict {
    assert!(q.is_finite() && (-1e-10..=1.0 + 1e-10).contains(&q));
    lookup[(q.clamp(0.0, 1.0) * LEVELS as f64).round() as usize]
}

fn modes(n: usize) -> Vec<(f64, f64)> {
    let mut primes = Vec::new();
    for p in 2.. {
        if primes.iter().all(|k| p % k != 0) {
            primes.push(p);
        }
        if primes.len() == n {
            break;
        }
    }
    primes
        .iter()
        .enumerate()
        .map(|(i, &p)| {
            let phase = TAU * ((i as f64 * 2.0_f64.sqrt()).fract());
            (phase, (p as f64).ln())
        })
        .collect()
}

fn power(bank: &[(f64, f64)], s: f64) -> f64 {
    let (mut re, mut im) = (0.0, 0.0);
    for &(x, w) in bank {
        let (y, z) = (x + w * s).sin_cos();
        re += z;
        im += y;
    }
    (re * re + im * im) / (bank.len() as f64).powi(2)
}

// One full turn of the 2 oscillator. A transition is counted only
// when both endpoints have a verdict outside the guard band.
fn transitions(lookup: &[Verdict]) -> [usize; 4] {
    let mut bank = modes(2);
    for m in &mut bank {
        m.0 = 0.0;
    }
    let classify_at = |k: usize| match classify(lookup, power(&bank, k as f64 * TAU / bank[0].1)) {
        Verdict::Ready => Some(1usize),
        Verdict::Blocked => Some(0usize),
        Verdict::Uncertain => None,
    };
    let mut freq = [0; 4];
    let mut prev = classify_at(0);
    for k in 1..=8192 {
        let now = classify_at(k);
        if let (Some(i), Some(j)) = (prev, now) {
            freq[2 * i + j] += 1;
        }
        prev = now;
    }
    freq
}

fn main() {
    let lookup = table();
    println!(
        "prime-2 section, pair counts [00,01,10,11] = {:?}",
        transitions(&lookup)
    );
    println!("modes,inside_proved_band,ready_estimate,uncertain,blocked_estimate");
    const SAMPLES: usize = 131072;
    for n in [2, 4, 8, 16, 32, 64] {
        let bank = modes(n);
        let (mut band, mut yes, mut maybe) = (0, 0, 0);
        for i in 0..SAMPLES {
            let q = power(&bank, i as f64 / 32.0);
            if (15.0 / 32.0..=17.0 / 32.0).contains(&q) {
                band += 1;
            }
            match classify(&lookup, q) {
                Verdict::Ready => yes += 1,
                Verdict::Uncertain => maybe += 1,
                Verdict::Blocked => {}
            }
        }
        println!("{n},{band},{yes},{maybe},{}", SAMPLES - yes - maybe);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::OnceLock;
    fn shared() -> &'static [Verdict] {
        static CACHE: OnceLock<Vec<Verdict>> = OnceLock::new();
        CACHE.get_or_init(table)
    }

    #[test]
    fn analytic_windows() {
        for (i, v) in shared().iter().enumerate() {
            let q = i as f64 / LEVELS as f64;
            if (15.0 / 32.0..=17.0 / 32.0).contains(&q) {
                assert_eq!(*v, Verdict::Ready);
            }
            if q <= 0.125 || q >= 0.75 {
                assert_ne!(*v, Verdict::Ready);
            }
        }
    }

    #[test]
    fn reversible_and_independent_of_common_phase() {
        let bank = modes(13);
        let reflected: Vec<_> = bank.iter().map(|&(x, w)| (-x, w)).collect();
        let shifted: Vec<_> = bank.iter().map(|&(x, w)| (x + 1.23, w)).collect();
        for i in 0..1000 {
            let t = i as f64 / 16.0;
            assert!((power(&bank, t) - power(&reflected, -t)).abs() < 1e-13);
            assert!((power(&bank, t) - power(&shifted, t)).abs() < 1e-13);
        }
    }

    #[test]
    fn ambiguous_predecessors() {
        let [a, b, c, d] = transitions(shared());
        assert!(a.min(c) > 0 || b.min(d) > 0);
        for bit in [false, true] {
            assert!(!((false ^ bit) ^ bit));
            assert_ne!(false ^ bit, true ^ bit);
        }
    }

    #[test]
    fn repeated_modes_are_a_control() {
        let common = vec![(0.0, 2.0_f64.ln()); 64];
        for i in 0..256 {
            let q = power(&common, i as f64);
            assert!((q - 1.0).abs() < 1e-12);
            assert_eq!(classify(shared(), q), Verdict::Blocked);
        }
    }

    #[test]
    fn finite_resolution_about_a_crossing() {
        let mut bank = modes(2);
        for m in &mut bank {
            m.0 = 0.0;
        }
        let center = (PI / 2.0) / (bank[1].1 - bank[0].1);
        let w = 1.0 / (64.0 * bank[1].1);
        for i in -50..=50 {
            let q = power(&bank, center + w * (i as f64 / 50.0));
            assert!((15.0 / 32.0..=17.0 / 32.0).contains(&q));
            assert_eq!(classify(shared(), q), Verdict::Ready);
        }
    }
}
