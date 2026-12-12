//! Sample a single three-component Euler shear, with prime and rational delays.
//! All printed counts concern a finite run. See docs/EULER_PROBE.md.
use std::f64::consts::{PI, TAU};

const PRIMES: [u32; 11] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31];
const TURNS: usize = 100_000;

#[derive(Clone, Copy)]
struct Tap {
    lag: f64,
    rate: f64,
}

impl Tap {
    fn new(rate: f64) -> Self {
        assert!(0.0 < rate && rate < 1.0);
        Self {
            lag: PI - rate.asin(),
            rate,
        }
    }

    // At s = 2πk, vertical velocity at (-lag,lag*sin(lag),0).
    // Reduce the phase in turns first to avoid evaluating sin(s+lag)
    // at a large argument and multiplying its rounding error by s.
    fn snapshot(self, k: usize) -> f64 {
        (TAU * (k as f64 * self.rate).fract() + self.lag * self.rate).sin()
    }

    // Physical timing displacement from the ideal turn, reduced analytically.
    fn shifted(self, k: usize, delta: f64) -> f64 {
        let d = self.lag + delta;
        ((TAU * k as f64 + d) * d.sin()).sin()
    }
}

fn taps(n: usize, prime: bool) -> Vec<Tap> {
    (0..n)
        .map(|i| {
            let rate = if prime {
                f64::from(PRIMES[i]).ln() / f64::from(PRIMES[n]).ln()
            } else {
                (i + 1) as f64 / (n + 1) as f64
            };
            Tap::new(rate)
        })
        .collect()
}

#[derive(Debug)]
struct Counts {
    signs: usize,
    margin: usize,
    first_full: Option<usize>,
}

fn scan(taps: &[Tap], turns: usize) -> Counts {
    let size = 1 << taps.len();
    let mut seen = vec![false; size];
    let mut robust = vec![false; size];
    let mut signs = 0;
    let mut first_full = None;
    for k in 0..turns {
        let mut word = 0;
        let mut margin = true;
        for tap in taps {
            let x = tap.snapshot(k);
            word = (word << 1) | usize::from(x > 0.);
            margin &= x.abs() >= 0.5;
        }
        robust[word] |= margin;
        if !seen[word] {
            seen[word] = true;
            signs += 1;
            if signs == size {
                first_full = Some(k);
            }
        }
    }
    Counts {
        signs,
        margin: robust.iter().filter(|&&x| x).count(),
        first_full,
    }
}

fn rms_shift(taps: &[Tap], start: usize, delta: f64) -> f64 {
    let mut sum = 0.;
    for k in start..start + 1000 {
        for tap in taps {
            sum += (tap.shifted(k, delta) - tap.snapshot(k)).powi(2);
        }
    }
    (sum / (1000 * taps.len()) as f64).sqrt()
}

// A vector figure of the same signal and the two delay protocols.
fn figure() {
    println!(
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="476" viewBox="0 0 1080 476" role="img" aria-labelledby="title desc">
<title id="title">One Euler probe, two delay protocols</title>
<desc id="desc">The trace oscillates faster at later turns. Two delays chosen from log prime ratios give points across a square. Two rational rates give three repeating points.</desc>
<rect width="1080" height="476" fill="#f8faf9"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#172e43">
<text x="30" y="39" font-weight="bold" font-size="25">One Euler probe, two delay protocols</text>
<text x="30" y="68" font-size="16">Each dot pairs two readings from one turn of the same signal. Both plots use turns 0 to 767.</text>"##
    );
    let pair = taps(2, true);
    for (k, y) in [(0, 176.), (24, 350.)] {
        println!(
            r##"<text x="30" y="{}" font-size="17" font-weight="bold">Turn {k}</text>
        <rect x="30" y="{}" width="365" height="120" fill="white" stroke="#ccd7dc"/>
        <path d="M30,{y}h365" stroke="#dde4e7"/>"##,
            y - 72.,
            y - 60.
        );
        let mut path = String::new();
        for j in 0..=850 {
            let u = j as f64 / 850.;
            let d = PI * (1. + u) / 2.;
            let v = ((TAU * k as f64 + d) * d.sin()).sin();
            path.push_str(&format!("{:.2},{:.2} ", 30. + 365. * u, y - 55. * v));
        }
        println!(
            r##"<polyline points="{path}" fill="none" stroke="#1e5279" stroke-width="1.7"/>"##
        );
        for tap in &pair {
            let x = 30. + 365. * (tap.lag * 2. / PI - 1.);
            let v = tap.snapshot(k);
            println!(
                r##"<path d="M{x},{}v120" stroke="#078374" stroke-dasharray="3 4"/>
            <circle cx="{x}" cy="{}" r="4.6" fill="#078374"/>"##,
                y - 60.,
                y - 55. * v
            );
        }
    }
    for (x, prime, label, color, caption) in [
        (
            586.,
            true,
            "Prime ratios",
            "#078374",
            "log 2 / log 5 and log 3 / log 5",
        ),
        (902., false, "Rational ratios", "#b34c22", "1/3 and 2/3"),
    ] {
        println!(
            r##"<text text-anchor="middle" x="{x}" y="114" font-size="18" font-weight="bold" fill="{color}">{label}</text>
        <text text-anchor="middle" x="{x}" y="137" font-size="15">{caption}</text>
        <rect x="{}" y="154" width="272" height="272" fill="white" stroke="#ccd7dc"/>
        <path d="M{},290h272 M{x},154v272" stroke="#dde4e7"/>"##,
            x - 136.,
            x - 136.
        );
        let t = taps(2, prime);
        let r = if prime { 2.1 } else { 6.0 };
        for k in 0..768 {
            println!(
                r##"<circle cx="{:.2}" cy="{:.2}" r="{r}" fill="{color}" opacity="0.72"/>"##,
                x + 130. * t[0].snapshot(k),
                290. - 130. * t[1].snapshot(k)
            );
        }
    }
    println!(
        r##"<g font-size="15">
    <text x="30" y="448">Green marks show the two prime delays.</text>
    <text x="450" y="453">Both axes show velocity from −1 to 1. The rational pair repeats every third turn.</text>
    </g></g></svg>"##
    );
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--svg") {
        figure();
        return;
    }
    println!("First {TURNS} turns, starting at k=0");
    println!("n possible prime_signs prime_margin first_full_k rational_signs");
    for n in [2, 4, 6, 8, 10] {
        let prime = scan(&taps(n, true), TURNS);
        let control = scan(&taps(n, false), TURNS);
        let first = prime
            .first_full
            .map_or_else(|| "-".into(), |k| k.to_string());
        println!(
            "{n} {} {} {} {first} {}",
            1 << n,
            prime.signs,
            prime.margin,
            control.signs
        );
    }
    let ts = taps(8, true);
    println!("8 prime taps, 1000 consecutive turns per row");
    println!("start_k rms_delta_0 rms_delta_1e-6");
    for start in [0, 10_000, 100_000, 1_000_000] {
        println!(
            "{start} {:.9} {:.9}",
            rms_shift(&ts, start, 0.),
            rms_shift(&ts, start, 1e-6)
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compare_direct_field_and_later_probe() {
        for tap in taps(10, true) {
            let d = tap.lag;
            assert!((PI / 2.0..PI).contains(&d));
            for k in 0..128 {
                let s = TAU * k as f64;
                let field = (d * d.sin() - s * (-d - s).sin()).sin();
                let probe = ((s + d) * (s + d).sin()).sin();
                assert!((field - tap.snapshot(k)).abs() < 1e-9);
                assert!((probe - tap.snapshot(k)).abs() < 1e-9);
            }
        }
    }

    #[test]
    fn locked_delays_repeat() {
        for n in 1..=10 {
            let ts = taps(n, false);
            for t in &ts {
                for k in 0..100 {
                    assert!((t.snapshot(k) - t.snapshot(k + n + 1)).abs() < 1e-10);
                }
            }
            assert!(scan(&ts, 1000).signs <= n + 1);
        }
    }

    #[test]
    fn four_taps_reach_every_orthant_with_margin() {
        let c = scan(&taps(4, true), 10_000);
        assert_eq!((c.signs, c.margin), (16, 16));
    }

    #[test]
    fn late_phase_sensitivity_exceeds_numerical_error() {
        let ts = taps(8, true);
        assert!(rms_shift(&ts, 1_000_000, 0.) < 1e-7);
        assert!(rms_shift(&ts, 1_000_000, 1e-6) > 0.1);
    }
}
