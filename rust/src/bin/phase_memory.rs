//! Independent angular search for the relative-phase memory.
//! Floating point diagnostics only. Run with --release for the grid search.
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::f64::consts::TAU;

fn energy(q: f64, a: f64, c: f64) -> f64 {
    (1.0 + q) * (4.0 - 2.0 * a.cos() - 2.0 * c.cos()) + 2.0 + 2.0 * (a - c).cos()
}

fn critical(q: f64) -> f64 {
    assert!(q > 0.0 && q < 1.0);
    if 3.0 * q <= 1.0 {
        return f64::INFINITY;
    }
    let a = (3.0 * q - 1.0) / (1.0 + q);
    (1.0 + q) * (1.0 - q) * (1.0 - a * a).sqrt() / (2.0 * q * (2.0 - q) * a)
}

// Scan the entire torus first. Refine the best grid point in both angles,
// without assuming that the driven minimizer has opposite phases.
fn optimum(q: f64, g: f64, sign: f64) -> (f64, f64, f64) {
    let cost = |a: f64, c: f64| energy(q, a, c) - 4.0 * g * q * sign * a.sin();
    let mut best = (f64::INFINITY, 0.0, 0.0);
    let mut step = TAU / 128.0;
    for i in 0..128 {
        for j in 0..128 {
            let (a, c) = (step * i as f64, step * j as f64);
            if cost(a, c) < best.0 {
                best = (cost(a, c), a, c);
            }
        }
    }
    for _ in 0..28 {
        step *= 0.5;
        for _ in 0..32 {
            let (_, a, c) = best;
            for i in -1..=1 {
                for j in -1..=1 {
                    let (x, y) = (a + step * i as f64, c + step * j as f64);
                    if cost(x, y) < best.0 {
                        best = (cost(x, y), x, y);
                    }
                }
            }
            if a == best.1 && c == best.2 {
                break;
            }
        }
    }
    (energy(q, best.1, best.2), best.1, best.2)
}

fn observed(q: f64) -> f64 {
    let (mut low, mut high) = (0.0, 1.0);
    for _ in 0..24 {
        if optimum(q, high, 1.0).0 > 4.0 {
            break;
        }
        high *= 2.0;
    }
    assert!(optimum(q, high, 1.0).0 > 4.0);
    for _ in 0..36 {
        let mid = (low + high) / 2.0;
        if optimum(q, mid, 1.0).0 < 4.0 {
            low = mid;
        } else {
            high = mid;
        }
    }
    (low + high) / 2.0
}

// Minimize the maximum energy encountered, with periodic independent
// phases and a free bank fraction between 0 and cap. The starting
// and ending wells at q=0 are exactly on grids divisible by six.
fn grid(n: usize, layers: usize, cap: f64, bank: f64) -> f64 {
    assert!(n >= 6 && n % 6 == 0 && layers > 0 && (0.0..=1.0).contains(&cap));
    let plane = n * n;
    let mut best = vec![f64::INFINITY; plane * (layers + 1)];
    let mut frontier = BinaryHeap::new();
    let start = (n / 6) * n + 5 * n / 6;
    let end = (5 * n / 6) * n + n / 6;
    best[start] = 0.0;
    frontier.push(Reverse((0u64, start)));
    let cos: Vec<f64> = (0..n).map(|i| (TAU * i as f64 / n as f64).cos()).collect();
    while let Some(Reverse((bits, u))) = frontier.pop() {
        let height = f64::from_bits(bits);
        if height > best[u] {
            continue;
        }
        if u == end {
            return height;
        }
        let (i, j, k) = ((u / n) % n, u % n, u / plane);
        let mut visit = |a: usize, c: usize, l: usize| {
            let v = l * plane + a * n + c;
            if best[v] <= height {
                return;
            }
            let q = cap * l as f64 / layers as f64;
            let e =
                (1.0 + q) * (4.0 - 2.0 * cos[a] - 2.0 * cos[c]) + 2.0 + 2.0 * cos[(n + a - c) % n];
            let next = height.max(e - 3.0 - bank * q);
            if next < best[v] {
                best[v] = next;
                // Nonnegative finite costs have unsigned bits in numeric order.
                frontier.push(Reverse((next.to_bits(), v)));
            }
        };
        visit((i + 1) % n, j, k);
        visit((i + n - 1) % n, j, k);
        visit(i, (j + 1) % n, k);
        visit(i, (j + n - 1) % n, k);
        if k < layers {
            visit(i, j, k + 1);
        }
        if k > 0 {
            visit(i, j, k - 1);
        }
    }
    unreachable!()
}

fn predicted(cap: f64, bank: f64) -> f64 {
    (1.0 - bank / 2.0).max(0.0).powi(2).max(1.0 - bank * cap)
}

fn fraction(s: f64) -> f64 {
    let (mut im, mut re) = (0.0, 0.0);
    for p in [2.0_f64, 3.0, 5.0, 7.0] {
        let (x, y) = (s * p.ln()).sin_cos();
        im += x;
        re += y;
    }
    (im * im + re * re) / 16.0
}

// Sample a later near-reunion on both sides of its local maximum.
// The step is a search resolution. Each label gets its own static preparation.
fn later_encounter() -> [f64; 3] {
    const STEP: f64 = 0.01;
    let label = |i: usize| 100.0 + i as f64 * STEP;
    for i in 100..2_000_000 {
        let s = label(i);
        let q = fraction(s);
        if q > 0.98 && q > fraction(label(i - 1)) && q >= fraction(label(i + 1)) {
            return [label(i - 75), s, label(i + 75)];
        }
    }
    panic!("No near-reunion in the scan range");
}

fn main() {
    println!("q,critical_gain,angular_search");
    for q in [0.35, 0.4, 0.5, 0.75, 0.9, 0.95, 0.99, 0.999] {
        println!("{q},{:.9},{:.9}", critical(q), observed(q));
    }
    println!("cap,bank,predicted,grid72,grid144");
    for (cap, bank) in [
        (0.5, 0.0),
        (0.5, 1.0),
        (0.75, 1.0),
        (0.9, 1.5),
        (0.5, 2.0),
        (0.75, 3.0),
    ] {
        println!(
            "{cap},{bank},{:.8},{:.8},{:.8}",
            predicted(cap, bank),
            grid(72, 32, cap, bank),
            grid(144, 64, cap, bank)
        );
    }
    println!("bank_label,q,gain,undriven_energy,read_correct");
    for s in later_encounter() {
        let q = fraction(s);
        let (e, a, _) = optimum(q, 0.02, 1.0);
        println!("{s},{q:.9},0.02,{e:.9},{}", a.sin() > 0.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selection_and_release_for_both_signs() {
        for q in [0.35, 0.5, 0.8, 0.9, 0.99, 0.999] {
            for factor in [0.9, 1.1] {
                for sign in [-1.0, 1.0] {
                    let (e, a, _) = optimum(q, factor * critical(q), sign);
                    assert!(a.sin() * sign > 0.0);
                    assert_eq!(e < 4.0, factor < 1.0, "q={q} factor={factor} E={e}");
                }
            }
        }
    }

    #[test]
    fn no_finite_cutoff_below_one_third() {
        for q in [0.1, 0.3, 1.0 / 3.0] {
            assert!(critical(q).is_infinite());
            for g in [0.1, 1.0, 10.0, 50.0] {
                assert!(optimum(q, g, 1.0).0 < 4.0);
            }
        }
    }

    #[test]
    fn grid_matches_joint_barrier() {
        for (cap, bank) in [(0.5, 1.0), (0.75, 1.0), (0.9, 1.5), (0.5, 2.0)] {
            let h = grid(72, 32, cap, bank);
            assert!((h - predicted(cap, bank)).abs() < 0.015, "{cap} {bank} {h}");
        }
    }

    #[test]
    fn same_bank_same_gain_different_protection() {
        let [left, peak, right] = later_encounter();
        let a = fraction(left);
        let b = fraction(peak);
        let c = fraction(right);
        assert!(c < b && b > 0.98);
        assert!(optimum(c, 0.02, 1.0).0 < 4.0);
        assert!(a < b && b < 1.0);
        assert!(optimum(a, 0.02, 1.0).0 < 4.0);
        assert!(optimum(b, 0.02, 1.0).0 > 4.0);
    }
}
