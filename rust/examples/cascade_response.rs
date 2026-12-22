//! One pulse, one readout in the normalized quadratic shell model.
//! Run with cargo run --locked --release --example cascade_response.
//! See docs/CASCADE_RESPONSE.md for the continuous and discrete hypotheses.

const MAX: usize = 16;

// Exact integer numerator in radix 2^32. Only the highest digit is signed.
// Through lag 2N, N <= 16, the scaled transition has absolute row sum
// <= 5 * 2^N (beta=0,-1; at most N+1 shells). Thus even intermediate
// numerators are below 2^610. Twenty digits leave headroom including sign.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
struct Wide([i64; 20]);

impl Wide {
    fn pow2(e: usize) -> Self {
        let mut x = Self::default();
        x.0[e / 32] = 1_i64 << (e % 32);
        x
    }

    fn add_scaled(&mut self, c: i64, x: Self) {
        const RADIX: i64 = 1_i64 << 32;
        let mut carry = 0;
        for (y, v) in self.0.iter_mut().zip(x.0) {
            let s = *y + c * v + carry;
            *y = s.rem_euclid(RADIX);
            carry = s.div_euclid(RADIX);
        }
        assert!(carry == 0 || carry == -1);
        self.0[19] += carry * RADIX;
        assert!(self.0[19].abs() < RADIX / 2);
    }

    fn modulo(self) -> i64 {
        self.0
            .iter()
            .rev()
            .fold(0, |s, &x| ((s << 32) + x).rem_euclid(PRIME))
    }
}

// Direct recurrence for 2^(N*k) times the impulse at lag k, b=2.
// Vary the shell count at fixed step 2^(-N). Omitted perturbations are zero.
fn exact(n: usize, count: usize, beta: i64) -> Vec<Wide> {
    assert!((1..=MAX).contains(&n) && (1..=n + 1).contains(&count));
    assert!(beta == 0 || beta == -1);
    let mut v = vec![Wide::default(); count];
    v[0] = Wide::pow2(0);
    let mut trace = vec![v[0]];
    for _ in 0..2 * n {
        let mut next = vec![Wide::default(); count];
        for j in 0..count {
            let s = 1_i64 << j;
            let diag = if j == 0 { beta - 1 } else { 2 * beta - 1 };
            next[j].add_scaled((1 << n) + s * diag, v[j]);
            if j > 0 {
                next[j].add_scaled(s * (2 - beta), v[j - 1]);
            }
            if j + 1 < count {
                next[j].add_scaled(-s * (1 + beta), v[j + 1]);
            }
        }
        v = next;
        trace.push(v[0]);
    }
    trace
}

// A full-rank reduction modulo a prime certifies full rational rank.
// A deficient reduction alone would only give a lower bound.
const PRIME: i64 = 1_000_000_007;
fn hankel_rank(v: &[Wide], n: usize) -> usize {
    let mut h: Vec<Vec<_>> = (0..n)
        .map(|i| (0..n).map(|j| v[i + j].modulo()).collect())
        .collect();
    let mut rank = 0;
    for j in 0..n {
        let Some(p) = (rank..n).find(|&i| h[i][j] != 0) else {
            continue;
        };
        h.swap(rank, p);
        let pivot = h[rank].clone();
        for row in h.iter_mut().skip(rank + 1) {
            let a = row[j];
            for k in j..n {
                row[k] = (row[k] * pivot[j] - a * pivot[k]).rem_euclid(PRIME);
            }
        }
        rank += 1;
    }
    rank
}

fn first_difference(n: usize) -> (usize, i32) {
    let x = exact(n, n + 1, 0);
    let y = exact(n, n, 0);
    let k = x.iter().zip(&y).position(|(a, b)| a != b).unwrap();
    let mut gap = if n.is_multiple_of(2) { x[k] } else { y[k] };
    gap.add_scaled(-1, if n.is_multiple_of(2) { y[k] } else { x[k] });
    let e = (0..=n * k)
        .find(|&e| Wide::pow2(e) == gap)
        .expect("dyadic magnitude");
    (k, e as i32 - (n * k) as i32)
}

// Direct nonlinear update with fixed boundary x_count=1.
// Compare finite, symmetric kicks with the exact first variation.
fn run(n: usize, beta: f64, r: f64) -> Vec<f64> {
    let mut x = vec![1.; n + 1];
    x[0] += r;
    let mut trace = vec![x[0]];
    for _ in 0..2 * n {
        let mut next = x.clone();
        for j in 0..=n {
            let a = x[j];
            let right = x.get(j + 1).copied().unwrap_or(1.);
            let input = if j == 0 {
                1.
            } else {
                (1. - beta) * x[j - 1].powi(2) + beta * x[j - 1] * a
            };
            let output = (1. - beta) * a * right + beta * right.powi(2);
            next[j] += 2f64.powi(j as i32 - n as i32) * (input - output);
        }
        x = next;
        trace.push(x[0]);
    }
    trace
}

// Clamp shell 1 to its unperturbed value for the second step only.
fn clamped(n: usize, r: f64) -> f64 {
    let t = 2f64.powi(-(n as i32));
    let x = run(n, -1., r)[1];
    x + t * (1. - (2. * x - 1.))
}

fn main() {
    println!("N  lag  abs_gap     rank_mod_p  control_rank_mod_p");
    for n in [1, 2, 3, 4, 6, 8, 10, 12, 16] {
        let (k, e) = first_difference(n);
        let rank = hankel_rank(&exact(n, n, 0), n);
        let control = hankel_rank(&exact(n, n, -1), n);
        println!("{n:2} {k:3}  2^{e:<8}  {rank:2}          {control}");
    }
    println!("N=4, beta=-1, lag 2. The finite kick retains nonlinear information.");
    for r in [0.1, 0.01, 0.001, 0.0001] {
        let slope = (run(4, -1., r)[2] - 1.) / r;
        let linear = (1. - 2. / 16f64).powi(2);
        let difference = run(4, -1., r)[2] - clamped(4, r);
        println!(
            "kick={r:.4}  quotient={slope:.10}  tangent={linear:.10}  link_gap={difference:.5e}"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn latency_and_attenuation() {
        for n in 1..=MAX {
            assert_eq!(first_difference(n), (2 * n, -((n * (n - 1)) as i32)));
        }
    }

    #[test]
    fn rank_and_matched_control() {
        for n in 1..=MAX {
            assert_eq!(hankel_rank(&exact(n, n, 0), n), n);
            assert_eq!(hankel_rank(&exact(n, n, -1), n), 1);
            assert_eq!(exact(n, n, -1), exact(n, 1, -1));
        }
    }

    #[test]
    fn finite_kicks_reveal_hidden_link() {
        for n in 1..=6 {
            let t = 2f64.powi(-(n as i32));
            for r in [-0.1, -0.025, 0.025, 0.1] {
                let d = 2. * t * r * (3. + 2. * r);
                let predicted = t * d * (d - 2. * (1. - 2. * t) * r);
                let gap = run(n, -1., r)[2] - clamped(n, r);
                assert!(gap.abs() > 1e-9 && (gap - predicted).abs() < 1e-14);
            }
        }
    }

    #[test]
    fn actual_kicks_match_derivatives() {
        for n in 2..=6 {
            for beta in [0, -1] {
                let r = 1e-5;
                let plus = run(n, beta as f64, r);
                let minus = run(n, beta as f64, -r);
                let baseline = run(n, beta as f64, 0.);
                for (k, w) in exact(n, n + 1, beta).iter().enumerate() {
                    assert_eq!(baseline[k], 1.);
                    let numerator =
                        w.0.iter()
                            .rev()
                            .fold(0., |s, &x| s * 4294967296. + x as f64);
                    let predicted = numerator * 2f64.powi(-((n * k) as i32));
                    assert!(((plus[k] - minus[k]) / (2. * r) - predicted).abs() < 1e-7);
                }
            }
        }
    }
}
