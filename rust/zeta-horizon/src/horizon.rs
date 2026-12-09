//! Exhaustive exact verification of finite zeta record horizons `H(q)`
//! for reciprocal sextics `P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3`.

use crate::bigint::BigInt;

/// Reason an off-circle reciprocal sextic first fails the finite record conditions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FailureKind {
    /// Failed the Hasse-Weil trace bound `S_j^2 <= 36 q^j`.
    TraceBound,
    /// Failed the closed-point count condition `B_j in Z_{>= 0}`.
    ClosedPointCount,
}

/// Summary of an exhaustive finite-box horizon search for a given `q`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HorizonReport {
    /// Finite-field size parameter `q`.
    pub q: i64,
    /// Total integer triples `(a, b, c)` in the `j <= 3` trace-bound box.
    pub box_count: usize,
    /// Triples in the box whose sextic has all 6 complex roots on `|u| = sqrt(q)`.
    pub on_circle_count: usize,
    /// Triples in the box with at least one root off `|u| = sqrt(q)`.
    pub off_circle_count: usize,
    /// Exact horizon `H(q)` requiring both `S_j^2 <= 36 q^j` and `B_j in Z_{>= 0}`.
    pub horizon_full: usize,
    /// Exact horizon `H_trace(q)` requiring only `S_j^2 <= 36 q^j`.
    pub horizon_trace_only: usize,
    /// All off-circle triples surviving through degree `H(q) - 1` under the full condition.
    pub extremal_full: Vec<(i64, i64, i64, FailureKind)>,
    /// All off-circle triples surviving through degree `H_trace(q) - 1` under trace bounds only.
    pub extremal_trace_only: Vec<(i64, i64, i64)>,
}

/// Exact integer square root `floor(sqrt(n))` for `n >= 0`.
pub fn isqrt(n: i128) -> i128 {
    if n <= 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as i128;
    while (x + 1).saturating_mul(x + 1) <= n {
        x += 1;
    }
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    x
}

/// Exact algebraic critical-circle test for
/// `P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3` (`q > 0`).
///
/// Equivalent to all 3 roots of `Q(x) = x^3 + a x^2 + (b - 3q) x + (c - 2qa)`
/// being real and lying in `[-2 sqrt(q), 2 sqrt(q)]`:
/// 1. `disc(Q) >= 0`
/// 2. `a^2 <= 36 q` (`Q''(2 sqrt(q)) >= 0` and `Q''(-2 sqrt(q)) <= 0`)
/// 3. `9q + b >= 0` and `(9q + b)^2 >= 16 q a^2` (`Q'(+-2 sqrt(q)) >= 0`)
/// 4. `q + b >= 0` and `4q (q + b)^2 >= (2qa + c)^2` (`Q(2 sqrt(q)) >= 0` and `Q(-2 sqrt(q)) <= 0`)
pub fn on_circle_test(q: i64, a: i64, b: i64, c: i64) -> bool {
    if q <= 0 {
        return false;
    }
    let q = BigInt::from_i64(q);
    let a = BigInt::from_i64(a);
    let b = BigInt::from_i64(b);
    let c = BigInt::from_i64(c);

    let p = &b - &(&BigInt::from_i64(3) * &q);
    let r = &c - &(&(&BigInt::from_i64(2) * &q) * &a);

    let a2 = a.square();
    let a3 = &a2 * &a;
    let p2 = p.square();
    let p3 = &p2 * &p;
    let r2 = r.square();

    let disc = &BigInt::from_i64(18) * &(&(&a * &p) * &r)
        - &BigInt::from_i64(4) * &(&a3 * &r)
        + &a2 * &p2
        - &BigInt::from_i64(4) * &p3
        - &BigInt::from_i64(27) * &r2;
    if disc.is_negative() {
        return false;
    }

    if a2 > &BigInt::from_i64(36) * &q {
        return false;
    }

    let nine_q_b = &(&BigInt::from_i64(9) * &q) + &b;
    if nine_q_b.is_negative() || nine_q_b.square() < &(&BigInt::from_i64(16) * &q) * &a2 {
        return false;
    }

    let q_b = &q + &b;
    let two_qa_c = &(&(&BigInt::from_i64(2) * &q) * &a) + &c;
    if q_b.is_negative() || &(&BigInt::from_i64(4) * &q) * &q_b.square() < two_qa_c.square() {
        return false;
    }

    true
}

/// Exact Mobius function table `mu[0..=max_j]` with `mu[0] = 0, mu[1] = 1`.
pub fn mobius_table(max_j: usize) -> Vec<i32> {
    let mut mu = vec![0i32; max_j + 1];
    if max_j >= 1 {
        mu[1] = 1;
        for i in 1..=max_j {
            let m = mu[i];
            if m != 0 {
                let mut mult = 2 * i;
                while mult <= max_j {
                    mu[mult] -= m;
                    mult += i;
                }
            }
        }
    }
    mu
}

/// Compute exact power sums `S[0..=max_j]` of the 6 roots of
/// `P(u) = u^6 + a u^5 + b u^4 + c u^3 + q b u^2 + q^2 a u + q^3`
/// using Newton's identities.
pub fn power_sums(q: i64, a: i64, b: i64, c: i64, max_j: usize) -> Vec<BigInt> {
    let coeffs = [
        BigInt::one(),
        BigInt::from_i64(a),
        BigInt::from_i64(b),
        BigInt::from_i64(c),
        BigInt::from_i128(i128::from(q) * i128::from(b)),
        BigInt::from_i128(i128::from(q) * i128::from(q) * i128::from(a)),
        BigInt::from_i128(i128::from(q) * i128::from(q) * i128::from(q)),
    ];
    let mut s = Vec::with_capacity(max_j + 1);
    s.push(BigInt::from_i64(6));
    for j in 1..=max_j {
        let mut acc = BigInt::zero();
        let lim = j.min(6);
        for k in 1..=lim {
            if k < j {
                acc = &acc - &(&coeffs[k] * &s[j - k]);
            } else {
                acc = &acc - &(&BigInt::from_u64(k as u64) * &coeffs[k]);
            }
        }
        s.push(acc);
    }
    s
}

/// Compute the numerator `j * B_j = sum_{m | j} mu(j / m) * (q^m + 1 - S_m)`.
pub fn closed_point_num(q: i64, s: &[BigInt], mu: &[i32], j: usize) -> BigInt {
    let q_big = BigInt::from_i64(q);
    let one = BigInt::one();
    let mut acc = BigInt::zero();
    for m in 1..=j {
        if j.rem_euclid(m) == 0 {
            let coeff = mu[j / m];
            if coeff != 0 {
                let n_m = &(&q_big.pow_u32(m as u32) + &one) - &s[m];
                if coeff > 0 {
                    acc = &acc + &n_m;
                } else {
                    acc = &acc - &n_m;
                }
            }
        }
    }
    acc
}

/// Check whether `B_j` is a nonnegative integer (i.e. `j * B_j >= 0` and `j | (j * B_j)`).
pub fn valid_closed_point_count(q: i64, s: &[BigInt], mu: &[i32], j: usize) -> bool {
    if j == 0 {
        return false;
    }
    let num = closed_point_num(q, s, mu, j);
    if num.is_negative() {
        return false;
    }
    matches!(num.div_rem_u64(j as u64), Some((_, 0)))
}

/// Find the first degree `1 <= j <= max_j` at which `(a, b, c)` fails either
/// `S_j^2 <= 36 q^j` or `B_j in Z_{>= 0}`.
pub fn first_failure_full(
    q: i64,
    a: i64,
    b: i64,
    c: i64,
    max_j: usize,
    mu: &[i32],
) -> Option<(usize, FailureKind)> {
    let s = power_sums(q, a, b, c, max_j);
    let q_big = BigInt::from_i64(q);
    let c36 = BigInt::from_i64(36);
    let mut q_pow = BigInt::one();
    for j in 1..=max_j {
        q_pow = &q_pow * &q_big;
        let bound = &c36 * &q_pow;
        if s[j].square() > bound {
            return Some((j, FailureKind::TraceBound));
        }
        if !valid_closed_point_count(q, &s, mu, j) {
            return Some((j, FailureKind::ClosedPointCount));
        }
    }
    None
}

/// Find the first degree `1 <= j <= max_j` at which `(a, b, c)` fails `S_j^2 <= 36 q^j`.
pub fn first_failure_trace_only(
    q: i64,
    a: i64,
    b: i64,
    c: i64,
    max_j: usize,
) -> Option<usize> {
    let coeffs = [
        BigInt::one(),
        BigInt::from_i64(a),
        BigInt::from_i64(b),
        BigInt::from_i64(c),
        BigInt::from_i128(i128::from(q) * i128::from(b)),
        BigInt::from_i128(i128::from(q) * i128::from(q) * i128::from(a)),
        BigInt::from_i128(i128::from(q) * i128::from(q) * i128::from(q)),
    ];
    let q_big = BigInt::from_i64(q);
    let c36 = BigInt::from_i64(36);
    let mut s = Vec::with_capacity(max_j + 1);
    s.push(BigInt::from_i64(6));
    let mut q_pow = BigInt::one();
    for j in 1..=max_j {
        let mut acc = BigInt::zero();
        let lim = j.min(6);
        for k in 1..=lim {
            if k < j {
                acc = &acc - &(&coeffs[k] * &s[j - k]);
            } else {
                acc = &acc - &(&BigInt::from_u64(k as u64) * &coeffs[k]);
            }
        }
        q_pow = &q_pow * &q_big;
        if acc.square() > &c36 * &q_pow {
            return Some(j);
        }
        s.push(acc);
    }
    None
}

/// Exact integer ceiling division `ceil(num / den)` for `den > 0`.
fn div_ceil(num: i128, den: i128) -> i128 {
    let q = num.div_euclid(den);
    let r = num.rem_euclid(den);
    if r == 0 { q } else { q + 1 }
}

/// Exact integer floor division `floor(num / den)` for `den > 0`.
fn div_floor(num: i128, den: i128) -> i128 {
    num.div_euclid(den)
}

/// Exhaustively enumerate the exact `j <= 3` trace-bound box for `q > 0`
/// and certify both `H(q)` and `H_trace(q)`.
pub fn exhaustive_horizon_search(q: i64, max_j: usize) -> Result<HorizonReport, String> {
    if q <= 0 {
        return Err("q must be positive".to_string());
    }
    let mu = mobius_table(max_j);
    let q128 = i128::from(q);
    let max_a = isqrt(36 * q128) as i64;
    let lim3 = isqrt(36 * q128 * q128 * q128);

    let mut box_count = 0usize;
    let mut on_circle_count = 0usize;
    let mut off_circle_count = 0usize;
    let mut horizon_full = 0usize;
    let mut horizon_trace_only = 0usize;
    let mut extremal_full = Vec::new();
    let mut extremal_trace_only = Vec::new();

    for a in -max_a..=max_a {
        let a128 = i128::from(a);
        let b_min = div_ceil(a128 * a128 - 6 * q128, 2) as i64;
        let b_max = div_floor(a128 * a128 + 6 * q128, 2) as i64;
        for b in b_min..=b_max {
            let b128 = i128::from(b);
            let base = 3 * a128 * b128 - a128 * a128 * a128;
            let c_min = div_ceil(base - lim3, 3) as i64;
            let c_max = div_floor(base + lim3, 3) as i64;
            for c in c_min..=c_max {
                box_count += 1;
                if on_circle_test(q, a, b, c) {
                    on_circle_count += 1;
                    continue;
                }
                off_circle_count += 1;

                let fail_t = first_failure_trace_only(q, a, b, c, max_j).ok_or_else(|| {
                    format!("off-circle triple ({a}, {b}, {c}) survived trace bound to max_j={max_j}")
                })?;
                if fail_t > horizon_trace_only {
                    horizon_trace_only = fail_t;
                    extremal_trace_only.clear();
                    extremal_trace_only.push((a, b, c));
                } else if fail_t == horizon_trace_only {
                    extremal_trace_only.push((a, b, c));
                }

                // Only need the full B_j check up to fail_t (since trace bound fails at fail_t).
                let (fail_f, kind) = first_failure_full(q, a, b, c, fail_t, &mu).ok_or_else(|| {
                    format!("off-circle triple ({a}, {b}, {c}) unexpectedly passed up to {fail_t}")
                })?;
                if fail_f > horizon_full {
                    horizon_full = fail_f;
                    extremal_full.clear();
                    extremal_full.push((a, b, c, kind));
                } else if fail_f == horizon_full {
                    extremal_full.push((a, b, c, kind));
                }
            }
        }
    }

    Ok(HorizonReport {
        q,
        box_count,
        on_circle_count,
        off_circle_count,
        horizon_full,
        horizon_trace_only,
        extremal_full,
        extremal_trace_only,
    })
}
