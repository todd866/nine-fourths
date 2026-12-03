//! Proposition 13 parts (b) and (c): Zeitlin's torus symbol a^2 + b^2 at side floor(N/2).
//!
//! Covers:
//! 1. Kernel closed forms (even and odd N) vs definition for N = 3..=40 in prime fields.
//! 2. Cyclic interval S_b and integer representatives 0 < i - j < N for even N <= 40.
//! 3. Factorisation identity with Ryser permanent for even N <= 20, m = N/2, and
//!    Borchardt's identity on random points for sizes 1..=6.
//! 4. Characteristic-2 field GF(2^k) verification for odd N in
//!    {3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 31, 33, 45, 63}.
//! 5. Exhaustive disjoint equal-size minors for odd N = 3, 5, 7, 9 in a prime field near 10^9.
//! 6. End-to-end square-system lifts and one-evaluation products for N = 3..=24, m = floor(N/2).

use crate::fp::MODULUS;
use crate::rng::SplitMix64;
use crate::torus_k2::PRIME as K2_PRIME;

// ---------------------------------------------------------------------------
// Exact prime-field arithmetic with runtime prime modulus P < 2^63.
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct ModField {
    pub p: u64,
}

pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut d = 5u64;
    while (d as u128) * (d as u128) <= n as u128 {
        if n % d == 0 || n % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

pub fn prime_congruent_one_mod(modulus: u64, min_value: u64) -> u64 {
    assert!(modulus >= 1);
    let mut k = if min_value <= 1 {
        1
    } else {
        (min_value - 1).div_ceil(modulus)
    };
    loop {
        let cand = k
            .checked_mul(modulus)
            .and_then(|v| v.checked_add(1))
            .expect("prime search overflowed u64");
        if is_prime(cand) {
            return cand;
        }
        k += 1;
    }
}

impl ModField {
    pub fn new(p: u64) -> Self {
        assert!(is_prime(p), "ModField requires a prime modulus, got {p}");
        assert!(p < (1u64 << 63), "ModField requires p < 2^63, got {p}");
        Self { p }
    }

    #[inline]
    pub fn from_u64(&self, v: u64) -> u64 {
        v % self.p
    }

    #[inline]
    pub fn from_i64(&self, v: i64) -> u64 {
        v.rem_euclid(self.p as i64) as u64
    }

    #[inline]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        let s = a + b;
        if s >= self.p {
            s - self.p
        } else {
            s
        }
    }

    #[inline]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        if a >= b {
            a - b
        } else {
            self.p - (b - a)
        }
    }

    #[inline]
    pub fn neg(&self, a: u64) -> u64 {
        if a == 0 {
            0
        } else {
            self.p - a
        }
    }

    #[inline]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        ((a as u128 * b as u128) % self.p as u128) as u64
    }

    pub fn pow(&self, mut base: u64, mut exp: u64) -> u64 {
        let mut acc = 1u64;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    pub fn inv(&self, a: u64) -> u64 {
        assert!(a != 0, "ModField::inv division by zero (p={})", self.p);
        self.pow(a, self.p - 2)
    }

    /// Find a primitive N-th root of unity in F_p, verifying exact order N.
    pub fn primitive_nth_root(&self, n: usize) -> u64 {
        let n64 = n as u64;
        assert!(
            (self.p - 1) % n64 == 0,
            "N={n} does not divide p-1 for p={}",
            self.p
        );
        let exp = (self.p - 1) / n64;
        for base in 2..self.p {
            let q = self.pow(base, exp);
            if q == 0 || self.pow(q, n64) != 1 {
                continue;
            }
            if (1..n64).all(|k| self.pow(q, k) != 1) {
                return q;
            }
        }
        panic!("no primitive {n}-th root of unity found mod {}", self.p);
    }

    pub fn powers(&self, q: u64, n: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(n);
        let mut cur = 1u64;
        for _ in 0..n {
            out.push(cur);
            cur = self.mul(cur, q);
        }
        assert_eq!(cur, 1, "q^N != 1");
        out
    }

    /// Exact determinant by Gaussian elimination over F_p.
    pub fn det(&self, mat: &[Vec<u64>]) -> u64 {
        let n = mat.len();
        if n == 0 {
            return 1;
        }
        let mut a: Vec<Vec<u64>> = mat.to_vec();
        let mut det = 1u64;
        let mut sign_neg = false;
        for col in 0..n {
            let Some(pivot) = (col..n).find(|&r| a[r][col] != 0) else {
                return 0;
            };
            if pivot != col {
                a.swap(col, pivot);
                sign_neg = !sign_neg;
            }
            let piv = a[col][col];
            det = self.mul(det, piv);
            let inv_piv = self.inv(piv);
            for r in (col + 1)..n {
                let entry = a[r][col];
                if entry == 0 {
                    continue;
                }
                let factor = self.mul(entry, inv_piv);
                for c in (col + 1)..n {
                    let sub_term = self.mul(factor, a[col][c]);
                    a[r][c] = self.sub(a[r][c], sub_term);
                }
            }
        }
        if sign_neg {
            self.neg(det)
        } else {
            det
        }
    }

    /// Exact permanent by Gray-code Ryser's formula over F_p.
    pub fn permanent(&self, mat: &[Vec<u64>]) -> u64 {
        let n = mat.len();
        if n == 0 {
            return 1;
        }
        assert!(n <= 20, "Ryser permanent size too large: {n}");
        let mut row_sums = vec![0u64; n];
        let mut prev_gray = 0usize;
        let mut total = 0u64;
        let limit = 1usize << n;
        for step in 1..limit {
            let gray = step ^ (step >> 1);
            let diff = gray ^ prev_gray;
            let col = diff.trailing_zeros() as usize;
            let adding = (gray & diff) != 0;
            let mut prod = 1u64;
            for r in 0..n {
                if adding {
                    row_sums[r] = self.add(row_sums[r], mat[r][col]);
                } else {
                    row_sums[r] = self.sub(row_sums[r], mat[r][col]);
                }
                prod = self.mul(prod, row_sums[r]);
            }
            if gray.count_ones() % 2 == 1 {
                total = self.sub(total, prod);
            } else {
                total = self.add(total, prod);
            }
            prev_gray = gray;
        }
        if n % 2 == 1 {
            self.neg(total)
        } else {
            total
        }
    }

    /// Invert a square matrix over F_p by Gauss-Jordan elimination; returns None if singular mod p.
    pub fn invert_square(&self, mat: &[Vec<u64>]) -> Option<Vec<Vec<u64>>> {
        let n = mat.len();
        let mut aug = vec![vec![0u64; 2 * n]; n];
        for r in 0..n {
            for c in 0..n {
                aug[r][c] = mat[r][c];
            }
            aug[r][n + r] = 1;
        }
        for col in 0..n {
            let pivot = (col..n).find(|&r| aug[r][col] != 0)?;
            aug.swap(col, pivot);
            let inv_piv = self.inv(aug[col][col]);
            for v in &mut aug[col][col..] {
                if *v != 0 {
                    *v = self.mul(*v, inv_piv);
                }
            }
            for r in 0..n {
                if r == col || aug[r][col] == 0 {
                    continue;
                }
                let factor = aug[r][col];
                for c in col..(2 * n) {
                    let pv = aug[col][c];
                    if pv != 0 {
                        let sub_term = self.mul(factor, pv);
                        aug[r][c] = self.sub(aug[r][c], sub_term);
                    }
                }
            }
        }
        Some(aug.into_iter().map(|row| row[n..].to_vec()).collect())
    }

    /// Zeitlin's centred-window kernel from definition:
    /// K(d) = (1/N) sum_{a = -floor(N/2)}^{a0 + N - 1} a^2 * q^(a * d).
    pub fn kernel_from_def(&self, n: usize, powers: &[u64]) -> Vec<u64> {
        let inv_n = self.inv(self.from_u64(n as u64));
        let a0 = -((n / 2) as i64);
        let n_i64 = n as i64;
        (0..n)
            .map(|d| {
                let mut sum = 0u64;
                for offset in 0..n_i64 {
                    let a = a0 + offset;
                    let a2 = self.from_u64((a * a) as u64);
                    let exp = (a * d as i64).rem_euclid(n_i64) as usize;
                    sum = self.add(sum, self.mul(a2, powers[exp]));
                }
                self.mul(sum, inv_n)
            })
            .collect()
    }

    /// Zeitlin's centred-window kernel on diagonal b:
    /// K_b(d) = (1/N) sum_{a = a0}^{a0 + N - 1} (a^2 + centered(b)^2) * q^(a * d).
    pub fn kernel_with_b(&self, n: usize, b: usize, powers: &[u64]) -> Vec<u64> {
        let inv_n = self.inv(self.from_u64(n as u64));
        let a0 = -((n / 2) as i64);
        let n_i64 = n as i64;
        let bc = centered(b, n);
        let b2 = self.from_u64((bc * bc) as u64);
        (0..n)
            .map(|d| {
                let mut sum = 0u64;
                for offset in 0..n_i64 {
                    let a = a0 + offset;
                    let a2 = self.from_u64((a * a) as u64);
                    let sym = self.add(a2, b2);
                    let exp = (a * d as i64).rem_euclid(n_i64) as usize;
                    sum = self.add(sum, self.mul(sym, powers[exp]));
                }
                self.mul(sum, inv_n)
            })
            .collect()
    }
}

fn centered(k: usize, n: usize) -> i64 {
    if k < n.div_ceil(2) {
        k as i64
    } else {
        k as i64 - n as i64
    }
}

// ---------------------------------------------------------------------------
// Check 1: Closed-form kernel formulas vs definition for N = 3..=40.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct KernelFormulaReport {
    pub n_min: usize,
    pub n_max: usize,
    pub ns_checked: usize,
    pub entries_checked: usize,
}

pub fn check_kernel_formulas(n_min: usize, n_max: usize) -> Result<KernelFormulaReport, String> {
    let mut entries_checked = 0usize;
    for n in n_min..=n_max {
        let p = prime_congruent_one_mod(n as u64, 1_000_000_000);
        let f = ModField::new(p);
        let q = f.primitive_nth_root(n);
        let powers = f.powers(q, n);
        let k_def = f.kernel_from_def(n, &powers);

        // Verify b^2 drops for all d != 0 on every diagonal b.
        for b in 0..n {
            let kb = f.kernel_with_b(n, b, &powers);
            for d in 1..n {
                if kb[d] != k_def[d] {
                    return Err(format!(
                        "kernel N={n}, b={b}, d={d}: b^2 term did not vanish (K_b={} vs K={})",
                        kb[d], k_def[d]
                    ));
                }
            }
        }

        for d in 1..n {
            let x = powers[d];
            let xm1 = f.sub(x, 1);
            if xm1 == 0 {
                return Err(format!("kernel N={n}, d={d}: q^d == 1"));
            }
            let inv_xm1_sq = f.inv(f.mul(xm1, xm1));
            let k_formula = if n % 2 == 0 {
                let sign = if d % 2 == 0 { 1 } else { f.neg(1) };
                let factor = f.mul(f.neg(2), f.mul(sign, x));
                f.mul(factor, inv_xm1_sq)
            } else {
                let x_half = f.pow(x, ((n + 1) / 2) as u64);
                let num = f.neg(f.mul(x_half, f.add(x, 1)));
                f.mul(num, inv_xm1_sq)
            };
            if k_def[d] != k_formula {
                return Err(format!(
                    "kernel formula mismatch at N={n}, d={d} (mod p={p}): def={} vs formula={}",
                    k_def[d], k_formula
                ));
            }
            entries_checked += 1;
        }
    }
    Ok(KernelFormulaReport {
        n_min,
        n_max,
        ns_checked: n_max - n_min + 1,
        entries_checked,
    })
}

// ---------------------------------------------------------------------------
// Check 2: Even N <= 40, all m <= N/2, all b: cyclic interval & integer reps.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct IntervalRepReport {
    pub max_n: usize,
    pub total_diagonals: usize,
    pub nonempty_diagonals: usize,
    pub pairs_checked: usize,
}

pub fn check_even_intervals(max_n: usize) -> Result<IntervalRepReport, String> {
    let mut total_diagonals = 0usize;
    let mut nonempty_diagonals = 0usize;
    let mut pairs_checked = 0usize;

    for n in (4..=max_n).step_by(2) {
        let n_i64 = n as i64;
        for m in 1..=(n / 2) {
            // I = {0..m-1}, J = {m..2m-1}.
            for b in 0..n {
                total_diagonals += 1;
                let mut sb = Vec::new();
                let mut fb = Vec::new();
                for r in 0..n {
                    let in_i = r < m;
                    let col = (r + n - b) % n;
                    let in_j = col >= m && col < 2 * m;
                    if in_i && in_j {
                        sb.push(r);
                    } else if !in_i && !in_j {
                        fb.push(r);
                    }
                }
                let sz = sb.len();
                let expected_fb = n - 2 * m + sz;
                if fb.len() != expected_fb || fb.len() < sz {
                    return Err(format!(
                        "N={n}, m={m}, b={b}: |F_b|={} != N-2m+n={expected_fb}",
                        fb.len()
                    ));
                }
                if sz == 0 {
                    continue;
                }
                nonempty_diagonals += 1;

                // S_b must be a cyclic interval {s, s+1, ..., s+sz-1} mod N.
                // Since sz <= m <= N/2 < N, there is a unique s in S_b with (s - 1) mod N not in S_b.
                let starts: Vec<usize> = sb
                    .iter()
                    .copied()
                    .filter(|&i| !sb.contains(&((i + n - 1) % n)))
                    .collect();
                if starts.len() != 1 {
                    return Err(format!(
                        "N={n}, m={m}, b={b}: S_b={sb:?} is not a single cyclic interval (starts={starts:?})"
                    ));
                }
                let s = starts[0];
                let interval_mod: Vec<usize> = (0..sz).map(|k| (s + k) % n).collect();
                for &x in &interval_mod {
                    if !sb.contains(&x) {
                        return Err(format!(
                            "N={n}, m={m}, b={b}: S_b={sb:?} missing interval element {x}"
                        ));
                    }
                }

                // Integer representatives: i in {s..s+sz-1}, j in {s+sz-N..s-1}.
                let s_i64 = s as i64;
                let lo_j = s_i64 + sz as i64 - n_i64;
                let hi_j = s_i64 - 1;
                let i_reps: Vec<i64> = (0..sz as i64).map(|k| s_i64 + k).collect();
                let mut j_reps = Vec::with_capacity(fb.len());
                for &j_mod in &fb {
                    let j = lo_j + (j_mod as i64 - lo_j).rem_euclid(n_i64);
                    if j < lo_j || j > hi_j || j.rem_euclid(n_i64) as usize != j_mod {
                        return Err(format!(
                            "N={n}, m={m}, b={b}: failed integer representative for j_mod={j_mod}"
                        ));
                    }
                    j_reps.push(j);
                }

                for &i in &i_reps {
                    for &j in &j_reps {
                        let diff = i - j;
                        if !(diff > 0 && diff < n_i64) {
                            return Err(format!(
                                "N={n}, m={m}, b={b}: i={i}, j={j} has i-j={diff} not in (0, {n})"
                            ));
                        }
                        pairs_checked += 1;
                    }
                }
            }
        }
    }

    Ok(IntervalRepReport {
        max_n,
        total_diagonals,
        nonempty_diagonals,
        pairs_checked,
    })
}

// ---------------------------------------------------------------------------
// Check 3: Factorisation identity (even N <= 20, m = N/2) + Borchardt (n = 1..=6).
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct FactorisationReport {
    pub prime: u64,
    pub max_n: usize,
    pub identities_checked: usize,
    pub nonsingular_mod_p: usize,
    pub inconclusive_mod_p: usize,
    pub borchardt_trials: usize,
}

pub fn check_factorisation_and_borchardt(max_n: usize) -> Result<FactorisationReport, String> {
    let f = ModField::new(K2_PRIME);
    let mut identities_checked = 0usize;
    let mut nonsingular_mod_p = 0usize;
    let mut inconclusive_mod_p = 0usize;

    for n in (4..=max_n).step_by(2) {
        let m = n / 2;
        let q = f.primitive_nth_root(n);
        let powers = f.powers(q, n);
        let k_def = f.kernel_from_def(n, &powers);

        for b in 0..n {
            let mut sb = Vec::new();
            let mut fb = Vec::new();
            for r in 0..n {
                let in_i = r < m;
                let col = (r + n - b) % n;
                let in_j = col >= m;
                if in_i && in_j {
                    sb.push(r);
                } else if !in_i && !in_j {
                    fb.push(r);
                }
            }
            if sb.is_empty() {
                continue;
            }
            let sz = sb.len();
            if fb.len() != sz {
                return Err(format!(
                    "factorisation N={n}, b={b}: |S_b|={sz} != |F_b|={}",
                    fb.len()
                ));
            }

            let mut m_mat = vec![vec![0u64; sz]; sz];
            let mut c_mat = vec![vec![0u64; sz]; sz];
            for (r, &i) in sb.iter().enumerate() {
                for (c, &j) in fb.iter().enumerate() {
                    let d = (i + n - j) % n;
                    m_mat[r][c] = k_def[d];
                    let diff = f.sub(powers[i], powers[j]);
                    if diff == 0 {
                        return Err(format!(
                            "factorisation N={n}, b={b}: z_{i} == z_{j}"
                        ));
                    }
                    c_mat[r][c] = f.inv(diff);
                }
            }

            let det_m = f.det(&m_mat);
            let det_c = f.det(&c_mat);
            let perm_c = f.permanent(&c_mat);

            let mut row_prod = 1u64;
            for &i in &sb {
                let sign = if i % 2 == 0 { 1 } else { f.neg(1) };
                let term = f.mul(f.neg(2), f.mul(sign, powers[i]));
                row_prod = f.mul(row_prod, term);
            }
            let mut col_prod = 1u64;
            for &j in &fb {
                let sign = if j % 2 == 0 { 1 } else { f.neg(1) };
                let term = f.mul(sign, powers[j]);
                col_prod = f.mul(col_prod, term);
            }

            let rhs = f.mul(f.mul(row_prod, col_prod), f.mul(det_c, perm_c));
            if det_m != rhs {
                return Err(format!(
                    "factorisation mismatch at N={n}, b={b} (mod p={}): det(M)={det_m} != rhs={rhs}",
                    f.p
                ));
            }
            identities_checked += 1;
            if det_m == 0 {
                inconclusive_mod_p += 1;
            } else {
                nonsingular_mod_p += 1;
            }
        }
    }

    // Borchardt's identity on random distinct points for sizes 1..=6 over F_{2^61 - 1}.
    let fb_field = ModField::new(MODULUS);
    let mut rng = SplitMix64::new(0xB0EC_0001_0000_0006);
    let trials_per_size = 20usize;
    let mut borchardt_trials = 0usize;
    for sz in 1..=6usize {
        for trial in 0..trials_per_size {
            let mut pts = Vec::with_capacity(2 * sz);
            while pts.len() < 2 * sz {
                let v = rng.next_u64() % fb_field.p;
                if !pts.contains(&v) {
                    pts.push(v);
                }
            }
            let xs = &pts[..sz];
            let ys = &pts[sz..];
            let mut c_mat = vec![vec![0u64; sz]; sz];
            let mut c2_mat = vec![vec![0u64; sz]; sz];
            for r in 0..sz {
                for c in 0..sz {
                    let inv_d = fb_field.inv(fb_field.sub(xs[r], ys[c]));
                    c_mat[r][c] = inv_d;
                    c2_mat[r][c] = fb_field.mul(inv_d, inv_d);
                }
            }
            let lhs = fb_field.det(&c2_mat);
            let rhs = fb_field.mul(fb_field.det(&c_mat), fb_field.permanent(&c_mat));
            if lhs != rhs {
                return Err(format!(
                    "Borchardt identity failed at size={sz}, trial={trial}: lhs={lhs} != rhs={rhs}"
                ));
            }
            borchardt_trials += 1;
        }
    }

    Ok(FactorisationReport {
        prime: f.p,
        max_n,
        identities_checked,
        nonsingular_mod_p,
        inconclusive_mod_p,
        borchardt_trials,
    })
}

// ---------------------------------------------------------------------------
// Check 4: Characteristic-2 finite field GF(2^k) for odd N.
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Gf2Ext {
    pub k: usize,
    pub modulus: u32,
}

fn poly_deg(a: u32) -> i32 {
    if a == 0 {
        -1
    } else {
        31 - a.leading_zeros() as i32
    }
}

fn poly_mul(a: u32, b: u32) -> u32 {
    let mut res = 0u32;
    let mut x = a;
    let mut y = b;
    while y != 0 {
        if y & 1 != 0 {
            res ^= x;
        }
        x <<= 1;
        y >>= 1;
    }
    res
}

fn poly_rem(mut a: u32, m: u32) -> u32 {
    let dm = poly_deg(m);
    assert!(dm >= 0, "polynomial division by zero");
    loop {
        let da = poly_deg(a);
        if da < dm {
            return a;
        }
        a ^= m << (da - dm);
    }
}

/// Exhaustive irreducibility test over GF(2) for degree k >= 1:
/// verifies f has degree k and is not divisible by any polynomial of degree 1..=k/2.
pub fn is_irreducible_gf2(f: u32, k: usize) -> bool {
    if poly_deg(f) != k as i32 {
        return false;
    }
    if k == 1 {
        return true;
    }
    if f & 1 == 0 {
        return false;
    }
    let max_d = k / 2;
    for d in 1..=max_d {
        let lo = 1u32 << d;
        let hi = 1u32 << (d + 1);
        for g in lo..hi {
            if poly_rem(f, g) == 0 {
                return false;
            }
        }
    }
    true
}

pub fn find_irreducible_gf2(k: usize) -> u32 {
    assert!((1..=15).contains(&k), "unsupported GF(2^k) degree k={k}");
    let lo = (1u32 << k) | 1;
    let hi = 1u32 << (k + 1);
    let mut cand = lo;
    while cand < hi {
        if is_irreducible_gf2(cand, k) {
            return cand;
        }
        cand += 2;
    }
    panic!("no irreducible polynomial of degree {k} found over GF(2)");
}

pub fn order_of_two_mod(n: usize) -> usize {
    assert!(n >= 3 && n % 2 == 1, "order_of_two_mod requires odd N >= 3");
    let mut cur = 2 % n;
    let mut k = 1usize;
    while cur != 1 {
        cur = (cur * 2) % n;
        k += 1;
    }
    k
}

impl Gf2Ext {
    pub fn new(k: usize) -> Self {
        let modulus = find_irreducible_gf2(k);
        assert!(
            is_irreducible_gf2(modulus, k),
            "irreducibility verification failed for degree {k}"
        );
        Self { k, modulus }
    }

    #[inline]
    pub fn add(&self, a: u32, b: u32) -> u32 {
        a ^ b
    }

    #[inline]
    pub fn mul(&self, a: u32, b: u32) -> u32 {
        poly_rem(poly_mul(a, b), self.modulus)
    }

    pub fn pow(&self, mut base: u32, mut exp: u64) -> u32 {
        let mut acc = 1u32;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    pub fn inv(&self, a: u32) -> u32 {
        assert!(a != 0, "Gf2Ext::inv division by zero");
        let order_minus_two = (1u64 << self.k) - 2;
        let inv = self.pow(a, order_minus_two);
        debug_assert_eq!(self.mul(a, inv), 1);
        inv
    }

    pub fn primitive_nth_root(&self, n: usize) -> u32 {
        let group_order = (1u64 << self.k) - 1;
        let n64 = n as u64;
        assert!(
            group_order % n64 == 0,
            "N={n} does not divide 2^{}-1={group_order}",
            self.k
        );
        let exp = group_order / n64;
        for g in 1..(1u32 << self.k) {
            let q = self.pow(g, exp);
            if q == 0 || self.pow(q, n64) != 1 {
                continue;
            }
            if (1..n64).all(|d| self.pow(q, d) != 1) {
                return q;
            }
        }
        panic!("no primitive {n}-th root of unity found in GF(2^{})", self.k);
    }

    /// Exact determinant over GF(2^k) (sign is +1 in characteristic 2).
    pub fn det(&self, mat: &[Vec<u32>]) -> u32 {
        let n = mat.len();
        if n == 0 {
            return 1;
        }
        let mut a: Vec<Vec<u32>> = mat.to_vec();
        let mut det = 1u32;
        for col in 0..n {
            let Some(pivot) = (col..n).find(|&r| a[r][col] != 0) else {
                return 0;
            };
            if pivot != col {
                a.swap(col, pivot);
            }
            let piv = a[col][col];
            det = self.mul(det, piv);
            let inv_piv = self.inv(piv);
            for r in (col + 1)..n {
                let entry = a[r][col];
                if entry == 0 {
                    continue;
                }
                let factor = self.mul(entry, inv_piv);
                for c in (col + 1)..n {
                    let term = self.mul(factor, a[col][c]);
                    a[r][c] = self.add(a[r][c], term);
                }
            }
        }
        det
    }
}

#[derive(Clone, Debug)]
pub struct Char2Report {
    pub n: usize,
    pub k: usize,
    pub modulus: u32,
    pub random_minors_checked: usize,
}

pub const CHAR2_ODD_NS: [usize; 14] = [3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 31, 33, 45, 63];

pub fn check_char2_odd_ns(ns: &[usize], random_trials: usize) -> Result<Vec<Char2Report>, String> {
    let mut reports = Vec::new();
    for &n in ns {
        assert!(n >= 3 && n % 2 == 1, "char2 check requires odd N >= 3");
        let k = order_of_two_mod(n);
        let gf = Gf2Ext::new(k);
        let q = gf.primitive_nth_root(n);

        // Build z_i = q^i and w_i = q^(i * (N + 1) / 2).
        let mut z = Vec::with_capacity(n);
        let mut cur = 1u32;
        for _ in 0..n {
            z.push(cur);
            cur = gf.mul(cur, q);
        }
        if cur != 1 {
            return Err(format!("GF(2^{k}) N={n}: q^N != 1"));
        }
        // Check all N points z_i are nonzero and pairwise distinct.
        for i in 0..n {
            if z[i] == 0 {
                return Err(format!("GF(2^{k}) N={n}: z_{i} == 0"));
            }
            for j in (i + 1)..n {
                if z[i] == z[j] {
                    return Err(format!("GF(2^{k}) N={n}: z_{i} == z_{j}"));
                }
            }
        }
        let half_plus = (n + 1) / 2;
        let w: Vec<u32> = (0..n).map(|i| z[(i * half_plus) % n]).collect();
        for i in 0..n {
            if gf.mul(w[i], w[i]) != z[i] {
                return Err(format!("GF(2^{k}) N={n}: w_{i}^2 != z_{i}"));
            }
        }

        // Compute kernel from definition reduced mod 2: 1/N = 1, a^2 = a mod 2.
        let a0 = -((n as i64 - 1) / 2);
        let n_i64 = n as i64;
        let k_mod2: Vec<u32> = (0..n)
            .map(|d| {
                let mut acc = 0u32;
                for offset in 0..n_i64 {
                    let a = a0 + offset;
                    if a.rem_euclid(2) == 1 {
                        let exp = (a * d as i64).rem_euclid(n_i64) as usize;
                        acc = gf.add(acc, z[exp]);
                    }
                }
                acc
            })
            .collect();

        // Check K_mod2(i - j) == w_i * w_j / (z_i - z_j) for all i != j.
        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                let d = (i + n - j) % n;
                let denom = gf.add(z[i], z[j]);
                if denom == 0 {
                    return Err(format!("GF(2^{k}) N={n}: z_{i} - z_{j} == 0"));
                }
                let rhs = gf.mul(gf.mul(w[i], w[j]), gf.inv(denom));
                if k_mod2[d] != rhs {
                    return Err(format!(
                        "GF(2^{k}) N={n}, i={i}, j={j}: K_mod2({d})={} != w_i w_j/(z_i - z_j)={rhs}",
                        k_mod2[d]
                    ));
                }
            }
        }

        // Check random minors with disjoint row and column sets are non-singular in GF(2^k).
        let mut rng = SplitMix64::new(0xC4A2_0000_0000_0000 ^ (n as u64));
        let max_r = (n - 1) / 2;
        let mut perm: Vec<usize> = (0..n).collect();
        for trial in 0..random_trials {
            let r = rng.gen_range_usize(max_r) + 1;
            rng.shuffle(&mut perm);
            let rows = &perm[..r];
            let cols = &perm[r..(2 * r)];
            let mut mat = vec![vec![0u32; r]; r];
            for a in 0..r {
                for b in 0..r {
                    mat[a][b] = k_mod2[(rows[a] + n - cols[b]) % n];
                }
            }
            let det = gf.det(&mat);
            if det == 0 {
                return Err(format!(
                    "GF(2^{k}) N={n}, trial={trial}: minor rows={rows:?}, cols={cols:?} is singular!"
                ));
            }
        }

        reports.push(Char2Report {
            n,
            k,
            modulus: gf.modulus,
            random_minors_checked: random_trials,
        });
    }
    Ok(reports)
}

// ---------------------------------------------------------------------------
// Check 5: Odd N = 3, 5, 7, 9 exhaustive disjoint equal-size minors mod p ~ 10^9.
// ---------------------------------------------------------------------------

fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        let need = k - cur.len();
        for x in start..=(n - need) {
            cur.push(x);
            rec(x + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    rec(0, n, k, &mut cur, &mut out);
    out
}

#[derive(Clone, Debug)]
pub struct ExhaustiveOddMinorReport {
    pub prime: u64,
    pub n: usize,
    pub total_pairs: usize,
    pub nonsingular_mod_p: usize,
    pub inconclusive_mod_p: usize,
}

pub fn check_odd_exhaustive_minors() -> Result<Vec<ExhaustiveOddMinorReport>, String> {
    // lcm(3, 5, 7, 9) = 315; pick the first prime >= 10^9 with p == 1 (mod 315).
    let p = prime_congruent_one_mod(315, 1_000_000_000);
    let f = ModField::new(p);
    let cases = [(3usize, 6usize), (5, 50), (7, 392), (9, 3138)];
    let mut reports = Vec::new();

    for (n, expected_pairs) in cases {
        let q = f.primitive_nth_root(n);
        let powers = f.powers(q, n);
        let k_def = f.kernel_from_def(n, &powers);

        let mut total_pairs = 0usize;
        let mut nonsingular_mod_p = 0usize;
        let mut inconclusive_mod_p = 0usize;

        for r in 1..=((n - 1) / 2) {
            let row_sets = combinations(n, r);
            for rows in &row_sets {
                let rem: Vec<usize> = (0..n).filter(|x| !rows.contains(x)).collect();
                let col_idx_sets = combinations(rem.len(), r);
                for col_idx in &col_idx_sets {
                    let mut mat = vec![vec![0u64; r]; r];
                    for (a, &ri) in rows.iter().enumerate() {
                        for (b, &ci) in col_idx.iter().enumerate() {
                            let cj = rem[ci];
                            mat[a][b] = k_def[(ri + n - cj) % n];
                        }
                    }
                    total_pairs += 1;
                    if f.det(&mat) == 0 {
                        // Zero modulo a prime is inconclusive, never a pass or failure.
                        inconclusive_mod_p += 1;
                    } else {
                        nonsingular_mod_p += 1;
                    }
                }
            }
        }

        if total_pairs != expected_pairs {
            return Err(format!(
                "odd exhaustive N={n}: pair count {total_pairs} != expected {expected_pairs}"
            ));
        }

        reports.push(ExhaustiveOddMinorReport {
            prime: p,
            n,
            total_pairs,
            nonsingular_mod_p,
            inconclusive_mod_p,
        });
    }

    Ok(reports)
}

// ---------------------------------------------------------------------------
// Check 6: End-to-end square-system lifts for N = 3..=24, m = floor(N/2).
// ---------------------------------------------------------------------------

struct ZeitlinMod {
    n: usize,
    f: ModField,
    powers: Vec<u64>,
    inv_n: u64,
    lap_symbols: Vec<Vec<u64>>,
    inv_symbols: Vec<Vec<u64>>,
    lap_kernel: Vec<Vec<u64>>,
}

impl ZeitlinMod {
    fn new(n: usize, f: ModField) -> Self {
        let q = f.primitive_nth_root(n);
        let powers = f.powers(q, n);
        let inv_n = f.inv(f.from_u64(n as u64));
        let lap_symbols: Vec<Vec<u64>> = (0..n)
            .map(|b| {
                let bc = centered(b, n);
                (0..n)
                    .map(|a| {
                        let ac = centered(a, n);
                        f.from_u64((ac * ac + bc * bc) as u64)
                    })
                    .collect()
            })
            .collect();
        let mut inv_symbols = lap_symbols.clone();
        for b in 0..n {
            for a in 0..n {
                if (a, b) != (0, 0) {
                    inv_symbols[b][a] = f.inv(inv_symbols[b][a]);
                }
            }
        }
        let lap_kernel: Vec<Vec<u64>> = (0..n)
            .map(|b| f.kernel_with_b(n, b, &powers))
            .collect();
        Self {
            n,
            f,
            powers,
            inv_n,
            lap_symbols,
            inv_symbols,
            lap_kernel,
        }
    }

    #[inline]
    fn offset(&self, r: usize, c: usize) -> usize {
        (r + self.n - c) % self.n
    }

    fn fourier_apply(&self, input: &[Vec<u64>], symbols: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let n = self.n;
        let mut out = vec![vec![0u64; n]; n];
        for b in 0..n {
            let diag: Vec<u64> = (0..n).map(|i| input[i][self.offset(i, b)]).collect();
            let mut hat = vec![0u64; n];
            for a in 0..n {
                let mut acc = 0u64;
                for (i, &v) in diag.iter().enumerate() {
                    if v != 0 {
                        let idx = (n - (a * i) % n) % n;
                        acc = self.f.add(acc, self.f.mul(v, self.powers[idx]));
                    }
                }
                hat[a] = self.f.mul(self.f.mul(acc, self.inv_n), symbols[b][a]);
            }
            for i in 0..n {
                let mut acc = 0u64;
                for a in 0..n {
                    if hat[a] != 0 {
                        acc = self.f.add(acc, self.f.mul(hat[a], self.powers[(a * i) % n]));
                    }
                }
                out[i][self.offset(i, b)] = acc;
            }
        }
        out
    }

    fn fourier_lap(&self, input: &[Vec<u64>]) -> Vec<Vec<u64>> {
        self.fourier_apply(input, &self.lap_symbols)
    }

    fn fourier_inv(&self, input: &[Vec<u64>]) -> Vec<Vec<u64>> {
        self.fourier_apply(input, &self.inv_symbols)
    }

    fn conv_lap(&self, input: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let n = self.n;
        let mut out = vec![vec![0u64; n]; n];
        for b in 0..n {
            let diag: Vec<u64> = (0..n).map(|i| input[i][self.offset(i, b)]).collect();
            for i in 0..n {
                let mut acc = 0u64;
                for (j, &v) in diag.iter().enumerate() {
                    if v != 0 {
                        let k = self.lap_kernel[b][self.offset(i, j)];
                        acc = self.f.add(acc, self.f.mul(v, k));
                    }
                }
                out[i][self.offset(i, b)] = acc;
            }
        }
        out
    }

    fn mat_mul(&self, a: &[Vec<u64>], b: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let m = a.len();
        let mut out = vec![vec![0u64; m]; m];
        for i in 0..m {
            for k in 0..m {
                let aik = a[i][k];
                if aik == 0 {
                    continue;
                }
                for j in 0..m {
                    let bkj = b[k][j];
                    if bkj != 0 {
                        out[i][j] = self.f.add(out[i][j], self.f.mul(aik, bkj));
                    }
                }
            }
        }
        out
    }

    fn neg_comm(&self, a: &[Vec<u64>], b: &[Vec<u64>]) -> Vec<Vec<u64>> {
        // -[A, B] = BA - AB.
        let ab = self.mat_mul(a, b);
        let ba = self.mat_mul(b, a);
        let n = a.len();
        let mut out = vec![vec![0u64; n]; n];
        for i in 0..n {
            for j in 0..n {
                out[i][j] = self.f.sub(ba[i][j], ab[i][j]);
            }
        }
        out
    }

    fn read_block(&self, mat: &[Vec<u64>], set_i: &[usize], set_j: &[usize]) -> Vec<Vec<u64>> {
        let m = set_i.len();
        let mut out = vec![vec![0u64; m]; m];
        for (r, &i) in set_i.iter().enumerate() {
            for (c, &j) in set_j.iter().enumerate() {
                out[r][c] = mat[i][j];
            }
        }
        out
    }
}

#[derive(Clone, Debug)]
pub struct EndToEndRowReport {
    pub n: usize,
    pub m: usize,
    pub sets_verified: usize,
    pub sets_inconclusive: usize,
    pub units_verified: usize,
    pub eval_trials_verified: usize,
}

#[derive(Clone, Debug)]
pub struct EndToEndReport {
    pub prime: u64,
    pub rows: Vec<EndToEndRowReport>,
    pub total_inconclusive: usize,
}

fn verify_one_square_lift(
    zm: &ZeitlinMod,
    label: &str,
    set_i: &[usize],
    set_j: &[usize],
    eval_trials: usize,
    rng: &mut SplitMix64,
) -> Result<Option<(usize, usize)>, String> {
    let n = zm.n;
    let m = set_i.len();
    assert_eq!(m, set_j.len());

    // Build unit lifts A(E_{x,y}) by solving the square system on each diagonal b.
    let mut unit_lifts = vec![vec![vec![0u64; n]; n]; m * m];
    for b in 0..n {
        let mut targets = Vec::new();
        for (x, &i) in set_i.iter().enumerate() {
            for (y, &j) in set_j.iter().enumerate() {
                if zm.offset(i, j) == b {
                    targets.push((x, y, i));
                }
            }
        }
        if targets.is_empty() {
            continue;
        }
        let sz = targets.len();
        let free_all: Vec<usize> = (0..n)
            .filter(|&r| !set_i.contains(&r) && !set_j.contains(&zm.offset(r, b)))
            .collect();
        if free_all.len() < sz {
            return Err(format!(
                "N={n} ({label}), b={b}: |F_b|={} < |S_b|={sz}",
                free_all.len()
            ));
        }
        let f_prime = &free_all[..sz];
        let mut m_mat = vec![vec![0u64; sz]; sz];
        for (r, &(_, _, i)) in targets.iter().enumerate() {
            for (c, &j) in f_prime.iter().enumerate() {
                m_mat[r][c] = zm.lap_kernel[b][zm.offset(i, j)];
            }
        }
        let Some(m_inv) = zm.f.invert_square(&m_mat) else {
            // Singular modulo the prime: inconclusive, never a pass or failure.
            return Ok(None);
        };
        for (r, &(x, y, _)) in targets.iter().enumerate() {
            let mat = &mut unit_lifts[x * m + y];
            for (c, &j) in f_prime.iter().enumerate() {
                mat[j][zm.offset(j, b)] = m_inv[c][r];
            }
        }
    }

    // Verify properties (i)-(iii) on every matrix unit E_{x,y}.
    let mut units_verified = 0usize;
    for x in 0..m {
        for y in 0..m {
            let a = &unit_lifts[x * m + y];
            for &i in set_i {
                if a[i].iter().any(|&v| v != 0) {
                    return Err(format!(
                        "N={n} ({label}), E[{x},{y}]: property (i) failed on row {i}"
                    ));
                }
            }
            for &j in set_j {
                if (0..n).any(|r| a[r][j] != 0) {
                    return Err(format!(
                        "N={n} ({label}), E[{x},{y}]: property (ii) failed on col {j}"
                    ));
                }
            }
            let lap_f = zm.fourier_lap(a);
            let lap_c = zm.conv_lap(a);
            if lap_f != lap_c {
                return Err(format!(
                    "N={n} ({label}), E[{x},{y}]: Fourier and kernel Laplacians disagreed"
                ));
            }
            let blk = zm.read_block(&lap_f, set_i, set_j);
            for r in 0..m {
                for c in 0..m {
                    let expected = u64::from(r == x && c == y);
                    if blk[r][c] != expected {
                        return Err(format!(
                            "N={n} ({label}), E[{x},{y}]: property (iii) failed at ({r},{c}): expected {expected}, got {}",
                            blk[r][c]
                        ));
                    }
                }
            }
            units_verified += 1;
        }
    }

    // Encode helper A(X).
    let encode = |x_mat: &[Vec<u64>]| {
        let mut out = vec![vec![0u64; n]; n];
        for r in 0..m {
            for c in 0..m {
                let coeff = x_mat[r][c];
                if coeff == 0 {
                    continue;
                }
                let u = &unit_lifts[r * m + c];
                for i in 0..n {
                    for j in 0..n {
                        if u[i][j] != 0 {
                            out[i][j] = zm.f.add(out[i][j], zm.f.mul(coeff, u[i][j]));
                        }
                    }
                }
            }
        }
        out
    };

    // One-evaluation check: C = Y on J x J, S = C + A(X - (Lap C)[I, J]),
    // (-[S, Lap S])[I, J] == X * Y and (-[Lap^-1(Lap S), Lap S])[I, J] == X * Y.
    for trial in 0..eval_trials {
        let mut x_mat = vec![vec![0u64; m]; m];
        let mut y_mat = vec![vec![0u64; m]; m];
        for r in 0..m {
            for c in 0..m {
                x_mat[r][c] = rng.next_u64() % zm.f.p;
                y_mat[r][c] = rng.next_u64() % zm.f.p;
            }
        }
        let mut c_mat = vec![vec![0u64; n]; n];
        for (r, &jr) in set_j.iter().enumerate() {
            for (col, &jc) in set_j.iter().enumerate() {
                c_mat[jr][jc] = y_mat[r][col];
            }
        }
        let lap_c = zm.fourier_lap(&c_mat);
        let lap_c_ij = zm.read_block(&lap_c, set_i, set_j);
        let mut delta = vec![vec![0u64; m]; m];
        for r in 0..m {
            for c in 0..m {
                delta[r][c] = zm.f.sub(x_mat[r][c], lap_c_ij[r][c]);
            }
        }
        let lift_delta = encode(&delta);
        let mut s_mat = vec![vec![0u64; n]; n];
        for i in 0..n {
            for j in 0..n {
                s_mat[i][j] = zm.f.add(c_mat[i][j], lift_delta[i][j]);
            }
        }
        let lap_s = zm.fourier_lap(&s_mat);
        let expected = zm.mat_mul(&x_mat, &y_mat);

        let direct = zm.read_block(&zm.neg_comm(&s_mat, &lap_s), set_i, set_j);
        if direct != expected {
            return Err(format!(
                "N={n} ({label}), trial={trial}: (-[S, Lap S])[I, J] != X * Y"
            ));
        }

        let inv_lap_s = zm.fourier_inv(&lap_s);
        let via_inv = zm.read_block(&zm.neg_comm(&inv_lap_s, &lap_s), set_i, set_j);
        if via_inv != expected {
            return Err(format!(
                "N={n} ({label}), trial={trial}: (-[Lap^-1(Lap S), Lap S])[I, J] != X * Y"
            ));
        }
    }

    Ok(Some((units_verified, eval_trials)))
}

pub fn check_end_to_end_lifts(
    n_min: usize,
    n_max: usize,
    eval_trials: usize,
) -> Result<EndToEndReport, String> {
    let f = ModField::new(K2_PRIME);
    let mut rows = Vec::new();
    let mut total_inconclusive = 0usize;

    for n in n_min..=n_max {
        let m = n / 2;
        let zm = ZeitlinMod::new(n, f);
        let mut rng = SplitMix64::new(0xE2E0_0000_0000_0000 ^ (n as u64));

        let mut choices: Vec<(&'static str, Vec<usize>, Vec<usize>)> = Vec::new();
        choices.push(("consecutive", (0..m).collect(), (m..(2 * m)).collect()));
        if n % 2 == 1 {
            let mut perm: Vec<usize> = (0..n).collect();
            rng.shuffle(&mut perm);
            choices.push(("random", perm[..m].to_vec(), perm[m..(2 * m)].to_vec()));
        }

        let mut sets_verified = 0usize;
        let mut sets_inconclusive = 0usize;
        let mut units_verified = 0usize;
        let mut eval_trials_verified = 0usize;

        for (label, set_i, set_j) in choices {
            match verify_one_square_lift(&zm, label, &set_i, &set_j, eval_trials, &mut rng)? {
                Some((u, t)) => {
                    sets_verified += 1;
                    units_verified += u;
                    eval_trials_verified += t;
                }
                None => {
                    sets_inconclusive += 1;
                    total_inconclusive += 1;
                }
            }
        }

        rows.push(EndToEndRowReport {
            n,
            m,
            sets_verified,
            sets_inconclusive,
            units_verified,
            eval_trials_verified,
        });
    }

    Ok(EndToEndReport {
        prime: f.p,
        rows,
        total_inconclusive,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn naive_permanent(f: &ModField, mat: &[Vec<u64>]) -> u64 {
        fn rec(
            f: &ModField,
            mat: &[Vec<u64>],
            row: usize,
            used: &mut [bool],
            acc: u64,
            total: &mut u64,
        ) {
            let n = mat.len();
            if row == n {
                *total = f.add(*total, acc);
                return;
            }
            for c in 0..n {
                if !used[c] {
                    used[c] = true;
                    rec(f, mat, row + 1, used, f.mul(acc, mat[row][c]), total);
                    used[c] = false;
                }
            }
        }
        let mut used = vec![false; mat.len()];
        let mut total = 0u64;
        rec(f, mat, 0, &mut used, 1, &mut total);
        total
    }

    #[test]
    fn ryser_matches_naive_permanent() {
        let f = ModField::new(MODULUS);
        let mut rng = SplitMix64::new(0x1234_5678);
        for n in 1..=6 {
            let mat: Vec<Vec<u64>> = (0..n)
                .map(|_| (0..n).map(|_| rng.next_u64() % f.p).collect())
                .collect();
            assert_eq!(f.permanent(&mat), naive_permanent(&f, &mat), "n={n}");
        }
    }

    #[test]
    fn gf2_ext_field_axioms_and_irreducibility() {
        for &n in &[3usize, 5, 7, 9, 15, 17, 31, 63] {
            let k = order_of_two_mod(n);
            let gf = Gf2Ext::new(k);
            assert!(is_irreducible_gf2(gf.modulus, k));
            let q = gf.primitive_nth_root(n);
            assert_eq!(gf.pow(q, n as u64), 1);
            for d in 1..n {
                assert_ne!(gf.pow(q, d as u64), 1);
            }
            // Spot-check inverse and distributivity.
            let a = (1u32 << (k - 1)) | 1;
            let b = q;
            assert_eq!(gf.mul(a, gf.inv(a)), 1);
            assert_eq!(
                gf.mul(a, gf.add(b, 1)),
                gf.add(gf.mul(a, b), a)
            );
        }
    }

    #[test]
    fn kernel_formulas_and_intervals_small() {
        let kr = check_kernel_formulas(3, 16).unwrap();
        assert_eq!(kr.ns_checked, 14);
        let ir = check_even_intervals(16).unwrap();
        assert!(ir.pairs_checked > 0);
    }

    #[test]
    fn factorisation_and_borchardt_small() {
        let fr = check_factorisation_and_borchardt(12).unwrap();
        assert!(fr.identities_checked > 0);
        assert_eq!(fr.borchardt_trials, 120);
        assert_eq!(fr.inconclusive_mod_p, 0);
    }

    #[test]
    fn char2_and_odd_exhaustive_small() {
        let c2 = check_char2_odd_ns(&[3, 5, 7, 9, 15, 21], 30).unwrap();
        assert_eq!(c2.len(), 6);
        let ex = check_odd_exhaustive_minors().unwrap();
        assert_eq!(ex.len(), 4);
        assert_eq!(ex[0].total_pairs, 6);
        assert_eq!(ex[1].total_pairs, 50);
        assert_eq!(ex[2].total_pairs, 392);
        assert_eq!(ex[3].total_pairs, 3138);
    }

    #[test]
    fn end_to_end_lifts_small() {
        let rep = check_end_to_end_lifts(3, 10, 2).unwrap();
        assert_eq!(rep.rows.len(), 8);
        assert_eq!(rep.total_inconclusive, 0);
    }
}
