//! Proposition 13 parts (d) and (e): basis-change lifts at side m = N/2 for even N.
//!
//! Independent exact prime-field verification written directly from the mathematics:
//! - Part (d): Torus double-commutator Laplacian Lap W = [U, [U^-1, W]] + [V, [V^-1, W]]
//!   in the eigenvector basis f_k = V^k f_0 of U V^-1 (when 4 | N) and the standard basis
//!   (when N = 2 mod 4), over primes p = 1 mod 2N.
//! - Part (e): Sphere Hoppe-Yau Laplacian in the Hermite-type basis v'(t_i), v(t_i) + eps v'(t_{i+1})
//!   at nodes t_i = i (i = 1..m), over the Mersenne prime p = 2^61 - 1 (with second-prime fallback).

use crate::fp::MODULUS as MERSENNE_61;
use crate::rng::SplitMix64;

/// Primary large prime for Part (e): 2^61 - 1.
pub const SPHERE_PRIME_PRIMARY: u64 = MERSENNE_61;

/// Rational eps values checked in Part (e).4: {1, 1/3, -2, 1/101}.
pub const SPHERE_EPS_VALUES: [(&str, i64, i64); 4] = [
    ("1", 1, 1),
    ("1/3", 1, 3),
    ("-2", -2, 1),
    ("1/101", 1, 101),
];

// ---------------------------------------------------------------------------
// Deterministic primality testing and prime-field arithmetic (p < 2^63).
// Every operation reduces modulo p; linear algebra routines reduce on entry.
// ---------------------------------------------------------------------------

#[inline]
fn mul_mod_u64(a: u64, b: u64, m: u64) -> u64 {
    (((a as u128) * (b as u128)) % (m as u128)) as u64
}

fn pow_mod_u64(mut base: u64, mut exp: u64, m: u64) -> u64 {
    let mut acc = 1u64 % m;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_mod_u64(acc, base, m);
        }
        base = mul_mod_u64(base, base, m);
        exp >>= 1;
    }
    acc
}

/// Deterministic Miller-Rabin primality test valid for all u64.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &BASES {
        if n == p {
            return true;
        }
        if n % p == 0 {
            return false;
        }
    }
    let mut d = n - 1;
    let mut s = 0u32;
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    'witness: for &a in &BASES {
        if a >= n {
            continue;
        }
        let mut x = pow_mod_u64(a, d, n);
        if x == 1 || x == n - 1 {
            continue 'witness;
        }
        for _ in 1..s {
            x = mul_mod_u64(x, x, n);
            if x == n - 1 {
                continue 'witness;
            }
        }
        return false;
    }
    true
}

/// Smallest prime strictly greater than `after` that satisfies `p == 1 (mod modulus)`.
pub fn next_prime_one_mod(modulus: u64, after: u64) -> u64 {
    assert!(modulus >= 1);
    let mut k = after / modulus + 1;
    loop {
        let cand = k
            .checked_mul(modulus)
            .and_then(|v| v.checked_add(1))
            .expect("prime search overflowed u64");
        assert!(cand < (1u64 << 63), "prime exceeded 2^63 - 1");
        if cand > after && is_prime_u64(cand) {
            return cand;
        }
        k += 1;
    }
}

/// Largest prime strictly smaller than `before`.
pub fn prev_prime_below(before: u64) -> u64 {
    assert!(before > 3);
    let mut cand = if (before - 1) % 2 == 0 {
        before - 2
    } else {
        before - 1
    };
    while cand >= 3 {
        if is_prime_u64(cand) {
            return cand;
        }
        cand -= 2;
    }
    2
}

/// Prime field F_p with runtime odd prime `2 < p < 2^63`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct PrimeField {
    pub p: u64,
}

impl PrimeField {
    pub fn new(p: u64) -> Self {
        assert!(p > 2, "PrimeField requires an odd prime, got {p}");
        assert!(p < (1u64 << 63), "PrimeField requires p < 2^63, got {p}");
        assert!(is_prime_u64(p), "PrimeField requires prime p, got {p}");
        Self { p }
    }

    #[inline]
    pub fn reduce(&self, a: u64) -> u64 {
        a % self.p
    }

    #[inline]
    pub fn from_i64(&self, v: i64) -> u64 {
        v.rem_euclid(self.p as i64) as u64
    }

    #[inline]
    pub fn from_frac(&self, num: i64, den: i64) -> u64 {
        let n = self.from_i64(num);
        let d = self.from_i64(den);
        assert!(d != 0, "denominator {den} vanishes mod {}", self.p);
        self.mul(n, self.inv(d))
    }

    #[inline]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        let s = (a % self.p) + (b % self.p);
        if s >= self.p {
            s - self.p
        } else {
            s
        }
    }

    #[inline]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        let ar = a % self.p;
        let br = b % self.p;
        if ar >= br {
            ar - br
        } else {
            self.p - (br - ar)
        }
    }

    #[inline]
    pub fn neg(&self, a: u64) -> u64 {
        let ar = a % self.p;
        if ar == 0 {
            0
        } else {
            self.p - ar
        }
    }

    #[inline]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        (((a % self.p) as u128 * (b % self.p) as u128) % self.p as u128) as u64
    }

    /// Fast addition for values already reduced in `[0, p)`.
    #[inline]
    fn add_red(&self, a: u64, b: u64) -> u64 {
        let s = a + b;
        if s >= self.p {
            s - self.p
        } else {
            s
        }
    }

    /// Fast subtraction for values already reduced in `[0, p)`.
    #[inline]
    fn sub_red(&self, a: u64, b: u64) -> u64 {
        if a >= b {
            a - b
        } else {
            self.p - (b - a)
        }
    }

    /// Fast multiplication for values already reduced in `[0, p)`.
    #[inline]
    fn mul_red(&self, a: u64, b: u64) -> u64 {
        ((a as u128 * b as u128) % self.p as u128) as u64
    }

    pub fn pow(&self, base: u64, exp: u64) -> u64 {
        pow_mod_u64(base % self.p, exp, self.p)
    }

    pub fn inv(&self, a: u64) -> u64 {
        let ar = a % self.p;
        assert!(ar != 0, "PrimeField::inv division by zero (p={})", self.p);
        self.pow(ar, self.p - 2)
    }

    /// Find a primitive `order`-th root of unity in F_p, verifying exact multiplicative order.
    pub fn primitive_root_of_unity(&self, order: usize) -> u64 {
        let ord = order as u64;
        assert!(
            ord >= 2 && (self.p - 1) % ord == 0,
            "order {order} does not divide p-1 for p={}",
            self.p
        );
        let exp = (self.p - 1) / ord;
        // Distinct prime factors of `ord`.
        let mut factors = Vec::new();
        let mut rem = ord;
        let mut d = 2u64;
        while d * d <= rem {
            if rem % d == 0 {
                factors.push(d);
                while rem % d == 0 {
                    rem /= d;
                }
            }
            d += 1;
        }
        if rem > 1 {
            factors.push(rem);
        }

        for base in 2..self.p {
            let cand = self.pow(base, exp);
            if cand == 0 || self.pow(cand, ord) != 1 {
                continue;
            }
            if factors.iter().all(|&f| self.pow(cand, ord / f) != 1) {
                // Direct exhaustive check of exact order (small order <= 200).
                let mut cur = cand;
                let mut exact = true;
                for _ in 1..order {
                    if cur == 1 {
                        exact = false;
                        break;
                    }
                    cur = self.mul_red(cur, cand);
                }
                if exact && cur == 1 {
                    return cand;
                }
            }
        }
        panic!(
            "no primitive {order}-th root of unity found mod {}",
            self.p
        );
    }

    pub fn random_elem(&self, rng: &mut SplitMix64) -> u64 {
        // Uniform in [0, p) via rejection sampling.
        let p = self.p;
        let threshold = u64::MAX - (u64::MAX % p);
        loop {
            let v = rng.next_u64();
            if v < threshold {
                return v % p;
            }
        }
    }

    pub fn random_matrix(&self, n: usize, rng: &mut SplitMix64) -> Vec<Vec<u64>> {
        (0..n)
            .map(|_| (0..n).map(|_| self.random_elem(rng)).collect())
            .collect()
    }

    pub fn mat_identity(&self, n: usize) -> Vec<Vec<u64>> {
        let mut out = vec![vec![0u64; n]; n];
        for (i, row) in out.iter_mut().enumerate() {
            row[i] = 1;
        }
        out
    }

    pub fn mat_reduce(&self, a: &[Vec<u64>]) -> Vec<Vec<u64>> {
        a.iter()
            .map(|row| row.iter().map(|&v| v % self.p).collect())
            .collect()
    }

    pub fn mat_add(&self, a: &[Vec<u64>], b: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let rows = a.len();
        let cols = if rows == 0 { 0 } else { a[0].len() };
        let mut out = vec![vec![0u64; cols]; rows];
        for r in 0..rows {
            for c in 0..cols {
                out[r][c] = self.add(a[r][c], b[r][c]);
            }
        }
        out
    }

    pub fn mat_sub(&self, a: &[Vec<u64>], b: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let rows = a.len();
        let cols = if rows == 0 { 0 } else { a[0].len() };
        let mut out = vec![vec![0u64; cols]; rows];
        for r in 0..rows {
            for c in 0..cols {
                out[r][c] = self.sub(a[r][c], b[r][c]);
            }
        }
        out
    }

    pub fn mat_scale(&self, a: &[Vec<u64>], s: u64) -> Vec<Vec<u64>> {
        let sr = s % self.p;
        a.iter()
            .map(|row| row.iter().map(|&v| self.mul_red(v % self.p, sr)).collect())
            .collect()
    }

    pub fn mat_mul(&self, a: &[Vec<u64>], b: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let rows = a.len();
        let inner = if rows == 0 { 0 } else { a[0].len() };
        let cols = if b.is_empty() { 0 } else { b[0].len() };
        let ar = self.mat_reduce(a);
        let br = self.mat_reduce(b);
        let mut out = vec![vec![0u64; cols]; rows];
        for r in 0..rows {
            for k in 0..inner {
                let aik = ar[r][k];
                if aik == 0 {
                    continue;
                }
                for c in 0..cols {
                    let prod = self.mul_red(aik, br[k][c]);
                    out[r][c] = self.add_red(out[r][c], prod);
                }
            }
        }
        out
    }

    pub fn mat_comm(&self, a: &[Vec<u64>], b: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let ab = self.mat_mul(a, b);
        let ba = self.mat_mul(b, a);
        self.mat_sub(&ab, &ba)
    }

    pub fn mat_vec(&self, a: &[Vec<u64>], v: &[u64]) -> Vec<u64> {
        let rows = a.len();
        let cols = v.len();
        let mut out = vec![0u64; rows];
        for r in 0..rows {
            let mut acc = 0u64;
            for c in 0..cols {
                let prod = self.mul(a[r][c], v[c]);
                acc = self.add_red(acc, prod);
            }
            out[r] = acc;
        }
        out
    }

    pub fn mat_trace(&self, a: &[Vec<u64>]) -> u64 {
        let mut acc = 0u64;
        for (i, row) in a.iter().enumerate() {
            acc = self.add_red(acc, row[i] % self.p);
        }
        acc
    }

    /// Exact rank over F_p by Gaussian elimination.
    /// Reduces all input entries modulo p before any zero test or row operation.
    pub fn rank(&self, mat: &[Vec<u64>]) -> usize {
        let rows = mat.len();
        if rows == 0 {
            return 0;
        }
        let cols = mat[0].len();
        let mut a = self.mat_reduce(mat);
        let mut r = 0usize;
        for c in 0..cols {
            if r == rows {
                break;
            }
            let Some(piv) = (r..rows).find(|&i| a[i][c] != 0) else {
                continue;
            };
            if piv != r {
                a.swap(r, piv);
            }
            let inv_piv = self.inv(a[r][c]);
            let (head, tail) = a.split_at_mut(r + 1);
            let prow = &head[r];
            for row in tail.iter_mut() {
                let entry = row[c];
                if entry == 0 {
                    continue;
                }
                let factor = self.mul_red(entry, inv_piv);
                row[c] = 0;
                for j in (c + 1)..cols {
                    let sub_term = self.mul_red(factor, prow[j]);
                    row[j] = self.sub_red(row[j], sub_term);
                }
            }
            r += 1;
        }
        r
    }

    /// Exact determinant over F_p. Reduces all entries modulo p on entry.
    pub fn det(&self, mat: &[Vec<u64>]) -> u64 {
        let n = mat.len();
        if n == 0 {
            return 1;
        }
        let mut a = self.mat_reduce(mat);
        let mut det = 1u64;
        let mut sign_neg = false;
        for col in 0..n {
            let Some(piv) = (col..n).find(|&r| a[r][col] != 0) else {
                return 0;
            };
            if piv != col {
                a.swap(col, piv);
                sign_neg = !sign_neg;
            }
            let pv = a[col][col];
            det = self.mul_red(det, pv);
            let inv_pv = self.inv(pv);
            let (head, tail) = a.split_at_mut(col + 1);
            let prow = &head[col];
            for row in tail.iter_mut() {
                let entry = row[col];
                if entry == 0 {
                    continue;
                }
                let factor = self.mul_red(entry, inv_pv);
                row[col] = 0;
                for c in (col + 1)..n {
                    let sub_term = self.mul_red(factor, prow[c]);
                    row[c] = self.sub_red(row[c], sub_term);
                }
            }
        }
        if sign_neg {
            self.neg(det)
        } else {
            det
        }
    }

    /// Exact matrix inverse over F_p via Gauss-Jordan elimination. Reduces all entries on entry.
    pub fn invert(&self, mat: &[Vec<u64>]) -> Option<Vec<Vec<u64>>> {
        let n = mat.len();
        let mut a = self.mat_reduce(mat);
        let mut inv = self.mat_identity(n);
        for col in 0..n {
            let piv = (col..n).find(|&r| a[r][col] != 0)?;
            if piv != col {
                a.swap(col, piv);
                inv.swap(col, piv);
            }
            let inv_pv = self.inv(a[col][col]);
            for c in col..n {
                a[col][c] = self.mul_red(a[col][c], inv_pv);
            }
            for c in 0..n {
                inv[col][c] = self.mul_red(inv[col][c], inv_pv);
            }
            for r in 0..n {
                if r == col {
                    continue;
                }
                let factor = a[r][col];
                if factor == 0 {
                    continue;
                }
                a[r][col] = 0;
                for c in (col + 1)..n {
                    let sub_term = self.mul_red(factor, a[col][c]);
                    a[r][c] = self.sub_red(a[r][c], sub_term);
                }
                for c in 0..n {
                    let sub_term = self.mul_red(factor, inv[col][c]);
                    inv[r][c] = self.sub_red(inv[r][c], sub_term);
                }
            }
        }
        Some(inv)
    }

    /// Solve square linear system `A x = b` over F_p. Reduces all entries on entry.
    /// Returns `None` if `A` is singular.
    pub fn solve(&self, mat: &[Vec<u64>], rhs: &[u64]) -> Option<Vec<u64>> {
        let n = mat.len();
        assert_eq!(rhs.len(), n);
        let mut a = self.mat_reduce(mat);
        let mut b: Vec<u64> = rhs.iter().map(|&v| v % self.p).collect();
        for col in 0..n {
            let piv = (col..n).find(|&r| a[r][col] != 0)?;
            if piv != col {
                a.swap(col, piv);
                b.swap(col, piv);
            }
            let inv_pv = self.inv(a[col][col]);
            let bcol = b[col];
            let (head, tail) = a.split_at_mut(col + 1);
            let prow = &head[col];
            for (offset, row) in tail.iter_mut().enumerate() {
                let entry = row[col];
                if entry == 0 {
                    continue;
                }
                let factor = self.mul_red(entry, inv_pv);
                row[col] = 0;
                for c in (col + 1)..n {
                    let sub_term = self.mul_red(factor, prow[c]);
                    row[c] = self.sub_red(row[c], sub_term);
                }
                let r_idx = col + 1 + offset;
                let sub_b = self.mul_red(factor, bcol);
                b[r_idx] = self.sub_red(b[r_idx], sub_b);
            }
        }
        // Back substitution.
        let mut x = vec![0u64; n];
        for r in (0..n).rev() {
            let mut sum = b[r];
            for c in (r + 1)..n {
                let term = self.mul_red(a[r][c], x[c]);
                sum = self.sub_red(sum, term);
            }
            x[r] = self.mul_red(sum, self.inv(a[r][r]));
        }
        Some(x)
    }
}

// ---------------------------------------------------------------------------
// Shared block / basis helpers for the common setting.
// ---------------------------------------------------------------------------

fn read_block(mat: &[Vec<u64>], set_i: &[usize], set_j: &[usize]) -> Vec<Vec<u64>> {
    let m = set_i.len();
    assert_eq!(m, set_j.len());
    let mut out = vec![vec![0u64; m]; m];
    for (r, &i) in set_i.iter().enumerate() {
        for (c, &j) in set_j.iter().enumerate() {
            out[r][c] = mat[i][j];
        }
    }
    out
}

fn embed_block(n: usize, rows: &[usize], cols: &[usize], block: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let mut out = vec![vec![0u64; n]; n];
    for (r, &ri) in rows.iter().enumerate() {
        for (c, &cj) in cols.iter().enumerate() {
            out[ri][cj] = block[r][c];
        }
    }
    out
}

fn flatten_sq(block: &[Vec<u64>]) -> Vec<u64> {
    let m = block.len();
    let mut out = Vec::with_capacity(m * m);
    for row in block {
        out.extend_from_slice(row);
    }
    out
}

fn unflatten_sq(m: usize, v: &[u64]) -> Vec<Vec<u64>> {
    assert_eq!(v.len(), m * m);
    (0..m).map(|r| v[r * m..(r + 1) * m].to_vec()).collect()
}

/// Verify the common-setting one-evaluation product for given basis `g`, `g_inv`,
/// index sets `I`, `J`, linear map `L_mat` (m^2 x m^2), and operator `lap`.
fn verify_one_eval_product(
    label: &str,
    f: &PrimeField,
    n: usize,
    g: &[Vec<u64>],
    g_inv: &[Vec<u64>],
    set_i: &[usize],
    set_j: &[usize],
    l_mat: &[Vec<u64>],
    lap: &impl Fn(&[Vec<u64>]) -> Vec<Vec<u64>>,
    x: &[Vec<u64>],
    y: &[Vec<u64>],
) -> Result<(), String> {
    let m = set_i.len();
    // Chat = Y on J x J.
    let c_hat = embed_block(n, set_j, set_j, y);
    let c_mat = f.mat_mul(&f.mat_mul(g, &c_hat), g_inv);
    let lap_c = lap(&c_mat);
    let hat_lap_c = f.mat_mul(&f.mat_mul(g_inv, &lap_c), g);
    let lap_c_ij = read_block(&hat_lap_c, set_i, set_j);

    // Solve L(D) = X - hat(Lap C)[I, J].
    let rhs = f.mat_sub(x, &lap_c_ij);
    let rhs_vec = flatten_sq(&rhs);
    let d_vec = f
        .solve(l_mat, &rhs_vec)
        .ok_or_else(|| format!("{label}: L is singular during one-evaluation solve"))?;
    let d_block = unflatten_sq(m, &d_vec);

    // Shat = Chat + D placed on (J, I).
    let d_hat = embed_block(n, set_j, set_i, &d_block);
    let s_hat = f.mat_add(&c_hat, &d_hat);
    let s_mat = f.mat_mul(&f.mat_mul(g, &s_hat), g_inv);
    let w_mat = lap(&s_mat);

    // P = S - (tr(S) / N) * I_N.
    let tr_s = f.mat_trace(&s_mat);
    let shift = f.mul(tr_s, f.inv(f.reduce(n as u64)));
    let mut p_mat = s_mat.clone();
    for i in 0..n {
        p_mat[i][i] = f.sub(p_mat[i][i], shift);
    }

    // Check Lap(P) == W and tr(P) == 0.
    let lap_p = lap(&p_mat);
    if lap_p != w_mat {
        return Err(format!("{label}: Lap(P) != W"));
    }
    let tr_p = f.mat_trace(&p_mat);
    if tr_p != 0 {
        return Err(format!("{label}: tr(P) = {tr_p} != 0"));
    }

    // Check minus the (I, J) block of hat([P, W]) equals X * Y.
    let comm = f.mat_comm(&p_mat, &w_mat);
    let hat_comm = f.mat_mul(&f.mat_mul(g_inv, &comm), g);
    let neg_ij = f.mat_scale(&read_block(&hat_comm, set_i, set_j), f.neg(1));
    let expected = f.mat_mul(x, y);
    if neg_ij != expected {
        return Err(format!("{label}: -hat([P, W])[I, J] != X * Y"));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Part (d): Torus double-commutator Laplacian.
// ---------------------------------------------------------------------------

/// Record of a prime retry if an expected full rank was not found at the primary prime.
#[derive(Clone, Debug)]
pub struct PrimeRetryRecord {
    pub context: String,
    pub primary_prime: u64,
    pub primary_rank: usize,
    pub secondary_prime: u64,
    pub secondary_rank: usize,
    pub expected_rank: usize,
}

#[derive(Clone, Debug)]
pub struct TorusPartDReport {
    pub n: usize,
    pub m: usize,
    pub prime: u64,
    pub basis_l_rank: usize,
    pub expected_basis_l_rank: usize,
    pub std_l_rank: Option<usize>,
    pub odd_diagonals_checked: usize,
    pub eval_trials: usize,
    pub retries: Vec<PrimeRetryRecord>,
}

/// Sparse application of Lap W = [U, [U^-1, W]] + [V, [V^-1, W]]
/// = 4 W - U W U^-1 - U^-1 W U - V W V^-1 - V^-1 W V.
fn lap_torus_sparse(f: &PrimeField, q_pows: &[u64], w: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let n = w.len();
    let mut out = vec![vec![0u64; n]; n];
    for i in 0..n {
        let im1 = if i == 0 { n - 1 } else { i - 1 };
        let ip1 = if i + 1 == n { 0 } else { i + 1 };
        for j in 0..n {
            let jm1 = if j == 0 { n - 1 } else { j - 1 };
            let jp1 = if j + 1 == n { 0 } else { j + 1 };
            let d_ij = if i >= j { i - j } else { n + i - j };
            let d_ji = if d_ij == 0 { 0 } else { n - d_ij };

            let w_ij = w[i][j] % f.p;
            let four_w = f.mul_red(4 % f.p, w_ij);
            let u_term = f.mul_red(f.add_red(q_pows[d_ij], q_pows[d_ji]), w_ij);
            let v_term = f.add_red(w[im1][jm1] % f.p, w[ip1][jp1] % f.p);
            let t1 = f.sub_red(four_w, u_term);
            out[i][j] = f.sub_red(t1, v_term);
        }
    }
    out
}

/// Build the m^2 x m^2 matrix of L directly from conjugation `g^-1 Lap(g E_{J[a], I[b]} g^-1) g`
/// restricted to `(I, J)`.
fn build_l_by_conjugation(
    f: &PrimeField,
    n: usize,
    g: &[Vec<u64>],
    g_inv: &[Vec<u64>],
    set_i: &[usize],
    set_j: &[usize],
    lap: &impl Fn(&[Vec<u64>]) -> Vec<Vec<u64>>,
) -> Vec<Vec<u64>> {
    let m = set_i.len();
    let dim = m * m;
    let mut l_mat = vec![vec![0u64; dim]; dim];
    let mut a_mat = vec![vec![0u64; n]; n];
    let mut tmp = vec![vec![0u64; n]; m];

    for a in 0..m {
        let ja = set_j[a];
        for b in 0..m {
            let ib = set_i[b];
            // A = g * E_{ja, ib} * g_inv = col_ja(g) * row_ib(g_inv).
            for r in 0..n {
                let g_r = g[r][ja];
                if g_r == 0 {
                    for c in 0..n {
                        a_mat[r][c] = 0;
                    }
                } else {
                    for c in 0..n {
                        a_mat[r][c] = f.mul_red(g_r, g_inv[ib][c]);
                    }
                }
            }
            let lap_a = lap(&a_mat);
            // tmp[u][k] = (g_inv[I[u], :] * lap_a[:, k])
            for u in 0..m {
                let iu = set_i[u];
                for k in 0..n {
                    tmp[u][k] = 0;
                }
                for l in 0..n {
                    let ginv_ul = g_inv[iu][l];
                    if ginv_ul == 0 {
                        continue;
                    }
                    let lap_l = &lap_a[l];
                    let tmp_u = &mut tmp[u];
                    for k in 0..n {
                        let prod = f.mul_red(ginv_ul, lap_l[k]);
                        tmp_u[k] = f.add_red(tmp_u[k], prod);
                    }
                }
            }
            // Output block (u, v) = sum_k tmp[u][k] * g[k][J[v]].
            let col_idx = a * m + b;
            for u in 0..m {
                let tmp_u = &tmp[u];
                for v in 0..m {
                    let jv = set_j[v];
                    let mut acc = 0u64;
                    for k in 0..n {
                        let prod = f.mul_red(tmp_u[k], g[k][jv]);
                        acc = f.add_red(acc, prod);
                    }
                    l_mat[u * m + v][col_idx] = acc;
                }
            }
        }
    }
    l_mat
}

fn check_torus_part_d_at_prime(
    n: usize,
    p: u64,
    eval_trials: usize,
    seed: u64,
) -> Result<(TorusPartDReport, bool), String> {
    assert!(n >= 4 && n % 2 == 0, "Part (d) requires even N >= 4");
    let m = n / 2;
    let f = PrimeField::new(p);
    let zeta = f.primitive_root_of_unity(2 * n);
    let lambda = zeta;
    if f.pow(lambda, n as u64) != f.neg(1) {
        return Err(format!("torus(d) N={n} p={p}: lambda^N != -1"));
    }
    let q = f.mul(zeta, zeta);
    let mut q_pows = Vec::with_capacity(n);
    let mut cur = 1u64;
    for _ in 0..n {
        q_pows.push(cur);
        cur = f.mul(cur, q);
    }
    if cur != 1 {
        return Err(format!("torus(d) N={n} p={p}: q^N != 1"));
    }
    let q_inv = f.inv(q);

    // Explicit U, U^-1, V, V^-1 matrices.
    let mut u_mat = vec![vec![0u64; n]; n];
    let mut u_inv_mat = vec![vec![0u64; n]; n];
    let mut v_mat = vec![vec![0u64; n]; n];
    let mut v_inv_mat = vec![vec![0u64; n]; n];
    for i in 0..n {
        u_mat[i][i] = q_pows[i];
        u_inv_mat[i][i] = q_pows[(n - i) % n];
        v_mat[(i + 1) % n][i] = 1;
        v_inv_mat[(i + n - 1) % n][i] = 1;
    }

    // Verify UV = qVU and Lap(I) = 0 using dense double commutators.
    let uv = f.mat_mul(&u_mat, &v_mat);
    let qvu = f.mat_scale(&f.mat_mul(&v_mat, &u_mat), q);
    if uv != qvu {
        return Err(format!("torus(d) N={n}: UV != qVU"));
    }
    let lap_dense = |w: &[Vec<u64>]| -> Vec<Vec<u64>> {
        let cu = f.mat_comm(&u_mat, &f.mat_comm(&u_inv_mat, w));
        let cv = f.mat_comm(&v_mat, &f.mat_comm(&v_inv_mat, w));
        f.mat_add(&cu, &cv)
    };
    let id_n = f.mat_identity(n);
    let lap_id = lap_dense(&id_n);
    if lap_id != vec![vec![0u64; n]; n] {
        return Err(format!("torus(d) N={n}: Lap(I) != 0"));
    }

    // d.1: f_0 with (f_0)_i = lambda^i * q^{-i(i-1)/2}, check U V^-1 f_0 = lambda f_0, and basis f_k = V^k f_0.
    let mut f0 = vec![0u64; n];
    for i in 0..n {
        let lam_i = f.pow(lambda, i as u64);
        let tri = ((i * i.saturating_sub(1)) / 2) as u64;
        let q_fac = f.pow(q_inv, tri);
        f0[i] = f.mul(lam_i, q_fac);
    }
    let u_vinv_f0 = f.mat_vec(&u_mat, &f.mat_vec(&v_inv_mat, &f0));
    let lam_f0: Vec<u64> = f0.iter().map(|&x| f.mul(lambda, x)).collect();
    if u_vinv_f0 != lam_f0 {
        return Err(format!("torus(d) N={n} p={p}: U V^-1 f_0 != lambda f_0"));
    }

    // Basis matrix g with column k = f_k = V^k f_0.
    let mut g = vec![vec![0u64; n]; n];
    let mut fk = f0.clone();
    for k in 0..n {
        for r in 0..n {
            g[r][k] = fk[r];
        }
        // Also check U V^-1 f_k = lambda q^k f_k.
        let lhs_k = f.mat_vec(&u_mat, &f.mat_vec(&v_inv_mat, &fk));
        let eig_k = f.mul(lambda, q_pows[k]);
        let rhs_k: Vec<u64> = fk.iter().map(|&x| f.mul(eig_k, x)).collect();
        if lhs_k != rhs_k {
            return Err(format!("torus(d) N={n} p={p}: U V^-1 f_{k} != lambda q^{k} f_{k}"));
        }
        fk = f.mat_vec(&v_mat, &fk);
    }
    let Some(g_inv) = f.invert(&g) else {
        return Ok((
            TorusPartDReport {
                n,
                m,
                prime: p,
                basis_l_rank: 0,
                expected_basis_l_rank: if n % 4 == 0 { m * m } else { (m - 1) * (m - 1) },
                std_l_rank: None,
                odd_diagonals_checked: 0,
                eval_trials: 0,
                retries: Vec::new(),
            },
            false,
        ));
    };
    if f.mat_mul(&g, &g_inv) != id_n {
        return Err(format!("torus(d) N={n}: g * g^-1 != I"));
    }

    // d.2: Random matrix check of hat(Lap A) formula via dense double-commutator definition.
    let mut rng = SplitMix64::new(seed);
    let rand_a = f.random_matrix(n, &mut rng);
    let lap_a_dense = lap_dense(&rand_a);
    let lap_a_sparse = lap_torus_sparse(&f, &q_pows, &rand_a);
    if lap_a_dense != lap_a_sparse {
        return Err(format!("torus(d) N={n}: sparse Lap != dense double-commutator Lap"));
    }
    let a_hat = f.mat_mul(&f.mat_mul(&g_inv, &rand_a), &g);
    let hat_lap_a = f.mat_mul(&f.mat_mul(&g_inv, &lap_a_dense), &g);
    for i in 0..n {
        let im1 = (i + n - 1) % n;
        let ip1 = (i + 1) % n;
        for j in 0..n {
            let jm1 = (j + n - 1) % n;
            let jp1 = (j + 1) % n;
            let d_ij = (i + n - j) % n;
            let d_ji = (j + n - i) % n;
            let c_minus = f.add(1, q_pows[d_ij]);
            let c_plus = f.add(1, q_pows[d_ji]);
            let expected = f.sub(
                f.sub(f.mul(4, a_hat[i][j]), f.mul(c_minus, a_hat[im1][jm1])),
                f.mul(c_plus, a_hat[ip1][jp1]),
            );
            if hat_lap_a[i][j] != expected {
                return Err(format!(
                    "torus(d) N={n} p={p}: d.2 formula mismatch at ({i},{j}): got {}, expected {expected}",
                    hat_lap_a[i][j]
                ));
            }
        }
    }

    // d.3: Rank of L in basis (f_k) on I = even, J = odd, and per-odd-diagonal determinant formula.
    let set_i: Vec<usize> = (0..m).map(|r| 2 * r).collect();
    let set_j: Vec<usize> = (0..m).map(|c| 2 * c + 1).collect();
    let lap_fn = |w: &[Vec<u64>]| lap_torus_sparse(&f, &q_pows, w);
    let l_mat = build_l_by_conjugation(&f, n, &g, &g_inv, &set_i, &set_j, &lap_fn);
    let basis_rank = f.rank(&l_mat);
    let expected_basis_rank = if n % 4 == 0 {
        m * m
    } else {
        (m - 1) * (m - 1)
    };

    // Check block-diagonal structure and determinant formula on each odd diagonal d = i - j mod N.
    for u in 0..m {
        for v in 0..m {
            let d_out = (set_i[u] + n - set_j[v]) % n;
            for a in 0..m {
                for b in 0..m {
                    let d_in = (set_j[a] + n - set_i[b]) % n;
                    if d_out != d_in && l_mat[u * m + v][a * m + b] != 0 {
                        return Err(format!(
                            "torus(d) N={n}: L couples distinct diagonals {d_in} -> {d_out}"
                        ));
                    }
                }
            }
        }
    }
    let mut odd_diags_checked = 0usize;
    for k in 0..m {
        let d = 2 * k + 1;
        let mut m_d = vec![vec![0u64; m]; m];
        for r in 0..m {
            let i_r = 2 * r;
            let j_r = (i_r + n - d) % n;
            assert!(j_r % 2 == 1);
            let v = (j_r - 1) / 2;
            for s in 0..m {
                let row_s = 2 * s + 1;
                let col_s = (row_s + n - d) % n;
                assert!(col_s % 2 == 0);
                let b = col_s / 2;
                m_d[r][s] = l_mat[r * m + v][s * m + b];
            }
        }
        let det_actual = f.det(&m_d);
        let c_minus = f.neg(f.add(1, q_pows[d]));
        let c_plus = f.neg(f.add(1, q_pows[(n - d) % n]));
        let det_formula = f.sub(
            f.pow(c_plus, m as u64),
            f.pow(f.neg(c_minus), m as u64),
        );
        if det_actual != det_formula {
            return Err(format!(
                "torus(d) N={n} p={p} d={d}: det {det_actual} != formula {det_formula}"
            ));
        }
        if n % 4 == 0 {
            let det_even = f.mul(2, f.pow(c_plus, m as u64));
            if det_formula != det_even || det_actual == 0 {
                return Err(format!(
                    "torus(d) N={n} p={p} d={d}: even-m det {det_actual} != 2*c_plus^m {det_even} or zero"
                ));
            }
        } else {
            if det_actual != 0 {
                return Err(format!(
                    "torus(d) N={n} p={p} d={d}: odd-m det expected 0, got {det_actual}"
                ));
            }
            if d == m && m_d != vec![vec![0u64; m]; m] {
                return Err(format!(
                    "torus(d) N={n} p={p}: central diagonal d=m={m} block expected zero"
                ));
            }
        }
        odd_diags_checked += 1;
    }

    if n % 4 == 0 {
        if basis_rank < m * m {
            return Ok((
                TorusPartDReport {
                    n,
                    m,
                    prime: p,
                    basis_l_rank: basis_rank,
                    expected_basis_l_rank: expected_basis_rank,
                    std_l_rank: None,
                    odd_diagonals_checked: odd_diags_checked,
                    eval_trials: 0,
                    retries: Vec::new(),
                },
                false,
            ));
        }
        // d.4: One-evaluation product in basis (f_k).
        for t in 0..eval_trials {
            let x = f.random_matrix(m, &mut rng);
            let y = f.random_matrix(m, &mut rng);
            verify_one_eval_product(
                &format!("torus(d.4) N={n} trial={t}"),
                &f,
                n,
                &g,
                &g_inv,
                &set_i,
                &set_j,
                &l_mat,
                &lap_fn,
                &x,
                &y,
            )?;
        }
        Ok((
            TorusPartDReport {
                n,
                m,
                prime: p,
                basis_l_rank: basis_rank,
                expected_basis_l_rank: expected_basis_rank,
                std_l_rank: None,
                odd_diagonals_checked: odd_diags_checked,
                eval_trials,
                retries: Vec::new(),
            },
            true,
        ))
    } else {
        // N = 2 mod 4: check exact rank (m-1)^2 in basis (f_k).
        if basis_rank != expected_basis_rank {
            return Err(format!(
                "torus(d.3) N={n} p={p}: basis rank {basis_rank} != expected {expected_basis_rank}"
            ));
        }
        // d.5: In standard basis g = I_N, L has rank m^2 and one-evaluation product holds.
        let l_std = build_l_by_conjugation(&f, n, &id_n, &id_n, &set_i, &set_j, &lap_fn);
        let std_rank = f.rank(&l_std);
        if std_rank < m * m {
            return Ok((
                TorusPartDReport {
                    n,
                    m,
                    prime: p,
                    basis_l_rank: basis_rank,
                    expected_basis_l_rank: expected_basis_rank,
                    std_l_rank: Some(std_rank),
                    odd_diagonals_checked: odd_diags_checked,
                    eval_trials: 0,
                    retries: Vec::new(),
                },
                false,
            ));
        }
        for t in 0..eval_trials {
            let x = f.random_matrix(m, &mut rng);
            let y = f.random_matrix(m, &mut rng);
            verify_one_eval_product(
                &format!("torus(d.5) N={n} trial={t}"),
                &f,
                n,
                &id_n,
                &id_n,
                &set_i,
                &set_j,
                &l_std,
                &lap_fn,
                &x,
                &y,
            )?;
        }
        Ok((
            TorusPartDReport {
                n,
                m,
                prime: p,
                basis_l_rank: basis_rank,
                expected_basis_l_rank: expected_basis_rank,
                std_l_rank: Some(std_rank),
                odd_diagonals_checked: odd_diags_checked,
                eval_trials,
                retries: Vec::new(),
            },
            true,
        ))
    }
}

/// Check Part (d) for all even N in `n_min..=n_max`, retrying with a second prime if
/// an expected full rank ever falls short.
pub fn check_torus_part_d(
    n_min: usize,
    n_max: usize,
    eval_trials: usize,
) -> Result<Vec<TorusPartDReport>, String> {
    assert!(n_min >= 4 && n_min % 2 == 0 && n_max >= n_min && n_max % 2 == 0);
    let mut reports = Vec::new();
    for n in (n_min..=n_max).step_by(2) {
        let p1 = next_prime_one_mod((2 * n) as u64, 1_000_000_000);
        let seed = 0xD013_0000_0000_0000u64 ^ (n as u64);
        let (rep1, ok1) = check_torus_part_d_at_prime(n, p1, eval_trials, seed)?;
        if ok1 {
            reports.push(rep1);
        } else {
            let p2 = next_prime_one_mod((2 * n) as u64, p1);
            let (mut rep2, ok2) = check_torus_part_d_at_prime(n, p2, eval_trials, seed)?;
            let m = n / 2;
            let primary_rank = if n % 4 == 0 {
                rep1.basis_l_rank
            } else {
                rep1.std_l_rank.unwrap_or(0)
            };
            let secondary_rank = if n % 4 == 0 {
                rep2.basis_l_rank
            } else {
                rep2.std_l_rank.unwrap_or(0)
            };
            let record = PrimeRetryRecord {
                context: format!("torus(d) N={n}"),
                primary_prime: p1,
                primary_rank,
                secondary_prime: p2,
                secondary_rank,
                expected_rank: m * m,
            };
            if !ok2 {
                return Err(format!(
                    "torus(d) N={n}: full rank {} not reached at p1={p1} (rank {primary_rank}) or p2={p2} (rank {secondary_rank})",
                    m * m
                ));
            }
            rep2.retries.push(record);
            reports.push(rep2);
        }
    }
    Ok(reports)
}

// ---------------------------------------------------------------------------
// Part (e): Sphere Hoppe-Yau Laplacian.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct SpherePartEReport {
    pub n: usize,
    pub m: usize,
    pub prime: u64,
    pub eps_checked: usize,
    pub eps_full_rank: usize,
    pub first_order_pairs: usize,
    pub eval_eps_label: &'static str,
    pub eval_trials: usize,
    pub retries: Vec<PrimeRetryRecord>,
}

struct SpinOpsMod {
    n: usize,
    s3_diag: Vec<u64>,
    sminus_super: Vec<u64>,
    casimir_2: u64,
    s3_mat: Vec<Vec<u64>>,
    splus_mat: Vec<Vec<u64>>,
    sminus_mat: Vec<Vec<u64>>,
}

impl SpinOpsMod {
    fn new(f: &PrimeField, n: usize) -> Result<Self, String> {
        let s = f.from_frac((n - 1) as i64, 2);
        let casimir_2 = f.mul(2, f.mul(s, f.add(s, 1)));
        let mut s3_diag = vec![0u64; n];
        let mut sminus_super = vec![0u64; n - 1];
        let mut s3_mat = vec![vec![0u64; n]; n];
        let mut splus_mat = vec![vec![0u64; n]; n];
        let mut sminus_mat = vec![vec![0u64; n]; n];

        for i in 0..n {
            let val = f.sub(f.reduce(i as u64), s);
            s3_diag[i] = val;
            s3_mat[i][i] = val;
        }
        for i in 0..(n - 1) {
            splus_mat[i + 1][i] = 1;
            let sm = f.reduce(((i + 1) * (n - 1 - i)) as u64);
            sminus_super[i] = sm;
            sminus_mat[i][i + 1] = sm;
        }

        // Assert su(2) commutation relations.
        if f.mat_comm(&s3_mat, &splus_mat) != splus_mat {
            return Err(format!("sphere(e) N={n}: [S3, S+] != S+"));
        }
        if f.mat_comm(&s3_mat, &sminus_mat) != f.mat_scale(&sminus_mat, f.neg(1)) {
            return Err(format!("sphere(e) N={n}: [S3, S-] != -S-"));
        }
        if f.mat_comm(&splus_mat, &sminus_mat) != f.mat_scale(&s3_mat, 2) {
            return Err(format!("sphere(e) N={n}: [S+, S-] != 2 S3"));
        }

        Ok(Self {
            n,
            s3_diag,
            sminus_super,
            casimir_2,
            s3_mat,
            splus_mat,
            sminus_mat,
        })
    }

    fn lap_dense(&self, f: &PrimeField, w: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let t0 = f.mat_scale(w, self.casimir_2);
        let t3 = f.mat_scale(
            &f.mat_mul(&f.mat_mul(&self.s3_mat, w), &self.s3_mat),
            2,
        );
        let tpm = f.mat_mul(&f.mat_mul(&self.splus_mat, w), &self.sminus_mat);
        let tmp = f.mat_mul(&f.mat_mul(&self.sminus_mat, w), &self.splus_mat);
        f.mat_sub(&f.mat_sub(&f.mat_sub(&t0, &t3), &tpm), &tmp)
    }

    /// Sparse O(N^2) application of Lap W = 2s(s+1)W - 2 S3 W S3 - S+ W S- - S- W S+.
    fn lap_sparse(&self, f: &PrimeField, w: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let n = self.n;
        let mut out = vec![vec![0u64; n]; n];
        for i in 0..n {
            let s3_i = self.s3_diag[i];
            for j in 0..n {
                let s3_j = self.s3_diag[j];
                // Diagonal term: (2s(s+1) - 2 s3_i s3_j) W[i][j].
                let diag_coeff =
                    f.sub_red(self.casimir_2, f.mul_red(2, f.mul_red(s3_i, s3_j)));
                let mut acc = f.mul_red(diag_coeff, w[i][j] % f.p);
                // -(S+ W S-)[i][j]: S+[i, i-1] = 1, S-[j-1, j] = sminus_super[j-1].
                if i > 0 && j > 0 {
                    let term = f.mul_red(w[i - 1][j - 1] % f.p, self.sminus_super[j - 1]);
                    acc = f.sub_red(acc, term);
                }
                // -(S- W S+)[i][j]: S-[i, i+1] = sminus_super[i], S+[j+1, j] = 1.
                if i + 1 < n && j + 1 < n {
                    let term = f.mul_red(self.sminus_super[i], w[i + 1][j + 1] % f.p);
                    acc = f.sub_red(acc, term);
                }
                out[i][j] = acc;
            }
        }
        out
    }
}

/// Evaluate `v(t) = exp(t S_-) e_{N-1}` and its formal derivative `v'(t)`
/// from the polynomial coefficients `c_k = (1/k!) S_-^k e_{N-1}`.
fn build_v_poly_coeffs(f: &PrimeField, ops: &SpinOpsMod) -> Result<Vec<Vec<u64>>, String> {
    let n = ops.n;
    let mut coeffs = Vec::with_capacity(n);
    let mut cur = vec![0u64; n];
    cur[n - 1] = 1;
    coeffs.push(cur.clone());
    for k in 1..n {
        let next_raw = f.mat_vec(&ops.sminus_mat, &cur);
        let inv_k = f.inv(f.reduce(k as u64));
        cur = next_raw.iter().map(|&v| f.mul(v, inv_k)).collect();
        coeffs.push(cur.clone());
    }
    // Check S_-^N e_{N-1} == 0.
    let should_zero = f.mat_vec(&ops.sminus_mat, &cur);
    if should_zero.iter().any(|&v| v != 0) {
        return Err(format!("sphere(e) N={n}: S_-^N e_{{N-1}} != 0"));
    }
    Ok(coeffs)
}

fn eval_v_and_dv(f: &PrimeField, coeffs: &[Vec<u64>], t: u64) -> (Vec<u64>, Vec<u64>) {
    let n = coeffs.len();
    let tr = t % f.p;
    let mut v = vec![0u64; n];
    let mut dv = vec![0u64; n];
    let mut t_pow = 1u64;
    for ck in coeffs.iter() {
        for r in 0..n {
            let term = f.mul_red(ck[r], t_pow);
            v[r] = f.add_red(v[r], term);
        }
        t_pow = f.mul_red(t_pow, tr);
    }
    let mut t_pow_d = 1u64;
    for k in 1..n {
        let k_mod = f.reduce(k as u64);
        let scale = f.mul_red(k_mod, t_pow_d);
        let ck = &coeffs[k];
        for r in 0..n {
            let term = f.mul_red(ck[r], scale);
            dv[r] = f.add_red(dv[r], term);
        }
        t_pow_d = f.mul_red(t_pow_d, tr);
    }
    (v, dv)
}

fn poly_mul_linear(f: &PrimeField, poly: &[u64], root: u64) -> Vec<u64> {
    let neg_r = f.neg(root);
    let mut out = vec![0u64; poly.len() + 1];
    for (i, &c) in poly.iter().enumerate() {
        let t0 = f.mul(c, neg_r);
        out[i] = f.add(out[i], t0);
        out[i + 1] = f.add(out[i + 1], c);
    }
    out
}

fn poly_deriv(f: &PrimeField, poly: &[u64]) -> Vec<u64> {
    if poly.len() <= 1 {
        return vec![0];
    }
    (1..poly.len())
        .map(|k| f.mul(f.reduce(k as u64), poly[k]))
        .collect()
}

fn poly_eval(f: &PrimeField, poly: &[u64], x: u64) -> u64 {
    let xr = x % f.p;
    let mut acc = 0u64;
    for &c in poly.iter().rev() {
        acc = f.add_red(f.mul_red(acc, xr), c % f.p);
    }
    acc
}

/// Assemble basis matrix `g_eps`:
/// columns 0..m are v'(t_1)..v'(t_m);
/// columns m..2m are v(t_i) + eps * v'(t_{i+1}) (cyclically t_{m+1} = t_1).
fn build_sphere_basis(
    f: &PrimeField,
    v_nodes: &[Vec<u64>],
    dv_nodes: &[Vec<u64>],
    eps: u64,
) -> Vec<Vec<u64>> {
    let m = v_nodes.len();
    let n = 2 * m;
    let mut g = vec![vec![0u64; n]; n];
    for i in 0..m {
        let next_i = (i + 1) % m;
        for r in 0..n {
            g[r][i] = dv_nodes[i][r];
            g[r][m + i] = f.add(v_nodes[i][r], f.mul(eps, dv_nodes[next_i][r]));
        }
    }
    g
}

/// Build the m^2 x m^2 matrix of L_eps from the (I, J) blocks B_+, B_-, B_3 of hat(S_bullet):
/// L_eps(D) = -(B_+ D B_- + B_- D B_+ + 2 B_3 D B_3).
fn build_sphere_l_from_b_blocks(
    f: &PrimeField,
    b_plus: &[Vec<u64>],
    b_minus: &[Vec<u64>],
    b_3: &[Vec<u64>],
) -> Vec<Vec<u64>> {
    let m = b_plus.len();
    let dim = m * m;
    let mut l_mat = vec![vec![0u64; dim]; dim];
    for r in 0..m {
        for c in 0..m {
            let row_idx = r * m + c;
            for a in 0..m {
                let bp_ra = b_plus[r][a];
                let bm_ra = b_minus[r][a];
                let b3_ra = b_3[r][a];
                for b in 0..m {
                    let t1 = f.mul_red(bp_ra, b_minus[b][c]);
                    let t2 = f.mul_red(bm_ra, b_plus[b][c]);
                    let t3 = f.mul_red(2, f.mul_red(b3_ra, b_3[b][c]));
                    let sum = f.add_red(f.add_red(t1, t2), t3);
                    l_mat[row_idx][a * m + b] = f.neg(sum);
                }
            }
        }
    }
    l_mat
}

/// Evaluate rank of basis g_eps and L_eps for a single (N, eps) at prime `p`.
/// Returns `Ok(Some((rank, g_eps, g_eps_inv, l_eps)))` if g_eps is invertible,
/// or `Ok(None)` if g_eps is singular at `p`.
fn evaluate_sphere_eps_at_prime(
    f: &PrimeField,
    ops: &SpinOpsMod,
    v_nodes: &[Vec<u64>],
    dv_nodes: &[Vec<u64>],
    eps_num: i64,
    eps_den: i64,
    rng: &mut SplitMix64,
) -> Result<Option<(usize, Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>)>, String> {
    let n = ops.n;
    let m = n / 2;
    let set_i: Vec<usize> = (0..m).collect();
    let set_j: Vec<usize> = (m..n).collect();
    let eps = f.from_frac(eps_num, eps_den);
    let g_eps = build_sphere_basis(f, v_nodes, dv_nodes, eps);
    let Some(g_inv) = f.invert(&g_eps) else {
        return Ok(None);
    };

    // Compute B_bullet = (g^-1 S_bullet g)[I, J].
    let splus_hat = f.mat_mul(&f.mat_mul(&g_inv, &ops.splus_mat), &g_eps);
    let sminus_hat = f.mat_mul(&f.mat_mul(&g_inv, &ops.sminus_mat), &g_eps);
    let s3_hat = f.mat_mul(&f.mat_mul(&g_inv, &ops.s3_mat), &g_eps);
    let b_plus = read_block(&splus_hat, &set_i, &set_j);
    let b_minus = read_block(&sminus_hat, &set_i, &set_j);
    let b_3 = read_block(&s3_hat, &set_i, &set_j);

    let l_mat = build_sphere_l_from_b_blocks(f, &b_plus, &b_minus, &b_3);

    // Cross-check L_mat on a random D against full conjugation g^-1 Lap(g Ahat g^-1) g.
    let rand_d = f.random_matrix(m, rng);
    let a_hat = embed_block(n, &set_j, &set_i, &rand_d);
    let a_mat = f.mat_mul(&f.mat_mul(&g_eps, &a_hat), &g_inv);
    let lap_a = ops.lap_sparse(f, &a_mat);
    let hat_lap_a = f.mat_mul(&f.mat_mul(&g_inv, &lap_a), &g_eps);
    let expected_vec = flatten_sq(&read_block(&hat_lap_a, &set_i, &set_j));
    let got_vec = f.mat_vec(&l_mat, &flatten_sq(&rand_d));
    if got_vec != expected_vec {
        return Err(format!(
            "sphere(e) N={n} eps={eps_num}/{eps_den}: B-block L_eps disagrees with full conjugation"
        ));
    }

    let rank = f.rank(&l_mat);
    Ok(Some((rank, g_eps, g_inv, l_mat)))
}

/// Check Part (e) for all even N in `n_min..=n_max`.
pub fn check_sphere_part_e(
    n_min: usize,
    n_max: usize,
    eval_trials: usize,
) -> Result<Vec<SpherePartEReport>, String> {
    assert!(n_min >= 4 && n_min % 2 == 0 && n_max >= n_min && n_max % 2 == 0);
    let p1 = SPHERE_PRIME_PRIMARY;
    let p2 = prev_prime_below(p1);
    let f1 = PrimeField::new(p1);
    let f2 = PrimeField::new(p2);
    let mut reports = Vec::new();

    for n in (n_min..=n_max).step_by(2) {
        let m = n / 2;
        let ops = SpinOpsMod::new(&f1, n)?;
        let mut rng = SplitMix64::new(0xE013_0000_0000_0000u64 ^ (n as u64));

        // Verify Lap(I) == 0 and sparse Lap == dense Lap on a random matrix.
        let id_n = f1.mat_identity(n);
        if ops.lap_dense(&f1, &id_n) != vec![vec![0u64; n]; n] {
            return Err(format!("sphere(e) N={n}: Lap(I) != 0"));
        }
        let rand_w = f1.random_matrix(n, &mut rng);
        if ops.lap_sparse(&f1, &rand_w) != ops.lap_dense(&f1, &rand_w) {
            return Err(format!("sphere(e) N={n}: sparse Lap != dense Lap"));
        }

        // e.1: v(t), v'(t) relations at nodes t_i = i (i = 1..m).
        let coeffs = build_v_poly_coeffs(&f1, &ops)?;
        let mut t_nodes = Vec::with_capacity(m);
        let mut v_nodes = Vec::with_capacity(m);
        let mut dv_nodes = Vec::with_capacity(m);
        let s = f1.from_frac((n - 1) as i64, 2);
        let nm1 = f1.reduce((n - 1) as u64);
        for i in 1..=m {
            let ti = f1.reduce(i as u64);
            let (vi, dvi) = eval_v_and_dv(&f1, &coeffs, ti);

            // S_- v = v'.
            let sm_v = f1.mat_vec(&ops.sminus_mat, &vi);
            if sm_v != dvi {
                return Err(format!("sphere(e.1) N={n} t={i}: S_- v != v'"));
            }
            // S3 v = ((N-1)/2) v - t v'.
            let s3_v = f1.mat_vec(&ops.s3_mat, &vi);
            let rhs_s3: Vec<u64> = (0..n)
                .map(|r| f1.sub(f1.mul(s, vi[r]), f1.mul(ti, dvi[r])))
                .collect();
            if s3_v != rhs_s3 {
                return Err(format!("sphere(e.1) N={n} t={i}: S3 v != ((N-1)/2) v - t v'"));
            }
            // S_+ v = (N-1) t v - t^2 v'.
            let sp_v = f1.mat_vec(&ops.splus_mat, &vi);
            let ti_sq = f1.mul(ti, ti);
            let nm1_t = f1.mul(nm1, ti);
            let rhs_sp: Vec<u64> = (0..n)
                .map(|r| f1.sub(f1.mul(nm1_t, vi[r]), f1.mul(ti_sq, dvi[r])))
                .collect();
            if sp_v != rhs_sp {
                return Err(format!("sphere(e.1) N={n} t={i}: S_+ v != (N-1) t v - t^2 v'"));
            }

            t_nodes.push(ti);
            v_nodes.push(vi);
            dv_nodes.push(dvi);
        }

        // e.2: At eps = 0, L sends unit at (J_a, I_b) to (t_a - t_b)^2 times unit at (I_a, J_b)
        // and to nothing else; kernel is exactly the diagonal of D.
        let set_i: Vec<usize> = (0..m).collect();
        let set_j: Vec<usize> = (m..n).collect();
        let g0 = build_sphere_basis(&f1, &v_nodes, &dv_nodes, 0);
        let g0_inv = f1
            .invert(&g0)
            .ok_or_else(|| format!("sphere(e.2) N={n}: eps=0 basis is singular mod p={p1}"))?;
        let lap_fn = |w: &[Vec<u64>]| ops.lap_sparse(&f1, w);
        let l0 = build_l_by_conjugation(&f1, n, &g0, &g0_inv, &set_i, &set_j, &lap_fn);
        for a in 0..m {
            for b in 0..m {
                let col_idx = a * m + b;
                let diff = f1.sub(t_nodes[a], t_nodes[b]);
                let expected_diag = f1.mul(diff, diff);
                if (a == b && expected_diag != 0) || (a != b && expected_diag == 0) {
                    return Err(format!("sphere(e.2) N={n}: unexpected node collision at ({a},{b})"));
                }
                for r in 0..m {
                    for c in 0..m {
                        let got = l0[r * m + c][col_idx];
                        let want = if r == a && c == b { expected_diag } else { 0 };
                        if got != want {
                            return Err(format!(
                                "sphere(e.2) N={n}: L_0 unit ({a},{b}) at ({r},{c}) got {got}, expected {want}"
                            ));
                        }
                    }
                }
            }
        }

        // e.3: First-order formula phi_i(H_i v'(t_j)) = -(t_j - t_i)^2 * h_i''(t_j) != 0 for j != i.
        let mut first_order_pairs = 0usize;
        for i in 0..m {
            let ti = t_nodes[i];
            let ti_sq = f1.mul(ti, ti);
            let two_ti = f1.mul(2, ti);

            // Build h_i(t) = c_i (t - t_i) prod_{k != i} (t - t_k)^2.
            let mut denom = 1u64;
            for k in 0..m {
                if k == i {
                    continue;
                }
                let d = f1.sub(ti, t_nodes[k]);
                denom = f1.mul(denom, f1.mul(d, d));
            }
            let c_i = f1.inv(denom);
            let mut h_i = vec![f1.mul(c_i, f1.neg(ti)), c_i];
            for k in 0..m {
                if k == i {
                    continue;
                }
                h_i = poly_mul_linear(&f1, &h_i, t_nodes[k]);
                h_i = poly_mul_linear(&f1, &h_i, t_nodes[k]);
            }
            let h_i_d = poly_deriv(&f1, &h_i);
            let h_i_dd = poly_deriv(&f1, &h_i_d);

            // Sanity-check Hermite interpolation conditions of h_i.
            for k in 0..m {
                if poly_eval(&f1, &h_i, t_nodes[k]) != 0 {
                    return Err(format!("sphere(e.3) N={n}: h_{i}(t_{k}) != 0"));
                }
                let deriv_want = if k == i { 1 } else { 0 };
                if poly_eval(&f1, &h_i_d, t_nodes[k]) != deriv_want {
                    return Err(format!("sphere(e.3) N={n}: h'_{i}(t_{k}) != {deriv_want}"));
                }
            }

            // H_i = S_+ - t_i^2 S_- - 2 t_i S3.
            let h_op = f1.mat_sub(
                &f1.mat_sub(&ops.splus_mat, &f1.mat_scale(&ops.sminus_mat, ti_sq)),
                &f1.mat_scale(&ops.s3_mat, two_ti),
            );
            // Check H_i v(t_i) == 0.
            if f1.mat_vec(&h_op, &v_nodes[i]).iter().any(|&v| v != 0) {
                return Err(format!("sphere(e.3) N={n}: H_{i} v(t_{i}) != 0"));
            }

            for j in 0..m {
                if j == i {
                    continue;
                }
                let u = f1.mat_vec(&h_op, &dv_nodes[j]);
                // phi_i(u) is coordinate i in the eps=0 basis, i.e., row i of g0_inv dotted with u.
                let mut lhs = 0u64;
                for r in 0..n {
                    lhs = f1.add_red(lhs, f1.mul_red(g0_inv[i][r], u[r]));
                }
                let diff = f1.sub(t_nodes[j], ti);
                let diff_sq = f1.mul(diff, diff);
                let h_pp = poly_eval(&f1, &h_i_dd, t_nodes[j]);
                let rhs = f1.neg(f1.mul(diff_sq, h_pp));
                if rhs == 0 {
                    return Err(format!(
                        "sphere(e.3) N={n} (i={i},j={j}): RHS -(t_j-t_i)^2 h_i''(t_j) vanished"
                    ));
                }
                if lhs != rhs {
                    return Err(format!(
                        "sphere(e.3) N={n} (i={i},j={j}): phi_i(H_i v'(t_j)) = {lhs} != {rhs}"
                    ));
                }
                first_order_pairs += 1;
            }
        }

        // e.4: For eps in {1, 1/3, -2, 1/101}, basis is a basis and L has rank m^2.
        // If any expected full rank fails at p1, retry at p2 and report both.
        let mut retries = Vec::new();
        let mut eps_full_rank = 0usize;
        let mut eval_bundle: Option<(&'static str, Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>)> =
            None;

        for &(label, num, den) in &SPHERE_EPS_VALUES {
            let res1 = evaluate_sphere_eps_at_prime(
                &f1, &ops, &v_nodes, &dv_nodes, num, den, &mut rng,
            )?;
            let rank1 = match &res1 {
                Some((r, _, _, _)) => *r,
                None => 0,
            };
            if rank1 == m * m {
                eps_full_rank += 1;
                if eval_bundle.is_none() {
                    if let Some((_, g_e, g_e_inv, l_e)) = res1 {
                        eval_bundle = Some((label, g_e, g_e_inv, l_e));
                    }
                }
            } else {
                // Retry at secondary prime p2.
                let ops2 = SpinOpsMod::new(&f2, n)?;
                let coeffs2 = build_v_poly_coeffs(&f2, &ops2)?;
                let mut v2 = Vec::with_capacity(m);
                let mut dv2 = Vec::with_capacity(m);
                for i in 1..=m {
                    let (vi, dvi) = eval_v_and_dv(&f2, &coeffs2, f2.reduce(i as u64));
                    v2.push(vi);
                    dv2.push(dvi);
                }
                let res2 = evaluate_sphere_eps_at_prime(
                    &f2, &ops2, &v2, &dv2, num, den, &mut rng,
                )?;
                let rank2 = match &res2 {
                    Some((r, _, _, _)) => *r,
                    None => 0,
                };
                retries.push(PrimeRetryRecord {
                    context: format!("sphere(e.4) N={n} eps={label}"),
                    primary_prime: p1,
                    primary_rank: rank1,
                    secondary_prime: p2,
                    secondary_rank: rank2,
                    expected_rank: m * m,
                });
                if rank2 == m * m {
                    eps_full_rank += 1;
                } else {
                    return Err(format!(
                        "sphere(e.4) N={n} eps={label}: rank deficit at BOTH primes p1={p1} (rank {rank1}) and p2={p2} (rank {rank2}), expected {}",
                        m * m
                    ));
                }
            }
        }

        // e.5: One-evaluation product for random X, Y at the first full-rank eps (eps = 1).
        let (eval_label, g_e, g_e_inv, l_e) = eval_bundle.ok_or_else(|| {
            format!("sphere(e.5) N={n}: no full-rank eps available at primary prime p1={p1}")
        })?;
        for t in 0..eval_trials {
            let x = f1.random_matrix(m, &mut rng);
            let y = f1.random_matrix(m, &mut rng);
            verify_one_eval_product(
                &format!("sphere(e.5) N={n} eps={eval_label} trial={t}"),
                &f1,
                n,
                &g_e,
                &g_e_inv,
                &set_i,
                &set_j,
                &l_e,
                &lap_fn,
                &x,
                &y,
            )?;
        }

        reports.push(SpherePartEReport {
            n,
            m,
            prime: p1,
            eps_checked: SPHERE_EPS_VALUES.len(),
            eps_full_rank,
            first_order_pairs,
            eval_eps_label: eval_label,
            eval_trials,
            retries,
        });
    }

    Ok(reports)
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elimination_reports_rank_two_on_unreduced_3x3_inputs() {
        for &p in &[7u64, 101u64, 1_000_000_007u64, SPHERE_PRIME_PRIMARY] {
            let f = PrimeField::new(p);

            // Matrix 1: row 2 == row 0 + row 1 (mod p), but shifted by multiples of p so
            // entries are unreduced on input and rank over Z is 3.
            let m1 = vec![
                vec![1 + 2 * p, 2 + p, 3 + 3 * p],
                vec![4 + p, 5 + 2 * p, 6 + p],
                vec![5 + 3 * p, 7 + 4 * p, 9 + 5 * p],
            ];
            assert_eq!(
                f.rank(&m1),
                2,
                "unreduced rank-2 matrix m1 failed at p={p}"
            );
            assert_eq!(f.det(&m1), 0, "unreduced rank-2 matrix m1 det != 0 at p={p}");

            // Matrix 2: leading entry (0, 0) is an unreduced zero (3*p), and row 2 == row 0 + row 1 (mod p).
            let m2 = vec![
                vec![3 * p, 1 + p, 2 + 2 * p],
                vec![1 + p, 2 + 3 * p, 5 + p],
                vec![1 + 2 * p, 3 + 5 * p, 7 + 4 * p],
            ];
            assert_eq!(
                f.rank(&m2),
                2,
                "unreduced rank-2 matrix m2 (leading zero mod p) failed at p={p}"
            );
            assert_eq!(f.det(&m2), 0, "unreduced rank-2 matrix m2 det != 0 at p={p}");
        }

        // Also verify a full-rank-over-Q matrix with det = 14 drops rank mod 7
        // and recovers full rank mod 11 (illustrating why rank deficit mod one prime is inconclusive).
        let a = vec![vec![2, 0], vec![0, 7]];
        assert_eq!(PrimeField::new(7).rank(&a), 1);
        assert_eq!(PrimeField::new(11).rank(&a), 2);
    }

    #[test]
    fn primality_and_field_operations() {
        assert!(!is_prime_u64(0));
        assert!(!is_prime_u64(1));
        assert!(is_prime_u64(2));
        assert!(is_prime_u64(3));
        assert!(!is_prime_u64(561)); // Carmichael number
        assert!(!is_prime_u64(1729)); // Carmichael number
        assert!(is_prime_u64(SPHERE_PRIME_PRIMARY));
        let p2 = prev_prime_below(SPHERE_PRIME_PRIMARY);
        assert!(p2 < SPHERE_PRIME_PRIMARY && is_prime_u64(p2));

        let p = next_prime_one_mod(24, 1_000_000_000);
        assert_eq!((p - 1) % 24, 0);
        let f = PrimeField::new(p);
        let zeta = f.primitive_root_of_unity(24);
        assert_eq!(f.pow(zeta, 24), 1);
        assert_eq!(f.pow(zeta, 12), f.neg(1));

        // Unreduced solve & invert check.
        let a = vec![vec![2 + p, 1 + 2 * p], vec![3 + p, 5 + 3 * p]];
        let b = vec![4 + 2 * p, 11 + p];
        let x = f.solve(&a, &b).expect("2x2 nonsingular system");
        assert_eq!(f.mat_vec(&a, &x), vec![4, 11]);
        let a_inv = f.invert(&a).expect("2x2 invertible");
        assert_eq!(f.mat_mul(&a, &a_inv), f.mat_identity(2));
    }

    #[test]
    fn part_d_torus_small_even_ns() {
        let reps = check_torus_part_d(4, 12, 2).expect("Part (d) failed for N=4..12");
        assert_eq!(reps.len(), 5);
        for r in &reps {
            if r.n % 4 == 0 {
                assert_eq!(r.basis_l_rank, r.m * r.m);
                assert_eq!(r.std_l_rank, None);
            } else {
                assert_eq!(r.basis_l_rank, (r.m - 1) * (r.m - 1));
                assert_eq!(r.std_l_rank, Some(r.m * r.m));
            }
            assert_eq!(r.odd_diagonals_checked, r.m);
        }
    }

    #[test]
    fn part_e_sphere_small_even_ns() {
        let reps = check_sphere_part_e(4, 10, 2).expect("Part (e) failed for N=4..10");
        assert_eq!(reps.len(), 4);
        for r in &reps {
            assert_eq!(r.eps_checked, 4);
            assert_eq!(r.eps_full_rank, 4);
            assert_eq!(r.first_order_pairs, r.m * (r.m - 1));
        }
    }
}
