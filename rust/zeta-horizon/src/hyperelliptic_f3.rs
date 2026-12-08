//! Exhaustive exact enumeration of monic squarefree degree-7 hyperelliptic curves
//! `y^2 = f(x)` over `F_3`, their point counts `(N_1, N_2, N_3)` over `F_3, F_9, F_27`,
//! and the `(N_1, N_2)` fibre structure of the `3 | a_1, a_2, a_3` cohort.

use std::collections::BTreeMap;

use crate::horizon::on_circle_test;

/// Element of `F_9 = F_3[t] / (t^2 + 1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct F9(u8, u8);

impl F9 {
    const ZERO: Self = Self(0, 0);

    fn add(self, rhs: Self) -> Self {
        Self((self.0 + rhs.0) % 3, (self.1 + rhs.1) % 3)
    }

    fn mul(self, rhs: Self) -> Self {
        let c0 = (self.0 * rhs.0 + 2 * (self.1 * rhs.1 % 3)) % 3;
        let c1 = (self.0 * rhs.1 + self.1 * rhs.0) % 3;
        Self(c0, c1)
    }

    fn idx(self) -> usize {
        usize::from(self.0) * 3 + usize::from(self.1)
    }
}

/// Element of `F_27 = F_3[t] / (t^3 - t + 1)` (i.e. `t^3 = t + 2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct F27(u8, u8, u8);

impl F27 {
    const ZERO: Self = Self(0, 0, 0);

    fn add(self, rhs: Self) -> Self {
        Self(
            (self.0 + rhs.0) % 3,
            (self.1 + rhs.1) % 3,
            (self.2 + rhs.2) % 3,
        )
    }

    fn mul(self, rhs: Self) -> Self {
        let a = [self.0, self.1, self.2];
        let b = [rhs.0, rhs.1, rhs.2];
        let mut c = [0u8; 5];
        for i in 0..3 {
            for j in 0..3 {
                c[i + j] = (c[i + j] + a[i] * b[j]) % 3;
            }
        }
        // t^4 = t^2 + 2t, t^3 = t + 2
        let r2 = (c[2] + c[4]) % 3;
        let r1 = (c[1] + 2 * c[4] + c[3]) % 3;
        let r0 = (c[0] + 2 * c[3]) % 3;
        Self(r0, r1, r2)
    }

    fn idx(self) -> usize {
        usize::from(self.0) * 9 + usize::from(self.1) * 3 + usize::from(self.2)
    }
}

fn poly_trim(mut p: Vec<u8>) -> Vec<u8> {
    while p.last() == Some(&0) {
        p.pop();
    }
    p
}

fn poly_mod(mut a: Vec<u8>, b: &[u8]) -> Vec<u8> {
    a = poly_trim(a);
    let b = poly_trim(b.to_vec());
    let Some(&lc) = b.last() else {
        return a;
    };
    let inv_lc = lc; // in F_3*, 1^-1 = 1 and 2^-1 = 2
    while a.len() >= b.len() {
        let Some(&top) = a.last() else {
            break;
        };
        let coef = (top * inv_lc) % 3;
        let shift = a.len() - b.len();
        for (i, &bc) in b.iter().enumerate() {
            a[shift + i] = (a[shift + i] + 3 - (coef * bc) % 3) % 3;
        }
        a = poly_trim(a);
    }
    a
}

fn poly_gcd(mut a: Vec<u8>, mut b: Vec<u8>) -> Vec<u8> {
    a = poly_trim(a);
    b = poly_trim(b);
    while !b.is_empty() {
        let r = poly_mod(a, &b);
        a = b;
        b = r;
    }
    a
}

/// Decode index `0..2187` into monic degree-7 polynomial `[c0, c1, ..., c6, 1]` over `F_3`.
pub fn poly_from_idx(mut idx: usize) -> [u8; 8] {
    let mut coeffs = [0u8; 8];
    for c in coeffs.iter_mut().take(7) {
        *c = (idx % 3) as u8;
        idx /= 3;
    }
    coeffs[7] = 1;
    coeffs
}

/// Encode monic degree-7 polynomial `[c0, ..., c6, 1]` into `0..2187`.
pub fn idx_from_poly(coeffs: [u8; 8]) -> usize {
    let mut acc = 0usize;
    let mut pow = 1usize;
    for &c in coeffs.iter().take(7) {
        acc += usize::from(c % 3) * pow;
        pow *= 3;
    }
    acc
}

/// Test whether `f` over `F_3` is squarefree (`gcd(f, f') = 1`, exact because `F_3` is perfect).
pub fn is_squarefree_f3(coeffs: &[u8; 8]) -> bool {
    let deriv: Vec<u8> = (1..8)
        .map(|i| ((i as u8) * coeffs[i]) % 3)
        .collect();
    poly_gcd(coeffs.to_vec(), deriv).len() == 1
}

/// Point count and Weil polynomial data for one hyperelliptic curve `y^2 = f(x)` over `F_3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CurveData {
    /// Base-3 polynomial index in `0..2187`.
    pub idx: usize,
    /// Coefficients `[c0, ..., c6, 1]` in `F_3`.
    pub coeffs: [u8; 8],
    /// `#C(F_3)` (including 1 point at infinity).
    pub n1: i64,
    /// `#C(F_9)`.
    pub n2: i64,
    /// `#C(F_27)`.
    pub n3: i64,
    /// Weil polynomial coefficients `(a1, a2, a3)`.
    pub a1: i64,
    /// Coefficient `a2`.
    pub a2: i64,
    /// Coefficient `a3`.
    pub a3: i64,
}

/// Summary of one `(N_1, N_2)` fibre inside the `3 | a_1, a_2, a_3` cohort.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FibreSummary {
    /// Fibre coordinates `(N_1, N_2)`.
    pub n1_n2: (i64, i64),
    /// Total curves in this fibre.
    pub total: usize,
    /// Curves in this fibre with `9 | a_3`.
    pub div9_count: usize,
    /// Curves in this fibre with `9 !| a_3`.
    pub ndiv9_count: usize,
    /// Distinct `N_3` values occurring in this fibre (sorted).
    pub distinct_n3: Vec<i64>,
    /// Distinct `a_3` values occurring in this fibre (sorted).
    pub distinct_a3: Vec<i64>,
}

/// Complete census of all monic degree-7 polynomials over `F_3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HyperellipticF3Report {
    /// Total monic degree-7 polynomials (`3^7 = 2187`).
    pub total_monic: usize,
    /// Squarefree monic degree-7 polynomials (`1458`).
    pub total_squarefree: usize,
    /// Squarefree curves whose Weil coefficients satisfy `3 | a_1, a_2, a_3` (`54`).
    pub cohort_size: usize,
    /// Fibres over `(N_1, N_2)` inside the cohort.
    pub fibres: Vec<FibreSummary>,
    /// All `(N_1, N_2)` fibres containing both `9 | a_3` and `9 !| a_3`.
    pub mixed_fibres: Vec<(i64, i64)>,
}

/// Compute exact `(N_1, N_2, N_3)` and `(a_1, a_2, a_3)` for a single monic degree-7 polynomial.
pub fn evaluate_curve(coeffs: [u8; 8]) -> Result<CurveData, String> {
    let f3_sq = [1i64, 2, 0];
    let mut f9_sq = [0i64; 9];
    for a in 0..3u8 {
        for b in 0..3u8 {
            let y = F9(a, b);
            f9_sq[y.mul(y).idx()] += 1;
        }
    }
    let mut f27_sq = [0i64; 27];
    for a in 0..3u8 {
        for b in 0..3u8 {
            for c in 0..3u8 {
                let y = F27(a, b, c);
                f27_sq[y.mul(y).idx()] += 1;
            }
        }
    }

    let mut n1 = 1i64;
    for x in 0..3u8 {
        let mut acc = 0u8;
        for &c in coeffs.iter().rev() {
            acc = (acc * x + c) % 3;
        }
        n1 += f3_sq[usize::from(acc)];
    }

    let mut n2 = 1i64;
    for a in 0..3u8 {
        for b in 0..3u8 {
            let x = F9(a, b);
            let mut acc = F9::ZERO;
            for &c in coeffs.iter().rev() {
                acc = acc.mul(x).add(F9(c, 0));
            }
            n2 += f9_sq[acc.idx()];
        }
    }

    let mut n3 = 1i64;
    for a in 0..3u8 {
        for b in 0..3u8 {
            for c in 0..3u8 {
                let x = F27(a, b, c);
                let mut acc = F27::ZERO;
                for &coeff in coeffs.iter().rev() {
                    acc = acc.mul(x).add(F27(coeff, 0, 0));
                }
                n3 += f27_sq[acc.idx()];
            }
        }
    }

    let s1 = 4 - n1;
    let s2 = 10 - n2;
    let s3 = 28 - n3;
    let a1 = -s1;
    let num2 = s1 * s1 - s2;
    if num2 % 2 != 0 {
        return Err(format!("non-integral a2 for {:?}", coeffs));
    }
    let a2 = num2 / 2;
    let num3 = -s3 - a1 * s2 - a2 * s1;
    if num3 % 3 != 0 {
        return Err(format!("non-integral a3 for {:?}", coeffs));
    }
    let a3 = num3 / 3;

    Ok(CurveData {
        idx: idx_from_poly(coeffs),
        coeffs,
        n1,
        n2,
        n3,
        a1,
        a2,
        a3,
    })
}

/// Exhaustively enumerate all `3^7 = 2187` monic degree-7 polynomials over `F_3`
/// and classify all `(N_1, N_2)` fibres in the `3 | a_1, a_2, a_3` cohort.
pub fn enumerate_f3_hyperelliptic_cohort() -> Result<HyperellipticF3Report, String> {
    let mut total_squarefree = 0usize;
    let mut cohort_size = 0usize;
    let mut by_fibre: BTreeMap<(i64, i64), Vec<CurveData>> = BTreeMap::new();

    for idx in 0..2187usize {
        let coeffs = poly_from_idx(idx);
        if !is_squarefree_f3(&coeffs) {
            continue;
        }
        total_squarefree += 1;
        let data = evaluate_curve(coeffs)?;
        if !on_circle_test(3, data.a1, data.a2, data.a3) {
            return Err(format!(
                "squarefree curve idx={idx} failed Weil circle test: ({}, {}, {})",
                data.a1, data.a2, data.a3
            ));
        }
        if data.a1 % 3 == 0 && data.a2 % 3 == 0 && data.a3 % 3 == 0 {
            cohort_size += 1;
            by_fibre.entry((data.n1, data.n2)).or_default().push(data);
        }
    }

    let mut fibres = Vec::new();
    let mut mixed_fibres = Vec::new();
    for (n1_n2, items) in by_fibre {
        let div9_count = items.iter().filter(|d| d.a3 % 9 == 0).count();
        let ndiv9_count = items.len() - div9_count;
        if div9_count > 0 && ndiv9_count > 0 {
            mixed_fibres.push(n1_n2);
        }
        let mut distinct_n3: Vec<i64> = items.iter().map(|d| d.n3).collect();
        distinct_n3.sort_unstable();
        distinct_n3.dedup();
        let mut distinct_a3: Vec<i64> = items.iter().map(|d| d.a3).collect();
        distinct_a3.sort_unstable();
        distinct_a3.dedup();
        fibres.push(FibreSummary {
            n1_n2,
            total: items.len(),
            div9_count,
            ndiv9_count,
            distinct_n3,
            distinct_a3,
        });
    }

    Ok(HyperellipticF3Report {
        total_monic: 2187,
        total_squarefree,
        cohort_size,
        fibres,
        mixed_fibres,
    })
}
