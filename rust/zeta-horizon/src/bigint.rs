//! Exact arbitrary-precision signed integers (zero external dependencies).
//!
//! Needed because at `q = 5, j = 56`, `S_56^2` exceeds `i128::MAX` (~5e40 > 1.7e38).

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

/// Arbitrary-precision signed integer stored in little-endian base-`2^32` limbs.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigInt {
    /// True when strictly negative; zero always has `neg == false` and `limbs.is_empty()`.
    neg: bool,
    /// Little-endian base-`2^32` magnitude limbs with no trailing zero limbs.
    limbs: Vec<u32>,
}

impl BigInt {
    /// Additive identity `0`.
    pub const fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    /// Multiplicative identity `1`.
    pub fn one() -> Self {
        Self::from_u64(1)
    }

    /// Construct from an unsigned 64-bit integer.
    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg: false, limbs }
    }

    /// Construct from a signed 64-bit integer.
    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mag = v.unsigned_abs();
        let mut out = Self::from_u64(mag);
        out.neg = neg;
        out
    }

    /// Construct from a signed 128-bit integer.
    pub fn from_i128(v: i128) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mut mag = v.unsigned_abs();
        let mut limbs = Vec::new();
        while mag != 0 {
            limbs.push(mag as u32);
            mag >>= 32;
        }
        Self { neg, limbs }
    }

    /// Parse a decimal string with optional leading `'-'`.
    pub fn from_decimal(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s.is_empty() {
            return Err("empty decimal string".to_string());
        }
        let (neg, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else {
            (false, s)
        };
        if digits.is_empty() {
            return Err("missing digits".to_string());
        }
        let mut acc = Self::zero();
        let ten = Self::from_u64(10);
        for ch in digits.chars() {
            let d = ch
                .to_digit(10)
                .ok_or_else(|| format!("invalid decimal digit '{ch}'"))?;
            acc = &acc * &ten + Self::from_u64(u64::from(d));
        }
        if neg && !acc.is_zero() {
            acc.neg = true;
        }
        Ok(acc)
    }

    /// True iff `self == 0`.
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// True iff `self < 0`.
    pub fn is_negative(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    /// True iff `self >= 0`.
    pub fn is_nonnegative(&self) -> bool {
        !self.is_negative()
    }

    /// Exact square `self * self`.
    pub fn square(&self) -> Self {
        self * self
    }

    /// Exact exponentiation `self^exp`.
    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut base = self.clone();
        let mut acc = Self::one();
        while exp > 0 {
            if exp & 1 == 1 {
                acc = &acc * &base;
            }
            exp >>= 1;
            if exp > 0 {
                base = base.square();
            }
        }
        acc
    }

    /// Exact truncated division and remainder by a positive `u64` divisor.
    /// Returns `None` if `d == 0`.
    /// For `self >= 0`, `self = q * d + r` with `0 <= r < d`.
    pub fn div_rem_u64(&self, d: u64) -> Option<(Self, i64)> {
        if d == 0 {
            return None;
        }
        if self.is_zero() {
            return Some((Self::zero(), 0));
        }
        let d128 = u128::from(d);
        let mut rem: u128 = 0;
        let mut q_limbs = vec![0u32; self.limbs.len()];
        for i in (0..self.limbs.len()).rev() {
            let cur = (rem << 32) | u128::from(self.limbs[i]);
            let q = cur / d128;
            rem = cur % d128;
            q_limbs[i] = q as u32;
        }
        let mut quot = Self {
            neg: self.neg,
            limbs: q_limbs,
        };
        quot.normalize();
        let r_i64 = rem as i64;
        let signed_rem = if self.neg && r_i64 != 0 { -r_i64 } else { r_i64 };
        Some((quot, signed_rem))
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    fn cmp_abs(a: &[u32], b: &[u32]) -> Ordering {
        match a.len().cmp(&b.len()) {
            Ordering::Equal => {
                for i in (0..a.len()).rev() {
                    match a[i].cmp(&b[i]) {
                        Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                Ordering::Equal
            }
            ord => ord,
        }
    }

    fn add_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry: u64 = 0;
        for i in 0..n {
            let av = u64::from(*a.get(i).unwrap_or(&0));
            let bv = u64::from(*b.get(i).unwrap_or(&0));
            let sum = av + bv + carry;
            out.push(sum as u32);
            carry = sum >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Precondition: `cmp_abs(a, b) != Ordering::Less`.
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow: i64 = 0;
        for (i, &a_limb) in a.iter().enumerate() {
            let av = i64::from(a_limb);
            let bv = i64::from(*b.get(i).unwrap_or(&0));
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let mut carry: u64 = 0;
            let av64 = u64::from(av);
            for (j, &bv) in b.iter().enumerate() {
                let prod = av64 * u64::from(bv) + u64::from(out[i + j]) + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + b.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
}

impl From<i64> for BigInt {
    fn from(v: i64) -> Self {
        Self::from_i64(v)
    }
}

impl From<i128> for BigInt {
    fn from(v: i128) -> Self {
        Self::from_i128(v)
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_abs(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_abs(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for &BigInt {
    type Output = BigInt;
    fn neg(self) -> BigInt {
        if self.is_zero() {
            BigInt::zero()
        } else {
            BigInt {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }
}

impl Neg for BigInt {
    type Output = BigInt;
    fn neg(mut self) -> BigInt {
        if !self.is_zero() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Add for &BigInt {
    type Output = BigInt;
    fn add(self, rhs: &BigInt) -> BigInt {
        if self.neg == rhs.neg {
            let mut out = BigInt {
                neg: self.neg,
                limbs: BigInt::add_abs(&self.limbs, &rhs.limbs),
            };
            out.normalize();
            out
        } else {
            match BigInt::cmp_abs(&self.limbs, &rhs.limbs) {
                Ordering::Equal => BigInt::zero(),
                Ordering::Greater => {
                    let mut out = BigInt {
                        neg: self.neg,
                        limbs: BigInt::sub_abs(&self.limbs, &rhs.limbs),
                    };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = BigInt {
                        neg: rhs.neg,
                        limbs: BigInt::sub_abs(&rhs.limbs, &self.limbs),
                    };
                    out.normalize();
                    out
                }
            }
        }
    }
}

impl Add for BigInt {
    type Output = BigInt;
    fn add(self, rhs: BigInt) -> BigInt {
        &self + &rhs
    }
}

impl Sub for &BigInt {
    type Output = BigInt;
    fn sub(self, rhs: &BigInt) -> BigInt {
        self + &(-rhs)
    }
}

impl Sub for BigInt {
    type Output = BigInt;
    fn sub(self, rhs: BigInt) -> BigInt {
        &self - &rhs
    }
}

impl Mul for &BigInt {
    type Output = BigInt;
    fn mul(self, rhs: &BigInt) -> BigInt {
        if self.is_zero() || rhs.is_zero() {
            return BigInt::zero();
        }
        let mut out = BigInt {
            neg: self.neg ^ rhs.neg,
            limbs: BigInt::mul_abs(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }
}

impl Mul for BigInt {
    type Output = BigInt;
    fn mul(self, rhs: BigInt) -> BigInt {
        &self * &rhs
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return f.write_str("0");
        }
        if self.neg {
            f.write_str("-")?;
        }
        let mut cur = BigInt {
            neg: false,
            limbs: self.limbs.clone(),
        };
        let mut chunks: Vec<u32> = Vec::new();
        while !cur.is_zero() {
            if let Some((q, r)) = cur.div_rem_u64(1_000_000_000) {
                chunks.push(r as u32);
                cur = q;
            } else {
                break;
            }
        }
        if let Some((&top, rest)) = chunks.split_last() {
            write!(f, "{top}")?;
            for &c in rest.iter().rev() {
                write!(f, "{c:09}")?;
            }
        }
        Ok(())
    }
}
