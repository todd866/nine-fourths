//! Exact rational arithmetic on `i128` for Lean `ℚ` golden-vector verification.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

/// Exact reduced rational number `num / den` with `den > 0` and `gcd(|num|, den) == 1`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Rat {
    num: i128,
    den: i128,
}

/// Greatest common divisor of two `u128` integers.
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn u128_to_signed_i128(mag: u128, neg: bool, ctx: &str) -> i128 {
    if neg {
        let min_mag = (i128::MAX as u128) + 1;
        if mag == min_mag {
            i128::MIN
        } else {
            let v = i128::try_from(mag)
                .unwrap_or_else(|_| panic!("Rat overflow in {ctx}: magnitude {mag} exceeds i128"));
            v.checked_neg()
                .unwrap_or_else(|| panic!("Rat overflow in {ctx}: negation overflow"))
        }
    } else {
        i128::try_from(mag)
            .unwrap_or_else(|_| panic!("Rat overflow in {ctx}: magnitude {mag} exceeds i128"))
    }
}

impl Rat {
    /// Additive identity `0`.
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    /// Multiplicative identity `1`.
    pub const ONE: Rat = Rat { num: 1, den: 1 };

    /// Construct a reduced rational `n / d`, panicking if `d == 0`.
    pub fn new(n: i128, d: i128) -> Self {
        assert!(d != 0, "Rat::new division by zero (numerator = {n})");
        if n == 0 {
            return Self::ZERO;
        }
        let neg = (n < 0) ^ (d < 0);
        let na = n.unsigned_abs();
        let da = d.unsigned_abs();
        let g = gcd_u128(na, da);
        let nr = na / g;
        let dr = da / g;
        let den = i128::try_from(dr)
            .unwrap_or_else(|_| panic!("Rat::new denominator overflow: {dr} exceeds i128::MAX"));
        let num = u128_to_signed_i128(nr, neg, "Rat::new numerator");
        Rat { num, den }
    }

    /// Construct an integer rational `n / 1`.
    pub const fn from_int(n: i128) -> Self {
        Rat { num: n, den: 1 }
    }

    /// Reduced numerator.
    pub const fn num(self) -> i128 {
        self.num
    }

    /// Reduced positive denominator.
    pub const fn den(self) -> i128 {
        self.den
    }

    /// Multiplicative inverse `1 / self`, panicking on zero.
    pub fn inv(self) -> Self {
        assert!(self.num != 0, "Rat::inv division by zero");
        Rat::new(self.den, self.num)
    }

    /// Integer power `self^exp` via repeated squaring.
    pub fn pow(self, mut exp: u32) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc * base;
            }
            exp >>= 1;
            if exp > 0 {
                base = base * base;
            }
        }
        acc
    }

    /// Convert to `f64` for comparison with floating-point evaluators.
    pub fn to_f64(self) -> f64 {
        (self.num as f64) / (self.den as f64)
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl Neg for Rat {
    type Output = Self;
    fn neg(self) -> Self {
        let num = self.num.checked_neg().expect("Rat negation overflow");
        Rat { num, den: self.den }
    }
}

impl Add for Rat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        if self.num == 0 {
            return rhs;
        }
        if rhs.num == 0 {
            return self;
        }
        let g = gcd_u128(self.den as u128, rhs.den as u128) as i128;
        let b1 = self.den / g;
        let d1 = rhs.den / g;
        let t1 = self.num.checked_mul(d1).expect("Rat add overflow");
        let t2 = rhs.num.checked_mul(b1).expect("Rat add overflow");
        let num = t1.checked_add(t2).expect("Rat add overflow");
        let den = b1.checked_mul(rhs.den).expect("Rat add overflow");
        Rat::new(num, den)
    }
}

impl Sub for Rat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for Rat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        if self.num == 0 || rhs.num == 0 {
            return Self::ZERO;
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den as u128) as i128;
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den as u128) as i128;
        let n1 = self.num / g1;
        let d2 = rhs.den / g1;
        let n2 = rhs.num / g2;
        let d1 = self.den / g2;
        let num = n1.checked_mul(n2).expect("Rat mul overflow");
        let den = d1.checked_mul(d2).expect("Rat mul overflow");
        Rat::new(num, den)
    }
}

impl Div for Rat {
    type Output = Self;
    #[allow(clippy::suspicious_arithmetic_impl)]
    fn div(self, rhs: Self) -> Self {
        self * rhs.inv()
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.num == other.num && self.den == other.den {
            return Ordering::Equal;
        }
        let lhs = self.num.checked_mul(other.den);
        let rhs = other.num.checked_mul(self.den);
        match (lhs, rhs) {
            (Some(a), Some(b)) => a.cmp(&b),
            _ => {
                // Fallback via sign + floating approximation only on extreme overflow
                self.to_f64().total_cmp(&other.to_f64())
            }
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
