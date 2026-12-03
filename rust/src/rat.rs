//! Exact rational arithmetic on `i128`.
//!
//! Every value is normalised with `den > 0` and `gcd(|num|, den) == 1`
//! (with zero stored as `0/1`). Every arithmetic operation checks for
//! overflow and panics with a clear message rather than wrapping.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Div, Mul, MulAssign, Neg, Sub, SubAssign};

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Rat {
    num: i128,
    den: i128,
}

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
    pub const ZERO: Rat = Rat { num: 0, den: 1 };
    pub const ONE: Rat = Rat { num: 1, den: 1 };
    pub const NEG_ONE: Rat = Rat { num: -1, den: 1 };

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

    pub const fn from_int(n: i128) -> Self {
        Rat { num: n, den: 1 }
    }

    pub const fn num(self) -> i128 {
        self.num
    }

    pub const fn den(self) -> i128 {
        self.den
    }

    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn inv(self) -> Self {
        assert!(self.num != 0, "Rat::inv division by zero");
        Rat::new(self.den, self.num)
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.num == 0 {
            return Some(rhs);
        }
        if rhs.num == 0 {
            return Some(self);
        }
        let g = gcd_u128(self.den as u128, rhs.den as u128) as i128;
        let b1 = self.den / g;
        let d1 = rhs.den / g;
        let t1 = self.num.checked_mul(d1)?;
        let t2 = rhs.num.checked_mul(b1)?;
        let num = t1.checked_add(t2)?;
        let den = b1.checked_mul(rhs.den)?;
        Some(Rat::new(num, den))
    }

    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        if rhs.num == 0 {
            return Some(self);
        }
        if self.num == 0 {
            return rhs.checked_neg();
        }
        let g = gcd_u128(self.den as u128, rhs.den as u128) as i128;
        let b1 = self.den / g;
        let d1 = rhs.den / g;
        let t1 = self.num.checked_mul(d1)?;
        let t2 = rhs.num.checked_mul(b1)?;
        let num = t1.checked_sub(t2)?;
        let den = b1.checked_mul(rhs.den)?;
        Some(Rat::new(num, den))
    }

    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den as u128);
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den as u128);
        let a1 = self.num / (g1 as i128);
        let d1 = rhs.den / (g1 as i128);
        let c1 = rhs.num / (g2 as i128);
        let b1 = self.den / (g2 as i128);
        let num = a1.checked_mul(c1)?;
        let den = b1.checked_mul(d1)?;
        Some(Rat { num, den })
    }

    pub fn checked_div(self, rhs: Self) -> Option<Self> {
        assert!(rhs.num != 0, "Rat::checked_div division by zero");
        if self.num == 0 {
            return Some(Self::ZERO);
        }
        let neg = (self.num < 0) ^ (rhs.num < 0);
        let na = self.num.unsigned_abs();
        let ca = rhs.num.unsigned_abs();
        let ba = self.den as u128;
        let da = rhs.den as u128;
        let g1 = gcd_u128(na, ca);
        let g2 = gcd_u128(da, ba);
        let nr = (na / g1).checked_mul(da / g2)?;
        let dr = (ba / g2).checked_mul(ca / g1)?;
        let den = i128::try_from(dr).ok()?;
        let min_mag = (i128::MAX as u128) + 1;
        let num = if neg {
            if nr == min_mag {
                i128::MIN
            } else {
                i128::try_from(nr).ok()?.checked_neg()?
            }
        } else {
            i128::try_from(nr).ok()?
        };
        Some(Rat { num, den })
    }

    pub fn checked_neg(self) -> Option<Self> {
        let num = self.num.checked_neg()?;
        Some(Rat { num, den: self.den })
    }
}

impl Add for Rat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.checked_add(rhs)
            .unwrap_or_else(|| panic!("Rat::add overflow: {self} + {rhs}"))
    }
}

impl AddAssign for Rat {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl Sub for Rat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.checked_sub(rhs)
            .unwrap_or_else(|| panic!("Rat::sub overflow: {self} - {rhs}"))
    }
}

impl SubAssign for Rat {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl Mul for Rat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.checked_mul(rhs)
            .unwrap_or_else(|| panic!("Rat::mul overflow: {self} * {rhs}"))
    }
}

impl MulAssign for Rat {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl Div for Rat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        assert!(rhs.num != 0, "Rat::div division by zero: {self} / 0");
        self.checked_div(rhs)
            .unwrap_or_else(|| panic!("Rat::div overflow: {self} / {rhs}"))
    }
}

impl Neg for Rat {
    type Output = Self;
    fn neg(self) -> Self {
        self.checked_neg()
            .unwrap_or_else(|| panic!("Rat::neg overflow: -({self})"))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Exact comparison using cross-multiplication via checked_mul;
        // falls back to sign comparison if opposite signs.
        match (self.num.cmp(&0), other.num.cmp(&0)) {
            (Ordering::Less, Ordering::Equal | Ordering::Greater) => Ordering::Less,
            (Ordering::Equal, Ordering::Greater) => Ordering::Less,
            (Ordering::Equal, Ordering::Less) => Ordering::Greater,
            (Ordering::Greater, Ordering::Equal | Ordering::Less) => Ordering::Greater,
            (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
            _ => {
                let lhs = self
                    .num
                    .checked_mul(other.den)
                    .unwrap_or_else(|| panic!("Rat::cmp overflow comparing {self} and {other}"));
                let rhs = other
                    .num
                    .checked_mul(self.den)
                    .unwrap_or_else(|| panic!("Rat::cmp overflow comparing {self} and {other}"));
                lhs.cmp(&rhs)
            }
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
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
