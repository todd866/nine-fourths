//! Exact prime-field arithmetic in Z/pZ. The default field uses 2^61 - 1.

use std::fmt;
use std::ops::{Add, AddAssign, Div, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::rat::Rat;

/// Mersenne prime p = 2^61 - 1 = 2_305_843_009_213_693_951.
pub const MODULUS: u64 = (1u64 << 61) - 1;

/// A residue modulo a prime `P`. Callers must choose a prime modulus.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct PrimeField<const P: u64>(u64);

pub type Fp = PrimeField<MODULUS>;

impl<const P: u64> PrimeField<P> {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    pub const fn new(v: u64) -> Self {
        Self(v % P)
    }

    pub fn from_i128(v: i128) -> Self {
        Self(v.rem_euclid(P as i128) as u64)
    }

    pub fn from_rat(r: Rat) -> Self {
        let num = Self::from_i128(r.num());
        let den = Self::from_i128(r.den());
        assert!(
            !den.is_zero(),
            "Fp::from_rat: denominator {} is 0 mod p",
            r.den()
        );
        num * den.inv()
    }

    pub const fn value(self) -> u64 {
        self.0
    }

    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    pub fn pow(self, mut exp: u64) -> Self {
        let mut base = self;
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc *= base;
            }
            base *= base;
            exp >>= 1;
        }
        acc
    }

    pub fn inv(self) -> Self {
        assert!(self.0 != 0, "Fp::inv division by zero");
        // Fermat's little theorem: a^(p - 2) == a^(-1) mod p.
        self.pow(P - 2)
    }
}

impl<const P: u64> Add for PrimeField<P> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self(if self.0 >= P - rhs.0 {
            self.0 - (P - rhs.0)
        } else {
            self.0 + rhs.0
        })
    }
}

impl<const P: u64> AddAssign for PrimeField<P> {
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl<const P: u64> Sub for PrimeField<P> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self(if self.0 >= rhs.0 {
            self.0 - rhs.0
        } else {
            P - (rhs.0 - self.0)
        })
    }
}

impl<const P: u64> SubAssign for PrimeField<P> {
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl<const P: u64> Mul for PrimeField<P> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        let prod = (self.0 as u128) * (rhs.0 as u128);
        Self((prod % P as u128) as u64)
    }
}

impl<const P: u64> MulAssign for PrimeField<P> {
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl<const P: u64> Div for PrimeField<P> {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self * rhs.inv()
    }
}

impl<const P: u64> Neg for PrimeField<P> {
    type Output = Self;
    fn neg(self) -> Self {
        if self.0 == 0 {
            Self::ZERO
        } else {
            Self(P - self.0)
        }
    }
}

impl<const P: u64> fmt::Display for PrimeField<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (mod p)", self.0)
    }
}
