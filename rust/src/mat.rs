//! Dense N x N matrices over an exact scalar field (`Rat` or `Fp`).

use std::fmt::Display;
use std::ops::{Add, AddAssign, Mul, Neg, Sub, SubAssign};

use crate::fp::PrimeField;
use crate::rat::Rat;

pub trait Scalar:
    Copy
    + Eq
    + Display
    + Add<Output = Self>
    + AddAssign
    + Sub<Output = Self>
    + SubAssign
    + Mul<Output = Self>
    + Neg<Output = Self>
{
    const ZERO: Self;
    const ONE: Self;
    fn is_zero(self) -> bool;
    fn from_i128(v: i128) -> Self;
    fn inv(self) -> Self;
}

impl Scalar for Rat {
    const ZERO: Self = Rat::ZERO;
    const ONE: Self = Rat::ONE;

    fn is_zero(self) -> bool {
        Rat::is_zero(self)
    }

    fn from_i128(v: i128) -> Self {
        Rat::from_int(v)
    }

    fn inv(self) -> Self {
        Rat::inv(self)
    }
}

impl<const P: u64> Scalar for PrimeField<P> {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;

    fn is_zero(self) -> bool {
        Self::is_zero(self)
    }

    fn from_i128(v: i128) -> Self {
        Self::from_i128(v)
    }

    fn inv(self) -> Self {
        Self::inv(self)
    }
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Mat<T> {
    n: usize,
    data: Vec<T>,
}

impl<T: Scalar> Mat<T> {
    pub fn zeros(n: usize) -> Self {
        Mat {
            n,
            data: vec![T::ZERO; n * n],
        }
    }

    pub fn identity(n: usize) -> Self {
        let mut m = Self::zeros(n);
        for i in 0..n {
            m.set(i, i, T::ONE);
        }
        m
    }

    pub fn unit(n: usize, i: usize, j: usize) -> Self {
        let mut m = Self::zeros(n);
        m.set(i, j, T::ONE);
        m
    }

    #[inline]
    pub fn dim(&self) -> usize {
        self.n
    }

    #[inline]
    pub fn get(&self, i: usize, j: usize) -> T {
        debug_assert!(i < self.n && j < self.n);
        self.data[i * self.n + j]
    }

    #[inline]
    pub fn set(&mut self, i: usize, j: usize, v: T) {
        debug_assert!(i < self.n && j < self.n);
        self.data[i * self.n + j] = v;
    }

    #[inline]
    pub fn add_entry(&mut self, i: usize, j: usize, v: T) {
        debug_assert!(i < self.n && j < self.n);
        self.data[i * self.n + j] += v;
    }

    pub fn is_zero(&self) -> bool {
        self.data.iter().all(|&x| x.is_zero())
    }

    pub fn trace(&self) -> T {
        let mut acc = T::ZERO;
        for i in 0..self.n {
            acc += self.get(i, i);
        }
        acc
    }

    pub fn scale(&self, c: T) -> Self {
        if c.is_zero() {
            return Self::zeros(self.n);
        }
        let data = self.data.iter().map(|&x| c * x).collect();
        Mat { n: self.n, data }
    }

    pub fn lin(a: &Self, b: &Self, ca: T, cb: T) -> Self {
        assert_eq!(a.n, b.n, "Mat::lin dimension mismatch");
        let n = a.n;
        let mut data = Vec::with_capacity(n * n);
        for idx in 0..(n * n) {
            let mut acc = T::ZERO;
            let av = a.data[idx];
            if !av.is_zero() && !ca.is_zero() {
                acc += ca * av;
            }
            let bv = b.data[idx];
            if !bv.is_zero() && !cb.is_zero() {
                acc += cb * bv;
            }
            data.push(acc);
        }
        Mat { n, data }
    }

    pub fn mul(a: &Self, b: &Self) -> Self {
        assert_eq!(a.n, b.n, "Mat::mul dimension mismatch");
        let n = a.n;
        let mut out = Self::zeros(n);
        for i in 0..n {
            let row_a = i * n;
            let row_out = i * n;
            for l in 0..n {
                let x = a.data[row_a + l];
                if !x.is_zero() {
                    let row_b = l * n;
                    for j in 0..n {
                        let y = b.data[row_b + j];
                        if !y.is_zero() {
                            out.data[row_out + j] += x * y;
                        }
                    }
                }
            }
        }
        out
    }

    pub fn comm(a: &Self, b: &Self) -> Self {
        let ab = Self::mul(a, b);
        let ba = Self::mul(b, a);
        Self::lin(&ab, &ba, T::ONE, -T::ONE)
    }
}
