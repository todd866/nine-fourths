//! Exact algebraic verification for the Euler-Zeitlin matrix-multiplication embedding.

pub mod axisymmetric;
pub mod cells;
pub mod chain;
pub mod checks;
pub mod clocks;
pub mod fp;
pub mod half_basis;
pub mod half_local;
pub mod half_zeitlin;
pub mod liouville;
pub mod mat;
pub mod objections;
pub mod operators;
pub mod rat;
pub mod rings;
pub mod rng;
pub mod routing;
pub mod support;
pub mod threed;
pub mod torus_k2;
pub mod tripod;
pub mod whole;

#[cfg(test)]
mod tests {
    use crate::checks::{
        check_conservation_mod, check_sphere_negative, check_sphere_pipeline_mod,
        check_sphere_random_for_n, check_sphere_residue, check_sphere_su2, check_torus_negative,
        check_torus_random_for_n, check_torus_residue,
    };
    use crate::fp::{Fp, MODULUS};
    use crate::mat::Mat;
    use crate::rat::Rat;

    #[test]
    fn rat_normalisation_and_arithmetic() {
        assert_eq!(Rat::new(0, -7), Rat::ZERO);
        assert_eq!(Rat::new(6, -9), Rat::new(-2, 3));
        assert_eq!(Rat::new(-6, -9), Rat::new(2, 3));
        assert_eq!(Rat::new(1, 2) + Rat::new(1, 3), Rat::new(5, 6));
        assert_eq!(Rat::new(5, 6) - Rat::new(1, 2), Rat::new(1, 3));
        assert_eq!(Rat::new(-3, 4) * Rat::new(8, 9), Rat::new(-2, 3));
        assert_eq!(Rat::new(2, 5) / Rat::new(-4, 15), Rat::new(-3, 2));
        assert_eq!(-Rat::new(3, 7), Rat::new(-3, 7));
        assert_eq!(Rat::new(7, 11).inv(), Rat::new(11, 7));
        assert!(Rat::new(-1, 2) < Rat::new(1, 3));
        assert!(Rat::new(2, 3) < Rat::new(3, 4));
    }

    #[test]
    #[should_panic(expected = "division by zero")]
    fn rat_zero_denominator_panics() {
        let _ = Rat::new(1, 0);
    }

    #[test]
    #[should_panic(expected = "overflow")]
    fn rat_add_overflow_panics() {
        let big = Rat::from_int(i128::MAX);
        let _ = big + Rat::ONE;
    }

    #[test]
    #[should_panic(expected = "overflow")]
    fn rat_mul_overflow_panics() {
        let big = Rat::from_int(1i128 << 80);
        let _ = big * big;
    }

    #[test]
    #[should_panic(expected = "overflow")]
    fn rat_neg_min_panics() {
        let min = Rat::from_int(i128::MIN);
        let _ = -min;
    }

    #[test]
    fn fp_field_axioms() {
        let a = Fp::from_i128(123_456_789_012_345);
        let b = Fp::from_i128(-987_654_321);
        assert_eq!(a * a.inv(), Fp::ONE);
        assert_eq!(b * b.inv(), Fp::ONE);
        assert_eq!(a + (-a), Fp::ZERO);
        assert_eq!((a / b) * b, a);
        // Check Mersenne prime boundary arithmetic without overflow.
        let pm1 = Fp::new(MODULUS - 1);
        assert_eq!(pm1 + Fp::ONE, Fp::ZERO);
        assert_eq!(pm1 * pm1, Fp::ONE);
        // Rat -> Fp agrees with rational arithmetic.
        let r1 = Rat::new(-7, 6);
        let r2 = Rat::new(5, 14);
        assert_eq!(Fp::from_rat(r1) + Fp::from_rat(r2), Fp::from_rat(r1 + r2));
        assert_eq!(Fp::from_rat(r1) * Fp::from_rat(r2), Fp::from_rat(r1 * r2));
    }

    #[test]
    fn mat_commutator_and_trace() {
        let e01 = Mat::<Rat>::unit(3, 0, 1);
        let e12 = Mat::<Rat>::unit(3, 1, 2);
        let e02 = Mat::<Rat>::unit(3, 0, 2);
        assert_eq!(Mat::comm(&e01, &e12), e02);
        assert_eq!(Mat::comm(&e12, &e01), e02.scale(Rat::NEG_ONE));
        assert_eq!(Mat::<Rat>::identity(4).trace(), Rat::from_int(4));
    }

    #[test]
    fn fast_check_a_sphere_su2() {
        for n in [3, 4, 5, 8] {
            check_sphere_su2(n).expect("check (a) failed");
        }
    }

    #[test]
    fn fast_check_b_sphere_residue() {
        for n in [3, 6, 9, 10] {
            check_sphere_residue(n).expect("check (b) failed");
        }
    }

    #[test]
    fn fast_check_c_sphere_random() {
        for n in [6, 9, 12] {
            check_sphere_random_for_n(n, 5, 0xA000 + n as u64).expect("check (c) failed");
        }
    }

    #[test]
    fn fast_check_d_sphere_negative() {
        let ce = check_sphere_negative(6).expect("check (d) failed to find counterexample");
        assert_ne!(ce.expected, ce.got);
    }

    #[test]
    fn fast_check_e_torus_residue() {
        for n in [6, 9] {
            check_torus_residue(n, 0xB000 + n as u64).expect("check (e) failed");
        }
    }

    #[test]
    fn fast_check_f_torus_random() {
        for n in [6, 8, 10] {
            check_torus_random_for_n(n, 5, 0xC000 + n as u64).expect("check (f) failed");
        }
    }

    #[test]
    fn fast_check_g_torus_negative() {
        let (ce1, ce2) =
            check_torus_negative(6, 0xD006).expect("check (g) failed to find counterexamples");
        assert_ne!(ce1.expected, ce1.got);
        assert_ne!(ce2.expected, ce2.got);
    }

    #[test]
    fn fast_check_h_sphere_pipeline_mod() {
        for n in [6, 7, 8, 9] {
            check_sphere_pipeline_mod(n, 0xE000 + n as u64).expect("check (h) failed");
        }
    }

    #[test]
    fn fast_check_i_conservation_mod() {
        for n in [4, 5, 6] {
            check_conservation_mod(n, 3, 0xF000 + n as u64).expect("check (i) failed");
        }
    }
}
