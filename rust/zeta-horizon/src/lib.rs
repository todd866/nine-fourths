//! Exact big-integer verification for finite zeta record horizons (`Unification.ZetaHorizon`)
//! and genus-3 hyperelliptic curves over `F_3`.

pub mod bigint;
pub mod horizon;
pub mod hyperelliptic_f3;

#[cfg(test)]
mod tests {
    use crate::bigint::BigInt;
    use crate::horizon::{
        closed_point_num, exhaustive_horizon_search, first_failure_full, mobius_table,
        on_circle_test, power_sums, FailureKind,
    };
    use crate::hyperelliptic_f3::{
        enumerate_f3_hyperelliptic_cohort, evaluate_curve, is_squarefree_f3,
    };

    #[test]
    fn bigint_arithmetic_and_division() {
        let a = BigInt::from_decimal("223664444951526911598").ok();
        assert!(a.is_some());
        if let Some(s56) = a {
            let s56_sq = s56.square();
            let bound = BigInt::from_i64(36) * BigInt::from_i64(5).pow_u32(56);
            assert!(s56_sq > bound);
            assert_eq!(s56.to_string(), "223664444951526911598");
            if let Some((q, r)) = s56.div_rem_u64(56) {
                assert_eq!(&q * &BigInt::from_i64(56) + BigInt::from_i64(r), s56);
            }
        }
    }

    /// Golden vectors matching `Unification.ZetaHorizon.Horizon` certified values.
    #[test]
    fn golden_horizons_q2_q3_q5() {
        let r2 = exhaustive_horizon_search(2, 40).ok();
        assert!(r2.is_some());
        if let Some(r2) = r2 {
            assert_eq!(r2.box_count, 2343);
            assert_eq!(r2.on_circle_count, 215);
            assert_eq!(r2.off_circle_count, 2128);
            assert_eq!(r2.horizon_full, 20);
            assert_eq!(r2.horizon_trace_only, 20);
            assert_eq!(r2.extremal_full, vec![(-3, 4, -5, FailureKind::TraceBound)]);
            assert_eq!(r2.extremal_trace_only, vec![(-3, 4, -5), (3, 4, 5)]);
        }

        let r3 = exhaustive_horizon_search(3, 50).ok();
        assert!(r3.is_some());
        if let Some(r3) = r3 {
            assert_eq!(r3.box_count, 8169);
            assert_eq!(r3.on_circle_count, 677);
            assert_eq!(r3.off_circle_count, 7492);
            assert_eq!(r3.horizon_full, 28);
            assert_eq!(r3.horizon_trace_only, 28);
            assert_eq!(
                r3.extremal_full,
                vec![
                    (0, -1, -7, FailureKind::TraceBound),
                    (0, -1, 7, FailureKind::TraceBound)
                ]
            );
            assert_eq!(r3.extremal_trace_only, vec![(0, -1, -7), (0, -1, 7)]);
        }

        let r5 = exhaustive_horizon_search(5, 80).ok();
        assert!(r5.is_some());
        if let Some(r5) = r5 {
            assert_eq!(r5.box_count, 37035);
            assert_eq!(r5.on_circle_count, 2953);
            assert_eq!(r5.off_circle_count, 34082);
            assert_eq!(r5.horizon_full, 56);
            assert_eq!(r5.horizon_trace_only, 56);
            assert_eq!(r5.extremal_full, vec![(8, 31, 81, FailureKind::TraceBound)]);
            assert_eq!(r5.extremal_trace_only, vec![(-8, 31, -81), (8, 31, 81)]);
        }
    }

    /// Golden vectors for the three extremal off-circle witnesses.
    #[test]
    fn golden_extremal_witnesses() {
        let mu = mobius_table(60);

        // q = 2, (-3, 4, -5) fails first at j = 20
        assert!(!on_circle_test(2, -3, 4, -5));
        assert_eq!(
            first_failure_full(2, -3, 4, -5, 25, &mu),
            Some((20, FailureKind::TraceBound))
        );
        let s2 = power_sums(2, -3, 4, -5, 20);
        assert_eq!(s2[1], BigInt::from_i64(3));
        assert_eq!(closed_point_num(2, &s2, &mu, 1), BigInt::from_i64(0));

        // q = 3, (0, -1, 7) fails first at j = 28
        assert!(!on_circle_test(3, 0, -1, 7));
        assert_eq!(
            first_failure_full(3, 0, -1, 7, 35, &mu),
            Some((28, FailureKind::TraceBound))
        );

        // q = 5, (8, 31, 81) passes through j = 55 and fails at j = 56
        assert!(!on_circle_test(5, 8, 31, 81));
        assert_eq!(
            first_failure_full(5, 8, 31, 81, 60, &mu),
            Some((56, FailureKind::TraceBound))
        );
        let s5 = power_sums(5, 8, 31, 81, 56);
        assert_eq!(s5[56].to_string(), "223664444951526911598");
    }

    /// Golden vectors for Target B: F_3 degree-7 hyperelliptic fibre classification.
    #[test]
    fn golden_f3_hyperelliptic_fibres() {
        let rep = enumerate_f3_hyperelliptic_cohort().ok();
        assert!(rep.is_some());
        if let Some(rep) = rep {
            assert_eq!(rep.total_monic, 2187);
            assert_eq!(rep.total_squarefree, 1458);
            assert_eq!(rep.cohort_size, 54);
            assert_eq!(rep.mixed_fibres, vec![(4, 10)]);
            assert_eq!(rep.fibres.len(), 6);
            // Verify fibre (4, 10) counts
            let f4_10 = rep.fibres.iter().find(|f| f.n1_n2 == (4, 10));
            assert!(f4_10.is_some());
            if let Some(f) = f4_10 {
                assert_eq!(f.total, 36);
                assert_eq!(f.div9_count, 24);
                assert_eq!(f.ndiv9_count, 12);
                assert_eq!(f.distinct_n3, vec![10, 28, 46]);
                assert_eq!(f.distinct_a3, vec![-6, 0, 6]);
            }
        }

        // Witnesses x^7 + 2 and x^7 + x + 1
        let w1 = [2, 0, 0, 0, 0, 0, 0, 1];
        let w2 = [1, 1, 0, 0, 0, 0, 0, 1];
        assert!(is_squarefree_f3(&w1));
        assert!(is_squarefree_f3(&w2));
        if let Ok(d1) = evaluate_curve(w1) {
            assert_eq!((d1.n1, d1.n2, d1.n3), (4, 10, 28));
            assert_eq!((d1.a1, d1.a2, d1.a3), (0, 0, 0));
        } else {
            panic!("evaluate_curve failed on x^7+2");
        }
        if let Ok(d2) = evaluate_curve(w2) {
            assert_eq!((d2.n1, d2.n2, d2.n3), (4, 10, 46));
            assert_eq!((d2.a1, d2.a2, d2.a3), (0, 0, 6));
        } else {
            panic!("evaluate_curve failed on x^7+x+1");
        }
    }
}
