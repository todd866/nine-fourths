//! Dark-bulk gravitational excess & fold-crumple-relaxation evaluator
//! mirroring `DimensionalUnification.S11`.

use crate::molecular_bio::two_state_gibbs_fold;

/// Ratio `δA_total / δA_EM = 1 + δA_dark / δA_EM` when silent interior bulk modes contribute
/// horizon area `δA_dark > 0` with zero additional EM crust ticks.
pub fn gravitational_luminous_ratio(a_em: f64, a_dark: f64) -> f64 {
    assert!(a_em > 0.0 && a_dark >= 0.0);
    (a_em + a_dark) / a_em
}

/// Evaluates a 3-stage fold-crumple-relaxation arch on a 2-state energy gap `(0.0, gap)`:
/// returns `(info_unfolded, info_crumpled, locked_crumpled, info_heat_death)`.
pub fn fold_crumple_relaxation_arch(gap: f64, beta_mid: f64) -> (f64, f64, f64, f64) {
    assert!(gap > 0.0 && beta_mid > 0.0);
    let (i0, _, _) = two_state_gibbs_fold(0.0, gap, 0.0);
    let (i_mid, b_locked_mid, _) = two_state_gibbs_fold(0.0, gap, beta_mid);
    let locked_mid = b_locked_mid / beta_mid;
    let (i_flat, _, _) = two_state_gibbs_fold(0.0, 0.0, beta_mid);
    (i0, i_mid, locked_mid, i_flat)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dark_bulk_ratio_exceeds_one_and_matches_planck_reference() {
        let r_zero = gravitational_luminous_ratio(1.0, 0.0);
        assert!((r_zero - 1.0).abs() < 1e-12);
        // Empirical cosmological reference (not derived): Ω_DM / Ω_b ≈ 5.36
        let r_cosmo = gravitational_luminous_ratio(1.0, 5.36);
        assert!(r_cosmo > 1.0);
        assert!((r_cosmo - 6.36).abs() < 1e-12);
        assert!(gravitational_luminous_ratio(1.0, 6.0) > r_cosmo);
    }

    #[test]
    fn fold_crumple_relaxation_peaks_in_mid_epoch() {
        let (i0, i_mid, locked_mid, i_flat) = fold_crumple_relaxation_arch(1.5, 2.0);
        assert!(i0.abs() < 1e-12);
        assert!(i_mid > 0.0);
        assert!(locked_mid > 0.0);
        assert!(i_flat.abs() < 1e-12);
    }
}
