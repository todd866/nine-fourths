//! Finite-time thermodynamic speed-limit evaluator mirroring `Domains.FiniteTimeThermo`.

use crate::{landauer_bit, total_bridge_floor};

/// Effective upkeep fraction `α_eff = α + c₁ / (τ · k_B T ln 2)`.
pub fn effective_alpha(temp_k: f64, alpha: f64, c1: f64, tau: f64) -> f64 {
    assert!(tau > 0.0);
    alpha + c1 / (tau * landauer_bit(temp_k))
}

/// Finite-time bridge floor `totalBridgeFloor(k) + (c₀ + c₁ k) / τ`.
pub fn finite_time_bridge_floor(
    temp_k: f64,
    m: usize,
    alpha: f64,
    c0: f64,
    c1: f64,
    tau: f64,
    k: usize,
) -> f64 {
    assert!(tau > 0.0);
    total_bridge_floor(temp_k, m, alpha, k) + (c0 + c1 * (k as f64)) / tau
}

/// Sweeps `k = 0..=k_max` and returns `(k_min, floor_min)`.
pub fn sweep_finite_time_min(
    temp_k: f64,
    m: usize,
    alpha: f64,
    c0: f64,
    c1: f64,
    tau: f64,
    k_max: usize,
) -> (usize, f64) {
    let mut best_k = 0usize;
    let mut best_v = finite_time_bridge_floor(temp_k, m, alpha, c0, c1, tau, 0);
    for k in 1..=k_max {
        let v = finite_time_bridge_floor(temp_k, m, alpha, c0, c1, tau, k);
        if v < best_v {
            best_v = v;
            best_k = k;
        }
    }
    (best_k, best_v)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_time_preserves_goldilocks_when_alpha_eff_lt_one() {
        let t = 300.0;
        let bit = landauer_bit(t);
        let c0 = 0.2 * bit;
        let c1 = 0.25 * bit;
        let tau = 1.0;
        let a_eff = effective_alpha(t, 0.3, c1, tau);
        assert!(a_eff > 0.3 && a_eff < 1.0);
        let (k_min, v_min) = sweep_finite_time_min(t, 6, 0.3, c0, c1, tau, 12);
        assert_eq!(k_min, 6);
        assert!(v_min > total_bridge_floor(t, 6, 0.3, 6));
        assert!(
            finite_time_bridge_floor(t, 6, 0.3, c0, c1, 2.0, 6)
                < finite_time_bridge_floor(t, 6, 0.3, c0, c1, 1.0, 6)
        );
    }

    #[test]
    fn ultra_fast_regime_collapses_optimum_to_zero() {
        let t = 300.0;
        let bit = landauer_bit(t);
        let c0 = 0.1 * bit;
        let c1 = 0.9 * bit;
        let tau = 0.5;
        assert!(effective_alpha(t, 0.3, c1, tau) > 1.0);
        let (k_min, _) = sweep_finite_time_min(t, 6, 0.3, c0, c1, tau, 12);
        assert_eq!(k_min, 0);
    }
}
