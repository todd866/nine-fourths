//! Neurophysiology evaluator mirroring `Domains.Neurophysiology`.

use crate::{bridge_erasure_floor, landauer_bit, total_bridge_floor, upkeep_effort};

pub const BODY_TEMP_K: f64 = 310.15;
pub const THETA_LO_MV: f64 = -70.0;
pub const THETA_HI_MV: f64 = -55.0;
/// Representative intracellular ATP hydrolysis free energy (~50 kJ/mol in J).
pub const ATP_FREE_ENERGY_J: f64 = 50_000.0 / crate::N_A;

/// Exact mirror of `S4.latchStep`.
pub fn latch_step(theta_lo: f64, theta_hi: f64, u: f64, b: bool) -> bool {
    if theta_hi <= u {
        true
    } else if u <= theta_lo {
        false
    } else {
        b
    }
}

/// Returns `(final_state, trace, switch_ticks)`.
pub fn simulate_channel(b0: bool, voltages_mv: &[f64]) -> (bool, Vec<bool>, usize) {
    let mut b = b0;
    let mut trace = Vec::with_capacity(voltages_mv.len());
    let mut ticks = 0;
    for &u in voltages_mv {
        if THETA_HI_MV <= u || u <= THETA_LO_MV {
            ticks += 1;
        }
        b = latch_step(THETA_LO_MV, THETA_HI_MV, u, b);
        trace.push(b);
    }
    (b, trace, ticks)
}

/// Ratio of one ATP hydrolysis free energy to one physiological Landauer bit at 310.15 K.
pub fn atp_to_landauer_ratio() -> f64 {
    ATP_FREE_ENERGY_J / landauer_bit(BODY_TEMP_K)
}

/// Computes `(effort_delta, erasure_avoided, net_savings, state_multiplier)` for `k1 -> k2 <= m`.
pub fn ingress_leverage(k1: usize, k2: usize, m: usize, alpha: f64) -> (f64, f64, f64, u128) {
    assert!(k1 < k2 && k2 <= m && 0.0 < alpha && alpha < 1.0);
    let d_eff = upkeep_effort(BODY_TEMP_K, alpha, k2) - upkeep_effort(BODY_TEMP_K, alpha, k1);
    let d_era = bridge_erasure_floor(BODY_TEMP_K, m, k1) - bridge_erasure_floor(BODY_TEMP_K, m, k2);
    let d_tot = total_bridge_floor(BODY_TEMP_K, m, alpha, k1)
        - total_bridge_floor(BODY_TEMP_K, m, alpha, k2);
    assert!((d_tot - (d_era - d_eff)).abs() < 1e-30);
    (d_eff, d_era, d_tot, 1u128 << (k2 - k1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subthreshold_hold_emits_zero_ticks() {
        let (final_b, trace, ticks) = simulate_channel(false, &[-62.0; 10]);
        assert!(!final_b);
        assert_eq!(ticks, 0);
        assert!(trace.iter().all(|&x| !x));
    }

    #[test]
    fn action_potential_cycle_matches_lean() {
        let (final_b, trace, ticks) = simulate_channel(false, &[-50.0, -62.0, -75.0, -62.0]);
        assert!(!final_b);
        assert_eq!(trace, vec![true, true, false, false]);
        assert_eq!(ticks, 2);
    }

    #[test]
    fn deadband_distinguishes_prior_history() {
        let (s_low, _, _) = simulate_channel(false, &[-70.0, -62.0]);
        let (s_high, _, _) = simulate_channel(false, &[-55.0, -62.0]);
        assert_ne!(s_low, s_high);
    }

    #[test]
    fn landauer_and_ingress_leverage_at_310k() {
        let bit_j = landauer_bit(BODY_TEMP_K);
        assert!((bit_j - 2.967_9e-21).abs() < 1e-24);
        assert!(atp_to_landauer_ratio() > 25.0);
        let (d_eff, d_era, d_tot, mult) = ingress_leverage(2, 6, 8, 0.25);
        assert!(d_eff < d_era);
        assert!(d_tot > 0.0);
        assert_eq!(mult, 16);
    }
}
