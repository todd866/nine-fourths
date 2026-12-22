//! Dual-bubble adversarial probe-response heat evaluator mirroring `Domains.AdversarialGameTheory`.

use crate::landauer_bit;

/// Returns `(opponent_min_states, probe_reset_heat_j)` for resolving `n_bits` independent
/// binary strategy bits across a low-dimensional crust channel at temperature `temp_k`.
pub fn strategy_interrogation_floor(n_bits: u32, temp_k: f64) -> (u64, f64) {
    let states = 1u64 << n_bits;
    let heat = (n_bits as f64) * landauer_bit(temp_k);
    (states, heat)
}

/// Returns `(ticks_a, ticks_b, total_heat_j)` for silent mutual deadband equilibrium.
pub fn silent_equilibrium_cost() -> (usize, usize, f64) {
    (0, 0, 0.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn silent_equilibrium_pays_zero_heat() {
        assert_eq!(silent_equilibrium_cost(), (0, 0, 0.0));
    }

    #[test]
    fn strategy_resolution_scales_exponentially_in_states_and_linearly_in_heat() {
        let (s1, h1) = strategy_interrogation_floor(1, 300.0);
        let (s8, h8) = strategy_interrogation_floor(8, 300.0);
        assert_eq!(s1, 2);
        assert_eq!(s8, 256);
        assert!((h8 - 8.0 * h1).abs() < 1e-30);
    }
}
