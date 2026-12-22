//! Quantum chemistry evaluator mirroring `Domains.QuantumChemistry`.

use crate::{landauer_bit, total_bridge_floor, N_A};

pub const STD_TEMP_K: f64 = 298.15;

/// Landauer erasure energy per mole of bits (kJ/mol) at temperature `temp_k`.
pub fn landauer_kj_per_mol(temp_k: f64) -> f64 {
    landauer_bit(temp_k) * N_A / 1000.0
}

/// Evaluates `total_bridge_floor` over `k = 0..=max_k` and returns `(k_min, values)`.
pub fn sweep_goldilocks_curve(temp_k: f64, m: usize, alpha: f64, max_k: usize) -> (usize, Vec<f64>) {
    assert!(0.0 < alpha && alpha < 1.0 && max_k >= m);
    let vals: Vec<f64> = (0..=max_k)
        .map(|k| total_bridge_floor(temp_k, m, alpha, k))
        .collect();
    let (k_min, _) = vals
        .iter()
        .enumerate()
        .min_by(|a, b| a.1.partial_cmp(b.1).unwrap())
        .unwrap();
    (k_min, vals)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn room_temp_landauer_kj_per_mol() {
        let kj = landauer_kj_per_mol(STD_TEMP_K);
        // R * T * ln 2 ≈ 8.31446 * 298.15 * 0.69315 / 1000 ≈ 1.718 kJ/mol
        assert!((kj - 1.7183).abs() < 0.002);
    }

    #[test]
    fn unimodal_turnover_unique_minimum_at_m() {
        let m = 6;
        let (k_min, vals) = sweep_goldilocks_curve(STD_TEMP_K, m, 0.3, 12);
        assert_eq!(k_min, m);
        for k in 0..m {
            assert!(vals[k + 1] < vals[k], "expected strict decrease up to m");
        }
        for k in m..12 {
            assert!(vals[k] < vals[k + 1], "expected strict increase above m");
        }
    }
}
