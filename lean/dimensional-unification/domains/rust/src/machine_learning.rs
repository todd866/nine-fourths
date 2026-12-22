//! Machine learning latent-translator evaluator mirroring `Domains.MachineLearning`.

use crate::{landauer_bit, total_bridge_floor};

/// Exhaustively verifies that none of the 4 Boolean functions `Bool -> Bool` translates
/// `π1(x0, x1) = x0` into `π2(x0, x1) = x0 ^ x1`.
pub fn direct_1bit_translator_exists() -> bool {
    let inputs = [(false, false), (false, true), (true, false), (true, true)];
    for f0 in [false, true] {
        for f1 in [false, true] {
            let ok = inputs.iter().all(|&(x0, x1)| {
                let pred = if x0 { f1 } else { f0 };
                pred == (x0 ^ x1)
            });
            if ok {
                return true;
            }
        }
    }
    false
}

/// Exact bijection `encode`/`decode` over a 2-bit latent space preserving Shannon entropy (`ΔH = 0`).
pub fn latent_2bit_roundtrip_entropy_delta(probs: [f64; 4]) -> f64 {
    let h = |ps: &[f64]| -> f64 {
        -ps.iter()
            .filter(|&&p| p > 0.0)
            .map(|&p| p * p.ln())
            .sum::<f64>()
    };
    // Controlled-XOR bijection (x0, x1) <-> (x0, x0 ^ x1)
    let mut mapped = [0.0; 4];
    for idx in 0..4usize {
        let x0 = (idx & 1) != 0;
        let x1 = (idx & 2) != 0;
        let y0 = x0;
        let y1 = x0 ^ x1;
        let dst = (y0 as usize) | ((y1 as usize) << 1);
        mapped[dst] = probs[idx];
    }
    (h(&mapped) - h(&probs)).abs()
}

/// Maximum latent bit-width sustainable under energy budget `power_j` at temperature `temp_k`.
pub fn budget_depth_cap(temp_k: f64, alpha: f64, power_j: f64) -> f64 {
    assert!(0.0 < alpha && power_j >= 0.0);
    power_j / (alpha * landauer_bit(temp_k))
}

/// Returns true iff `k = m` strictly beats every other `k` in `0..=max_k`.
pub fn finite_latent_is_unique_min(temp_k: f64, m: usize, alpha: f64, max_k: usize) -> bool {
    let opt = total_bridge_floor(temp_k, m, alpha, m);
    (0..=max_k).filter(|&k| k != m).all(|k| opt < total_bridge_floor(temp_k, m, alpha, k))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_2bit_mismatch_and_zero_entropy_latent() {
        assert!(!direct_1bit_translator_exists());
        let probs = [0.1, 0.25, 0.15, 0.5];
        assert!(latent_2bit_roundtrip_entropy_delta(probs) < 1e-15);
        assert!(finite_latent_is_unique_min(300.0, 2, 0.2, 8));
        assert!(budget_depth_cap(300.0, 0.2, 1e-18) > 100.0);
    }
}
