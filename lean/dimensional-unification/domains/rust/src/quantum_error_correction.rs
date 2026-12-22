//! Quantum error-correction stabilizer-code syndrome erasure & horizon area evaluator
//! mirroring `Domains.QuantumErrorCorrection`.

use crate::landauer_bit;
use crate::quantum_horizon::horizon_area_per_bits_m2;

/// Parameters of an `[[n, k, d]]` stabilizer code.
#[derive(Debug, Clone, Copy)]
pub struct QecCode {
    pub name: &'static str,
    pub n: usize,
    pub k: usize,
    pub d: usize,
}

impl QecCode {
    /// Syndrome width `s = n - k`.
    pub fn syndrome_bits(&self) -> usize {
        assert!(self.k < self.n, "stabilizer code must have k < n");
        self.n - self.k
    }

    /// Minimum Landauer heat (J) to reset the `n - k` syndrome ancillas at temperature `temp_k`.
    pub fn syndrome_heat_j(&self, temp_k: f64) -> f64 {
        (self.syndrome_bits() as f64) * landauer_bit(temp_k)
    }

    /// Temperature-independent Bekenstein–Hawking–Jacobson minimum horizon area (m²) per cycle.
    pub fn syndrome_area_m2(&self) -> f64 {
        horizon_area_per_bits_m2(self.syndrome_bits())
    }
}

/// Preset stabilizer and rotated surface codes.
pub fn preset_codes() -> [QecCode; 6] {
    [
        QecCode { name: "[[5,1,3]]", n: 5, k: 1, d: 3 },
        QecCode { name: "Steane [[7,1,3]]", n: 7, k: 1, d: 3 },
        QecCode { name: "Shor [[9,1,3]]", n: 9, k: 1, d: 3 },
        QecCode { name: "Surface d=3", n: 9, k: 1, d: 3 },
        QecCode { name: "Surface d=5", n: 25, k: 1, d: 5 },
        QecCode { name: "Surface d=7", n: 49, k: 1, d: 7 },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn syndrome_heat_and_area_scale_linearly_with_n_minus_k() {
        let codes = preset_codes();
        let steane = codes[1];
        assert_eq!(steane.syndrome_bits(), 6);
        assert!((steane.syndrome_heat_j(0.015) - 6.0 * landauer_bit(0.015)).abs() < 1e-35);
        assert!((steane.syndrome_area_m2() - horizon_area_per_bits_m2(6)).abs() < 1e-80);
    }

    #[test]
    fn surface_code_syndrome_overhead_grows_with_distance() {
        let codes = preset_codes();
        assert!(codes[3].syndrome_area_m2() < codes[4].syndrome_area_m2());
        assert!(codes[4].syndrome_area_m2() < codes[5].syndrome_area_m2());
        assert_eq!(codes[5].syndrome_bits(), 48);
    }
}
