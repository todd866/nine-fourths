//! Turbulence and fluids evaluator mirroring `Domains.TurbulenceFluids`.

use crate::bridge_erasure_floor;

pub const K41_AXIS_EXP: f64 = 0.75;
pub const K41_VOLUME_EXP: f64 = 2.25;

pub fn k41_cells_per_axis(re: f64) -> f64 {
    assert!(re >= 0.0);
    re.powf(K41_AXIS_EXP)
}

pub fn k41_dof_3d(re: f64) -> f64 {
    assert!(re >= 0.0);
    re.powf(K41_VOLUME_EXP)
}

pub fn k41_bits_needed(re: f64) -> f64 {
    assert!(re >= 1.0);
    k41_dof_3d(re).log2()
}

pub fn subgrid_heat_floor(temp_k: f64, resolved_bits: usize, subgrid_bits: usize) -> f64 {
    bridge_erasure_floor(temp_k, resolved_bits, subgrid_bits)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn k41_exponents_and_matching_dimension() {
        assert!((3.0 * K41_AXIS_EXP - K41_VOLUME_EXP).abs() < 1e-15);
        let d_match = K41_VOLUME_EXP / (3.0 - K41_VOLUME_EXP);
        assert!((d_match - 3.0).abs() < 1e-15);
    }

    #[test]
    fn k41_dof_strictly_monotone_and_subgrid_floor() {
        let mut prev = 0.0;
        for exp in 3..=8 {
            let re = 10f64.powi(exp);
            let dof = k41_dof_3d(re);
            assert!(dof > prev);
            prev = dof;
        }
        let m = k41_bits_needed(1e6).ceil() as usize;
        assert!(subgrid_heat_floor(300.0, m, m / 2) > 0.0);
        assert_eq!(subgrid_heat_floor(300.0, m, m), 0.0);
    }
}
