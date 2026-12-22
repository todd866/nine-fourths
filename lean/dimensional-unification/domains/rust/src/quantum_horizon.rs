//! Pure-`std` quantum dephasing, von Neumann entropy, and Bekenstein–Hawking–Jacobson
//! horizon area evaluator mirroring `DimensionalUnification.S10`.

use crate::{landauer_bit, LN_2};

pub const HBAR_J_S: f64 = 1.054_571_817e-34;
pub const G_NEWTON: f64 = 6.674_30e-11;
pub const C_LIGHT: f64 = 2.997_924_58e8;

/// Planck area `ℓ_P² = ħ G / c³` (m²).
pub fn planck_area_m2() -> f64 {
    HBAR_J_S * G_NEWTON / C_LIGHT.powi(3)
}

/// Temperature-independent Bekenstein–Hawking–Jacobson minimum area per registered bit:
/// `ΔA_min(b) = 4 ln 2 · ℓ_P² · b` (m²).
pub fn horizon_area_per_bits_m2(bits: usize) -> f64 {
    horizon_area_for_real_bits_m2(bits as f64)
}

/// Continuous version of the Bekenstein–Hawking–Jacobson minimum area bound for `bits` bits.
pub fn horizon_area_for_real_bits_m2(bits: f64) -> f64 {
    assert!(bits >= 0.0);
    4.0 * LN_2 * planck_area_m2() * bits
}

/// Exact von Neumann entropy (in bits) of a `2×2` Hermitian unit-trace density matrix
/// with diagonal `(rho00, rho11)` and off-diagonal coherence `(c_re, c_im)`.
pub fn von_neumann_entropy_2x2_bits(rho00: f64, rho11: f64, c_re: f64, c_im: f64) -> f64 {
    let diff = rho00 - rho11;
    let c_sq = c_re * c_re + c_im * c_im;
    let rad = (diff * diff + 4.0 * c_sq).max(0.0).sqrt();
    let lam_p = (0.5 * (rho00 + rho11 + rad)).clamp(0.0, 1.0);
    let lam_m = (0.5 * (rho00 + rho11 - rad)).clamp(0.0, 1.0);
    let h_term = |p: f64| if p <= 0.0 { 0.0 } else { -p * p.log2() };
    h_term(lam_p) + h_term(lam_m)
}

/// Applies the 4×4 CNOT gate to `(|ψ⟩⊗|0⟩)(⟨ψ|⊗⟨0|)` (complex amplitudes `(a, b)`)
/// and returns `(global_purity, local_purity_before, local_purity_after, local_diag)`.
pub fn stinespring_cnot_dephasing(a: (f64, f64), b: (f64, f64)) -> (f64, f64, f64, [f64; 4]) {
    let norm_sq = |z: (f64, f64)| z.0 * z.0 + z.1 * z.1;
    let mul = |x: (f64, f64), y: (f64, f64)| (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0);
    let conj = |z: (f64, f64)| (z.0, -z.1);

    let psi_in = [a, (0.0, 0.0), b, (0.0, 0.0)];
    let psi_out = [a, (0.0, 0.0), (0.0, 0.0), b];

    let purity_4 = |psi: [(f64, f64); 4]| -> f64 {
        let mut s = 0.0;
        for i in 0..4 {
            for j in 0..4 {
                s += norm_sq(mul(psi[i], conj(psi[j])));
            }
        }
        s
    };

    let mut rho_local = [[(0.0, 0.0); 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let t0 = mul(psi_out[2 * i], conj(psi_out[2 * j]));
            let t1 = mul(psi_out[2 * i + 1], conj(psi_out[2 * j + 1]));
            rho_local[i][j] = (t0.0 + t1.0, t0.1 + t1.1);
        }
    }

    let purity_2_before = norm_sq(mul(a, conj(a)))
        + norm_sq(mul(a, conj(b)))
        + norm_sq(mul(b, conj(a)))
        + norm_sq(mul(b, conj(b)));
    let purity_2_after = norm_sq(rho_local[0][0])
        + norm_sq(rho_local[0][1])
        + norm_sq(rho_local[1][0])
        + norm_sq(rho_local[1][1]);

    let p_in = purity_4(psi_in);
    let p_out = purity_4(psi_out);
    assert!((p_in - p_out).abs() < 1e-12);

    (
        p_out,
        purity_2_before,
        purity_2_after,
        [
            rho_local[0][0].0,
            rho_local[0][1].0,
            rho_local[1][0].0,
            rho_local[1][1].0,
        ],
    )
}

/// End-to-end Stinespring CNOT dephasing → von Neumann entropy → Landauer heat → horizon area.
/// Returns `(s_before_bits, s_after_bits, landauer_heat_j, horizon_area_m2)`.
pub fn stinespring_full_chain(a: (f64, f64), b: (f64, f64), temp_k: f64) -> (f64, f64, f64, f64) {
    let rho00 = a.0 * a.0 + a.1 * a.1;
    let rho11 = b.0 * b.0 + b.1 * b.1;
    let c_re = a.0 * b.0 + a.1 * b.1;
    let c_im = a.1 * b.0 - a.0 * b.1;
    let s_before = von_neumann_entropy_2x2_bits(rho00, rho11, c_re, c_im);
    let s_after = von_neumann_entropy_2x2_bits(rho00, rho11, 0.0, 0.0);
    let delta_s = (s_after - s_before).max(0.0);
    let heat_j = delta_s * landauer_bit(temp_k);
    let area_m2 = horizon_area_for_real_bits_m2(delta_s);
    (s_before, s_after, heat_j, area_m2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cnot_dephases_plus_state_and_preserves_global_purity() {
        let inv_s2 = 1.0 / 2.0_f64.sqrt();
        let (p_global, p_before, p_after, rho) =
            stinespring_cnot_dephasing((inv_s2, 0.0), (inv_s2, 0.0));
        assert!((p_global - 1.0).abs() < 1e-12);
        assert!((p_before - 1.0).abs() < 1e-12);
        assert!((p_after - 0.5).abs() < 1e-12);
        assert!((rho[0] - 0.5).abs() < 1e-12);
        assert!(rho[1].abs() < 1e-12);
        assert!(rho[2].abs() < 1e-12);
        assert!((rho[3] - 0.5).abs() < 1e-12);
    }

    #[test]
    fn bekenstein_jacobson_area_per_bit_value() {
        let ap = planck_area_m2();
        let d_a = horizon_area_per_bits_m2(1);
        assert!((ap - 2.6121e-70).abs() < 1e-73);
        assert!((d_a - 7.2424e-70).abs() < 1e-73);
        assert_eq!(horizon_area_per_bits_m2(0), 0.0);
        assert!((horizon_area_per_bits_m2(4) - 4.0 * d_a).abs() < 1e-80);
    }

    #[test]
    fn stinespring_full_chain_basis_plus_and_intermediate() {
        let (sb0, sa0, h0, a0) = stinespring_full_chain((1.0, 0.0), (0.0, 0.0), 300.0);
        assert!(sb0.abs() < 1e-12 && sa0.abs() < 1e-12 && h0.abs() < 1e-30 && a0.abs() < 1e-80);

        let inv_s2 = 1.0 / 2.0_f64.sqrt();
        let (sb1, sa1, h1, a1) = stinespring_full_chain((inv_s2, 0.0), (inv_s2, 0.0), 300.0);
        assert!(sb1.abs() < 1e-12);
        assert!((sa1 - 1.0).abs() < 1e-12);
        assert!((h1 - landauer_bit(300.0)).abs() < 1e-32);
        assert!((a1 - horizon_area_per_bits_m2(1)).abs() < 1e-80);

        let (sb2, sa2, h2, a2) = stinespring_full_chain((0.8, 0.0), (0.6, 0.0), 300.0);
        assert!(sb2.abs() < 1e-12);
        assert!(sa2 > 0.0 && sa2 < 1.0);
        assert!(h2 > 0.0 && h2 < h1);
        assert!(a2 > 0.0 && a2 < a1);
    }
}
