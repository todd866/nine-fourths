//! Molecular biology evaluator mirroring `Domains.MolecularBio`.

/// Hopfield kinetic proofreading error probability `q^r`.
pub fn proofreading_error(q: f64, steps: u32) -> f64 {
    assert!(0.0 < q && q < 1.0);
    q.powi(steps as i32)
}

/// Maximum integer proofreading checkpoints affordable under budget `power` at cost `delta_g`.
pub fn max_proofreading_steps(power: f64, delta_g: f64) -> usize {
    assert!(delta_g > 0.0);
    if power <= 0.0 {
        0
    } else {
        (power / delta_g).floor() as usize
    }
}

/// Evaluates `(fold_info, beta_locked, rel_entropy_unif_gibbs)` for a 2-state Gibbs fold.
/// Verifies `I = β * L - D(uniform ‖ gibbs) ≤ β * L`.
pub fn two_state_gibbs_fold(e0: f64, e1: f64, beta: f64) -> (f64, f64, f64) {
    let w0 = (-beta * e0).exp();
    let w1 = (-beta * e1).exp();
    let z = w0 + w1;
    let p0 = w0 / z;
    let p1 = w1 / z;
    let h_unif = 2.0_f64.ln();
    let h_gibbs = -(p0 * p0.ln() + p1 * p1.ln());
    let fold_info = h_unif - h_gibbs;
    let e_unif = 0.5 * (e0 + e1);
    let e_gibbs = p0 * e0 + p1 * e1;
    let locked = e_unif - e_gibbs;
    let rel_ent = 0.5 * (0.5 / p0).ln() + 0.5 * (0.5 / p1).ln();
    (fold_info, beta * locked, rel_ent)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proofreading_decays_strictly_and_caps_by_atp() {
        let e0 = proofreading_error(0.01, 0);
        let e1 = proofreading_error(0.01, 1);
        let e2 = proofreading_error(0.01, 2);
        assert!(e2 > 0.0 && e2 < e1 && e1 < e0);
        assert_eq!(max_proofreading_steps(0.0, 1.0), 0);
        assert_eq!(max_proofreading_steps(3.7, 1.0), 3);
    }

    #[test]
    fn gibbs_fold_identity_and_zero_characterization() {
        let (info0, bl0, d0) = two_state_gibbs_fold(0.0, 2.0, 0.0);
        assert!(info0.abs() < 1e-12 && bl0.abs() < 1e-12 && d0.abs() < 1e-12);

        let (info_flat, bl_flat, _) = two_state_gibbs_fold(1.5, 1.5, 3.0);
        assert!(info_flat.abs() < 1e-12 && bl_flat.abs() < 1e-12);

        let (info, bl, rel) = two_state_gibbs_fold(0.0, 1.2, 1.5);
        assert!((info - (bl - rel)).abs() < 1e-12);
        assert!(rel >= -1e-12);
        assert!(info <= bl + 1e-12);
        assert!(info > 0.0);
    }
}
