//! Computable MR physics, biological physics, and neuroradiology equations verified against
//! machine-checked Lean 4 golden vectors in `lean/mathlib/NeuroImaging/`.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod bio;
pub mod contrast_perfusion;
pub mod diffusion_swi;
pub mod fmri;
pub mod rat;
pub mod signals;

#[cfg(test)]
mod tests {
    use std::f64::consts::PI;

    use crate::bio::{
        balloon_eigenvalues_rat, bold_linear_approx_rat, bold_obata_rat,
        cable_segment_conductance_rat, cmro2_rat, delta_chi_blood_rat, effective_diffusivity_rat,
        ghk_ratio_rat, hill_saturation_rat, membrane_tau_rat, msd_rat, oef_rat,
        poiseuille_flow_div_pi_rat, rall_sqrt_check_rat,
    };
    use crate::contrast_perfusion::{
        alsop2015_pcasl_cbf, alsop2015_pcasl_cbf_rat, mtt_rat, r1_gd_rat, r2_gd_rat,
        spgr_gd_signal, spgr_gd_turnover_pi_half, t1_gd_rat, t2_gd_rat, tofts_const_cp,
        tofts_step_rat, tsvd_inv_rat,
    };
    use crate::diffusion_swi::{
        adc_two_point, b_value_rect_rat, chem_shift_pixels_rat, chemical_shift_ppm_rat,
        dipole_kernel, dipole_kernel_rat, epi_distortion_pixels_rat, fa_sq_rat,
        fractional_anisotropy, gibbs_m3_coeff_rat, gre_phase_rat, j_coupling_modulation, md_rat,
        metabolite_ppm_rat, pns_threshold_rat, sar_proxy_rat, stejskal_tanner,
        step_fourier_partial_sum, swi_phase_mask, swi_phase_mask_norm_rat, BrainMetabolite,
    };
    use crate::fmri::{
        bold_sensitivity, cv_pca_shared_variance, ols_solve, participation_ratio,
        participation_ratio_rat, pearson_corr, phase_randomised_surrogate, power_spectrum,
        same_half_variance, two_echo_fit,
    };
    use crate::rat::Rat;
    use crate::signals::{
        bloch_purity_rat, curie_m0_rat, dir_mz_rat, ernst_angle, flair_null_ti, flip_angle_rat,
        fov_rat, inversion_recovery_mz, inversion_recovery_mz_rat, k_step_rat, larmor_freq_mhz_rat,
        opt_t2_contrast_te, resolution_rat, snr_sq_rat, spgr_signal, spgr_signal_rat,
        spin_echo_signal_rat, spoiled_steady_mz_rat, spoiled_steady_transverse_rat,
        t1_nominal_3t_rat, t2_nominal_3t_rat, t2_star_rat, two_tissue_t2_contrast,
        two_tissue_t2_contrast_rat, BrainTissue3T, Nucleus,
    };

    /// Matches `NeuroImaging.Axioms` exact rational golden vectors.
    #[test]
    fn lean_core_golden_vectors() {
        assert_eq!(bloch_purity_rat(Rat::ONE, Rat::ZERO, Rat::ZERO), Rat::ONE);
        assert_eq!(
            bloch_purity_rat(Rat::ZERO, Rat::ZERO, Rat::ZERO),
            Rat::new(1, 2)
        );
        assert_eq!(
            bloch_purity_rat(Rat::new(1, 2), Rat::ZERO, Rat::ZERO),
            Rat::new(5, 8)
        );

        let three = Rat::from_int(3);
        assert_eq!(
            larmor_freq_mhz_rat(Nucleus::H1, three),
            Rat::new(127_732_434, 1_000_000)
        );
        assert_eq!(
            larmor_freq_mhz_rat(Nucleus::C13, three),
            Rat::new(321_252, 10_000)
        );
        assert_eq!(
            larmor_freq_mhz_rat(Nucleus::Na23, three),
            Rat::new(33_786, 1_000)
        );
        assert_eq!(
            larmor_freq_mhz_rat(Nucleus::P31, three),
            Rat::new(51_705, 1_000)
        );
        assert_eq!(
            larmor_freq_mhz_rat(Nucleus::F19, three),
            Rat::new(120_234, 1_000)
        );
        assert_eq!(
            larmor_freq_mhz_rat(Nucleus::Xe129, three),
            Rat::new(-35_331, 1_000)
        );

        assert_eq!(
            curie_m0_rat(
                Rat::from_int(1),
                Rat::from_int(2),
                Rat::from_int(3),
                Rat::from_int(4),
                Rat::from_int(5),
            ),
            Rat::new(36, 5)
        );
        assert_eq!(
            flip_angle_rat(Rat::from_int(42), Rat::from_int(5), Rat::new(1, 100)),
            Rat::new(21, 10)
        );

        assert_eq!(
            spoiled_steady_mz_rat(Rat::ONE, Rat::new(3, 5), Rat::new(3, 5)),
            Rat::new(5, 8)
        );
        assert_eq!(
            spoiled_steady_transverse_rat(Rat::ONE, Rat::new(3, 5), Rat::new(4, 5), Rat::new(3, 5)),
            Rat::new(1, 2)
        );
        assert_eq!(
            t2_star_rat(Rat::new(1, 10), Rat::from_int(3), Rat::from_int(5)),
            Rat::new(1, 25)
        );
        assert_eq!(fov_rat(Rat::from_int(4)), Rat::new(1, 4));
        assert_eq!(resolution_rat(Rat::from_int(512)), Rat::new(1, 1024));
        assert_eq!(
            k_step_rat(Rat::from_int(42), Rat::new(1, 100), Rat::new(1, 1000)),
            Rat::new(21, 50_000)
        );
        assert_eq!(
            snr_sq_rat(Rat::ONE, Rat::from_int(2), Rat::ONE, Rat::ONE),
            Rat::from_int(4)
        );
        assert_eq!(
            spgr_signal_rat(
                Rat::ONE,
                Rat::new(4, 5),
                Rat::new(3, 5),
                Rat::new(3, 5),
                Rat::new(1, 2),
            ),
            Rat::new(1, 4)
        );
        assert_eq!(
            spin_echo_signal_rat(Rat::ONE, Rat::new(1, 4), Rat::new(1, 2)),
            Rat::new(3, 8)
        );
        assert_eq!(
            inversion_recovery_mz_rat(Rat::ONE, Rat::new(1, 2)),
            Rat::ZERO
        );
    }

    /// Matches `NeuroImaging.Bio.Audit` exact rational golden vectors.
    #[test]
    fn lean_bio_golden_vectors() {
        assert_eq!(
            ghk_ratio_rat(
                Rat::ONE,
                Rat::new(1, 25),
                Rat::new(9, 20),
                Rat::from_int(5),
                Rat::from_int(140),
                Rat::from_int(145),
                Rat::from_int(12),
                Rat::from_int(120),
                Rat::from_int(4),
            ),
            Rat::new(315, 4862)
        );
        assert_eq!(
            membrane_tau_rat(Rat::from_int(100_000_000), Rat::new(1, 10_000_000_000)),
            Rat::new(1, 100)
        );
        assert!(rall_sqrt_check_rat(
            Rat::from_int(6),
            &[Rat::from_int(3), Rat::from_int(4), Rat::from_int(5)]
        ));
        assert_eq!(
            cable_segment_conductance_rat(Rat::from_int(2), Rat::new(1, 2), Rat::ONE),
            Rat::new(8, 5)
        );
        assert_eq!(msd_rat(3, Rat::new(3, 1000), Rat::ONE), Rat::new(9, 500));
        assert_eq!(
            effective_diffusivity_rat(Rat::new(3, 1000), Rat::new(8, 5).pow(2)),
            Rat::new(3, 2560)
        );
        assert_eq!(
            hill_saturation_rat(Rat::from_int(27), Rat::from_int(27), 3),
            Rat::new(1, 2)
        );
        assert_eq!(
            oef_rat(Rat::from_int(20), Rat::from_int(12)),
            Rat::new(2, 5)
        );
        assert_eq!(
            cmro2_rat(Rat::new(2, 5), Rat::from_int(50), Rat::from_int(20)),
            Rat::from_int(400)
        );
        assert_eq!(
            poiseuille_flow_div_pi_rat(
                Rat::from_int(16),
                Rat::from_int(2),
                Rat::ONE,
                Rat::from_int(2)
            ),
            Rat::from_int(16)
        );
        assert_eq!(
            delta_chi_blood_rat(Rat::new(2, 5), Rat::new(3, 5), Rat::new(27, 100_000_000)),
            Rat::new(27, 625_000_000)
        );
        assert_eq!(
            balloon_eigenvalues_rat(Rat::new(2, 5), Rat::from_int(2), Rat::ZERO),
            (Rat::new(-5, 4), Rat::new(-1, 2))
        );
        assert_eq!(
            bold_obata_rat(
                Rat::new(3, 100),
                Rat::from_int(7),
                Rat::from_int(2),
                Rat::from_int(2),
                Rat::new(6, 5),
                Rat::new(4, 5),
            ),
            Rat::new(1, 20)
        );
        assert_eq!(
            bold_linear_approx_rat(Rat::new(3, 100), Rat::from_int(-1)),
            Rat::new(3, 100)
        );
    }

    /// Matches `NeuroImaging.Radiology.Audit` exact rational golden vectors.
    #[test]
    fn lean_radiology_golden_vectors() {
        assert_eq!(
            t1_nominal_3t_rat(BrainTissue3T::WhiteMatter),
            Rat::new(832, 1000)
        );
        assert_eq!(
            t2_nominal_3t_rat(BrainTissue3T::WhiteMatter),
            Rat::new(80, 1000)
        );
        assert_eq!(
            t1_nominal_3t_rat(BrainTissue3T::GreyMatter),
            Rat::new(1331, 1000)
        );
        assert_eq!(
            t2_nominal_3t_rat(BrainTissue3T::GreyMatter),
            Rat::new(110, 1000)
        );
        assert_eq!(t1_nominal_3t_rat(BrainTissue3T::Csf), Rat::new(4163, 1000));
        assert_eq!(t2_nominal_3t_rat(BrainTissue3T::Csf), Rat::from_int(2));

        assert_eq!(
            dir_mz_rat(Rat::ONE, Rat::new(1, 2), Rat::new(1, 2)),
            Rat::new(1, 2)
        );
        assert_eq!(
            dir_mz_rat(Rat::ONE, Rat::new(1, 4), Rat::new(2, 3)),
            Rat::ZERO
        );
        assert_eq!(
            two_tissue_t2_contrast_rat(Rat::new(1, 4), Rat::new(3, 4)),
            Rat::new(1, 2)
        );

        assert_eq!(
            r1_gd_rat(Rat::ONE, Rat::from_int(4), Rat::new(1, 2)),
            Rat::from_int(3)
        );
        assert_eq!(
            r2_gd_rat(Rat::from_int(10), Rat::from_int(5), Rat::new(1, 2)),
            Rat::new(25, 2)
        );
        assert_eq!(
            t1_gd_rat(Rat::ONE, Rat::from_int(4), Rat::new(1, 2)),
            Rat::new(1, 3)
        );
        assert_eq!(
            t2_gd_rat(Rat::new(1, 10), Rat::from_int(5), Rat::new(1, 2)),
            Rat::new(2, 25)
        );
        assert_eq!(
            tofts_step_rat(
                Rat::new(1, 5),
                Rat::new(1, 2),
                Rat::new(1, 10),
                Rat::from_int(4),
                Rat::ONE,
            ),
            Rat::new(103, 100)
        );

        assert_eq!(mtt_rat(Rat::from_int(4), Rat::new(4, 5)), Rat::from_int(5));
        assert_eq!(
            tsvd_inv_rat(Rat::new(1, 2), Rat::new(1, 4)),
            Rat::from_int(2)
        );
        assert_eq!(tsvd_inv_rat(Rat::new(1, 10), Rat::new(1, 4)), Rat::ZERO);
        assert_eq!(
            alsop2015_pcasl_cbf_rat(
                Rat::new(9, 10),
                Rat::new(1, 100),
                Rat::new(3, 4),
                Rat::new(3, 2),
                Rat::ONE,
                Rat::from_int(2),
                Rat::new(1, 2),
            ),
            Rat::from_int(96)
        );

        assert_eq!(
            b_value_rect_rat(
                Rat::from_int(10),
                Rat::from_int(2),
                Rat::new(3, 10),
                Rat::ONE
            ),
            Rat::new(162, 5)
        );
        assert_eq!(
            md_rat(Rat::from_int(3), Rat::ONE, Rat::from_int(2)),
            Rat::from_int(2)
        );
        assert_eq!(
            fa_sq_rat(Rat::from_int(2), Rat::ONE, Rat::ONE),
            Rat::new(1, 6)
        );
        assert_eq!(fa_sq_rat(Rat::from_int(3), Rat::ZERO, Rat::ZERO), Rat::ONE);
        assert_eq!(
            fa_sq_rat(Rat::from_int(2), Rat::from_int(2), Rat::from_int(2)),
            Rat::ZERO
        );

        assert_eq!(
            gre_phase_rat(Rat::from_int(42), Rat::new(1, 1000), Rat::new(1, 20)),
            Rat::new(-21, 10_000)
        );
        assert_eq!(swi_phase_mask_norm_rat(Rat::new(-1, 4)), Rat::new(3, 4));
        assert_eq!(swi_phase_mask_norm_rat(Rat::new(1, 2)), Rat::ONE);
        assert_eq!(swi_phase_mask_norm_rat(Rat::new(-3, 2)), Rat::ZERO);
        assert_eq!(dipole_kernel_rat(Rat::ONE, Rat::ONE, Rat::ONE), Rat::ZERO);
        assert_eq!(
            dipole_kernel_rat(Rat::ZERO, Rat::ZERO, Rat::ONE),
            Rat::new(-2, 3)
        );
        assert_eq!(
            dipole_kernel_rat(Rat::ONE, Rat::ZERO, Rat::ZERO),
            Rat::new(1, 3)
        );

        assert_eq!(
            chemical_shift_ppm_rat(Rat::new(1_000_002, 1_000_000), Rat::ONE),
            Rat::from_int(2)
        );
        assert_eq!(metabolite_ppm_rat(BrainMetabolite::Naa), Rat::new(201, 100));
        assert_eq!(
            metabolite_ppm_rat(BrainMetabolite::Lactate),
            Rat::new(133, 100)
        );

        assert_eq!(
            participation_ratio_rat(&[Rat::from_int(3), Rat::ONE, Rat::ZERO]),
            Rat::new(8, 5)
        );
        assert_eq!(
            participation_ratio_rat(&[Rat::from_int(2), Rat::from_int(2), Rat::from_int(2)]),
            Rat::from_int(3)
        );
        assert_eq!(
            participation_ratio_rat(&[Rat::from_int(5), Rat::ZERO, Rat::ZERO]),
            Rat::ONE
        );

        assert_eq!(
            sar_proxy_rat(
                Rat::ONE,
                Rat::from_int(3),
                Rat::from_int(2),
                Rat::new(1, 100),
                Rat::new(1, 10),
            ),
            Rat::from_int(36_000)
        );
        assert_eq!(
            pns_threshold_rat(
                Rat::from_int(20),
                Rat::new(36, 100_000),
                Rat::new(36, 100_000)
            ),
            Rat::from_int(40)
        );
        assert_eq!(
            chem_shift_pixels_rat(Rat::from_int(440), Rat::from_int(220)),
            Rat::from_int(2)
        );
        assert_eq!(
            epi_distortion_pixels_rat(
                Rat::from_int(42_000_000),
                Rat::new(1, 1_000_000),
                Rat::from_int(64),
                Rat::new(1, 2000),
            ),
            Rat::new(168, 125)
        );
        assert_eq!(gibbs_m3_coeff_rat(), Rat::new(14, 15));
    }

    /// Numerical verification of continuous formulas and optimality theorems.
    #[test]
    fn numerical_physics_invariants() {
        // Ernst angle maximises SPGR
        let tr = 0.02;
        let t1 = 1.0;
        let alpha_e = ernst_angle(tr, t1);
        let s_opt = spgr_signal(1.0, t1, 0.04, alpha_e, tr, 0.005);
        for deg in [5.0_f64, 15.0, 30.0, 60.0, 90.0] {
            let s = spgr_signal(1.0, t1, 0.04, deg.to_radians(), tr, 0.005);
            assert!(s <= s_opt + 1e-12);
        }

        // FLAIR nulling CSF and positive WM/GM sign
        let t1_csf = 4.163;
        let ti_flair = flair_null_ti(t1_csf);
        assert!(inversion_recovery_mz(1.0, t1_csf, ti_flair).abs() < 1e-12);
        assert!(inversion_recovery_mz(1.0, 0.832, ti_flair) > 0.0);
        assert!(inversion_recovery_mz(1.0, 1.331, ti_flair) > 0.0);

        // Two-tissue T2 contrast optimum TE
        let te_opt = opt_t2_contrast_te(0.080, 0.110);
        let c_opt = two_tissue_t2_contrast(0.080, 0.110, te_opt);
        for te in [0.02, 0.05, 0.09, 0.12, 0.20] {
            assert!(two_tissue_t2_contrast(0.080, 0.110, te) <= c_opt + 1e-12);
        }

        // Gadolinium SPGR turnover at alpha = pi/2
        let c_star = spgr_gd_turnover_pi_half(0.8, 4.5, 5.5, 0.015, 0.005);
        assert!(c_star > 0.0);
        let s_star = spgr_gd_signal(1.0, 0.8, 20.0, 4.5, 5.5, PI / 2.0, 0.015, 0.005, c_star);
        for c in [0.0, c_star * 0.5, c_star * 1.5, c_star * 4.0] {
            let s = spgr_gd_signal(1.0, 0.8, 20.0, 4.5, 5.5, PI / 2.0, 0.015, 0.005, c);
            assert!(s <= s_star + 1e-12);
        }

        // Tofts constant plasma uptake approaches Ktrans * c0 / kep
        let ct_inf = tofts_const_cp(0.1, 0.5, 2.0, 100.0);
        assert!((ct_inf - 0.4).abs() < 1e-10);

        // ASL pCASL roundtrip
        let cbf = alsop2015_pcasl_cbf(0.9, 0.008, 0.85, 1.65, 1.0, 1.8, 1.8);
        assert!(cbf > 30.0 && cbf < 120.0);

        // Stejskal-Tanner + ADC recovery
        let b = 1000.0;
        let d = 0.00075;
        let s = stejskal_tanner(100.0, b, d);
        assert!((adc_two_point(100.0, s, b) - d).abs() < 1e-12);

        // FA bounds in [0, 1]
        let fa = fractional_anisotropy(1.7e-3, 0.3e-3, 0.2e-3);
        assert!((0.0..=1.0).contains(&fa));
        assert!((dipole_kernel(1.0, 1.0, 1.0)).abs() < 1e-12);
        assert!((swi_phase_mask(-PI / 2.0) - 0.5).abs() < 1e-12);
        assert!((j_coupling_modulation(7.0, 1.0 / 7.0) + 1.0).abs() < 1e-12);

        // BOLD TE optimum = T2* and two-echo separation
        let t2s = 0.035;
        let sens_opt = bold_sensitivity(100.0, t2s, t2s);
        for te in [0.01, 0.025, 0.05, 0.08] {
            assert!(bold_sensitivity(100.0, t2s, te) < sens_opt);
        }
        let (r2s_hat, s0_hat) = two_echo_fit(
            0.014,
            0.042,
            120.0 * (-28.0 * 0.014_f64).exp(),
            120.0 * (-28.0 * 0.042_f64).exp(),
        );
        assert!((r2s_hat - 28.0).abs() < 1e-10);
        assert!((s0_hat - 120.0).abs() < 1e-10);

        // Gibbs ~9% overshoot at M = 3, x = pi/6
        let g3 = step_fourier_partial_sum(3, PI / 6.0);
        assert!(g3 > 1.094 && g3 < 1.095);
    }

    /// Numerical verification of fMRI GLM OLS, PR bounds, cvPCA unbiasedness, and surrogates.
    #[test]
    fn fmri_statistics_and_surrogates() {
        // OLS exact recovery on noiseless design y = 2 + 3 x
        let design = vec![
            vec![1.0, 0.0],
            vec![1.0, 1.0],
            vec![1.0, 2.0],
            vec![1.0, 3.0],
        ];
        let y = vec![2.0, 5.0, 8.0, 11.0];
        let beta = ols_solve(&design, &y).expect("design full rank");
        assert!((beta[0] - 2.0).abs() < 1e-12);
        assert!((beta[1] - 3.0).abs() < 1e-12);

        // Pearson correlation bounds
        let r = pearson_corr(&[1.0, 2.0, 3.0, 4.0], &[2.0, 4.0, 6.0, 8.0]);
        assert!((r - 1.0).abs() < 1e-12);

        // PR bounds: 1 <= PR <= rank
        let pr = participation_ratio(&[4.0, 2.0, 1.0, 0.0]);
        assert!((1.0..=3.0).contains(&pr));

        // Exact split-half cvPCA unbiasedness on finite product space
        // Signal s in {+2, -2} (variance 4); independent zero-mean perturbations e1, e2 in {+1, -1} (variance 1)
        let mut h1 = Vec::new();
        let mut h2 = Vec::new();
        for &s in &[-2.0, 2.0] {
            for &e1 in &[-1.0, 1.0] {
                for &e2 in &[-1.0, 1.0] {
                    h1.push(vec![s + e1, 0.0]);
                    h2.push(vec![s + e2, 0.0]);
                }
            }
        }
        let u = vec![1.0, 0.0];
        let cv = cv_pca_shared_variance(&h1, &h2, &u);
        let same = same_half_variance(&h1, &u);
        assert!((cv - 4.0).abs() < 1e-12);
        assert!((same - 5.0).abs() < 1e-12);

        // Phase-randomised surrogate preserves exact DFT power spectrum
        let ts = vec![
            1.2, -0.5, 0.8, 2.1, -1.4, 0.3, 0.9, -0.7, 1.5, -0.2, 0.4, -1.1,
        ];
        let p_orig = power_spectrum(&ts);
        let surr = phase_randomised_surrogate(&ts, 0x5EED_CAFE);
        let p_surr = power_spectrum(&surr);
        assert_eq!(p_orig.len(), p_surr.len());
        for (a, b) in p_orig.iter().zip(p_surr.iter()) {
            assert!((a - b).abs() < 1e-10, "power mismatch: {a} vs {b}");
        }
        // Surrogate should actually differ from original time series
        let l2_diff: f64 = ts
            .iter()
            .zip(surr.iter())
            .map(|(a, b)| (a - b).powi(2))
            .sum();
        assert!(l2_diff > 1e-3);
    }
}
