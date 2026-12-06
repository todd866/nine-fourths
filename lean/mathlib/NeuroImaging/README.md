# NeuroImaging

Machine-checked magnetic resonance (MR) physics and biological physics for neuroimaging in Lean 4 + Mathlib, written in the repository's whole–record ontology. Every standard textbook result is stated and proved in standard imaging-science conventions and SI/CGS units so an MR physicist, neuroscientist, or neuroimaging researcher can read and use the formulas directly without first adopting the ontology; each module also proves its ontology reading against the shared `NeuroImaging.Ontology` layer (built directly on `Whole` and `Unification`).

---

## Finalised Public API & Module Overview

Downstream modules should import `NeuroImaging` (or `NeuroImaging.Bio`, or individual submodules):

### Part I — MR Physics Core (`NeuroImaging.*`)

| Module | Namespace | Key Types & Definitions | Key Exported Theorems |
| --- | --- | --- | --- |
| `NeuroImaging.Ontology` | `NeuroImaging.Ontology` | `pauliX`, `pauliY`, `pauliZ`, `blochDensity`, `blochMState`, `phaseRotationMat`, `phaseRotationUnitary`, `t2DephasingChannel`, `ImageRecord`, `ImageRegistration`, `CarryForward`, `RestoringCut`, `ThresholdCut`, `blochPurityQ`, `transverseNormSqQ`, `Conjecture_TransverseCoherenceIsWhole`, `Conjecture_BiologicalCutsPayLandauer`, `Conjecture_BOLDFilteredRecord` | `blochDensity_eq_pauli`, `blochDensity_offDiag`, `blochDensity_trace`, `blochDensity_isHermitian`, `blochDensity_posSemidef`, `blochDensity_defines_record`, `blochDensity_purity`, `phaseRotation_blochDensity`, `phaseRotationUnitary_reversible`, `t2Dephasing_blochDensity`, `t2Dephasing_eq_generator_flow`, `t2Dephasing_solves_gksl`, `t2Dephasing_purity_lt`, `t2Dephasing_irreversible`, `completeDephasing_blockDiagonalises`, `thresholdCut_is_restoring`, `imageRecord_landauer_floor`, `imageRecord_irreversible_heat`, `finite_voxel_channel_lower`, `voxel_diagonal_is_partByPart` |
| `NeuroImaging.Spin` | `NeuroImaging.Spin` | `Vec3`, `mkVec3`, `normSq3`, `transverseNormSq`, `rotZ`, `rotX`, `rotY`, `Nucleus`, `NucleusSpec`, `nucleusSpec`, `gammaBarMHzPerT`, `gammaRadPerST`, `larmorOmega`, `larmorFreqMHz`, `larmorFreqMHzQ`, `zeemanHamiltonian`, `larmorUnitary`, `zeemanEnsemble`, `thermalPolarisation`, `equilibriumM0`, `curieM0`, `curieM0Q`, `thermalEquilibriumDensity` | `rotZ_add`, `rotZ_preserves_normSq3`, `rotX_add`, `rotX_preserves_normSq3`, `rotY_add`, `rotY_preserves_normSq3`, `gammaBarMHzPerT_ne_zero`, `larmorOmega_eq_two_pi_freq`, `precession_expectation_is_rotZ`, `larmor_precession_is_reversible_whole`, `boltzmann_polarisation_eq_tanh`, `tanh_high_temp_nonneg_bound`, `tanh_high_temp_error`, `equilibriumM0_curie_error`, `thermalEquilibrium_isDiag_and_psd` |
| `NeuroImaging.Bloch` | `NeuroImaging.Bloch` | `BlochParams`, `BlochParams.PhysicalRelaxation`, `IsBlochSolution`, `toRotatingFrame`, `fromRotatingFrame`, `freeRelaxation`, `flipAngle`, `flipAngleQ`, `rfPulseX`, `rfPulseY`, `rfPulseXMat`, `rfPulseXUnitary`, `spoiledStepMz`, `spoiledSteadyMz`, `spoiledSteadyTransverse`, `spoiledSteadyMzQ`, `spoiledSteadyTransverseQ`, `ernstAngle` | `isBlochSolution_iff_rotating`, `freeRelaxation_zero`, `freeRelaxation_add`, `freeRelaxation_solves`, `freeRelaxation_unique`, `rfPulseX_pi_half_equilibrium`, `rfPulseY_pi_half_equilibrium`, `rfPulseX_pi_inverts_z`, `rfPulseX_blochDensity`, `rfPulseX_is_reversible_whole`, `freeRelaxation_transverse_matches_t2Dephasing`, `spoiledSteadyMz_unique_fixed_point`, `spoiledSteadyTransverse_at_ernstAngle`, `ernstAngle_maximises_spoiledSignal` |
| `NeuroImaging.Echo` | `NeuroImaging.Echo` | `transverseComplex`, `SpinEnsemble`, `fidIsochromat`, `fidSignal`, `invT2Star`, `T2Star`, `T2StarQ`, `LorentzianT2StarScope`, `spinEchoIsochromat`, `spinEchoSignal`, `staticSpinEcho`, `randomPhaseExpectation`, `cpmgBlock`, `cpmgIsochromat`, `cpmgSignal`, `stimulatedEchoPathwayY` | `transverseComplex_freeRelaxation`, `transverseComplex_rfPulseX_pi`, `transverseComplex_rfPulseY_pi`, `fid_norm_le_t2_envelope`, `T2Star_le_T2`, `T2Star_lt_T2`, `lorentzianT2Star_decay`, `spinEchoIsochromat_eq`, `spinEcho_refocuses_static_offsets`, `spinEcho_pure_static_perfect_recovery`, `randomPhase_normSq_identity`, `randomPhase_strict_decay`, `independentRandomPhase_echo_decays`, `no_pulse_restores_irreversible_dephasing`, `cpmgEcho_refocuses_all_n`, `stimulatedEcho_exact_decomposition` |
| `NeuroImaging.KSpace` | `NeuroImaging.KSpace` | `kRadDiscrete`, `kCyclesDiscrete`, `kStepQ`, `ContinuumKSpaceTrajectory`, `fov`, `resolution`, `fovQ`, `resolutionQ`, `kSpaceSignal1D`, `reconstructImage1D`, `kSpaceSignal3D`, `reconstructImage3D`, `foldObject`, `undersampleKSpace`, `snrVoxel`, `snrSqQ`, `JohnsonNyquistNoiseModel`, `kSpaceRegistration` | `continuumKSpace_constant_gradient`, `fov_eq_N_mul_resolution`, `dft1D_inversion`, `kSpace3D_inversion`, `undersampleKSpace_eq_dft_fold`, `aliasing_wrapAround`, `nyquist_no_aliasing`, `aliasing_creates_record_collision`, `kSpace1D_hermitian_symmetry`, `kSpace3D_hermitian_symmetry`, `partialFourier_reconstructs_real_object`, `uncorrelated_avg_variance`, `snr_scales_voxelVolume_and_sqrt_time`, `snr_discrete_averages`, `kSpace_registration_landauer_floor`, `kSpace_channel_rank_lower` |
| `NeuroImaging.Sequences` | `NeuroImaging.Sequences` | `spgrSignal`, `spgrSignalQ`, `spinEchoSignal`, `spinEchoSignalQ`, `spinEchoSignalExact`, `inversionRecoveryMz`, `inversionRecoveryMzQ`, `nullPointTI`, `ContrastRegime` | `spgrSignal_from_bloch`, `spgrSignal_maximised_at_ernst`, `spinEchoSignal_from_bloch`, `spinEchoSignalExact_from_bloch`, `inversionRecovery_from_bloch`, `inversionRecovery_null_point_iff`, `inversionRecovery_sign_around_null`, `t1w_shorter_T1_brighter`, `t2w_longer_T2_brighter`, `pdw_higher_M0_brighter`, `pdw_long_TR_limit`, `inversion_nulling_in_record_kernel` |
| `NeuroImaging.Axioms` | `NeuroImaging.Axioms` | Core rational golden vectors & central `#print axioms` checks | `golden_blochPurityQ`, `golden_larmorFreqMHzQ_3T`, `golden_curieM0Q`, `golden_flipAngleQ`, `golden_spoiledSteady_ernst345`, `golden_T2StarQ`, `golden_kSpaceQ`, `golden_snrSqQ`, `golden_sequencesQ` |

### Part II — Biological Physics (`NeuroImaging.Bio.*`)

| Module | Namespace | Key Types & Definitions | Key Exported Theorems |
| --- | --- | --- | --- |
| `NeuroImaging.Bio.Membrane` | `NeuroImaging.Bio.Membrane` | `boltzmannFactor`, `nernstPotential`, `ghkRatio`, `ghkRatioQ`, `ghkVoltage`, `MembraneRC`, `MembraneRC.tau`, `MembraneRC.tauQ`, `MembraneRC.rcVoltage`, `capacitorEnergy`, `capacitorEnergyQ`, `spikeCut`, `MembraneCutCost` | `nernst_iff_boltzmann_equilibrium`, `ghk_reduces_to_nernst_K`, `ghk_reduces_to_nernst_Na`, `ghk_reduces_to_nernst_Cl`, `MembraneRC.rcVoltage_hasDerivAt`, `MembraneRC.rcVoltage_current_balance`, `MembraneRC.rcVoltage_tendsto_steady`, `rc_subthreshold_carry_forward`, `membrane_threshold_restores`, `membrane_cut_heat_ge_landauer`, `membrane_cut_irreversible` |
| `NeuroImaging.Bio.Cable` | `NeuroImaging.Bio.Cable` | `CableParams`, `lengthConstSqQ`, `timeConstQ`, `SatisfiesPassiveCablePDE`, `steadyDecay`, `semiInfConductance`, `RallMatch`, `rallSqrtCheckQ`, `reflectionCoeff`, `cableSegmentConductance`, `cableSegmentConductanceQ`, `DendriteTree` | `steadyDecay_solves_cable_ode`, `steadyDecay_satisfies_pde`, `steadyDecay_strictAnti`, `cylinder_lengthConst_sq`, `rall_impedance_match`, `tanh_add`, `DendriteTree.rall_tree_equivalent_cylinder`, `rallSqrtCheckQ_iff_rallMatch`, `rall_collapse_reduces_cut_floor` |
| `NeuroImaging.Bio.Diffusion` | `NeuroImaging.Bio.Diffusion` | `fickFlux1D`, `fickFluxND`, `SatisfiesDiffusion1D`, `gaussianPropagator1D`, `msdQ`, `einsteinStokesD`, `twoCompartmentMSD`, `twoCompartmentApparentD`, `RestrictedDiffusionContinuum`, `plateLongTimeMSDQ`, `sphereLongTimeMSDQ`, `effectiveDiffusivity`, `effectiveDiffusivityQ`, `volumeFraction`, `volumeFractionQ`, `adcRecordMap` | `gaussianPropagator1D_solves_diffusion`, `gaussianPropagator1D_integral_eq_one`, `integral_sq_mul_exp_neg_mul_sq`, `gaussianPropagator1D_msd`, `msd_nd`, `einsteinStokesD_anti_radius`, `twoCompartmentMSD_short_time`, `twoCompartmentMSD_long_time`, `twoCompartmentApparentD_tendsto_zero`, `tortuosity_ge_one_iff`, `adc_not_injective_on_microstructure` |
| `NeuroImaging.Bio.Haemodynamics` | `NeuroImaging.Bio.Haemodynamics` | `hillSaturation`, `hillSaturationQ`, `oef`, `oefQ`, `cmro2Q`, `poiseuilleVelocity`, `poiseuilleFlow`, `poiseuilleFlowDivPiQ`, `poiseuilleResistance`, `GrubbLaw`, `MetabolicRegistrarCoupling` | `hillSaturation_half`, `hillSaturation_bounds`, `hillSaturation_strictMono`, `oef_bounds`, `fick_principle`, `poiseuille_flow_from_profile`, `poiseuille_fourth_power_scaling`, `poiseuille_ohm_law`, `GrubbLaw.baseline`, `GrubbLaw.strictMono`, `min_oxygen_delivery_for_registration` |
| `NeuroImaging.Bio.Susceptibility` | `NeuroImaging.Bio.Susceptibility` | `cgsToSI`, `deltaChiDoWeisskoff1992CGSQ`, `deltaChiDoSpees2001CGSQ`, `deltaChiBlood`, `deltaChiBloodQ`, `cylinderFieldOffsetSI`, `cylinderFieldOffsetCGS`, `InfiniteCylinderMagnetostatics`, `StaticDephasingModel`, `r2primeQ`, `r2starQ`, `staticDephase`, `spinEcho`, `greMagnitude`, `greRecordMap` | `deltaChiBlood_fully_oxygenated`, `deltaChiBlood_strictMono_deoxy`, `cylinderFieldOffset_cgs_eq_si`, `cylinderFieldOffset_parallel_zero`, `cylinderFieldOffset_azimuthal_pi_periodic`, `cylinderFieldOffset_azimuthal_quadrupole_flip`, `cylinderFieldOffset_azimuthal_mean_zero`, `isotropic_sin_sq_average`, `StaticDephasingModel.r2star_eq_affine`, `StaticDephasingModel.r2star_strictMono_deoxy`, `susceptibility_phase_is_reversible_whole`, `staticDephase_carry_forward`, `spin_echo_refocuses_static`, `greMagnitude_le_card`, `spin_echo_recovers_canceled_gre` |
| `NeuroImaging.Bio.NeurovascularCoupling` | `NeuroImaging.Bio.NeurovascularCoupling` | `BalloonParams`, `balloonEigenvaluesQ`, `boldObata`, `boldObataQ`, `greRelativeChange`, `boldLinearApprox`, `boldLinearApproxQ`, `gammaKernel`, `doubleGammaHRF`, `discreteConvolve`, `discreteConvolveQ`, `continuousConvolve`, `AstrocyteNVCHypothesis`, `twoTapSmooth`, `alternatingDrive`, `filteredBoldRecordMap` | `BalloonParams.windkessel_balance`, `BalloonParams.pure_balloon_reduction`, `BalloonParams.steady_state_iff`, `BalloonParams.steady_state_baseline`, `BalloonParams.dvdt_hasDerivAt_v_baseline`, `BalloonParams.dqdt_hasDerivAt_v_baseline`, `BalloonParams.dqdt_hasDerivAt_q_baseline`, `BalloonParams.jacobian_stable`, `boldObata_baseline`, `bold_linearisation_error_bound`, `doubleGammaHRF_causal`, `discreteConvolve_superposition`, `discreteConvolve_shift`, `continuousConvolve_superposition`, `continuousConvolve_shift`, `astrocyte_dual_sign_flow`, `twoTapSmooth_annihilates_alternating`, `bold_filtered_record_not_injective` |
| `NeuroImaging.Bio.Astrocyte` | `NeuroImaging.Bio.Astrocyte` | `SyncytiumGraph`, `laplacianQ`, `quadFormQ`, `LiRinzelParams`, `syncytiumMeanRecordMap` | `SyncytiumGraph.laplacian_mulVec_apply`, `SyncytiumGraph.laplacian_isSymm`, `SyncytiumGraph.laplacian_quadForm`, `SyncytiumGraph.laplacian_posSemidef`, `SyncytiumGraph.laplacian_quadForm_mono`, `SyncytiumGraph.symmetric_eigenvalues₀_mono`, `SyncytiumGraph.laplacian_eigenvalues_mono`, `SyncytiumGraph.laplacian_eigenvalues_nonneg`, `SyncytiumGraph.finrank_ker_laplacian_eq_card_components`, `LiRinzelParams.total_calcium_conserved`, `LiRinzelParams.gates_bounds`, `LiRinzelParams.jPump_bounds`, `syncytium_mean_record_discards_internal_modes` |
| `NeuroImaging.Bio.Audit` | `NeuroImaging.Bio.Audit` | Biological-physics rational golden vectors & `#print axioms` checks | `golden_ghkRatio`, `golden_membraneTau`, `golden_rall345`, `golden_cableStep`, `golden_diffusion`, `golden_haemodynamics`, `golden_susceptibility`, `golden_nvc`, `golden_astrocyteQuadForm` |

### Part III — Neuroradiology Methods (`NeuroImaging.Radiology.*`)

| Module | Namespace | Key Types & Definitions | Key Exported Theorems |
| --- | --- | --- | --- |
| `NeuroImaging.Radiology.Contrasts` | `NeuroImaging.Radiology` | `ClinicalSequence`, `BrainTissue3T`, `t1Nominal3TQ`, `t2Nominal3TQ`, `t1Range3TQ`, `t2Range3TQ`, `flairNullTI`, `stirNullTI`, `dirMz`, `dirMzQ`, `twoTissueT2Contrast`, `twoTissueT2ContrastQ`, `optT2ContrastTE` | `tissue3T_nominal_in_range`, `tissue3T_t1_ordering`, `tissue3T_t2_ordering`, `BrainTissue3T.physicalRelaxation`, `flair_nulls_csf`, `flair_residual_tissue_positive`, `flair_3T_wm_gm_positive`, `stir_nulls_fat`, `stir_water_tissue_negative`, `dirMz_from_bloch`, `dir_null_iff`, `optT2ContrastTE_pos`, `twoTissueT2Contrast_maximised_at_opt`, `spinEcho_contrast_maximised_at_opt`, `flair_null_in_record_kernel`, `dir_two_compartment_kernel` |
| `NeuroImaging.Radiology.Gadolinium` | `NeuroImaging.Radiology` | `R1Gd`, `R2Gd`, `T1Gd`, `T2Gd`, `R1GdQ`, `R2GdQ`, `T1GdQ`, `T2GdQ`, `spgrGdSignal`, `spgrTurnoverPiHalf`, `SatisfiesToftsODE`, `toftsConvolution`, `toftsStepQ` | `inv_T1Gd`, `inv_T2Gd`, `T1Gd_pos`, `T1Gd_strictAnti`, `spgrGdSignal_eq_spgrSignal`, `spgrGdSignal_strictMono_t1_regime`, `spgrGdSignal_pi_half_hasDerivAt`, `spgrGdSignal_pi_half_maximised_at_turnover`, `spgrGdSignal_tendsto_zero`, `spgrGdSignal_reverses_at_high_conc`, `toftsConvolution_solves_ode`, `toftsODE_unique`, `toftsConvolution_const_Cp`, `spgrGd_non_injective_at_turnover` |
| `NeuroImaging.Radiology.Perfusion` | `NeuroImaging.Radiology` | `dscDiscreteTissue`, `dscDiscreteMTT`, `dscDiscreteCBV`, `IndicatorDilutionContinuum`, `mttQ`, `singularAifMat`, `tsvdInv`, `tsvdInvQ`, `BuxtonASLModel`, `pcaslSignalDiff`, `alsop2015PCASLCBF`, `alsop2015PCASLCBFQ` | `dscDiscreteTissue_sum`, `discrete_central_volume_theorem`, `continuum_central_volume_theorem`, `dsc_deconvolution_nonunique`, `ill_conditioned_amplification`, `tsvd_pinv_bound`, `tsvd_recovers_kept_modes`, `pcasl_bolus_integral`, `alsop2015_pcasl_cbf_formula`, `dsc_convolution_not_injective` |
| `NeuroImaging.Radiology.DWI` | `NeuroImaging.Radiology` | `bValueNarrowPulse`, `bValueRect`, `bValueRectQ`, `stejskalTannerSignal`, `adcTwoPoint`, `DiffusionTensor`, `DiffusionTensor.eigvals`, `DiffusionTensor.meanDiffusivity`, `mdQ`, `faSqFromEigenvalues`, `faSqQ`, `faFromEigenvalues`, `DiffusionKurtosisModel`, `PrincipalEigenvectorStreamline` | `stejskalTanner_from_gaussianPropagator`, `adcTwoPoint_recovers_D`, `DiffusionTensor.eigvals_nonneg`, `DiffusionTensor.meanDiffusivity_eq_mean_eigvals`, `DiffusionTensor.meanDiffusivity_nonneg`, `faSq_numerator_identity`, `faFromEigenvalues_mem_Icc`, `faFromEigenvalues_eq_zero_iff`, `faFromEigenvalues_rank_one`, `twoCompartment_exceeds_monoexponential`, `crossingFibre_principal_degenerate`, `dti_record_collapses_crossing_fibres` |
| `NeuroImaging.Radiology.SWI_QSM` | `NeuroImaging.Radiology` | `grePhase`, `grePhaseQ`, `swiPhaseMask`, `swiPhaseMaskNormQ`, `swiSignal`, `dipoleKernel`, `dipoleKernelQ`, `qsmForwardKSpace` | `grePhase_is_reversible_whole`, `swiPhaseMask_mem_Icc`, `swiPhaseMask_mono`, `swiSignal_le_mag`, `dipoleKernel_mem_Icc`, `dipoleKernel_eq_zero_iff`, `dipoleKernel_one_one_one`, `qsm_inversion_nonunique`, `qsm_forward_not_injective` |
| `NeuroImaging.Radiology.MRS` | `NeuroImaging.Radiology` | `chemicalShiftPpm`, `chemicalShiftPpmQ`, `shieldedFrequency`, `BrainMetabolite`, `metabolitePpmQ`, `axDoubletFrequencies`, `jCouplingModulation`, `lcModelSpectrum`, `lcModelSpectrumQ`, `CHESSWaterSuppression` | `chemicalShiftPpm_field_independent`, `metabolite_ppm_ordering`, `axDoublet_splitting`, `jCoupling_inverts_at_invJ`, `jCoupling_refocuses_at_two_invJ`, `mrs_identifiable_iff_linearIndependent`, `mrs_identifiable_card_le`, `mrs_identifiable_of_gram_unit`, `chess_water_in_record_kernel` |
| `NeuroImaging.Radiology.fMRI` | `NeuroImaging.Radiology` | `EPIReadoutParams`, `boldSensitivity`, `multiEchoSignal`, `twoEchoR2Star`, `twoEchoS0`, `MultibandSNRModel`, `PhysiologicalVariationModel`, `olsRSS`, `sampleMean`, `pearsonCorr`, `participationRatio`, `participationRatioQ`, `spectralRank`, `FiniteProbSpace`, `cvpcaProductSpace`, `phaseRandomisedSpectrum`, `phaseRandomisedSurrogate` | `bold_te_optimum_eq_T2Star`, `twoEcho_determines_S0_and_R2Star`, `multiband_snr_le_baseline`, `ols_minimiser_iff_normal_equations`, `ols_unique_solution`, `pearsonCorr_abs_le_one`, `participationRatio_ge_one`, `participationRatio_le_rank`, `cvpca_unbiased_shared_variance`, `cvpca_same_half_biased_upward`, `phaseRandomised_preserves_powerSpectrum`, `phaseRandomised_real_if_antisymmetric` |
| `NeuroImaging.Radiology.Safety` | `NeuroImaging.Radiology` | `quasiStaticSAR`, `sarFromFlip`, `sarProxyQ`, `IECSARLimits`, `pnsThreshold`, `pnsThresholdQ`, `PNSLimits`, `AcousticSafetyModel` | `sar_eq_B0_sq_flip_sq_duty`, `sar_scales_B0_sq`, `sar_scales_flip_sq`, `sar_scales_duty`, `iec_sar_normal_le_firstLevel`, `pnsThreshold_strictAnti`, `pnsThreshold_gt_rheobase` |
| `NeuroImaging.Radiology.Artifacts` | `NeuroImaging.Radiology` | `chemShiftMeters`, `chemShiftPixels`, `chemShiftPixelsQ`, `epiDisplacement`, `epiEffectiveGradient`, `epiDistortionPixelsQ`, `stepFourierPartialSum`, `gibbsM3CoeffQ`, `ContinuumGibbsLimit`, `motionCorruptedKSpace1D` | `chemShift_pixel_formula`, `epi_susceptibility_displacement`, `stepFourierPartialSum_3_eval`, `gibbs_partialSum_3_overshoot`, `constant_shift_preserves_kspace_magnitude`, `alternating_kspace_error_shifts_half_fov` |
| `NeuroImaging.Radiology.Audit` | `NeuroImaging.Radiology.Audit` | Neuroradiology rational golden vectors & `#print axioms` checks | `golden_tissue3T`, `golden_contrastsQ`, `golden_gadoliniumQ`, `golden_perfusionQ`, `golden_dwiQ`, `golden_swiQsmQ`, `golden_mrsQ`, `golden_fmriPRQ`, `golden_safetyArtifactsQ` |

---

## Part I — MR Physics Core Module Guide

### 1. `Ontology.lean` — Bloch Density Operator, Dephasing Channels, Threshold Cuts, and Finite Records

* **Standard physics formulas:**
  * Spin-1/2 ensemble density matrix: $\rho = \frac{1}{2}(I + m_x \sigma_x + m_y \sigma_y + m_z \sigma_z)$, positive semidefinite for $m_x^2 + m_y^2 + m_z^2 \le 1$, unit trace, purity $\mathrm{Tr}(\rho^2) = \frac{1}{2}(1 + m_x^2 + m_y^2 + m_z^2)$.
  * Off-diagonal transverse coherence: $\rho_{01} = \frac{1}{2}(m_x - i m_y)$.
  * Unitary $z$-phase rotation: $U(\varphi) = \mathrm{diag}(e^{i\varphi/2}, e^{-i\varphi/2})$ rotates $(m_x, m_y)$ clockwise by $\varphi$.
  * $T_2$ dephasing channel: scales off-diagonal entries by $e^{-t/T_2}$, solves the GKSL Lindblad equation with jump operator $\sqrt{1/(2 T_2)}\,\sigma_z$, and block-diagonalises $\rho \mapsto \mathrm{diag}(\rho)$ as $t \to \infty$ (Choi rank $2$).
* **Ontology reading:**
  Single shared ontology layer for both MR physics and `NeuroImaging.Bio`. Reuses `Unification.DephasingChannel`, `Unification.DephasingGenerator`, `Unification.Physlib.ChoiKraus`, `Unification.Physlib.ReversibleUnitary`, `Unification.Quantum.States`, `Unification.Registration`, `Unification.Restoring`, `Unification.ThresholdRecord`, `Whole.RecordRank`, and `Unification.QuantumClassical` without redefining whole, cut, record, registration, or Landauer cost. Proves that unitary phase rotation is reversible (`phaseRotationUnitary_reversible`), whereas $T_2$ dephasing strictly reduces purity (`t2Dephasing_purity_lt`) and admits no CPTP inverse (`t2Dephasing_irreversible`). Exposes `ImageRecord`, `ImageRegistration`, `CarryForward`, `RestoringCut`, and `ThresholdCut` (`thresholdCut_is_restoring`), together with the Landauer heat floor (`imageRecord_landauer_floor`) and finite channel-rank lower bound (`finite_voxel_channel_lower`).
* **Scope & CONJECTURE:**
  The channel, purity, threshold-cut, and Landauer theorems are exact for finite-dimensional spin-1/2 density operators and finite registrars. Macroscopic biological identifications (`Conjecture_TransverseCoherenceIsWhole`, `Conjecture_BiologicalCutsPayLandauer`, `Conjecture_BOLDFilteredRecord`) are explicitly labelled `CONJECTURE`.

### 2. `Spin.lean` — Spin-1/2 in $B_0$, Larmor Precession, and Curie Magnetisation

* **Standard physics formulas:**
  * Larmor frequency: $\omega_0 = \gamma B_0$ (rad/s), $f_0 = \bar{\gamma} B_0$ (MHz for $B_0$ in T), with tabulated signed $\bar{\gamma} = \gamma/(2\pi)$ (IUPAC 2001 / Bernstein et al. 2004):
    * $^1\mathrm{H}$ (spin $1/2$): $+42.577478\ \mathrm{MHz/T}$
    * $^{13}\mathrm{C}$ (spin $1/2$): $+10.7084\ \mathrm{MHz/T}$
    * $^{23}\mathrm{Na}$ (spin $3/2$): $+11.262\ \mathrm{MHz/T}$
    * $^{31}\mathrm{P}$ (spin $1/2$): $+17.235\ \mathrm{MHz/T}$
    * $^{19}\mathrm{F}$ (spin $1/2$): $+40.078\ \mathrm{MHz/T}$
    * $^{129}\mathrm{Xe}$ (spin $1/2$): $-11.777\ \mathrm{MHz/T}$
  * Precession: $U(t) = e^{i(\omega_0 t / 2)\sigma_z}$ rotates $(M_x, M_y, M_z)$ by `rotZ (ω₀ t)` (`precession_expectation_is_rotZ`).
  * Thermal polarisation (Boltzmann distribution via `Unification.Physlib.CanonicalEnsemble`): $P = \tanh\!\left(\frac{\hbar \gamma B_0}{2 k_B T}\right)$ (`boltzmann_polarisation_eq_tanh`), with exact high-temperature error bound $|\tanh x - x| \le |x|^3 / 3$ (`tanh_high_temp_error`).
  * Equilibrium magnetisation (Curie law): $M_0 = n \frac{\hbar \gamma}{2} \tanh\!\left(\frac{\hbar \gamma B_0}{2 k_B T}\right) \approx \frac{n \hbar^2 \gamma^2 B_0}{4 k_B T}$ with exact cubic remainder bound (`equilibriumM0_curie_error`).
* **Ontology reading:**
  Free Larmor precession is unitary and reversible (`larmor_precession_is_reversible_whole`); thermal equilibrium is diagonal in the Zeeman basis (`thermalEquilibrium_isDiag_and_psd`), fixed by complete dephasing.
* **Scope:**
  Exact for non-interacting spin-1/2 Zeeman ensembles; quadrupolar coupling for spin-$3/2$ $^{23}\mathrm{Na}$ is noted in `NucleusSpec.spinTwice = 3` and left to downstream quadrupolar modules.

### 3. `Bloch.lean` — Bloch Equations, Rotating Frame, RF Pulses, and Ernst Angle

* **Standard physics formulas:**
  * Bloch ODE (`IsBlochSolution`):
    $$\frac{dM_x}{dt} = \omega M_y - \frac{M_x}{T_2}, \qquad \frac{dM_y}{dt} = -\omega M_x - \frac{M_y}{T_2}, \qquad \frac{dM_z}{dt} = \frac{M_0 - M_z}{T_1}.$$
  * Rotating frame at $\omega_{\mathrm{rf}}$ shifts $\omega_0 \mapsto \Delta\omega = \omega_0 - \omega_{\mathrm{rf}}$ (`isBlochSolution_iff_rotating`).
  * Exact closed-form free relaxation (`freeRelaxation`), proved to solve the ODE (`freeRelaxation_solves`) and to be unique for every initial condition (`freeRelaxation_unique`).
  * Ideal RF pulse flip angle $\alpha = \gamma B_1 \tau$ (`flipAngle`), acting as exact $SO(3)$ rotation (`rfPulseX`, `rfPulseY`) and $SU(2)$ unitary conjugation (`rfPulseX_blochDensity`).
  * Spoiled steady state ($E_1 = e^{-\mathrm{TR}/T_1}$):
    $$M_{z,\mathrm{ss}} = \frac{M_0 (1 - E_1)}{1 - E_1 \cos\alpha}, \qquad M_{xy,\mathrm{ss}} = \frac{M_0 (1 - E_1)\sin\alpha}{1 - E_1 \cos\alpha},$$
    globally maximised over all $\alpha \in \mathbb{R}$ at the Ernst angle $\alpha_E = \arccos E_1$ (`ernstAngle_maximises_spoiledSignal`).
* **Ontology reading:**
  RF pulses are unitary, purity-preserving, reversible whole operations (`rfPulseX_is_reversible_whole`); on-resonance $T_2$ transverse decay coincides with `Ontology.t2DephasingChannel` (`freeRelaxation_transverse_matches_t2Dephasing`).
* **Scope:**
  Hard (instantaneous) RF pulse approximation; radiation damping and diffusion terms are excluded from the single-isochromat ODE.

### 4. `Echo.lean` — FID, $T_2^*$, Hahn Spin Echo, CPMG, and Stimulated Echo

* **Standard physics formulas:**
  * FID envelope bound for any finite isochromat ensemble: $\|\mathrm{FID}(t)\| \le \|m_0\| e^{-t/T_2}$ (`fid_norm_le_t2_envelope`).
  * Effective transverse relaxation rate: $1/T_2^* = 1/T_2 + \gamma \Delta B_0$, with $0 < T_2^* \le T_2$ (`T2Star_le_T2`) and explicit Lorentzian continuum scope (`LorentzianT2StarScope`, `lorentzianT2Star_decay`).
  * Hahn spin echo ($180^\circ_x$ at $\tau$): exact cancellation of all static offsets $\Delta\omega_i$ at $\mathrm{TE} = 2\tau$ for any finite ensemble, yielding $\overline{m_0} e^{-2\tau / T_2}$ (`spinEcho_refocuses_static_offsets`).
  * Environment-coupled random phase model (`Unification.Landauer.ProbDist`): exact variance-drop identity (`randomPhase_normSq_identity`), strict decay $\|\mathbb{E}[e^{i\varphi}]\| < 1$ (`randomPhase_strict_decay`), independent two-interval echo decay $|\mathbb{E}[e^{i\varphi}]|^2 < 1$ (`independentRandomPhase_echo_decays`), and non-restorability by any pulse or CPTP inverse (`no_pulse_restores_irreversible_dephasing`).
  * Meiboom–Gill CPMG ($90^\circ_x - (\tau - 180^\circ_y - \tau)_n$): every echo $n$ refocuses all static offsets with $-i M_0 e^{-2n\tau/T_2}$ (`cpmgEcho_refocuses_all_n`).
  * Stimulated echo ($90^\circ - \tau - 90^\circ - \mathrm{TM} - 90^\circ - \tau$): exact decomposition into the refocused $\frac{1}{2} M_0 e^{-2\tau/T_2} e^{-\mathrm{TM}/T_1}$ component plus the $\cos(2\Delta\omega \tau)$ dephased component (`stimulatedEcho_exact_decomposition`).
* **Ontology reading:**
  Static off-resonance dephasing is a reversible re-labelling of the whole (fully undone by the $180^\circ$ echo, `spinEcho_pure_static_perfect_recovery`), whereas stochastic environment phase coupling is irreversible record formation (`no_pulse_restores_irreversible_dephasing`).
* **Scope:**
  Exact for finite isochromat ensembles and finite environment phase distributions; continuum exponential $T_2^*$ decay is scoped to Lorentzian field-inhomogeneity spectra (`LorentzianT2StarScope`).

### 5. `KSpace.lean` — Gradients, k-Space DFT, Nyquist Aliasing, Partial Fourier, and SNR

* **Standard physics formulas:**
  * Gradient k-space trajectory: $k(t) = \gamma \int_0^t G(t')\,dt'$ (rad/m) and $\bar{k}(t) = \frac{\gamma}{2\pi}\int_0^t G(t')\,dt'$ (cycles/m) (`kRadDiscrete`, `kCyclesDiscrete`, `ContinuumKSpaceTrajectory`, `continuumKSpace_constant_gradient`).
  * Sampling geometry: $\mathrm{FOV} = 1/\Delta k$, $\Delta x = 1/(2 k_{\max})$, and $\mathrm{FOV} = N \Delta x$ for $k_{\max} = N\Delta k / 2$ (`fov_eq_N_mul_resolution`).
  * Finite 1D (`ZMod.dft`) and 3D (`Whole.RecordGrid.gridPhase`) Fourier encoding and exact inversion (`dft1D_inversion`, `kSpace3D_inversion`).
  * Nyquist and aliasing as exact wrap-around: stride-$r$ k-space undersampling reconstructs $\sum_{j=0}^{r-1} \rho(x + jN)$ (`aliasing_wrapAround`), giving exact reconstruction when object support fits inside one FOV (`nyquist_no_aliasing`).
  * Partial Fourier / Hermitian symmetry for real objects: $S[-k] = \overline{S[k]}$ in 1D (`kSpace1D_hermitian_symmetry`) and 3D (`kSpace3D_hermitian_symmetry`), enabling exact half-k-space reconstruction (`partialFourier_reconstructs_real_object`).
  * Receiver thermal-noise SNR scaling: $\mathrm{SNR} \propto \Delta V \sqrt{T_{\mathrm{acq}}}$ (`snr_scales_voxelVolume_and_sqrt_time`), proved with exact finite uncorrelated averaging (`uncorrelated_avg_variance`, `snr_discrete_averages`) and continuum Johnson–Nyquist scope (`JohnsonNyquistNoiseModel`). Here "thermal noise" refers strictly to **measurement thermal noise** (receiver coil and sample Johnson–Nyquist fluctuations), not natural biological variation.
* **Ontology reading:**
  An $N$-sample k-space acquisition is a finite registration (`kSpaceRegistration`) of the spatially extended spin whole paying at least $N k_B T \ln 2$ in Landauer heat (`kSpace_registration_landauer_floor`); resolving $N$ independent voxels requires at least $N$ channels (`kSpace_channel_rank_lower`), and undersampling ($r \ge 2$) produces exact record collisions (`aliasing_creates_record_collision`).
* **Scope:**
  Exact for finite discrete Cartesian grids (1D `ZMod N`, 3D `Whole.RectGrid`) and uncorrelated receiver thermal noise; non-Cartesian gridding and continuous-time Johnson–Nyquist spectral density are represented via `ContinuumKSpaceTrajectory` and `JohnsonNyquistNoiseModel`.

### 6. `Sequences.lean` — SPGR, Spin Echo, Inversion Recovery, and Contrast Weighting

* **Standard physics formulas:**
  * SPGR / FLASH: $S = M_0 \sin\alpha \frac{1 - e^{-\mathrm{TR}/T_1}}{1 - e^{-\mathrm{TR}/T_1}\cos\alpha} e^{-\mathrm{TE}/T_2^*}$, derived from Bloch (`spgrSignal_from_bloch`) and maximised at the Ernst angle (`spgrSignal_maximised_at_ernst`).
  * Spin echo: $S = M_0 (1 - e^{-\mathrm{TR}/T_1}) e^{-\mathrm{TE}/T_2}$ (`spinEchoSignal_from_bloch`) and exact finite-$\mathrm{TE}$ form $M_0 (1 - 2 e^{-(\mathrm{TR}-\mathrm{TE}/2)/T_1} + e^{-\mathrm{TR}/T_1}) e^{-\mathrm{TE}/T_2}$ (`spinEchoSignalExact_from_bloch`).
  * Inversion recovery: $M_z(\mathrm{TI}) = M_0 (1 - 2 e^{-\mathrm{TI}/T_1})$ (`inversionRecovery_from_bloch`), unique null point $\mathrm{TI}_{\mathrm{null}} = T_1 \ln 2$ (`inversionRecovery_null_point_iff`), and sign change across $\mathrm{TI}_{\mathrm{null}}$ (`inversionRecovery_sign_around_null`).
  * Contrast weighting: $T_1\mathrm{w}$ (shorter $T_1$ brighter, `t1w_shorter_T1_brighter`), $T_2\mathrm{w}$ (longer $T_2$ brighter, `t2w_longer_T2_brighter`), and $\mathrm{PDw}$ ($\mathrm{TR} \to \infty, \mathrm{TE} = 0 \implies S \to M_0$, `pdw_long_TR_limit`, `pdw_higher_M0_brighter`).
* **Ontology reading:**
  Each pulse sequence selects a parameter-weighted cut of the same tissue whole; inversion nulling explicitly places a target compartment in the zero-signal kernel of the record (`inversion_nulling_in_record_kernel`).
* **Scope:**
  Ideal instantaneous pulses, homogeneous $B_1$, and complete transverse spoiling before each $\mathrm{TR}$ (with explicit steady-state assumptions in each theorem).

---

## Part II — Biological Physics Module Guide (`NeuroImaging.Bio`)

### 7. `Bio/Membrane.lean` — Excitable Membranes, Nernst, GHK, and Passive RC Dynamics

* **Standard formulas (SI units):**
  * Nernst equilibrium potential from transmembrane Boltzmann balance:
    $$c_{\text{in}} = c_{\text{out}} \exp\!\left(-\frac{z F V}{R T}\right) \iff V = \frac{R T}{z F} \ln\!\left(\frac{c_{\text{out}}}{c_{\text{in}}}\right).$$
  * Goldman–Hodgkin–Katz (GHK) voltage equation for monovalent $\text{K}^+$, $\text{Na}^+$, $\text{Cl}^-$:
    $$V_m = \frac{R T}{F} \ln\!\left(\frac{P_K [K]_o + P_{Na} [Na]_o + P_{Cl} [Cl]_i}{P_K [K]_i + P_{Na} [Na]_i + P_{Cl} [Cl]_o}\right).$$
  * Passive isopotential membrane RC circuit with time constant $\tau = R_m C_m$:
    $$C_m \frac{dV}{dt} + \frac{V - V_{\text{rest}}}{R_m} = I_{\text{ext}}, \qquad E_{\text{cap}} = \frac{1}{2} C_m (\Delta V)^2.$$
* **Ontology reading:**
  Subthreshold passive RC evolution is carry-forward (`rc_subthreshold_carry_forward`, `Ontology.CarryForward`). Firing at threshold $\theta$ applies `Ontology.ThresholdCut θ` (`membrane_threshold_restores`), and registering a finite `ImageRecord` of membrane cut events obeys the Landauer floor via `Ontology.imageRecord_landauer_floor` (`membrane_cut_heat_ge_landauer`, `membrane_cut_irreversible`). **CONJECTURE** (`Ontology.Conjecture_BiologicalCutsPayLandauer`): equating macroscopic $\text{Na}^+/\text{K}^+$-ATPase metabolic recovery cost with the microscopic Landauer floor of a single registered bit.
* **Key proved theorems:** `nernst_iff_boltzmann_equilibrium`, `ghk_reduces_to_nernst_K`, `ghk_reduces_to_nernst_Na`, `ghk_reduces_to_nernst_Cl`, `MembraneRC.rcVoltage_hasDerivAt`, `MembraneRC.rcVoltage_current_balance`, `MembraneRC.rcVoltage_tendsto_steady`, `rc_subthreshold_carry_forward`, `membrane_threshold_restores`, `membrane_cut_heat_ge_landauer`, `membrane_cut_irreversible`.
* **Computable `ℚ` counterparts:** `ghkRatioQ`, `MembraneRC.tauQ`, `capacitorEnergyQ`.
* **Scope:** Single-patch passive membrane and exact equilibrium electrochemistry; active voltage-gated Hodgkin–Huxley channel kinetics are outside this module.

### 8. `Bio/Cable.lean` — Passive Cable Theory and Rall's $3/2$ Power Law

* **Standard formulas:**
  * Passive cable constants: $\lambda = \sqrt{r_m / r_i}$, $\tau = r_m c_m$, electrotonic distance $X = x / \lambda$, cylinder scaling $\lambda = \sqrt{R_m d / (4 R_i)}$.
  * Steady-state cable equation $\lambda^2 V''(x) = V(x)$ solved by $V(x) = V_0 \exp(-x / \lambda)$, and time-dependent PDE predicate $\tau \partial_t V = \lambda^2 \partial_{xx} V - V$.
  * Rall's $3/2$ power law at a dendritic bifurcation:
    $$d_{\text{parent}}^{3/2} = \sum_j d_j^{3/2}, \qquad G_\infty(d) = \frac{\pi}{2 \sqrt{R_m R_i}} d^{3/2}.$$
  * Finite sealed-end dendritic tree conductance recursion:
    $$G_{\text{in}} = G_\infty \frac{G_{\text{load}} + G_\infty \tanh l}{G_\infty + G_{\text{load}} \tanh l}.$$
* **Ontology reading:**
  Flat vs. branching geometry. A Rall-matched finite tree with uniform root-to-tip electrotonic length $L$ collapses identically to a single flat cylinder of input conductance $G_\infty(d_{\text{root}}) \tanh L$ with zero branch-point reflection (`DendriteTree.rall_tree_equivalent_cylinder`). Breaking the $3/2$ match isolates dendritic compartments where local cuts can be written and paid for; collapsing $k$ independent compartment cuts (`ImageRecord`) to one somatic registration cell lowers the Landauer floor from $k k_B T \ln 2$ to $k_B T \ln 2$ (`rall_collapse_reduces_cut_floor` via `Ontology.imageRecord_landauer_floor`).
* **Key proved theorems:** `steadyDecay_solves_cable_ode`, `steadyDecay_satisfies_pde`, `steadyDecay_strictAnti`, `cylinder_lengthConst_sq`, `rall_impedance_match`, `tanh_add`, `DendriteTree.rall_tree_equivalent_cylinder`, `rallSqrtCheckQ_iff_rallMatch`, `rall_collapse_reduces_cut_floor`.
* **Computable `ℚ` counterparts:** `lengthConstSqQ`, `timeConstQ`, `rallSqrtCheckQ`, `cableSegmentConductanceQ`.
* **Scope:** Exact steady-state ODE and arbitrary-depth finite sealed-end dendritic trees; time-dependent cable PDE is stated as the named predicate `SatisfiesPassiveCablePDE`.

### 9. `Bio/Diffusion.lean` — Molecular Diffusion, Restricted Geometry, and Extracellular Tortuosity

* **Standard formulas:**
  * Fick's laws: $J = -D \nabla c$ and $\partial_t c = D \partial_{xx} c$.
  * Free 1D Gaussian propagator:
    $$G(D, t, x) = \frac{1}{\sqrt{4 \pi D t}} \exp\!\left(-\frac{x^2}{4 D t}\right), \qquad \int_{\mathbb{R}} G = 1, \qquad \langle \|x\|^2 \rangle = 2 d D t.$$
  * Einstein–Stokes diffusivity: $D = k_B T / (6 \pi \eta r)$.
  * Restricted diffusion (exact two-compartment exchange model):
    $$\text{MSD}(t) = \frac{a^2}{2}\left(1 - e^{-2 k t}\right), \qquad \lim_{t \to 0^+} \frac{\text{MSD}(t)}{t} = k a^2, \qquad \lim_{t \to \infty} \text{MSD}(t) = \frac{a^2}{2}.$$
  * Continuum limits (named hypothesis `RestrictedDiffusionContinuum`): parallel plates of spacing $L$ ($\text{MSD} \to L^2 / 6$) and spheres of radius $R$ ($\text{MSD} \to \tfrac{6}{5} R^2$).
  * Extracellular tortuosity $\lambda = \sqrt{D_{\text{free}} / D^*}$ ($D^* = D_{\text{free}} / \lambda^2$) and volume fraction $\alpha = V_{\text{ECS}} / V_{\text{total}}$.
* **Ontology reading:**
  Flat Euclidean diffusion grows linearly forever, while confining biological boundaries cap long-time displacement and drive apparent diffusivity $D_{\text{app}}(t)$ to zero (`twoCompartmentApparentD_tendsto_zero`). A single-$b$-value voxel ADC readout is a lossy `Ontology.ImageRegistration` (`adcRecordMap`): distinct $(D_{\text{free}}, \lambda)$ microstructures with equal $D_{\text{free}} / \lambda^2$ yield identical scalar records (`adc_not_injective_on_microstructure`).
* **Key proved theorems:** `gaussianPropagator1D_solves_diffusion`, `gaussianPropagator1D_integral_eq_one`, `integral_sq_mul_exp_neg_mul_sq`, `gaussianPropagator1D_msd`, `msd_nd`, `einsteinStokesD_anti_radius`, `twoCompartmentMSD_short_time`, `twoCompartmentMSD_long_time`, `twoCompartmentApparentD_tendsto_zero`, `tortuosity_ge_one_iff`, `adc_not_injective_on_microstructure`.
* **Computable `ℚ` counterparts:** `msdQ`, `plateLongTimeMSDQ`, `sphereLongTimeMSDQ`, `effectiveDiffusivityQ`, `volumeFractionQ`.
* **Scope:** Exact 1D/$d$D free-diffusion PDE and moments and exact finite-compartment restricted limits are proved; continuum reflecting-wall eigenfunction expansions for plates and spheres are entered as the named hypothesis `RestrictedDiffusionContinuum`.

### 10. `Bio/Haemodynamics.lean` — Hill Dissociation, Fick Principle, Poiseuille Flow, and Grubb's Law

* **Standard formulas:**
  * Hill haemoglobin dissociation curve: $Y(p\text{O}_2) = p\text{O}_2^n / (p\text{O}_2^n + P_{50}^n)$, strictly increasing on $[0, \infty)$ with $Y(P_{50}) = 1/2$.
  * Oxygen extraction fraction and Fick principle:
    $$\text{OEF} = \frac{C_a \text{O}_2 - C_v \text{O}_2}{C_a \text{O}_2}, \qquad \text{CMRO}_2 = \text{OEF} \cdot \text{CBF} \cdot C_a \text{O}_2.$$
  * Poiseuille laminar flow from the parabolic profile $v(r) = \frac{\Delta P}{4 \mu L}(R^2 - r^2)$:
    $$Q = \int_0^R 2 \pi r\, v(r)\, dr = \frac{\pi \Delta P R^4}{8 \mu L}.$$
  * Grubb's CBV–CBF power law (named hypothesis `GrubbLaw`): $v = f^\alpha$ ($\alpha \approx 0.38$).
* **Ontology reading:**
  Haemodynamic delivery forms the upstream metabolic supply layer and slow vascular whole. Conditional on `MetabolicRegistrarCoupling`, sustaining a registrar writing an `ImageRecord` of $|S|$ neural cut cells over window $\Delta t$ bounds $\text{OEF} \cdot \text{CBF} \cdot C_a \text{O}_2$ below by the Landauer rate via `Ontology.imageRecord_landauer_floor` (`min_oxygen_delivery_for_registration`). **CONJECTURE** (`Ontology.Conjecture_BiologicalCutsPayLandauer`): identifying macroscopic $\text{CMRO}_2$ directly with microscopic Landauer erasure heat.
* **Key proved theorems:** `hillSaturation_half`, `hillSaturation_bounds`, `hillSaturation_strictMono`, `oef_bounds`, `fick_principle`, `poiseuille_flow_from_profile`, `poiseuille_fourth_power_scaling`, `poiseuille_ohm_law`, `GrubbLaw.baseline`, `GrubbLaw.strictMono`, `min_oxygen_delivery_for_registration`.
* **Computable `ℚ` counterparts:** `hillSaturationQ`, `oefQ`, `cmro2Q`, `poiseuilleFlowDivPiQ`.
* **Scope:** Steady-state mass balance, exact laminar cylinder flow, Hill curve, and Grubb's empirical law; pulsatile Windkessel compliance is treated in `Bio/NeurovascularCoupling.lean`.

### 11. `Bio/Susceptibility.lean` — Haemoglobin Susceptibility, Cylinder Fields, and Static Dephasing

* **Standard formulas:**
  * Blood volume susceptibility difference: $\Delta \chi_{\text{blood}} = \text{Hct} \cdot (1 - Y) \cdot \Delta \chi_{\text{do}}$ (cited CGS values $\Delta\chi_{\text{do}} = 0.18\text{ ppm}$, Weisskoff & Kiihne 1992; $0.27\text{ ppm}$, Spees et al. 2001; SI conversion $\chi_{\text{SI}} = 4 \pi \chi_{\text{CGS}}$).
  * Exterior 2D field offset around an infinite cylinder ($r \ge R$):
    $$\Delta B_{\text{SI}}(r, \theta, \phi) = \frac{\Delta \chi_{\text{SI}}}{2} B_0 \left(\frac{R}{r}\right)^2 \sin^2\theta \cos(2\phi) = 2 \pi \Delta \chi_{\text{CGS}} B_0 \left(\frac{R}{r}\right)^2 \sin^2\theta \cos(2\phi).$$
  * Static dephasing regime (Yablonskiy & Haacke 1994, randomly oriented cylinders, $TE > t_c$, negligible diffusion averaging):
    $$R_2^* = R_{2,0} + R_2', \qquad R_2' = \frac{1}{3} \zeta \gamma B_0 \Delta\chi_{\text{SI}} = \frac{4\pi}{3} \zeta \gamma B_0 \Delta\chi_{\text{CGS}}.$$
* **Ontology reading:**
  Static dephasing around deoxyhaemoglobin vessels is a reversible unitary phase rotation on each spin density matrix (`susceptibility_phase_is_reversible_whole`, reusing `Ontology.phaseRotationUnitary_reversible`) and a carry-forward re-labelling on finite ensembles (`staticDephase_carry_forward`, `Ontology.CarryForward`). A spin echo runs it completely back (`spin_echo_refocuses_static`), whereas an unrefocused gradient-echo BOLD readout (`greRecordMap : Ontology.ImageRegistration`) records only the collapsed magnitude `greMagnitude`, which can vanish identically even when every spin retains unit magnitude (`spin_echo_recovers_canceled_gre`).
* **Key proved theorems:** `deltaChiBlood_fully_oxygenated`, `deltaChiBlood_strictMono_deoxy`, `cylinderFieldOffset_cgs_eq_si`, `cylinderFieldOffset_parallel_zero`, `cylinderFieldOffset_azimuthal_pi_periodic`, `cylinderFieldOffset_azimuthal_quadrupole_flip`, `cylinderFieldOffset_azimuthal_mean_zero`, `isotropic_sin_sq_average`, `StaticDephasingModel.r2star_eq_affine`, `StaticDephasingModel.r2star_strictMono_deoxy`, `susceptibility_phase_is_reversible_whole`, `staticDephase_carry_forward`, `spin_echo_refocuses_static`, `greMagnitude_le_card`, `spin_echo_recovers_canceled_gre`.
* **Computable `ℚ` counterparts:** `deltaChiDoWeisskoff1992CGSQ`, `deltaChiDoSpees2001CGSQ`, `deltaChiBloodQ`, `r2primeQ`, `r2starQ`.
* **Scope:** Exact angular/quadrupole/orientation-average properties and linear $R_2^*$ dependence are proved; the 2D magnetostatic boundary-value derivation and static-dephasing regime scope are stated as named hypotheses (`InfiniteCylinderMagnetostatics`, `StaticDephasingModel`).

### 12. `Bio/NeurovascularCoupling.lean` — Balloon–Windkessel, Obata BOLD, and Double-Gamma HRF

* **Standard formulas:**
  * Balloon–Windkessel ODEs (Buxton, Wong & Frank 1998; Mandeville et al. 1999; pure Balloon at $\tau_v = 0$):
    $$(\tau_0 + \tau_v)\frac{dv}{dt} = f_{\text{in}} - v^{1/\alpha}, \qquad \tau_0 \frac{dq}{dt} = f_{\text{in}} \frac{E(f_{\text{in}})}{E_0} - f_{\text{out}} \frac{q}{v}, \qquad E(f_{\text{in}}) = 1 - (1 - E_0)^{1 / f_{\text{in}}}.$$
  * Baseline steady state $(v, q) = (1, 1)$ with exact lower-triangular Jacobian eigenvalues $\lambda_1 = -1 / (\alpha (\tau_0 + \tau_v)) < 0$ and $\lambda_2 = -1 / \tau_0 < 0$.
  * Obata et al. (2004) BOLD signal equation:
    $$\frac{\Delta S}{S_0} = V_0 \left[k_1 (1 - q) + k_2 \left(1 - \frac{q}{v}\right) + k_3 (1 - v)\right].$$
  * Gradient-echo BOLD linearisation with proved quadratic error bound for $|TE \cdot \Delta R_2^*| \le 1$:
    $$\left|\left(e^{-TE \cdot \Delta R_2^*} - 1\right) - (-TE \cdot \Delta R_2^*)\right| \le (TE \cdot \Delta R_2^*)^2.$$
  * Canonical double-gamma HRF convolution (Glover 1999; Friston et al. 1998) with proved superposition and time-shift invariance (both discrete causal and continuous).
  * Brain-state-dependent astrocytic neurovascular coupling (`AstrocyteNVCHypothesis`).
* **Ontology reading:**
  BOLD reads the slow haemodynamic and astrocytic whole through a damped, low-pass filtered record (`filteredBoldRecordMap : Ontology.ImageRegistration`, `Ontology.Conjecture_BOLDFilteredRecord`). Causal smoothing annihilates rapid alternating neural drive (`twoTapSmooth_annihilates_alternating`), proving that distinct upstream neural histories collapse onto identical finite-window BOLD records (`bold_filtered_record_not_injective`).
* **Key proved theorems:** `BalloonParams.windkessel_balance`, `BalloonParams.pure_balloon_reduction`, `BalloonParams.steady_state_iff`, `BalloonParams.steady_state_baseline`, `BalloonParams.dvdt_hasDerivAt_v_baseline`, `BalloonParams.dqdt_hasDerivAt_v_baseline`, `BalloonParams.dqdt_hasDerivAt_q_baseline`, `BalloonParams.jacobian_stable`, `boldObata_baseline`, `bold_linearisation_error_bound`, `doubleGammaHRF_causal`, `discreteConvolve_superposition`, `discreteConvolve_shift`, `continuousConvolve_superposition`, `continuousConvolve_shift`, `astrocyte_dual_sign_flow`, `twoTapSmooth_annihilates_alternating`, `bold_filtered_record_not_injective`.
* **Computable `ℚ` counterparts:** `balloonEigenvaluesQ`, `boldObataQ`, `boldLinearApproxQ`, `discreteConvolveQ`.
* **Scope:** Exact equilibrium, local linear stability, BOLD linearisation bound, and LTI convolution axioms are proved; global nonlinear phase-plane trajectories and astrocytic signalling cascades are entered as named hypotheses.

### 13. `Bio/Astrocyte.lean` — Gap-Junction Syncytia, Weighted Graph Laplacian, and Li–Rinzel $\text{IP}_3/\text{Ca}^{2+}$

* **Standard formulas:**
  * Gap-junction-coupled syncytium as diffusion on a finite weighted graph $(V, w)$ with weighted Laplacian $(L x)_i = \sum_j w_{ij} (x_i - x_j)$ and Dirichlet form
    $$x^\top L x = \frac{1}{2} \sum_{i, j} w_{ij} (x_i - x_j)^2 \ge 0.$$
  * Eigenvalue monotonicity: $w_1 \le w_2 \implies \lambda_k(L_1) \le \lambda_k(L_2)$ for every sorted eigenvalue index $k$.
  * Exact zero-mode multiplicity: $\dim \ker(L) = |\pi_0(G_{\text{support}})|$ ($k$ connected syncytial components yield exactly $k$ zero modes).
  * Minimal 2D Li–Rinzel (1994) $\text{IP}_3 / \text{Ca}^{2+}$ intracellular oscillator equations (`dcdt`, `dhdt`) with closed-cell calcium conservation $c + c_1 c_{\text{ER}} = c_0$.
* **Ontology reading:**
  A gap-junction-coupled astrocytic syncytium is a spatially extended slow whole. Strengthening connexin coupling raises all Laplacian eigenvalues and locks cells into shared slow modes; severing gap junctions splits components and adds zero modes. A coarse spatial-mean voxel readout (`syncytiumMeanRecordMap : Ontology.ImageRegistration`) discards all internal mean-zero syncytial modes (`syncytium_mean_record_discards_internal_modes`).
* **Key proved theorems:** `SyncytiumGraph.laplacian_mulVec_apply`, `SyncytiumGraph.laplacian_isSymm`, `SyncytiumGraph.laplacian_quadForm`, `SyncytiumGraph.laplacian_posSemidef`, `SyncytiumGraph.laplacian_quadForm_mono`, `SyncytiumGraph.symmetric_eigenvalues₀_mono`, `SyncytiumGraph.laplacian_eigenvalues_mono`, `SyncytiumGraph.laplacian_eigenvalues_nonneg`, `SyncytiumGraph.finrank_ker_laplacian_eq_card_components`, `LiRinzelParams.total_calcium_conserved`, `LiRinzelParams.gates_bounds`, `LiRinzelParams.jPump_bounds`, `syncytium_mean_record_discards_internal_modes`.
* **Computable `ℚ` counterparts:** `laplacianQ`, `quadFormQ` (with exact cast theorem `laplacianQ_cast`).
* **Scope:** Exact finite-graph weighted spectral theory (all sizes $n$) and Li–Rinzel ODE formulation with gate/pump bounds; limit-cycle bifurcation analysis of Li–Rinzel is outside this module.

---

## Part III — Neuroradiology Methods Module Guide (`NeuroImaging.Radiology`)

### 14. `Radiology/Contrasts.lean` — Clinical Brain Sequences, 3 T Tissue Table, and Optimal $T_2$ Contrast

* **Standard formulas:**
  * 3.0 T human brain relaxation table (`BrainTissue3T`, `t1Nominal3TQ`, `t2Nominal3TQ`, with cited published ranges from Stanisz et al. 2005, Wansapura et al. 1999, Lu et al. 2004, and Brown et al. 2014): fat ($T_1 = 0.371\ \text{s}, T_2 = 0.133\ \text{s}$), white matter ($0.832\ \text{s}, 0.080\ \text{s}$), grey matter ($1.331\ \text{s}, 0.110\ \text{s}$), arterial blood ($1.650\ \text{s}, 0.275\ \text{s}$), and CSF ($4.163\ \text{s}, 2.000\ \text{s}$).
  * FLAIR CSF nulling at long $\mathrm{TR}$: $\mathrm{TI}_{\mathrm{FLAIR}} = T_{1,\mathrm{CSF}} \ln 2$ (`flair_nulls_csf`), with strictly positive residual parenchymal magnetisation for all tissues with $T_1 < T_{1,\mathrm{CSF}}$ (`flair_residual_tissue_positive`, `flair_3T_wm_gm_positive`).
  * STIR fat nulling: $\mathrm{TI}_{\mathrm{STIR}} = T_{1,\mathrm{fat}} \ln 2$ (`stir_nulls_fat`), with strictly negative longitudinal magnetisation for water-rich tissues (`stir_water_tissue_negative`).
  * Double Inversion Recovery (DIR) derived from two $180^\circ$ Bloch inversions:
    $$M_z(\mathrm{TI}_1, \mathrm{TI}_2) = M_0\left(1 - 2 e^{-\mathrm{TI}_2 / T_1} + 2 e^{-(\mathrm{TI}_1 + \mathrm{TI}_2) / T_1}\right)$$
    (`dirMz_from_bloch`, `dir_null_iff`).
  * Optimal echo time maximising two-tissue $T_2$ contrast $e^{-\mathrm{TE}/T_{2b}} - e^{-\mathrm{TE}/T_{2a}}$ ($0 < T_{2a} < T_{2b}$):
    $$\mathrm{TE}_{\mathrm{opt}} = \frac{T_{2a} T_{2b}}{T_{2b} - T_{2a}} \ln\!\left(\frac{T_{2b}}{T_{2a}}\right)$$
    (`twoTissueT2Contrast_maximised_at_opt`, `spinEcho_contrast_maximised_at_opt`).
* **Ontology reading:**
  Clinical contrast regimes are parameter-selected cuts (`Ontology.ImageRegistration`) on the same tissue spin whole; FLAIR, STIR, and DIR explicitly place targeted compartments into the zero-signal kernel of the record (`flair_null_in_record_kernel`, `dir_two_compartment_kernel`).
* **Scope:** Ideal pulses and long-$\mathrm{TR}$ inversion recovery; finite-$\mathrm{TR}$ incomplete-recovery corrections follow the same Bloch composition pattern.

### 15. `Radiology/Gadolinium.lean` — Relaxivity, Spoiled GRE Turnover, and Tofts BBB Model

* **Standard formulas:**
  * Linear relaxivity: $1/T_1(C) = 1/T_{1,0} + r_1 C$ and $1/T_2(C) = 1/T_{2,0} + r_2 C$ (`inv_T1Gd`, `inv_T2Gd`, `T1Gd_strictAnti`).
  * Spoiled GRE enhancement: strictly increasing in $[{\mathrm{Gd}}]$ in the $T_1$-weighted regime (`spgrGdSignal_strictMono_t1_regime`), vanishing as $C \to \infty$ when $r_2^* \mathrm{TE} > 0$ (`spgrGdSignal_tendsto_zero`, `spgrGdSignal_reverses_at_high_conc`), with exact closed-form global turnover maximum at $\alpha = \pi / 2$:
    $$C^* = \frac{1}{\mathrm{TR}\, r_1} \ln\!\left(1 + \frac{\mathrm{TR}\, r_1}{\mathrm{TE}\, r_2^*}\right) - \frac{R_{1,0}}{r_1}$$
    (`spgrGdSignal_pi_half_maximised_at_turnover`).
  * Tofts–Kermode (1991) BBB permeability ODE and unique convolution solution:
    $$\frac{dC_t}{dt} = K^{\mathrm{trans}} C_p(t) - k_{ep} C_t(t), \qquad C_t(t) = K^{\mathrm{trans}} \int_0^t C_p(\tau) e^{-k_{ep}(t - \tau)}\,d\tau$$
    (`toftsConvolution_solves_ode`, `toftsODE_unique`, `toftsConvolution_const_Cp`).
* **Ontology reading:**
  Paramagnetic Gd shortens $T_2$ (accelerating irreversible dephasing); high-concentration $T_2^*$ reversal renders spoiled-GRE intensity a non-injective `Ontology.ImageRegistration` (`spgrGd_non_injective_at_turnover`).
* **Scope:** Fast water-exchange limit and standard single-compartment Tofts model (vascular plasma term $v_p C_p(t)$ of the extended Tofts model adds linearly).

### 16. `Radiology/Perfusion.lean` — DSC Indicator Dilution, Truncated SVD, and ASL Quantification

* **Standard formulas:**
  * Central Volume Theorem: $\mathrm{MTT} = \mathrm{CBV} / \mathrm{CBF}$, proved by exact discrete finite-support Fubini mass balance (`discrete_central_volume_theorem`) and stated in continuum integral form (`IndicatorDilutionContinuum`, `continuum_central_volume_theorem`).
  * Ill-posed deconvolution: finite non-uniqueness (`dsc_deconvolution_nonunique`), unbounded amplification of receiver thermal-noise perturbations on `diag(1, ε)` (`ill_conditioned_amplification`), and truncated SVD regularisation bound $\|A_\tau^+ \delta y\|_2 \le \tau^{-1} \|\delta y\|_2$ (`tsvd_pinv_bound`, `tsvd_recovers_kept_modes`).
  * Buxton (1998) ASL general kinetic model (`BuxtonASLModel`) and Alsop et al. (2015) White Paper single-compartment pCASL quantification formula proved directly from the bolus integral (`pcasl_bolus_integral`, `alsop2015_pcasl_cbf_formula`):
    $$\mathrm{CBF} = \frac{6000\,\lambda\,\Delta\mathrm{SI}\,e^{\mathrm{PLD}/T_{1b}}}{2\,\alpha\,T_{1b}\,\mathrm{SI}_{\mathrm{PD}}\,(1 - e^{-\tau / T_{1b}})}.$$
* **Ontology reading:**
  Perfusion maps are finite records (`Ontology.ImageRegistration`) obtained by inverting a smoothing vascular convolution operator (`dsc_convolution_not_injective`); truncated SVD discards attenuated high-frequency transit modes to keep the record stable against measurement thermal noise.
* **Scope:** Exact finite deconvolution and single-compartment pCASL (`ATT ≤ PLD`); multi-PLD transit-time dispersion extensions build on `BuxtonASLModel`.

### 17. `Radiology/DWI.lean` — Stejskal–Tanner, ADC, DTI, Kurtosis, and Tractography

* **Standard formulas:**
  * Narrow-pulse Stejskal–Tanner attenuation proved directly from `Bio.Diffusion.gaussianPropagator1D` via the complex Gaussian Fourier integral:
    $$S(b) = S_0 \int_{\mathbb{R}} G(D, \Delta, x) e^{i q x}\,dx = S_0 e^{-q^2 D \Delta} = S_0 e^{-b D}$$
    (`stejskalTanner_from_gaussianPropagator`), plus finite rectangular-gradient $b = (\gamma G \delta)^2(\Delta - \delta/3)$ (`bValueRect`, `bValueRectQ`) and two-point ADC recovery (`adcTwoPoint_recovers_D`).
  * Diffusion Tensor Imaging (`DiffusionTensor`): symmetric positive-semidefinite $3 \times 3$ matrix with nonnegative eigenvalues (`DiffusionTensor.eigvals_nonneg`), $\mathrm{MD} = \mathrm{Tr}(D)/3 = (\lambda_1+\lambda_2+\lambda_3)/3$ (`DiffusionTensor.meanDiffusivity_eq_mean_eigvals`), and fractional anisotropy $\mathrm{FA} \in [0, 1]$ (`faFromEigenvalues_mem_Icc`, `faFromEigenvalues_eq_zero_iff`, `faFromEigenvalues_rank_one`).
  * Non-mono-exponential decay (`DiffusionKurtosisModel`, strict Jensen excess for any two-compartment mixture `twoCompartment_exceeds_monoexponential`) and principal-eigenvector tractography (`PrincipalEigenvectorStreamline`, crossing-fibre degeneracy `crossingFibre_principal_degenerate`).
* **Ontology reading:**
  Scalar ADC, rank-2 DTI tensors, and deterministic streamline tractograms are finite records (`Ontology.ImageRegistration`) that collapse distinct multi-compartment or crossing-fibre microstructural wholes onto identical tensor records (`dti_record_collapses_crossing_fibres`).
* **Scope:** Exact Gaussian narrow-pulse Fourier integral and finite $3 \times 3$ spectral theory; high-angular-resolution spherical deconvolution (HARDI/CSD) extends beyond rank-2 tensors.

### 18. `Radiology/SWI_QSM.lean` — GRE Phase, SWI Phase Mask, and QSM Dipole Inversion

* **Standard formulas:**
  * Gradient-echo phase $\varphi = -\gamma \Delta B\,\mathrm{TE}$ (`grePhase`, `grePhaseQ`).
  * SWI negative-phase mask (Haacke et al. 2004): $f(\varphi) \in [0, 1]$ (`swiPhaseMask_mem_Icc`, `swiPhaseMask_mono`), $S_{\mathrm{SWI}} = S_{\mathrm{mag}} f(\varphi)^m$ (`swiSignal_le_mag`).
  * QSM k-space dipole kernel $D(\mathbf{k}) = \tfrac{1}{3} - k_z^2 / \|\mathbf{k}\|^2 \in [-\tfrac{2}{3}, \tfrac{1}{3}]$ (`dipoleKernel_mem_Icc`), vanishing on the **magic-angle cone** $k_x^2 + k_y^2 = 2 k_z^2$ (`dipoleKernel_eq_zero_iff`, exact integer vector $D(1, 1, 1) = 0$ `dipoleKernel_one_one_one`), rendering single-orientation QSM inversion non-unique (`qsm_inversion_nonunique`).
* **Ontology reading:**
  Static susceptibility phase is a reversible unitary transformation on the spin whole (`grePhase_is_reversible_whole`); the QSM forward field map is a non-injective k-space `Ontology.ImageRegistration` whose kernel contains the magic-angle cone (`qsm_forward_not_injective`).
* **Scope:** Exact magnetostatic dipole kernel in discrete k-space; phase unwrapping and background-field removal are preprocessing stages upstream of dipole inversion.

### 19. `Radiology/MRS.lean` — Chemical Shift, $J$-Coupling, LCModel Identifiability, and Water Suppression

* **Standard formulas:**
  * Field-invariant chemical shift $\delta = 10^6 (f - f_{\mathrm{ref}}) / f_{\mathrm{ref}}$ (`chemicalShiftPpm_field_independent`), with tabulated brain $^1\mathrm{H}$ resonances (Govindaraju et al. 2000: Lactate $1.33$, NAA $2.01$, Cr $3.03$, Cho $3.20$, mI $3.56$, water $4.70\ \text{ppm}$; `metabolite_ppm_ordering`).
  * Weakly coupled AX $J$-splitting $f_0 \pm J/2$ (`axDoublet_splitting`) and spin-echo modulation $\cos(\pi J\,\mathrm{TE})$, proving exact lactate inversion at $\mathrm{TE} = 1/J$ (`jCoupling_inverts_at_invJ`) and refocusing at $\mathrm{TE} = 2/J$ (`jCoupling_refocuses_at_two_invJ`).
  * Finite linear-combination quantification $y = B c$: unique identifiability iff the $M$ basis spectra are linearly independent (`mrs_identifiable_iff_linearIndependent`), requiring $M \le N$ (`mrs_identifiable_card_le`) and guaranteed when $B^\top B$ is invertible (`mrs_identifiable_of_gram_unit`).
  * CHESS water suppression (`CHESSWaterSuppression`, `chess_water_in_record_kernel`).
* **Ontology reading:**
  Chemical shielding and scalar $J$-coupling evolve the coherent molecular spin whole, whereas metabolite quantification writes a finite linear-combination record constrained by basis rank (`mrs_identifiable_card_le`); ideal CHESS places the dominant $4.70\ \text{ppm}$ water resonance in the zero-signal kernel.
* **Scope:** Weakly coupled first-order AX doublets and noiseless finite-basis identifiability; strong AB coupling and macromolecular spline baselines extend the basis matrix $B$.

### 20. `Radiology/fMRI.lean` — BOLD Acquisition, Multi-Echo Fit, GLM, PR, cvPCA, and Surrogates

* **Standard formulas:**
  * Gradient-echo BOLD sensitivity $S_0 \mathrm{TE} e^{-\mathrm{TE}/T_2^*}$ is uniquely maximised at $\mathrm{TE} = T_2^*$ (`bold_te_optimum_eq_T2Star`).
  * Two-echo mono-exponential acquisition uniquely separates $R_2^* = \ln(S_1/S_2)/(\mathrm{TE}_2 - \mathrm{TE}_1)$ and $S_0 = S_1 e^{R_2^* \mathrm{TE}_1}$ (`twoEcho_determines_S0_and_R2Star`).
  * Multiband acceleration SNR penalty $\mathrm{SNR}_{\mathrm{MB}} = \mathrm{SNR}_0 / (g \sqrt{R}) \le \mathrm{SNR}_0$ (`multiband_snr_le_baseline`) and structured physiological variation (cardiac/respiratory RETROICOR regressors, `PhysiologicalVariationModel`, explicitly modelled as structured physiological variation rather than measurement thermal noise).
  * Task GLM OLS theorem: $\hat{\beta}$ minimises $\|y - X\beta\|_2^2$ iff $(X^\top X)\hat{\beta} = X^\top y$ (`ols_minimiser_iff_normal_equations`, unique solution `ols_unique_solution`).
  * Resting-state statistics: Pearson correlation $|r(x, y)| \le 1$ (`pearsonCorr_abs_le_one`); participation ratio $\mathrm{PR}(\lambda) = (\sum \lambda_i)^2 / \sum \lambda_i^2 \in [1, \mathrm{rank}(\lambda)]$ (`participationRatio_ge_one`, `participationRatio_le_rank`).
  * Split-half cross-validated PCA (Stringer et al. 2019) on a finite product probability space: cross-half covariance is exact unbiased for shared variance (`cvpca_unbiased_shared_variance`), while same-half variance is biased upward (`cvpca_same_half_biased_upward`).
  * Phase-randomised surrogates (Theiler et al. 1992) on finite 1D DFT: exact power-spectrum preservation (`phaseRandomised_preserves_powerSpectrum`) and real-valuedness under conjugate-antisymmetric phase vectors (`phaseRandomised_real_if_antisymmetric`).
* **Ontology reading:**
  BOLD registers the slow haemodynamic and astrocytic whole (`Ontology.Conjecture_BOLDFilteredRecord`); phase-randomised surrogates preserve the finite second-order power-spectrum record while randomising phase couplings, and cvPCA separates reproducible shared structure from independent single-trial perturbations across split-half records.
* **Scope:** Exact finite-dimensional linear algebra, discrete probability spaces, and 1D DFT; temporal autocorrelation prewhitening (AR(1)/FAST) generalizes OLS via GLS whitening.

### 21. `Radiology/Safety.lean` — SAR Scaling, PNS `dB/dt` Limits, and Acoustic Noise

* **Standard formulas:**
  * Quasi-static inductive eddy-current SAR scaling: $\mathrm{SAR} = (\sigma c_g^2 / (2 \rho \tau_{\mathrm{rf}}^2))\, B_0^2 \alpha^2 D$ (`sar_eq_B0_sq_flip_sq_duty`), scaling quadratically in $B_0$ and flip angle $\alpha$ and linearly in duty cycle $D$ (`sar_scales_B0_sq`, `sar_scales_flip_sq`, `sar_scales_duty`), with IEC 60601-2-33:2022 limits (`IECSARLimits`).
  * Peripheral nerve stimulation hyperbolic rheobase–chronaxie threshold $dB/dt_{\mathrm{thresh}}(t_s) = r_0 (1 + \tau_c / t_s)$ (`pnsThreshold_strictAnti`, `pnsThreshold_gt_rheobase`, `PNSLimits`).
  * Acoustic Lorentz force model $F_L = I B_0$ and IEC 60601-2-33 $99\ \text{dBA}$ hearing-protection threshold (`AcousticSafetyModel`).
* **Ontology reading:**
  While ideal RF pulses are unitary on the spin-1/2 subsystem, the classical RF transmitter deposits macroscopic ohmic Joule heat into conductive tissue orders of magnitude above the microscopic Landauer floor of the registered image record.
* **Scope:** Quasi-static homogeneous-body scaling (valid up to ~3 T before high-field RF wavelength/standing-wave effects require full-wave Maxwell FDTD modelling at $\ge 7\ \text{T}$).

### 22. `Radiology/Artifacts.lean` — Chemical Shift, EPI Distortion, Gibbs Ringing, and Motion

* **Standard formulas:**
  * Chemical shift displacement: $\Delta x_{\mathrm{cs}} = \Delta f / (\bar{\gamma} G_{\mathrm{ro}})$ and $\Delta n_{\mathrm{cs}} = \Delta f / \mathrm{BW}_{\mathrm{pixel}}$ (`chemShift_pixel_formula`).
  * EPI susceptibility distortion in the phase-encode direction: $\Delta y = \Delta B / G_{\mathrm{eff}}$ and $\Delta n_{\mathrm{pe}} = \bar{\gamma} \Delta B\, N_{\mathrm{pe}}\, \mathrm{ESP}$ (`epi_susceptibility_displacement`).
  * Gibbs ringing: exact finite Fourier partial-sum overshoot $S_3(\pi/6) = \tfrac{1}{2} + \tfrac{28}{15\pi} \in (1.094, 1.095)$ (~9.4% overshoot, `stepFourierPartialSum_3_eval`, `gibbs_partialSum_3_overshoot`) and continuum Wilbraham–Gibbs limit (~8.95%, `ContinuumGibbsLimit`).
  * Motion as k-space inconsistency: stationary shift preserves k-space magnitude (`constant_shift_preserves_kspace_magnitude`), whereas alternating even/odd phase-encode error shifts the reconstructed image by half the FOV (`alternating_kspace_error_shifts_half_fov`).
* **Ontology reading:**
  Artifacts occur when the physical upstream whole violates the stationarity, on-resonance, or band-limitedness assumptions of the finite Fourier record decoder (`KSpace.reconstructImage1D`).
* **Scope:** Exact 1D geometric displacement, finite harmonic Gibbs bounds, and discrete `ZMod` motion phase errors; 2D/3D non-rigid motion requires full forward-model reconstruction.

---

## Companion Rust Crate (`rust/neuroimaging`)

The zero-dependency Rust crate `rust/neuroimaging` (built with `#![forbid(unsafe_code)]`, `#![deny(missing_docs)]`, `cargo clippy --all-targets -- -D warnings`, and `cargo fmt --check`) implements both exact `i128` rational (`Rat`) and floating-point (`f64`) versions of the computable definitions across `NeuroImaging`, `NeuroImaging.Bio`, and `NeuroImaging.Radiology` (signal equations, FLAIR null, relaxivity & turnover, Tofts, perfusion/ASL, Stejskal–Tanner/DTI, SWI/QSM, MRS, BOLD/multi-echo, OLS GLM, participation ratio, split-half cvPCA, phase-randomised surrogates, SAR/PNS, and artifacts), and verifies every exact rational golden vector from `NeuroImaging.Axioms`, `NeuroImaging.Bio.Audit`, and `NeuroImaging.Radiology.Audit` in automated unit tests.

---

## The Whole–Record Ontology for Imaging Scientists

An imaging scientist can use every equation in `NeuroImaging` as standard MR and biological physics. For readers curious about the repository's unifying framework, the ontology distinguishes two kinds of physical structure:

1. **The whole (upstream):** coherent, high-dimensional dynamics that evolve reversibly (unitarily or carry-forward), carry relative phases or continuous state distinctions that can interfere or be preserved, and can in principle be run back. In MRI, the phase-coherent transverse spin ensemble, Larmor precession, RF rotations, and static $B_0$ or deoxyhaemoglobin susceptibility dispersion live here: a $180^\circ$ pulse reverses static dephasing cleanly because no irreversible cut has yet been written (`spinEcho_pure_static_perfect_recovery`, `susceptibility_phase_is_reversible_whole`, `spin_echo_refocuses_static`). In cellular and vascular physiology, subthreshold passive membrane evolution (`rc_subthreshold_carry_forward`), coupled haemodynamics, and gap-junction astrocytic syncytia form the upstream continuous whole.
2. **A record (cut):** a lower-dimensional, flat, block-diagonal or discrete outcome produced by irreversible dephasing, threshold restoration, or finite sampling. Once spin–spin fluctuations ($T_2$) or receiver detection destroy off-diagonal phase coherences, no pulse can run the state back (`t2Dephasing_irreversible`, `no_pulse_restores_irreversible_dephasing`). Likewise, k-space sampling, ADC estimation, unrefocused gradient-echo BOLD, filtered BOLD time series, and cellular threshold crossings write finite records (`ImageRecord`, `ImageRegistration`, `ThresholdCut`) that collapse distinct upstream configurations (`aliasing_creates_record_collision`, `adc_not_injective_on_microstructure`, `bold_filtered_record_not_injective`, `syncytium_mean_record_discards_internal_modes`) and pay a thermodynamic Landauer heat floor when registered into a thermal bath (`imageRecord_landauer_floor`, `membrane_cut_heat_ge_landauer`, `rall_collapse_reduces_cut_floor`).

Statements that go beyond what Lean proves from the mathematical models (such as identifying macroscopic in vivo coherence, metabolic ATP/$\text{CMRO}_2$ expenditure, or BOLD haemodynamics with a specific physical cut) are always marked `CONJECTURE`.

---

## Verification

From `lean/mathlib/`:

```sh
lake build NeuroImaging
./verify.sh
```

Every theorem in `NeuroImaging` (MR physics core, `NeuroImaging.Bio`, and `NeuroImaging.Radiology`) is audited against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `admit`, no user-declared axioms, and no `native_decide`. Computable rational counterparts (`*Q`) are verified against exact golden vectors in `NeuroImaging/Axioms.lean` (MR core), `NeuroImaging/Bio/Audit.lean` (biological physics), and `NeuroImaging/Radiology/Audit.lean` (neuroradiology methods), and cross-checked in `rust/neuroimaging`.

---

## References

### Textbooks & Reference Monographs
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan, *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed., Wiley-Blackwell (2014), ISBN `978-0-471-72085-0`, DOI `10.1002/9781118633953`.
* M. H. Levitt, *Spin Dynamics: Basics of Nuclear Magnetic Resonance*, 2nd ed., Wiley (2008), ISBN `978-0-470-51117-6`.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*, Academic Press / Elsevier (2004), ISBN `978-0-12-092861-3`.
* R. B. Buxton, *Introduction to Functional Magnetic Resonance Imaging: Principles and Techniques*, 2nd ed., Cambridge University Press (2009), ISBN `978-0-521-89995-6`, DOI `10.1017/CBO9780511605505`.
* P. T. Callaghan, *Principles of Nuclear Magnetic Resonance Microscopy*, Oxford University Press (1991/1993), ISBN `978-0-19-853944-5` / `978-0-19-853997-1`, DOI `10.1093/oso/9780198539445.001.0001`.
* B. Hille, *Ion Channels of Excitable Membranes*, 3rd ed., Sinauer Associates (2001), ISBN `978-0-87893-321-1`.
* P. Nelson, *Biological Physics: Energy, Information, Life*, Updated 1st ed., W. H. Freeman (2008), ISBN `978-0-7167-9897-2` (Student Edition, Chiliagon Science 2020, ISBN `978-0-578-68702-5`).

### Primary Papers — MR Physics
* F. Bloch, *Nuclear Induction*, Phys. Rev. 70, 460–474 (1946), DOI `10.1103/PhysRev.70.460`.
* E. L. Hahn, *Spin Echoes*, Phys. Rev. 80, 580–594 (1950), DOI `10.1103/PhysRev.80.580`.
* H. Y. Carr and E. M. Purcell, *Effects of Diffusion on Free Precession in Nuclear Magnetic Resonance Experiments*, Phys. Rev. 94, 630–638 (1954), DOI `10.1103/PhysRev.94.630`.
* S. Meiboom and D. Gill, *Modified Spin-Echo Method for Measuring Nuclear Relaxation Times*, Rev. Sci. Instrum. 29, 688–691 (1958), DOI `10.1063/1.1716296`.
* R. R. Ernst and W. A. Anderson, *Application of Fourier Transform Spectroscopy to Magnetic Resonance*, Rev. Sci. Instrum. 37, 93–102 (1966), DOI `10.1063/1.1719961`.
* W. A. Edelstein, G. H. Glover, C. J. Hardy, and R. W. Redington, *The intrinsic signal-to-noise ratio in NMR imaging*, Magn. Reson. Med. 3(4), 604–618 (1986), DOI `10.1002/mrm.1910030413`.
* R. K. Harris, E. D. Becker, S. M. Cabral de Menezes, R. Goodfellow, and P. Granger, *NMR nomenclature: Nuclear spin properties and conventions for chemical shifts (IUPAC Recommendations 2001)*, Pure Appl. Chem. 73(11), 1795–1818 (2001), DOI `10.1351/pac200173111795`.

### Primary Papers — Biological Physics & fMRI
* J. L. M. Poiseuille, *Recherches expérimentales sur le mouvement des liquides dans les tubes de très petits diamètres*, Mém. Acad. Roy. Sci. Inst. France 9, 433–543 (1846).
* A. Fick, *Ueber Diffusion*, Ann. Phys. 170, 59–86 (1855), DOI `10.1002/andp.18551700105`.
* A. Fick, *Ueber die Messung des Blutquantums in den Herzventrikeln*, Sitzungsber. Phys.-Med. Ges. Würzburg, 16 (1870).
* A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. 322, 549–560 (1905), DOI `10.1002/andp.19053220806`.
* A. V. Hill, *The possible effects of the aggregation of the molecules of haemoglobin on its dissociation curves*, J. Physiol. 40, iv–vii (1910).
* L. Pauling and C. D. Coryell, *The magnetic properties and structure of hemoglobin, oxyhemoglobin and carbonmonoxyhemoglobin*, PNAS 22, 210–216 (1936), DOI `10.1073/pnas.22.4.210`.
* D. E. Goldman, *Potential, impedance, and rectification in membranes*, J. Gen. Physiol. 27, 37–60 (1943), DOI `10.1085/jgp.27.1.37`.
* A. L. Hodgkin and W. A. H. Rushton, *The electrical constants of a crustacean nerve fibre*, Proc. R. Soc. Lond. B 133, 444–479 (1946), DOI `10.1098/rspb.1946.0024`.
* A. L. Hodgkin and B. Katz, *The effect of sodium ions on the electrical activity of the giant axon of the squid*, J. Physiol. 108, 37–77 (1949), DOI `10.1113/jphysiol.1949.sp004310`.
* W. Rall, *Branching dendritic trees and motoneuron membrane resistivity*, Exp. Neurol. 1, 491–527 (1959), DOI `10.1016/0014-4886(59)90046-9`.
* W. Rall, *Theory of physiological properties of dendrites*, Ann. N. Y. Acad. Sci. 96, 1071–1092 (1962), DOI `10.1111/j.1749-6632.1962.tb54120.x`.
* R. L. Grubb Jr., M. E. Raichle, J. O. Eichling, and M. M. Ter-Pogossian, *The effects of changes in PaCO₂ on cerebral blood volume, blood flow, and vascular mean transit time*, Stroke 5, 630–639 (1974), DOI `10.1161/01.STR.5.5.630`.
* R. M. Weisskoff and S. Kiihne, *MRI susceptometry: image-based measurement of absolute susceptibility of MR contrast agents and human blood*, Magn. Reson. Med. 24, 375–383 (1992), DOI `10.1002/mrm.1910240219`.
* Y.-X. Li and J. Rinzel, *Equations for InsP₃ receptor-mediated [Ca²⁺]ᵢ oscillations derived from a detailed kinetic model: a Hodgkin–Huxley like formalism*, J. Theor. Biol. 166, 461–473 (1994), DOI `10.1006/jtbi.1994.1041`.
* D. A. Yablonskiy and E. M. Haacke, *Theory of NMR signal behavior in magnetically inhomogeneous tissues: the static dephasing regime*, Magn. Reson. Med. 32, 749–763 (1994), DOI `10.1002/mrm.1910320610`.
* R. B. Buxton, E. C. Wong, and L. R. Frank, *Dynamics of blood flow and oxygenation changes during brain activation: the balloon model*, Magn. Reson. Med. 39, 855–864 (1998), DOI `10.1002/mrm.1910390602`.
* K. J. Friston, P. Fletcher, O. Josephs, A. Holmes, M. D. Rugg, and R. Turner, *Event-related fMRI: characterizing differential responses*, NeuroImage 7, 30–40 (1998), DOI `10.1006/nimg.1997.0306`.
* C. Nicholson and E. Syková, *Extracellular space structure revealed by diffusion analysis*, Trends Neurosci. 21, 207–215 (1998), DOI `10.1016/S0166-2236(98)01261-2`.
* G. H. Glover, *Deconvolution of impulse response in event-related BOLD fMRI*, NeuroImage 9, 416–429 (1999), DOI `10.1006/nimg.1998.0419`.
* J. B. Mandeville, J. J. A. Marota, C. Ayata, G. Zaharchuk, M. A. Moskowitz, B. R. Rosen, and R. M. Weisskoff, *Evidence of a cerebrovascular postarteriole windkessel with delayed compliance*, J. Cereb. Blood Flow Metab. 19, 679–689 (1999), DOI `10.1097/00004647-199906000-00012`.
* W. M. Spees, D. A. Yablonskiy, M. C. Oswood, and J. J. H. Ackerman, *Water proton MR properties of human blood at 1.5 Tesla: magnetic susceptibility, T₁, T₂, T₂*, and non-Lorentzian signal behavior*, Magn. Reson. Med. 45, 533–542 (2001), DOI `10.1002/mrm.1072`.
* T. Obata, T. T. Liu, K. L. Miller, W.-M. Luh, E. C. Wong, L. R. Frank, and R. B. Buxton, *Discrepancies between BOLD and flow dynamics in primary and supplementary motor areas: application of the balloon model to the interpretation of BOLD transients*, NeuroImage 21, 144–153 (2004), DOI `10.1016/j.neuroimage.2003.08.040`.
* E. Syková and C. Nicholson, *Diffusion in brain extracellular space*, Physiol. Rev. 88, 1277–1340 (2008), DOI `10.1152/physrev.00027.2007`.
* D. Attwell, A. M. Buchan, S. Charpak, M. Lauritzen, B. A. MacVicar, and E. A. Newman, *Glial and neuronal control of brain blood flow*, Nature 468, 232–243 (2010), DOI `10.1038/nature09613`.
* C. Giaume, A. Koulakoff, L. Roux, D. Holcman, and N. Rouach, *Astroglial networks: a step further in neuroglial and gliovascular interactions*, Nat. Rev. Neurosci. 11, 87–99 (2010), DOI `10.1038/nrn2757`.
* A. Mishra, J. P. Reynolds, Y. Chen, A. V. Gourine, D. A. Rusakov, and D. Attwell, *Astrocytes mediate neurovascular signaling to capillary pericytes but not to arterioles*, Nat. Neurosci. 19, 1619–1627 (2016), DOI `10.1038/nn.4428`.
* A. Verkhratsky and M. Nedergaard, *Physiology of astroglia*, Physiol. Rev. 98, 239–389 (2018), DOI `10.1152/physrev.00042.2016`.
* M. Wang, Y. He, T. J. Sejnowski, and X. Yu, *Brain-state dependent astrocytic Ca²⁺ signals are coupled to both positive and negative BOLD-fMRI signals*, PNAS 115(7), E1647–E1656 (2018), DOI `10.1073/pnas.1711692115`.

### Primary Papers & Standards — Neuroradiology Methods
* E. O. Stejskal and J. E. Tanner, *Spin diffusion measurements: spin echoes in the presence of a time-dependent field gradient*, J. Chem. Phys. 42(1), 288–292 (1965), DOI `10.1063/1.1695690`.
* E. Hewitt and R. E. Hewitt, *The Gibbs–Wilbraham phenomenon: An episode in Fourier analysis*, Arch. Hist. Exact Sci. 21(2), 129–160 (1979), DOI `10.1007/BF00330404`.
* A. Haase, J. Frahm, W. Hänicke, and D. Matthaei, *¹H NMR chemical shift selective (CHESS) imaging*, Phys. Med. Biol. 30(4), 341–344 (1985), DOI `10.1088/0031-9155/30/4/008`.
* P. S. Tofts and A. G. Kermode, *Measurement of the blood-brain barrier permeability and leakage space using dynamic MR imaging. 1. Fundamental concepts*, Magn. Reson. Med. 17(2), 357–367 (1991), DOI `10.1002/mrm.1910170208`.
* J. Theiler, S. Eubank, A. Longtin, B. Galdrikian, and J. D. Farmer, *Testing for nonlinearity in time series: the method of surrogate data*, Physica D 58(1–4), 77–94 (1992), DOI `10.1016/0167-2789(92)90102-S`.
* S. W. Provencher, *Estimation of metabolite concentrations from localized in vivo proton NMR spectra*, Magn. Reson. Med. 30(6), 672–679 (1993), DOI `10.1002/mrm.1910300604`.
* P. J. Basser, J. Mattiello, and D. Le Bihan, *MR diffusion tensor spectroscopy and imaging*, Biophys. J. 66(1), 259–267 (1994), DOI `10.1016/S0006-3495(94)80775-1`.
* P. Jezzard and R. S. Balaban, *Correction for geometric distortion in echo planar images from B₀ field variations*, Magn. Reson. Med. 34(1), 65–73 (1995), DOI `10.1002/mrm.1910340111`.
* L. Østergaard, R. M. Weisskoff, D. A. Chesler, C. Gyldensted, and B. R. Rosen, *High resolution measurement of cerebral blood flow using intravascular tracer bolus passages. Part I: Mathematical approach and statistical analysis*, Magn. Reson. Med. 36(5), 715–725 (1996), DOI `10.1002/mrm.1910360510`.
* R. B. Buxton, L. R. Frank, E. C. Wong, B. Siewert, S. Warach, and R. R. Edelman, *A general kinetic model for quantitative perfusion imaging with arterial spin labeling*, Magn. Reson. Med. 40(3), 383–396 (1998), DOI `10.1002/mrm.1910400308`.
* J. P. Wansapura, S. K. Holland, R. S. Dunn, and W. S. Ball Jr., *NMR relaxation times in the human brain at 3.0 Tesla*, J. Magn. Reson. Imaging 9(4), 531–538 (1999), DOI `10.1002/(SICI)1522-2586(199904)9:4<531::AID-JMRI4>3.0.CO;2-L`.
* K. P. Pruessmann, M. Weiger, M. B. Scheidegger, and P. Boesiger, *SENSE: Sensitivity encoding for fast MRI*, Magn. Reson. Med. 42(5), 952–962 (1999), DOI `10.1002/(SICI)1522-2594(199911)42:5<952::AID-MRM16>3.0.CO;2-S`.
* P. S. Tofts et al., *Estimating kinetic parameters from dynamic contrast-enhanced T₁-weighted MRI of a diffusable tracer: standardized quantities and symbols*, J. Magn. Reson. Imaging 10(3), 223–232 (1999), DOI `10.1002/(SICI)1522-2586(199909)10:3<223::AID-JMRI2>3.0.CO;2-S`.
* V. Govindaraju, K. Young, and A. A. Maudsley, *Proton NMR chemical shifts and coupling constants for brain metabolites*, NMR Biomed. 13(3), 129–153 (2000), DOI `10.1002/1099-1492(200005)13:3<129::AID-NBM619>3.0.CO;2-V`.
* G. H. Glover, T.-Q. Li, and D. Ress, *Image-based method for retrospective correction of physiological motion effects in fMRI: RETROICOR*, Magn. Reson. Med. 44(1), 162–167 (2000), DOI `10.1002/1522-2594(200007)44:1<162::AID-MRM23>3.0.CO;2-E`.
* H. Lu, C. Clingman, X. Golay, and P. C. M. van Zijl, *Determining the longitudinal relaxation time (T₁) of blood at 3.0 Tesla*, Magn. Reson. Med. 52(3), 679–682 (2004), DOI `10.1002/mrm.20178`.
* E. M. Haacke, Y. Xu, Y.-C. N. Cheng, and J. R. Reichenbach, *Susceptibility weighted imaging (SWI)*, Magn. Reson. Med. 52(3), 612–618 (2004), DOI `10.1002/mrm.20198`.
* G. J. Stanisz, E. E. Odrobina, J. Pun, M. Escaravage, S. J. Graham, M. J. Bronskill, and R. M. Henkelman, *T₁, T₂ relaxation and magnetization transfer in tissue at 3T*, Magn. Reson. Med. 54(3), 507–512 (2005), DOI `10.1002/mrm.20605`.
* J. H. Jensen, J. A. Helpern, A. Ramani, H. Lu, and K. Kaczynski, *Diffusional kurtosis imaging: The quantification of non-gaussian water diffusion by means of magnetic resonance imaging*, Magn. Reson. Med. 53(6), 1432–1440 (2005), DOI `10.1002/mrm.20508`.
* R. A. de Graaf, *In Vivo NMR Spectroscopy: Principles and Techniques*, 2nd ed., Wiley (2007), ISBN `978-0-470-02670-0`.
* L. de Rochefort, T. Liu, B. Kressler, J. Liu, P. Spincemaille, V. Lebon, J. Wu, and Y. Wang, *Quantitative susceptibility map reconstruction from MR phase data using bayesian regularization: validation and application to brain imaging*, Magn. Reson. Med. 63(1), 194–206 (2010), DOI `10.1002/mrm.22187`.
* P. Kundu, S. J. Inati, J. W. Evans, W.-M. Luh, and P. A. Bandettini, *Differentiating BOLD and non-BOLD signals in fMRI time series using multi-echo EPI*, NeuroImage 60(3), 1759–1770 (2012), DOI `10.1016/j.neuroimage.2011.12.028`.
* D. C. Alsop et al., *Recommended implementation of arterial spin-labeled perfusion MRI for clinical applications: A consensus of the ISMRM perfusion study group and the European consortium for ASL in dementia*, Magn. Reson. Med. 73(1), 102–116 (2015), DOI `10.1002/mrm.25197`.
* Y. Wang and T. Liu, *Quantitative susceptibility mapping (QSM): Decoding MRI data for a tissue magnetic biomarker*, Magn. Reson. Med. 73(1), 82–101 (2015), DOI `10.1002/mrm.25358`.
* C. Stringer, M. Pachitariu, N. Steinmetz, M. Carandini, and K. D. Harris, *High-dimensional geometry of population responses in visual cortex*, Nature 571, 361–365 (2019), DOI `10.1038/s41586-019-1346-5`.
* International Electrotechnical Commission, *IEC 60601-2-33:2022 — Particular requirements for the basic safety and essential performance of magnetic resonance equipment for medical diagnosis*, 4th ed. (2022), ISBN `978-2-8322-5162-1`.
