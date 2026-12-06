import NeuroImaging.Radiology.Contrasts
import NeuroImaging.Radiology.Gadolinium
import NeuroImaging.Radiology.Perfusion
import NeuroImaging.Radiology.DWI
import NeuroImaging.Radiology.SWI_QSM
import NeuroImaging.Radiology.MRS
import NeuroImaging.Radiology.fMRI
import NeuroImaging.Radiology.Safety
import NeuroImaging.Radiology.Artifacts

/-!
# NeuroImaging.Radiology Golden-Vector Checks and Foundation Audit

Exact computable rational (`ℚ`) golden vectors proved by kernel reduction (`norm_num`) across all
nine neuroradiology modules (for cross-verification against the `rust/neuroimaging` crate),
together with central `#print axioms` checks.
-/

namespace NeuroImaging.Radiology.Audit

open NeuroImaging.Radiology

/-! ## 1. Exact rational golden vectors -/

/-- 3 T brain tissue `T₁`/`T₂` golden values (`s`). -/
theorem golden_tissue3T :
    t1Nominal3TQ .whiteMatter = 832 / 1000 ∧
    t2Nominal3TQ .whiteMatter = 80 / 1000 ∧
    t1Nominal3TQ .greyMatter = 1331 / 1000 ∧
    t2Nominal3TQ .greyMatter = 110 / 1000 ∧
    t1Nominal3TQ .csf = 4163 / 1000 ∧
    t2Nominal3TQ .csf = 2 := by
  norm_num [t1Nominal3TQ, t2Nominal3TQ]

/-- Double inversion recovery (`dirMzQ`) and two-tissue `T₂` contrast golden vectors. -/
theorem golden_contrastsQ :
    dirMzQ 1 (1 / 2) (1 / 2) = 1 / 2 ∧
    dirMzQ 1 (1 / 4) (2 / 3) = 0 ∧
    twoTissueT2ContrastQ (1 / 4) (3 / 4) = 1 / 2 := by
  norm_num [dirMzQ, twoTissueT2ContrastQ]

/-- Gadolinium relaxivity and Tofts forward-Euler step golden vectors. -/
theorem golden_gadoliniumQ :
    R1GdQ 1 4 (1 / 2) = 3 ∧
    R2GdQ 10 5 (1 / 2) = 25 / 2 ∧
    T1GdQ 1 4 (1 / 2) = 1 / 3 ∧
    T2GdQ (1 / 10) 5 (1 / 2) = 2 / 25 ∧
    toftsStepQ (1 / 5) (1 / 2) (1 / 10) 4 1 = 103 / 100 := by
  norm_num [R1GdQ, R2GdQ, T1GdQ, T2GdQ, toftsStepQ]

/-- Perfusion golden vectors: Central Volume Theorem, truncated SVD filter, and Alsop (2015)
pCASL CBF formula. -/
theorem golden_perfusionQ :
    mttQ 4 (4 / 5) = 5 ∧
    tsvdInvQ (1 / 2) (1 / 4) = 2 ∧
    tsvdInvQ (1 / 10) (1 / 4) = 0 ∧
    alsop2015PCASLCBFQ (9 / 10) (1 / 100) (3 / 4) (3 / 2) 1 2 (1 / 2) = 96 := by
  norm_num [mttQ, tsvdInvQ, alsop2015PCASLCBFQ]

/-- DWI/DTI golden vectors: rectangular `b`-value, mean diffusivity, and squared fractional
anisotropy (`FA² = 1/6` for `(2, 1, 1)`, `1` for rank-1, `0` for isotropic). -/
theorem golden_dwiQ :
    bValueRectQ 10 2 (3 / 10) 1 = 162 / 5 ∧
    mdQ 3 1 2 = 2 ∧
    faSqQ 2 1 1 = 1 / 6 ∧
    faSqQ 3 0 0 = 1 ∧
    faSqQ 2 2 2 = 0 := by
  norm_num [bValueRectQ, mdQ, faSqQ]

/-- SWI/QSM golden vectors: GRE phase, SWI negative-phase mask, and dipole kernel (including the
magic-angle cone `D(1, 1, 1) = 0`, parallel `D(0, 0, 1) = -2/3`, perpendicular `D(1, 0, 0) = 1/3`). -/
theorem golden_swiQsmQ :
    grePhaseQ 42 (1 / 1000) (1 / 20) = -21 / 10000 ∧
    swiPhaseMaskNormQ (-1 / 4) = 3 / 4 ∧
    swiPhaseMaskNormQ (1 / 2) = 1 ∧
    swiPhaseMaskNormQ (-3 / 2) = 0 ∧
    dipoleKernelQ 1 1 1 = 0 ∧
    dipoleKernelQ 0 0 1 = -2 / 3 ∧
    dipoleKernelQ 1 0 0 = 1 / 3 := by
  norm_num [grePhaseQ, swiPhaseMaskNormQ, dipoleKernelQ]

/-- MRS golden vectors: chemical shift in ppm and tabulated NAA / lactate resonances. -/
theorem golden_mrsQ :
    chemicalShiftPpmQ (1000002 / 1000000) 1 = 2 ∧
    metabolitePpmQ .naa = 201 / 100 ∧
    metabolitePpmQ .lactate = 133 / 100 := by
  norm_num [chemicalShiftPpmQ, metabolitePpmQ]

/-- fMRI participation ratio golden vectors: `PR(3, 1, 0) = 8/5`, `PR(2, 2, 2) = 3`,
`PR(5, 0, 0) = 1`. -/
theorem golden_fmriPRQ :
    participationRatioQ ![3, 1, 0] = 8 / 5 ∧
    participationRatioQ ![2, 2, 2] = 3 ∧
    participationRatioQ ![5, 0, 0] = 1 := by
  norm_num [participationRatioQ, Fin.sum_univ_three]

/-- Safety and artifacts golden vectors: SAR proxy, PNS rheobase–chronaxie threshold, chemical
shift pixel displacement, EPI susceptibility distortion, and `M = 3` Gibbs sine-series sum. -/
theorem golden_safetyArtifactsQ :
    sarProxyQ 1 3 2 (1 / 100) (1 / 10) = 36000 ∧
    pnsThresholdQ 20 (36 / 100000) (36 / 100000) = 40 ∧
    chemShiftPixelsQ 440 220 = 2 ∧
    epiDistortionPixelsQ 42000000 (1 / 1000000) 64 (1 / 2000) = 168 / 125 ∧
    gibbsM3CoeffQ = 14 / 15 := by
  norm_num [sarProxyQ, pnsThresholdQ, chemShiftPixelsQ, epiDistortionPixelsQ, gibbsM3CoeffQ]

end NeuroImaging.Radiology.Audit

/-! ## 2. Central foundation audit across NeuroImaging.Radiology -/

#print axioms NeuroImaging.Radiology.flair_nulls_csf
#print axioms NeuroImaging.Radiology.flair_residual_tissue_positive
#print axioms NeuroImaging.Radiology.twoTissueT2Contrast_maximised_at_opt
#print axioms NeuroImaging.Radiology.spgrGdSignal_strictMono_t1_regime
#print axioms NeuroImaging.Radiology.spgrGdSignal_pi_half_maximised_at_turnover
#print axioms NeuroImaging.Radiology.toftsConvolution_solves_ode
#print axioms NeuroImaging.Radiology.discrete_central_volume_theorem
#print axioms NeuroImaging.Radiology.tsvd_pinv_bound
#print axioms NeuroImaging.Radiology.alsop2015_pcasl_cbf_formula
#print axioms NeuroImaging.Radiology.stejskalTanner_from_gaussianPropagator
#print axioms NeuroImaging.Radiology.faFromEigenvalues_mem_Icc
#print axioms NeuroImaging.Radiology.twoCompartment_exceeds_monoexponential
#print axioms NeuroImaging.Radiology.dipoleKernel_eq_zero_iff
#print axioms NeuroImaging.Radiology.qsm_inversion_nonunique
#print axioms NeuroImaging.Radiology.mrs_identifiable_iff_linearIndependent
#print axioms NeuroImaging.Radiology.bold_te_optimum_eq_T2Star
#print axioms NeuroImaging.Radiology.twoEcho_determines_S0_and_R2Star
#print axioms NeuroImaging.Radiology.ols_minimiser_iff_normal_equations
#print axioms NeuroImaging.Radiology.participationRatio_ge_one
#print axioms NeuroImaging.Radiology.participationRatio_le_rank
#print axioms NeuroImaging.Radiology.cvpca_unbiased_shared_variance
#print axioms NeuroImaging.Radiology.phaseRandomised_preserves_powerSpectrum
#print axioms NeuroImaging.Radiology.sar_eq_B0_sq_flip_sq_duty
#print axioms NeuroImaging.Radiology.gibbs_partialSum_3_overshoot
#print axioms NeuroImaging.Radiology.alternating_kspace_error_shifts_half_fov
#print axioms NeuroImaging.Radiology.Audit.golden_tissue3T
#print axioms NeuroImaging.Radiology.Audit.golden_contrastsQ
#print axioms NeuroImaging.Radiology.Audit.golden_gadoliniumQ
#print axioms NeuroImaging.Radiology.Audit.golden_perfusionQ
#print axioms NeuroImaging.Radiology.Audit.golden_dwiQ
#print axioms NeuroImaging.Radiology.Audit.golden_swiQsmQ
#print axioms NeuroImaging.Radiology.Audit.golden_mrsQ
#print axioms NeuroImaging.Radiology.Audit.golden_fmriPRQ
#print axioms NeuroImaging.Radiology.Audit.golden_safetyArtifactsQ
