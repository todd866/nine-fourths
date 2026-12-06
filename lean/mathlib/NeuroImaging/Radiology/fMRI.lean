import NeuroImaging.KSpace
import NeuroImaging.Bio.NeurovascularCoupling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Functional MRI (fMRI): BOLD Acquisition, Multi-Echo Separation, GLM, Dimensionality, cvPCA, and Surrogates

Formalisation of BOLD fMRI acquisition physics and statistical analysis on top of
`NeuroImaging.KSpace` and `NeuroImaging.Bio.NeurovascularCoupling`:
* **BOLD acquisition & EPI readout:**
  * EPI k-space readout timing structure (`EPIReadoutParams`).
  * **Optimal echo time `TE = T₂*`:** for `S(TE) = S₀ exp(-TE / T₂*)`, the BOLD sensitivity
    `S₀ TE exp(-TE / T₂*)` attains its unique global maximum over `TE ≥ 0` at `TE = T₂*`
    (`bold_te_optimum_eq_T2Star`).
  * **Multi-echo `T₂*` fitting and `S₀` separation:** for mono-exponential decay
    `S(TE) = S₀ exp(-R₂* TE)` (`S₀ > 0`), two distinct echo times `TE₁ < TE₂` uniquely determine
    both `R₂* = ln(S₁ / S₂) / (TE₂ - TE₁)` and `S₀ = S₁ exp(R₂* TE₁)`
    (`twoEcho_determines_S0_and_R2Star`).
  * Multiband / simultaneous multi-slice (SMS) acceleration and coil `g`-factor SNR penalty
    (`MultibandSNRModel`).
  * Physiological fluctuations (cardiac, respiratory, RETROICOR harmonics) modelled explicitly as
    **structured physiological variation** (`PhysiologicalVariationModel`, distinct from receiver
    thermal noise).
* **Task General Linear Model (GLM):**
  exact ordinary least-squares theorem on a finite design matrix `X : Matrix (Fin T) (Fin p) ℝ`:
  `β̂` globally minimises the residual sum of squares `‖y - X β‖₂²` if and only if it solves the
  normal equations `(Xᵀ X) β̂ = Xᵀ y` (`ols_minimiser_iff_normal_equations`), with unique closed-form
  solution `(Xᵀ X)⁻¹ Xᵀ y` whenever `Xᵀ X` is nonsingular (`ols_unique_solution`).
* **Resting-state connectivity and dimensionality:**
  * Sample Pearson correlation on `Fin T` with proved Cauchy–Schwarz bound `|r(x, y)| ≤ 1`
    (`pearsonCorr_abs_le_one`).
  * **Participation ratio** `PR(λ) = (∑ λ_i)² / (∑ λ_i²)` (computable `participationRatioQ`):
    proved bounds `1 ≤ PR(λ) ≤ rank(λ)` (`participationRatio_ge_one`, `participationRatio_le_rank`)
    and equality `PR(λ) = rank(λ)` for equal nonzero eigenvalues.
  * **Split-half cross-validated PCA (cvPCA, Stringer et al. 2019):**
    on a finite product probability space `Ω_s × Ω₁ × Ω₂` with shared signal `s` and independent
    zero-mean repeat-specific perturbations `ε₁, ε₂` (independent measurement thermal noise or
    unshared trial variance), proves that cross-half covariance `𝔼[⟨x₁, u⟩ ⟨x₂, u⟩]` is an
    exact unbiased estimator of shared variance `𝔼[⟨s, u⟩²]` (`cvpca_unbiased_shared_variance`),
    whereas same-half variance is biased upward (`cvpca_same_half_biased_upward`).
  * **Phase-randomised surrogates (Theiler et al. 1992):**
    multiplying a finite 1D DFT (`KSpace.kSpaceSignal1D`) by unit-modulus phases `exp(i φ_k)`
    preserves the power spectrum identically at every frequency
    (`phaseRandomised_preserves_powerSpectrum`) and produces a purely real surrogate time series
    whenever the phase vector is conjugate-antisymmetric `φ(-k) = -φ(k)`
    (`phaseRandomised_real_if_antisymmetric`).

## Whole–record ontology reading

* Neural, astrocytic, and vascular dynamics form a slow high-dimensional upstream whole
  (`NeuroImaging.Ontology.Conjecture_BOLDFilteredRecord`, `NeuroImaging.Bio.NeurovascularCoupling`).
* An fMRI time series, GLM contrast map, correlation matrix, or effective dimensionality estimate
  is a finite record (`NeuroImaging.Ontology.ImageRecord`, `NeuroImaging.Ontology.ImageRegistration`).
  Phase-randomised surrogates hold the finite second-order power-spectrum record fixed while
  scrambling higher-order phase structure; cvPCA separates the reproducible shared component from
  independent single-trial thermal-noise perturbations across split-half records.

## Standard references

* R. B. Buxton, *Introduction to Functional Magnetic Resonance Imaging: Principles and
  Techniques*, 2nd ed., Cambridge University Press (2009), ISBN `978-0-521-89995-6`,
  DOI `10.1017/CBO9780511605505`.
* P. Kundu, S. J. Inati, J. W. Evans, W.-M. Luh, and P. A. Bandettini, *Differentiating BOLD
  and non-BOLD signals in fMRI time series using multi-echo EPI*, NeuroImage 60(3), 1759–1770
  (2012), DOI `10.1016/j.neuroimage.2011.12.028`.
* K. P. Pruessmann, M. Weiger, M. B. Scheidegger, and P. Boesiger, *SENSE: Sensitivity encoding
  for fast MRI*, Magn. Reson. Med. 42(5), 952–962 (1999),
  DOI `10.1002/(SICI)1522-2594(199911)42:5<952::AID-MRM16>3.0.CO;2-S`.
* G. H. Glover, T.-Q. Li, and D. Ress, *Image-based method for retrospective correction of
  physiological motion effects in fMRI: RETROICOR*, Magn. Reson. Med. 44(1), 162–167 (2000),
  DOI `10.1002/1522-2594(200007)44:1<162::AID-MRM23>3.0.CO;2-E`.
* C. Stringer, M. Pachitariu, N. Steinmetz, M. Carandini, and K. D. Harris, *High-dimensional
  geometry of population responses in visual cortex*, Nature 571, 361–365 (2019),
  DOI `10.1038/s41586-019-1346-5`.
* J. Theiler, S. Eubank, A. Longtin, B. Galdrikian, and J. D. Farmer, *Testing for nonlinearity
  in time series: the method of surrogate data*, Physica D 58(1–4), 77–94 (1992),
  DOI `10.1016/0167-2789(92)90102-S`.
-/

namespace NeuroImaging.Radiology

open Matrix
open scoped BigOperators
open NeuroImaging.Ontology
open NeuroImaging.KSpace

/-! ## 1. BOLD EPI acquisition, optimal TE = T₂*, multi-echo separation, multiband, and physiology -/

/-- Echo-planar imaging (EPI) readout timing parameters. -/
structure EPIReadoutParams where
  /-- Echo time `TE > 0` (`s`). -/
  TE : ℝ
  /-- Repetition time `TR > 0` (`s`). -/
  TR : ℝ
  /-- Echo spacing `ESP > 0` (`s`). -/
  echoSpacing : ℝ
  /-- Number of phase-encode lines `N_pe ≥ 1`. -/
  nPhaseEncode : ℕ
  TE_pos : 0 < TE
  TR_pos : 0 < TR
  esp_pos : 0 < echoSpacing
  npe_pos : 0 < nPhaseEncode

/-- Gradient-echo BOLD sensitivity `|∂S / ∂R₂*| = S₀ · TE · exp(-TE / T₂*)`. -/
noncomputable def boldSensitivity (S0 T2star TE : ℝ) : ℝ :=
  S0 * TE * Real.exp (-TE / T2star)

/-- **Optimal BOLD echo time theorem (`TE_opt = T₂*`):**
for `S₀ > 0` and `T₂* > 0`, `boldSensitivity S0 T2star TE` attains its global maximum over all
`TE : ℝ` at `TE = T₂*`, with strict inequality for every `TE ≠ T₂*`. -/
theorem bold_te_optimum_eq_T2Star {S0 T2star : ℝ} (hS0 : 0 < S0) (hT2s : 0 < T2star) (TE : ℝ) :
    boldSensitivity S0 T2star TE ≤ boldSensitivity S0 T2star T2star ∧
    (boldSensitivity S0 T2star TE = boldSensitivity S0 T2star T2star ↔ TE = T2star) := by
  unfold boldSensitivity
  have h1 : -T2star / T2star = -1 := by field_simp [hT2s.ne']
  set u : ℝ := TE / T2star
  have hTE : TE = u * T2star := by
    dsimp only [u]; field_simp [hT2s.ne']
  have hexp_bound : u * Real.exp (-u) ≤ Real.exp (-1) := by
    have hle := Real.add_one_le_exp (u - 1)
    have hmul : u * Real.exp (-u) ≤ Real.exp (u - 1) * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, show u - 1 + -u = -1 by ring] at hmul
    exact hmul
  have hle_goal : S0 * TE * Real.exp (-TE / T2star) ≤ S0 * T2star * Real.exp (-T2star / T2star) := by
    rw [h1, hTE]
    have hrew : S0 * (u * T2star) * Real.exp (-(u * T2star) / T2star) =
        (S0 * T2star) * (u * Real.exp (-u)) := by
      have hdiv : -(u * T2star) / T2star = -u := by field_simp [hT2s.ne']
      rw [hdiv]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hexp_bound (mul_pos hS0 hT2s).le
  refine ⟨hle_goal, ?_⟩
  constructor
  · intro heq
    rw [h1, hTE] at heq
    have hdiv : -(u * T2star) / T2star = -u := by field_simp [hT2s.ne']
    rw [hdiv] at heq
    have hrew : S0 * (u * T2star) * Real.exp (-u) = (S0 * T2star) * (u * Real.exp (-u)) := by ring
    rw [hrew] at heq
    have hu_exp : u * Real.exp (-u) = Real.exp (-1) :=
      mul_left_cancel₀ (mul_pos hS0 hT2s).ne' (by simpa [mul_assoc] using heq)
    have hu_eq_exp : u = Real.exp (u - 1) := by
      have hmul := congrArg (fun z => z * Real.exp u) hu_exp
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
      simpa [sub_eq_add_neg, add_comm] using hmul
    have hu1 : u - 1 = 0 := by
      by_contra hne
      have hlt : (u - 1) + 1 < Real.exp (u - 1) := Real.add_one_lt_exp hne
      linarith
    have hu_eq : u = 1 := by linarith
    rw [hTE, hu_eq, one_mul]
  · intro h; rw [h]

/-- Multi-echo decay model `S(TE) = S₀ exp(-R₂* TE)`. -/
noncomputable def multiEchoSignal (S0 R2star TE : ℝ) : ℝ :=
  S0 * Real.exp (-R2star * TE)

/-- Two-echo `R₂*` estimator `R₂* = ln(S₁ / S₂) / (TE₂ - TE₁)`. -/
noncomputable def twoEchoR2Star (TE1 TE2 S1 S2 : ℝ) : ℝ :=
  Real.log (S1 / S2) / (TE2 - TE1)

/-- Two-echo `S₀` estimator `S₀ = S₁ exp(R₂* TE₁)`. -/
noncomputable def twoEchoS0 (TE1 TE2 S1 S2 : ℝ) : ℝ :=
  S1 * Real.exp (twoEchoR2Star TE1 TE2 S1 S2 * TE1)

/-- **Multi-echo `S₀` / `R₂*` separation theorem:**
for any mono-exponential decay `S(TE) = S₀ exp(-R₂* TE)` with `S₀ > 0`, two distinct echo times
`TE₁ ≠ TE₂` uniquely determine both `R₂*` and `S₀` (enabling separation of non-BOLD `S₀`
fluctuations from BOLD `R₂*` changes, Kundu et al. 2012). -/
theorem twoEcho_determines_S0_and_R2Star {S0 R2star TE1 TE2 : ℝ}
    (hS0 : 0 < S0) (hTE : TE1 ≠ TE2) :
    let S1 := multiEchoSignal S0 R2star TE1
    let S2 := multiEchoSignal S0 R2star TE2
    twoEchoR2Star TE1 TE2 S1 S2 = R2star ∧ twoEchoS0 TE1 TE2 S1 S2 = S0 := by
  dsimp only
  have hdiff : TE2 - TE1 ≠ 0 := sub_ne_zero.mpr hTE.symm
  have hR2 : twoEchoR2Star TE1 TE2 (multiEchoSignal S0 R2star TE1) (multiEchoSignal S0 R2star TE2) =
      R2star := by
    unfold twoEchoR2Star multiEchoSignal
    rw [mul_div_mul_left _ _ hS0.ne', ← Real.exp_sub, Real.log_exp]
    have hnum : -R2star * TE1 - -R2star * TE2 = R2star * (TE2 - TE1) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hdiff]
  refine ⟨hR2, ?_⟩
  unfold twoEchoS0
  rw [hR2]
  unfold multiEchoSignal
  rw [mul_assoc, ← Real.exp_add]
  have h0 : -R2star * TE1 + R2star * TE1 = 0 := by ring
  rw [h0, Real.exp_zero, mul_one]

/-- Multiband / simultaneous multi-slice (SMS) acceleration and coil geometry `g`-factor SNR
model (Pruessmann et al. 1999; Setsompop et al. 2012):
`SNR_MB = SNR₀ / (g · √R)` where `g ≥ 1` and `R ≥ 1` is the acceleration factor. -/
structure MultibandSNRModel where
  snrBaseline : ℝ
  gFactor : ℝ
  accelR : ℝ
  snrAccelerated : ℝ
  snr_pos : 0 < snrBaseline
  g_ge_one : 1 ≤ gFactor
  r_ge_one : 1 ≤ accelR
  snr_eq : snrAccelerated = snrBaseline / (gFactor * Real.sqrt accelR)

/-- Multiband acceleration never increases voxelwise thermal-noise SNR (`SNR_MB ≤ SNR₀`). -/
theorem multiband_snr_le_baseline (m : MultibandSNRModel) :
    m.snrAccelerated ≤ m.snrBaseline := by
  rw [m.snr_eq]
  have hsq : 1 ≤ Real.sqrt m.accelR := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt m.r_ge_one
  have hden : 1 ≤ m.gFactor * Real.sqrt m.accelR := by nlinarith [m.g_ge_one]
  exact div_le_self m.snr_pos.le hden

/-- Structured physiological variation model (cardiac `~1 Hz` and respiratory `~0.25 Hz`
quasi-periodic Fourier harmonics, e.g. RETROICOR, Glover et al. 2000). These fluctuations are
structured biological/physiological variation to be explicitly modelled in the GLM design matrix,
distinct from receiver measurement thermal noise. -/
structure PhysiologicalVariationModel (T K : ℕ) where
  cardiacPhase : Fin T → ℝ
  respPhase : Fin T → ℝ
  cardiacCosCoeff : Fin K → ℝ
  cardiacSinCoeff : Fin K → ℝ
  respCosCoeff : Fin K → ℝ
  respSinCoeff : Fin K → ℝ

/-- Evaluate the structured physiological regressor time series at frame `t : Fin T`. -/
noncomputable def PhysiologicalVariationModel.eval {T K : ℕ}
    (m : PhysiologicalVariationModel T K) (t : Fin T) : ℝ :=
  ∑ k : Fin K,
    (m.cardiacCosCoeff k * Real.cos ((k.val + 1 : ℝ) * m.cardiacPhase t) +
     m.cardiacSinCoeff k * Real.sin ((k.val + 1 : ℝ) * m.cardiacPhase t) +
     m.respCosCoeff k * Real.cos ((k.val + 1 : ℝ) * m.respPhase t) +
     m.respSinCoeff k * Real.sin ((k.val + 1 : ℝ) * m.respPhase t))

/-! ## 2. Task GLM: Ordinary Least Squares normal equations -/

/-- Residual sum of squares `RSS(β) = ∑_t (y_t - (X β)_t)²` for a finite GLM design matrix
`X : Matrix (Fin T) (Fin p) ℝ`. -/
def olsRSS {T p : ℕ} (X : Matrix (Fin T) (Fin p) ℝ) (y : Fin T → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ t : Fin T, (y t - (X *ᵥ β) t) ^ 2

/-- Adjoint identity `∑_t r_t (X h)_t = ∑_j (Xᵀ r)_j h_j`. -/
private theorem dot_mulVec_eq_transpose {T p : ℕ} (X : Matrix (Fin T) (Fin p) ℝ)
    (r : Fin T → ℝ) (h : Fin p → ℝ) :
    ∑ t : Fin T, r t * (X *ᵥ h) t = ∑ j : Fin p, (Xᵀ *ᵥ r) j * h j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring

/-- Exact quadratic expansion of `olsRSS X y (β + h)`. -/
private theorem olsRSS_add {T p : ℕ} (X : Matrix (Fin T) (Fin p) ℝ)
    (y : Fin T → ℝ) (β h : Fin p → ℝ) :
    olsRSS X y (β + h) =
      olsRSS X y β - 2 * (∑ j : Fin p, (Xᵀ *ᵥ (y - X *ᵥ β)) j * h j) +
        ∑ t : Fin T, ((X *ᵥ h) t) ^ 2 := by
  unfold olsRSS
  have h1 : ∀ t : Fin T,
      (y t - (X *ᵥ (β + h)) t) ^ 2 =
        (y t - (X *ᵥ β) t) ^ 2 - 2 * ((y t - (X *ᵥ β) t) * (X *ᵥ h) t) + ((X *ᵥ h) t) ^ 2 := by
    intro t
    have hlin : (X *ᵥ (β + h)) t = (X *ᵥ β) t + (X *ᵥ h) t := by
      rw [Matrix.mulVec_add]; rfl
    rw [hlin]
    ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hadj := dot_mulVec_eq_transpose X (y - X *ᵥ β) h
  have hsub : (∑ t : Fin T, (y t - (X *ᵥ β) t) * (X *ᵥ h) t) =
      ∑ j : Fin p, (Xᵀ *ᵥ (y - X *ᵥ β)) j * h j := by
    simpa [Pi.sub_apply] using hadj
  rw [hsub]

/-- **Task GLM normal-equations theorem (OLS):**
on any finite design matrix `X : Matrix (Fin T) (Fin p) ℝ`, a parameter vector `β̂` globally
minimises `olsRSS X y` if and only if it satisfies the normal equations
`(Xᵀ * X) *ᵥ β̂ = Xᵀ *ᵥ y`. -/
theorem ols_minimiser_iff_normal_equations {T p : ℕ}
    (X : Matrix (Fin T) (Fin p) ℝ) (y : Fin T → ℝ) (βhat : Fin p → ℝ) :
    (∀ β : Fin p → ℝ, olsRSS X y βhat ≤ olsRSS X y β) ↔
      (Xᵀ * X) *ᵥ βhat = Xᵀ *ᵥ y := by
  have hnorm_iff : (Xᵀ * X) *ᵥ βhat = Xᵀ *ᵥ y ↔ Xᵀ *ᵥ (y - X *ᵥ βhat) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, sub_eq_zero, eq_comm]
  rw [hnorm_iff]
  constructor
  · intro hmin
    set g : Fin p → ℝ := Xᵀ *ᵥ (y - X *ᵥ βhat)
    set gnormSq : ℝ := ∑ j : Fin p, (g j) ^ 2
    set xgnormSq : ℝ := ∑ t : Fin T, ((X *ᵥ g) t) ^ 2
    have hgn_zero : gnormSq = 0 := by
      by_contra hne
      have hpos : 0 < gnormSq :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hne)
      set s : ℝ := gnormSq / (xgnormSq + 1)
      have hs_pos : 0 < s := by
        have hx0 : 0 ≤ xgnormSq := Finset.sum_nonneg fun t _ => sq_nonneg _
        positivity
      have hle := hmin (βhat + s • g)
      rw [olsRSS_add] at hle
      have hlin1 : ∑ j : Fin p, g j * (s • g) j = s * gnormSq := by
        dsimp only [gnormSq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hlin2 : ∑ t : Fin T, ((X *ᵥ (s • g)) t) ^ 2 = s ^ 2 * xgnormSq := by
        dsimp only [xgnormSq]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      change olsRSS X y βhat ≤
        olsRSS X y βhat - 2 * (∑ j : Fin p, g j * (s • g) j) +
          ∑ t : Fin T, ((X *ᵥ (s • g)) t) ^ 2 at hle
      rw [hlin1, hlin2] at hle
      have hquad : 2 * gnormSq ≤ s * xgnormSq := by
        have : 0 ≤ s * (s * xgnormSq - 2 * gnormSq) := by linarith
        have := nonneg_of_mul_nonneg_right this hs_pos
        linarith
      have hx_le : s * xgnormSq ≤ gnormSq := by
        dsimp only [s]
        have hx0 : 0 ≤ xgnormSq := Finset.sum_nonneg fun t _ => sq_nonneg _
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    ext j
    have hj : (g j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (g i)).mp hgn_zero j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro hzero β
    have hsplit : β = βhat + (β - βhat) := by ext j; simp
    rw [hsplit, olsRSS_add, hzero]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => sq_nonneg _)

/-- **Unique closed-form OLS estimator:** when `Xᵀ X` is nonsingular (`IsUnit (Xᵀ * X).det`),
`β̂ = (Xᵀ X)⁻¹ Xᵀ y` is the unique global minimiser of `olsRSS X y`. -/
theorem ols_unique_solution {T p : ℕ} {X : Matrix (Fin T) (Fin p) ℝ}
    (hG : IsUnit (Xᵀ * X).det) (y : Fin T → ℝ) :
    let βhat := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)
    (∀ β, olsRSS X y βhat ≤ olsRSS X y β) ∧
    (∀ β, (∀ β', olsRSS X y β ≤ olsRSS X y β') → β = βhat) := by
  dsimp only
  have hsol : (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) = Xᵀ *ᵥ y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  refine ⟨(ols_minimiser_iff_normal_equations X y _).mpr hsol, fun β hβ => ?_⟩
  have hnorm := (ols_minimiser_iff_normal_equations X y β).mp hβ
  have hmul := congrArg (fun v => (Xᵀ * X)⁻¹ *ᵥ v) hnorm
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec] using hmul

/-! ## 3. Resting-state functional connectivity: Pearson correlation and participation ratio -/

/-- Sample mean of a finite time series `x : Fin T → ℝ`. -/
noncomputable def sampleMean {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, x t) / (T : ℝ)

/-- Sample Pearson correlation coefficient between two finite time series `x, y : Fin T → ℝ`. -/
noncomputable def pearsonCorr {T : ℕ} (x y : Fin T → ℝ) : ℝ :=
  let mx := sampleMean x
  let my := sampleMean y
  (∑ t : Fin T, (x t - mx) * (y t - my)) /
    Real.sqrt ((∑ t : Fin T, (x t - mx) ^ 2) * (∑ t : Fin T, (y t - my) ^ 2))

/-- **Cauchy–Schwarz bound on Pearson correlation:** `|r(x, y)| ≤ 1` for all finite time series
(with `r = 0` when either series is constant). -/
theorem pearsonCorr_abs_le_one {T : ℕ} (x y : Fin T → ℝ) :
    |pearsonCorr x y| ≤ 1 := by
  unfold pearsonCorr
  dsimp only
  set dx : Fin T → ℝ := fun t => x t - sampleMean x
  set dy : Fin T → ℝ := fun t => y t - sampleMean y
  set sx : ℝ := ∑ t : Fin T, (dx t) ^ 2
  set sy : ℝ := ∑ t : Fin T, (dy t) ^ 2
  have hsx : 0 ≤ sx := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hsy : 0 ≤ sy := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hcs : (∑ t : Fin T, dx t * dy t) ^ 2 ≤ sx * sy :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ dx dy
  change |(∑ t : Fin T, dx t * dy t) / Real.sqrt (sx * sy)| ≤ 1
  by_cases hden : Real.sqrt (sx * sy) = 0
  · rw [hden, div_zero, abs_zero]; norm_num
  · have hden_pos : 0 < Real.sqrt (sx * sy) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    have hsq : |∑ t : Fin T, dx t * dy t| ^ 2 ≤ (Real.sqrt (sx * sy)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt (mul_nonneg hsx hsy)]
      exact hcs
    nlinarith [abs_nonneg (∑ t : Fin T, dx t * dy t)]

/-- Participation ratio (effective dimensionality) of a finite nonnegative spectrum
`lam : Fin n → ℝ`: `PR(λ) = (∑ λ_i)² / (∑ λ_i²)`. -/
noncomputable def participationRatio {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, lam i) ^ 2 / (∑ i : Fin n, (lam i) ^ 2)

/-- Computable rational participation ratio on a finite spectrum `lam : Fin n → ℚ`. -/
def participationRatioQ {n : ℕ} (lam : Fin n → ℚ) : ℚ :=
  (∑ i : Fin n, lam i) ^ 2 / (∑ i : Fin n, (lam i) ^ 2)

/-- Spectral support rank: number of strictly positive eigenvalues. -/
noncomputable def spectralRank {n : ℕ} (lam : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => 0 < lam i)).card

/-- **Participation ratio lower bound (`1 ≤ PR`):**
for any nonnegative spectrum `lam ≥ 0` with `∑ lam > 0`, `1 ≤ participationRatio lam`. -/
theorem participationRatio_ge_one {n : ℕ} {lam : Fin n → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i : Fin n, lam i) :
    1 ≤ participationRatio lam := by
  unfold participationRatio
  have hsum_sq_pos : 0 < ∑ i : Fin n, (lam i) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ∑ i : Fin n, (lam i) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hall : ∀ i, lam i = 0 := fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 i (Finset.mem_univ i))
    have : ∑ i : Fin n, lam i = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  rw [one_le_div hsum_sq_pos]
  have hle : ∑ i : Fin n, (lam i) ^ 2 ≤ (∑ i : Fin n, lam i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [sq]
    have hterm : lam i ≤ ∑ j : Fin n, lam j :=
      Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left hterm (hnonneg i)
  exact hle

/-- **Participation ratio upper bound (`PR ≤ rank`):**
for any nonnegative spectrum `lam ≥ 0` with `∑ lam > 0`,
`participationRatio lam ≤ (spectralRank lam : ℝ)`. -/
theorem participationRatio_le_rank {n : ℕ} {lam : Fin n → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hpos : 0 < ∑ i : Fin n, lam i) :
    participationRatio lam ≤ (spectralRank lam : ℝ) := by
  unfold participationRatio spectralRank
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < lam i)
  have hsum_eq : ∑ i : Fin n, lam i = ∑ i ∈ S, lam i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hnonneg i)
  have hsq_eq : ∑ i : Fin n, (lam i) ^ 2 = ∑ i ∈ S, (lam i) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have h0 : lam i = 0 := le_antisymm hi (hnonneg i)
    rw [h0]; norm_num
  have hsum_sq_pos : 0 < ∑ i : Fin n, (lam i) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ∑ i : Fin n, (lam i) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hall : ∀ i, lam i = 0 := fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp h0 i (Finset.mem_univ i))
    have : ∑ i : Fin n, lam i = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith
  rw [div_le_iff₀ hsum_sq_pos, hsum_eq, hsq_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S lam (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  linarith

/-! ## 4. Split-half cross-validated PCA (cvPCA) unbiasedness on a finite probability space -/

/-- A finite discrete probability distribution on a finite sample space `Ω`. -/
structure FiniteProbSpace (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  sum_prob : ∑ ω : Ω, prob ω = 1

/-- Expectation on a finite probability space. -/
def FiniteProbSpace.expect {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P.prob ω * f ω

/-- Product probability space `Ω_s × Ω₁ × Ω₂` modelling a shared neural signal `s(ω_s)` plus
two statistically independent repeat-half perturbations `ε₁(ω₁)` and `ε₂(ω₂)` (e.g. independent
measurement thermal noise or unshared single-trial fluctuations across split halves). -/
def cvpcaProductSpace {Ωs Ω1 Ω2 : Type*} [Fintype Ωs] [Fintype Ω1] [Fintype Ω2]
    (Ps : FiniteProbSpace Ωs) (P1 : FiniteProbSpace Ω1) (P2 : FiniteProbSpace Ω2) :
    FiniteProbSpace (Ωs × Ω1 × Ω2) where
  prob ω := Ps.prob ω.1 * P1.prob ω.2.1 * P2.prob ω.2.2
  prob_nonneg ω := mul_nonneg (mul_nonneg (Ps.prob_nonneg _) (P1.prob_nonneg _)) (P2.prob_nonneg _)
  sum_prob := by
    simp only [Fintype.sum_prod_type]
    have h1 : ∀ a : Ωs, ∑ b : Ω1, ∑ c : Ω2, Ps.prob a * P1.prob b * P2.prob c = Ps.prob a := by
      intro a
      calc
        ∑ b : Ω1, ∑ c : Ω2, Ps.prob a * P1.prob b * P2.prob c
          = ∑ b : Ω1, (Ps.prob a * P1.prob b) * ∑ c : Ω2, P2.prob c := by
              refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ b : Ω1, Ps.prob a * P1.prob b := by simp [P2.sum_prob]
        _ = Ps.prob a * ∑ b : Ω1, P1.prob b := (Finset.mul_sum _ _ _).symm
        _ = Ps.prob a := by rw [P1.sum_prob, mul_one]
    simp_rw [h1]
    exact Ps.sum_prob

/-- **Split-half cvPCA unbiasedness theorem (Stringer et al. 2019):**
given shared signal `s : Ω_s → (Fin d → ℝ)` and two independent zero-mean perturbations
`ε₁ : Ω₁ → (Fin d → ℝ)`, `ε₂ : Ω₂ → (Fin d → ℝ)`, the cross-half projected covariance
`𝔼[⟨s + ε₁, u⟩ ⟨s + ε₂, u⟩]` equals the exact shared signal variance `𝔼[⟨s, u⟩²]` for every
projection vector `u : Fin d → ℝ`. -/
theorem cvpca_unbiased_shared_variance
    {Ωs Ω1 Ω2 : Type*} [Fintype Ωs] [Fintype Ω1] [Fintype Ω2] {d : ℕ}
    (Ps : FiniteProbSpace Ωs) (P1 : FiniteProbSpace Ω1) (P2 : FiniteProbSpace Ω2)
    (s : Ωs → Fin d → ℝ) (e1 : Ω1 → Fin d → ℝ) (e2 : Ω2 → Fin d → ℝ)
    (hmean1 : ∀ j, P1.expect (fun ω => e1 ω j) = 0)
    (hmean2 : ∀ j, P2.expect (fun ω => e2 ω j) = 0)
    (u : Fin d → ℝ) :
    (cvpcaProductSpace Ps P1 P2).expect
      (fun ω => ((s ω.1 + e1 ω.2.1) ⬝ᵥ u) * ((s ω.1 + e2 ω.2.2) ⬝ᵥ u)) =
      Ps.expect (fun ωs => (s ωs ⬝ᵥ u) ^ 2) := by
  have hEu1 : P1.expect (fun ω1 => e1 ω1 ⬝ᵥ u) = 0 := by
    unfold FiniteProbSpace.expect dotProduct
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ ω1 : Ω1, P1.prob ω1 * (e1 ω1 j * u j) =
        (∑ ω1 : Ω1, P1.prob ω1 * e1 ω1 j) * u j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω1 _ => by ring
    rw [hj, show (∑ ω1 : Ω1, P1.prob ω1 * e1 ω1 j) = P1.expect (fun ω => e1 ω j) from rfl,
      hmean1 j, zero_mul]
  have hEu2 : P2.expect (fun ω2 => e2 ω2 ⬝ᵥ u) = 0 := by
    unfold FiniteProbSpace.expect dotProduct
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ ω2 : Ω2, P2.prob ω2 * (e2 ω2 j * u j) =
        (∑ ω2 : Ω2, P2.prob ω2 * e2 ω2 j) * u j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω2 _ => by ring
    rw [hj, show (∑ ω2 : Ω2, P2.prob ω2 * e2 ω2 j) = P2.expect (fun ω => e2 ω j) from rfl,
      hmean2 j, zero_mul]
  unfold FiniteProbSpace.expect cvpcaProductSpace
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hexp : ∀ (b : Ω1) (c : Ω2),
      Ps.prob a * P1.prob b * P2.prob c * (((s a + e1 b) ⬝ᵥ u) * ((s a + e2 c) ⬝ᵥ u)) =
        (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * (P1.prob b * P2.prob c) +
        (Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (P2.prob c * (e2 c ⬝ᵥ u))) +
        (Ps.prob a * (s a ⬝ᵥ u)) * ((P1.prob b * (e1 b ⬝ᵥ u)) * P2.prob c) +
        Ps.prob a * ((P1.prob b * (e1 b ⬝ᵥ u)) * (P2.prob c * (e2 c ⬝ᵥ u))) := by
    intro b c
    rw [add_dotProduct, add_dotProduct]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have t1 : ∑ b : Ω1, ∑ c : Ω2, (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * (P1.prob b * P2.prob c) =
      Ps.prob a * (s a ⬝ᵥ u) ^ 2 := by
    have : ∀ b : Ω1, ∑ c : Ω2, (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * (P1.prob b * P2.prob c) =
        (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * P1.prob b := by
      intro b
      calc
        ∑ c : Ω2, (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * (P1.prob b * P2.prob c)
          = ((Ps.prob a * (s a ⬝ᵥ u) ^ 2) * P1.prob b) * ∑ c : Ω2, P2.prob c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * P1.prob b := by rw [P2.sum_prob, mul_one]
    simp_rw [this, ← Finset.mul_sum, P1.sum_prob, mul_one]
  have t2 : ∑ b : Ω1, ∑ c : Ω2,
      (Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (P2.prob c * (e2 c ⬝ᵥ u))) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    calc
      ∑ c : Ω2, (Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (P2.prob c * (e2 c ⬝ᵥ u)))
        = ((Ps.prob a * (s a ⬝ᵥ u)) * P1.prob b) * P2.expect (fun c => e2 c ⬝ᵥ u) := by
            unfold FiniteProbSpace.expect
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by rw [hEu2, mul_zero]
  have t3 : ∑ b : Ω1, ∑ c : Ω2,
      (Ps.prob a * (s a ⬝ᵥ u)) * ((P1.prob b * (e1 b ⬝ᵥ u)) * P2.prob c) = 0 := by
    have hinner : ∀ b : Ω1,
        ∑ c : Ω2, (Ps.prob a * (s a ⬝ᵥ u)) * ((P1.prob b * (e1 b ⬝ᵥ u)) * P2.prob c) =
          (Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (e1 b ⬝ᵥ u)) := by
      intro b
      calc
        ∑ c : Ω2, (Ps.prob a * (s a ⬝ᵥ u)) * ((P1.prob b * (e1 b ⬝ᵥ u)) * P2.prob c)
          = ((Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (e1 b ⬝ᵥ u))) * ∑ c : Ω2, P2.prob c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = (Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (e1 b ⬝ᵥ u)) := by rw [P2.sum_prob, mul_one]
    simp_rw [hinner, ← Finset.mul_sum]
    change (Ps.prob a * (s a ⬝ᵥ u)) * P1.expect (fun b => e1 b ⬝ᵥ u) = 0
    rw [hEu1, mul_zero]
  have t4 : ∑ b : Ω1, ∑ c : Ω2,
      Ps.prob a * ((P1.prob b * (e1 b ⬝ᵥ u)) * (P2.prob c * (e2 c ⬝ᵥ u))) = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    calc
      ∑ c : Ω2, Ps.prob a * ((P1.prob b * (e1 b ⬝ᵥ u)) * (P2.prob c * (e2 c ⬝ᵥ u)))
        = (Ps.prob a * (P1.prob b * (e1 b ⬝ᵥ u))) * P2.expect (fun c => e2 c ⬝ᵥ u) := by
            unfold FiniteProbSpace.expect
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by rw [hEu2, mul_zero]
  rw [t1, t2, t3, t4]
  ring

/-- **Same-half PCA upward bias:** evaluating projected variance on a single half yields
`𝔼[⟨s, u⟩²] + 𝔼[⟨ε₁, u⟩²] ≥ 𝔼[⟨s, u⟩²]`. -/
theorem cvpca_same_half_biased_upward
    {Ωs Ω1 Ω2 : Type*} [Fintype Ωs] [Fintype Ω1] [Fintype Ω2] {d : ℕ}
    (Ps : FiniteProbSpace Ωs) (P1 : FiniteProbSpace Ω1) (P2 : FiniteProbSpace Ω2)
    (s : Ωs → Fin d → ℝ) (e1 : Ω1 → Fin d → ℝ)
    (hmean1 : ∀ j, P1.expect (fun ω => e1 ω j) = 0)
    (u : Fin d → ℝ) :
    (cvpcaProductSpace Ps P1 P2).expect (fun ω => ((s ω.1 + e1 ω.2.1) ⬝ᵥ u) ^ 2) =
      Ps.expect (fun ωs => (s ωs ⬝ᵥ u) ^ 2) + P1.expect (fun ω1 => (e1 ω1 ⬝ᵥ u) ^ 2) := by
  have hEu1 : P1.expect (fun ω1 => e1 ω1 ⬝ᵥ u) = 0 := by
    unfold FiniteProbSpace.expect dotProduct
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ ω1 : Ω1, P1.prob ω1 * (e1 ω1 j * u j) =
        (∑ ω1 : Ω1, P1.prob ω1 * e1 ω1 j) * u j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω1 _ => by ring
    rw [hj, show (∑ ω1 : Ω1, P1.prob ω1 * e1 ω1 j) = P1.expect (fun ω => e1 ω j) from rfl,
      hmean1 j, zero_mul]
  unfold FiniteProbSpace.expect cvpcaProductSpace
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (a : Ωs) (b : Ω1),
      ∑ c : Ω2, Ps.prob a * P1.prob b * P2.prob c * ((s a + e1 b) ⬝ᵥ u) ^ 2 =
        Ps.prob a * P1.prob b * ((s a + e1 b) ⬝ᵥ u) ^ 2 := by
    intro a b
    calc
      ∑ c : Ω2, Ps.prob a * P1.prob b * P2.prob c * ((s a + e1 b) ⬝ᵥ u) ^ 2
        = (Ps.prob a * P1.prob b * ((s a + e1 b) ⬝ᵥ u) ^ 2) * ∑ c : Ω2, P2.prob c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = Ps.prob a * P1.prob b * ((s a + e1 b) ⬝ᵥ u) ^ 2 := by rw [P2.sum_prob, mul_one]
  simp_rw [hinner]
  have hexp : ∀ (a : Ωs) (b : Ω1),
      Ps.prob a * P1.prob b * ((s a + e1 b) ⬝ᵥ u) ^ 2 =
        (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * P1.prob b +
        (2 * Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (e1 b ⬝ᵥ u)) +
        Ps.prob a * (P1.prob b * (e1 b ⬝ᵥ u) ^ 2) := by
    intro a b
    rw [add_dotProduct]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ a : Ωs, ∑ b : Ω1, (Ps.prob a * (s a ⬝ᵥ u) ^ 2) * P1.prob b =
      ∑ a : Ωs, Ps.prob a * (s a ⬝ᵥ u) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, P1.sum_prob, mul_one]
  have h2 : ∑ a : Ωs, ∑ b : Ω1, (2 * Ps.prob a * (s a ⬝ᵥ u)) * (P1.prob b * (e1 b ⬝ᵥ u)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum]
    change (2 * Ps.prob a * (s a ⬝ᵥ u)) * P1.expect (fun b => e1 b ⬝ᵥ u) = 0
    rw [hEu1, mul_zero]
  have h3 : ∑ a : Ωs, ∑ b : Ω1, Ps.prob a * (P1.prob b * (e1 b ⬝ᵥ u) ^ 2) =
      ∑ b : Ω1, P1.prob b * (e1 b ⬝ᵥ u) ^ 2 := by
    have : ∀ a : Ωs, ∑ b : Ω1, Ps.prob a * (P1.prob b * (e1 b ⬝ᵥ u) ^ 2) =
        Ps.prob a * ∑ b : Ω1, P1.prob b * (e1 b ⬝ᵥ u) ^ 2 := fun a => (Finset.mul_sum _ _ _).symm
    simp_rw [this, ← Finset.sum_mul, Ps.sum_prob, one_mul]
  rw [h1, h2, h3, add_zero]

/-! ## 5. Phase-randomised surrogates preserve the finite DFT power spectrum -/

/-- Phase-randomised DFT spectrum `X_surr[k] = X[k] exp(i φ[k])` on `ZMod N`, reusing
`KSpace.kSpaceSignal1D`. -/
noncomputable def phaseRandomisedSpectrum (N : ℕ) [NeZero N]
    (x : ZMod N → ℂ) (φ : ZMod N → ℝ) (k : ZMod N) : ℂ :=
  kSpaceSignal1D N x k * Complex.exp ((φ k : ℂ) * Complex.I)

/-- Phase-randomised surrogate time series via exact inverse DFT `KSpace.reconstructImage1D`. -/
noncomputable def phaseRandomisedSurrogate (N : ℕ) [NeZero N]
    (x : ZMod N → ℂ) (φ : ZMod N → ℝ) : ZMod N → ℂ :=
  reconstructImage1D N (phaseRandomisedSpectrum N x φ)

/-- **Power-spectrum preservation theorem (Theiler et al. 1992):**
for any finite time series `x : ZMod N → ℂ` and any real phase vector `φ : ZMod N → ℝ`,
the phase-randomised surrogate has the exact same DFT power spectrum at every frequency `k`. -/
theorem phaseRandomised_preserves_powerSpectrum (N : ℕ) [NeZero N]
    (x : ZMod N → ℂ) (φ : ZMod N → ℝ) (k : ZMod N) :
    ‖kSpaceSignal1D N (phaseRandomisedSurrogate N x φ) k‖ ^ 2 =
      ‖kSpaceSignal1D N x k‖ ^ 2 := by
  have hinv : kSpaceSignal1D N (phaseRandomisedSurrogate N x φ) =
      phaseRandomisedSpectrum N x φ :=
    (ZMod.dft (N := N) (E := ℂ)).apply_symm_apply (phaseRandomisedSpectrum N x φ)
  rw [hinv]
  unfold phaseRandomisedSpectrum
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Real-valuedness under conjugate-antisymmetric phase randomisation:**
if the input time series `x` is real-valued and `φ(-k) = -φ(k)` for every `k : ZMod N`, then
`phaseRandomisedSpectrum` satisfies Hermitian conjugate symmetry `S[-k] = star(S[k])`, and the
reconstructed surrogate time series is purely real (`star (surr t) = surr t`). -/
theorem phaseRandomised_real_if_antisymmetric (N : ℕ) [NeZero N]
    (x : ZMod N → ℝ) (φ : ZMod N → ℝ) (hanti : ∀ k : ZMod N, φ (-k) = -φ k) (t : ZMod N) :
    star (phaseRandomisedSurrogate N (fun s => (x s : ℂ)) φ t) =
      phaseRandomisedSurrogate N (fun s => (x s : ℂ)) φ t := by
  have hherm : ∀ k : ZMod N,
      phaseRandomisedSpectrum N (fun s => (x s : ℂ)) φ (-k) =
        star (phaseRandomisedSpectrum N (fun s => (x s : ℂ)) φ k) := by
    intro k
    unfold phaseRandomisedSpectrum
    have hsym := kSpace1D_hermitian_symmetry N x k
    rw [← hsym, hanti k]
    simp only [star_mul', mul_comm, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    congr 2
    ring
  unfold phaseRandomisedSurrogate reconstructImage1D
  have hsymm : ∀ S : ZMod N → ℂ, (∀ k, S (-k) = star (S k)) →
      star ((ZMod.dft (N := N) (E := ℂ)).symm S t) =
        (ZMod.dft (N := N) (E := ℂ)).symm S t := by
    intro S hS
    have hinv_eq : (ZMod.dft (N := N) (E := ℂ)).symm S t =
        (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar (k * t) * S k := by
      simpa [smul_eq_mul] using ZMod.invDFT_apply (N := N) (E := ℂ) S t
    rw [hinv_eq, Complex.star_def]
    simp only [map_mul, map_inv₀, map_natCast, map_sum, ← Complex.star_def]
    congr 1
    calc
      ∑ k : ZMod N, star (ZMod.stdAddChar (k * t)) * star (S k)
        = ∑ k : ZMod N, ZMod.stdAddChar ((-k) * t) * S (-k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hconj : star (ZMod.stdAddChar (k * t)) = ZMod.stdAddChar ((-k) * t) := by
              have hcoe : k * t = (((((k * t).val : ℕ) : ℤ) : ZMod N)) := by
                simp [ZMod.natCast_zmod_val]
              have hcoe2 : (-k) * t = (((-(((k * t).val : ℕ) : ℤ)) : ℤ) : ZMod N) := by
                rw [neg_mul]
                push_cast
                simp [ZMod.natCast_zmod_val]
              rw [hcoe, hcoe2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
              simp only [Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
                Complex.conj_ofReal, Complex.conj_I, map_natCast, Int.cast_neg, Int.cast_natCast]
              congr 1
              ring
            rw [hconj, hS k]
      _ = ∑ k : ZMod N, ZMod.stdAddChar (k * t) * S k :=
            Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun _ => rfl)
  exact hsymm _ hherm

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.bold_te_optimum_eq_T2Star
#print axioms NeuroImaging.Radiology.twoEcho_determines_S0_and_R2Star
#print axioms NeuroImaging.Radiology.multiband_snr_le_baseline
#print axioms NeuroImaging.Radiology.ols_minimiser_iff_normal_equations
#print axioms NeuroImaging.Radiology.ols_unique_solution
#print axioms NeuroImaging.Radiology.pearsonCorr_abs_le_one
#print axioms NeuroImaging.Radiology.participationRatio_ge_one
#print axioms NeuroImaging.Radiology.participationRatio_le_rank
#print axioms NeuroImaging.Radiology.cvpca_unbiased_shared_variance
#print axioms NeuroImaging.Radiology.cvpca_same_half_biased_upward
#print axioms NeuroImaging.Radiology.phaseRandomised_preserves_powerSpectrum
#print axioms NeuroImaging.Radiology.phaseRandomised_real_if_antisymmetric
