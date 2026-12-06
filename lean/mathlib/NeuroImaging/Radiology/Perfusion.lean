import NeuroImaging.Ontology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Cerebral Perfusion MRI: DSC Indicator Dilution, Truncated SVD Deconvolution, and ASL

Formalisation of Dynamic Susceptibility Contrast (DSC) and Arterial Spin Labelling (ASL)
perfusion MRI:
* **Indicator dilution and Central Volume Theorem (`MTT = CBV / CBF`):**
  exact discrete finite-support convolution proof of mass balance (`discrete_central_volume_theorem`),
  continuum integral hypothesis (`IndicatorDilutionContinuum`, `continuum_central_volume_theorem`),
  and computable rational `mttQ`.
* **Ill-posed deconvolution and truncated SVD (tSVD):**
  * Non-uniqueness on a finite singular convolution operator (`dsc_deconvolution_nonunique`).
  * Arbitrary amplification of receiver thermal-noise perturbations on a finite ill-conditioned
    operator `diag(1, ε)` as `ε → 0` (`ill_conditioned_amplification`).
  * Exact regularisation bound of truncated SVD (`tsvd_pinv_bound`): zeroing singular values
    below threshold `τ > 0` caps perturbation amplification by `1 / τ` while preserving exact
    recovery on the kept singular subspace (`tsvd_recovers_kept_modes`).
* **Arterial Spin Labelling (ASL):**
  * Buxton et al. (1998) general kinetic model (`BuxtonASLModel`).
  * Alsop et al. (2015) ISMRM/EU ASL White Paper single-compartment pCASL integral model and exact
    algebraic proof of the consensus CBF quantification formula
    (`pcasl_bolus_integral`, `alsop2015_pcasl_cbf_formula`, computable `aslCbfQ`).

## Whole–record ontology reading

* Tissue perfusion dynamics (capillary transit-time distribution `R(t)` and labelled arterial
  bolus transport) form the upstream vascular whole.
* A DSC tissue concentration curve or ASL difference image is a smoothed finite record
  (`NeuroImaging.Ontology.ImageRegistration`). Deconvolution is non-unique or ill-conditioned
  because high-frequency modes of the upstream transit whole are attenuated below the receiver
  thermal-noise floor (`dsc_convolution_not_injective`); truncated SVD explicitly projects out
  those attenuated modes to stabilise the finite perfusion map record.

## Standard references

* L. Østergaard, R. M. Weisskoff, D. A. Chesler, C. Gyldensted, and B. R. Rosen,
  *High resolution measurement of cerebral blood flow using intravascular tracer bolus passages.
  Part I: Mathematical approach and statistical analysis*,
  Magn. Reson. Med. 36(5), 715–725 (1996), DOI `10.1002/mrm.1910360510`.
* R. B. Buxton, L. R. Frank, E. C. Wong, B. Siewert, S. Warach, and R. R. Edelman,
  *A general kinetic model for quantitative perfusion imaging with arterial spin labeling*,
  Magn. Reson. Med. 40(3), 383–396 (1998), DOI `10.1002/mrm.1910400308`.
* D. C. Alsop, J. A. Detre, X. Golay, M. Günther, J. Hendrikse, L. Hernandez-Garcia, H. Lu,
  B. J. MacIntosh, L. M. Parkes, M. Smits, M. J. P. van Osch, D. J. J. Wang, E. C. Wong, and
  G. Zaharchuk, *Recommended implementation of arterial spin-labeled perfusion MRI for clinical
  applications: A consensus of the ISMRM perfusion study group and the European consortium for
  ASL in dementia*, Magn. Reson. Med. 73(1), 102–116 (2015), DOI `10.1002/mrm.25197`.
* R. B. Buxton, *Introduction to Functional Magnetic Resonance Imaging: Principles and
  Techniques*, 2nd ed., Cambridge University Press (2009), ISBN `978-0-521-89995-6`.
-/

namespace NeuroImaging.Radiology

open MeasureTheory Matrix
open scoped BigOperators
open NeuroImaging.Ontology

/-! ## 1. DSC indicator dilution and the Central Volume Theorem (`MTT = CBV / CBF`) -/

/-- Exact discrete causal convolution of a finite-support arterial input function `aif : Fin M → ℝ`
with a finite-support tissue residue function `res : Fin K → ℝ`, scaled by `cbf * dt`:
`C_t[t] = cbf * dt * ∑_{i + j = t} aif[i] * res[j]` for `t ∈ Fin (M + K)`. -/
def dscDiscreteTissue {M K : ℕ} (cbf dt : ℝ) (aif : Fin M → ℝ) (res : Fin K → ℝ)
    (t : Fin (M + K)) : ℝ :=
  cbf * dt * ∑ i : Fin M, ∑ j : Fin K, if i.val + j.val = t.val then aif i * res j else 0

/-- Discrete area under the tissue concentration curve `∑_t C_t[t] dt`. -/
def dscDiscreteTotalTissue {M K : ℕ} (cbf dt : ℝ) (aif : Fin M → ℝ) (res : Fin K → ℝ) : ℝ :=
  (∑ t : Fin (M + K), dscDiscreteTissue cbf dt aif res t) * dt

/-- Discrete mean transit time `MTT = (∑_j R[j]) · dt` (with `R[0] = 1`). -/
def dscDiscreteMTT {K : ℕ} (dt : ℝ) (res : Fin K → ℝ) : ℝ :=
  (∑ j : Fin K, res j) * dt

/-- Discrete cerebral blood volume from indicator-dilution ratio `CBV = (∫ C_t) / (∫ AIF)`. -/
noncomputable def dscDiscreteCBV {M K : ℕ} (cbf dt : ℝ) (aif : Fin M → ℝ) (res : Fin K → ℝ) : ℝ :=
  dscDiscreteTotalTissue cbf dt aif res / ((∑ i : Fin M, aif i) * dt)

/-- Exact discrete Fubini mass-balance identity:
`∑_t C_t[t] = cbf * dt * (∑_i aif[i]) * (∑_j res[j])`. -/
theorem dscDiscreteTissue_sum {M K : ℕ} (cbf dt : ℝ) (aif : Fin M → ℝ) (res : Fin K → ℝ) :
    ∑ t : Fin (M + K), dscDiscreteTissue cbf dt aif res t =
      cbf * dt * (∑ i : Fin M, aif i) * (∑ j : Fin K, res j) := by
  unfold dscDiscreteTissue
  rw [← Finset.mul_sum]
  have hswap :
      (∑ t : Fin (M + K), ∑ i : Fin M, ∑ j : Fin K,
          if i.val + j.val = t.val then aif i * res j else 0) =
        ∑ i : Fin M, ∑ j : Fin K, aif i * res j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : i.val + j.val < M + K := Nat.add_lt_add i.isLt j.isLt
    let t0 : Fin (M + K) := ⟨i.val + j.val, hlt⟩
    have hiff : ∀ t : Fin (M + K), (i.val + j.val = t.val) ↔ t = t0 := by
      intro t
      constructor
      · intro h; ext; exact h.symm
      · intro h; rw [h]
    simp_rw [hiff]
    simp
  rw [hswap]
  have hprod : (∑ i : Fin M, ∑ j : Fin K, aif i * res j) =
      (∑ i : Fin M, aif i) * (∑ j : Fin K, res j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hprod]
  ring

/-- **Central Volume Theorem (exact discrete mass balance):**
for `cbf > 0`, `dt > 0`, and positive arterial input integral `∑ aif > 0`,
`MTT = CBV / CBF`. -/
theorem discrete_central_volume_theorem {M K : ℕ} {cbf dt : ℝ} {aif : Fin M → ℝ}
    {res : Fin K → ℝ} (hcbf : cbf ≠ 0) (hdt : dt ≠ 0) (haif : ∑ i : Fin M, aif i ≠ 0) :
    dscDiscreteMTT dt res = dscDiscreteCBV cbf dt aif res / cbf := by
  unfold dscDiscreteMTT dscDiscreteCBV dscDiscreteTotalTissue
  rw [dscDiscreteTissue_sum]
  field_simp [hcbf, hdt, haif]

/-- Continuum indicator-dilution mass-balance hypothesis (Østergaard et al. 1996; Buxton 2009):
`∫ C_t = CBF · (∫ AIF) · (∫ R)` with `MTT = ∫ R` and `CBV = (∫ C_t) / (∫ AIF)`. -/
structure IndicatorDilutionContinuum where
  cbf : ℝ
  cbv : ℝ
  mtt : ℝ
  aifIntegral : ℝ
  tissueIntegral : ℝ
  cbf_pos : 0 < cbf
  aifIntegral_pos : 0 < aifIntegral
  mass_balance : tissueIntegral = cbf * aifIntegral * mtt
  cbv_def : cbv = tissueIntegral / aifIntegral

/-- **Central Volume Theorem (continuum form):** `MTT = CBV / CBF`. -/
theorem continuum_central_volume_theorem (h : IndicatorDilutionContinuum) :
    h.mtt = h.cbv / h.cbf := by
  rw [h.cbv_def, h.mass_balance]
  field_simp [h.cbf_pos.ne', h.aifIntegral_pos.ne']

/-- Computable rational Central Volume Theorem `MTT = CBV / CBF`. -/
def mttQ (cbv cbf : ℚ) : ℚ := cbv / cbf

/-! ## 2. Ill-posed deconvolution and truncated SVD regularisation -/

/-- Explicit singular `2 × 2` discrete convolution/averaging matrix `[[1, 1], [1, 1]]`. -/
def singularAifMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

/-- **Non-uniqueness of finite deconvolution:** the alternating residue perturbation `![1, -1]`
lies in the kernel of `singularAifMat`, so adding any multiple `c` leaves the measured tissue
curve unchanged. -/
theorem dsc_deconvolution_nonunique (r : Fin 2 → ℝ) (c : ℝ) :
    singularAifMat *ᵥ (fun i => r i + c * (![1, -1] : Fin 2 → ℝ) i) =
      singularAifMat *ᵥ r := by
  ext i
  fin_cases i <;> simp [singularAifMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **Instability of unregularised deconvolution:** for the ill-conditioned `2 × 2` operator
`diag(1, ε)` (`0 < ε`), inverting a receiver thermal-noise perturbation `δy = ![0, δ]` amplifies
its squared Euclidean norm by `1 / ε²`, exceeding any prescribed bound `M` for small `ε`. -/
theorem ill_conditioned_amplification {δ : ℝ} (hδ : δ ≠ 0) (M : ℝ) :
    ∃ ε > 0,
      let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ε]
      let Ainv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, ε⁻¹]
      let δy : Fin 2 → ℝ := ![0, δ]
      (A * Ainv = 1) ∧
      M * (∑ i : Fin 2, (δy i) ^ 2) < ∑ i : Fin 2, ((Ainv *ᵥ δy) i) ^ 2 := by
  set ε : ℝ := 1 / (max M 0 + 1)
  have hε_pos : 0 < ε := by positivity
  have hinv_gt : max M 0 + 1 ≤ ε⁻¹ := by
    dsimp only [ε]
    rw [one_div, inv_inv]
  have hM_lt : M < ε⁻¹ ^ 2 := by
    have h1 : 1 ≤ max M 0 + 1 := by linarith [le_max_right M 0]
    have h2 : M < max M 0 + 1 := by linarith [le_max_left M 0]
    nlinarith
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hε_pos.ne']
  · simp only [Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
    have : (ε⁻¹ * δ) ^ 2 = ε⁻¹ ^ 2 * δ ^ 2 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hM_lt hδ2

/-- Truncated SVD diagonal pseudoinverse entries: invert singular values `σ_i ≥ τ` and zero
singular values below threshold `τ > 0`. -/
noncomputable def tsvdInv {n : ℕ} (σ : Fin n → ℝ) (τ : ℝ) (i : Fin n) : ℝ :=
  if τ ≤ σ i then (σ i)⁻¹ else 0

/-- Computable rational truncated SVD pseudoinverse filter. -/
def tsvdInvQ (σ τ : ℚ) : ℚ :=
  if τ ≤ σ then σ⁻¹ else 0

/-- **Truncated SVD noise-amplification bound:** for threshold `τ > 0`, applying the truncated
SVD pseudoinverse to any measurement thermal-noise vector `δy` amplifies its squared Euclidean
norm by at most `1 / τ²`. -/
theorem tsvd_pinv_bound {n : ℕ} (σ : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) (δy : Fin n → ℝ) :
    ∑ i : Fin n, (tsvdInv σ τ i * δy i) ^ 2 ≤
      τ⁻¹ ^ 2 * ∑ i : Fin n, (δy i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold tsvdInv
  split_ifs with h
  · have hσ : 0 < σ i := lt_of_lt_of_le hτ h
    have hinv_le : (σ i)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ h
    have hinv_nonneg : 0 ≤ (σ i)⁻¹ := inv_nonneg.mpr hσ.le
    have hsq : (σ i)⁻¹ ^ 2 ≤ τ⁻¹ ^ 2 := by nlinarith
    have hrew : ((σ i)⁻¹ * δy i) ^ 2 = (σ i)⁻¹ ^ 2 * (δy i) ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Truncated SVD exact recovery on kept modes:** on every singular mode with `σ_i ≥ τ > 0`,
`tsvdInv` inverts `σ_i` identically, while modes with `σ_i < τ` are projected to zero. -/
theorem tsvd_recovers_kept_modes {n : ℕ} (σ : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : Fin n → ℝ) (i : Fin n) :
    tsvdInv σ τ i * (σ i * x i) = if τ ≤ σ i then x i else 0 := by
  unfold tsvdInv
  split_ifs with h
  · have hσ : σ i ≠ 0 := (lt_of_lt_of_le hτ h).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
  · simp

/-! ## 3. Arterial Spin Labelling (ASL): Buxton GKM and Alsop et al. (2015) pCASL formula -/

/-- Buxton et al. (1998) general kinetic model hypothesis for arterial spin labelling:
`ΔM(t) = 2 α M_{0b} f ∫₀ᵗ c(τ) r(t - τ) m(t - τ) dτ`. -/
structure BuxtonASLModel where
  /-- Labelling efficiency `α ∈ (0, 1]`. -/
  α : ℝ
  /-- Equilibrium arterial blood magnetisation `M_{0b} = SI_PD / λ`. -/
  M0b : ℝ
  /-- Perfusion `f` (`mL / g / s`). -/
  f : ℝ
  /-- Arterial delivery function `c(t)`, residue function `r(t)`, longitudinal relaxation `m(t)`. -/
  c : ℝ → ℝ
  r : ℝ → ℝ
  m : ℝ → ℝ
  /-- Measured difference magnetisation `ΔM(t) = SI_control(t) - SI_label(t)`. -/
  deltaM : ℝ → ℝ
  gkm_eq : ∀ t : ℝ,
    deltaM t = 2 * α * M0b * f * ∫ τ in (0 : ℝ)..t, c τ * r (t - τ) * m (t - τ)

/-- Exact single-compartment pCASL bolus relaxation integral over post-labelling delay `PLD` and
labelling duration `τ` with arterial blood longitudinal relaxation time `T₁b > 0`:
`∫_{PLD}^{PLD + τ} exp(-s / T₁b) ds = T₁b exp(-PLD / T₁b) (1 - exp(-τ / T₁b))`. -/
theorem pcasl_bolus_integral {T1b : ℝ} (hT1b : 0 < T1b) (PLD τ : ℝ) :
    ∫ s in PLD..(PLD + τ), Real.exp (-s / T1b) =
      T1b * Real.exp (-PLD / T1b) * (1 - Real.exp (-τ / T1b)) := by
  let F : ℝ → ℝ := fun s => -T1b * Real.exp (-s / T1b)
  have hderiv : ∀ s ∈ Set.uIcc PLD (PLD + τ), HasDerivAt F (Real.exp (-s / T1b)) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ => -u / T1b) (-1 / T1b) s := by
      have h0 : HasDerivAt (fun u : ℝ => (-1 / T1b) * u) ((-1 / T1b) * 1) s :=
        (hasDerivAt_id s).const_mul (-1 / T1b)
      refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by ring) |>.congr_deriv
        (by ring)
    refine (hlin.exp.const_mul (-T1b)).congr_deriv ?_
    field_simp [hT1b.ne']
  have hint : IntervalIntegrable (fun s => Real.exp (-s / T1b)) volume PLD (PLD + τ) :=
    (Continuous.intervalIntegrable (by fun_prop) PLD (PLD + τ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hsplit : Real.exp (-(PLD + τ) / T1b) = Real.exp (-PLD / T1b) * Real.exp (-τ / T1b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  ring

/-- Single-compartment pCASL control–label signal difference model (Alsop et al. 2015, assuming
bolus arrival time `ATT ≤ PLD` and blood–brain partition coefficient `lam`):
`ΔSI = 2 α (SI_PD / lam) f ∫_{PLD}^{PLD + τ} exp(-s / T₁b) ds`, where `f = CBF / 6000`
converts `mL / 100 g / min` into `mL / g / s`. -/
noncomputable def pcaslSignalDiff (cbf lam α T1b SI_PD PLD τ : ℝ) : ℝ :=
  2 * α * (SI_PD / lam) * (cbf / 6000) * ∫ s in PLD..(PLD + τ), Real.exp (-s / T1b)

/-- Alsop et al. (2015) ISMRM/EU ASL White Paper Eq. 1 single-compartment pCASL quantification
formula (in `mL / 100 g / min`):
`CBF = (6000 lam ΔSI exp(PLD / T₁b)) / (2 α T₁b SI_PD (1 - exp(-τ / T₁b)))`. -/
noncomputable def alsop2015PCASLCBF (lam deltaSI α T1b SI_PD PLD τ : ℝ) : ℝ :=
  (6000 * lam * deltaSI * Real.exp (PLD / T1b)) /
    (2 * α * T1b * SI_PD * (1 - Real.exp (-τ / T1b)))

/-- Computable rational Alsop et al. (2015) pCASL CBF formula given
`E_PLD_pos = exp(PLD / T₁b)` and `E_tau = exp(-τ / T₁b)`. -/
def alsop2015PCASLCBFQ (lam deltaSI α T1b SI_PD E_PLD_pos E_tau : ℚ) : ℚ :=
  (6000 * lam * deltaSI * E_PLD_pos) / (2 * α * T1b * SI_PD * (1 - E_tau))

/-- **Alsop et al. (2015) pCASL quantification theorem:**
for positive parameters `lam, α, T₁b, SI_PD, τ > 0`, solving the single-compartment pCASL integral
signal model `ΔSI = pcaslSignalDiff CBF ...` yields identically `alsop2015PCASLCBF`. -/
theorem alsop2015_pcasl_cbf_formula {cbf lam α T1b SI_PD PLD τ : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hT1b : 0 < T1b) (hSI : 0 < SI_PD) (hτ : 0 < τ) :
    alsop2015PCASLCBF lam (pcaslSignalDiff cbf lam α T1b SI_PD PLD τ) α T1b SI_PD PLD τ = cbf := by
  unfold alsop2015PCASLCBF pcaslSignalDiff
  rw [pcasl_bolus_integral hT1b PLD τ]
  have h1m : 1 - Real.exp (-τ / T1b) ≠ 0 := by
    have hlt : Real.exp (-τ / T1b) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) hT1b
    linarith
  have hcancel : Real.exp (-PLD / T1b) * Real.exp (PLD / T1b) = 1 := by
    rw [← Real.exp_add]
    have : -PLD / T1b + PLD / T1b = 0 := by ring
    rw [this, Real.exp_zero]
  have hnum :
      6000 * lam * (2 * α * (SI_PD / lam) * (cbf / 6000) *
          (T1b * Real.exp (-PLD / T1b) * (1 - Real.exp (-τ / T1b)))) * Real.exp (PLD / T1b) =
        cbf * (2 * α * T1b * SI_PD * (1 - Real.exp (-τ / T1b))) *
          (Real.exp (-PLD / T1b) * Real.exp (PLD / T1b)) := by
    field_simp [hlam.ne']
  rw [hnum, hcancel, mul_one]
  have hden : 2 * α * T1b * SI_PD * (1 - Real.exp (-τ / T1b)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') hT1b.ne') hSI.ne') h1m
  exact mul_div_cancel_right₀ cbf hden

/-! ## 4. Ontology reading: perfusion records as non-injective smoothed registrations -/

/-- **Ontology (DSC forward record is non-injective):** the singular discrete AIF convolution
operator defines an `ImageRegistration` that maps distinct tissue residue histories onto the
identical measured curve. -/
theorem dsc_convolution_not_injective :
    ∃ read : ImageRegistration (Fin 2 → ℝ) (Fin 2 → ℝ),
      ∃ r₁ r₂ : Fin 2 → ℝ, r₁ ≠ r₂ ∧ read.toRecord r₁ = read.toRecord r₂ := by
  refine ⟨⟨fun r => {singularAifMat *ᵥ r}⟩, ![0, 0], ![1, -1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · show ({singularAifMat *ᵥ ![0, 0]} : Finset (Fin 2 → ℝ)) = {singularAifMat *ᵥ ![1, -1]}
    congr 1
    ext i
    fin_cases i <;> simp [singularAifMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.dscDiscreteTissue_sum
#print axioms NeuroImaging.Radiology.discrete_central_volume_theorem
#print axioms NeuroImaging.Radiology.continuum_central_volume_theorem
#print axioms NeuroImaging.Radiology.dsc_deconvolution_nonunique
#print axioms NeuroImaging.Radiology.ill_conditioned_amplification
#print axioms NeuroImaging.Radiology.tsvd_pinv_bound
#print axioms NeuroImaging.Radiology.tsvd_recovers_kept_modes
#print axioms NeuroImaging.Radiology.pcasl_bolus_integral
#print axioms NeuroImaging.Radiology.alsop2015_pcasl_cbf_formula
#print axioms NeuroImaging.Radiology.dsc_convolution_not_injective
