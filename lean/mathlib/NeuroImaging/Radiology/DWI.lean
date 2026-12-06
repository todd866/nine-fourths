import NeuroImaging.Bio.Diffusion
import NeuroImaging.Echo
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Diffusion-Weighted Imaging (DWI), Stejskal–Tanner, Diffusion Tensor (DTI), and Tractography

Formalisation of diffusion-weighted MRI and diffusion tensor imaging on top of
`NeuroImaging.Bio.Diffusion`:
* **Stejskal–Tanner attenuation `S(b) = S₀ exp(-b D)`:**
  proved directly from `Bio.Diffusion.gaussianPropagator1D` under the narrow-pulse
  (short-gradient-pulse, SGP) approximation by evaluating the exact Fourier transform of the
  Gaussian propagator `∫_ℝ G(D, Δ, x) exp(i q x) dx = exp(-q² D Δ)`
  (`stejskalTanner_from_gaussianPropagator`), plus the finite-pulse rectangular-gradient
  `b`-value formula `b = (γ G δ)² (Δ - δ / 3)` (`bValueRect`, computable `bValueRectQ`).
* **Apparent Diffusion Coefficient (ADC):**
  two-point log-ratio extraction `ADC = -ln(S / S₀) / b` with exact recovery for free Gaussian
  diffusion (`adcTwoPoint_recovers_D`), linked to `Bio.Diffusion.adc_not_injective_on_microstructure`.
* **Diffusion Tensor Imaging (DTI):**
  `DiffusionTensor` (`3 × 3` symmetric positive-semidefinite matrix), spectral eigen-decomposition
  via `Matrix.IsHermitian.eigenvalues₀` (`DiffusionTensor.eigenvalues_nonneg`), mean diffusivity
  `MD = (λ₁ + λ₂ + λ₃) / 3 = Tr(D) / 3` (`DiffusionTensor.md_eq_trace_div_three`), and
  fractional anisotropy `FA ∈ [0, 1]` (`faFromEigenvalues_mem_Icc`, `faFromEigenvalues_eq_zero_iff`,
  `faFromEigenvalues_rank_one`, computable `mdQ`, `faSqQ`).
* **Restricted non-mono-exponential decay (kurtosis / DKI):**
  states the diffusion kurtosis cumulant expansion `ln(S/S₀) = -b D + (1/6) b² D² K`
  (`DiffusionKurtosisModel`) and proves that any non-degenerate two-compartment Gaussian mixture
  strictly exceeds the mono-exponential decay `exp(-b D̄)` (`twoCompartment_exceeds_monoexponential`).
* **Tractography:**
  states streamline integration along the principal eigenvector (`PrincipalEigenvectorStreamline`)
  and proves crossing-fibre oblate degeneracy (`crossingFibre_principal_degenerate`).

## Whole–record ontology reading

* Pulsed diffusion-sensitising gradients encode molecular displacement onto spin phase; for static
  spins the symmetric gradient pair is reversible (refocused by the `180°` echo), whereas
  stochastic Brownian displacement destroys phase refocusing irreversibly (cf.
  `NeuroImaging.Echo.independentRandomPhase_echo_decays`).
* A scalar ADC map, a rank-2 diffusion tensor, or a deterministic streamline tractogram is a
  finite record (`NeuroImaging.Ontology.ImageRegistration`) that collapses distinct crossing-fibre
  or multi-compartment microstructural wholes onto the same tensor eigenvalues or principal axis
  (`dti_record_collapses_crossing_fibres`).

## Standard references

* E. O. Stejskal and J. E. Tanner, *Spin diffusion measurements: spin echoes in the presence of
  a time-dependent field gradient*, J. Chem. Phys. 42(1), 288–292 (1965),
  DOI `10.1063/1.1695690`.
* P. J. Basser, J. Mattiello, and D. Le Bihan, *MR diffusion tensor spectroscopy and imaging*,
  Biophys. J. 66(1), 259–267 (1994), DOI `10.1016/S0006-3495(94)80775-1`.
* J. H. Jensen, J. A. Helpern, A. Ramani, H. Lu, and K. Kaczynski, *Diffusional kurtosis
  imaging: The quantification of non-gaussian water diffusion by means of magnetic resonance
  imaging*, Magn. Reson. Med. 53(6), 1432–1440 (2005), DOI `10.1002/mrm.20508`.
* P. T. Callaghan, *Principles of Nuclear Magnetic Resonance Microscopy*, Oxford University Press
  (1991), ISBN `978-0-19-853944-5`, DOI `10.1093/oso/9780198539445.001.0001`.
-/

namespace NeuroImaging.Radiology

open MeasureTheory Matrix
open scoped BigOperators
open NeuroImaging.Ontology
open NeuroImaging.Bio.Diffusion

/-! ## 1. Stejskal–Tanner signal attenuation from the Gaussian propagator -/

/-- Narrow-pulse (short-gradient-pulse, SGP) `b`-value `b_SGP = q² Δ = (γ G δ)² Δ`. -/
def bValueNarrowPulse (γ G δ Δ : ℝ) : ℝ :=
  (γ * G * δ) ^ 2 * Δ

/-- Finite-pulse Stejskal–Tanner rectangular-gradient `b`-value (Stejskal & Tanner 1965):
`b = (γ G δ)² (Δ - δ / 3)`. -/
noncomputable def bValueRect (γ G δ Δ : ℝ) : ℝ :=
  (γ * G * δ) ^ 2 * (Δ - δ / 3)

/-- Computable rational Stejskal–Tanner rectangular-gradient `b`-value. -/
def bValueRectQ (γ G δ Δ : ℚ) : ℚ :=
  (γ * G * δ) ^ 2 * (Δ - δ / 3)

/-- Stejskal–Tanner mono-exponential diffusion signal `S(b) = S₀ exp(-b D)`. -/
noncomputable def stejskalTannerSignal (S0 b D : ℝ) : ℝ :=
  S0 * Real.exp (-b * D)

/-- **Stejskal–Tanner attenuation proved from `Bio.Diffusion.gaussianPropagator1D` (narrow-pulse):**
Under the narrow-pulse (SGP) approximation with wavevector `q = γ G δ` and diffusion time `Δ > 0`,
averaging the spin phase factor `exp(i q x)` over the 1D free-diffusion Gaussian propagator
`G(D, Δ, x)` yields the exact real attenuation `exp(-q² D Δ) = exp(-b_SGP D)`. -/
theorem stejskalTanner_from_gaussianPropagator {D Δ : ℝ} (hD : 0 < D) (hΔ : 0 < Δ)
    (S0 γ G δ : ℝ) :
    (S0 : ℂ) * (∫ x : ℝ, (gaussianPropagator1D D Δ x : ℂ) *
        Complex.exp (Complex.I * ((γ * G * δ : ℝ) : ℂ) * (x : ℂ))) =
      (stejskalTannerSignal S0 (bValueNarrowPulse γ G δ Δ) D : ℂ) := by
  set q : ℝ := γ * G * δ
  set a : ℝ := (4 * D * Δ)⁻¹
  have ha : 0 < a := by positivity
  have h4pi : 0 < 4 * Real.pi * D * Δ := by positivity
  have hsq_pos : 0 < Real.sqrt (4 * Real.pi * D * Δ) := Real.sqrt_pos.mpr h4pi
  have hsq_ne : (Real.sqrt (4 * Real.pi * D * Δ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  set c : ℝ := -q / (2 * a)
  have hpoint : ∀ x : ℝ,
      (gaussianPropagator1D D Δ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
        ((1 / Real.sqrt (4 * Real.pi * D * Δ) : ℝ) : ℂ) *
          Complex.exp ((-(q ^ 2 * D * Δ) : ℝ) : ℂ) *
          Complex.exp (-(a : ℂ) * ((x : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    intro x
    unfold gaussianPropagator1D
    push_cast
    have hexp_eq :
        Complex.exp (-(x : ℂ) ^ 2 / (4 * (D : ℂ) * (Δ : ℂ))) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) =
          Complex.exp (-((q : ℂ) ^ 2 * (D : ℂ) * (Δ : ℂ))) *
            Complex.exp (-(a : ℂ) * ((x : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      have hΔ0 : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hac : (a : ℂ) * (c : ℂ) = -(q : ℂ) / 2 := by
        dsimp only [c]
        push_cast
        field_simp [ha0]
      have ha_val : (a : ℂ) = (4 * (D : ℂ) * (Δ : ℂ))⁻¹ := by
        dsimp only [a]; push_cast; rfl
      have hac2 : (a : ℂ) * (c : ℂ) ^ 2 = (q : ℂ) ^ 2 * (D : ℂ) * (Δ : ℂ) := by
        dsimp only [c]
        push_cast
        rw [ha_val]
        field_simp [hD0, hΔ0]
        ring
      have hexpand :
          -(a : ℂ) * ((x : ℂ) + (c : ℂ) * Complex.I) ^ 2 =
            -(a : ℂ) * (x : ℂ) ^ 2 - 2 * ((a : ℂ) * (c : ℂ)) * (x : ℂ) * Complex.I +
              (a : ℂ) * (c : ℂ) ^ 2 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [hexpand, hac, hac2, ha_val]
      field_simp [hD0, hΔ0]
      ring
    calc
      (1 / (Real.sqrt (4 * Real.pi * D * Δ) : ℂ)) *
          Complex.exp (-(x : ℂ) ^ 2 / (4 * (D : ℂ) * (Δ : ℂ))) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))
        = (1 / (Real.sqrt (4 * Real.pi * D * Δ) : ℂ)) *
            (Complex.exp (-(x : ℂ) ^ 2 / (4 * (D : ℂ) * (Δ : ℂ))) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by ring
      _ = (1 / (Real.sqrt (4 * Real.pi * D * Δ) : ℂ)) *
            (Complex.exp (-((q : ℂ) ^ 2 * (D : ℂ) * (Δ : ℂ))) *
              Complex.exp (-(a : ℂ) * ((x : ℂ) + (c : ℂ) * Complex.I) ^ 2)) := by rw [hexp_eq]
      _ = (1 / (Real.sqrt (4 * Real.pi * D * Δ) : ℂ)) *
            Complex.exp (-((q : ℂ) ^ 2 * (D : ℂ) * (Δ : ℂ))) *
            Complex.exp (-(a : ℂ) * ((x : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by ring
  simp_rw [hpoint, integral_const_mul]
  have hb_re : 0 < (a : ℂ).re := by simpa using ha
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb_re c]
  have hpi_a : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * Real.pi * D * Δ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (a : ℂ) = ((4 * Real.pi * D * Δ : ℝ) : ℂ) := by
      dsimp only [a]
      push_cast
      have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
      have hΔ0 : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
      field_simp [hD0, hΔ0]
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h4pi.le, ← Real.sqrt_eq_rpow]
  rw [hpi_a]
  unfold stejskalTannerSignal bValueNarrowPulse
  push_cast
  have hqdef : (q : ℂ) = (γ : ℂ) * (G : ℂ) * (δ : ℂ) := by dsimp only [q]; push_cast; rfl
  rw [hqdef]
  field_simp [hsq_ne]

/-! ## 2. Apparent Diffusion Coefficient (ADC) -/

/-- Two-point Apparent Diffusion Coefficient extraction `ADC = -ln(S / S₀) / b`. -/
noncomputable def adcTwoPoint (S0 S b : ℝ) : ℝ :=
  -Real.log (S / S0) / b

/-- For mono-exponential Stejskal–Tanner decay with `S₀ > 0` and `b > 0`, two-point ADC recovers
`D` identically. -/
theorem adcTwoPoint_recovers_D {S0 b : ℝ} (hS0 : 0 < S0) (hb : b ≠ 0) (D : ℝ) :
    adcTwoPoint S0 (stejskalTannerSignal S0 b D) b = D := by
  unfold adcTwoPoint stejskalTannerSignal
  rw [mul_div_cancel_left₀ _ hS0.ne', Real.log_exp]
  field_simp [hb]

/-! ## 3. Diffusion Tensor Imaging (DTI): eigenvalues, MD, and FA ∈ [0, 1] -/

/-- A 3D diffusion tensor `D ∈ ℝ^{3 × 3}`: symmetric positive-semidefinite matrix. -/
structure DiffusionTensor where
  mat : Matrix (Fin 3) (Fin 3) ℝ
  isHermitian : mat.IsHermitian
  posSemidef : mat.PosSemidef

namespace DiffusionTensor

/-- Eigenvalues of the diffusion tensor (via Mathlib's `Matrix.IsHermitian.eigenvalues`). -/
noncomputable def eigvals (T : DiffusionTensor) : Fin 3 → ℝ :=
  T.isHermitian.eigenvalues

/-- Every eigenvalue of a positive-semidefinite diffusion tensor is nonnegative. -/
theorem eigvals_nonneg (T : DiffusionTensor) (k : Fin 3) : 0 ≤ T.eigvals k :=
  T.posSemidef.eigenvalues_nonneg k

/-- Mean diffusivity from a triple of eigenvalues: `MD = (l₁ + l₂ + l₃) / 3`. -/
noncomputable def mdFromEigenvalues (l1 l2 l3 : ℝ) : ℝ :=
  (l1 + l2 + l3) / 3

/-- Mean diffusivity of a diffusion tensor `MD = Tr(D) / 3`. -/
noncomputable def meanDiffusivity (T : DiffusionTensor) : ℝ :=
  T.mat.trace / 3

/-- `meanDiffusivity` equals the arithmetic mean of the three eigenvalues `(∑ λ_k) / 3`. -/
theorem meanDiffusivity_eq_mean_eigvals (T : DiffusionTensor) :
    T.meanDiffusivity = (∑ k : Fin 3, T.eigvals k) / 3 := by
  unfold meanDiffusivity eigvals
  rw [T.isHermitian.trace_eq_sum_eigenvalues]
  simp [RCLike.ofReal_real_eq_id]

/-- Mean diffusivity of any positive-semidefinite diffusion tensor is nonnegative. -/
theorem meanDiffusivity_nonneg (T : DiffusionTensor) : 0 ≤ T.meanDiffusivity := by
  rw [T.meanDiffusivity_eq_mean_eigvals]
  exact div_nonneg (Finset.sum_nonneg fun k _ => T.eigvals_nonneg k) (by norm_num)

end DiffusionTensor

/-- Computable rational mean diffusivity `(λ₁ + λ₂ + λ₃) / 3`. -/
def mdQ (l1 l2 l3 : ℚ) : ℚ := (l1 + l2 + l3) / 3

/-- Squared fractional anisotropy formula from eigenvalues `(λ₁, λ₂, λ₃)` (Basser et al. 1994):
`FA² = (3 / 2) * ((λ₁ - MD)² + (λ₂ - MD)² + (λ₃ - MD)²) / (λ₁² + λ₂² + λ₃²)`. -/
noncomputable def faSqFromEigenvalues (l1 l2 l3 : ℝ) : ℝ :=
  let md := (l1 + l2 + l3) / 3
  (3 / 2 : ℝ) * ((l1 - md) ^ 2 + (l2 - md) ^ 2 + (l3 - md) ^ 2) / (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)

/-- Computable rational squared fractional anisotropy. -/
def faSqQ (l1 l2 l3 : ℚ) : ℚ :=
  let md := (l1 + l2 + l3) / 3
  (3 / 2 : ℚ) * ((l1 - md) ^ 2 + (l2 - md) ^ 2 + (l3 - md) ^ 2) / (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)

/-- Fractional anisotropy `FA = √(FA²)`. -/
noncomputable def faFromEigenvalues (l1 l2 l3 : ℝ) : ℝ :=
  Real.sqrt (faSqFromEigenvalues l1 l2 l3)

/-- Exact algebraic identity for the numerator of `FA²`:
`(3/2) ∑ (λ_i - MD)² = (λ₁² + λ₂² + λ₃²) - (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)`. -/
theorem faSq_numerator_identity (l1 l2 l3 : ℝ) :
    let md := (l1 + l2 + l3) / 3
    (3 / 2 : ℝ) * ((l1 - md) ^ 2 + (l2 - md) ^ 2 + (l3 - md) ^ 2) =
      (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 * l2 + l2 * l3 + l3 * l1) := by
  dsimp only
  ring

/-- **Fractional anisotropy bounds `0 ≤ FA ≤ 1`:**
for any nonnegative eigenvalues `l₁, l₂, l₃ ≥ 0` not all zero (`l₁² + l₂² + l₃² > 0`),
`0 ≤ FA(l₁, l₂, l₃) ≤ 1`. -/
theorem faFromEigenvalues_mem_Icc {l1 l2 l3 : ℝ}
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3)
    (hsum : 0 < l1 ^ 2 + l2 ^ 2 + l3 ^ 2) :
    0 ≤ faFromEigenvalues l1 l2 l3 ∧ faFromEigenvalues l1 l2 l3 ≤ 1 := by
  unfold faFromEigenvalues
  constructor
  · exact Real.sqrt_nonneg _
  · rw [Real.sqrt_le_one]
    unfold faSqFromEigenvalues
    rw [div_le_one hsum]
    have hid := faSq_numerator_identity l1 l2 l3
    dsimp only at hid
    rw [hid]
    have hcross : 0 ≤ l1 * l2 + l2 * l3 + l3 * l1 := by positivity
    linarith

/-- **Isotropic limit (`FA = 0`):** for nonzero `l₁² + l₂² + l₃² > 0`, `FA = 0` iff
`l₁ = l₂ = l₃`. -/
theorem faFromEigenvalues_eq_zero_iff {l1 l2 l3 : ℝ}
    (hsum : 0 < l1 ^ 2 + l2 ^ 2 + l3 ^ 2) :
    faFromEigenvalues l1 l2 l3 = 0 ↔ l1 = l2 ∧ l2 = l3 := by
  unfold faFromEigenvalues faSqFromEigenvalues
  have hnum_nonneg :
      0 ≤ (3 / 2 : ℝ) *
        ((l1 - (l1 + l2 + l3) / 3) ^ 2 + (l2 - (l1 + l2 + l3) / 3) ^ 2 +
          (l3 - (l1 + l2 + l3) / 3) ^ 2) := by positivity
  rw [Real.sqrt_eq_zero (div_nonneg hnum_nonneg hsum.le), div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hnum | hden
    · have hsq : (l1 - (l1 + l2 + l3) / 3) ^ 2 + (l2 - (l1 + l2 + l3) / 3) ^ 2 +
          (l3 - (l1 + l2 + l3) / 3) ^ 2 = 0 := by linarith
      have h1 : l1 - (l1 + l2 + l3) / 3 = 0 := by nlinarith [sq_nonneg (l2 - (l1 + l2 + l3) / 3), sq_nonneg (l3 - (l1 + l2 + l3) / 3)]
      have h2 : l2 - (l1 + l2 + l3) / 3 = 0 := by nlinarith [sq_nonneg (l1 - (l1 + l2 + l3) / 3), sq_nonneg (l3 - (l1 + l2 + l3) / 3)]
      have h3 : l3 - (l1 + l2 + l3) / 3 = 0 := by nlinarith [sq_nonneg (l1 - (l1 + l2 + l3) / 3), sq_nonneg (l2 - (l1 + l2 + l3) / 3)]
      exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    left
    ring

/-- **Rank-1 anisotropic limit (`FA = 1`):** a purely uniaxial tensor `(λ₁, 0, 0)` with `λ₁ > 0`
attains `FA = 1`. -/
theorem faFromEigenvalues_rank_one {l1 : ℝ} (h1 : 0 < l1) :
    faFromEigenvalues l1 0 0 = 1 := by
  unfold faFromEigenvalues faSqFromEigenvalues
  have h1ne : l1 ≠ 0 := h1.ne'
  have hval : (3 / 2 : ℝ) *
      ((l1 - (l1 + 0 + 0) / 3) ^ 2 + (0 - (l1 + 0 + 0) / 3) ^ 2 + (0 - (l1 + 0 + 0) / 3) ^ 2) /
      (l1 ^ 2 + 0 ^ 2 + 0 ^ 2) = 1 := by
    field_simp [h1ne]
    ring
  rw [hval, Real.sqrt_one]

/-! ## 4. Non-mono-exponential decay (kurtosis / DKI) and tractography -/

/-- Diffusion Kurtosis Imaging (DKI) cumulant expansion hypothesis (Jensen et al. 2005):
`ln(S(b) / S₀) = -b D_app + (1 / 6) b² D_app² K_app + O(b³)`. -/
structure DiffusionKurtosisModel where
  D_app : ℝ
  K_app : ℝ
  D_pos : 0 < D_app
  signal : ℝ → ℝ
  cumulant_approx : ∀ b : ℝ, 0 ≤ b →
    signal b = Real.exp (-b * D_app + (1 / 6) * b ^ 2 * D_app ^ 2 * K_app)

/-- **Two-compartment non-mono-exponential decay (strict Jensen excess):**
for any two distinct compartments with diffusivities `D₁ ≠ D₂` and positive weights
`f₁ + f₂ = 1` (`0 < f₁, f₂`), at every `b > 0` the bi-exponential signal strictly exceeds the
mono-exponential signal at the volume-weighted mean diffusivity `D̄ = f₁ D₁ + f₂ D₂`. -/
theorem twoCompartment_exceeds_monoexponential {f1 f2 D1 D2 b : ℝ}
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hsum : f1 + f2 = 1)
    (hD : D1 ≠ D2) (hb : 0 < b) :
    Real.exp (-b * (f1 * D1 + f2 * D2)) <
      f1 * Real.exp (-b * D1) + f2 * Real.exp (-b * D2) := by
  have hne : -b * D1 ≠ -b * D2 := by
    intro h
    apply hD
    have h1 : b * D1 = b * D2 := by linarith
    exact mul_left_cancel₀ hb.ne' h1
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (-b * D1)) (Set.mem_univ (-b * D2)) hne hf1 hf2 hsum
  simp only [smul_eq_mul] at hconv
  rwa [show f1 * (-b * D1) + f2 * (-b * D2) = -b * (f1 * D1 + f2 * D2) by ring] at hconv

/-- Deterministic streamline tractography hypothesis: a curve `r(s)` in `ℝ³` follows the unit
principal eigenvector `v₁(r(s))` of the local diffusion tensor field `D(r)`. -/
structure PrincipalEigenvectorStreamline where
  D : (Fin 3 → ℝ) → DiffusionTensor
  r : ℝ → (Fin 3 → ℝ)
  tangent_is_principal : ∀ s : ℝ,
    ∃ v : Fin 3 → ℝ,
      (∀ i, HasDerivAt (fun t => r t i) (v i) s) ∧
      (∑ i : Fin 3, (v i) ^ 2 = 1) ∧
      ((D (r s)).mat *ᵥ v = (D (r s)).eigvals 0 • v)

/-! ## 5. Ontology reading: DTI and tractography collapse crossing-fibre wholes -/

/-- Equal-weight orthogonal crossing fibres in the `xy`-plane produce an oblate diffusion tensor
`diag(1, 1, 0)` whose principal eigenspace is 2D: every unit direction in the `xy`-plane is an
equally valid principal eigenvector (`FA = 1/√2 < 1`), showing that a rank-2 tensor record cannot
resolve crossing fibre orientations. -/
theorem crossingFibre_principal_degenerate (θ : ℝ) :
    let D_cross : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
    let v : Fin 3 → ℝ := ![Real.cos θ, Real.sin θ, 0]
    (∑ i : Fin 3, (v i) ^ 2 = 1) ∧ (D_cross *ᵥ v = (1 : ℝ) • v) := by
  dsimp only
  constructor
  · simp [Fin.sum_univ_three, Real.cos_sq_add_sin_sq]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- **Ontology (DTI record collapses crossing fibres):** two distinct orthogonal-fibre pairs
(aligned along `x,y` vs rotated by `45°`) register to the exact same `3 × 3` diffusion tensor
`diag(1, 1, 0)` under `ImageRegistration`. -/
theorem dti_record_collapses_crossing_fibres :
    ∃ read : ImageRegistration ((Fin 3 → ℝ) × (Fin 3 → ℝ)) (Matrix (Fin 3) (Fin 3) ℝ),
      let pair1 : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![1, 0, 0], ![0, 1, 0])
      let s := Real.sqrt (1 / 2)
      let pair2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![s, s, 0], ![-s, s, 0])
      pair1 ≠ pair2 ∧ read.toRecord pair1 = read.toRecord pair2 := by
  let tensorOfPair : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun p => Matrix.of fun i j => p.1 i * p.1 j + p.2 i * p.2 j
  let pair1 : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![1, 0, 0], ![0, 1, 0])
  let s := Real.sqrt (1 / 2)
  let pair2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![s, s, 0], ![-s, s, 0])
  refine ⟨⟨fun p => {tensorOfPair p}⟩, ?_, ?_⟩
  · intro h
    have h0 := congrFun (congrArg Prod.fst h) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    have hs : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · show ({tensorOfPair pair1} : Finset _) = {tensorOfPair pair2}
    congr 1
    have hs2 : s * s = 1 / 2 := Real.mul_self_sqrt (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tensorOfPair, pair1, pair2, hs2] <;> ring

end NeuroImaging.Radiology

#print axioms NeuroImaging.Radiology.stejskalTanner_from_gaussianPropagator
#print axioms NeuroImaging.Radiology.adcTwoPoint_recovers_D
#print axioms NeuroImaging.Radiology.DiffusionTensor.eigvals_nonneg
#print axioms NeuroImaging.Radiology.DiffusionTensor.meanDiffusivity_eq_mean_eigvals
#print axioms NeuroImaging.Radiology.DiffusionTensor.meanDiffusivity_nonneg
#print axioms NeuroImaging.Radiology.faSq_numerator_identity
#print axioms NeuroImaging.Radiology.faFromEigenvalues_mem_Icc
#print axioms NeuroImaging.Radiology.faFromEigenvalues_eq_zero_iff
#print axioms NeuroImaging.Radiology.faFromEigenvalues_rank_one
#print axioms NeuroImaging.Radiology.twoCompartment_exceeds_monoexponential
#print axioms NeuroImaging.Radiology.crossingFibre_principal_degenerate
#print axioms NeuroImaging.Radiology.dti_record_collapses_crossing_fibres
