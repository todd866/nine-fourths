import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NeuroImaging.Ontology

/-!
# Neurovascular Coupling, Balloon–Windkessel Dynamics, and the BOLD Signal

This module formalizes the Balloon model (Buxton, Wong & Frank 1998) and its viscoelastic
Windkessel extension (Mandeville et al. 1999), proves existence, uniqueness, and linear
asymptotic stability of the steady state, states the Obata (2004) BOLD signal equation, proves
the gradient-echo linearisation `ΔS / S ≈ -TE · ΔR₂*` with a rigorous quadratic error bound,
proves linear time-invariant (LTI) superposition and time-shift properties for both discrete and
continuous haemodynamic convolution (with the canonical double-gamma kernel), and states the
astrocytic neurovascular coupling hypothesis with verified citations.

## Ontology reading

* **Slow whole read through a filtered record:** neural and astrocytic activity drive a slow,
  damped haemodynamic whole `(v(t), q(t))` (both Jacobian eigenvalues strictly negative at
  baseline, `BalloonParams.jacobian_stable`), which is then read by fMRI through a causal
  low-pass filter and nonlinear BOLD weighting (`NeuroImaging.Ontology.Conjecture_BOLDFilteredRecord`).
* **Non-invertibility of the filtered BOLD record:** a causal smoothing kernel annihilates rapid
  alternating neural inputs (`twoTapSmooth_annihilates_alternating`), so distinct upstream
  neural trajectories yield identical downstream BOLD records (`bold_filtered_record_not_injective`
  via `NeuroImaging.Ontology.ImageRegistration`).

## Standard sources (verified)

* R. B. Buxton, E. C. Wong, and L. R. Frank (1998), *Dynamics of blood flow and oxygenation
  changes during brain activation: the balloon model*, Magnetic Resonance in Medicine
  39:855–864, DOI `10.1002/mrm.1910390602`.
* J. B. Mandeville, J. J. A. Marota, C. Ayata, G. Zaharchuk, M. A. Moskowitz, B. R. Rosen, and
  R. M. Weisskoff (1999), *Evidence of a cerebrovascular postarteriole windkessel with delayed
  compliance*, Journal of Cerebral Blood Flow & Metabolism 19:679–689,
  DOI `10.1097/00004647-199906000-00012`.
* T. Obata, T. T. Liu, K. L. Miller, W.-M. Luh, E. C. Wong, L. R. Frank, and R. B. Buxton
  (2004), *Discrepancies between BOLD and flow dynamics in primary and supplementary motor areas:
  application of the balloon model to the interpretation of BOLD transients*,
  NeuroImage 21:144–153, DOI `10.1016/j.neuroimage.2003.08.040`.
* G. H. Glover (1999), *Deconvolution of impulse response in event-related BOLD fMRI*,
  NeuroImage 9:416–429, DOI `10.1006/nimg.1998.0419`.
* K. J. Friston, P. Fletcher, O. Josephs, A. Holmes, M. D. Rugg, and R. Turner (1998),
  *Event-related fMRI: characterizing differential responses*, NeuroImage 7:30–40,
  DOI `10.1006/nimg.1997.0306`.
* D. Attwell, A. M. Buchan, S. Charpak, M. Lauritzen, B. A. MacVicar, and E. A. Newman (2010),
  *Glial and neuronal control of brain blood flow*, Nature 468:232–243,
  DOI `10.1038/nature09613`.
* A. Mishra, J. P. Reynolds, Y. Chen, A. V. Gourine, D. A. Rusakov, and D. Attwell (2016),
  *Astrocytes mediate neurovascular signaling to capillary pericytes but not to arterioles*,
  Nature Neuroscience 19:1619–1627, DOI `10.1038/nn.4428`.
* M. Wang, Y. He, T. J. Sejnowski, and X. Yu (2018), *Brain-state dependent astrocytic Ca²⁺
  signals are coupled to both positive and negative BOLD-fMRI signals*,
  PNAS 115(7):E1647–E1656, DOI `10.1073/pnas.1711692115`.
* R. B. Buxton (2009), *Introduction to Functional Magnetic Resonance Imaging: Principles and
  Techniques*, 2nd ed., Cambridge University Press, ISBN `978-0-521-89995-6`,
  DOI `10.1017/CBO9780511605505`.
-/

namespace NeuroImaging.Bio.NeurovascularCoupling

open MeasureTheory Matrix
open scoped BigOperators
open NeuroImaging.Ontology

/-! ### 1. Balloon model (Buxton et al. 1998) and Windkessel extension (Mandeville et al. 1999) -/

/-- Parameters of the Balloon–Windkessel venous compartment model.
Setting `τ_v = 0` recovers the pure elastic Balloon model (Buxton, Wong & Frank 1998);
`τ_v > 0` yields the delayed-compliance Windkessel extension (Mandeville et al. 1999). -/
structure BalloonParams where
  /-- Mean venous transit time at baseline `τ₀ > 0` (`s`). -/
  τ₀ : ℝ
  τ₀_pos : 0 < τ₀
  /-- Grubb's steady-state volume–flow exponent `α > 0` (typically `≈ 0.38`). -/
  α : ℝ
  α_pos : 0 < α
  /-- Resting oxygen extraction fraction `E₀ ∈ (0, 1)` (typically `≈ 0.34–0.40`). -/
  E₀ : ℝ
  E₀_pos : 0 < E₀
  E₀_lt_one : E₀ < 1
  /-- Viscoelastic Windkessel compliance time constant `τ_v ≥ 0` (`s`). -/
  τ_v : ℝ
  τ_v_nonneg : 0 ≤ τ_v

namespace BalloonParams

theorem tauSum_pos (p : BalloonParams) : 0 < p.τ₀ + p.τ_v := by
  linarith [p.τ₀_pos, p.τ_v_nonneg]

/-- Flow-dependent oxygen extraction fraction `E(f_in) = 1 - (1 - E₀)^(1 / f_in)`
(Buxton, Wong & Frank 1998). -/
noncomputable def extraction (p : BalloonParams) (f_in : ℝ) : ℝ :=
  1 - (1 - p.E₀) ^ (1 / f_in)

theorem extraction_baseline (p : BalloonParams) : p.extraction 1 = p.E₀ := by
  unfold extraction
  simp

/-- Volume rate of change `dv/dt = (f_in - v^(1/α)) / (τ₀ + τ_v)` obtained by eliminating
`f_out = v^(1/α) + τ_v dv/dt` from `τ₀ dv/dt = f_in - f_out`. -/
noncomputable def dvdt (p : BalloonParams) (f_in v : ℝ) : ℝ :=
  (f_in - v ^ (1 / p.α)) / (p.τ₀ + p.τ_v)

/-- Effective venous outflow `f_out = (τ₀ v^(1/α) + τ_v f_in) / (τ₀ + τ_v)`. -/
noncomputable def outflow (p : BalloonParams) (f_in v : ℝ) : ℝ :=
  (p.τ₀ * v ^ (1 / p.α) + p.τ_v * f_in) / (p.τ₀ + p.τ_v)

/-- Exact equivalence with the coupled Balloon–Windkessel equations
`τ₀ dv/dt = f_in - f_out` and `f_out = v^(1/α) + τ_v dv/dt`. -/
theorem windkessel_balance (p : BalloonParams) (f_in v : ℝ) :
    p.τ₀ * p.dvdt f_in v = f_in - p.outflow f_in v ∧
      p.outflow f_in v = v ^ (1 / p.α) + p.τ_v * p.dvdt f_in v := by
  have hsum : p.τ₀ + p.τ_v ≠ 0 := p.tauSum_pos.ne'
  unfold dvdt outflow
  constructor <;> field_simp [hsum] <;> ring

/-- Deoxyhaemoglobin rate of change:
`dq/dt = (f_in E(f_in) / E₀ - f_out (q / v)) / τ₀`. -/
noncomputable def dqdt (p : BalloonParams) (f_in v q : ℝ) : ℝ :=
  (f_in * p.extraction f_in / p.E₀ - p.outflow f_in v * (q / v)) / p.τ₀

/-- When `τ_v = 0`, `dvdt` and `outflow` reduce identically to the Buxton et al. (1998)
pure Balloon model. -/
theorem pure_balloon_reduction (p : BalloonParams) (hv0 : p.τ_v = 0) (f_in v : ℝ) :
    p.outflow f_in v = v ^ (1 / p.α) ∧ p.dvdt f_in v = (f_in - v ^ (1 / p.α)) / p.τ₀ := by
  unfold outflow dvdt
  rw [hv0]
  have hτ : p.τ₀ ≠ 0 := p.τ₀_pos.ne'
  constructor
  · simp only [zero_mul, add_zero]
    exact mul_div_cancel_left₀ _ hτ
  · simp

/-- **Existence and uniqueness of the Balloon–Windkessel steady state for any constant `f_in > 0`:**
a positive state `(v, q)` with `v > 0` satisfies `dv/dt = 0 ∧ dq/dt = 0` iff
`v = f_in^α` and `q = f_in^α · (E(f_in) / E₀)`. -/
theorem steady_state_iff (p : BalloonParams) {f_in v q : ℝ} (hf : 0 < f_in) (hv : 0 < v) :
    (p.dvdt f_in v = 0 ∧ p.dqdt f_in v q = 0) ↔
      (v = f_in ^ p.α ∧ q = f_in ^ p.α * (p.extraction f_in / p.E₀)) := by
  have hsum : p.τ₀ + p.τ_v ≠ 0 := p.tauSum_pos.ne'
  have hτ : p.τ₀ ≠ 0 := p.τ₀_pos.ne'
  have hα : p.α ≠ 0 := p.α_pos.ne'
  have hE : p.E₀ ≠ 0 := p.E₀_pos.ne'
  have hv_iff : v ^ (1 / p.α) = f_in ↔ v = f_in ^ p.α := by
    constructor
    · intro h
      have hpow := congrArg (fun x : ℝ => x ^ p.α) h
      rw [← Real.rpow_mul hv.le, one_div_mul_cancel hα, Real.rpow_one] at hpow
      exact hpow
    · intro h
      subst h
      rw [← Real.rpow_mul hf.le, mul_one_div_cancel hα, Real.rpow_one]
  constructor
  · rintro ⟨hdv, hdq⟩
    unfold dvdt at hdv
    have hvpow : v ^ (1 / p.α) = f_in := by
      have hsub : f_in - v ^ (1 / p.α) = 0 := (div_eq_zero_iff.mp hdv).resolve_right hsum
      linarith
    have hv_eq : v = f_in ^ p.α := hv_iff.mp hvpow
    have hout : p.outflow f_in v = f_in := by
      unfold outflow
      rw [hvpow]
      field_simp [hsum]
    unfold dqdt at hdq
    have hqsub : f_in * p.extraction f_in / p.E₀ - p.outflow f_in v * (q / v) = 0 :=
      (div_eq_zero_iff.mp hdq).resolve_right hτ
    rw [hout] at hqsub
    have hq_eq : q = v * (p.extraction f_in / p.E₀) := by
      have h1 : f_in * (q / v) = f_in * (p.extraction f_in / p.E₀) := by
        linarith [show f_in * p.extraction f_in / p.E₀ = f_in * (p.extraction f_in / p.E₀) by ring]
      have h2 : q / v = p.extraction f_in / p.E₀ := mul_left_cancel₀ hf.ne' h1
      rw [mul_comm]
      exact (div_eq_iff hv.ne').mp h2
    exact ⟨hv_eq, by rw [← hv_eq]; exact hq_eq⟩
  · rintro ⟨hv_eq, hq_eq⟩
    have hvpow : v ^ (1 / p.α) = f_in := hv_iff.mpr hv_eq
    have hout : p.outflow f_in v = f_in := by
      unfold outflow
      rw [hvpow]
      field_simp [hsum]
    constructor
    · unfold dvdt
      rw [hvpow, sub_self, zero_div]
    · unfold dqdt
      rw [hout, hq_eq, ← hv_eq]
      field_simp [hv.ne', hE, hτ]
      ring

/-- At baseline inflow `f_in = 1`, `(v, q) = (1, 1)` is the unique positive steady state. -/
theorem steady_state_baseline (p : BalloonParams) {v q : ℝ} (hv : 0 < v) :
    (p.dvdt 1 v = 0 ∧ p.dqdt 1 v q = 0) ↔ (v = 1 ∧ q = 1) := by
  rw [p.steady_state_iff zero_lt_one hv, Real.one_rpow, p.extraction_baseline,
    div_self p.E₀_pos.ne', mul_one]

/-! ### 2. Stability linearisation (exact Jacobian at baseline `(1, 1)`) -/

/-- Exact `2 × 2` Jacobian matrix of the Balloon–Windkessel ODE at baseline `(v, q) = (1, 1)`
under constant inflow `f_in = 1`:
`J = [[-1 / (α (τ₀ + τ_v)), 0], [(1 - τ₀ / (α (τ₀ + τ_v))) / τ₀, -1 / τ₀]]`. -/
noncomputable def jacobian (p : BalloonParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / (p.α * (p.τ₀ + p.τ_v)), 0;
     (1 - p.τ₀ / (p.α * (p.τ₀ + p.τ_v))) / p.τ₀, -1 / p.τ₀]

/-- Exact partial derivative `∂(dv/dt)/∂v` at baseline `(f_in, v) = (1, 1)`. -/
theorem dvdt_hasDerivAt_v_baseline (p : BalloonParams) :
    HasDerivAt (fun v => p.dvdt 1 v) (p.jacobian 0 0) 1 := by
  have hsum : p.τ₀ + p.τ_v ≠ 0 := p.tauSum_pos.ne'
  have hα : p.α ≠ 0 := p.α_pos.ne'
  have hrpow : HasDerivAt (fun v : ℝ => v ^ (1 / p.α)) ((1 / p.α) * (1 : ℝ) ^ (1 / p.α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hsub : HasDerivAt (fun v : ℝ => 1 - v ^ (1 / p.α)) (-((1 / p.α) * (1 : ℝ) ^ (1 / p.α - 1))) 1 := by
    have h0 := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hrpow
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by ring)
  refine (hsub.div_const (p.τ₀ + p.τ_v)).congr_deriv ?_
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val_zero, Real.one_rpow, mul_one]
  field_simp [hα, hsum]

/-- Exact partial derivative `∂(dq/dt)/∂v` at baseline `(f_in, v, q) = (1, 1, 1)`. -/
theorem dqdt_hasDerivAt_v_baseline (p : BalloonParams) :
    HasDerivAt (fun v => p.dqdt 1 v 1) (p.jacobian 1 0) 1 := by
  have hsum : p.τ₀ + p.τ_v ≠ 0 := p.tauSum_pos.ne'
  have hτ : p.τ₀ ≠ 0 := p.τ₀_pos.ne'
  have hα : p.α ≠ 0 := p.α_pos.ne'
  have hrpow : HasDerivAt (fun v : ℝ => v ^ (1 / p.α)) ((1 / p.α) * (1 : ℝ) ^ (1 / p.α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hout : HasDerivAt (fun v : ℝ => p.outflow 1 v)
      ((p.τ₀ * ((1 / p.α) * (1 : ℝ) ^ (1 / p.α - 1))) / (p.τ₀ + p.τ_v)) 1 := by
    unfold outflow
    have hnum := (hrpow.const_mul p.τ₀).add_const (p.τ_v * 1)
    exact hnum.div_const (p.τ₀ + p.τ_v)
  have hinv : HasDerivAt (fun v : ℝ => (1 : ℝ) / v) (-1) 1 := by
    have h0 := (hasDerivAt_id (1 : ℝ)).inv one_ne_zero
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by simp [one_div])).congr_deriv
      (by norm_num)
  have hprod := hout.mul hinv
  have hsub := ((hasDerivAt_const (1 : ℝ) (1 * p.extraction 1 / p.E₀)).sub hprod).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)
  refine (hsub.div_const p.τ₀).congr_deriv ?_
  have hout1 : p.outflow 1 1 = 1 := by
    unfold outflow
    rw [Real.one_rpow]
    field_simp [hsum]
  rw [hout1]
  simp only [jacobian, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.one_rpow, mul_one, div_one]
  field_simp [hα, hτ, hsum]
  ring

/-- Exact partial derivative `∂(dq/dt)/∂q` at baseline `(f_in, v, q) = (1, 1, 1)`. -/
theorem dqdt_hasDerivAt_q_baseline (p : BalloonParams) :
    HasDerivAt (fun q => p.dqdt 1 1 q) (p.jacobian 1 1) 1 := by
  have hsum : p.τ₀ + p.τ_v ≠ 0 := p.tauSum_pos.ne'
  have hout1 : p.outflow 1 1 = 1 := by
    unfold outflow
    rw [Real.one_rpow]
    field_simp [hsum]
  have heq : (fun q => p.dqdt 1 1 q) = fun q => (1 * p.extraction 1 / p.E₀ - q) / p.τ₀ := by
    funext q
    unfold dqdt
    rw [hout1]
    simp
  rw [heq]
  have hsub : HasDerivAt (fun q : ℝ => 1 * p.extraction 1 / p.E₀ - q) (-1) 1 := by
    have h0 := (hasDerivAt_const (1 : ℝ) (1 * p.extraction 1 / p.E₀)).sub (hasDerivAt_id (1 : ℝ))
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by ring)
  refine (hsub.div_const p.τ₀).congr_deriv ?_
  simp [jacobian]

/-- **Linear asymptotic stability of the Balloon–Windkessel baseline `(1, 1)`:**
the lower-triangular Jacobian has two strictly negative real eigenvalues
`λ₁ = -1 / (α (τ₀ + τ_v)) < 0` and `λ₂ = -1 / τ₀ < 0`, negative trace, and positive determinant. -/
theorem jacobian_stable (p : BalloonParams) :
    p.jacobian 0 0 < 0 ∧ p.jacobian 1 1 < 0 ∧
      Matrix.trace p.jacobian < 0 ∧ 0 < Matrix.det p.jacobian ∧
      ∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - p.jacobian) =
        (lam - p.jacobian 0 0) * (lam - p.jacobian 1 1) := by
  have hsum : 0 < p.τ₀ + p.τ_v := p.tauSum_pos
  have h1 : p.jacobian 0 0 < 0 := by
    simp only [jacobian, Matrix.of_apply, Matrix.cons_val_zero]
    have hden : 0 < p.α * (p.τ₀ + p.τ_v) := mul_pos p.α_pos hsum
    exact div_neg_of_neg_of_pos (by norm_num) hden
  have h2 : p.jacobian 1 1 < 0 := by
    simp only [jacobian, Matrix.of_apply, Matrix.cons_val_one]
    exact div_neg_of_neg_of_pos (by norm_num) p.τ₀_pos
  have htr : Matrix.trace p.jacobian = p.jacobian 0 0 + p.jacobian 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hdet : Matrix.det p.jacobian = p.jacobian 0 0 * p.jacobian 1 1 := by
    simp [Matrix.det_fin_two, jacobian]
  refine ⟨h1, h2, by linarith, by rw [hdet]; exact mul_pos_of_neg_of_neg h1 h2, ?_⟩
  intro lam
  simp [Matrix.det_fin_two, jacobian]

end BalloonParams

/-- Computable rational Balloon–Windkessel baseline Jacobian eigenvalues
`(-1 / (α (τ₀ + τ_v)), -1 / τ₀)`. -/
def balloonEigenvaluesQ (α τ₀ τ_v : ℚ) : ℚ × ℚ :=
  (-1 / (α * (τ₀ + τ_v)), -1 / τ₀)

theorem balloonEigenvaluesQ_cast (α τ₀ τ_v : ℚ) :
    ((balloonEigenvaluesQ α τ₀ τ_v).1 : ℝ) = -1 / ((α : ℝ) * ((τ₀ : ℝ) + (τ_v : ℝ))) ∧
      ((balloonEigenvaluesQ α τ₀ τ_v).2 : ℝ) = -1 / (τ₀ : ℝ) := by
  simp [balloonEigenvaluesQ]

/-! ### 3. Obata (2004) BOLD signal equation and gradient-echo linearisation error bound -/

/-- Obata et al. (2004) BOLD relative signal change equation:
`ΔS / S₀ = V₀ [k₁ (1 - q) + k₂ (1 - q / v) + k₃ (1 - v)]`
(DOI `10.1016/j.neuroimage.2003.08.040`). -/
noncomputable def boldObata (V₀ k₁ k₂ k₃ v q : ℝ) : ℝ :=
  V₀ * (k₁ * (1 - q) + k₂ * (1 - q / v) + k₃ * (1 - v))

/-- Computable rational Obata BOLD signal change. -/
def boldObataQ (V₀ k₁ k₂ k₃ v q : ℚ) : ℚ :=
  V₀ * (k₁ * (1 - q) + k₂ * (1 - q / v) + k₃ * (1 - v))

theorem boldObataQ_cast (V₀ k₁ k₂ k₃ v q : ℚ) :
    ((boldObataQ V₀ k₁ k₂ k₃ v q : ℚ) : ℝ) = boldObata V₀ k₁ k₂ k₃ v q := by
  simp [boldObataQ, boldObata]

/-- At baseline `(v, q) = (1, 1)`, the Obata BOLD signal change vanishes. -/
theorem boldObata_baseline (V₀ k₁ k₂ k₃ : ℝ) :
    boldObata V₀ k₁ k₂ k₃ 1 1 = 0 := by
  simp [boldObata]

/-- Relative gradient-echo BOLD signal change `ΔS / S = exp(-TE · ΔR₂*) - 1`. -/
noncomputable def greRelativeChange (TE dR2s : ℝ) : ℝ :=
  Real.exp (-TE * dR2s) - 1

/-- Linear BOLD approximation `-TE · ΔR₂*`. -/
def boldLinearApprox (TE dR2s : ℝ) : ℝ :=
  -TE * dR2s

/-- Computable rational linear BOLD approximation `-TE · ΔR₂*`. -/
def boldLinearApproxQ (TE dR2s : ℚ) : ℚ := -TE * dR2s

theorem boldLinearApproxQ_cast (TE dR2s : ℚ) :
    ((boldLinearApproxQ TE dR2s : ℚ) : ℝ) = boldLinearApprox TE dR2s := by
  simp [boldLinearApproxQ, boldLinearApprox]

/-- **BOLD linearisation error bound:** whenever `|TE · ΔR₂*| ≤ 1`,
`|(exp(-TE · ΔR₂*) - 1) - (-TE · ΔR₂*)| ≤ (TE · ΔR₂*)²`. -/
theorem bold_linearisation_error_bound {TE dR2s : ℝ} (hsmall : |TE * dR2s| ≤ 1) :
    |greRelativeChange TE dR2s - boldLinearApprox TE dR2s| ≤ (TE * dR2s) ^ 2 := by
  have hx : |-TE * dR2s| ≤ 1 := by
    simpa [neg_mul, abs_neg] using hsmall
  have hbound := Real.abs_exp_sub_one_sub_id_le hx
  have hsq : (-TE * dR2s) ^ 2 = (TE * dR2s) ^ 2 := by ring
  simpa [greRelativeChange, boldLinearApprox, hsq] using hbound

/-! ### 4. Canonical double-gamma HRF and LTI convolution properties -/

/-- Causal gamma density kernel `g(a, b, t) = (b^a / Γ(a)) t^(a-1) exp(-b t)` for `t > 0`,
and `0` for `t ≤ 0`. -/
noncomputable def gammaKernel (a b t : ℝ) : ℝ :=
  if 0 < t then (b ^ a / Real.Gamma a) * t ^ (a - 1) * Real.exp (-b * t) else 0

/-- Canonical double-gamma haemodynamic response function (Glover 1999; Friston et al. 1998):
`h(t) = g(a₁, b₁, t) - c · g(a₂, b₂, t)` (standard parameters `a₁ = 6, b₁ = 1, a₂ = 16, b₂ = 1, c = 1/6`). -/
noncomputable def doubleGammaHRF (a₁ b₁ a₂ b₂ c t : ℝ) : ℝ :=
  gammaKernel a₁ b₁ t - c * gammaKernel a₂ b₂ t

/-- Causality of the double-gamma HRF: `h(t) = 0` for all `t ≤ 0`. -/
theorem doubleGammaHRF_causal (a₁ b₁ a₂ b₂ c : ℝ) {t : ℝ} (ht : t ≤ 0) :
    doubleGammaHRF a₁ b₁ a₂ b₂ c t = 0 := by
  unfold doubleGammaHRF gammaKernel
  simp [not_lt.mpr ht]

/-- Discrete causal LTI convolution `(h * u)(t) = ∑_{k=0}^{t} h(k) u(t - k)`. -/
def discreteConvolve (h u : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t + 1), h k * u (t - k)

/-- Computable rational discrete causal LTI convolution. -/
def discreteConvolveQ (h u : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (t + 1), h k * u (t - k)

theorem discreteConvolveQ_cast (h u : ℕ → ℚ) (t : ℕ) :
    ((discreteConvolveQ h u t : ℚ) : ℝ) =
      discreteConvolve (fun k => (h k : ℝ)) (fun k => (u k : ℝ)) t := by
  simp [discreteConvolveQ, discreteConvolve]

/-- **Discrete LTI superposition (additivity + scaling):**
`(h * (α u + β v))(t) = α (h * u)(t) + β (h * v)(t)`. -/
theorem discreteConvolve_superposition (h u v : ℕ → ℝ) (α β : ℝ) (t : ℕ) :
    discreteConvolve h (fun k => α * u k + β * v k) t =
      α * discreteConvolve h u t + β * discreteConvolve h v t := by
  unfold discreteConvolve
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

/-- Zero-padded causal time-shift of a discrete input signal by `s` steps. -/
def shiftDiscrete (s : ℕ) (u : ℕ → ℝ) (t : ℕ) : ℝ :=
  if s ≤ t then u (t - s) else 0

/-- **Discrete LTI time-shift invariance:** delaying the input by `s` steps delays the
convolved response by `s` steps identically. -/
theorem discreteConvolve_shift (h u : ℕ → ℝ) (s t : ℕ) :
    discreteConvolve h (shiftDiscrete s u) (t + s) = discreteConvolve h u t := by
  unfold discreteConvolve
  have hsplit : Finset.range (t + s + 1) =
      Finset.range (t + 1) ∪ (Finset.Ico (t + 1) (t + s + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) (t + s + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ k ∈ Finset.Ico (t + 1) (t + s + 1), h k * shiftDiscrete s u (t + s - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hlt : ¬ s ≤ t + s - k := by omega
    simp [shiftDiscrete, hlt]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : s ≤ t + s - k := by omega
  have hsub : t + s - k - s = t - k := by omega
  simp [shiftDiscrete, hle, hsub]

/-- Continuous LTI convolution `(h * u)(t) = ∫ τ, h(τ) u(t - τ) dτ`. -/
noncomputable def continuousConvolve (h u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ : ℝ, h τ * u (t - τ)

/-- **Continuous LTI superposition:** under integrability of both terms, continuous convolution
is linear in the input signal. -/
theorem continuousConvolve_superposition {h u v : ℝ → ℝ} (α β t : ℝ)
    (hu : Integrable (fun τ => h τ * u (t - τ)))
    (hv : Integrable (fun τ => h τ * v (t - τ))) :
    continuousConvolve h (fun s => α * u s + β * v s) t =
      α * continuousConvolve h u t + β * continuousConvolve h v t := by
  unfold continuousConvolve
  have hrew : (fun τ => h τ * (α * u (t - τ) + β * v (t - τ))) =
      fun τ => α * (h τ * u (t - τ)) + β * (h τ * v (t - τ)) := by
    funext τ; ring
  rw [hrew, integral_add (hu.const_mul α) (hv.const_mul β),
    integral_const_mul, integral_const_mul]

/-- **Continuous LTI time-shift invariance:** shifting the input by `s` shifts the continuous
convolution output by `s`. -/
theorem continuousConvolve_shift (h u : ℝ → ℝ) (s t : ℝ) :
    continuousConvolve h (fun r => u (r - s)) t = continuousConvolve h u (t - s) := by
  unfold continuousConvolve
  congr 1
  funext τ
  dsimp only
  rw [show t - τ - s = t - s - τ by ring]

/-! ### 5. Astrocyte role in neurovascular coupling (named hypothesis with verified citations) -/

/-- Named hypothesis structure capturing brain-state-dependent astrocytic `Ca²⁺` modulation of
cerebral blood flow (Attwell et al. 2010, *Nature* 468:232–243, DOI `10.1038/nature09613`;
Mishra et al. 2016, *Nature Neuroscience* 19:1619–1627, DOI `10.1038/nn.4428`;
Wang, He, Sejnowski & Yu 2018, *PNAS* 115:E1647–E1656, DOI `10.1073/pnas.1711692115`).
All three citations are verified via Crossref. -/
structure AstrocyteNVCHypothesis (BrainState : Type*) where
  /-- Signed neurovascular coupling gain (positive for vasodilation / positive BOLD,
  negative for vasoconstriction / negative BOLD depending on brain state). -/
  couplingGain : BrainState → ℝ
  /-- Normalized inflow induced by an astrocytic `Ca²⁺` transient `ca ≥ 0`. -/
  inducedFlow : BrainState → ℝ → ℝ
  flow_response : ∀ s ca, inducedFlow s ca = 1 + couplingGain s * ca

/-- Opposite-sign astrocytic coupling gains in two brain states produce opposite-sign flow
perturbations around baseline `f_in = 1` for the same positive `Ca²⁺` signal. -/
theorem astrocyte_dual_sign_flow {BrainState : Type*} (H : AstrocyteNVCHypothesis BrainState)
    {s_pos s_neg : BrainState} {ca : ℝ}
    (hca : 0 < ca) (hpos : 0 < H.couplingGain s_pos) (hneg : H.couplingGain s_neg < 0) :
    H.inducedFlow s_neg ca < 1 ∧ 1 < H.inducedFlow s_pos ca := by
  rw [H.flow_response s_neg ca, H.flow_response s_pos ca]
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### 6. Ontology reading: BOLD as a low-pass filtered non-invertible record -/

/-- Minimal two-tap causal smoothing kernel `h(0) = 1/2`, `h(1) = 1/2`, `h(k) = 0` for `k ≥ 2`. -/
noncomputable def twoTapSmooth (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 / 2 else 0

/-- Rapid alternating neural drive `u_alt(t) = (-1)^t`. -/
def alternatingDrive (t : ℕ) : ℝ := (-1 : ℝ) ^ t

/-- A causal two-tap smoothing filter annihilates the alternating mode for every `t ≥ 1`. -/
theorem twoTapSmooth_annihilates_alternating {t : ℕ} (ht : 1 ≤ t) :
    discreteConvolve twoTapSmooth alternatingDrive t = 0 := by
  unfold discreteConvolve
  have hsplit : Finset.range (t + 1) = Finset.range 2 ∪ Finset.Ico 2 (t + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (t + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ico] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ k ∈ Finset.Ico 2 (t + 1), twoTapSmooth k * alternatingDrive (t - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hgt : ¬ k ≤ 1 := by omega
    simp [twoTapSmooth, hgt]
  rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [twoTapSmooth, alternatingDrive, Nat.le_refl, zero_le, ↓reduceIte, Nat.sub_zero,
    Nat.add_sub_cancel, pow_succ]
  ring

/-- Finite-window BOLD registration map assigning a neural input trajectory `u : ℕ → ℝ`
to its `T`-sample filtered record on `{1, …, T}` via `NeuroImaging.Ontology.ImageRegistration`
(`Unification.Registration.RecordMap`). -/
noncomputable def filteredBoldRecordMap (T : ℕ) : ImageRegistration (ℕ → ℝ) (Fin T × ℝ) where
  toRecord u :=
    Finset.univ.image fun i : Fin T => (i, discreteConvolve twoTapSmooth u (i.val + 1))

/-- **Filtered BOLD record collapses distinct upstream neural histories:**
for any window length `T` and baseline drive `u`, adding the rapid alternating component
`alternatingDrive` produces a strictly distinct upstream neural trajectory yet the exact
same finite-window filtered record. -/
theorem bold_filtered_record_not_injective (T : ℕ) (u : ℕ → ℝ) :
    u ≠ (fun t => u t + alternatingDrive t) ∧
      (filteredBoldRecordMap T).toRecord u =
        (filteredBoldRecordMap T).toRecord (fun t => u t + alternatingDrive t) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [alternatingDrive] at h0
  · show (Finset.univ.image fun i : Fin T => (i, discreteConvolve twoTapSmooth u (i.val + 1))) =
        Finset.univ.image fun i : Fin T =>
          (i, discreteConvolve twoTapSmooth (fun t => u t + alternatingDrive t) (i.val + 1))
    congr 1
    funext i
    congr 1
    have hlin := discreteConvolve_superposition twoTapSmooth u alternatingDrive 1 1 (i.val + 1)
    simp only [one_mul] at hlin
    rw [hlin, twoTapSmooth_annihilates_alternating (by omega), add_zero]

end NeuroImaging.Bio.NeurovascularCoupling

#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.tauSum_pos
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.extraction_baseline
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.windkessel_balance
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.pure_balloon_reduction
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.steady_state_iff
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.steady_state_baseline
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.dvdt_hasDerivAt_v_baseline
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.dqdt_hasDerivAt_v_baseline
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.dqdt_hasDerivAt_q_baseline
#print axioms NeuroImaging.Bio.NeurovascularCoupling.BalloonParams.jacobian_stable
#print axioms NeuroImaging.Bio.NeurovascularCoupling.balloonEigenvaluesQ_cast
#print axioms NeuroImaging.Bio.NeurovascularCoupling.boldObataQ_cast
#print axioms NeuroImaging.Bio.NeurovascularCoupling.boldObata_baseline
#print axioms NeuroImaging.Bio.NeurovascularCoupling.boldLinearApproxQ_cast
#print axioms NeuroImaging.Bio.NeurovascularCoupling.bold_linearisation_error_bound
#print axioms NeuroImaging.Bio.NeurovascularCoupling.doubleGammaHRF_causal
#print axioms NeuroImaging.Bio.NeurovascularCoupling.discreteConvolveQ_cast
#print axioms NeuroImaging.Bio.NeurovascularCoupling.discreteConvolve_superposition
#print axioms NeuroImaging.Bio.NeurovascularCoupling.discreteConvolve_shift
#print axioms NeuroImaging.Bio.NeurovascularCoupling.continuousConvolve_superposition
#print axioms NeuroImaging.Bio.NeurovascularCoupling.continuousConvolve_shift
#print axioms NeuroImaging.Bio.NeurovascularCoupling.astrocyte_dual_sign_flow
#print axioms NeuroImaging.Bio.NeurovascularCoupling.twoTapSmooth_annihilates_alternating
#print axioms NeuroImaging.Bio.NeurovascularCoupling.bold_filtered_record_not_injective
