import Unification.Physlib.ChoiKraus
import Unification.Synchrony
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Pure dephasing and the diagonal record

`PureDephasing` assumes a constant positive rate and prescribes the evolution in the
chosen qubit basis. The exponential law is a model input.
-/

namespace Unification.DephasingRecord

open Filter Physlib
open scoped ComplexOrder Topology

/-- The pure-dephasing model takes an initial qubit density matrix and a positive rate `Γ`. -/
structure PureDephasing where
  initial : MState (Fin 2)
  Γ : ℝ
  rate_pos : 0 < Γ

variable (model : PureDephasing)

/-- Keep each diagonal entry and multiply each off-diagonal entry by `exp (-Γ * t)`.
Real times give a differentiable extension of the physical evolution at `t ≥ 0`. -/
noncomputable def trajectory (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = j then model.initial.m i j
    else model.initial.m i j * (Real.exp (-model.Γ * t) : ℂ)

@[simp] theorem trajectory_zero : trajectory model 0 = model.initial.m := by
  ext i j
  by_cases h : i = j <;> simp [trajectory, h]

/-- The lower off-diagonal entry is the conjugate of the upper one. -/
theorem lower_coherence (t : ℝ) :
    trajectory model t 1 0 = star (trajectory model t 0 1) := by
  have h := model.initial.psd.isHermitian.apply 1 0
  simp only [trajectory, Matrix.of_apply, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide,
    show (0 : Fin 2) ≠ 1 by decide, ite_false, star_mul, Complex.star_def,
    Complex.conj_ofReal] at ⊢
  rw [mul_comm]
  exact congrArg (fun z : ℂ => (Real.exp (-model.Γ * t) : ℂ) * z) h.symm

/-- At nonnegative times the trajectory remains a density matrix. It is a convex
combination of the initial state and its complete projective dephasing. -/
theorem trajectory_density (t : ℝ) (ht : 0 ≤ t) :
    (trajectory model t).PosSemidef ∧ (trajectory model t).trace = 1 := by
  let a := Real.exp (-model.Γ * t)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ha' : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr model.rate_pos.le) ht)
  have hmix : trajectory model t =
      a • model.initial.m + (1 - a) • qubitDephasing model.initial.m := by
    ext i j
    change (if i = j then model.initial.m i j else model.initial.m i j * (a : ℂ)) =
      a • model.initial.m i j + (1 - a) • Matrix.diagonal model.initial.m.diag i j
    by_cases h : i = j
    · simp [h, Complex.real_smul]
      ring
    · simp [h, Complex.real_smul, mul_comm]
  rw [hmix]
  refine ⟨(model.initial.psd.smul ha).add
    ((qubitDephasingCPTP.isPositive model.initial.psd).smul (sub_nonneg.mpr ha')), ?_⟩
  have htrace : (qubitDephasing model.initial.m).trace = 1 :=
    (qubitDephasingCPTP.TP model.initial.m).trans model.initial.tr'
  simp only [Matrix.trace_add, Matrix.trace_smul, model.initial.tr', htrace, Complex.real_smul,
    mul_one, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Each population equals its value at time zero. -/
theorem populations_fixed (t : ℝ) (i : Fin 2) :
    trajectory model t i i = trajectory model 0 i i := by
  simp [trajectory]

/-- The magnitude of the upper coherence decays by the real exponential factor. -/
theorem coherence_decay (t : ℝ) :
    ‖trajectory model t 0 1‖ = ‖trajectory model 0 0 1‖ * Real.exp (-model.Γ * t) := by
  rw [trajectory_zero]
  change ‖model.initial.m 0 1 * (Real.exp (-model.Γ * t) : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- The half-unit initial bound gives a strict coherence threshold. The estimate holds
for every positive tolerance, including the regime `ε < 1 / 2`. -/
theorem coherence_below {ε t : ℝ} (hε : 0 < ε)
    (h₀ : ‖trajectory model 0 0 1‖ ≤ 1 / 2)
    (ht : (1 / model.Γ) * Real.log (1 / (2 * ε)) < t) :
    ‖trajectory model t 0 1‖ < ε := by
  have htime : Real.log (1 / (2 * ε)) < model.Γ * t := by
    rw [one_div_mul_eq_div] at ht
    simpa only [mul_comm t model.Γ] using (div_lt_iff₀ model.rate_pos).mp ht
  have hlog : -model.Γ * t < Real.log (2 * ε) := by
    rw [one_div, Real.log_inv] at htime
    linarith only [htime, neg_mul model.Γ t]
  have hexp : Real.exp (-model.Γ * t) < 2 * ε := by
    have hpos : 0 < 2 * ε := by positivity
    simpa only [Real.exp_log hpos] using Real.exp_lt_exp.mpr hlog
  rw [coherence_decay]
  calc
    _ ≤ (1 / 2) * Real.exp (-model.Γ * t) :=
      mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le
    _ < ε := by linarith only [hexp]

/-- The matrix converges entrywise to its pinched initial value. The limiting map is
`Unification.Physlib.qubitDephasing`, which keeps exactly the diagonal entries. -/
theorem tends_to_pinched :
    Tendsto (trajectory model) atTop (𝓝 (qubitDephasing (trajectory model 0))) := by
  rw [trajectory_zero]
  have hdecay : Tendsto (fun t : ℝ => (Real.exp (-model.Γ * t) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp
        (Synchrony.CoupledPair.exp_neg_tendsto model.rate_pos)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : i = j
  · simp [trajectory, qubitDephasing, h]
  · simpa [trajectory, qubitDephasing, Matrix.diagonal_apply, h] using
      hdecay.const_mul (model.initial.m i j)

/-- The upper coherence solves the pure-dephasing rate equation. -/
theorem hasDerivAt_coherence (t : ℝ) :
    HasDerivAt (fun s : ℝ => trajectory model s 0 1)
      (-(model.Γ : ℂ) * trajectory model t 0 1) t := by
  have h := (((hasDerivAt_id t).const_mul (-model.Γ)).exp.ofReal_comp).const_mul
    (model.initial.m 0 1)
  change HasDerivAt (fun s : ℝ => model.initial.m 0 1 * (Real.exp (-model.Γ * s) : ℂ))
    (-(model.Γ : ℂ) * (model.initial.m 0 1 * (Real.exp (-model.Γ * t) : ℂ))) t
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- Initially nonzero coherence remains nonzero at every finite time.

Reading: the diagonal record forms asymptotically. At each finite time the whole retains
coherence, and the pinched record describes its populations. See `Pinching` for the
projective record operation and `tends_to_pinched` for the limit in this model. -/
theorem never_exactly_diagonal (h₀ : trajectory model 0 0 1 ≠ 0) (t : ℝ) :
    trajectory model t 0 1 ≠ 0 := by
  rw [trajectory_zero] at h₀
  change model.initial.m 0 1 * (Real.exp (-model.Γ * t) : ℂ) ≠ 0
  exact mul_ne_zero h₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

end Unification.DephasingRecord

#print axioms Unification.DephasingRecord.trajectory_zero
#print axioms Unification.DephasingRecord.lower_coherence
#print axioms Unification.DephasingRecord.trajectory_density
#print axioms Unification.DephasingRecord.populations_fixed
#print axioms Unification.DephasingRecord.coherence_decay
#print axioms Unification.DephasingRecord.coherence_below
#print axioms Unification.DephasingRecord.tends_to_pinched
#print axioms Unification.DephasingRecord.hasDerivAt_coherence
#print axioms Unification.DephasingRecord.never_exactly_diagonal
