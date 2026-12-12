import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic selection by a damped resonator

The tones w and w³ are unit-amplitude inputs to a positively damped first-order
resonator. The dominant harmonic of its bounded response switches at Ω = 2.
-/

namespace Unification.ClockHarmonicSelection

open Complex

/-- Complex decay rate in the unforced equation u' = −λu. -/
def rate (γ Ω : ℝ) : ℂ := (γ : ℂ) - (Ω : ℂ) * I

/-- Unit input tone of frequency k. -/
noncomputable def tone (k t : ℝ) : ℂ := exp ((t : ℂ) * ((k : ℂ) * I))

/-- For positive damping, the steady-state coefficient for a unit-amplitude k-tone. -/
noncomputable def gain (γ Ω k : ℝ) : ℂ := ((γ : ℂ) + ((k - Ω : ℝ) : ℂ) * I)⁻¹

/-- For positive damping, the bounded particular response to both input tones. -/
noncomputable def response (γ Ω t : ℝ) : ℂ :=
  gain γ Ω 1 * tone 1 t + gain γ Ω 3 * tone 3 t

private theorem denominator_ne {γ : ℝ} (hγ : 0 < γ) (Ω k : ℝ) :
    (γ : ℂ) + ((k - Ω : ℝ) : ℂ) * I ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'
  exact hγ.ne' h'

theorem gain_ne {γ : ℝ} (hγ : 0 < γ) (Ω k : ℝ) : gain γ Ω k ≠ 0 :=
  inv_ne_zero (denominator_ne hγ Ω k)

/-- The time derivative of the frequency-`k` tone is the tone times `k * I`. -/
theorem tone_hasDerivAt (k t : ℝ) :
    HasDerivAt (tone k) (tone k t * ((k : ℂ) * I)) t := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  unfold tone
  simpa only [one_mul] using! (h.mul_const ((k : ℂ) * I)).cexp

theorem third_tone (t : ℝ) : tone 3 t = (tone 1 t) ^ 3 := by
  simp only [tone, ofReal_ofNat, ofReal_one, one_mul]
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- For positive linewidth, the gain times the sum of the mode frequency times `I`
and the decay rate equals one. -/
theorem gain_cancels {γ : ℝ} (hγ : 0 < γ) (Ω k : ℝ) :
    gain γ Ω k * (((k : ℂ) * I) + rate γ Ω) = 1 := by
  have h : (k : ℂ) * I + rate γ Ω = (γ : ℂ) + ((k - Ω : ℝ) : ℂ) * I := by
    simp only [rate, ofReal_sub]
    ring
  rw [h, gain, inv_mul_cancel₀ (denominator_ne hγ Ω k)]

/-- For positive damping, the response solves u' + (γ−iΩ)u = w+w³ at every real time. -/
theorem response_ode {γ : ℝ} (hγ : 0 < γ) (Ω t : ℝ) :
    HasDerivAt (response γ Ω)
      (tone 1 t + (tone 1 t) ^ 3 - rate γ Ω * response γ Ω t) t := by
  have h := ((tone_hasDerivAt 1 t).const_mul (gain γ Ω 1)).add
    ((tone_hasDerivAt 3 t).const_mul (gain γ Ω 3))
  have he : gain γ Ω 1 * (tone 1 t * (((1 : ℝ) : ℂ) * I)) +
      gain γ Ω 3 * (tone 3 t * (((3 : ℝ) : ℂ) * I)) =
      tone 1 t + (tone 1 t) ^ 3 - rate γ Ω * response γ Ω t := by
    unfold response
    rw [← third_tone]
    linear_combination tone 1 t * (gain_cancels hγ Ω 1) + tone 3 t * (gain_cancels hγ Ω 3)
  rw [← he]
  exact h

theorem tone_unit (k t : ℝ) : ‖tone k t‖ = 1 := by
  simp [tone, norm_exp, mul_re]

theorem response_bounded (γ Ω t : ℝ) : ‖response γ Ω t‖ ≤ ‖gain γ Ω 1‖ + ‖gain γ Ω 3‖ := by
  simpa [response, norm_mul, tone_unit] using
    norm_add_le (gain γ Ω 1 * tone 1 t) (gain γ Ω 3 * tone 3 t)

/-- An arbitrary homogeneous transient has this exact norm at time t. -/
theorem transient_norm (γ Ω t : ℝ) (c : ℂ) :
    ‖c * exp (-(t : ℂ) * rate γ Ω)‖ = ‖c‖ * Real.exp (-γ*t) := by
  rw [norm_mul, norm_exp]
  congr 2
  simp [rate, mul_re]
  ring

/-- For positive damping, the forced response with complex initial value u₀. -/
noncomputable def trajectory (γ Ω : ℝ) (u₀ : ℂ) (t : ℝ) : ℂ :=
  response γ Ω t + (u₀ - response γ Ω 0) * exp (-(t : ℂ) * rate γ Ω)

theorem trajectory_initial (γ Ω : ℝ) (u₀ : ℂ) : trajectory γ Ω u₀ 0 = u₀ := by
  simp [trajectory]

theorem trajectory_ode {γ : ℝ} (hγ : 0 < γ) (Ω : ℝ) (u₀ : ℂ) (t : ℝ) :
    HasDerivAt (trajectory γ Ω u₀)
      (tone 1 t + (tone 1 t) ^ 3 - rate γ Ω * trajectory γ Ω u₀ t) t := by
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have htrans := ((hid.neg.mul_const (rate γ Ω)).cexp).const_mul (u₀ - response γ Ω 0)
  have he : tone 1 t + tone 1 t ^ 3 - rate γ Ω * trajectory γ Ω u₀ t =
      (tone 1 t + tone 1 t ^ 3 - rate γ Ω * response γ Ω t) +
      (u₀ - response γ Ω 0) * (exp (-(t : ℂ) * rate γ Ω) * (-1 * rate γ Ω)) := by
    unfold trajectory
    ring
  rw [he]
  exact (response_ode hγ Ω t).add htrans

/-- At positive damping every initial condition has an explicitly decaying transient. -/
theorem distance_from_response (γ Ω : ℝ) (u₀ : ℂ) (t : ℝ) :
    dist (trajectory γ Ω u₀ t) (response γ Ω t) =
      ‖u₀ - response γ Ω 0‖ * Real.exp (-γ*t) := by
  rw [dist_eq_norm, trajectory, add_sub_cancel_left]
  exact transient_norm γ Ω t _

/-- The squared norm of the gain is the squared output amplitude for positive damping
and a unit-amplitude input at frequency k. -/
theorem gain_power (γ Ω k : ℝ) :
    ‖gain γ Ω k‖ ^ 2 = (γ ^ 2 + (k - Ω) ^ 2)⁻¹ := by
  rw [Complex.sq_norm, gain, normSq_inv]
  simp [normSq_apply, pow_two]

theorem third_dominates {γ : ℝ} (hγ : 0 < γ) (Ω : ℝ) :
    ‖gain γ Ω 1‖ ^ 2 < ‖gain γ Ω 3‖ ^ 2 ↔ 2 < Ω := by
  rw [gain_power, gain_power, inv_lt_inv₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem first_dominates {γ : ℝ} (hγ : 0 < γ) (Ω : ℝ) :
    ‖gain γ Ω 3‖ ^ 2 < ‖gain γ Ω 1‖ ^ 2 ↔ Ω < 2 := by
  rw [gain_power, gain_power, inv_lt_inv₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem equal_gain_iff (γ Ω : ℝ) :
    ‖gain γ Ω 1‖ ^ 2 = ‖gain γ Ω 3‖ ^ 2 ↔ Ω = 2 := by
  rw [gain_power, gain_power, inv_inj]
  constructor <;> intro h <;> nlinarith

/-- For positive damping, the response vanishes at some real time exactly at the crossover Ω = 2. -/
theorem response_zero_iff {γ : ℝ} (hγ : 0 < γ) (Ω : ℝ) :
    (∃ t : ℝ, response γ Ω t = 0) ↔ Ω = 2 := by
  let a := gain γ Ω 1
  let b := gain γ Ω 3
  have hb : b ≠ 0 := gain_ne hγ Ω 3
  have factor (t : ℝ) :
      response γ Ω t = tone 1 t * (a + b * tone 1 t ^ 2) := by
    rw [response, third_tone]
    dsimp [a, b]
    ring
  constructor
  · rintro ⟨t, ht⟩
    rw [factor, mul_eq_zero] at ht
    have he : a + b * tone 1 t ^ 2 = 0 := ht.resolve_left (Complex.exp_ne_zero _)
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left he)
    have hsize : ‖a‖ = ‖b‖ := by simpa [norm_mul, norm_pow, tone_unit] using hn
    exact (equal_gain_iff γ Ω).mp (congrArg (· ^ 2) hsize)
  · intro he
    have hsize : ‖a‖ = ‖b‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((equal_gain_iff γ Ω).mpr he)
    have hunit : ‖-a / b‖ = 1 := by
      rw [norm_div, norm_neg, hsize, div_self (norm_ne_zero_iff.mpr hb)]
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hunit
    have hh : tone 1 (θ / 2) ^ 2 = -a / b := by
      rw [← hθ, tone, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    refine ⟨θ / 2, ?_⟩
    rw [factor, hh]
    field_simp
    ring

end Unification.ClockHarmonicSelection

#print axioms Unification.ClockHarmonicSelection.response_ode
#print axioms Unification.ClockHarmonicSelection.response_bounded
#print axioms Unification.ClockHarmonicSelection.transient_norm
#print axioms Unification.ClockHarmonicSelection.gain_power
#print axioms Unification.ClockHarmonicSelection.third_dominates
#print axioms Unification.ClockHarmonicSelection.first_dominates
#print axioms Unification.ClockHarmonicSelection.response_zero_iff

#print axioms Unification.ClockHarmonicSelection.trajectory_ode
#print axioms Unification.ClockHarmonicSelection.distance_from_response
