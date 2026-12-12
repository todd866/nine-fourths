import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic

/-! # When composition of physical scale changes forces logarithmic rates

A candidate rate at dimensionless scale x is measured relative to unit scale.
If applying two independent dilations adds their rates and the rate is continuous
on positive scales, calibration at any positive scale other than one determines
the rate at every positive scale.
-/

namespace Unification.ClockScaleComposition

/-- The rate assigned to two successive changes of scale equals the sum of their rates. -/
def AdditiveUnderDilation (rate : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → rate (x * y) = rate x + rate y

theorem rate_eq_log {rate : ℝ → ℝ} (hc : ContinuousOn rate (Set.Ioi 0))
    (hm : AdditiveUnderDilation rate) {x : ℝ} (hx : 0 < x) :
    rate x = rate (Real.exp 1) * Real.log x := by
  let f : ℝ →+ ℝ := {
    toFun := fun u => rate (Real.exp u)
    map_zero' := by
      have he := hm 1 1 one_pos one_pos
      simp only [one_mul] at he
      simpa using (show rate 1 = 0 by linarith)
    map_add' := fun u v => by
      rw [Real.exp_add, hm _ _ (Real.exp_pos u) (Real.exp_pos v)] }
  have hf : Continuous f := hc.comp_continuous Real.continuous_exp (fun u => Real.exp_pos u)
  have h := map_real_smul f hf (Real.log x) 1
  change rate (Real.exp (Real.log x * 1)) = Real.log x * rate (Real.exp 1) at h
  simpa [Real.exp_log hx, mul_comm] using h

theorem logRate_composes (c : ℝ) : AdditiveUnderDilation (fun x => c * Real.log x) := by
  intro x y hx hy
  dsimp only
  rw [Real.log_mul hx.ne' hy.ne', mul_add]

/-- For a continuous dilation-additive rate nonzero at two, the ratio at any
positive scale to the rate at two equals the corresponding logarithm ratio. -/
theorem rate_ratio_at_two {rate : ℝ → ℝ} (hc : ContinuousOn rate (Set.Ioi 0))
    (hm : AdditiveUnderDilation rate) (h₂ : rate 2 ≠ 0) {x : ℝ} (hx : 0 < x) :
    rate x / rate 2 = Real.log x / Real.log 2 := by
  have htwo := rate_eq_log hc hm (x := 2) (by norm_num)
  have he : rate (Real.exp 1) ≠ 0 := by
    intro hz
    exact h₂ (by rw [htwo, hz, zero_mul])
  rw [rate_eq_log hc hm hx, htwo, mul_div_mul_left _ _ he]

/-- If the rate is continuous and dilation-additive on positive scales and
`rate 2 ≠ 0`, then `rate 3 / rate 2` equals log 3 / log 2. -/
theorem three_two_ratio {rate : ℝ → ℝ} (hc : ContinuousOn rate (Set.Ioi 0))
    (hm : AdditiveUnderDilation rate) (h₂ : rate 2 ≠ 0) :
    rate 3 / rate 2 = Real.log 3 / Real.log 2 :=
  rate_ratio_at_two hc hm h₂ (by norm_num)

/-- Doubling twice and then composing with three gives two further physical rate checks. -/
theorem composite_mode_checks {rate : ℝ → ℝ} (hm : AdditiveUnderDilation rate) :
    rate 4 = 2 * rate 2 ∧ rate 6 = rate 2 + rate 3 := by
  constructor
  · rw [show (4 : ℝ) = 2 * 2 by norm_num, hm 2 2 (by norm_num) (by norm_num), two_mul]
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, hm 2 3 (by norm_num) (by norm_num)]

end Unification.ClockScaleComposition

#print axioms Unification.ClockScaleComposition.rate_eq_log
#print axioms Unification.ClockScaleComposition.logRate_composes
#print axioms Unification.ClockScaleComposition.rate_ratio_at_two
#print axioms Unification.ClockScaleComposition.three_two_ratio
#print axioms Unification.ClockScaleComposition.composite_mode_checks
