import Unification.PrimeMeanDimension
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Fixed coordinate magnitudes and continuous phase encoding

The coordinate magnitudes of a single Hilbert state supply a uniform
summable bound for squared distances between all its rephasings.
A closed quarter circle can therefore carry continuous unit-interval
values in the phases while preserving every coordinate magnitude.
-/

noncomputable section
namespace Unification.PrimeTransport

open Unification.PrimeOrbitStates

/-- Coordinatewise continuity suffices on a family with fixed magnitudes. -/
theorem sphere_continuous {X : Type} [TopologicalSpace X] (x : State) (f : X → State)
    (hc : ∀ n, Continuous (fun y => f y n)) (hn : ∀ y n, ‖f y n‖ = ‖x n‖) :
    Continuous f := by
  have hsq (z : State) : HasSum (fun n => ‖z n‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) z
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hdist : Continuous (fun y : X => ‖f y - f w‖ ^ 2) := by
    have heq (y : X) : ‖f y - f w‖ ^ 2 = ∑' n, ‖f y n - f w n‖ ^ 2 :=
      (hsq (f y - f w)).tsum_eq.symm
    simp_rw [heq]
    refine continuous_tsum (f := fun n (y : X) => ‖f y n - f w n‖ ^ 2)
      (fun n => ((hc n).sub continuous_const).norm.pow 2) ((hsq x).summable.mul_left 4) ?_
    intro n y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (‖f y n‖ + ‖f w n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
      _ = 4 * ‖x n‖ ^ 2 := by rw [hn, hn]; ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), Real.sqrt_zero] using
    hdist.sqrt.continuousAt (x := w) |>.tendsto

theorem sphere_norm (x y : State) (hn : ∀ n, ‖y n‖ = ‖x n‖) : ‖y‖ = ‖x‖ := by
  have hsq (z : State) : HasSum (fun n => ‖z n‖ ^ 2) (‖z‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) z
  have hy := hsq y
  simp_rw [hn] at hy
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hy.unique (hsq x))

/-- The original value can be read from the real component of this unit phase. -/
def turn (v : Set.Icc (0 : ℝ) 1) : ℂ :=
  (v.val : ℂ) + (Real.sqrt (1 - v.val ^ 2) : ℂ) * Complex.I

theorem turn_re (v : Set.Icc (0 : ℝ) 1) : (turn v).re = v.val := by
  simp [turn]

theorem turn_unit (v : Set.Icc (0 : ℝ) 1) : ‖turn v‖ = 1 := by
  have hle : v.val ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ v.property.1 v.property.2 2
  have him : (turn v).im = Real.sqrt (1 - v.val ^ 2) := by simp [turn]
  have hsq := Complex.sq_norm_sub_sq_re (turn v)
  rw [turn_re, him, Real.sq_sqrt (sub_nonneg.mpr hle)] at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  linarith

theorem turn_continuous : Continuous turn := by
  unfold turn
  fun_prop

theorem turn_injective : Function.Injective turn := by
  intro u v h
  apply Subtype.ext
  simpa only [turn_re] using congrArg Complex.re h

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.sphere_continuous
#print axioms Unification.PrimeTransport.sphere_norm
#print axioms Unification.PrimeTransport.turn_re
#print axioms Unification.PrimeTransport.turn_unit
#print axioms Unification.PrimeTransport.turn_continuous
#print axioms Unification.PrimeTransport.turn_injective
