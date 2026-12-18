import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the energy fraction at an empty incoming port

This scalar estimate is independent of the detector and the clock.
-/

noncomputable section
namespace HilbertSpine.Scattering

def fraction (z : ℂ) := ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)

/-- Detector errors bound errors in the fraction of energy exported. -/
theorem fraction_change (z w : ℂ) : |fraction z - fraction w| ≤ ‖z - w‖ := by
  have factor : fraction z - fraction w =
      (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    unfold fraction
    field_simp
    ring
  have bound : ‖z‖ + ‖w‖ ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖z‖ - 1/2), sq_nonneg (‖w‖ - 1/2), sq_nonneg (‖z‖ * ‖w‖)]
  refine le_trans ?_ (abs_norm_sub_norm_le z w)
  rw [factor, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖w‖),
    abs_of_nonneg (by positivity : 0 ≤ (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)),
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)

end HilbertSpine.Scattering

#print axioms HilbertSpine.Scattering.fraction_change
