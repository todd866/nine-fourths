import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Identifying a quadratic trap from its point response

The analytic argument uses Fourier uniqueness to recover the point heat kernel,
then the small-time expansion of Mehler's formula to compare coefficients.
This module takes those coefficient equalities as hypotheses and proves their
algebraic implications for the dimension, trap frequencies, detector position,
uniform shift, and gain. Coordinates are orthogonal principal axes and the time
and kinetic units are fixed. -/

namespace Unification.WeilTrapRigidity

/-- The logarithmic singularity of a point probe has coefficient minus half the dimension. -/
theorem dimension_of_log_coefficient (d : ℕ) (h : -(d : ℝ) / 2 = -1) : d = 2 := by
  have hd : (d : ℝ) = 2 := by linarith
  exact_mod_cast hd

/-- The second and fourth frequency moments determine both principal frequencies here. -/
theorem frequencies_of_moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₂ : a ^ 2 + b ^ 2 = 2) (h₄ : a ^ 4 + b ^ 4 = 2) :
    a = 1 ∧ b = 1 := by
  have hsum : (a ^ 2 - 1) ^ 2 + (b ^ 2 - 1) ^ 2 = 0 := by nlinarith
  have h₁ : (a ^ 2 - 1) ^ 2 = 0 := by linarith [sq_nonneg (b ^ 2 - 1), sq_nonneg (a ^ 2 - 1)]
  have h₂' : (b ^ 2 - 1) ^ 2 = 0 := by linarith
  have hA : a ^ 2 = 1 := by linarith [sq_eq_zero_iff.mp h₁]
  have hB : b ^ 2 = 1 := by linarith [sq_eq_zero_iff.mp h₂']
  constructor
  · rcases sq_eq_one_iff.mp hA with h | h <;> linarith
  · rcases sq_eq_one_iff.mp hB with h | h <;> linarith

/-- Errors in the two extracted frequency moments bound the squared deviations
of both squared frequencies. The hypotheses concern the moments themselves. -/
theorem frequency_deviation_bound {a b ε₂ ε₄ : ℝ}
    (h₂ : |a ^ 2 + b ^ 2 - 2| ≤ ε₂) (h₄ : |a ^ 4 + b ^ 4 - 2| ≤ ε₄) :
    (a ^ 2 - 1) ^ 2 + (b ^ 2 - 1) ^ 2 ≤ ε₄ + 2 * ε₂ := by
  nlinarith [(abs_le.mp h₂).1, (abs_le.mp h₄).2]

/-- In the plane, matching the leading gain and the first four log-kernel
coefficients fixes the trap and its point probe. -/
theorem parameters_of_mehler_coefficients {a b x y c A : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hgain : A / (2 * Real.pi) = 1 / 2)
    (h₁ : c - (a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2) / 2 = 1 / 2)
    (h₂ : -(a ^ 2 + b ^ 2) / 12 = -(1 / 6))
    (h₃ : (a ^ 4 * x ^ 2 + b ^ 4 * y ^ 2) / 24 = 0)
    (h₄ : (a ^ 4 + b ^ 4) / 360 = 1 / 180) :
    a = 1 ∧ b = 1 ∧ x = 0 ∧ y = 0 ∧ c = 1 / 2 ∧ A = Real.pi := by
  obtain ⟨rfl, rfl⟩ := frequencies_of_moments ha hb (by linarith) (by linarith)
  norm_num at h₃ h₁
  have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  have hshift : c = 1 / 2 := by linarith
  have hg := (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)).mp hgain
  exact ⟨rfl, rfl, sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, hshift, by linarith⟩

end Unification.WeilTrapRigidity
