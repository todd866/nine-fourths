import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Harmonic selection from a single real cubic input

Writing the input as the real quadrature `w + w⁻¹` on the unit circle forces
four harmonics with coefficients 1, 3, 3, 1. A resonator of linewidth 1/4
selects the first or third positive harmonic at the two indicated tunings.
The margins below include the entire pair of counter-rotating harmonics.
-/

namespace Unification.CubicClockSelection

/-- Four Fourier coefficients of a cubed real quadrature, for any nonzero phase. -/
theorem cubic_expansion (w : ℂ) (hw : w ≠ 0) :
    (w + w⁻¹) ^ 3 = w ^ 3 + 3 * w + 3 * w⁻¹ + (w⁻¹) ^ 3 := by
  field_simp
  ring

/-- Region where the positive third harmonic beats a fundamental of amplitude 3.
This two-coefficient condition alone does not control the negative harmonics. -/
theorem positive_tone_power_comparison (γ Ω : ℝ) :
    γ ^ 2 + (Ω - 1) ^ 2 > 9 * (γ ^ 2 + (Ω - 3) ^ 2) ↔
    (Ω - 13 / 4) ^ 2 + γ ^ 2 < 9 / 16 := by
  constructor <;> intro h <;> nlinarith

/-- Complex steady coefficient for an input harmonic of amplitude a, with linewidth 1/4. -/
noncomputable def coefficient (Ω k a : ℝ) : ℂ :=
  (a : ℂ) / (1 / 4 + ((k - Ω : ℝ) : ℂ) * Complex.I)

theorem coefficient_power (Ω k a : ℝ) :
    ‖coefficient Ω k a‖ ^ 2 = a ^ 2 / ((1 / 4 : ℝ) ^ 2 + (k - Ω) ^ 2) := by
  rw [Complex.sq_norm, coefficient, Complex.normSq_div]
  simp [Complex.normSq_apply, pow_two]

private theorem upper {Ω k a q : ℝ} (hq : 0 ≤ q)
    (h : a ^ 2 / ((1 / 4 : ℝ) ^ 2 + (k - Ω) ^ 2) < q ^ 2) :
    ‖coefficient Ω k a‖ < q :=
  (sq_lt_sq₀ (norm_nonneg _) hq).mp ((coefficient_power Ω k a).trans_lt h)

private theorem on_resonance (Ω a : ℝ) (ha : 0 ≤ a) :
    ‖coefficient Ω Ω a‖ = 4 * a := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 4 * a)).mp
  rw [coefficient_power]
  ring

/-- Margin at the first harmonic after charging all three remaining components. -/
theorem first_margin :
    39 / 4 + (‖coefficient 1 3 1‖ + ‖coefficient 1 (-1) 3‖ + ‖coefficient 1 (-3) 1‖) <
      ‖coefficient 1 1 3‖ := by
  rw [on_resonance 1 3 (by norm_num)]
  linarith [upper (Ω := 1) (k := 3) (a := 1) (q := 1/2) (by norm_num) (by norm_num),
    upper (Ω := 1) (k := -1) (a := 3) (q := 3/2) (by norm_num) (by norm_num),
    upper (Ω := 1) (k := -3) (a := 1) (q := 1/4) (by norm_num) (by norm_num)]

/-- Margin at the third harmonic, including leakage from both fundamental components. -/
theorem third_margin :
    19 / 12 + (‖coefficient 3 1 3‖ + ‖coefficient 3 (-1) 3‖ + ‖coefficient 3 (-3) 1‖) <
      ‖coefficient 3 3 1‖ := by
  rw [on_resonance 3 1 (by norm_num)]
  linarith [upper (Ω := 3) (k := 1) (a := 3) (q := 3/2) (by norm_num) (by norm_num),
    upper (Ω := 3) (k := -1) (a := 3) (q := 3/4) (by norm_num) (by norm_num),
    upper (Ω := 3) (k := -3) (a := 1) (q := 1/6) (by norm_num) (by norm_num)]

/-- Four-mode response written on the circle, with negative harmonics as inverse powers. -/
noncomputable def response (Ω : ℝ) (w : ℂ) : ℂ :=
  coefficient Ω 1 3 * w + coefficient Ω 3 1 * w ^ 3 +
  coefficient Ω (-1) 3 * w⁻¹ + coefficient Ω (-3) 1 * (w⁻¹) ^ 3

private theorem four_term_bound (a b c d : ℂ) :
    ‖a‖ ≤ ‖a + b + c + d‖ + (‖b‖ + ‖c‖ + ‖d‖) := by
  calc
    ‖a‖ = ‖(a + b + c + d) - (b + c + d)‖ := by congr 1; ring
    _ ≤ ‖a + b + c + d‖ + ‖b + c + d‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [norm_add_le b c, norm_add_le (b + c) d]

/-- These lower bounds hold at every phase, including phases of destructive interference. -/
theorem response_margins (w : ℂ) (hw : ‖w‖ = 1) :
    39 / 4 < ‖response 1 w‖ ∧ 19 / 12 < ‖response 3 w‖ := by
  constructor
  · have hb := four_term_bound (coefficient 1 1 3 * w) (coefficient 1 3 1 * w ^ 3)
      (coefficient 1 (-1) 3 * w⁻¹) (coefficient 1 (-3) 1 * (w⁻¹) ^ 3)
    rw [← response] at hb
    simp only [norm_mul, norm_pow, norm_inv, hw, inv_one, one_pow, mul_one] at hb
    linarith [first_margin]
  · have hb := four_term_bound (coefficient 3 3 1 * w ^ 3) (coefficient 3 1 3 * w)
      (coefficient 3 (-1) 3 * w⁻¹) (coefficient 3 (-3) 1 * (w⁻¹) ^ 3)
    rw [add_comm (coefficient 3 3 1 * w ^ 3) (coefficient 3 1 3 * w)] at hb
    rw [← response] at hb
    simp only [norm_mul, norm_pow, norm_inv, hw, inv_one, one_pow, mul_one] at hb
    linarith [third_margin]

end Unification.CubicClockSelection

#print axioms Unification.CubicClockSelection.cubic_expansion
#print axioms Unification.CubicClockSelection.positive_tone_power_comparison
#print axioms Unification.CubicClockSelection.response_margins
