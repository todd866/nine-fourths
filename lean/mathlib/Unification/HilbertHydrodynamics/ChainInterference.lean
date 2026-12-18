import Unification.HilbertHydrodynamics.ResonantGate

/-!
# The phase of the first echo changes the cavity reading

With positive real reflection strength and the same nonzero port mixer
at each tick, phase one gives the strongest destructive interference.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering

def third (z h u : ℂ) :=
  (mix z ((mix z ((mix z (1, 0)).1, 0)).1, (mix h (u * (mix z (1, 0)).2, 0)).2)).1

theorem third_strict {z u : ℂ} (hz : z ≠ 0) {h : ℝ} (hh : 0 < h)
    (hu : ‖u‖ = 1) (hne : u ≠ 1) :
    ‖third z (h : ℂ) 1‖ ^ 2 < ‖third z (h : ℂ) u‖ ^ 2 := by
  let a := 1 / scale z ^ 2
  let b := h * ‖z‖ ^ 2 / (scale z * scale (h : ℂ))
  have ha : 0 < a := one_div_pos.mpr (pow_pos (scale_pos z) 2)
  have hb : 0 < b := div_pos (mul_pos hh (pow_pos (norm_pos_iff.mpr hz) 2))
    (mul_pos (scale_pos z) (scale_pos (h : ℂ)))
  have form (t : ℂ) : third z (h : ℂ) t = ((a : ℂ) - (b : ℂ) * t) / (scale z : ℂ) := by
    simp only [third, mix, a, b, mul_zero, sub_zero, mul_one, add_zero]
    push_cast
    rw [← Complex.mul_conj' z]
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    ring
  have difference : ‖(a : ℂ) - (b : ℂ) * u‖ ^ 2 - ‖(a : ℂ) - (b : ℂ) * 1‖ ^ 2 =
      a * b * ‖u - 1‖ ^ 2 := by
    have unit : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply] at unit
    simp only [mul_one, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    linear_combination (b ^ 2 - a * b) * unit
  simp only [form, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (scale_pos z).le]
  apply div_lt_div_of_pos_right _ (pow_pos (scale_pos z) 2)
  rw [← sub_pos, difference]
  exact mul_pos (mul_pos ha hb) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.third_strict
