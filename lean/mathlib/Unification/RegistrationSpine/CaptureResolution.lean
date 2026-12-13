import Unification.RegistrationSpine.AlignmentCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Resolving high and low gates between samples

For phases linear in a configuration label, the spread of slopes bounds
the change in captured fraction. A sample at the centre of an interval
therefore excludes crossings outside the stated envelope.
-/
namespace Unification.RegistrationSpine.CaptureResolution
open AlignmentArrow AlignmentPotential Real
noncomputable section
variable {N : ℕ}

def line (ω : Fin N → ℝ) (s : ℝ) (i : Fin N) := s * ω i

theorem variation (h : 1 ≤ N) (ω : Fin N → ℝ) {D : ℝ}
    (spread : ∀ i j, |ω j - ω i| ≤ D) (s t : ℝ) :
    |orderParamSq (line ω s) - orderParamSq (line ω t)| ≤ D * |s-t| := by
  let c (a : ℝ) (i j : Fin N) := cos (line ω a j - line ω a i)
  have b (i j) : |c s i j - c t i j| ≤ D * |s-t| := by
    apply (abs_cos_sub_cos_le _ _).trans
    unfold line
    rw [show s * ω j - s * ω i - (t * ω j - t * ω i) =
        (ω j - ω i) * (s-t) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (spread i j) (abs_nonneg _)
  have p : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
  rw [← abs_of_pos (sq_pos_of_pos p),← abs_mul,mul_sub,
    ← sum_cos_sub_eq_N_sq_mul_orderParamSq h,← sum_cos_sub_eq_N_sq_mul_orderParamSq h,
    abs_of_pos (sq_pos_of_pos p)]
  change |(∑ i, ∑ j, c s i j) - ∑ i, ∑ j, c t i j| ≤ _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, D * |s-t| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => b i j)
    _ = _ := by simp [sq,mul_assoc]

theorem envelope (h : 1 ≤ N) (ω : Fin N → ℝ) {D : ℝ} (pos : 0 ≤ D)
    (spread : ∀ i j, |ω j - ω i| ≤ D) {s t r : ℝ} (dist : |s-t| ≤ r) :
    orderParamSq (line ω t) - D*r ≤ orderParamSq (line ω s) ∧
    orderParamSq (line ω s) ≤ orderParamSq (line ω t) + D*r := by
  have e := (variation h ω spread s t).trans (mul_le_mul_of_nonneg_left dist pos)
  rw [abs_le] at e
  constructor <;> linarith

end
end Unification.RegistrationSpine.CaptureResolution
#print axioms Unification.RegistrationSpine.CaptureResolution.variation
#print axioms Unification.RegistrationSpine.CaptureResolution.envelope
