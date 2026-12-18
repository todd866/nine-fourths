import Unification.HilbertHydrodynamics.ResonantGate

/-!
# A weighted estimate for one scattering site

The two directions carry complementary weights. Propagation down the
outgoing channel and up the incoming channel lowers the weighted sum.
A small lossless mixer can spend at most half the resulting decrease.
-/

noncomputable section
namespace HilbertSpine.Chain
open Scattering

def w (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

def gap (j : ℕ) := w j - w (j+1)

theorem w_pos (j : ℕ) : 0 < w j := by
  unfold w
  positivity

theorem w_le (j : ℕ) : w j ≤ 1 := by
  unfold w
  exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem w_zero : w 0 = 1 := by simp [w]

theorem gap_pos (j : ℕ) : 0 < gap j := by
  unfold gap w
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  exact lt_add_of_pos_right _ zero_lt_one

theorem scatter_bound (j : ℕ) (z a b : ℂ) (hz : ‖z‖ ≤ gap j / 12) :
    w (j+1) * ‖(mix z (a,b)).1‖^2 + (3-w j) * ‖(mix z (a,b)).2‖^2 +
      gap j / 2 * (‖a‖^2 + ‖b‖^2) ≤ w j * ‖a‖^2 + (3-w (j+1)) * ‖b‖^2 := by
  have small : ‖z‖ ≤ 1 := by
    unfold gap at hz
    linarith only [hz, w_le j, w_pos (j+1)]
  have lower : 1 ≤ scale z := by
    rw [← sq_le_sq₀ zero_le_one (scale_pos z).le, one_pow, scale_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have upper : ‖(mix z (a,b)).2‖ ≤ ‖z‖ * ‖a‖ + ‖b‖ := by
    change ‖(z*a+b) / (scale z : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (scale_pos z).le]
    refine (div_le_self (norm_nonneg _) lower).trans ?_
    simpa only [norm_mul] using norm_add_le (z*a) b
  have cost : ‖(mix z (a,b)).2‖^2 - ‖b‖^2 ≤ 2 * ‖z‖ * (‖a‖^2 + ‖b‖^2) := by
    have hsq : ‖z‖^2 ≤ ‖z‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) small
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) upper 2
    have h₂ := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖a‖)
    have h₃ := mul_nonneg (norm_nonneg z) (sq_nonneg (‖a‖ - ‖b‖))
    have h₄ := mul_nonneg (norm_nonneg z) (sq_nonneg ‖b‖)
    linear_combination h₁ + h₂ + h₃ + h₄
  let d := 3 - w j - w (j+1)
  have hd : 0 ≤ d := by unfold d; linarith only [w_le j, w_le (j+1)]
  have hd' : d ≤ 3 := by unfold d; linarith only [w_pos j, w_pos (j+1)]
  have transfer : d * (‖(mix z (a,b)).2‖^2 - ‖b‖^2) ≤ gap j / 2 * (‖a‖^2 + ‖b‖^2) := by
    calc
      _ ≤ d * (2 * ‖z‖ * (‖a‖^2 + ‖b‖^2)) := mul_le_mul_of_nonneg_left cost hd
      _ ≤ 3 * (2 * ‖z‖ * (‖a‖^2 + ‖b‖^2)) := mul_le_mul_of_nonneg_right hd' (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hz]) (by positivity)
  have conserved : ‖(mix z (a,b)).1‖^2 + ‖(mix z (a,b)).2‖^2 = ‖a‖^2 + ‖b‖^2 :=
    balance z (a,b)
  unfold d gap at transfer
  unfold gap
  linear_combination transfer + w (j+1) * conserved

end HilbertSpine.Chain

#print axioms HilbertSpine.Chain.w_pos
#print axioms HilbertSpine.Chain.w_le
#print axioms HilbertSpine.Chain.w_zero
#print axioms HilbertSpine.Chain.gap_pos
#print axioms HilbertSpine.Chain.scatter_bound
