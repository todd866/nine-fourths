import Mathlib.Algebra.BigOperators.Field
import Unification.WeilScaleLadder
import Unification.WeilOscillatorResponse

/-! # Oscillator loss under visible ladder gains

A visible gain `r = 4*b + 1` sends mode `j` to `r*j + b`. At frequency `r*ξ`,
the total loss of these modes is the original finite bank's loss at `ξ` divided by `r`.
-/

namespace Unification.WeilLadderLoss

open WeilScaleLadder WeilOscillatorResponse

private theorem loss_scale {r : ℝ} (hr : r ≠ 0) (a ξ : ℝ) :
    loss (r * a) (r * ξ) = loss a ξ / r := by
  unfold loss
  rw [div_div, show 2 * (r * ξ) ^ 2 = r ^ 2 * (2 * ξ ^ 2) by ring,
    show r * a * ((r * a) ^ 2 + (r * ξ) ^ 2) =
      r ^ 2 * (a * (a ^ 2 + ξ ^ 2) * r) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hr)

/-- For any finite set of mode indices, reindexing by `j ↦ r*j + b` and scaling the
frequency by the visible gain `r = 4*b + 1` divides the sum of losses by `r`. -/
theorem sum_loss_visible_gain (s : Finset ℕ) (b : ℕ) (ξ : ℝ) :
    let r := 4 * b + 1
    ∑ j ∈ s, loss (rate (r * j + b)) ((r : ℝ) * ξ) =
      (∑ j ∈ s, loss (visibleRate j) ξ) / (r : ℝ) := by
  intro r
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have hrate : rate (r * j + b) = (r : ℝ) * visibleRate j := by
    simp only [rate, visibleRate, r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [hrate]
  exact loss_scale (by dsimp [r]; positivity) _ _

/-- For the first `N` visible modes, the bank selected by `j ↦ r*j + b` at frequency
`r*ξ` has total loss equal to the original bank's loss at `ξ` divided by `r = 4*b + 1`. -/
theorem range_loss_visible_gain (N b : ℕ) (ξ : ℝ) :
    let r := 4 * b + 1
    ∑ j ∈ Finset.range N, loss (rate (r * j + b)) ((r : ℝ) * ξ) =
      (∑ j ∈ Finset.range N, loss (visibleRate j) ξ) / (r : ℝ) :=
  sum_loss_visible_gain (Finset.range N) b ξ

end Unification.WeilLadderLoss

#print axioms Unification.WeilLadderLoss.sum_loss_visible_gain
#print axioms Unification.WeilLadderLoss.range_loss_visible_gain
