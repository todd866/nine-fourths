import Unification.Anthro.Price

/-!
# Large rank changes under drift

For two observed fractions, a gap threshold strictly between zero and one
distinguishes the two opposite fixation outcomes. Bound the discrepancy before fixation by the
remaining within-line variation. The bound itself allows dependence.
-/

noncomputable section
namespace CellBio.Fungi.NeutralDrift

open Unification.Anthro.Price
variable {ι : Type*}

def gap (d x y : ℝ) : ℝ := if d ≤ x-y then 1 else 0

theorem gap_error {d x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    min d (1-d) * |gap d x y - x*(1-y)| ≤ x*(1-x) + y*(1-y) := by
  have bx := sub_nonneg.mpr hx.2
  have by' := sub_nonneg.mpr hy.2
  have hp := mul_nonneg hx.1 by'
  have hm := le_min hd.1 (sub_nonneg.mpr hd.2)
  unfold gap
  split
  next h =>
    have h₁ : x*(1-y) ≤ 1 := by nlinarith [mul_nonneg hx.1 hy.1, hx.2]
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    have h₂ := (min_le_left d (1-d)).trans h
    have h₃ : min d (1-d) ≤ x := by linarith [hy.1]
    have h₄ : min d (1-d) ≤ 1-y := by linarith [hx.2]
    nlinarith only [mul_le_mul_of_nonneg_right h₃ bx, mul_le_mul_of_nonneg_right h₄ hy.1,
      mul_nonneg hm (mul_nonneg bx hy.1)]
  next h =>
    rw [zero_sub, abs_neg, abs_of_nonneg hp]
    have h₁ : min d (1-d) ≤ 1-x+y := by linarith [min_le_right d (1-d)]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hp,
      mul_nonneg (mul_nonneg hx.1 hy.1) bx, mul_nonneg (mul_nonneg hy.1 by') bx]

theorem mean_gap_error (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    min d (1-d) * |wMean s w (fun i => gap d (x i) (y i)) -
      wMean s w (fun i => x i*(1-y i))| ≤
      wMean s w (fun i => x i*(1-x i)) + wMean s w (fun i => y i*(1-y i)) := by
  rw [← wMean_sub, ← wMean_add]
  unfold wMean
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (le_min hd.1 (sub_nonneg.mpr hd.2))) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gap_error (hx i hi) (hy i hi) hd) (hw i hi)

/-- Conditional first and second moments suffice for one neutral step. -/
theorem variation_decay (s : Finset ι) (w z : ι → ℝ) (p c : ℝ)
    (h₁ : wMean s w z = p)
    (h₂ : wMean s w (fun i => z i * z i) = p*p + c*p*(1-p)) :
    wMean s w (fun i => z i*(1-z i)) = (1-c)*p*(1-p) := by
  simp_rw [mul_sub, mul_one]
  rw [wMean_sub, h₁, h₂]
  ring

#print axioms gap_error
#print axioms mean_gap_error
#print axioms variation_decay
end CellBio.Fungi.NeutralDrift
