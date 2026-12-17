import Unification.ChainSignal

/-!
# What the identity of a requested outcome adds

At a fixed start each task j has two potential values, retaining the
current environment or drawing a fresh one. Absorb any nonnegative
request weights into both values. Give the request either before or
after the intervention. No information about the realised future is
used in making the choice.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset Anthro.Price
variable {J I : Type*} (t : Finset J) (x y : J → ℝ)

/-- Total advantage of the first action on the tasks where it helps. -/
def positivePartSum := ∑ j ∈ t, max (x j - y j) 0

/-- The exact price of choosing one common action is the smaller of
the advantages sacrificed by always taking either action. -/
theorem request_gap :
    (∑ j ∈ t, max (x j) (y j)) - max (∑ j ∈ t, x j) (∑ j ∈ t, y j) =
    min (positivePartSum t x y) (positivePartSum t y x) := by
  have h (a b : J → ℝ) :
      (∑ j ∈ t, max (a j) (b j)) - (∑ j ∈ t, b j) = positivePartSum t a b := by
    rw [← sum_sub_distrib, positivePartSum]
    refine sum_congr rfl (fun i _ => ?_)
    rcases le_total (a i) (b i) with hi|hi
    · rw [max_eq_right hi, sub_self, max_eq_right (sub_nonpos.mpr hi)]
    · rw [max_eq_left hi, max_eq_left (sub_nonneg.mpr hi)]
  rw [← h x y, ← h y x]
  have comm : (∑ j ∈ t, max (y j) (x j)) = ∑ j ∈ t, max (x j) (y j) :=
    sum_congr rfl fun j _ => max_comm _ _
  rw [comm]
  rcases le_total (∑ j ∈ t, x j) (∑ j ∈ t, y j) with hxy|hxy
  · rw [max_eq_right hxy, min_eq_left (sub_le_sub_left hxy _)]
  · rw [max_eq_left hxy, min_eq_right (sub_le_sub_left hxy _)]

/-- A positive aggregate advantage on favourable tasks requires a
strictly favourable task in the support. -/
theorem positivePartSum_pos :
    0 < positivePartSum t x y ↔ ∃ j ∈ t, y j < x j := by
  constructor
  · intro h
    by_contra! none
    have zero : positivePartSum t x y = 0 :=
      sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr (none i hi))
    exact h.ne' zero
  · rintro ⟨j,hj,win⟩
    exact sum_pos' (fun i _ => le_max_right _ _) ⟨j,hj,
      (sub_pos.mpr win).trans_le (le_max_left _ _)⟩

/-- Knowing the request before acting has positive value exactly when
there are tasks with strictly opposite preferred actions. -/
theorem request_useful :
    max (∑ j ∈ t, x j) (∑ j ∈ t, y j) < (∑ j ∈ t, max (x j) (y j)) ↔
    (∃ j ∈ t, y j < x j) ∧ (∃ j ∈ t, x j < y j) := by
  rw [← sub_pos, request_gap, lt_min_iff, positivePartSum_pos, positivePartSum_pos]

/-- The average over the free directions distributes over a finite
list of exit probabilities. -/
theorem mean_pooled (s : Finset I) (q : I → ℝ) (f : J → I → ℝ) :
    wMean s q (fun k => ∑ j ∈ t, f j k) = ∑ j ∈ t, wMean s q (f j) := by
    simp only [wMean, mul_sum]
    exact sum_comm

/-- Any single policy for all labels obtains exactly their sum when
the task is pooled. In the folding example the target exits are disjoint. -/
theorem keep_pooled (s : Finset I) (q b : I → ℝ) (f : J → I → ℝ) (i : I) :
    keepValue s q (fun k => ∑ j ∈ t, f j k) b i =
      ∑ j ∈ t, keepValue s q (f j) b i := by
  unfold keepValue
  rw [mean_pooled t s q f, mul_sum, mul_sum, sum_add_distrib]

/-- Swapping the requested order of decisions has the same gap as
combining all target probabilities before a keep-or-redraw decision. -/
theorem requested_keep_gap (s : Finset I) (q : I → ℝ) (f : J → I → ℝ) (i : I) :
    (∑ j ∈ t, max (f j i) (wMean s q (f j))) -
        max (∑ j ∈ t, f j i) (wMean s q (fun k => ∑ j ∈ t, f j k)) =
      min (positivePartSum t (fun j => f j i) (fun j => wMean s q (f j)))
          (positivePartSum t (fun j => wMean s q (f j)) (fun j => f j i)) := by
  rw [mean_pooled t s q f]
  exact request_gap t (fun j => f j i) (fun j => wMean s q (f j))

end
end Unification.CellBio.Folding
