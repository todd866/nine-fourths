import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.SymmDiff

/-!
# Joint tip activity from paired observations

A and B are ticks with a signal at the respective tips. Their symmetric
difference counts ticks with exactly one active tip. This statistic measures
complementarity. It does not determine the order of switches.
-/

open scoped symmDiff
namespace CellBio.Fungi
variable {α : Type*} [DecidableEq α]


theorem complementary_ticks (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h2
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  omega

theorem complementary_bounds {U A B : Finset α} (hA : A ⊆ U) (hB : B ⊆ U) :
    (A ∆ B).card ≤ A.card + B.card ∧
    (A ∆ B).card ≤ (U \ A).card + (U \ B).card := by
  have h := complementary_ticks A B
  have h1 := Finset.card_sdiff_add_card_eq_card hA
  have h2 := Finset.card_sdiff_add_card_eq_card hB
  have h3 := Finset.card_union_add_card_inter A B
  have h4 := Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- Same counts for each tip, opposite joint records, both upper bounds attained. -/
theorem same_counts_opposite_records :
    let U : Finset ℕ := {0, 1, 2, 3}
    let A : Finset ℕ := {0, 2}
    let B : Finset ℕ := {1, 3}
    A ⊆ U ∧ B ⊆ U ∧ A.card = 2 ∧ B.card = 2 ∧
    (A ∆ A).card = 0 ∧ (A ∆ B).card = 4 := by decide

#print axioms complementary_ticks
#print axioms complementary_bounds
#print axioms same_counts_opposite_records
end CellBio.Fungi
