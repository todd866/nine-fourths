import Unification.FoldTask

/-!
# The value of remembering a contact before a disturbance

The score of an action at a record and a later observation is its
total successful mass there. Empty groups contribute zeros. Summing
these entries allows records with very different frequencies.
-/

namespace Unification.CellBio.Folding
open Finset
noncomputable section

variable {X Y H A : Type*} [Fintype X] [Fintype H]

/-- A compressed memory attains the fully informed score precisely
when the optimal action sets intersect in every memory class at every
later observation. This allows ties and zero-mass cells. -/
theorem recall_value (write : X → Y) (score : X → H → A → ℝ)
    (best : X → H → A)
    (optimal : ∀ x h a, score x h a ≤ score x h (best x h)) :
    (∃ read : Y → H → A,
      (∑ x, ∑ h, score x h (read (write x) h)) =
        ∑ x, ∑ h, score x h (best x h)) ↔
    ∀ y h, ∃ a, ∀ x, write x = y → ∀ b, score x h b ≤ score x h a := by
  rw [← FoldTask.shared write (fun x h a => ∀ b, score x h b ≤ score x h a)]
  constructor
  · rintro ⟨read, same⟩
    refine ⟨read, fun x h b => (optimal x h b).trans ?_⟩
    by_contra bad
    have strict : (∑ i, ∑ j, score i j (read (write i) j)) <
        ∑ i, ∑ j, score i j (best i j) := by
      apply sum_lt_sum (fun i _ => sum_le_sum (fun j _ => optimal i j _))
      refine ⟨x, mem_univ _, ?_⟩
      exact sum_lt_sum (fun j _ => optimal x j _) ⟨h, mem_univ _, lt_of_not_ge bad⟩
    exact strict.ne same
  · rintro ⟨read, good⟩
    refine ⟨read, sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_⟩
    exact le_antisymm (optimal x h _) (good x h _)

/-- Finite certificate for the eight pairs of old contact maps extracted
from the six-move census. Bits 5 and 6 encode contacts 2–7 and 2–9.
Both exclusive and inclusive disjunction distinguish all pairs.
No single contact does. Exhaustiveness of the input list is a separate
enumeration check. -/
theorem recall_certificate :
    let edges : List (ℕ × ℕ) :=
      [(24777, 25613), (25155, 26369), (34070, 41046), (34330, 36954),
       (37029, 39553), (37155, 38923), (41129, 43393), (41507, 43015)]
    let splits := fun read : ℕ → Bool => edges.all fun e => read e.1 != read e.2
    splits (fun x => x.testBit 5 != x.testBit 6) = true ∧
      splits (fun x => x.testBit 5 || x.testBit 6) = true ∧
      ((List.range 16).any fun i => splits (fun x => x.testBit i)) = false := by
  decide

end
end Unification.CellBio.Folding
