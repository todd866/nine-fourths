import Unification.RegistrationSpine.Relations
import SpineBridge.RecordSystem
import Mathlib.Data.Finset.Powerset

/-!
# Recoverable overlap records as a locally finite order

Use the same RecordSystem type as the spacetime bridge. The influence field
is interpreted as strict information inclusion. This gives an abstract model
of the order axioms and supplies no spacetime embedding or causal dynamics.
-/

namespace Unification.RegistrationSpine
open Relation SpineBridge

variable {I V : Type*}

theorem reach_iff_subset (A B : Finset I) :
    ReflTransGen (fun X Y : Finset I => X < Y) A B ↔ A ⊆ B := by
  constructor
  · intro h
    induction h with
    | refl => exact Finset.Subset.refl _
    | tail _ e ih => exact le_trans ih (le_of_lt e)
  · intro h
    rcases eq_or_lt_of_le (show A ≤ B from h) with e|lt
    · subst B; exact .refl
    · exact .single lt

/-- A comparison can be added without any metric on the label set. -/
def information (I : Type*) : RecordSystem (Finset I) where
  influences X Y := X < Y
  acyclic := by
    have strict {X Y : Finset I} (h : TransGen (fun a b : Finset I => a < b) X Y) : X < Y := by
      induction h with
      | single e => exact e
      | tail _ e ih => exact lt_trans ih e
    exact fun X h => (lt_irrefl X) (strict h)
  locallyFinite := by
    intro A B
    refine (Finset.finite_toSet B.powerset).subset ?_
    intro X hx
    exact Finset.mem_powerset.mpr ((reach_iff_subset X B).mp hx.2)

/-- This detector makes exactly the inclusion order observable when
all assignments are possible and labelled outcomes are retained. -/
theorem causal_iff_recover (E : PairKnowledge.Family V I) (A B : Finset I) :
    (information I).causal A B ↔
      PairKnowledge.determines E RelationOnly.pair (A : Set I) (B : Set I) := by
  rw [PairKnowledge.pair_order]
  exact reach_iff_subset A B

/-- The interval contains possible intermediate records, not elapsed ticks. -/
theorem interval_volume (B : Finset I) :
    (information I).volume ∅ B = 2 ^ B.card := by
  have eq : (information I).causalIntervalFinset ∅ B = B.powerset := by
    ext X
    rw [RecordSystem.mem_causalIntervalFinset, Finset.mem_powerset]
    exact ⟨fun h => (reach_iff_subset X B).mp h.2, fun h =>
      ⟨(reach_iff_subset ∅ X).mpr (Finset.empty_subset _), (reach_iff_subset X B).mpr h⟩⟩
  unfold RecordSystem.volume
  rw [eq, Finset.card_powerset]

end Unification.RegistrationSpine

#print axioms Unification.RegistrationSpine.reach_iff_subset
#print axioms Unification.RegistrationSpine.causal_iff_recover
#print axioms Unification.RegistrationSpine.interval_volume
