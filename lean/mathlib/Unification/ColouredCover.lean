import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite covers with bounded overlap

If sets of the same colour are pairwise disjoint, at most one index
of each colour contributes at any point. Passing from a finite family
of indices to its distinct open sets can only reduce this count.
-/

namespace Unification.ChannelBound

/-- Extract a finite subcover preserving the property of each set and
the pointwise bound on the number of sets meeting any point. -/
theorem extract_cover {X : Type} [MetricSpace X] [CompactSpace X] {A : Type} {m : ℕ}
    (U : A → Set X) (c : A → Fin m) (ho : ∀ a, IsOpen (U a))
    (hc : ∀ x, ∃ a, x ∈ U a)
    (hd : ∀ a b, c a = c b → ∀ x, x ∈ U a → x ∈ U b → a = b)
    (P : Set X → Prop) (hp : ∀ a, P (U a)) :
    ∃ V : Finset (Set X), (∀ W ∈ V, IsOpen W ∧ P W) ∧
      (∀ x, ∃ W ∈ V, x ∈ W) ∧ ∀ x, Set.ncard {W ∈ V | x ∈ W} ≤ m := by
  classical
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr (hc x))
  refine ⟨I.image U, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨ho a, hp a⟩
  · intro x
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨U a, Finset.mem_image_of_mem U ha, hx⟩
  · intro x
    let B : Set A := {a ∈ I | x ∈ U a}
    have hB : B.Finite := I.finite_toSet.subset fun _ ha => ha.1
    have hinj : Set.InjOn c B := fun a ha b hb he => hd a b he x ha.2 hb.2
    have hsub : ({W ∈ I.image U | x ∈ W} : Set (Set X)) ⊆ U '' B := by
      rintro W ⟨hW, hx⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
    calc
      _ ≤ (U '' B).ncard := Set.ncard_le_ncard hsub (hB.image U)
      _ ≤ B.ncard := Set.ncard_image_le hB
      _ = (c '' B).ncard := hinj.ncard_image.symm
      _ ≤ m := by simpa using Set.ncard_le_card (c '' B)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.extract_cover
