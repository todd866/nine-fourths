import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Refinement with a pointwise overlap bound

At a given point, each base index permits exactly one choice of a piece
for each iterate. Projection to the base index is therefore injective on
the refined indices at that point. Counting the distinct open sets can
only decrease the overlap further.
-/

namespace Unification.ChannelBound

/-- The overlaps of the base cover bound those of the refined orbit cover. -/
theorem refine_order {X : Type} [MetricSpace X] [CompactSpace X] {A : Type} [Fintype A]
    {m n : ℕ} (T : X → X) (hT : Continuous T) (δ : ℝ) (B : A → Set X)
    (ho : ∀ a, IsOpen (B a)) (hc : ∀ x, ∃ a, x ∈ B a)
    (hd : ∀ x, Set.ncard {a : A | x ∈ B a} ≤ m)
    (split : ∀ a, ∀ j : Fin n, ∃ U : Finset (Set X),
      (∀ V ∈ U, IsOpen V ∧ Metric.diam V < δ) ∧
      (∀ x ∈ B a, ∃ V ∈ U, T^[j.val] x ∈ V) ∧
      (∀ V ∈ U, ∀ W ∈ U, ∀ x, x ∈ V → x ∈ W → V = W)) :
    ∃ V : Finset (Set X), (∀ W ∈ V, IsOpen W ∧ ∀ j < n, Metric.diam (T^[j] '' W) < δ) ∧
      (∀ x, ∃ W ∈ V, x ∈ W) ∧ ∀ x, Set.ncard {W ∈ V | x ∈ W} ≤ m := by
  classical
  let U a j := Classical.choose (split a j)
  have hu (a : A) (j : Fin n) := Classical.choose_spec (split a j)
  let I := Σ a : A, (j : Fin n) → ↥(U a j)
  let piece (i : I) := B i.1 ∩ ⋂ j : Fin n, T^[j.val] ⁻¹' (i.2 j).val
  refine ⟨Finset.univ.image piece, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
    refine ⟨(ho i.1).inter (isOpen_iInter_of_finite fun j =>
      ((hu i.1 j).1 _ (i.2 j).property).1.preimage (hT.iterate j.val)), ?_⟩
    intro j hj
    let k : Fin n := ⟨j, hj⟩
    have sub : T^[j] '' piece i ⊆ (i.2 k).val := by
      rintro _ ⟨x, hx, rfl⟩
      exact Set.mem_iInter.mp hx.2 k
    have bounded := isCompact_univ.isBounded.subset (Set.subset_univ (i.2 k).val)
    exact (Metric.diam_mono sub bounded).trans_lt ((hu i.1 k).1 _ (i.2 k).property).2
  · intro x
    obtain ⟨a, ha⟩ := hc x
    have hex (j : Fin n) : ∃ V ∈ U a j, T^[j.val] x ∈ V := (hu a j).2.1 x ha
    let f (j : Fin n) : ↥(U a j) :=
      ⟨Classical.choose (hex j), (Classical.choose_spec (hex j)).1⟩
    exact ⟨piece ⟨a, f⟩, Finset.mem_image_of_mem piece (Finset.mem_univ _),
      ha, Set.mem_iInter.mpr (fun j => (Classical.choose_spec (hex j)).2)⟩
  · intro x
    let hits : Set I := {i | x ∈ piece i}
    have inj : Set.InjOn (fun i : I => i.1) hits := by
      rintro ⟨a, f⟩ hx ⟨b, g⟩ hy he
      change a = b at he
      subst b
      have hfg : f = g := by
        funext j
        apply Subtype.ext
        exact (hu a j).2.2 _ (f j).property _ (g j).property (T^[j.val] x)
          (Set.mem_iInter.mp hx.2 j) (Set.mem_iInter.mp hy.2 j)
      cases hfg
      rfl
    have sub : ({W ∈ Finset.univ.image piece | x ∈ W} : Set (Set X)) ⊆ piece '' hits := by
      rintro W ⟨hw, hx⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨i, hx, rfl⟩
    calc
      _ ≤ (piece '' hits).ncard := Set.ncard_le_ncard sub ((Set.toFinite hits).image piece)
      _ ≤ hits.ncard := Set.ncard_image_le (Set.toFinite hits)
      _ ≤ {a : A | x ∈ B a}.ncard :=
        Set.ncard_le_ncard_of_injOn (fun i : I => i.1) (fun _ hi => hi.1) inj
      _ ≤ m := hd x

end Unification.ChannelBound

#print axioms Unification.ChannelBound.refine_order
