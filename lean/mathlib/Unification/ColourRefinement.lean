import Unification.ColouredCover
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Refinement along a finite orbit segment

Intersect a base set with one pullback at each time. A point in the
intersection determines each choice because that time's pieces are
disjoint. Consequently the original colour still determines at most
one refined set through any point.
-/

namespace Unification.ChannelBound

/-- Refining a coloured cover at each of the first n iterates preserves its overlap bound. -/
theorem refine_cover {X : Type} [MetricSpace X] [CompactSpace X] {A : Type} {m n : ℕ}
    (T : X → X) (hT : Continuous T) (δ : ℝ) (B : A → Set X) (c : A → Fin m)
    (ho : ∀ a, IsOpen (B a)) (hc : ∀ x, ∃ a, x ∈ B a)
    (hd : ∀ a b, c a = c b → ∀ x, x ∈ B a → x ∈ B b → a = b)
    (split : ∀ a, ∀ j : Fin n, ∃ U : Finset (Set X),
      (∀ V ∈ U, IsOpen V ∧ Metric.diam V < δ) ∧
      (∀ x ∈ B a, ∃ V ∈ U, T^[j.val] x ∈ V) ∧
      (∀ V ∈ U, ∀ W ∈ U, ∀ x, x ∈ V → x ∈ W → V = W)) :
    ∃ V : Finset (Set X), (∀ W ∈ V, IsOpen W ∧ ∀ j < n, Metric.diam (T^[j] '' W) < δ) ∧
      (∀ x, ∃ W ∈ V, x ∈ W) ∧ ∀ x, Set.ncard {W ∈ V | x ∈ W} ≤ m := by
  classical
  let U a j := Classical.choose (split a j)
  have hu (a : A) (j : Fin n) := Classical.choose_spec (split a j)
  let I := Σ a : A, (j : Fin n) → {V : Set X // V ∈ U a j}
  let piece (i : I) := B i.1 ∩ ⋂ j : Fin n, T^[j.val] ⁻¹' (i.2 j).val
  refine extract_cover piece (fun i => c i.1) ?_ ?_ ?_
    (fun W => ∀ j < n, Metric.diam (T^[j] '' W) < δ) ?_
  · intro i
    exact (ho i.1).inter (isOpen_iInter_of_finite fun j =>
      ((hu i.1 j).1 _ (i.2 j).property).1.preimage (hT.iterate j.val))
  · intro x
    obtain ⟨a, ha⟩ := hc x
    have hex (j : Fin n) : ∃ V ∈ U a j, T^[j.val] x ∈ V := (hu a j).2.1 x ha
    let f (j : Fin n) : {V : Set X // V ∈ U a j} :=
      ⟨Classical.choose (hex j), (Classical.choose_spec (hex j)).1⟩
    exact ⟨⟨a, f⟩, ha, Set.mem_iInter.mpr (fun j => (Classical.choose_spec (hex j)).2)⟩
  · rintro ⟨a, f⟩ ⟨b, g⟩ he x hx hy
    have hab : a = b := hd a b he x hx.1 hy.1
    subst b
    have hfg : f = g := by
      funext j
      apply Subtype.ext
      exact (hu a j).2.2 _ (f j).property _ (g j).property (T^[j.val] x)
        (Set.mem_iInter.mp hx.2 j) (Set.mem_iInter.mp hy.2 j)
    cases hfg
    rfl
  · intro i j hj
    let k : Fin n := ⟨j, hj⟩
    have sub : T^[j] '' piece i ⊆ (i.2 k).val := by
      rintro _ ⟨x, hx, rfl⟩
      exact Set.mem_iInter.mp hx.2 k
    have bounded := isCompact_univ.isBounded.subset (Set.subset_univ (i.2 k).val)
    exact (Metric.diam_mono sub bounded).trans_lt ((hu i.1 k).1 _ (i.2 k).property).2

end Unification.ChannelBound

#print axioms Unification.ChannelBound.refine_cover
