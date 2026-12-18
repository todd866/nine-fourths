import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Separating a countable compact fibre

Choose a common radius that avoids all distances within the fibre.
Remove the closed balls of earlier centres from each open ball.
Every fibre point stays in its first ball, and the resulting sets
are disjoint throughout the ambient space.
-/

namespace Unification.ChannelBound

open Set Metric

/-- A finite disjoint ambient open cover of a compact countable set at any scale. -/
theorem fibre_split {X : Type} [MetricSpace X] [CompactSpace X] {K : Set X}
    (hc : IsCompact K) (hk : K.Countable) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : Finset (Set X), (∀ V ∈ U, IsOpen V ∧ Metric.diam V < δ) ∧
      (∀ x ∈ K, ∃ V ∈ U, x ∈ V) ∧
      (∀ V ∈ U, ∀ W ∈ U, ∀ x, x ∈ V → x ∈ W → V = W) := by
  classical
  have hdists := (hk.prod hk).image (fun p : X × X => dist p.1 p.2)
  have hgap : ¬ (Ioo 0 (δ / 2)).Countable :=
    fun h => (not_le_of_gt (half_pos hd)) (Cardinal.Real.Ioo_countable_iff.mp h)
  obtain ⟨r, ⟨hr, hr'⟩, hav⟩ := Set.not_subset.mp (fun h => hgap (hdists.mono h))
  obtain ⟨C, hCK, hC, cover⟩ := hc.finite_cover_balls hr
  let _ : Fintype C := hC.fintype
  let rank := Fintype.equivFin C
  let piece (i : C) := ball i.val r ∩
    ⋂ j : C, ⋂ (_ : rank j < rank i), (closedBall j.val r)ᶜ
  refine ⟨Finset.univ.image piece, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    refine ⟨isOpen_ball.inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl), ?_⟩
    have sub : piece i ⊆ closedBall i.val r := fun _ hx => ball_subset_closedBall hx.1
    exact (diam_le_of_subset_closedBall hr.le sub).trans_lt (by linarith)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cover hx)
    let hits := Finset.univ.filter (fun i : C => x ∈ ball i.val r)
    have hh : hits.Nonempty :=
      ⟨⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
    obtain ⟨i, hi, hmin⟩ := hits.exists_min_image rank hh
    refine ⟨piece i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      (Finset.mem_filter.mp hi).2, Set.mem_iInter₂.mpr ?_⟩
    intro j hj hcl
    have hne : dist x j.val ≠ r := fun he => hav ⟨(x, j.val), ⟨hx, hCK j.property⟩, he⟩
    have hjb : x ∈ ball j.val r := mem_ball.mpr ((mem_closedBall.mp hcl).lt_of_ne hne)
    exact (not_le_of_gt hj) (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjb⟩))
  · intro V hV W hW x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hW
    rcases lt_trichotomy (rank i) (rank j) with hij | hij | hji
    · exact (Set.mem_iInter₂.mp hy.2 i hij (ball_subset_closedBall hx.1)).elim
    · exact congrArg piece (rank.injective hij)
    · exact (Set.mem_iInter₂.mp hx.2 j hji (ball_subset_closedBall hy.1)).elim

end Unification.ChannelBound

#print axioms Unification.ChannelBound.fibre_split
