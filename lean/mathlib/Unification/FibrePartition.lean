import Unification.CountableFactor
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Separation.DisjointCover

/-!
# Compact partitions of the fibres suffice for the dimension comparison

At a fixed resolution give each piece a small ball and keep just the
points strictly closer to that piece than to any other. Compactness
and disjointness ensure that each piece stays inside its open set.
An empty fibre admits a partition with no pieces.
-/

namespace Unification.ChannelBound

open Set Metric MeanDimension TopologicalSpace

variable {X Y : Type} [MetricSpace X] {f : X → Y}

/-- At every positive scale each fibre is a finite disjoint union of
nonempty compact sets of diameter smaller than that scale. -/
def FibrePartitions (f : X → Y) : Prop :=
  ∀ y : Y, ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (K : Fin n → Set X),
    (∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ diam (K i) < δ) ∧
    Pairwise (fun i j => Disjoint (K i) (K j)) ∧ (⋃ i, K i) = {x | f x = y}

/-- The open neighbourhoods are disjoint in the ambient space. -/
theorem partition_split (h : FibrePartitions f) : SplitFibres f := by
  classical
  intro δ hd y
  obtain ⟨n, K, hk, hdj, hc⟩ := h y (δ / 3) (by positivity)
  choose z hz using fun i => (hk i).1
  let V (i : Fin n) := ball (z i) (δ / 3) ∩
    ⋂ j : Fin n, ⋂ (_ : i ≠ j), {x | infDist x (K i) < infDist x (K j)}
  refine ⟨Finset.univ.image V, ?_, ?_, ?_⟩
  · intro U hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hsub : V i ⊆ closedBall (z i) (δ / 3) := fun _ hx => ball_subset_closedBall hx.1
    refine ⟨isOpen_ball.inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_), ?_⟩
    · exact isOpen_lt (continuous_infDist_pt (K i)) (continuous_infDist_pt (K j))
    · exact (diam_le_of_subset_closedBall (by positivity) hsub).trans_lt (by linarith)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc.symm ▸ hx : x ∈ ⋃ i, K i)
    refine ⟨V i, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, mem_iInter₂.mpr ?_⟩
    · exact mem_ball.mpr ((dist_le_diam_of_mem (hk i).2.1.isBounded hi (hz i)).trans_lt
        (hk i).2.2)
    · intro j hij
      change infDist x (K i) < infDist x (K j)
      rw [infDist_zero_of_mem hi]
      exact ((hk j).2.1.isClosed.notMem_iff_infDist_pos (hk j).1).mp
        (fun hj => Set.disjoint_left.mp (hdj hij) hi hj)
  · intro U hu W hw x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    by_cases he : i = j
    · exact congrArg V he
    have hij : infDist x (K i) < infDist x (K j) := mem_iInter₂.mp hx.2 j he
    exact (hij.not_ge (show infDist x (K j) < infDist x (K i) from
      mem_iInter₂.mp hy.2 i (Ne.symm he)).le).elim

variable [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {T : X → X} {S : Y → Y}

theorem partition_factor_bound (hT : Continuous T) (hS : Continuous S)
    (hf : Continuous f) (he : Function.Semiconj f T S) (h : FibrePartitions f) :
    mdim T ≤ mdim S :=
  split_factor_bound hT hS hf he (partition_split h)

omit [CompactSpace Y] in
/-- A clopen refinement on each fibre gives compact pieces of arbitrarily
small ambient diameter. -/
theorem zero_dimensional_partitions (hf : Continuous f)
    (hz : ∀ y, ZeroDimensionalSpace ↥{x | f x = y}) : FibrePartitions f := by
  intro y δ hd
  let F := {x | f x = y}
  have hF : IsCompact F := (isClosed_eq hf continuous_const).isCompact
  have : CompactSpace ↥F := isCompact_iff_compactSpace.mp hF
  have : ZeroDimensionalSpace ↥F := hz y
  have hcov := IsOpenCover.of_sets (v := fun x : ↥F => ball x (δ / 3))
    (fun _ => isOpen_ball) (eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
  obtain ⟨n, W, hw, hc, hj⟩ := hcov.exists_finite_nonempty_disjoint_clopen_cover
  refine ⟨n, fun i => Subtype.val '' (W i : Set ↥F), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hne, z, hsub⟩ := hw i
    have hnon : (W i : Set ↥F).Nonempty := by
      simpa only [Set.nonempty_iff_ne_empty, ne_eq, ← SetLike.coe_set_eq, Clopens.coe_bot] using hne
    have hb : Subtype.val '' (W i : Set ↥F) ⊆ closedBall z.val (δ / 3) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (mem_ball.mp (hsub hx)).le
    exact ⟨hnon.image _, (W i).isClosed.isCompact.image continuous_subtype_val,
      (diam_le_of_subset_closedBall (by positivity) hb).trans_lt (by linarith)⟩
  · intro i j hij
    exact (disjoint_image_iff Subtype.val_injective).mpr (Clopens.coe_disjoint.mpr (hj hij))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, z, _, rfl⟩ := mem_iUnion.mp hx
      exact z.property
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ (⟨x, hx⟩ : ↥F)))
      exact mem_iUnion.mpr ⟨i, ⟨x, hx⟩, hi, rfl⟩

/-- Mean dimension cannot increase from the target to the source of a
continuous equivariant map with zero-dimensional fibres. -/
theorem zero_dimensional_factor_bound (hT : Continuous T) (hS : Continuous S)
    (hf : Continuous f) (he : Function.Semiconj f T S)
    (hz : ∀ y, ZeroDimensionalSpace ↥{x | f x = y}) : mdim T ≤ mdim S :=
  partition_factor_bound hT hS hf he (zero_dimensional_partitions hf hz)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.partition_split
#print axioms Unification.ChannelBound.partition_factor_bound
#print axioms Unification.ChannelBound.zero_dimensional_partitions
#print axioms Unification.ChannelBound.zero_dimensional_factor_bound
