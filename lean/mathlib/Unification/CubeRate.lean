import Unification.CubeRecord

/-!
# From finite cubes to the exact rate of the cubical shift

The finite cube covering inequality enters as an explicit premise.
Uniform continuity of the coordinate at zero gives one resolution
for every horizon. A block of n ticks then tests n d independent
coordinates by extending the block with zeros in both directions.
-/

noncomputable section
namespace Unification.ChannelBound

open MeanDimension
open scoped ENNReal

/-- A small finite open cover of the unit cube has order at least
the number of coordinates. The diameter condition is coordinatewise. -/
def CubeCoverLower : Prop :=
  ∀ (I : Type) [Fintype I] (U : Finset (Set (I → Set.Icc (0 : ℝ) 1))),
    IsFiniteOpenCover U →
    (∀ s ∈ U, ∀ x ∈ s, ∀ y ∈ s, ∀ i, |(x i : ℝ) - (y i : ℝ)| < 1) →
    Fintype.card I ≤ coverOrd U

def cubeBlock {n d : ℕ} (x : Fin n × Fin d → Set.Icc (0 : ℝ) 1) : CubeRecord d :=
  fun j i => if h : 0 ≤ j ∧ j.toNat < n then x (⟨j.toNat, h.2⟩, i) else 0

theorem cubeBlock_continuous (n d : ℕ) :
    Continuous (cubeBlock (n := n) (d := d)) := by
  refine continuous_pi fun j => continuous_pi fun i => ?_
  by_cases h : 0 ≤ j ∧ j.toNat < n
  · simp only [cubeBlock, dite_eq_left h]
    exact continuous_apply _
  · simp only [cubeBlock, dite_eq_right h]
    exact continuous_const

theorem cubeBlock_read {n d : ℕ} (x : Fin n × Fin d → Set.Icc (0 : ℝ) 1)
    (j : Fin n) (i : Fin d) :
    (((cubeShift d)^[j.val] (cubeBlock x)) 0 i : ℝ) = (x (j, i) : ℝ) := by
  let R (t : ℤ) (v : CubeRecord d) (r : Fin d) := (v t r : ℝ)
  have h := reading_iterate (R := R) (T := cubeShift d) (fun _ _ => rfl) 0 j.val (cubeBlock x)
  simpa [R, cubeBlock, j.isLt] using congrFun h i

/-- One scale in the source controls every coordinate of the reading. -/
theorem cube_read_scale {X : Type} [MetricSpace X] [CompactSpace X] {d : ℕ}
    {f : X → Fin d → ℝ} (hf : Continuous f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W : Set X, Metric.diam W < δ →
      ∀ x ∈ W, ∀ y ∈ W, ∀ i, |f x i - f y i| < 1 := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) 1 zero_lt_one
  refine ⟨δ, hδ, ?_⟩
  intro W hw x hx y hy i
  have hbd : Bornology.IsBounded W := isCompact_univ.isBounded.subset (Set.subset_univ _)
  have hdist := lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hx hy) hw
  rw [← Real.dist_eq]
  exact (dist_pi_lt_iff zero_lt_one).mp (hsmall hdist) i

/-- The same positive scale controls the order from below at every horizon. -/
theorem cube_order_of_lower (lower : CubeCoverLower) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      n * d ≤ @dynOrd (CubeRecord d) (cubeMetric d) (cubeShift d) n δ := by
  classical
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  let read (v : CubeRecord d) (i : Fin d) := (v 0 i : ℝ)
  have hr : Continuous read :=
    continuous_pi fun i => ((continuous_apply i).comp (continuous_apply (0 : ℤ))).subtype_val
  obtain ⟨δ, hδ, hsmall⟩ := cube_read_scale hr
  refine ⟨δ, hδ, fun n => ?_⟩
  obtain ⟨U, ho, ha, he⟩ := exists_dynOrd_eq (cubeShift_continuous d) n hδ
  let f := cubeBlock (n := n) (d := d)
  let V := U.image (fun s => f ⁻¹' s)
  have hv : IsFiniteOpenCover V := isFiniteOpenCover_preimage (cubeBlock_continuous n d) ho
  have hl : Fintype.card (Fin n × Fin d) ≤ coverOrd V := by
    apply lower _ _ hv
    intro s hs x hx y hy p
    rcases Finset.mem_image.mp hs with ⟨W, hW, rfl⟩
    rcases p with ⟨j, i⟩
    let t := (cubeShift d)^[j.val]
    have hi := hsmall (t '' W) (ha W hW j.val j.isLt)
      (t (f x)) (Set.mem_image_of_mem t hx) (t (f y)) (Set.mem_image_of_mem t hy) i
    simpa only [read, t, f, cubeBlock_read] using hi
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hl
  exact (hl.trans (coverOrd_preimage_le f U)).trans_eq he

theorem cube_mdim_eq_of_lower (lower : CubeCoverLower) (d : ℕ) :
    @mdim (CubeRecord d) (cubeMetric d) (cubeShift d) = (d : ℝ≥0∞) := by
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  refine le_antisymm (cube_mdim_le d) ?_
  obtain ⟨δ, hδ, horder⟩ := cube_order_of_lower lower d
  refine le_trans ?_ (mdimAt_le_mdim (cubeShift d) hδ)
  refine le_iInf₂ fun n hn => ?_
  have hp : 0 < n := hn
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hp.ne'))
    (Or.inl (ENNReal.natCast_ne_top n)), mul_comm, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (horder n)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.cubeBlock_continuous
#print axioms Unification.ChannelBound.cubeBlock_read
#print axioms Unification.ChannelBound.cube_read_scale
#print axioms Unification.ChannelBound.cube_order_of_lower
#print axioms Unification.ChannelBound.cube_mdim_eq_of_lower
