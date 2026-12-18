import Unification.ChannelBound
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The two-sided cubical shift

A point is a sequence of points of the d-dimensional unit cube indexed by
the integers.
Reading each coordinate as a real number preserves the entire sequence.
The resulting upper bound also applies to systems admitting an equivariant
map into this shift with countable fibres.
-/

noncomputable section
namespace Unification.ChannelBound

open MeanDimension
open scoped ENNReal

abbrev CubeRecord (d : ℕ) := ℤ → Fin d → Set.Icc (0 : ℝ) 1

/-- A compatible metric for the product topology. -/
abbrev cubeMetric (d : ℕ) : MetricSpace (CubeRecord d) :=
  TopologicalSpace.metrizableSpaceMetric (CubeRecord d)

def cubeShift (d : ℕ) (x : CubeRecord d) : CubeRecord d := fun j => x (j + 1)

theorem cubeShift_continuous (d : ℕ) : Continuous (cubeShift d) :=
  continuous_pi fun j => continuous_apply (j + 1)

/-- A countable-fibre equivariant encoding into the cubical shift bounds mean dimension. -/
theorem cube_factor_bound {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X}
    {d : ℕ} (f : X → CubeRecord d) (hT : Continuous T) (hf : Continuous f)
    (he : Function.Semiconj f T (cubeShift d)) (hc : ∀ z, {x | f x = z}.Countable) :
    mdim T ≤ (d : ℝ≥0∞) := by
  let R (j : ℤ) (x : X) (i : Fin d) := (f x j i).val
  refine countable_record_bound (R := R) hT ?_ ?_ ?_
  · intro j
    exact continuous_pi fun i =>
      ((continuous_apply i).comp ((continuous_apply j).comp hf)).subtype_val
  · intro j x
    unfold R
    rw [he x]
    rfl
  · intro x
    refine (hc (f x)).mono ?_
    intro y hy
    funext j i
    exact Subtype.ext (congrFun (hy j) i).symm

/-- The full two-sided shift on d real coordinates per tick has mean dimension at most d. -/
theorem cube_mdim_le (d : ℕ) :
    @mdim (CubeRecord d) (cubeMetric d) (cubeShift d) ≤ (d : ℝ≥0∞) := by
  let _ : MetricSpace (CubeRecord d) := cubeMetric d
  refine cube_factor_bound (d := d) id (cubeShift_continuous d) continuous_id (fun _ => rfl) ?_
  intro z
  exact Set.countable_singleton z

end Unification.ChannelBound

#print axioms Unification.ChannelBound.cubeShift_continuous
#print axioms Unification.ChannelBound.cube_factor_bound
#print axioms Unification.ChannelBound.cube_mdim_le
