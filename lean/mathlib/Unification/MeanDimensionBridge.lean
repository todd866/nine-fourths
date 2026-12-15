import Mathlib.Topology.Metrizable.Uniformity
import Unification.MeanDimensionFiberBound
import Unification.RecordMultiplicity

/-!
# Mean dimension and channel bounds

The mean dimension and channel developments share one definition of mean
dimension. The channel comparison uses the transport branch at `a6ce4a1`,
which includes the channel-bound branch at `6b0d044`.

| Notion | Mean dimension modules | Channel modules | Relation |
| --- | --- | --- | --- |
| Cover order | `MeanDimension.coverOrd` | `MeanDimension.coverOrd` | Definitionally equal |
| Admissible cover | `MeanDimension.IsFiniteOpenCover`, `MeanDimension.IsDynAdmissible` | Same names | Definitionally equal |
| Mean dimension | `MeanDimension.mdimAt`, `MeanDimension.mdim` | Same names | Definitionally equal |
| Cube shift | `MeanDimensionMaps.CubeShift`, `MeanDimensionMaps.cubeShift` | `ChannelBound.CubeRecord`, `ChannelBound.cubeShift` | Different carriers and metrics, conjugate by `CubeShift.homeomorphPi`. The rates are provably equal. |
| Record map | `MeanDimensionMaps.orbitRecord T g` | `fun x j => R j x` in `ChannelBound.countable_record_bound`, or `f` in `ChannelBound.cube_factor_bound` | Different interfaces. The orbit record is the cube-valued case. Its real readings are obtained by taking each coordinate's value. |
| Countable fibre | `∀ z, (f ⁻¹' {z}).Countable` in `MeanDimensionMaps.mdim_le_of_countable_to_one` | `∀ z, {x | f x = z}.Countable` in `ChannelBound.countable_factor_bound` | Definitionally equal for the same map. The channel bound's version tests fibres only at records in the image, since other fibres are empty. |

`MeanDimensionMaps.hasCoverDimLE_unitInterval_cube` supplies small open covers of order
at most the number of coordinates. The premise `ChannelBound.CubeCoverLower` instead
requires order at least that number when every pair of points in each cover member
is at distance less than one in every coordinate. The channel branch proves this
lower inequality in `ChannelBound.cube_cover_lower`. Applying
`ChannelBound.cube_order_of_lower` to that proof gives a scale at which
`n * d ≤ dynOrd` for every horizon `n`. The exact rate theorem
`ChannelBound.cube_mdim_eq` already uses the same proof. The comparison below
transports that rate to the wrapped shift once the channel sources are available.

## Overlapping results

| Channel theorem | Existing counterpart | Recommendation |
| --- | --- | --- |
| `countable_factor_bound` | `MeanDimensionMaps.mdim_le_of_countable_to_one` | Keep the latter. Pointwise semiconjugacy and equality of compositions are equivalent. |
| `cube_factor_bound` | `MeanDimensionMaps.mdim_le_of_countable_to_one_cubeShift` | Keep the latter and transport across the cube conjugacy. |
| `cubeShift_continuous` | `MeanDimensionMaps.continuous_cubeShift` | Keep the latter and use the same conjugacy. |
| `cube_mdim_le` | `MeanDimensionMaps.mdim_cubeShift_le` | Keep the latter for the general upper bound. The exact rate also uses the lower covering inequality. |
| `conjugate_rate` | `MeanDimension.mdim_eq_of_homeomorph` | Use the general conjugacy theorem. |
| `partition_factor_bound` | `MeanDimensionMaps.mdim_le_of_zeroDim_partition` | Keep the latter as the main partition formulation. The channel proof uses small relatively clopen partitions of the fibres. |

The arbitrary real-record bounds, finite-window estimates, block sampling, and
equicontinuous factor results keep their own statements.
-/

namespace Unification.MeanDimensionBridge

open MeanDimension MeanDimensionMaps MeanDimensionFlow MeanDimensionCoords RecordMultiplicity
open scoped ENNReal

/-- Proved. The raw product shift with its metrizable-space metric has the same
mean dimension as the wrapped shift. -/
theorem mdim_productShift_eq (d : ℕ) :
    @mdim (ℤ → Fin d → unitInterval)
        (TopologicalSpace.metrizableSpaceMetric (ℤ → Fin d → unitInterval))
        (fun x j => x (j + 1)) =
      mdim (cubeShift d) := by
  let _ : MetricSpace (ℤ → Fin d → unitInterval) :=
    TopologicalSpace.metrizableSpaceMetric (ℤ → Fin d → unitInterval)
  exact (mdim_eq_of_homeomorph (continuous_cubeShift d)
    (continuous_pi fun j => continuous_apply (j + 1)) (CubeShift.homeomorphPi d) rfl).symm

/-- Proved. Under the countable closed sum hypothesis, the observables whose
orbit records satisfy the multiplicity premise form a dense Gδ set. -/
theorem dense_isGδ_genericRecordMultiplicity {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {d : ℕ}
    (hlt : mdim (T : X → X) < (d : ℝ≥0∞)) (hsum : CountableClosedSumDim.{0}) :
    let S : Set C(X, Fin d → unitInterval) :=
      {f | GenericRecordMultiplicity (orbitRecord T f) (d : ℝ) (mdim (T : X → X)).toReal}
    Dense S ∧ IsGδ S := by
  have hrate : (mdim (T : X → X)).toReal < (d : ℝ) := by
    simpa using (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt) (ENNReal.natCast_ne_top d)).mpr hlt
  have hset :
      {f : C(X, Fin d → unitInterval) |
        GenericRecordMultiplicity (orbitRecord T f) (d : ℝ) (mdim (T : X → X)).toReal} =
      {f : C(X, Fin d → unitInterval) | ∀ z : CubeShift d, (orbitRecord T f ⁻¹' {z}).Finite ∧
        (orbitRecord T f ⁻¹' {z}).ncard ≤ multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal} := by
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h z
      exact ⟨h.fibre_finite z, h.fibre_ncard_le z⟩
    · intro h
      exact ⟨ENNReal.toReal_nonneg, hrate, fun z => (h z).1, fun z => (h z).2⟩
  change Dense _ ∧ IsGδ _
  rw [hset]
  exact MeanDimensionFiberBound.dense_isGδ_orbitRecord_fiber_finite_ncard_le T hmark hlt hsum

end Unification.MeanDimensionBridge
