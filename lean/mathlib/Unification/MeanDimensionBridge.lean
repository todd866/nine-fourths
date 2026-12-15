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

private theorem genericRecordMultiplicity_comp_embedding {X A R : Type*} {rec : X → R}
    {c k : ℝ} (h : GenericRecordMultiplicity rec c k) (e : A ↪ X) :
    GenericRecordMultiplicity (rec ∘ e) c k where
  rate_nonneg := h.rate_nonneg
  rate_lt_channels := h.rate_lt_channels
  fibre_finite r := (h.fibre_finite r).preimage_embedding e
  fibre_ncard_le r :=
    (Set.ncard_le_ncard_of_injOn (s := (rec ∘ e) ⁻¹' {r}) (t := rec ⁻¹' {r}) e
      (fun _ hx => hx) e.injective.injOn (h.fibre_finite r)).trans (h.fibre_ncard_le r)

section RecordConsequences

open Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmark : HasMarkerProperty T) {d : ℕ}
    (hlt : mdim (T : X → X) < (d : ℝ≥0∞)) (hsum : CountableClosedSumDim.{0})

include hmark hlt hsum

private theorem eventually_genericRecordMultiplicity :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _,
      GenericRecordMultiplicity (orbitRecord T f) (d : ℝ) (mdim (T : X → X)).toReal := by
  obtain ⟨hdense, hgd⟩ := dense_isGδ_genericRecordMultiplicity T hmark hlt hsum
  exact mem_residual.mpr ⟨_, Set.Subset.rfl, hgd, hdense⟩

/-- In the faithful regime, a residual set of observables has injective orbit records. -/
theorem eventually_orbitRecord_injective_of_two_mul_lt
    (h2k : 2 * (mdim (T : X → X)).toReal < (d : ℝ)) :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _, Function.Injective (orbitRecord T f) :=
  (eventually_genericRecordMultiplicity T hmark hlt hsum).mono fun _ h =>
    h.injective_of_two_mul_lt h2k

/-- For a residual set of observables, every state has a finite, bounded collision class. -/
theorem eventually_orbitRecord_collisionClass_by_state_le :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _, ∀ x : X,
      {y : X | (CodesFromCollisions.collisionKernel (orbitRecord T f)).r x y}.Finite ∧
        {y : X | (CodesFromCollisions.collisionKernel (orbitRecord T f)).r x y}.ncard ≤
          multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal :=
  (eventually_genericRecordMultiplicity T hmark hlt hsum).mono fun _ h x =>
    h.collisionClass_by_state_le x

/-- For a residual set of observables, every class in the collision quotient is finite and
obeys the multiplicity bound. -/
theorem eventually_orbitRecord_collisionClass_quotient_le :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _,
      ∀ q : Quotient (CodesFromCollisions.collisionKernel (orbitRecord T f)),
        {x : X | Quotient.mk (CodesFromCollisions.collisionKernel (orbitRecord T f)) x = q}.Finite ∧
          {x : X | Quotient.mk (CodesFromCollisions.collisionKernel (orbitRecord T f)) x = q}.ncard ≤
            multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal :=
  (eventually_genericRecordMultiplicity T hmark hlt hsum).mono fun _ h q =>
    h.collisionClass_quotient_le q

/-! The finite-state consequences apply to records restricted to a finite collection of states
in the ambient marker system. The embedding enumerates the collection without repetitions. -/

/-- For a residual set of observables, each record is realized by at most the multiplicity
bound many states in the finite collection. -/
theorem eventually_orbitRecord_finset_collisionClass_card_le {A : Type*} [Fintype A]
    [DecidableEq (CubeShift d)] (e : A ↪ X) :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _, ∀ r : CubeShift d,
      (CodesFromCollisions.collisionClass (orbitRecord T f ∘ e) r).card ≤
        multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal :=
  (eventually_genericRecordMultiplicity T hmark hlt hsum).mono fun _ h r =>
    (genericRecordMultiplicity_comp_embedding h e).finset_collisionClass_card_le r

/-- For a residual set of observables, the count of states in the finite collection is at most
the multiplicity bound times the number of distinct records in its code image. -/
theorem eventually_orbitRecord_card_le_mul_card_codeImage {A : Type*} [Fintype A]
    [DecidableEq (CubeShift d)] (e : A ↪ X) :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _,
      Fintype.card A ≤ multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal *
        (CodesFromCollisions.codeImage (orbitRecord T f ∘ e)).card :=
  (eventually_genericRecordMultiplicity T hmark hlt hsum).mono fun _ h =>
    (genericRecordMultiplicity_comp_embedding h e).card_le_mul_card_codeImage

/-- For a residual set of observables, the count bound uses the cardinality of the set of
distinct records. -/
theorem eventually_orbitRecord_card_le_mul_range_ncard {A : Type*} [Fintype A] (e : A ↪ X) :
    ∀ᶠ f : C(X, Fin d → unitInterval) in residual _,
      Fintype.card A ≤ multiplicityBound (d : ℝ) (mdim (T : X → X)).toReal *
        (Set.range (orbitRecord T f ∘ e)).ncard :=
  (eventually_genericRecordMultiplicity T hmark hlt hsum).mono fun _ h =>
    (genericRecordMultiplicity_comp_embedding h e).card_le_mul_range_ncard

end RecordConsequences

/-! ## Sampling and the critical registration rate

`MeanDimensionSampling.theoremC_sampling_characterization` identifies mean dimension in
`ℝ≥0∞` with the infimum of the positive real rates for which a continuous scalar
observable on the unit suspension has finite sampled-record fibres. It also gives
infima for existence and genericity of a uniform finite degree. The finite-fibre
infimum rules out positive rates below it and allows an admissible rate below any
strictly larger positive rate. The `CriticalRegistrationRate` contract requires
existence at each strictly larger rate and nonexistence at each strictly smaller
rate, including nonpositive rates when they lie below the threshold. It uses a real
threshold, while the infimum in the sampling characterization may be infinite.
-/

end Unification.MeanDimensionBridge
