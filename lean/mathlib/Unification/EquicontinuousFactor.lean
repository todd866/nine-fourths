import Unification.EquicontinuousRate

/-!
# Equicontinuity passes to a compact factor

View each forward trajectory as a single point in the space of sequences
with the uniformity of uniform convergence. Its dependence on the observed
state is continuous because the continuous surjection from the compact
source is a quotient map. Compactness of the target then makes this
dependence uniformly continuous. The fibres can have arbitrary cardinality.
-/

namespace Unification.ChannelBound

open MeanDimension

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  {T : X → X} {S : Y → Y} {f : X → Y}

/-- A continuous surjective factor of uniformly equicontinuous iterates has the same property. -/
theorem equicontinuous_factor (ht : UniformEquicontinuous (fun n : ℕ => T^[n]))
    (hf : Continuous f) (hs : Function.Surjective f) (he : Function.Semiconj f T S) :
    UniformEquicontinuous (fun n : ℕ => S^[n]) := by
  have hread : UniformEquicontinuous (fun (n : ℕ) (x : X) => S^[n] (f x)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) ε hε
    obtain ⟨δ, hδ, hm⟩ := Metric.uniformEquicontinuous_iff.mp ht η hη
    refine ⟨δ, hδ, fun x y hxy n => ?_⟩
    rw [← he.iterate_right n x, ← he.iterate_right n y]
    exact hu (hm x y hxy n)
  apply uniformEquicontinuous_iff_uniformContinuous.mpr
  apply CompactSpace.uniformContinuous_of_continuous
  apply (Topology.IsQuotientMap.of_surjective_continuous hs hf).continuous_iff.mpr
  exact (uniformEquicontinuous_iff_uniformContinuous.mp hread).continuous

/-- Every such autonomous observed system has zero mean dimension. -/
theorem equicontinuous_factor_zero (ht : UniformEquicontinuous (fun n : ℕ => T^[n]))
    (hf : Continuous f) (hs : Function.Surjective f) (he : Function.Semiconj f T S) :
    mdim S = 0 :=
  equicontinuous_zero (equicontinuous_factor ht hf hs he)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.equicontinuous_factor
#print axioms Unification.ChannelBound.equicontinuous_factor_zero
