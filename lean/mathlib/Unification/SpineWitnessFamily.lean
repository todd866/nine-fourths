import Unification.OmegaNetworks.Closed
import Unification.SpineWitnessCurved

/-!
# The spine premises do not fix what the region contains (`Unification.SpineWitnessFamily`)

`Unification.Spine.SpinePremises` is satisfied by an empty flat region (`Unification.SpineWitness`)
and by a single smooth chart with a compact source of positive stress
(`Unification.SpineWitnessCurved`). Each of those modules takes the rank lower bound as an argument.
`Unification.OmegaNetworks.Closed` proves that bound, so here both models are terms of the one
structure with no hypothesis left.

## What this shows, and what it does not

The premises of the entry theorem, and with them its seven clauses, hold in a model with no matter
anywhere and in a model with matter. Whether the region contains anything is therefore not settled
by the premises as written: it is left open by them.

It does not say that either model is the world, and it does not identify which further premise
would separate the two. Both models keep every other premise group of the witness modules, including
their constructed cascade and horizon.
-/

namespace Unification.SpineWitnessFamily

open Unification.Spine

/-- The empty flat model of `Unification.SpineWitness`, with the rank bound supplied. -/
noncomputable def emptyModel : SpinePremises :=
  SpineWitness.spineWitness OmegaNetworks.omegaNineFourths

/-- The single-chart model with a compact source of `Unification.SpineWitnessCurved`, with the rank
bound supplied. -/
noncomputable def sourceModel : SpinePremises :=
  SpineWitnessCurved.curvedWitness OmegaNetworks.omegaNineFourths

/-- The stress tensor of the empty model vanishes at every point of its region. -/
theorem emptyModel_stress (x : emptyModel.Spacetime) : emptyModel.spacetimeRegion.T x = 0 :=
  SpineWitness.flatVacuum_T x

/-- The stress tensor of the source model is nonzero at the centre of its chart. -/
theorem sourceModel_stress :
    ∃ x : sourceModel.Spacetime, sourceModel.spacetimeRegion.T x ≠ 0 := by
  have pos := (SpineWitnessCurved.curvedWitness_nontrivial OmegaNetworks.omegaNineFourths).1
  refine ⟨(0 : Geometry.Vec 2), fun h => ?_⟩
  have zero := congrFun (congrFun h 0) 0
  exact (ne_of_gt pos) zero

/-- The premises hold in a model whose stress tensor vanishes everywhere and in a model whose
stress tensor is nonzero somewhere. No hypothesis is assumed: both models are constructed. -/
theorem premises_do_not_fix_matter :
    (∃ P : SpinePremises, ∀ x, P.spacetimeRegion.T x = 0) ∧
    (∃ P : SpinePremises, ∃ x, P.spacetimeRegion.T x ≠ 0) :=
  ⟨⟨emptyModel, emptyModel_stress⟩, ⟨sourceModel, sourceModel_stress⟩⟩

end Unification.SpineWitnessFamily
