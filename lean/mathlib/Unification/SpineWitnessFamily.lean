import Unification.SpineWitnessCurved

/-!
# The spine premises do not fix what the region contains (`Unification.SpineWitnessFamily`)

`Unification.Spine.SpinePremises` is satisfied by an empty flat region (`Unification.SpineWitness`)
and by a single smooth chart with a compact source of positive stress
(`Unification.SpineWitnessCurved`). Each of those modules takes the rank lower bound
`ω : RootNineFourths.ExternalOmegaNineFourths` as an argument, and so does this one. The bound is an
input here. It is proved in the workshop repository at `OmegaNetworks/Closed.lean`
(`separatedOmega_real`, `omegaNineFourths`).

## What this shows, and what it does not

Given the rank bound, the premises of the entry theorem, and with them its seven clauses, hold in a
model with no matter anywhere and in a model with matter. Whether the region contains anything is therefore not settled
by the premises as written: it is left open by them.

It does not say that either model is the world, and it does not identify which further premise
would separate the two. Both models keep every other premise group of the witness modules, including
their constructed cascade and horizon.
-/

namespace Unification.SpineWitnessFamily

open Unification.Spine

/-- The empty flat model of `Unification.SpineWitness`, at a given rank bound. -/
noncomputable def emptyModel (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises :=
  SpineWitness.spineWitness ω

/-- The single-chart model with a compact source of `Unification.SpineWitnessCurved`, at a given
rank bound. -/
noncomputable def sourceModel (ω : RootNineFourths.ExternalOmegaNineFourths) : SpinePremises :=
  SpineWitnessCurved.curvedWitness ω

/-- The stress tensor of the empty model vanishes at every point of its region. -/
theorem emptyModel_stress (ω : RootNineFourths.ExternalOmegaNineFourths)
    (x : (emptyModel ω).Spacetime) : (emptyModel ω).spacetimeRegion.T x = 0 :=
  SpineWitness.flatVacuum_T x

/-- The stress tensor of the source model is nonzero at the centre of its chart. -/
theorem sourceModel_stress (ω : RootNineFourths.ExternalOmegaNineFourths) :
    ∃ x : (sourceModel ω).Spacetime, (sourceModel ω).spacetimeRegion.T x ≠ 0 := by
  have pos := (SpineWitnessCurved.curvedWitness_nontrivial ω).1
  refine ⟨(0 : Geometry.Vec 2), fun h => ?_⟩
  have zero := congrFun (congrFun h 0) 0
  exact (ne_of_gt pos) zero

/-- Given the rank bound, the premises hold in a model whose stress tensor vanishes everywhere and
in a model whose stress tensor is nonzero somewhere. -/
theorem premises_do_not_fix_matter (ω : RootNineFourths.ExternalOmegaNineFourths) :
    (∃ P : SpinePremises, ∀ x, P.spacetimeRegion.T x = 0) ∧
    (∃ P : SpinePremises, ∃ x, P.spacetimeRegion.T x ≠ 0) :=
  ⟨⟨emptyModel ω, emptyModel_stress ω⟩, ⟨sourceModel ω, sourceModel_stress ω⟩⟩

end Unification.SpineWitnessFamily
