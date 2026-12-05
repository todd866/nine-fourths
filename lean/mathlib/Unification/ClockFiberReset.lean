import Unification.FeedbackBound
import Mathlib.Data.ZMod.Basic

/-!
# Heat delivered when resetting hidden clock sectors

The visible record is retained while a memory holding the hidden sector is
reset. The Clausius bound uses the uncertainty left after conditioning on the
visible record. A uniform distribution over fifteen sectors costs at least
`k_B T log 15` on reset. For a cyclic sector label, keeping its residue modulo
three leaves a five-state reset when that remaining label is conditionally
uniform. The single-bath process and its boundary laws are explicit inputs.
-/

namespace Unification.ClockFiberReset

open Landauer FeedbackBound
open scoped BigOperators

variable {R K Ω : Type*} [Fintype R] [Fintype K] [Fintype Ω] {bath : ThermalBath}

/-- For any correlated hidden sector and record, resetting the sector while
retaining the record marginal costs its conditional Shannon entropy times kT. -/
theorem conditional_reset_heat_ge [DecidableEq K] (blank : K)
    (proc : ThermodynamicProcess (Ω := K × R) bath)
    (hfinal : proc.final = (ProbDist.pointMass blank).prod (sndMarginal proc.initial)) :
    bath.kT * (∑ r, (sndMarginal proc.initial).prob r * shannonEntropy (condDist proc.initial r))
      ≤ proc.heat := by
  have h := heat_ge_of_second_law proc
  rw [hfinal, shannonEntropy_prod, shannonEntropy_pointMass, zero_add,
    shannonEntropy_chain_rule proc.initial] at h
  simpa using h

/-- A bijective labeling by a visible record and a uniform hidden sector
identifies the joint entropy drop independently of the visible law. -/
theorem uniform_fiber_reset_heat_ge_in_coordinates [Nonempty K] [DecidableEq K]
    (coordinates : Ω ≃ R × K) (visible : ProbDist R) (blank : K)
    (proc : ThermodynamicProcess (Ω := Ω) bath)
    (hinit : proc.initial.mapEquiv coordinates = visible.prod ProbDist.uniform)
    (hfinal : proc.final.mapEquiv coordinates = visible.prod (ProbDist.pointMass blank)) :
    bath.kT * Real.log (Fintype.card K : ℝ) ≤ proc.heat := by
  have h := heat_ge_of_second_law proc
  rw [← shannonEntropy_mapEquiv coordinates proc.initial,
    ← shannonEntropy_mapEquiv coordinates proc.final, hinit, hfinal,
    shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_uniform,
    shannonEntropy_pointMass] at h
  simpa using h

/-- Direct product-coordinate form, with an arbitrary visible distribution. -/
theorem uniform_fiber_reset_heat_ge [Nonempty K] [DecidableEq K]
    (visible : ProbDist R) (blank : K) (proc : ThermodynamicProcess (Ω := R × K) bath)
    (hinit : proc.initial = visible.prod ProbDist.uniform)
    (hfinal : proc.final = visible.prod (ProbDist.pointMass blank)) :
    bath.kT * Real.log (Fintype.card K : ℝ) ≤ proc.heat := by
  apply uniform_fiber_reset_heat_ge_in_coordinates (Equiv.refl _) visible blank proc
  · rw [hinit]
    exact ProbDist.ext fun _ ↦ rfl
  · rw [hfinal]
    exact ProbDist.ext fun _ ↦ rfl

/-- Fifteen equally occupied hidden labels at each visible record. -/
theorem fifteen_sector_reset_heat_ge (visible : ProbDist R) (blank : Fin 15)
    (proc : ThermodynamicProcess (Ω := R × Fin 15) bath)
    (hinit : proc.initial = visible.prod ProbDist.uniform)
    (hfinal : proc.final = visible.prod (ProbDist.pointMass blank)) :
    bath.kT * Real.log 15 ≤ proc.heat := by
  simpa using uniform_fiber_reset_heat_ge visible blank proc hinit hfinal

/-- A cyclic label modulo fifteen splits into its residues modulo three and five.
The visible record and the residue modulo three are grouped together. -/
def residueCoordinates (R : Type*) : (R × ZMod 15) ≃ (R × ZMod 3) × ZMod 5 :=
  ((Equiv.refl R).prodCongr
    (ZMod.chineseRemainder (m := 3) (n := 5) (by decide)).toEquiv).trans
      (Equiv.prodAssoc R (ZMod 3) (ZMod 5)).symm

/-- Keeping the residue modulo three discharges only the uncertainty of the
five remaining labels. The retained record and residue may be correlated. -/
theorem retained_mod_three_reset_heat_ge (visible : ProbDist (R × ZMod 3)) (blank : ZMod 5)
    (proc : ThermodynamicProcess (Ω := R × ZMod 15) bath)
    (hinit : proc.initial.mapEquiv (residueCoordinates R) = visible.prod ProbDist.uniform)
    (hfinal : proc.final.mapEquiv (residueCoordinates R) = visible.prod (ProbDist.pointMass blank)) :
    bath.kT * Real.log 5 ≤ proc.heat := by
  simpa using uniform_fiber_reset_heat_ge_in_coordinates (residueCoordinates R)
    visible blank proc hinit hfinal

#print axioms conditional_reset_heat_ge
#print axioms uniform_fiber_reset_heat_ge_in_coordinates
#print axioms uniform_fiber_reset_heat_ge
#print axioms fifteen_sector_reset_heat_ge
#print axioms retained_mod_three_reset_heat_ge

end Unification.ClockFiberReset
