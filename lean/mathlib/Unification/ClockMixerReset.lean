import Unification.ClockFiberReset
import Unification.ClockHiddenCurrent
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The fifteen hidden sectors of the two-stage phase mixer

All inputs and outputs are measured in units of one thirtieth of a turn. The
two phase channels at frequencies 49 and 73 have winding rows (2,3) and
(−1,6). The retained second output and the parity of the second input determine
both observed channels. The remaining quotient of the second input by two
labels each observed fibre bijectively.
-/

namespace Unification.ClockMixerReset

open Landauer ClockFiberReset
open ClockHiddenCurrent (readout)

abbrev Grid := ClockHiddenCurrent.Preparation
abbrev Record := ZMod 30 × Fin 2

private def shear : Grid ≃ Grid where
  toFun z := (6 * z.2 - z.1, z.2)
  invFun z := (6 * z.2 - z.1, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Split y into its parity and its integer quotient by two. -/
def splitY : ZMod 30 ≃ Fin 2 × Fin 15 :=
  ((ZMod.finEquiv 30).symm.toEquiv.trans
    (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).symm).trans (Equiv.prodComm _ _)

/-- Explicitly separates the observable label from its fifteen hidden sectors. -/
def coordinates : Grid ≃ Record × Fin 15 :=
  (shear.trans ((Equiv.refl (ZMod 30)).prodCongr splitY)).trans
    (Equiv.prodAssoc (ZMod 30) (Fin 2) (Fin 15)).symm

theorem coordinates_values (z : Grid) :
    (coordinates z).1.1 = 6 * z.2 - z.1 ∧
    (coordinates z).1.2.val = z.2.val % 2 ∧ (coordinates z).2.val = z.2.val / 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Recover both actual output phases from the retained label (v,r). -/
def decode (record : Record) : Grid :=
  (15 * (record.2.val : ZMod 30) - 2 * record.1, record.1)

private theorem parity_mod_thirty : ∀ y : ZMod 30,
    15 * ((splitY y).1.val : ZMod 30) = 15 * y := by decide

theorem readout_eq_decode (z : Grid) : readout z = decode (coordinates z).1 := by
  rcases z with ⟨x, y⟩
  change (2 * x + 3 * y, -x + 6 * y) =
    (15 * ((splitY y).1.val : ZMod 30) - 2 * (6 * y - x), 6 * y - x)
  rw [parity_mod_thirty]
  apply Prod.ext <;> dsimp <;> ring

theorem decode_injective : Function.Injective decode := by
  rintro ⟨v, r⟩ ⟨w, s⟩ h
  have hv : v = w := congrArg Prod.snd h
  subst w
  have heq : 15 * (r.val : ZMod 30) - 2 * v = 15 * (s.val : ZMod 30) - 2 * v :=
    congrArg Prod.fst h
  have hinj : Function.Injective (fun a : Fin 2 ↦ (15 : ZMod 30) * a.val) := by decide
  have hrs : r = s := hinj (by simpa only [sub_add_cancel] using congrArg (· + 2 * v) heq)
  exact congrArg (Prod.mk v) hrs

/-- Every valid measured pair has exactly fifteen raw-grid representatives. -/
def fiberEquiv (c : Record) : {z : Grid // readout z = decode c} ≃ Fin 15 where
  toFun z := (coordinates z.val).2
  invFun h := ⟨coordinates.symm (c, h), by simp [readout_eq_decode]⟩
  left_inv z := by
    apply Subtype.ext
    apply coordinates.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (decode_injective ((readout_eq_decode z.val).symm.trans z.property)).symm rfl
  right_inv h := by simp

theorem fiber_card (c : Record) : Fintype.card {z : Grid // readout z = decode c} = 15 := by
  simpa using Fintype.card_congr (fiberEquiv c)

/-- Actual reset of the sector label preserves the two measured outputs at each input. -/
theorem reset_preserves_readout (blank : Fin 15) (z : Grid) :
    readout (coordinates.symm ((coordinates z).1, blank)) = readout z := by
  simp [readout_eq_decode]

/-- A reset of the explicitly identified hidden sector at arbitrary retained
record law has the fifteen-state Clausius lower bound. -/
theorem mixer_reset_heat_ge (visible : ProbDist Record) (blank : Fin 15) {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Grid) bath)
    (hinit : proc.initial.mapEquiv coordinates = visible.prod ProbDist.uniform)
    (hfinal : proc.final.mapEquiv coordinates = visible.prod (ProbDist.pointMass blank)) :
    bath.kT * Real.log 15 ≤ proc.heat := by
  simpa using uniform_fiber_reset_heat_ge_in_coordinates coordinates visible blank proc hinit hfinal

/-- Uniform preparation of the raw 30-by-30 grid gives uniform records and sectors. -/
theorem uniform_grid_coordinates :
    (ProbDist.uniform (Ω := Grid)).mapEquiv coordinates =
      (ProbDist.uniform (Ω := Record)).prod (ProbDist.uniform (Ω := Fin 15)) := by
  ext z
  norm_num [ProbDist.mapEquiv, ProbDist.prod, ProbDist.uniform, Grid, ClockHiddenCurrent.Preparation, Record]

/-- For a uniform raw-grid preparation the only endpoint assumption is the
reset law: the retained record is uniform and the hidden sector is blank. -/
theorem uniform_grid_reset_heat_ge {bath : ThermalBath} (blank : Fin 15)
    (proc : ThermodynamicProcess (Ω := Grid) bath) (hinit : proc.initial = ProbDist.uniform)
    (hfinal : proc.final.mapEquiv coordinates = ProbDist.uniform.prod (ProbDist.pointMass blank)) :
    bath.kT * Real.log 15 ≤ proc.heat := by
  apply mixer_reset_heat_ge ProbDist.uniform blank proc _ hfinal
  rw [hinit, uniform_grid_coordinates]

#print axioms readout_eq_decode
#print axioms decode_injective
#print axioms fiber_card
#print axioms reset_preserves_readout
#print axioms mixer_reset_heat_ge
#print axioms uniform_grid_coordinates
#print axioms uniform_grid_reset_heat_ge

end Unification.ClockMixerReset
