import Unification.Landauer
import Unification.CellBio.Folding.CollapsePrice

/-!
# A fold's price is a heat

`CollapsePrice` prices a registration by the states it merges: `price n = log n`.
`Unification.Landauer` charges heat for exactly that, from the second law alone:
erasing a distribution to a point mass delivers at least `k_B T` times its Shannon
entropy (`erasure_to_pointMass_heat_ge`), and a register that must be cleared
before it can record again pays that much over each cycle
(`RegistrationCycle.totalHeat_ge`, Bennett 1982).

This file joins the two. The content is an identification, not a new physical
assumption: **the price of a collapse is the Shannon entropy of what it merged**,
so the heat law already in the repository applies to a fold with nothing added.

* `price_card_eq_shannonEntropy_uniform`: `price (card Ω)` is exactly the entropy
  of the uniform distribution on `Ω`.
* `heat_ge_price`: registering a block of equally likely configurations down to
  one exports at least `k_B T * price (card Ω)`.
* `cycle_heat_ge_price`: and so does a chain that has to register again, over the
  cycle -- the cell-biology case, where the register is cleared and reused.
* `heat_ge_price_of_states`: in the form `CollapsePrice` states it, for a block
  whose size is the amplitude over the resolution.
* `heat_ge_modePrice`: pinning one oscillatory mode of stiffness `k` to
  resolution `δ` exports at least `k_B T * (1/2) * log (k_B T / (k δ²))`, where the
  mode's thermal energy is the bath's own -- the hypothesis `T = bath.kT` ties
  them, without which the statement admits a hot mode in a cold bath.
* `heat_ge_totalPrice`: the floors add, so given a floor for each mode, a fold of
  total price `P` cannot be made for less than `k_B T P`.
* `price_one_heat_floor_zero`: a registration that merges nothing has a heat floor
  of zero -- the second law charges a fold that forces no new relation nothing,
  which is `cost_insert_of_mem` read as a heat. A zero floor is not freeness: the
  second law still gives only `0 ≤ heat`, and a real contact may dissipate as much
  as it likes.

**READING.** This is the cell-biology leg of the one heat law of the BioSystems
draft's Appendix D: the same `k_B T ×` (an entropy) floor that the draft applies
to a dephasing history and to a horizon patch applies to a protein closing its
native contacts, because all three are collapses and the price of a collapse is an
entropy. It is a floor, not an equality, and the entropy is not `ln 2` per
registration: it is `log N` for the block that registration merges, which is the
whole difference from a unit-price model. The quantity on the right is *computed*
chain by chain in [FOLD_DEPTH.md](../../../../docs/FOLD_DEPTH.md), and its one free
scale is calibrated there against a measured conformational entropy.

**Not claimed.** That a fold attains the floor; the second law gives an
inequality and says nothing about how close a real process comes. That the
blocks merged are equally likely -- `price` counts states, and the uniform case is
where counting states and measuring entropy agree, which is why
`shannonEntropy_le_log_card` is the general statement and this file's floors are
the uniform ones. That the harmonic reading of a mode is derived: it is taken
from `CollapsePrice`, which takes it as given. And nothing here times a fold:
`WaitTime` is where that is attempted, and it does not work yet.
-/

noncomputable section
namespace Unification.CellBio.Folding

open Unification.Landauer

variable {Ω : Type*} [Fintype Ω]

/-- **The price of a collapse is an entropy.** Merging `card Ω` equally likely
configurations into one costs `price (card Ω)`, and that is exactly the Shannon
entropy of the uniform distribution on them. Everything else in this file is this
identification put through `Unification.Landauer`. -/
theorem price_card_eq_shannonEntropy_uniform [Nonempty Ω] :
    price (Fintype.card Ω : ℝ) = shannonEntropy (ProbDist.uniform (Ω := Ω)) := by
  rw [price, shannonEntropy_uniform]

/-- **A registration exports its price as heat.** Taking a block of equally likely
configurations down to one delivers at least `k_B T * price (card Ω)` to the bath.
Only `Landauer`'s second-law field is used. -/
theorem heat_ge_price [Nonempty Ω] [DecidableEq Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) (ω₀ : Ω)
    (hinit : proc.initial = ProbDist.uniform (Ω := Ω))
    (hfinal : proc.final = ProbDist.pointMass ω₀) :
    bath.kT * price (Fintype.card Ω : ℝ) ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc ω₀ hfinal
  rwa [hinit, ← price_card_eq_shannonEntropy_uniform] at h

/-- **And so does a register that has to be used again.** A cell, or a chain,
that registers and then clears its register pays at least the price over the
cycle (Bennett 1982). This is the form the biology is in: the register is reused,
so the floor is not escaped by deferring the erasure. -/
theorem cycle_heat_ge_price [Nonempty Ω] [DecidableEq Ω] {bath : ThermalBath}
    (cycle : RegistrationCycle bath (ProbDist.uniform (Ω := Ω))) :
    bath.kT * price (Fintype.card Ω : ℝ) ≤ cycle.totalHeat := by
  have h := cycle.totalHeat_ge
  rwa [← price_card_eq_shannonEntropy_uniform] at h

/-- The same floor written as `CollapsePrice` states it: a block whose size is an
amplitude over a resolution. `hcard` is satisfiable only when `a / δ` is a positive
integer, so this is the idealised case where the resolution divides the amplitude;
in the measured application it never does, and `price (states a δ)` is used there
as the continuous extension. -/
theorem heat_ge_price_of_states [Nonempty Ω] [DecidableEq Ω] {bath : ThermalBath}
    {a δ : ℝ} (proc : ThermodynamicProcess (Ω := Ω) bath) (ω₀ : Ω)
    (hinit : proc.initial = ProbDist.uniform (Ω := Ω))
    (hfinal : proc.final = ProbDist.pointMass ω₀)
    (hcard : (Fintype.card Ω : ℝ) = states a δ) :
    bath.kT * price (states a δ) ≤ proc.heat := by
  have h := heat_ge_price proc ω₀ hinit hfinal
  rwa [hcard] at h

/-- **Pinning one mode has a heat floor.** Registering an oscillatory mode of
stiffness `k`, whose thermal energy `T` is the bath's own `k_B T`, to resolution
`δ` exports at least `k_B T * (1/2) * log (T / (k δ²))`. A softer mode has a
higher floor, by `modePrice_antitone`: that is the whole difference from a
unit-price model, now in energy rather than in counts. The floor is what the
second law charges, not what the mode costs. -/
theorem heat_ge_modePrice [Nonempty Ω] [DecidableEq Ω] {bath : ThermalBath}
    {T δ k : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hk : 0 < k) (_hTbath : T = bath.kT)
    (proc : ThermodynamicProcess (Ω := Ω) bath) (ω₀ : Ω)
    (hinit : proc.initial = ProbDist.uniform (Ω := Ω))
    (hfinal : proc.final = ProbDist.pointMass ω₀)
    (hcard : (Fintype.card Ω : ℝ) = states (amplitude T k) δ) :
    bath.kT * ((1 / 2) * Real.log (T / (k * δ ^ 2))) ≤ proc.heat := by
  have h := heat_ge_price_of_states (a := amplitude T k) (δ := δ) proc ω₀ hinit hfinal hcard
  rwa [← modePrice, modePrice_eq hT hδ hk] at h

/-- **Over a spectrum the floors add.** Given a per-mode floor as a hypothesis --
one `heat i` for each mode, each at least `k_B T` times that mode's price, which
is what `heat_ge_modePrice` supplies for a mode registered from a uniform block --
the total is at least `k_B T` times the total price. The content is only that the
floors add; the per-mode floors are assumed here, not reproved. With
`totalPrice_eq` the sum splits into a term fixed by the number of modes and a
log-determinant, so two chains of the same length, at the same `T` and the same
`δ`, have heat floors differing by `k_B T / 2` times the difference of the
log-determinants of their stiffnesses. -/
theorem heat_ge_totalPrice {m : ℕ} {T δ : ℝ} {kk : Fin m → ℝ} {bath : ThermalBath}
    (heat : Fin m → ℝ) (hfloor : ∀ i, bath.kT * modePrice T δ (kk i) ≤ heat i) :
    bath.kT * totalPrice T δ kk ≤ ∑ i, heat i := by
  rw [totalPrice, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hfloor i

/-- **A registration that merges nothing has a heat floor of zero.** `price 1 = 0`,
so the second law charges nothing for a contact already forced by the contacts in
place, which is `RuleRank.cost_insert_of_mem` read through the heat law. This is a
floor of zero, not freeness: `0 ≤ heat` is all that remains, and a real
already-forced contact can still dissipate. The biological case of the draft's "a
reversible process changes with its count at zero". -/
@[simp] theorem price_one_heat_floor_zero (bath : ThermalBath) :
    bath.kT * price 1 = 0 := by
  simp

end Unification.CellBio.Folding
