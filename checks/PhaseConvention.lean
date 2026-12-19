import Unification.CubeFourier
import Unification.RegistrationHeat.HorizonCollapse

/-!
# Can one interaction retain inequivalent relative phases?

Run from lean/mathlib with `lake env lean ../../checks/PhaseConvention.lean`
after building the two imports.

READING. Two systems have four matched modes. Each relative phase is 0
or π (true or false). A contact proposes a half turn in one mode. The
energy below rewards agreement of pairs and, with strength k, the
product of all four relative signs. The interaction, allowed contacts
and supply of initially empty energy carriers are modelling inputs.

Stability here means strict local minimality against every single flip.
This is stronger than staying put under a tie rule and weaker than
stability against collective perturbations. Depth counts contacts.
-/

namespace PhaseConvention
open Unification.CubeFourier Unification.TimeFromReversibleWhole
open Unification.RegistrationCore.HorizonCollapse

private abbrev Site := Fin 4
private abbrev Phase := Site → Bool

private def flip (i : Site) (x : Phase) : Phase :=
  reflectMask (fun j => decide (i = j)) x

private def energy (k : ℤ) (x : Phase) : ℤ :=
  let s := fun i => if x i then (1 : ℤ) else -1
  let pairs := ∑ i : Site, ∑ j : Site, if i < j then s i * s j else 0
  0 - pairs - k * (∏ i : Site, s i)

private def stable (k : ℤ) (x : Phase) : Bool :=
  decide (∀ i : Site, energy k x < energy k (flip i x))

-- A common permutation of the matched modes can move any set of minus
-- signs to any other of the same size. A global half turn exchanges the
-- two signs. The smaller population therefore indexes these classes.
private def classOf (x : Phase) : ℕ :=
  let m := (Finset.univ.filter fun i => x i).card
  min m (4 - m)

private def locks (k : ℤ) := Finset.univ.filter fun x : Phase => stable k x = true
private def classes (k : ℤ) := (locks k).image classOf

#guard (locks 0).card == 2 && classes 0 == {0}
#guard (locks 1).card == 2 && classes 1 == {0}
#guard (locks 2).card == 8 && classes 2 == {0, 2}
#guard ∀ x : Phase, stable 2 x → energy 2 x = (if classOf x = 0 then -8 else 0)

-- A carrier can take the largest single flip cost in the tests.
-- Permit a nonzero transfer only within the carrier's capacity. Keeping the
-- outgoing carrier makes the very same gate undo the contact.
private abbrev Carrier := Fin 11
private def gate (k : ℤ) (i : Site) (p : Phase × Carrier) : Phase × Carrier :=
  let y := flip i p.1
  let next := (p.2.val : ℤ) + energy k p.1 - energy k y
  if next ≠ (p.2.val : ℤ) ∧ 0 ≤ next ∧ next ≤ 10 then
    (y, Fin.ofNat 11 next.toNat)
  else p

private def conserved (k : ℤ) (i : Site) (p : Phase × Carrier) : Bool :=
  let q := gate k i p
  decide (gate k i q = p ∧ energy k q.1 + q.2.val = energy k p.1 + p.2.val)

#guard [0, 1, 2].all fun k => decide (∀ i p, conserved k i p = true)

-- Contact order comes from a reversible shift. The cut keeps only the
-- phase pattern. Each incoming carrier starts empty and is used once.
private def receiver (k : ℤ) : FiniteCut (ℤ → Site) Site Phase :=
  ⟨fun w => w 0, fun x i => (gate k i (x, 0)).1⟩

private def stays (k : ℤ) (x : Phase) : Bool :=
  decide (∀ i, (receiver k).u x i = x)

#guard ∀ x : Phase, stable 2 x = stays 2 x
#guard ∀ x : Phase, stable 0 x = stays 0 x

-- At the boundary, a balanced pattern stays put but a flip costs zero.
private def balanced : Phase := ![false, false, true, true]
#guard stays 1 balanced && !stable 1 balanced

-- Same rule, same seed. The first proposed site selects between stable
-- classes with different energies, so a change of names cannot identify them.
private def seed : Phase := ![false, true, true, true]
private def afterContact (i : Site) :=
  recordAtF inflowWhole (receiver 2) seed 1 (fun _ => i)

#guard !stable 2 seed && (Finset.univ.image afterContact).image classOf == {0, 2}
#guard ∀ i : Site, stable 2 (afterContact i)
#guard afterContact 0 = (fun _ => true) ∧ afterContact 1 = balanced

-- Two different inputs to the local gate give the same visible output.
-- This alone does not establish a tick from a fixed starting memory.
#guard (receiver 2).u seed 1 = (receiver 2).u balanced 1
#guard (gate 2 1 (seed, 0)).2 == 2 && (gate 2 1 (balanced, 0)).2 == 0

-- A reachable merge under pair interactions alone. The same balanced
-- start locks on contact two or three according to the incoming order.
-- Both streams present site zero on the third contact.
private def early (r : ℤ) : Site := if r = 0 then 1 else 0
private def late (r : ℤ) : Site := if r = 0 ∨ r = 1 then 1 else 0
private def memory := recordAtF inflowWhole (receiver 0) balanced

#guard !stable 0 balanced && !stable 0 (memory 1 early) && !stable 0 (memory 1 late)
#guard stable 0 (memory 2 early) && !stable 0 (memory 2 late) && stable 0 (memory 3 late)
#guard memory 2 early ≠ memory 2 late ∧ memory 3 early = memory 3 late
#guard (gate 0 0 (memory 2 early, 0)).2 == 0 && (gate 0 0 (memory 2 late, 0)).2 == 6

open Unification.RegistrationCore
#check
  let compat := fun w : ℤ → Site =>
    mem_compatibleMem inflowWhole (receiver 0) balanced 2 0 (memory 2 w)
  let ha := (compat early).2 ⟨early, rfl, rfl⟩
  let hb := (compat late).2 ⟨late, rfl, rfl⟩
  let ne : memory 2 early ≠ memory 2 late := by decide
  let eq : (receiver 0).u (memory 2 early) 0 = (receiver 0).u (memory 2 late) 0 := by decide
  ((tick_iff_collapse inflowWhole (receiver 0) balanced 2).2
    ⟨0, ⟨early, rfl⟩, fun inj => ne (inj ha hb eq)⟩ :
    0 < (cutCount inflowWhole (receiver 0) balanced).elapsed 2 3)

end PhaseConvention
