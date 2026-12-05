import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Real.Basic

/-! The pulse primitive from `Unification.DimensionalPulse` and the order comparison
abstracted from `Unification.GrainEntropy.grain_squeeze`. -/

namespace PulseBridge

/-- A pulse lifts states injectively into a space where they evolve before readout. -/
structure Pulse (X Y R : Type*) where
  lift : X → Y
  lift_injective : Function.Injective lift
  evolve : Y → Y
  collapse : Y → R

namespace Pulse

variable {X Y R : Type*}

/-- The state after lift and evolution. -/
def evolved (p : Pulse X Y R) (x : X) : Y := p.evolve (p.lift x)

/-- The record after all three stages. -/
def record (p : Pulse X Y R) (x : X) : R := p.collapse (p.evolved x)

/-- Every map into a smaller finite record space merges two distinct inputs. -/
theorem direct_collapse_merges [Finite R] (write : X → R) (h : Nat.card R < Nat.card X) :
    ∃ x y, x ≠ y ∧ write x = write y := by
  have hni : ¬ Function.Injective write := fun hinj =>
    h.not_ge (Nat.card_le_card_of_injective write hinj)
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hni
  exact ⟨x, y, hne, heq⟩

/-- A smaller finite record space identifies two distinct evolved states. -/
theorem collapse_forces_collision [Finite R] (p : Pulse X Y R)
    (h : Nat.card R < Nat.card (Set.range p.evolved)) :
    ∃ x y, x ≠ y ∧ p.evolved x ≠ p.evolved y ∧ p.record x = p.record y := by
  obtain ⟨a, b, hne, heq⟩ :=
    direct_collapse_merges (fun z : Set.range p.evolved => p.collapse z.val) h
  obtain ⟨x, hx⟩ := a.property
  obtain ⟨y, hy⟩ := b.property
  have hxy : p.evolved x ≠ p.evolved y := fun h' =>
    hne (Subtype.ext (hx.symm.trans (h'.trans hy)))
  exact ⟨x, y, fun h' => hxy (congrArg p.evolved h'), hxy,
    (congrArg p.collapse hx).trans (heq.trans (congrArg p.collapse hy).symm)⟩

end Pulse

/-- A log-size lies between an arithmetic floor and an upper cap. -/
structure GrainSqueeze (quantity floor cap : ℝ) : Prop where
  floor_le : floor ≤ quantity
  le_cap : quantity ≤ cap

theorem GrainSqueeze.floor_le_cap {quantity floor cap : ℝ}
    (s : GrainSqueeze quantity floor cap) : floor ≤ cap :=
  s.floor_le.trans s.le_cap

theorem GrainSqueeze.contradiction {quantity floor cap : ℝ}
    (s : GrainSqueeze quantity floor cap) (h : cap < floor) : False :=
  (not_lt_of_ge s.floor_le_cap) h

end PulseBridge
