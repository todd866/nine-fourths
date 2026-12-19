import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# What a fold does: the axiom, and what follows from it

The author's correction (docs/ONTOLOGY.md, 19 December 2026): applying category
theory to geometric folds in oscillatory systems needs an axiomatic commitment
about the effect folding has. A low-dimensional model of the high-dimensional
thing, with no such commitment, is a category error. The earlier folding modules
(`RuleRank`, `PhaseLock`, and the simulations in docs/FOLD_DEPTH.md) model a fold
as constraints that *remove* dimensions from a fixed torus. The ontology says the
opposite: each fold *adds* a dimension and with it a kind of statement that can be
represented (the first gives yes/no logic). This module states the commitment and
derives from it.

**The axiom.** A fold of `X` onto `Y` is a collapse `base : X → Y` together with a
`side : X → Bool` such that the pair `(base, side)` loses nothing. The collapse is
the measurement (dimensional collapse, premise 0); the side is what the fold
creates.

What follows, all exact:

* `fibre_le_two`, `side_ne_of_identified`: a fold identifies at most two things,
  and those two differ exactly by their side.
* `side_not_of_base`: if the fold identifies anything at all, the side is not a
  function of the collapsed state. It is a genuinely new distinction: nothing
  downstream of the collapse could have computed it.
* `FoldsTo`, `FoldsTo.exists_injective`, `FoldsTo.card_le`: `n` folds in sequence
  give an injection `X → Z × (Fin n → Bool)`. Each fold is one bit of logic, and
  the count of folds bounds what the folded object can represent:
  `card X ≤ 2ⁿ · card Z`. Dimension used as logic.
* `later_side_blind`: a later fold's side is a statement about the earlier fold's
  *collapsed* state, so it cannot tell apart the two leaves an earlier fold
  identified. Order matters: only a fold's own side separates its leaves.
* The hinge (`ExactFold.hinge`, `hinge_eq_zero_iff`): for an oscillatory field on
  `X`, the part that is the same on both leaves is a field on `Y`, and what is
  left is the relative motion of the two leaves, a new field on `Y`. That
  relative motion is exactly what the collapse cannot see: the hinge of a field
  vanishes iff the field is pulled back from `Y`. The new dimension of the fold is
  this mode.
* Reflections (`reflect`, `reflect_reflect`, `reflect_strictAnti`,
  `reflectAll_parity`): on the chain index a fold is a reflection about its fold
  point, so a single fold pairs residues in *reversed* order. Two folds compose to
  a translation. A composite of `k` folds pairs in the same order iff `k` is even.
  So a parallel pairing of two strands is never one fold: the segment joining
  them holds an even number of fold points (in proteins, the crossover connection).
  This is not an independent test of the axiom: in three dimensions continuity
  already forces the parity of direction reversals between two strands. It shows
  the axiom agrees with the geometry, nothing more.

There is no clock and no integration label anywhere in this module. Order is the
order of composition; the count is the count of folds.
-/

namespace Unification.CellBio.Folding.FoldAxiom

/-- **The axiom.** A fold of `X` onto `Y`: a collapse and the side it creates, which
together lose nothing. -/
structure Fold (X Y : Type*) where
  base : X → Y
  side : X → Bool
  sep : Function.Injective (fun x => (base x, side x))

variable {X Y Z : Type*}

/-- Two things a fold identifies differ by their side. -/
theorem Fold.side_ne_of_identified (f : Fold X Y) {a b : X} (hab : a ≠ b)
    (h : f.base a = f.base b) : f.side a ≠ f.side b := by
  intro hs
  exact hab (f.sep (Prod.ext h hs))

/-- A fold identifies at most two things: of any three with the same collapsed
state, two are equal. -/
theorem Fold.fibre_le_two (f : Fold X Y) {a b c : X}
    (hab : f.base a = f.base b) (hbc : f.base b = f.base c) :
    a = b ∨ b = c ∨ a = c := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have s1 := f.side_ne_of_identified h1 hab
  have s2 := f.side_ne_of_identified h2 hbc
  have s3 := f.side_ne_of_identified h3 (hab.trans hbc)
  cases ha : f.side a <;> cases hb : f.side b <;> cases hc : f.side c <;>
    simp_all

/-- **The side is new.** If the fold identifies anything, no function of the
collapsed state reproduces the side. -/
theorem Fold.side_not_of_base (f : Fold X Y) {a b : X} (hab : a ≠ b)
    (h : f.base a = f.base b) : ¬ ∃ g : Y → Bool, ∀ x, f.side x = g (f.base x) := by
  rintro ⟨g, hg⟩
  apply f.side_ne_of_identified hab h
  rw [hg a, hg b, h]

/-- **No collapse, no information.** A fold's side is a function of the collapsed
state exactly when the collapse identifies nothing. Before anything is
identified the side says nothing new; the moment two things are identified it
carries a bit nothing else does. -/
theorem Fold.side_of_base_iff (f : Fold X Y) :
    (∃ g : Y → Bool, ∀ x, f.side x = g (f.base x)) ↔ Function.Injective f.base := by
  classical
  constructor
  · rintro hg a b h
    by_contra hab
    exact f.side_not_of_base hab h hg
  · intro hinj
    refine ⟨fun y => if hy : ∃ x, f.base x = y then f.side hy.choose else false, fun x => ?_⟩
    have hx : ∃ x', f.base x' = f.base x := ⟨x, rfl⟩
    beta_reduce
    split
    · next h => exact congrArg f.side (hinj h.choose_spec).symm
    · next h => exact absurd hx h

/-- The identity is a fold that identifies nothing (side constant). -/
def Fold.unfolded (X : Type*) : Fold X X where
  base := id
  side := fun _ => false
  sep := fun a b h => by simpa using congrArg Prod.fst h

/-- A fold onto `Y` from `X` gives at most twice as many states. -/
theorem Fold.card_le [Fintype X] [Fintype Y] (f : Fold X Y) :
    Fintype.card X ≤ 2 * Fintype.card Y := by
  have := Fintype.card_le_of_injective _ f.sep
  simpa [Fintype.card_prod, Fintype.card_bool, mul_comm] using this

/-- **Order matters.** A later fold's side is a statement about the earlier fold's
collapsed state, so it is blind to the earlier fold's two leaves. -/
theorem later_side_blind (f : Fold X Y) (g : Fold Y Z) {a b : X}
    (h : f.base a = f.base b) : g.side (f.base a) = g.side (f.base b) := by
  rw [h]

/-- Two folds in sequence: the composite readout loses nothing. -/
theorem Fold.comp_injective (f : Fold X Y) (g : Fold Y Z) :
    Function.Injective (fun x => (g.base (f.base x), g.side (f.base x), f.side x)) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hy : f.base a = f.base b := g.sep (Prod.ext h1 h2)
  exact f.sep (Prod.ext hy h3)

universe u

/-- `n` folds in sequence take `X` to `Z`. -/
inductive FoldsTo : ℕ → Type u → Type u → Prop
  | refl (X : Type u) : FoldsTo 0 X X
  | step {n : ℕ} {X Y Z : Type u} : Fold X Y → FoldsTo n Y Z → FoldsTo (n + 1) X Z

/-- **n folds, n bits.** A sequence of `n` folds gives an injection into the final
collapsed state together with `n` yes/no values. -/
theorem FoldsTo.exists_injective {n : ℕ} {X Z : Type u} (h : FoldsTo n X Z) :
    ∃ e : X → Z × (Fin n → Bool), Function.Injective e := by
  induction h with
  | refl X => exact ⟨fun x => (x, Fin.elim0), fun a b hab => congrArg Prod.fst hab⟩
  | @step n X Y Z f _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨fun x => ((e (f.base x)).1, Fin.cons (f.side x) (e (f.base x)).2), ?_⟩
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    have hs : f.side a = f.side b := by simpa using congrFun h2 0
    have ht : (e (f.base a)).2 = (e (f.base b)).2 := by
      funext i; simpa using congrFun h2 i.succ
    have hy : f.base a = f.base b := he (Prod.ext h1 ht)
    exact f.sep (Prod.ext hy hs)

/-- What `n` folds can represent: `card X ≤ 2ⁿ · card Z`. -/
theorem FoldsTo.card_le {n : ℕ} {X Z : Type u} [Fintype X] [Fintype Z]
    (h : FoldsTo n X Z) : Fintype.card X ≤ 2 ^ n * Fintype.card Z := by
  classical
  obtain ⟨e, he⟩ := h.exists_injective
  have := Fintype.card_le_of_injective e he
  simpa [Fintype.card_prod, mul_comm] using this

/-! ## The hinge: the mode a fold adds -/

/-- An exact fold: every collapsed state has exactly two leaves. -/
structure ExactFold (X Y : Type*) where
  e : X ≃ Y × Bool

/-- An exact fold is a fold. -/
def ExactFold.toFold (f : ExactFold X Y) : Fold X Y where
  base := fun x => (f.e x).1
  side := fun x => (f.e x).2
  sep := fun a b h => f.e.injective (by simpa using h)

/-- The part of a field the collapse keeps: the sum over the two leaves. -/
def ExactFold.collapsed (f : ExactFold X Y) (φ : X → ℝ) : Y → ℝ :=
  fun y => φ (f.e.symm (y, true)) + φ (f.e.symm (y, false))

/-- **The hinge**: the relative motion of the two leaves. -/
def ExactFold.hinge (f : ExactFold X Y) (φ : X → ℝ) : Y → ℝ :=
  fun y => φ (f.e.symm (y, true)) - φ (f.e.symm (y, false))

/-- A field is recovered from what the collapse keeps and its hinge: the fold loses
nothing of the field, it splits it. -/
theorem ExactFold.recover (f : ExactFold X Y) (φ : X → ℝ) (x : X) :
    φ x = (f.collapsed φ (f.e x).1 + (if (f.e x).2 then 1 else -1) * f.hinge φ (f.e x).1) / 2 := by
  unfold collapsed hinge
  have hx : f.e.symm ((f.e x).1, (f.e x).2) = x := by simp
  cases hs : (f.e x).2 <;> simp only [hs] at hx ⊢ <;> rw [hx] <;> simp; ring

/-- **The hinge is what the collapse cannot see.** A field has zero hinge iff it is
a field on the collapsed state pulled back. -/
theorem ExactFold.hinge_eq_zero_iff (f : ExactFold X Y) (φ : X → ℝ) :
    f.hinge φ = 0 ↔ ∃ h : Y → ℝ, ∀ x, φ x = h (f.e x).1 := by
  constructor
  · intro hz
    refine ⟨fun y => φ (f.e.symm (y, true)), fun x => ?_⟩
    have hy := congrFun hz (f.e x).1
    simp only [hinge, Pi.zero_apply, sub_eq_zero] at hy
    show φ x = φ (f.e.symm ((f.e x).1, true))
    cases hs : (f.e x).2
    · have hx : f.e.symm ((f.e x).1, false) = x := by rw [← hs]; simp
      rw [hy, hx]
    · have hx : f.e.symm ((f.e x).1, true) = x := by rw [← hs]; simp
      rw [hx]
  · rintro ⟨h, hh⟩
    funext y
    simp [hinge, hh]

/-- Every field on the collapsed state is the hinge of some field: the added mode is
a whole new field on `Y`, independent of the collapsed one. -/
theorem ExactFold.hinge_surjective (f : ExactFold X Y) (c d : Y → ℝ) :
    ∃ φ : X → ℝ, f.collapsed φ = c ∧ f.hinge φ = d := by
  refine ⟨fun x => (c (f.e x).1 + (if (f.e x).2 then 1 else -1) * d (f.e x).1) / 2, ?_, ?_⟩ <;>
    funext y <;> simp [collapsed, hinge] <;> ring

/-- An exact fold doubles the states. -/
theorem ExactFold.card_eq [Fintype X] [Fintype Y] (f : ExactFold X Y) :
    Fintype.card X = 2 * Fintype.card Y := by
  rw [Fintype.card_congr f.e, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-! ## Folds of a chain: reflections of the index -/

/-- A fold of a chain about fold point `c` (in half-residues: `c = 2·centre`) pairs
residue `i` with `c - i`. -/
def reflect (c i : ℤ) : ℤ := c - i

theorem reflect_reflect (c d i : ℤ) : reflect d (reflect c i) = i + (d - c) := by
  unfold reflect; ring

/-- A single fold pairs in reversed order. -/
theorem reflect_strictAnti (c : ℤ) : StrictAnti (reflect c) := by
  intro a b h; unfold reflect; linarith

/-- Apply a list of folds, first fold first. -/
def reflectAll : List ℤ → ℤ → ℤ
  | [], i => i
  | c :: cs, i => reflectAll cs (reflect c i)

/-- **Parity.** A composite of `k` folds is `i ↦ (-1)^k i + t`. -/
theorem reflectAll_parity (cs : List ℤ) :
    ∃ t : ℤ, ∀ i, reflectAll cs i = (-1) ^ cs.length * i + t := by
  induction cs with
  | nil => exact ⟨0, fun i => by simp [reflectAll]⟩
  | cons c cs ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(-1) ^ cs.length * c + t, fun i => ?_⟩
    simp only [reflectAll, ht, reflect, List.length_cons, pow_succ]
    ring

/-- **A parallel pairing is never an odd number of folds.** If a composite of folds
pairs two residues in the same order, it is an even number of folds. -/
theorem even_of_order_preserving (cs : List ℤ) {a b : ℤ} (hab : a < b)
    (h : reflectAll cs a < reflectAll cs b) : Even cs.length := by
  obtain ⟨t, ht⟩ := reflectAll_parity cs
  rw [ht, ht] at h
  rcases Nat.even_or_odd cs.length with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h; linarith

/-- And an antiparallel pairing is an odd number. -/
theorem odd_of_order_reversing (cs : List ℤ) {a b : ℤ} (hab : a < b)
    (h : reflectAll cs b < reflectAll cs a) : Odd cs.length := by
  obtain ⟨t, ht⟩ := reflectAll_parity cs
  rw [ht, ht] at h
  rcases Nat.even_or_odd cs.length with he | ho
  · rw [he.neg_one_pow] at h; linarith
  · exact ho

/-! ## Audit -/

#print axioms Fold.side_not_of_base
#print axioms Fold.fibre_le_two
#print axioms Fold.side_of_base_iff
#print axioms FoldsTo.card_le
#print axioms later_side_blind
#print axioms ExactFold.hinge_eq_zero_iff
#print axioms ExactFold.hinge_surjective
#print axioms even_of_order_preserving
#print axioms odd_of_order_reversing

end Unification.CellBio.Folding.FoldAxiom
