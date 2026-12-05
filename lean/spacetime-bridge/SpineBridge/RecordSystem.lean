/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Record systems and emergent causal sets

A pre-geometric model of record events whose influence relation generates a
locally finite partial order (a Bombelli–Lee–Meyer–Sorkin causal set) with
cardinality as causal volume.

## i. Overview

A `RecordSystem` consists solely of a type of record events `E` and a direct
influence relation `influences : E → E → Prop`, with no spacetime manifold,
metric, or coordinates assumed. Two axioms are stated explicitly as structure
fields:

1. **Acyclicity (one-way collapse):** the irreflexive-transitive closure
   `Relation.TransGen influences` is irreflexive, so no record event can
   influence itself along any nonempty chain.
2. **Grain (local finiteness):** every Alexandrov / causal interval
   `{c | a ≤ c ≤ b}` in the reflexive-transitive closure is finite.

From these two pre-geometric assumptions alone, we prove that the
reflexive-transitive closure is a partial order (`causalPartialOrder`), that
the wrapped event type `CausalEvent R` carries a `LocallyFiniteOrder`
(a causal set in the Bombelli–Lee–Meyer–Sorkin sense), and we define
`volume a b` as the cardinality of the causal interval between `a` and `b`.

## ii. Key results

- `RecordSystem` : pre-geometric event system with one-way influence and grain.
- `RecordSystem.causalPartialOrder` : the reflexive-transitive closure is a `PartialOrder`.
- `CausalEvent.instLocallyFiniteOrder` : `(CausalEvent R, ≤)` is a locally finite poset.
- `RecordSystem.volume` : interval cardinality as discrete spacetime volume.
- `RecordSystem.volume_pos_iff`, `RecordSystem.volume_self`,
  `RecordSystem.volume_mono`, `RecordSystem.volume_superadditive`.

## iii. Table of contents

- A. Definition of `RecordSystem`
- B. Emergent partial order
- C. Locally finite causal intervals (BLMS causal set)
- D. Counting volume and basic properties

## iv. References

- L. Bombelli, J. Lee, D. Meyer, and R. D. Sorkin,
  *Space-time as a causal set*, Phys. Rev. Lett. 59 (1987), 521–524.
-/

@[expose] public section

namespace SpineBridge

/-!

## A. Definition of `RecordSystem`

-/

/-- A pre-geometric record system: events `E` equipped with a one-step influence
relation `influences` (record `a` can affect record `b`), with no spacetime
assumed.

The two structural assumptions are:
- `acyclic`: the irreflexive-transitive closure is acyclic (collapse is one-way;
  no record can influence itself).
- `locallyFinite`: every causal interval `{c | a ≤ c ≤ b}` is finite (grain). -/
structure RecordSystem (E : Type*) where
  /-- Direct influence relation: record `a` can affect record `b`. -/
  influences : E → E → Prop
  /-- One-way collapse: no record can influence itself through any nonempty chain. -/
  acyclic : ∀ a : E, ¬ Relation.TransGen influences a a
  /-- Grain: every causal interval between two events is finite. -/
  locallyFinite :
    ∀ a b : E,
      ({c : E | Relation.ReflTransGen influences a c ∧
        Relation.ReflTransGen influences c b}).Finite

namespace RecordSystem

variable {E : Type*} (R : RecordSystem E)

/-- The emergent causal order: reflexive-transitive closure of `influences`. -/
def causal (a b : E) : Prop :=
  Relation.ReflTransGen R.influences a b

/-- The strict emergent causal order: transitive (nonempty-chain) closure of `influences`. -/
def strictCausal (a b : E) : Prop :=
  Relation.TransGen R.influences a b

/-!

## B. Emergent partial order

-/

/-- Every event causally precedes itself. -/
lemma causal_refl (a : E) : R.causal a a :=
  Relation.ReflTransGen.refl

/-- Causal order is transitive. -/
lemma causal_trans {a b c : E} (hab : R.causal a b) (hbc : R.causal b c) :
    R.causal a c :=
  Relation.ReflTransGen.trans hab hbc

/-- Direct influence implies strict causal precedence. -/
lemma strictCausal_of_influences {a b : E} (h : R.influences a b) :
    R.strictCausal a b :=
  Relation.TransGen.single h

/-- Strict causal precedence implies weak causal precedence. -/
lemma causal_of_strictCausal {a b : E} (h : R.strictCausal a b) :
    R.causal a b :=
  Relation.TransGen.to_reflTransGen h

/-- Strict causal order is irreflexive (direct from acyclicity). -/
lemma strictCausal_irrefl (a : E) : ¬ R.strictCausal a a :=
  R.acyclic a

/-- Strict causal order is transitive. -/
lemma strictCausal_trans {a b c : E} (hab : R.strictCausal a b) (hbc : R.strictCausal b c) :
    R.strictCausal a c :=
  Relation.TransGen.trans hab hbc

/-- Weak causal order is antisymmetric: mutual causal reachability forces equality. -/
lemma causal_antisymm {a b : E} (hab : R.causal a b) (hba : R.causal b a) : a = b := by
  by_contra hne
  have h1 : R.strictCausal a b :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (Ne.symm hne)
  have h2 : R.strictCausal b a :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hba).resolve_left hne
  exact R.acyclic a (Relation.TransGen.trans h1 h2)

/-- Strict causal order coincides with weak causal order excluding equality. -/
lemma strictCausal_iff_causal_and_ne (a b : E) :
    R.strictCausal a b ↔ R.causal a b ∧ a ≠ b := by
  constructor
  · intro h
    refine ⟨Relation.TransGen.to_reflTransGen h, ?_⟩
    rintro rfl
    exact R.acyclic a h
  · rintro ⟨hab, hne⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hab).resolve_left (Ne.symm hne)

/-- Strict causal order coincides with `a ≤ b ∧ ¬ b ≤ a`. -/
lemma strictCausal_iff_causal_and_not_causal (a b : E) :
    R.strictCausal a b ↔ R.causal a b ∧ ¬ R.causal b a := by
  rw [R.strictCausal_iff_causal_and_ne]
  constructor
  · rintro ⟨hab, hne⟩
    exact ⟨hab, fun hba => hne (R.causal_antisymm hab hba)⟩
  · rintro ⟨hab, hnba⟩
    exact ⟨hab, fun heq => hnba (heq ▸ R.causal_refl a)⟩

/-- The reflexive-transitive closure of `R.influences` defines a `PartialOrder` on `E`,
with strict order equal to `R.strictCausal`. -/
@[instance_reducible]
def causalPartialOrder : PartialOrder E where
  le := R.causal
  lt := R.strictCausal
  le_refl := R.causal_refl
  le_trans _ _ _ := R.causal_trans
  le_antisymm _ _ := R.causal_antisymm
  lt_iff_le_not_ge a b := R.strictCausal_iff_causal_and_not_causal a b

/-!

## C. Locally finite causal intervals (BLMS causal set)

-/

/-- The Alexandrov / causal interval `{c | a ≤ c ≤ b}` in `R`. -/
def causalInterval (a b : E) : Set E :=
  {c | R.causal a c ∧ R.causal c b}

/-- Every causal interval in a `RecordSystem` is finite (the BLMS local finiteness condition). -/
lemma causalInterval_finite (a b : E) : (R.causalInterval a b).Finite :=
  R.locallyFinite a b

/-- The causal interval `{c | a ≤ c ≤ b}` packaged as a `Finset`. -/
noncomputable def causalIntervalFinset (a b : E) : Finset E :=
  (R.causalInterval_finite a b).toFinset

/-- Membership characterization for `causalIntervalFinset`. -/
@[simp]
lemma mem_causalIntervalFinset {a b c : E} :
    c ∈ R.causalIntervalFinset a b ↔ R.causal a c ∧ R.causal c b := by
  simp [causalIntervalFinset, causalInterval]

/-- A wrapper carrying the emergent causal `PartialOrder` and `LocallyFiniteOrder`
associated to a `RecordSystem`, exhibiting `(E, R.causal)` as a
Bombelli–Lee–Meyer–Sorkin causal set. -/
structure CausalEvent {E : Type*} (R : RecordSystem E) where
  /-- The underlying record event. -/
  val : E

namespace CausalEvent

@[ext]
lemma ext {E : Type*} {R : RecordSystem E} {x y : CausalEvent R} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; congr

/-- The emergent partial order on `CausalEvent R`. -/
instance instPartialOrder {E : Type*} {R : RecordSystem E} : PartialOrder (CausalEvent R) where
  le x y := R.causal x.val y.val
  lt x y := R.strictCausal x.val y.val
  le_refl x := R.causal_refl x.val
  le_trans _ _ _ := R.causal_trans
  le_antisymm _ _ h1 h2 := ext (R.causal_antisymm h1 h2)
  lt_iff_le_not_ge x y := R.strictCausal_iff_causal_and_not_causal x.val y.val

/-- Every `RecordSystem` induces a `LocallyFiniteOrder` (a Bombelli–Lee–Meyer–Sorkin
causal set) on `CausalEvent R`. -/
noncomputable instance instLocallyFiniteOrder {E : Type*} {R : RecordSystem E} :
    LocallyFiniteOrder (CausalEvent R) := by
  classical
  refine LocallyFiniteOrder.ofIcc' (CausalEvent R)
    (fun a b => (R.causalIntervalFinset a.val b.val).image CausalEvent.mk) ?_
  intro a b x
  simp only [Finset.mem_image, mem_causalIntervalFinset]
  constructor
  · rintro ⟨c, ⟨hac, hcb⟩, rfl⟩
    exact ⟨hac, hcb⟩
  · rintro ⟨hax, hxb⟩
    exact ⟨x.val, ⟨hax, hxb⟩, by cases x; rfl⟩

end CausalEvent

/-!

## D. Counting volume and basic properties

-/

/-- The discrete causal volume between `a` and `b`, defined as the cardinality of
the causal interval `{c | a ≤ c ≤ b}`. -/
noncomputable def volume (a b : E) : ℕ :=
  (R.causalIntervalFinset a b).card

/-- Causal volume is positive if and only if `a` causally precedes `b`. -/
lemma volume_pos_iff (a b : E) : 0 < R.volume a b ↔ R.causal a b := by
  unfold volume
  rw [Finset.card_pos]
  constructor
  · rintro ⟨c, hc⟩
    rw [mem_causalIntervalFinset] at hc
    exact R.causal_trans hc.1 hc.2
  · intro hab
    exact ⟨a, (mem_causalIntervalFinset R).mpr ⟨R.causal_refl a, hab⟩⟩

/-- Causal volume vanishes if and only if `a` does not causally precede `b`. -/
lemma volume_eq_zero_iff (a b : E) : R.volume a b = 0 ↔ ¬ R.causal a b := by
  rw [← R.volume_pos_iff a b]
  omega

/-- The causal volume from an event to itself is `1`. -/
lemma volume_self (a : E) : R.volume a a = 1 := by
  unfold volume
  have h : R.causalIntervalFinset a a = {a} := by
    ext c
    simp only [mem_causalIntervalFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨hac, hca⟩
      exact R.causal_antisymm hca hac
    · intro hca
      rw [hca]
      exact ⟨R.causal_refl a, R.causal_refl a⟩
  rw [h, Finset.card_singleton]

/-- Strictly causally ordered events have causal volume at least `2`. -/
lemma volume_ge_two_of_strictCausal {a b : E} (hab : R.strictCausal a b) :
    2 ≤ R.volume a b := by
  classical
  obtain ⟨hle, hne⟩ := (R.strictCausal_iff_causal_and_ne a b).mp hab
  have hsub : ({a, b} : Finset E) ⊆ R.causalIntervalFinset a b := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [mem_causalIntervalFinset]
    rcases hc with hca | hcb
    · rw [hca]
      exact ⟨R.causal_refl a, hle⟩
    · rw [hcb]
      exact ⟨hle, R.causal_refl b⟩
  calc 2 = ({a, b} : Finset E).card := (Finset.card_pair hne).symm
    _ ≤ (R.causalIntervalFinset a b).card := Finset.card_le_card hsub

/-- Causal volume is monotone under enlarging the interval. -/
lemma volume_mono {a b c d : E} (hab : R.causal a b) (hcd : R.causal c d) :
    R.volume b c ≤ R.volume a d := by
  unfold volume
  refine Finset.card_le_card fun x hx => ?_
  rw [mem_causalIntervalFinset] at hx ⊢
  exact ⟨R.causal_trans hab hx.1, R.causal_trans hx.2 hcd⟩

/-- Causal volume is superadditive along causal chains:
`volume a b + volume b c ≤ volume a c + 1` (accounting for the shared endpoint `b`). -/
lemma volume_superadditive {a b c : E} (hab : R.causal a b) (hbc : R.causal b c) :
    R.volume a b + R.volume b c ≤ R.volume a c + 1 := by
  classical
  unfold volume
  have hunion :
      R.causalIntervalFinset a b ∪ R.causalIntervalFinset b c ⊆ R.causalIntervalFinset a c := by
    intro x hx
    rw [Finset.mem_union, mem_causalIntervalFinset, mem_causalIntervalFinset] at hx
    rw [mem_causalIntervalFinset]
    rcases hx with ⟨hax, hxb⟩ | ⟨hbx, hxc⟩
    · exact ⟨hax, R.causal_trans hxb hbc⟩
    · exact ⟨R.causal_trans hab hbx, hxc⟩
  have hinter :
      R.causalIntervalFinset a b ∩ R.causalIntervalFinset b c = {b} := by
    ext x
    simp only [Finset.mem_inter, mem_causalIntervalFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hxb⟩, ⟨hbx, _⟩⟩
      exact R.causal_antisymm hxb hbx
    · intro hxb
      rw [hxb]
      exact ⟨⟨hab, R.causal_refl b⟩, ⟨R.causal_refl b, hbc⟩⟩
  have hcard := Finset.card_union_add_card_inter
    (R.causalIntervalFinset a b) (R.causalIntervalFinset b c)
  rw [hinter, Finset.card_singleton] at hcard
  have hle := Finset.card_le_card hunion
  omega

end RecordSystem

end SpineBridge
