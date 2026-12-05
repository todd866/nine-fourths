/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SpineBridge.RecordSystem
public import Physlib.Relativity.Causality.CausallyFollows
public import Physlib.Relativity.Special.ProperTime
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

/-!
# Minkowski spacetime as an instance of `RecordSystem`

Observed Minkowski spacetime's causal structure (Physlib's `Lorentz.Vector.causallyFollows`)
is a partial order whose restriction to any finite subset or to the integer Minkowski
lattice `ℤ^(1+d)` (in particular `d = 3`) satisfies the `RecordSystem` axioms.

## i. Overview

We first prove that Physlib's `Lorentz.Vector.causallyFollows` on `SpaceTime d` is
reflexive, transitive, and antisymmetric, so the strict relation
`strictCausallyFollows p q := causallyFollows p q ∧ p ≠ q` is a strict partial order.
Consequently, for any injective map into `SpaceTime d`, pulling back
`strictCausallyFollows` yields an acyclic influence relation whose reflexive-transitive
closure recovers `causallyFollows`.

We then verify the grain (local finiteness) condition for:
1. Any finite subset `S : Finset (SpaceTime d)` (`minkowskiFinite_is_instance`), and
2. The integer Minkowski lattice `MinkowskiLattice d := Fin 1 ⊕ Fin d → ℤ` in arbitrary
   spatial dimension `d` (`minkowskiLattice_is_instance d`), specialized to `3+1`
   dimensions as `minkowski_is_instance`.

This shows that observed Minkowski spacetime's causal structure is one model of the
pre-geometric `RecordSystem` order.

## ii. Key results

- `causallyFollows_refl`, `causallyFollows_trans`, `causallyFollows_antisymm` :
  Physlib's `causallyFollows` is a partial order on `SpaceTime d`.
- `strictCausallyFollows` : `causallyFollows` excluding equality.
- `minkowskiFinite_is_instance` : any finite event set in `SpaceTime d` is a `RecordSystem`.
- `minkowskiLattice_is_instance` : the integer lattice `ℤ^(1+d)` in `SpaceTime d` is a
  `RecordSystem`.
- `minkowski_is_instance` : the `d = 3` (`3+1` dimensional) integer Minkowski lattice is a
  `RecordSystem` whose emergent causal order equals Physlib's `causallyFollows`.

## iii. Table of contents

- A. Order properties of Physlib's `causallyFollows`
- B. Finite subsets of `SpaceTime d` as `RecordSystem` instances
- C. The integer Minkowski lattice as a `RecordSystem` instance (`minkowski_is_instance`)

## iv. References

- Physlib: `Physlib.Relativity.Causality.Basic`, `Physlib.Relativity.Causality.CausallyFollows`,
  `Physlib.Relativity.Special.ProperTime`.
-/

@[expose] public section

namespace SpineBridge

open Lorentz Vector

/-!

## A. Order properties of Physlib's `causallyFollows`

-/

/-- Translation invariance of Physlib's `causallyFollows`: `q` causally follows `p`
if and only if `q - p` causally follows `0`. -/
lemma causallyFollows_iff_zero_sub {d : ℕ} (p q : SpaceTime d) :
    causallyFollows p q ↔ causallyFollows 0 (q - p) := by
  simp only [causallyFollows, interiorFutureLightCone, futureLightConeBoundary,
    Set.mem_ofPred_eq, sub_zero]

/-- Characterization of Physlib's `causallyFollows p q` by Minkowski norm squared
and time component of `q - p`. -/
lemma causallyFollows_iff_norm_sq_and_time {d : ℕ} (p q : SpaceTime d) :
    causallyFollows p q ↔ 0 ≤ ⟪q - p, q - p⟫ₘ ∧ 0 ≤ (q - p).timeComponent := by
  rw [causallyFollows_iff_zero_sub, causallyFollows_zero_iff]

/-- Physlib's `causallyFollows` is reflexive. -/
lemma causallyFollows_refl {d : ℕ} (p : SpaceTime d) : causallyFollows p p := by
  rw [causallyFollows_iff_norm_sq_and_time]
  simp

/-- Physlib's `causallyFollows` is transitive (via Physlib's cone additivity lemma). -/
lemma causallyFollows_trans {d : ℕ} {p q r : SpaceTime d}
    (hpq : causallyFollows p q) (hqr : causallyFollows q r) :
    causallyFollows p r := by
  rw [causallyFollows_iff_zero_sub] at hpq hqr ⊢
  have hsum : r - p = (q - p) + (r - q) := by abel
  rw [hsum]
  exact causallyFollows_zero_add_of_causallyFollows hpq hqr

/-- Physlib's `causallyFollows` is antisymmetric. -/
lemma causallyFollows_antisymm {d : ℕ} {p q : SpaceTime d}
    (hpq : causallyFollows p q) (hqp : causallyFollows q p) : p = q := by
  have hpq0 := causallyFollows_zero_sub hpq
  have hqp0 := causallyFollows_zero_sub hqp
  have ht1 : 0 ≤ (q - p).timeComponent := (causallyFollows_zero_iff.mp hpq0).2
  have ht2 : 0 ≤ (p - q).timeComponent := (causallyFollows_zero_iff.mp hqp0).2
  have htsub : (p - q).timeComponent = -(q - p).timeComponent := by
    simp [timeComponent]
  have ht0 : (q - p).timeComponent = 0 := by linarith
  have hsp_le : ‖(q - p).spatialPart‖ ≤ 0 := by
    have := norm_spatialPart_le_timeComponent_of_causallyFollows hpq0
    linarith
  have hsp0 : (q - p).spatialPart = 0 :=
    norm_eq_zero.mp (le_antisymm hsp_le (norm_nonneg _))
  have hdiff : q - p = 0 := eq_zero_of_timeComponent_of_spatialPart ht0 hsp0
  exact (sub_eq_zero.mp hdiff).symm

/-- Physlib's strict causal relation: `q` causally follows `p` and `p ≠ q`. -/
def strictCausallyFollows {d : ℕ} (p q : SpaceTime d) : Prop :=
  causallyFollows p q ∧ p ≠ q

/-- `strictCausallyFollows` is irreflexive. -/
lemma strictCausallyFollows_irrefl {d : ℕ} (p : SpaceTime d) :
    ¬ strictCausallyFollows p p :=
  fun h => h.2 rfl

/-- `strictCausallyFollows` is transitive. -/
lemma strictCausallyFollows_trans {d : ℕ} {p q r : SpaceTime d}
    (hpq : strictCausallyFollows p q) (hqr : strictCausallyFollows q r) :
    strictCausallyFollows p r := by
  refine ⟨causallyFollows_trans hpq.1 hqr.1, ?_⟩
  rintro rfl
  exact hpq.2 (causallyFollows_antisymm hpq.1 hqr.1)

/-- Along any strict causal step in Minkowski space, time strictly advances. -/
lemma timeComponent_pos_of_strictCausallyFollows {d : ℕ} {p q : SpaceTime d}
    (h : strictCausallyFollows p q) : 0 < (q - p).timeComponent := by
  have h0 := causallyFollows_zero_sub h.1
  have ht : 0 ≤ (q - p).timeComponent := (causallyFollows_zero_iff.mp h0).2
  refine lt_of_le_of_ne ht fun heq => h.2 ?_
  have ht0 : (q - p).timeComponent = 0 := heq.symm
  have hsp_le : ‖(q - p).spatialPart‖ ≤ 0 := by
    have := norm_spatialPart_le_timeComponent_of_causallyFollows h0
    linarith
  have hsp0 : (q - p).spatialPart = 0 :=
    norm_eq_zero.mp (le_antisymm hsp_le (norm_nonneg _))
  exact (sub_eq_zero.mp (eq_zero_of_timeComponent_of_spatialPart ht0 hsp0)).symm

/-- For any causally ordered pair `p ≤ q`, every spatial displacement coordinate is
bounded in absolute value by the time displacement (light-cone speed bound `|Δxᵢ| ≤ Δt`). -/
lemma abs_spatial_le_timeComponent_of_causallyFollows {d : ℕ} {p q : SpaceTime d}
    (h : causallyFollows p q) (i : Fin d) :
    |(q - p) (Sum.inr i)| ≤ (q - p).timeComponent := by
  obtain ⟨hnorm, htime⟩ := (causallyFollows_iff_norm_sq_and_time p q).mp h
  rw [minkowskiProduct_toCoord] at hnorm
  have hsingle : (q - p) (Sum.inr i) * (q - p) (Sum.inr i) ≤
      ∑ j : Fin d, (q - p) (Sum.inr j) * (q - p) (Sum.inr j) :=
    Finset.single_le_sum (f := fun j : Fin d => (q - p) (Sum.inr j) * (q - p) (Sum.inr j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hsq : (q - p) (Sum.inr i) * (q - p) (Sum.inr i) ≤
      (q - p).timeComponent * (q - p).timeComponent := by
    change _ ≤ (q - p) (Sum.inl 0) * (q - p) (Sum.inl 0)
    linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Helper: any nonempty chain of pulled-back strict causal steps is a strict causal step. -/
lemma pullback_strictCausallyFollows_transGen {E : Type*} {d : ℕ} (f : E → SpaceTime d)
    {a b : E} (h : Relation.TransGen (fun x y => strictCausallyFollows (f x) (f y)) a b) :
    strictCausallyFollows (f a) (f b) := by
  induction h with
  | single hxy => exact hxy
  | tail _ hyz ih => exact strictCausallyFollows_trans ih hyz

/-- Helper: pulling back `strictCausallyFollows` along any map yields an acyclic relation. -/
lemma pullback_strictCausallyFollows_acyclic {E : Type*} {d : ℕ} (f : E → SpaceTime d)
    (a : E) : ¬ Relation.TransGen (fun x y => strictCausallyFollows (f x) (f y)) a a :=
  fun h => strictCausallyFollows_irrefl (f a) (pullback_strictCausallyFollows_transGen f h)

/-- Helper: for an injective map `f : E → SpaceTime d`, the reflexive-transitive closure
of pulled-back `strictCausallyFollows` is exactly pulled-back `causallyFollows`. -/
lemma pullback_strictCausallyFollows_reflTransGen_iff {E : Type*} {d : ℕ}
    {f : E → SpaceTime d} (hf : Function.Injective f) (a b : E) :
    Relation.ReflTransGen (fun x y => strictCausallyFollows (f x) (f y)) a b ↔
      causallyFollows (f a) (f b) := by
  constructor
  · intro h
    induction h with
    | refl => exact causallyFollows_refl (f a)
    | tail _ hxy ih => exact causallyFollows_trans ih hxy.1
  · intro h
    by_cases hab : a = b
    · subst hab
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨h, fun heq => hab (hf heq)⟩

/-!

## B. Finite subsets of `SpaceTime d` as `RecordSystem` instances

-/

/-- Any finite subset `S : Finset (SpaceTime d)` equipped with Physlib's strict causal
relation `strictCausallyFollows` is a `RecordSystem`. -/
def minkowskiFinite_is_instance {d : ℕ} (S : Finset (SpaceTime d)) :
    RecordSystem {p : SpaceTime d // p ∈ S} where
  influences p q := strictCausallyFollows p.val q.val
  acyclic := pullback_strictCausallyFollows_acyclic Subtype.val
  locallyFinite _ _ := Set.toFinite _

/-- On any finite subset of `SpaceTime d`, the emergent causal order of
`minkowskiFinite_is_instance` equals Physlib's `causallyFollows`. -/
lemma minkowskiFinite_is_instance_causal_iff {d : ℕ} (S : Finset (SpaceTime d))
    (p q : {x : SpaceTime d // x ∈ S}) :
    (minkowskiFinite_is_instance S).causal p q ↔ causallyFollows p.val q.val :=
  pullback_strictCausallyFollows_reflTransGen_iff Subtype.val_injective p q

/-!

## C. The integer Minkowski lattice as a `RecordSystem` instance (`minkowski_is_instance`)

-/

/-- The `(1 + d)`-dimensional integer lattice of Minkowski spacetime events:
integer time coordinate `Sum.inl 0` and `d` integer spatial coordinates `Sum.inr i`. -/
abbrev MinkowskiLattice (d : ℕ := 3) : Type := Fin 1 ⊕ Fin d → ℤ

/-- Canonical embedding of the integer lattice `MinkowskiLattice d` into Physlib's
`SpaceTime d` (= `Lorentz.Vector d`). -/
def latticeToSpaceTime {d : ℕ} (x : MinkowskiLattice d) : SpaceTime d :=
  ⟨fun μ => (x μ : ℝ)⟩

@[simp]
lemma latticeToSpaceTime_apply {d : ℕ} (x : MinkowskiLattice d) (μ : Fin 1 ⊕ Fin d) :
    latticeToSpaceTime x μ = (x μ : ℝ) := rfl

lemma latticeToSpaceTime_zero {d : ℕ} :
    latticeToSpaceTime (0 : MinkowskiLattice d) = (0 : SpaceTime d) := by
  ext μ
  simp

/-- The lattice embedding into `SpaceTime d` is injective. -/
lemma latticeToSpaceTime_injective {d : ℕ} :
    Function.Injective (latticeToSpaceTime (d := d)) := by
  intro x y h
  funext μ
  have hμ : (x μ : ℝ) = (y μ : ℝ) := congrArg (fun v : SpaceTime d => v μ) h
  exact Int.cast_injective hμ

/-- Direct influence on the integer Minkowski lattice: Physlib's `causallyFollows`
excluding equality. -/
def latticeInfluences {d : ℕ} (p q : MinkowskiLattice d) : Prop :=
  strictCausallyFollows (latticeToSpaceTime p) (latticeToSpaceTime q)

/-- `latticeInfluences` is acyclic (no closed causal chains). -/
lemma latticeInfluences_acyclic {d : ℕ} (a : MinkowskiLattice d) :
    ¬ Relation.TransGen (latticeInfluences (d := d)) a a :=
  pullback_strictCausallyFollows_acyclic (latticeToSpaceTime (d := d)) a

/-- The reflexive-transitive closure of `latticeInfluences` is exactly Physlib's
`causallyFollows` restricted to the integer lattice. -/
lemma lattice_causal_iff {d : ℕ} (p q : MinkowskiLattice d) :
    Relation.ReflTransGen (latticeInfluences (d := d)) p q ↔
      causallyFollows (latticeToSpaceTime p) (latticeToSpaceTime q) :=
  pullback_strictCausallyFollows_reflTransGen_iff latticeToSpaceTime_injective p q

/-- Coordinate box bounds for any lattice point in the causal diamond between `a` and `b`. -/
lemma lattice_causal_interval_bounds {d : ℕ} {a b c : MinkowskiLattice d}
    (hac : causallyFollows (latticeToSpaceTime a) (latticeToSpaceTime c))
    (hcb : causallyFollows (latticeToSpaceTime c) (latticeToSpaceTime b)) :
    (a (Sum.inl 0) ≤ c (Sum.inl 0) ∧ c (Sum.inl 0) ≤ b (Sum.inl 0)) ∧
      ∀ i : Fin d,
        a (Sum.inr i) - (b (Sum.inl 0) - a (Sum.inl 0)) ≤ c (Sum.inr i) ∧
          c (Sum.inr i) ≤ a (Sum.inr i) + (b (Sum.inl 0) - a (Sum.inl 0)) := by
  have ht1 : (0 : ℝ) ≤ (c (Sum.inl 0) : ℝ) - (a (Sum.inl 0) : ℝ) :=
    (causallyFollows_iff_norm_sq_and_time _ _).mp hac |>.2
  have ht2 : (0 : ℝ) ≤ (b (Sum.inl 0) : ℝ) - (c (Sum.inl 0) : ℝ) :=
    (causallyFollows_iff_norm_sq_and_time _ _).mp hcb |>.2
  have ha_le_c : a (Sum.inl 0) ≤ c (Sum.inl 0) := by
    exact_mod_cast (sub_nonneg.mp ht1)
  have hc_le_b : c (Sum.inl 0) ≤ b (Sum.inl 0) := by
    exact_mod_cast (sub_nonneg.mp ht2)
  refine ⟨⟨ha_le_c, hc_le_b⟩, fun i => ?_⟩
  have hsp : |(c (Sum.inr i) : ℝ) - (a (Sum.inr i) : ℝ)| ≤
      (c (Sum.inl 0) : ℝ) - (a (Sum.inl 0) : ℝ) :=
    abs_spatial_le_timeComponent_of_causallyFollows hac i
  have hsp' := abs_le.mp hsp
  have hlo_r : ((a (Sum.inr i) - (b (Sum.inl 0) - a (Sum.inl 0)) : ℤ) : ℝ) ≤
      (c (Sum.inr i) : ℝ) := by
    push_cast
    linarith [hsp'.1, ht2]
  have hhi_r : (c (Sum.inr i) : ℝ) ≤
      ((a (Sum.inr i) + (b (Sum.inl 0) - a (Sum.inl 0)) : ℤ) : ℝ) := by
    push_cast
    linarith [hsp'.2, ht2]
  exact ⟨by exact_mod_cast hlo_r, by exact_mod_cast hhi_r⟩

/-- Every causal interval in the integer Minkowski lattice `MinkowskiLattice d` is finite
(bounded inside an explicit coordinate box in `ℤ^(1+d)`). -/
lemma lattice_causalInterval_finite {d : ℕ} (a b : MinkowskiLattice d) :
    ({c : MinkowskiLattice d |
      Relation.ReflTransGen (latticeInfluences (d := d)) a c ∧
      Relation.ReflTransGen (latticeInfluences (d := d)) c b}).Finite := by
  let T : ℤ := b (Sum.inl 0) - a (Sum.inl 0)
  let box : Finset (MinkowskiLattice d) :=
    Fintype.piFinset fun μ =>
      match μ with
      | Sum.inl _ => Finset.Icc (a (Sum.inl 0)) (b (Sum.inl 0))
      | Sum.inr i => Finset.Icc (a (Sum.inr i) - T) (a (Sum.inr i) + T)
  refine box.finite_toSet.subset fun c hc => ?_
  rcases hc with ⟨hac, hcb⟩
  rw [lattice_causal_iff] at hac hcb
  obtain ⟨⟨ht1, ht2⟩, hsp⟩ := lattice_causal_interval_bounds hac hcb
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro μ
  rcases μ with j | i
  · fin_cases j
    exact Finset.mem_Icc.mpr ⟨ht1, ht2⟩
  · exact Finset.mem_Icc.mpr (hsp i)

/-- The `(1 + d)`-dimensional integer Minkowski lattice with Physlib's strict causal
relation is an instance of `RecordSystem`. -/
def minkowskiLattice_is_instance (d : ℕ) : RecordSystem (MinkowskiLattice d) where
  influences := latticeInfluences (d := d)
  acyclic := latticeInfluences_acyclic (d := d)
  locallyFinite := lattice_causalInterval_finite (d := d)

/-- The `3 + 1`-dimensional (`d = 3`) integer Minkowski lattice in Physlib's `SpaceTime 3`,
with influences given by Physlib's `causallyFollows` excluding equality, is an instance of
`RecordSystem`. This exhibits observed Minkowski spacetime's causal structure as a model of
the emergent pre-geometric order. -/
def minkowski_is_instance : RecordSystem (MinkowskiLattice 3) :=
  minkowskiLattice_is_instance 3

/-- The emergent causal order on `minkowskiLattice_is_instance d` agrees with Physlib's
`Lorentz.Vector.causallyFollows`. -/
lemma minkowskiLattice_is_instance_causal_iff (d : ℕ) (p q : MinkowskiLattice d) :
    (minkowskiLattice_is_instance d).causal p q ↔
      causallyFollows (latticeToSpaceTime p) (latticeToSpaceTime q) :=
  lattice_causal_iff p q

/-- The emergent causal order on `minkowski_is_instance` (`d = 3`) agrees with Physlib's
`Lorentz.Vector.causallyFollows`. -/
lemma minkowski_is_instance_causal_iff (p q : MinkowskiLattice 3) :
    minkowski_is_instance.causal p q ↔
      causallyFollows (latticeToSpaceTime p) (latticeToSpaceTime q) :=
  lattice_causal_iff p q

/-- Causal intervals in `minkowski_is_instance` coincide with lattice intersections of
Physlib's `Lorentz.Vector.causalDiamond`. -/
lemma minkowski_is_instance_interval_eq_diamond (p q : MinkowskiLattice 3) :
    latticeToSpaceTime '' (minkowski_is_instance.causalInterval p q) =
      Set.range (latticeToSpaceTime (d := 3)) ∩
        causalDiamond (latticeToSpaceTime p) (latticeToSpaceTime q) := by
  ext x
  simp only [Set.mem_image, RecordSystem.causalInterval, Set.mem_ofPred_eq,
    minkowski_is_instance_causal_iff, Set.mem_inter_iff, Set.mem_range, causalDiamond]
  constructor
  · rintro ⟨c, ⟨hpc, hcq⟩, rfl⟩
    exact ⟨⟨c, rfl⟩, hpc, hcq⟩
  · rintro ⟨⟨c, rfl⟩, hpc, hcq⟩
    exact ⟨c, ⟨hpc, hcq⟩, rfl⟩

end SpineBridge
