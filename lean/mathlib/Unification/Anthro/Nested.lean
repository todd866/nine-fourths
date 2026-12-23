/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Partition.Finpartition
import Unification.Anthro.Price

/-!
# Nested Multilevel Societies, Partition Chains, and Scaling Ratios

Formalization of multilevel social organization as a chain of nested partitions of a
finite set of individuals (`Mathlib.Order.Partition.Finpartition` and the `Setoid` lattice),
its exact `k`-level Price decomposition, and an honest mathematical test of the scaling
ratio near 3.

## Verified references

* Comparative primate studies document multilevel social systems in nonhuman primates and
  humans (one-male units nested inside clans, bands, and troops).
* W.-X. Zhou, D. Sornette, R. A. Hill, R. I. M. Dunbar (2005), *Discrete hierarchical
  organization of social group sizes*, Proceedings of the Royal Society B **272**(1561),
  439–444, doi `10.1098/rspb.2004.2970`.
* M. J. Hamilton, B. T. Milne, R. S. Walker, O. Burger, J. H. Brown (2007), *The complex
  structure of hunter–gatherer social networks*, Proceedings of the Royal Society B
  **274**(1622), 2195–2203, doi `10.1098/rspb.2007.0564`.
* G. R. Price (1972), *Extension of covariance selection mathematics*, Annals of Human
  Genetics **35**(4), 485–490, doi `10.1111/j.1469-1809.1957.tb01874.x`.

## Main results

1. **Setoid–Finpartition bridge** (`ofSetSetoid_mono`, `le_iff_samePart`,
   `MultilevelSociety.ofSetoidChain`). A monotone chain of decidable equivalence
   relations starting at equality and ending at the universal relation on `s`
   induces nested partitions `⊥ = P₀ ≤ P₁ ≤ … ≤ P_k = ⊤`.
2. **Aggregation and selection**. Each part's weight is the sum of its members' weights
   (`weightAt_eq_sum_part`). For nonnegative weights, its weight times its induced mean
   equals the members' weighted sum (`weightAt_mul_meanAt_eq_sum_part`). Division recovers
   the weighted average for positive-weight parts.
   For a nonempty population with normalized nonnegative weights and nonzero mean fitness,
   `multilevel_society_price_decomposition` gives
   `w̄ · Δz̄ = (∑ l ∈ range k, levelSelection l) + E[w · (z' - z)]`.
   Each selection term averages the covariance of child fitness and trait means within
   each parent at level `l + 1`, weighted by parent mass.
3. **Layer sizes and scaling ratios**. For nonempty `s` and `l < k`, the scaling ratio
   is the mean number of children per parent and is at least one
   (`scalingRatio_eq_branching_factor`, `scalingRatio_ge_one`). Across these levels
   the ratios multiply to `|s|` and their logs sum to `log |s|`
   (`prod_scalingRatio_eq_card`, `sum_log_scalingRatio_eq_log_card`).
4. **Coordination costs**. Fix `c > 0` and `N > 1`.
   * The path cost `c · b · (log N / log b)` has a unique minimum at `e` over real
     `b > 1` and at `3` over integers `n ≥ 2` (`coordinationCost_min_at_exp_one`,
     `coordinationCost_integer_min_at_three`).
   * For `α > 0`, replacing `b` in the numerator by `b^α` moves the unique minimum
     over real `b > 1` to `exp(1 / α)` (`powerCoordinationCost_min_at_exp_inv`).
   * Summing over all internal nodes of a full tree with uniform branching gives
     `c · (N - 1) · b / (b - 1)`. Its real extension strictly decreases for `b > 1`
     (`totalTreeCost_strictAntiOn`). A flat layer minimizes cost if `N` is the largest
     feasible branching factor.
   * Reported ratios near three and four provide context for these comparisons.
     The optimization theorems use neither estimate as a hypothesis.
-/

namespace Unification.Anthro.Nested

noncomputable section

open Finset BigOperators Unification.Anthro.Price

section PartitionBridge

variable {ι : Type*} [DecidableEq ι]

/-- Monotonicity of `Finpartition.ofSetSetoid`: a finer equivalence relation yields a
finer `Finpartition` of `s`. -/
theorem ofSetSetoid_mono {r₁ r₂ : Setoid ι} [DecidableRel r₁.r] [DecidableRel r₂.r]
    (h : r₁ ≤ r₂) (s : Finset ι) :
    Finpartition.ofSetSetoid r₁ s ≤ Finpartition.ofSetSetoid r₂ s := by
  intro a ha
  rw [Finpartition.ofSetSetoid_parts, mem_image] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  refine ⟨{b ∈ s | r₂.r x b}, ?_, ?_⟩
  · rw [Finpartition.ofSetSetoid_parts, mem_image]
    exact ⟨x, hx, rfl⟩
  · intro y hy
    rw [mem_filter] at hy ⊢
    exact ⟨hy.1, h hy.2⟩

/-- Refinement of `Finpartition s` is equivalent to inclusion of same-part equivalence
relations on `s`. -/
theorem le_iff_samePart {s : Finset ι} (P Q : Finpartition s) :
    P ≤ Q ↔ ∀ x ∈ s, ∀ y ∈ s, P.part x = P.part y → Q.part x = Q.part y := by
  constructor
  · intro hPQ x hx y hy hxy
    obtain ⟨b, hb, hsub⟩ := hPQ (P.part_mem.mpr hx)
    have hxb : x ∈ b := hsub (P.mem_part hx)
    have hyb : y ∈ b := hsub (by rw [hxy]; exact P.mem_part hy)
    rw [Q.part_eq_of_mem hb hxb, Q.part_eq_of_mem hb hyb]
  · intro h a ha
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ha
    have hxs : x ∈ s := P.subset ha hx
    refine ⟨Q.part x, Q.part_mem.mpr hxs, ?_⟩
    intro y hy
    have hys : y ∈ s := P.subset ha hy
    have hpxy : P.part x = P.part y := by
      rw [P.part_eq_of_mem ha hx, P.part_eq_of_mem ha hy]
    have hqxy : Q.part x = Q.part y := h x hxs y hys hpxy
    rw [hqxy]
    exact Q.mem_part hys

lemma parts_top_of_nonempty {s : Finset ι} (hs : s.Nonempty) :
    (⊤ : Finpartition s).parts = {s} := by
  have hsub : (⊤ : Finpartition s).parts ⊆ {s} := Finpartition.parts_top_subset s
  have hne : (⊤ : Finpartition s).parts.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsup := (⊤ : Finpartition s).sup_parts
    rw [hemp, sup_empty] at hsup
    exact hs.ne_empty hsup.symm
  obtain ⟨a, ha⟩ := hne
  have has : a = s := mem_singleton.mp (hsub ha)
  subst has
  exact Subset.antisymm hsub (singleton_subset_iff.mpr ha)

lemma card_parts_pos {s : Finset ι} (hs : s.Nonempty) (P : Finpartition s) :
    0 < P.parts.card := by
  obtain ⟨x, hx⟩ := hs
  exact card_pos.mpr ⟨P.part x, P.part_mem.mpr hx⟩

/-- Canonical parent map from parts of a finer partition `P` to parts of a coarser
partition `Q` (`P ≤ Q`): every part `a ∈ P.parts` is sent to the unique part of `Q`
containing `a`. -/
def parentPart {s : Finset ι} {P Q : Finpartition s} (_ : P ≤ Q) (a : Finset ι) : Finset ι :=
  if ha : a.Nonempty then Q.part ha.choose else ∅

theorem parentPart_eq_part {s : Finset ι} {P Q : Finpartition s} (hPQ : P ≤ Q)
    {a : Finset ι} (ha : a ∈ P.parts) {x : ι} (hx : x ∈ a) :
    parentPart hPQ a = Q.part x := by
  have hne : a.Nonempty := ⟨x, hx⟩
  unfold parentPart
  rw [dite_eq_left hne]
  have hch : hne.choose ∈ a := hne.choose_spec
  obtain ⟨b, hb, hsub⟩ := hPQ ha
  rw [Q.part_eq_of_mem hb (hsub hch), Q.part_eq_of_mem hb (hsub hx)]

theorem parentPart_mem {s : Finset ι} {P Q : Finpartition s} (hPQ : P ≤ Q)
    {a : Finset ι} (ha : a ∈ P.parts) :
    parentPart hPQ a ∈ Q.parts := by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ha
  rw [parentPart_eq_part hPQ ha hx]
  exact Q.part_mem.mpr (P.subset ha hx)

theorem subset_parentPart {s : Finset ι} {P Q : Finpartition s} (hPQ : P ≤ Q)
    {a : Finset ι} (ha : a ∈ P.parts) :
    a ⊆ parentPart hPQ a := by
  intro x hx
  rw [parentPart_eq_part hPQ ha hx]
  exact Q.mem_part (P.subset ha hx)

theorem parentPart_unique {s : Finset ι} {P Q : Finpartition s} (hPQ : P ≤ Q)
    {a b : Finset ι} (ha : a ∈ P.parts) (hb : b ∈ Q.parts) (hab : a ⊆ b) :
    parentPart hPQ a = b := by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ha
  rw [parentPart_eq_part hPQ ha hx]
  exact Q.part_eq_of_mem hb (hab hx)

theorem biUnion_fiber_parentPart {s : Finset ι} {P Q : Finpartition s} (hPQ : P ≤ Q)
    {b : Finset ι} (hb : b ∈ Q.parts) :
    (groupFiber P.parts (parentPart hPQ) b).biUnion id = b := by
  ext x
  simp only [mem_biUnion, id_eq, groupFiber, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hpa⟩, hxa⟩
    have hsub := subset_parentPart hPQ ha
    rw [hpa] at hsub
    exact hsub hxa
  · intro hxb
    have hxs : x ∈ s := Q.subset hb hxb
    refine ⟨P.part x, ⟨P.part_mem.mpr hxs, ?_⟩, P.mem_part hxs⟩
    rw [parentPart_eq_part hPQ (P.part_mem.mpr hxs) (P.mem_part hxs)]
    exact Q.part_eq_of_mem hb hxb

end PartitionBridge

section MultilevelSocietyDef

variable {ι : Type*} [DecidableEq ι]

/-- A `k`-level multilevel society on a finite set of individuals `s`:
a monotone chain of `Finpartition s` from `level 0 = ⊥` (individuals as singletons)
to `level k = ⊤`. The top partition has one part when `s` is nonempty and none otherwise. -/
structure MultilevelSociety (s : Finset ι) (k : ℕ) where
  level : ℕ → Finpartition s
  bot_eq : level 0 = ⊥
  top_eq : level k = ⊤
  mono : ∀ l < k, level l ≤ level (l + 1)

/-- Build a `MultilevelSociety` from a monotone chain of decidable `Setoid` equivalence
relations on `s` starting at equality (`⊥`) and ending at the universal relation (`⊤`). -/
def MultilevelSociety.ofSetoidChain (s : Finset ι) (k : ℕ)
    (rel : ℕ → Setoid ι) [∀ l, DecidableRel (rel l).r]
    (hbot : ∀ x ∈ s, ∀ y ∈ s, (rel 0).r x y ↔ x = y)
    (htop : ∀ x ∈ s, ∀ y ∈ s, (rel k).r x y)
    (hmono : ∀ l < k, rel l ≤ rel (l + 1)) :
    MultilevelSociety s k where
  level l := Finpartition.ofSetSetoid (rel l) s
  bot_eq := by
    ext a
    rw [Finpartition.ofSetSetoid_parts, Finpartition.parts_bot, mem_image, mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      ext y
      simp only [Function.Embedding.coeFn_mk, mem_singleton, mem_filter]
      constructor
      · rintro rfl; exact ⟨hx, (hbot y hx y hx).mpr rfl⟩
      · rintro ⟨hy, hr⟩; exact ((hbot x hx y hy).mp hr).symm
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      ext y
      simp only [Function.Embedding.coeFn_mk, mem_singleton, mem_filter]
      constructor
      · rintro ⟨hy, hr⟩; exact ((hbot x hx y hy).mp hr).symm
      · rintro rfl; exact ⟨hx, (hbot y hx y hx).mpr rfl⟩
  top_eq := by
    by_cases hs : s.Nonempty
    · ext a
      rw [Finpartition.ofSetSetoid_parts, parts_top_of_nonempty hs, mem_image, mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        ext y
        simp only [mem_filter]
        exact ⟨fun hy => hy.1, fun hy => ⟨hy, htop x hx y hy⟩⟩
      · rintro rfl
        obtain ⟨x, hx⟩ := hs
        refine ⟨x, hx, ?_⟩
        ext y
        simp only [mem_filter]
        exact ⟨fun hy => hy.1, fun hy => ⟨hy, htop x hx y hy⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hs
      subst hs
      ext a
      simp only [Finpartition.ofSetSetoid_parts, image_empty, notMem_empty, false_iff]
      intro ha
      exact (⊤ : Finpartition (∅ : Finset ι)).empty_notMem_parts
        (mem_singleton.mp (Finpartition.parts_top_subset ∅ ha) ▸ ha)
  mono l hl := ofSetSetoid_mono (hmono l hl) s

/-- Kernel equivalence relation induced by a map `f : ι → α`: a thin alias for Mathlib's
`Setoid.ker`, kept so that downstream code can use one name. -/
abbrev mapKerSetoid {α : Type*} (f : ι → α) : Setoid ι := Setoid.ker f

instance {α : Type*} [DecidableEq α] (f : ι → α) : DecidableRel (mapKerSetoid f).r :=
  fun x y => inferInstanceAs (Decidable (f x = f y))

/-- Build a `MultilevelSociety` from a chain of maps `f : ℕ → ι → α` whose fibers refine
(`f l x = f l y → f (l + 1) x = f (l + 1) y`), injective at level `0` on `s` and constant
at level `k` on `s`. -/
def MultilevelSociety.ofMapChain {α : Type*} [DecidableEq α] (s : Finset ι) (k : ℕ)
    (f : ℕ → ι → α)
    (hbot : ∀ x ∈ s, ∀ y ∈ s, f 0 x = f 0 y ↔ x = y)
    (htop : ∀ x ∈ s, ∀ y ∈ s, f k x = f k y)
    (hmono : ∀ l < k, ∀ x y, f l x = f l y → f (l + 1) x = f (l + 1) y) :
    MultilevelSociety s k :=
  MultilevelSociety.ofSetoidChain s k (fun l => mapKerSetoid (f l))
    hbot htop (fun l hl x y h => hmono l hl x y h)

/-- The level-`l` part of `MultilevelSociety.ofMapChain` containing `x ∈ s` is the fiber
`{y ∈ s | f l y = f l x}`. -/
theorem MultilevelSociety.ofMapChain_part {α : Type*} [DecidableEq α] (s : Finset ι) (k : ℕ)
    (f : ℕ → ι → α)
    (hbot : ∀ x ∈ s, ∀ y ∈ s, f 0 x = f 0 y ↔ x = y)
    (htop : ∀ x ∈ s, ∀ y ∈ s, f k x = f k y)
    (hmono : ∀ l < k, ∀ x y, f l x = f l y → f (l + 1) x = f (l + 1) y)
    (l : ℕ) {x : ι} (hx : x ∈ s) :
    ((MultilevelSociety.ofMapChain s k f hbot htop hmono).level l).part x =
      s.filter (fun y => f l y = f l x) := by
  ext y
  change y ∈ (Finpartition.ofSetSetoid (mapKerSetoid (f l)) s).part x ↔ _
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel, mem_filter]
  simp only [hx, true_and, mapKerSetoid]
  exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, hxy.symm⟩, fun ⟨hy, hyx⟩ => ⟨hy, hyx.symm⟩⟩

/-- The `LevelHierarchy` induced by a `MultilevelSociety`: level-`l` units are the
parts of `M.level l`, and each step `l < k` maps each fine part to its unique enclosing
coarse part via `parentPart`. -/
def MultilevelSociety.toHierarchy {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) :
    LevelHierarchy (Finset ι) k where
  units l := (M.level l).parts
  parent l := if hl : l < k then parentPart (M.mono l hl) else id
  maps_into l hl a ha := by
    rw [dite_eq_left hl]
    exact parentPart_mem (M.mono l hl) ha

/-- Lift an individual-level function `f : ι → ℝ` to singleton parts of `⊥`. -/
def liftSingleton (f : ι → ℝ) (a : Finset ι) : ℝ :=
  if ha : a.Nonempty then f ha.choose else 0

omit [DecidableEq ι] in
lemma liftSingleton_singleton (f : ι → ℝ) (x : ι) :
    liftSingleton f {x} = f x := by
  unfold liftSingleton
  have hne : ({x} : Finset ι).Nonempty := ⟨x, mem_singleton_self x⟩
  rw [dite_eq_left hne]
  have hmem : hne.choose ∈ ({x} : Finset ι) := hne.choose_spec
  rw [mem_singleton.mp hmem]

lemma sum_units_zero {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) (g : Finset ι → ℝ) :
    ∑ a ∈ M.toHierarchy.units 0, g a = ∑ x ∈ s, g {x} := by
  change ∑ a ∈ (M.level 0).parts, g a = ∑ x ∈ s, g {x}
  rw [M.bot_eq, Finpartition.parts_bot, sum_map]
  rfl

lemma wMean_liftSingleton {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    (q f : ι → ℝ) :
    wMean (M.toHierarchy.units 0) (liftSingleton q) (liftSingleton f) = wMean s q f := by
  unfold wMean
  rw [sum_units_zero]
  refine sum_congr rfl fun x _ => ?_
  rw [liftSingleton_singleton, liftSingleton_singleton]

lemma wCov_liftSingleton {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    (q w z : ι → ℝ) :
    wCov (M.toHierarchy.units 0) (liftSingleton q) (liftSingleton w) (liftSingleton z) =
      wCov s q w z := by
  unfold wCov
  rw [sum_units_zero, wMean_liftSingleton, wMean_liftSingleton]
  refine sum_congr rfl fun x _ => ?_
  rw [liftSingleton_singleton, liftSingleton_singleton, liftSingleton_singleton]

lemma transmissionTerm_liftSingleton {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    (q w z z' : ι → ℝ) :
    transmissionTerm (M.toHierarchy.units 0) (liftSingleton q) (liftSingleton w)
        (liftSingleton z) (liftSingleton z') =
      transmissionTerm s q w z z' := by
  unfold transmissionTerm wMean
  rw [sum_units_zero]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [liftSingleton_singleton, liftSingleton_singleton, liftSingleton_singleton,
    liftSingleton_singleton]

lemma traitChange_liftSingleton {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    (q w z z' : ι → ℝ) :
    traitChange (M.toHierarchy.units 0) (liftSingleton q) (liftSingleton w)
        (liftSingleton z) (liftSingleton z') =
      traitChange s q w z z' := by
  unfold traitChange descendantMean
  have hnum :
      wMean (M.toHierarchy.units 0) (liftSingleton q)
          (fun a => liftSingleton w a * liftSingleton z' a) =
        wMean s q (fun x => w x * z' x) := by
    unfold wMean
    rw [sum_units_zero]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [liftSingleton_singleton, liftSingleton_singleton, liftSingleton_singleton]
  rw [hnum, wMean_liftSingleton, wMean_liftSingleton]

/-- Every level-`l` part's induced weight in the multilevel hierarchy is the exact sum
of individual weights of its members. -/
theorem weightAt_eq_sum_part {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    (q : ι → ℝ) :
    ∀ l ≤ k, ∀ a ∈ (M.level l).parts,
      M.toHierarchy.weightAt (liftSingleton q) l a = ∑ i ∈ a, q i := by
  intro l
  induction l with
  | zero =>
    intro _ a ha
    rw [M.bot_eq, Finpartition.mem_bot_iff] at ha
    obtain ⟨x, _, rfl⟩ := ha
    simp [LevelHierarchy.weightAt, liftSingleton_singleton]
  | succ l ih =>
    intro hl b hb
    have hlt : l < k := hl
    change ∑ a ∈ groupFiber (M.level l).parts (M.toHierarchy.parent l) b,
      M.toHierarchy.weightAt (liftSingleton q) l a = ∑ i ∈ b, q i
    have hp : M.toHierarchy.parent l = parentPart (M.mono l hlt) := by
      change (if h : l < k then parentPart (M.mono l h) else id) = _
      rw [dite_eq_left hlt]
    rw [hp]
    have hcongr :
        ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b,
          M.toHierarchy.weightAt (liftSingleton q) l a =
        ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b, ∑ i ∈ a, q i := by
      refine sum_congr rfl fun a ha => ?_
      exact ih (Nat.le_of_succ_le hl) a (mem_filter.mp ha).1
    rw [hcongr]
    have hdisj :
        (groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b : Set (Finset ι)).PairwiseDisjoint id :=
      (M.level l).supIndep.pairwiseDisjoint.subset (filter_subset _ _)
    have hsum :
        ∑ i ∈ (groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b).biUnion id, q i =
        ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b, ∑ i ∈ a, q i :=
      sum_biUnion hdisj
    rw [biUnion_fiber_parentPart (M.mono l hlt) hb] at hsum
    exact hsum.symm

/-- For nonnegative weights and `l ≤ k`, a part's weight times its induced mean equals
the weighted sum of `f` over its members. For positive part weight, dividing by that
weight recovers the weighted average. -/
theorem weightAt_mul_meanAt_eq_sum_part {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (f : ι → ℝ) :
    ∀ l ≤ k, ∀ a ∈ (M.level l).parts,
      M.toHierarchy.weightAt (liftSingleton q) l a *
          M.toHierarchy.meanAt (liftSingleton q) (liftSingleton f) l a =
        ∑ i ∈ a, q i * f i := by
  have hq0_lift : ∀ a ∈ M.toHierarchy.units 0, 0 ≤ liftSingleton q a := by
    intro a ha
    change a ∈ (M.level 0).parts at ha
    rw [M.bot_eq, Finpartition.mem_bot_iff] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    rw [liftSingleton_singleton]
    exact hq0 x hx
  intro l
  induction l with
  | zero =>
    intro _ a ha
    rw [M.bot_eq, Finpartition.mem_bot_iff] at ha
    obtain ⟨x, _, rfl⟩ := ha
    simp [LevelHierarchy.weightAt, LevelHierarchy.meanAt, liftSingleton_singleton]
  | succ l ih =>
    intro hl b hb
    have hlt : l < k := hl
    change groupWeight (M.toHierarchy.units l) (M.toHierarchy.weightAt (liftSingleton q) l)
        (M.toHierarchy.parent l) b *
      groupMean (M.toHierarchy.units l) (M.toHierarchy.weightAt (liftSingleton q) l)
        (M.toHierarchy.parent l) (M.toHierarchy.meanAt (liftSingleton q) (liftSingleton f) l) b =
      ∑ i ∈ b, q i * f i
    rw [groupWeight_mul_groupMean (M.toHierarchy.weightAt_nonneg hq0_lift l (Nat.le_of_succ_le hl))]
    have hp : M.toHierarchy.parent l = parentPart (M.mono l hlt) := by
      change (if h : l < k then parentPart (M.mono l h) else id) = _
      rw [dite_eq_left hlt]
    rw [hp]
    change ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b,
        M.toHierarchy.weightAt (liftSingleton q) l a *
          M.toHierarchy.meanAt (liftSingleton q) (liftSingleton f) l a =
      ∑ i ∈ b, q i * f i
    have hcongr :
        ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b,
          M.toHierarchy.weightAt (liftSingleton q) l a *
            M.toHierarchy.meanAt (liftSingleton q) (liftSingleton f) l a =
        ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b,
          ∑ i ∈ a, q i * f i := by
      refine sum_congr rfl fun a ha => ?_
      exact ih (Nat.le_of_succ_le hl) a (mem_filter.mp ha).1
    rw [hcongr]
    have hdisj :
        (groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b : Set (Finset ι)).PairwiseDisjoint id :=
      (M.level l).supIndep.pairwiseDisjoint.subset (filter_subset _ _)
    have hsum :
        ∑ i ∈ (groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b).biUnion id, q i * f i =
        ∑ a ∈ groupFiber (M.level l).parts (parentPart (M.mono l hlt)) b, ∑ i ∈ a, q i * f i :=
      sum_biUnion hdisj
    rw [biUnion_fiber_parentPart (M.mono l hlt) hb] at hsum
    exact hsum.symm

/-- Level-`l` selection covariance term in a `MultilevelSociety` (expected covariance
among level-`l` units within level-`(l + 1)` units). -/
def MultilevelSociety.levelSelection {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    (q w z : ι → ℝ) (l : ℕ) : ℝ :=
  M.toHierarchy.levelCov (liftSingleton q) (liftSingleton w) (liftSingleton z) l

/-- For nonempty `s`, normalized nonnegative weights and nonzero mean fitness, the
fitness-weighted trait change equals transmission plus one selection term per `l < k`.
Each term is the expected covariance of level-`l` fitness and trait means within
level-`(l + 1)` parents. -/
theorem multilevel_society_price_decomposition {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) {w : ι → ℝ} (hw : wMean s q w ≠ 0) (z z' : ι → ℝ) :
    wMean s q w * traitChange s q w z z' =
      (∑ l ∈ Finset.range k, M.levelSelection q w z l) +
        transmissionTerm s q w z z' := by
  have hq_lift : ∑ a ∈ M.toHierarchy.units 0, liftSingleton q a = 1 := by
    rw [sum_units_zero]
    simpa [liftSingleton_singleton] using hq
  have hq0_lift : ∀ a ∈ M.toHierarchy.units 0, 0 ≤ liftSingleton q a := by
    intro a ha
    change a ∈ (M.level 0).parts at ha
    rw [M.bot_eq, Finpartition.mem_bot_iff] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    rw [liftSingleton_singleton]
    exact hq0 x hx
  have hw_lift : wMean (M.toHierarchy.units 0) (liftSingleton q) (liftSingleton w) ≠ 0 := by
    rw [wMean_liftSingleton]
    exact hw
  have htop : M.toHierarchy.units k = {s} := by
    change (M.level k).parts = {s}
    rw [M.top_eq, parts_top_of_nonempty hs]
  have h := iterated_price_equation_singleton_top M.toHierarchy hq_lift hq0_lift hw_lift
    (liftSingleton z) (liftSingleton z') htop
  rw [wMean_liftSingleton, traitChange_liftSingleton, transmissionTerm_liftSingleton] at h
  exact h

end MultilevelSocietyDef

section LayerSizesAndRatios

variable {ι : Type*} [DecidableEq ι]

/-- Number of social units at level `l`. -/
def unitCount {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) (l : ℕ) : ℕ :=
  (M.level l).parts.card

/-- Mean size (individuals per unit) at level `l`:
`(|s| / |(M.level l).parts|) = (∑ a ∈ (M.level l).parts, |a|) / |(M.level l).parts|`. -/
def meanLayerSize {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) (l : ℕ) : ℝ :=
  (s.card : ℝ) / (unitCount M l : ℝ)

/-- Scaling ratio from level `l` to level `l + 1`: ratio of mean unit sizes. -/
def scalingRatio {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) (l : ℕ) : ℝ :=
  meanLayerSize M (l + 1) / meanLayerSize M l

theorem meanLayerSize_eq_avg_card {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) (l : ℕ) :
    meanLayerSize M l =
      (∑ a ∈ (M.level l).parts, (a.card : ℝ)) / ((M.level l).parts.card : ℝ) := by
  unfold meanLayerSize unitCount
  rw [← Nat.cast_sum, (M.level l).sum_card_parts]

theorem meanLayerSize_zero {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) :
    meanLayerSize M 0 = 1 := by
  unfold meanLayerSize unitCount
  rw [M.bot_eq, Finpartition.card_bot]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  exact div_self hcard

theorem meanLayerSize_top {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) :
    meanLayerSize M k = (s.card : ℝ) := by
  unfold meanLayerSize unitCount
  rw [M.top_eq, parts_top_of_nonempty hs, card_singleton]
  simp

theorem meanLayerSize_pos {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) (l : ℕ) :
    0 < meanLayerSize M l := by
  unfold meanLayerSize unitCount
  exact div_pos (Nat.cast_pos.mpr hs.card_pos) (Nat.cast_pos.mpr (card_parts_pos hs (M.level l)))

/-- For nonempty `s`, the scaling ratio equals the ratio of consecutive unit counts.
For `l < k`, nesting makes this the mean number of children per parent. -/
theorem scalingRatio_eq_branching_factor {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) (l : ℕ) :
    scalingRatio M l = (unitCount M l : ℝ) / (unitCount M (l + 1) : ℝ) := by
  unfold scalingRatio meanLayerSize
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hu0 : (unitCount M l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_parts_pos hs (M.level l)).ne'
  have hu1 : (unitCount M (l + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_parts_pos hs (M.level (l + 1))).ne'
  field_simp [hcard, hu0, hu1]

/-- For nonempty `s` and `l < k`, the scaling ratio is at least one. -/
theorem scalingRatio_ge_one {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {l : ℕ} (hl : l < k) :
    1 ≤ scalingRatio M l := by
  rw [scalingRatio_eq_branching_factor hs M l]
  have hpos : (0 : ℝ) < (unitCount M (l + 1) : ℝ) :=
    Nat.cast_pos.mpr (card_parts_pos hs (M.level (l + 1)))
  rw [one_le_div hpos]
  exact Nat.cast_le.mpr (Finpartition.card_mono (M.mono l hl))

/-- For nonempty `s`, the product of scaling ratios over `l < k` equals `|s|`. -/
theorem prod_scalingRatio_eq_card {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) :
    ∏ l ∈ Finset.range k, scalingRatio M l = (s.card : ℝ) := by
  have htel : ∀ m, ∏ l ∈ Finset.range m, scalingRatio M l =
      meanLayerSize M m / meanLayerSize M 0 := by
    intro m
    induction m with
    | zero =>
      rw [range_zero, prod_empty, div_self (meanLayerSize_pos hs M 0).ne']
    | succ m ih =>
      rw [prod_range_succ, ih]
      unfold scalingRatio
      have hm : meanLayerSize M m ≠ 0 := (meanLayerSize_pos hs M m).ne'
      have h0 : meanLayerSize M 0 ≠ 0 := (meanLayerSize_pos hs M 0).ne'
      field_simp [hm, h0]
  rw [htel k, meanLayerSize_top hs M, meanLayerSize_zero hs M, div_one]

/-- For nonempty `s`, `∑_{l=0}^{k-1} log (scalingRatio l) = log |s|`. -/
theorem sum_log_scalingRatio_eq_log_card {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) :
    ∑ l ∈ Finset.range k, Real.log (scalingRatio M l) = Real.log (s.card : ℝ) := by
  rw [← Real.log_prod]
  · rw [prod_scalingRatio_eq_card hs M]
  · intro l _
    exact (div_pos (meanLayerSize_pos hs M (l + 1)) (meanLayerSize_pos hs M l)).ne'

end LayerSizesAndRatios

section CoordinationOptimization

/-!
## Testing the Scaling-Ratio-Near-3 Lead

For a full tree with uniform branching factor `b > 1` and all `N > 1` leaves at the
same depth, that depth is `log N / log b`. The cost formulas extend to real `b > 1`.

**Model A (linear per-level coordination cost along a root-to-leaf path):**
Each unit along an individual's nested chain coordinates its `b` children at unit cost
`c > 0` per child per level, giving total path coordination load
`coordinationCost c N b = c · b · (log N / log b) = c · (log N) · (b / log b)`.

We prove:
1. Over real `b > 1`, `coordinationCost c N b` has its **unique global minimum** at
   `b = e = Real.exp 1 ≈ 2.71828`.
2. Over integers `n ≥ 2`, `coordinationCost c N n` has its **unique global minimum** at
   `n = 3`. The costs at `n = 2` and `n = 4` are equal.

**Other cost assumptions, still with `c > 0` and `N > 1`**
3. Replacing the per-level factor `b` by `b^α` for `α > 0` shifts the unique optimum
   over real `b > 1` to `exp(1 / α)` (`powerCoordinationCost_min_at_exp_inv`).
   For `α = 2` this is `√e ≈ 1.65`, and for `α = 1/2` it is `e² ≈ 7.39`.
4. In a full tree with `N` leaves and exactly `b` children per internal node, summing
   `c · b` over the `(N - 1) / (b - 1)` internal nodes gives
   `totalTreeCost c N b = c · (N - 1) · b / (b - 1)`. This expression strictly decreases
   over real `b > 1` (`totalTreeCost_strictAntiOn`). Restricting to `1 < b ≤ N` makes
   `b = N`, a flat layer, the minimum.

Matching `3` therefore depends strongly on the chosen cost functional and aggregation rule.
-/

/-- Per-path linear coordination cost `c · b · (log N / log b)` for fixed population `N`
and branching factor `b`. -/
def coordinationCost (c N b : ℝ) : ℝ :=
  c * b * (Real.log N / Real.log b)

/-- Core radix-economy inequality: `e ≤ b / log b` for all `b > 1`, with strict
inequality whenever `b ≠ e`. -/
theorem exp_one_le_div_log {b : ℝ} (hb : 1 < b) :
    Real.exp 1 ≤ b / Real.log b := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : 0 < b / Real.exp 1 := div_pos (by linarith) hexp
  have hle := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by linarith) hexp.ne', Real.log_exp] at hle
  have h1 : Real.log b ≤ b / Real.exp 1 := by linarith
  rw [le_div_iff₀ hlog]
  have h2 := (le_div_iff₀ hexp).mp h1
  linarith

theorem exp_one_lt_div_log {b : ℝ} (hb : 1 < b) (hne : b ≠ Real.exp 1) :
    Real.exp 1 < b / Real.log b := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : 0 < b / Real.exp 1 := div_pos (by linarith) hexp
  have hne1 : b / Real.exp 1 ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hexp.ne').mp h)
  have hlt := Real.log_lt_sub_one_of_pos hpos hne1
  rw [Real.log_div (by linarith) hexp.ne', Real.log_exp] at hlt
  have h1 : Real.log b < b / Real.exp 1 := by linarith
  rw [lt_div_iff₀ hlog]
  have h2 := (lt_div_iff₀ hexp).mp h1
  linarith

/-- Unique continuous minimum of linear per-level coordination cost at `b = e`:
for `c > 0`, `N > 1`, and any `b > 1` with `b ≠ e`, `C(c, N, e) < C(c, N, b)`. -/
theorem coordinationCost_min_at_exp_one {c N b : ℝ} (hc : 0 < c) (hN : 1 < N)
    (hb : 1 < b) (hne : b ≠ Real.exp 1) :
    coordinationCost c N (Real.exp 1) < coordinationCost c N b := by
  unfold coordinationCost
  rw [Real.log_exp, div_one]
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlt : Real.exp 1 < b / Real.log b := exp_one_lt_div_log hb hne
  have hrhs : c * b * (Real.log N / Real.log b) = (c * Real.log N) * (b / Real.log b) := by ring
  have hlhs : c * Real.exp 1 * Real.log N = (c * Real.log N) * Real.exp 1 := by ring
  rw [hrhs, hlhs]
  exact mul_lt_mul_of_pos_left hlt (mul_pos hc hlogN)

lemma cube_lt_three_pow : ∀ n : ℕ, 4 ≤ n → n ^ 3 < 3 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 16 ≤ k ^ 2 := by nlinarith
    have hstep : (k + 1) ^ 3 < 3 * k ^ 3 := by nlinarith
    calc (k + 1) ^ 3 < 3 * k ^ 3 := hstep
      _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (k + 1) := by ring

/-- Strict integer optimality of `3`: for every integer `n ≥ 2` with `n ≠ 3`,
`3 / log 3 < n / log n`. -/
theorem three_div_log_three_lt {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≠ 3) :
    (3 : ℝ) / Real.log 3 < (n : ℝ) / Real.log (n : ℝ) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1n : (1 : ℝ) < (n : ℝ) := by
    have : 1 < n := by omega
    exact_mod_cast this
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos h1n
  rw [div_lt_div_iff₀ hlog3 hlogn]
  have hpow : ((n : ℝ) ^ (3 : ℕ)) < (3 : ℝ) ^ n := by
    rcases (show n = 2 ∨ 4 ≤ n by omega) with rfl | h4
    · norm_num
    · exact_mod_cast cube_lt_three_pow n h4
  have hlogpow : Real.log ((n : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ n) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlogpow
  push_cast at hlogpow
  linarith

/-- For `c > 0` and `N > 1`, the unique integer minimum over `n ≥ 2` occurs at `3`. -/
theorem coordinationCost_integer_min_at_three {c N : ℝ} (hc : 0 < c) (hN : 1 < N)
    {n : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≠ 3) :
    coordinationCost c N 3 < coordinationCost c N (n : ℝ) := by
  unfold coordinationCost
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlt := three_div_log_three_lt hn2 hn3
  have hlhs : c * 3 * (Real.log N / Real.log 3) = (c * Real.log N) * (3 / Real.log 3) := by ring
  have hrhs : c * (n : ℝ) * (Real.log N / Real.log (n : ℝ)) =
      (c * Real.log N) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left hlt (mul_pos hc hlogN)

/-- Branching factors two and four have equal linear path costs. -/
theorem coordinationCost_two_eq_four (c N : ℝ) :
    coordinationCost c N 2 = coordinationCost c N 4 := by
  unfold coordinationCost
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [h4]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]
  ring

/-- Power-law per-level coordination cost `c · b^α · (log N / log b)` for exponent `α > 0`. -/
def powerCoordinationCost (c N α b : ℝ) : ℝ :=
  c * (b ^ α) * (Real.log N / Real.log b)

/-- For `c > 0`, `N > 1` and `α > 0`, the power-law path cost has a unique minimum
over real `b > 1` at `exp(1 / α)`. For `α = 2` this is `√e ≈ 1.65`. -/
theorem powerCoordinationCost_min_at_exp_inv {c N α b : ℝ} (hc : 0 < c) (hN : 1 < N)
    (hα : 0 < α) (hb : 1 < b) (hne : b ≠ Real.exp (1 / α)) :
    powerCoordinationCost c N α (Real.exp (1 / α)) < powerCoordinationCost c N α b := by
  unfold powerCoordinationCost
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hx1 : 1 < b ^ α := Real.one_lt_rpow hb hα
  have hxne : b ^ α ≠ Real.exp 1 := by
    intro heq
    apply hne
    have hlogeq := congrArg Real.log heq
    rw [Real.log_rpow (by linarith), Real.log_exp] at hlogeq
    have hlb : Real.log b = 1 / α := by
      field_simp [hα.ne'] at hlogeq ⊢
      linarith
    rw [← hlb, Real.exp_log (by linarith)]
  have hlt : Real.exp 1 < b ^ α / Real.log (b ^ α) := exp_one_lt_div_log hx1 hxne
  rw [Real.log_rpow (by linarith)] at hlt
  have hexp_pow : (Real.exp (1 / α)) ^ α = Real.exp 1 := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hα.ne']
  rw [hexp_pow, Real.log_exp]
  have hlhs : c * Real.exp 1 * (Real.log N / (1 / α)) =
      (c * Real.log N * α) * Real.exp 1 := by
    field_simp [hα.ne']
  have hrhs : c * b ^ α * (Real.log N / Real.log b) =
      (c * Real.log N * α) * (b ^ α / (α * Real.log b)) := by
    field_simp [hα.ne', hlogb.ne']
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left hlt (mul_pos (mul_pos hc hlogN) hα)

/-- In a full tree with `N` leaves and exactly `b > 1` children per internal node,
the `(N - 1) / (b - 1)` internal nodes each cost `c · b`. -/
def totalTreeCost (c N b : ℝ) : ℝ :=
  c * (N - 1) * (b / (b - 1))

/-- For `c > 0` and `N > 1`, total tree cost strictly decreases over real `b > 1`.
With the additional constraint `b ≤ N`, the minimum occurs at the flat layer `b = N`. -/
theorem totalTreeCost_strictAntiOn {c N b₁ b₂ : ℝ} (hc : 0 < c) (hN : 1 < N)
    (hb1 : 1 < b₁) (h12 : b₁ < b₂) :
    totalTreeCost c N b₂ < totalTreeCost c N b₁ := by
  unfold totalTreeCost
  have hNm1 : 0 < N - 1 := by linarith
  have hbm1 : 0 < b₁ - 1 := by linarith
  have hbm2 : 0 < b₂ - 1 := by linarith
  have hfrac : b₂ / (b₂ - 1) < b₁ / (b₁ - 1) := by
    rw [div_lt_div_iff₀ hbm2 hbm1]
    nlinarith
  exact mul_lt_mul_of_pos_left hfrac (mul_pos hc hNm1)

end CoordinationOptimization

section EmpiricalHypotheses

/-!
## Empirical comparisons

The reported scaling ratios near three (doi `10.1098/rspb.2004.2970`) and four
(doi `10.1098/rspb.2007.0564`) provide context for comparing the cost functions.
The definitions below give a generic rational interval and ratios of layer midpoints.
Neither report enters the optimization theorems as a hypothesis.
-/

/-- Hypothesis container for an empirically reported scaling ratio bracket `[lo, hi]`. -/
structure EmpiricalRatioHypothesis where
  lo : ℚ
  hi : ℚ
  hvalid : lo ≤ hi

/-- Midpoint ratio of consecutive Zhou et al. (2005) layer ranges `3–5 → 9–15`:
midpoint `4` to midpoint `12`, ratio `12 / 4 = 3`. -/
def zhou2005Layer1To2MidpointRatio : ℚ := (12 : ℚ) / 4

/-- Midpoint ratio of consecutive Zhou et al. (2005) layer ranges `9–15 → 30–45`:
midpoint `12` to midpoint `37.5`, ratio `37.5 / 12 = 25 / 8 = 3.125`. -/
def zhou2005Layer2To3MidpointRatio : ℚ := (75 / 2 : ℚ) / 12

/-- For `c > 0` and `N > 1`, each ratio `r ≥ 3` exceeds `e` and has strictly greater
linear path cost than `e`. -/
theorem ratio_ge_three_exceeds_continuous_optimum {c N r : ℝ} (hc : 0 < c) (hN : 1 < N)
    (hr : 3 ≤ r) :
    Real.exp 1 < r ∧ coordinationCost c N (Real.exp 1) < coordinationCost c N r := by
  have he : Real.exp 1 < r := lt_of_lt_of_le Real.exp_one_lt_three hr
  exact ⟨he, coordinationCost_min_at_exp_one hc hN (by linarith) he.ne'⟩

/-- For `c > 0` and `N > 1`, linear path cost is strictly lower at three than at four. -/
theorem modelA_prefers_three_over_four {c N : ℝ} (hc : 0 < c) (hN : 1 < N) :
    coordinationCost c N 3 < coordinationCost c N 4 :=
  coordinationCost_integer_min_at_three hc hN (by decide) (by decide)

/-- Quantitative cost-ratio sanity check: on the Zhou et al. (2005) midpoint ratios,
layer 1→2 equals `3` and layer 2→3 equals `25/8 = 3.125`, both strictly above `e`. -/
theorem zhou2005_midpoint_ratios_checked :
    zhou2005Layer1To2MidpointRatio = 3 ∧
      zhou2005Layer2To3MidpointRatio = 25 / 8 ∧
      Real.exp 1 < (zhou2005Layer1To2MidpointRatio : ℝ) ∧
      Real.exp 1 < (zhou2005Layer2To3MidpointRatio : ℝ) := by
  refine ⟨by norm_num [zhou2005Layer1To2MidpointRatio],
    by norm_num [zhou2005Layer2To3MidpointRatio], ?_, ?_⟩
  · have h : (zhou2005Layer1To2MidpointRatio : ℝ) = 3 := by
      norm_num [zhou2005Layer1To2MidpointRatio]
    rw [h]
    exact Real.exp_one_lt_three
  · have h : (zhou2005Layer2To3MidpointRatio : ℝ) = 25 / 8 := by
      norm_num [zhou2005Layer2To3MidpointRatio]
    rw [h]
    linarith [Real.exp_one_lt_three]

end EmpiricalHypotheses

end

end Unification.Anthro.Nested

#print axioms Unification.Anthro.Nested.ofSetSetoid_mono
#print axioms Unification.Anthro.Nested.MultilevelSociety.ofMapChain_part
#print axioms Unification.Anthro.Nested.le_iff_samePart
#print axioms Unification.Anthro.Nested.parentPart_mem
#print axioms Unification.Anthro.Nested.subset_parentPart
#print axioms Unification.Anthro.Nested.parentPart_unique
#print axioms Unification.Anthro.Nested.weightAt_eq_sum_part
#print axioms Unification.Anthro.Nested.weightAt_mul_meanAt_eq_sum_part
#print axioms Unification.Anthro.Nested.multilevel_society_price_decomposition
#print axioms Unification.Anthro.Nested.scalingRatio_eq_branching_factor
#print axioms Unification.Anthro.Nested.scalingRatio_ge_one
#print axioms Unification.Anthro.Nested.prod_scalingRatio_eq_card
#print axioms Unification.Anthro.Nested.sum_log_scalingRatio_eq_log_card
#print axioms Unification.Anthro.Nested.exp_one_le_div_log
#print axioms Unification.Anthro.Nested.exp_one_lt_div_log
#print axioms Unification.Anthro.Nested.coordinationCost_min_at_exp_one
#print axioms Unification.Anthro.Nested.three_div_log_three_lt
#print axioms Unification.Anthro.Nested.coordinationCost_integer_min_at_three
#print axioms Unification.Anthro.Nested.coordinationCost_two_eq_four
#print axioms Unification.Anthro.Nested.powerCoordinationCost_min_at_exp_inv
#print axioms Unification.Anthro.Nested.totalTreeCost_strictAntiOn
#print axioms Unification.Anthro.Nested.ratio_ge_three_exceeds_continuous_optimum
#print axioms Unification.Anthro.Nested.modelA_prefers_three_over_four
#print axioms Unification.Anthro.Nested.zhou2005_midpoint_ratios_checked
