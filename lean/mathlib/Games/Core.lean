/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Unification.Landauer

/-!
# Finite Normal-Form Games, Mixed Strategies, and Equilibrium Existence

Foundations for the `Games` library.

## What is defined
* `MixedStrategy A`: mixed strategies on a finite action set `A`, reusing
  `Unification.Landauer.ProbDist A` (nonnegative weights summing to `1` on `A`).
* `NormalFormGame ι A`: finite `ι`-player normal-form game with finite action spaces `A i`
  and real-valued payoff functions `u i : (∀ j, A j) → ℝ`. Players are individuals.
* `BimatrixGame A B`: two-player finite normal-form game with payoff matrices `u₁, u₂ : A → B → ℝ`.
* `ZeroSumGame A B`: two-player finite zero-sum game (`u₂ = -u₁`).
* `SymmetricGame A`: symmetric two-player game (`u₁ i j = A i j`, `u₂ i j = A j i`).
* `IsBestResponse`, `IsNashEquilibrium`, `IsBimatrixNash`, `IsSymmetricNash`.
* `GeneralNashExistenceHypothesis`: named hypothesis for general finite `n`-player Nash
  equilibrium existence (since Brouwer/Kakutani fixed-point theorems are not in Mathlib v4.36.0;
  never entered as a global postulate).

## What is proved
1. **Support / indifference characterization** (`bimatrix_bestResponse_iff_support_max`,
   `symmetric_bestResponse_iff_support_max`): a mixed strategy `p` is a best response to `q`
   iff every pure action with `p.prob a > 0` attains the maximum pure-action payoff against `q`.
2. **2×2 Nash equilibrium existence** (`bimatrix_2x2_exists_nash`): every finite 2×2 bimatrix
   game admits a Nash equilibrium (proved constructively by case split on pure equilibria and
   the explicit indifference mixture).
   *Reduction note:* a 2×2 game is not a free-standing world; it is a low-dimensional reduction
   forced when a strategic interaction reduces to two binary choices per individual (e.g.,
   cooperate/defect, comply/dissent, escalate/yield, hawk/dove).
3. **von Neumann Minimax Theorem (1928)** (`zeroSum_minimax`, `zeroSum_exists_nash`):
   for every finite nonempty `ZeroSumGame A B`, there exist mixed strategies `p*`, `q*` and
   value `v` such that `u(p, q*) ≤ v ≤ u(p*, q)` for all `p, q`; in particular `(p*, q*)` is
   a Nash equilibrium. Proved from Mathlib's `geometric_hahn_banach_compact_closed` and
   compactness of the probability simplex (`MixedStrategy.isCompact_simplexSet`).

## References
* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. **100** (1928), 295–320,
  DOI: `10.1007/BF01448847`.
* J. F. Nash, *Equilibrium points in n-person games*, Proc. Natl. Acad. Sci. USA **36** (1950),
  48–49, DOI: `10.1073/pnas.36.1.48`.
* J. F. Nash, *Non-cooperative games*, Ann. of Math. **54** (1951), 286–295,
  DOI: `10.2307/1969529`.
-/

namespace Games.Core

open Finset Filter Topology Unification.Landauer
open scoped BigOperators

noncomputable section

/-! ### Section 1: Mixed strategies on the finite simplex -/

/-- A mixed strategy over a finite pure action space `A` is a finite probability distribution
(`Unification.Landauer.ProbDist A`). -/
abbrev MixedStrategy (A : Type*) [Fintype A] := ProbDist A

namespace MixedStrategy

variable {A : Type*} [Fintype A]

/-- Pure strategy playing action `a` with probability `1`. -/
def pure [DecidableEq A] (a : A) : MixedStrategy A := ProbDist.pointMass a

/-- The standard probability simplex `{p : A → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`. -/
def simplexSet (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {p | (∀ i : A, 0 ≤ p i) ∧ ∑ i : A, p i = 1}

theorem convex_simplexSet (A : Type*) [Fintype A] : Convex ℝ (simplexSet A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one]
  exact hab

theorem isClosed_simplexSet (A : Type*) [Fintype A] : IsClosed (simplexSet A) := by
  have hEq : simplexSet A =
      (⋂ i : A, {p : A → ℝ | 0 ≤ p i}) ∩ {p : A → ℝ | ∑ i : A, p i = 1} := by
    ext p; simp [simplexSet]
  rw [hEq]
  refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
  exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const

theorem isCompact_simplexSet (A : Type*) [Fintype A] : IsCompact (simplexSet A) := by
  have hsub : simplexSet A ⊆ Set.pi Set.univ fun _ : A => Set.Icc (0 : ℝ) 1 := by
    intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    rw [← hp.2]
    exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_simplexSet A) hsub

/-- Every mixed strategy lies in `simplexSet A`. -/
theorem mem_simplexSet (p : MixedStrategy A) : p.prob ∈ simplexSet A :=
  ⟨p.nonneg, p.sum_eq_one⟩

/-- Construct a `MixedStrategy A` from a point in `simplexSet A`. -/
def ofSimplexSet {f : A → ℝ} (hf : f ∈ simplexSet A) : MixedStrategy A where
  prob := f
  nonneg := hf.1
  sum_eq_one := hf.2

/-- Two-action Bernoulli mixed strategy playing `0` with probability `t` and `1` with
probability `1 - t`, for `t ∈ [0, 1]`. -/
def bernoulli (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : MixedStrategy (Fin 2) where
  prob i := if i = 0 then t else 1 - t
  nonneg i := by
    by_cases h : i = 0
    · simpa [h] using h0
    · simp only [h, ↓reduceIte]; linarith
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    simp

/-- A mixed strategy is interior (full support) when every pure action has strictly positive weight. -/
def IsInterior (p : MixedStrategy A) : Prop :=
  ∀ a : A, 0 < p.prob a

end MixedStrategy

/-! ### Section 2: Finite normal-form games -/

/-- A finite normal-form game among a finite set `ι` of individual players, where player `i`
has finite action space `A i` and payoff function `payoff i : (∀ j, A j) → ℝ`. -/
structure NormalFormGame (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Fintype (A i)] where
  /-- Payoff to individual player `i` at pure action profile `a`. -/
  payoff : (i : ι) → (∀ j, A j) → ℝ

namespace NormalFormGame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Expected payoff to individual player `i` under independent mixed strategy profile `σ`. -/
def expectedPayoff (G : NormalFormGame ι A) (i : ι) (σ : ∀ j, MixedStrategy (A j)) : ℝ :=
  ∑ a : ∀ j, A j, (∏ j : ι, (σ j).prob (a j)) * G.payoff i a

/-- Mixed strategy `s` for individual player `i` is a best response to profile `σ`. -/
def IsBestResponse (G : NormalFormGame ι A) (i : ι) (σ : ∀ j, MixedStrategy (A j))
    (s : MixedStrategy (A i)) : Prop :=
  ∀ s' : MixedStrategy (A i),
    G.expectedPayoff i (Function.update σ i s') ≤ G.expectedPayoff i (Function.update σ i s)

/-- Mixed-strategy Nash equilibrium (Nash 1950, 1951): every individual player's strategy is
a best response to the other players' strategies. -/
def IsNashEquilibrium (G : NormalFormGame ι A) (σ : ∀ j, MixedStrategy (A j)) : Prop :=
  ∀ i : ι, G.IsBestResponse i σ (σ i)

/-- Pure-strategy Nash equilibrium: no individual player can strictly gain by a unilateral pure
deviation. -/
def IsPureNash (G : NormalFormGame ι A) (a : ∀ j, A j) : Prop :=
  ∀ (i : ι) (a' : A i), G.payoff i (Function.update a i a') ≤ G.payoff i a

/-- Expected payoff at a profile of pure strategies equals the pure payoff. -/
theorem expectedPayoff_pure [∀ j, DecidableEq (A j)] (G : NormalFormGame ι A) (i : ι)
    (a : ∀ j, A j) :
    G.expectedPayoff i (fun j => MixedStrategy.pure (a j)) = G.payoff i a := by
  unfold expectedPayoff MixedStrategy.pure ProbDist.pointMass
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hne : ∃ j, b j ≠ a j := by
      by_contra hall
      push Not at hall
      exact hba (funext hall)
    obtain ⟨j, hj⟩ := hne
    have hprod : (∏ k : ι, (if b k = a k then (1 : ℝ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

end NormalFormGame

/-! ### Section 3: Two-player bimatrix, zero-sum, and symmetric games -/

/-- Bilinear payoff evaluation `pᵀ M q = ∑ i, ∑ j, p i * M i j * q j`. -/
def bilinearPayoff {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : MixedStrategy A) (q : MixedStrategy B) : ℝ :=
  ∑ i : A, ∑ j : B, p.prob i * M i j * q.prob j

/-- Pure-action payoff `(M q)_i = ∑ j, M i j * q j` to row action `i` against column mixture `q`. -/
def rowPayoff {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (i : A) (q : MixedStrategy B) : ℝ :=
  ∑ j : B, M i j * q.prob j

/-- Pure-action payoff `(pᵀ M)_j = ∑ i, p i * M i j` to column action `j` against row mixture `p`. -/
def colPayoff {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : MixedStrategy A) (j : B) : ℝ :=
  ∑ i : A, p.prob i * M i j

theorem bilinearPayoff_eq_sum_rowPayoff {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : MixedStrategy A) (q : MixedStrategy B) :
    bilinearPayoff M p q = ∑ i : A, p.prob i * rowPayoff M i q := by
  unfold bilinearPayoff rowPayoff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem bilinearPayoff_eq_sum_colPayoff {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (p : MixedStrategy A) (q : MixedStrategy B) :
    bilinearPayoff M p q = ∑ j : B, colPayoff M p j * q.prob j := by
  unfold bilinearPayoff colPayoff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

theorem bilinearPayoff_pure_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : A → B → ℝ) (i : A) (q : MixedStrategy B) :
    bilinearPayoff M (MixedStrategy.pure i) q = rowPayoff M i q := by
  rw [bilinearPayoff_eq_sum_rowPayoff]
  unfold MixedStrategy.pure ProbDist.pointMass
  simp

theorem bilinearPayoff_pure_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (M : A → B → ℝ) (p : MixedStrategy A) (j : B) :
    bilinearPayoff M p (MixedStrategy.pure j) = colPayoff M p j := by
  rw [bilinearPayoff_eq_sum_colPayoff]
  unfold MixedStrategy.pure ProbDist.pointMass
  simp

/-- A finite two-player bimatrix game between two individuals with action sets `A` and `B`. -/
structure BimatrixGame (A B : Type*) [Fintype A] [Fintype B] where
  /-- Row individual's payoff matrix. -/
  u₁ : A → B → ℝ
  /-- Column individual's payoff matrix. -/
  u₂ : A → B → ℝ

namespace BimatrixGame

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Row best response: `p` maximizes `bilinearPayoff G.u₁ · q`. -/
def IsRowBestResponse (G : BimatrixGame A B) (p : MixedStrategy A) (q : MixedStrategy B) : Prop :=
  ∀ p' : MixedStrategy A, bilinearPayoff G.u₁ p' q ≤ bilinearPayoff G.u₁ p q

/-- Column best response: `q` maximizes `bilinearPayoff G.u₂ p ·`. -/
def IsColBestResponse (G : BimatrixGame A B) (p : MixedStrategy A) (q : MixedStrategy B) : Prop :=
  ∀ q' : MixedStrategy B, bilinearPayoff G.u₂ p q' ≤ bilinearPayoff G.u₂ p q

/-- Mixed-strategy Nash equilibrium of a bimatrix game. -/
def IsNash (G : BimatrixGame A B) (p : MixedStrategy A) (q : MixedStrategy B) : Prop :=
  G.IsRowBestResponse p q ∧ G.IsColBestResponse p q

/-- Pure-strategy Nash equilibrium of a bimatrix game. -/
def IsPureNash (G : BimatrixGame A B) (i : A) (j : B) : Prop :=
  (∀ i' : A, G.u₁ i' j ≤ G.u₁ i j) ∧ (∀ j' : B, G.u₂ i j' ≤ G.u₂ i j)

/-- A pure Nash equilibrium is a mixed Nash equilibrium at the corresponding point masses. -/
theorem IsPureNash.toNash [DecidableEq A] [DecidableEq B] {G : BimatrixGame A B} {i : A} {j : B}
    (h : G.IsPureNash i j) : G.IsNash (MixedStrategy.pure i) (MixedStrategy.pure j) := by
  constructor
  · intro p'
    rw [bilinearPayoff_pure_right, bilinearPayoff_pure_right]
    unfold colPayoff MixedStrategy.pure ProbDist.pointMass
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ i' : A, p'.prob i' * G.u₁ i' j
        ≤ ∑ i' : A, p'.prob i' * G.u₁ i j :=
          Finset.sum_le_sum fun i' _ => mul_le_mul_of_nonneg_left (h.1 i') (p'.nonneg i')
      _ = G.u₁ i j := by rw [← Finset.sum_mul, p'.sum_eq_one, one_mul]
  · intro q'
    rw [bilinearPayoff_pure_left, bilinearPayoff_pure_left]
    unfold rowPayoff MixedStrategy.pure ProbDist.pointMass
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ j' : B, G.u₂ i j' * q'.prob j'
        ≤ ∑ j' : B, G.u₂ i j * q'.prob j' :=
          Finset.sum_le_sum fun j' _ => mul_le_mul_of_nonneg_right (h.2 j') (q'.nonneg j')
      _ = G.u₂ i j := by rw [← Finset.mul_sum, q'.sum_eq_one, mul_one]

/-- **Support / indifference characterization of row best responses:**
`p` is a best response to `q` iff every pure action `i` in `A` earns at most `bilinearPayoff u₁ p q`
(equivalently, every pure action with `p.prob i > 0` earns the maximum pure payoff). -/
theorem isRowBestResponse_iff_forall_pure [DecidableEq A] (G : BimatrixGame A B)
    (p : MixedStrategy A) (q : MixedStrategy B) :
    G.IsRowBestResponse p q ↔ ∀ i : A, rowPayoff G.u₁ i q ≤ bilinearPayoff G.u₁ p q := by
  constructor
  · intro h i
    simpa [bilinearPayoff_pure_left] using h (MixedStrategy.pure i)
  · intro h p'
    rw [bilinearPayoff_eq_sum_rowPayoff]
    calc ∑ i : A, p'.prob i * rowPayoff G.u₁ i q
        ≤ ∑ i : A, p'.prob i * bilinearPayoff G.u₁ p q :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p'.nonneg i)
      _ = bilinearPayoff G.u₁ p q := by rw [← Finset.sum_mul, p'.sum_eq_one, one_mul]

/-- Support characterization: in a row best response, every pure action played with positive
probability achieves the best-response payoff. -/
theorem isRowBestResponse_iff_support_max [DecidableEq A] (G : BimatrixGame A B)
    (p : MixedStrategy A) (q : MixedStrategy B) :
    G.IsRowBestResponse p q ↔
      (∀ i : A, rowPayoff G.u₁ i q ≤ bilinearPayoff G.u₁ p q) ∧
      (∀ i : A, 0 < p.prob i → rowPayoff G.u₁ i q = bilinearPayoff G.u₁ p q) := by
  rw [isRowBestResponse_iff_forall_pure]
  constructor
  · intro h
    refine ⟨h, fun i hi => ?_⟩
    by_contra hne
    have hlt : rowPayoff G.u₁ i q < bilinearPayoff G.u₁ p q := lt_of_le_of_ne (h i) hne
    have hsum_lt : ∑ a : A, p.prob a * rowPayoff G.u₁ a q <
        ∑ a : A, p.prob a * bilinearPayoff G.u₁ p q := by
      apply Finset.sum_lt_sum
      · intro a _
        exact mul_le_mul_of_nonneg_left (h a) (p.nonneg a)
      · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt hi⟩
    rw [← bilinearPayoff_eq_sum_rowPayoff, ← Finset.sum_mul, p.sum_eq_one, one_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  · exact fun h => h.1

/-- Column best response iff every pure column action earns at most the equilibrium payoff. -/
theorem isColBestResponse_iff_forall_pure [DecidableEq B] (G : BimatrixGame A B)
    (p : MixedStrategy A) (q : MixedStrategy B) :
    G.IsColBestResponse p q ↔ ∀ j : B, colPayoff G.u₂ p j ≤ bilinearPayoff G.u₂ p q := by
  constructor
  · intro h j
    simpa [bilinearPayoff_pure_right] using h (MixedStrategy.pure j)
  · intro h q'
    rw [bilinearPayoff_eq_sum_colPayoff]
    calc ∑ j : B, colPayoff G.u₂ p j * q'.prob j
        ≤ ∑ j : B, bilinearPayoff G.u₂ p q * q'.prob j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (q'.nonneg j)
      _ = bilinearPayoff G.u₂ p q := by rw [← Finset.mul_sum, q'.sum_eq_one, mul_one]

end BimatrixGame

/-- A symmetric two-player finite game with payoff matrix `M : A → A → ℝ`:
when an individual playing `i` meets an individual playing `j`, the first receives `M i j`
and the second receives `M j i`. -/
structure SymmetricGame (A : Type*) [Fintype A] where
  /-- Payoff matrix: `payoff i j` is the payoff to strategy `i` against strategy `j`. -/
  payoff : A → A → ℝ

namespace SymmetricGame

variable {A : Type*} [Fintype A]

/-- View a symmetric game as a bimatrix game. -/
def toBimatrix (G : SymmetricGame A) : BimatrixGame A A where
  u₁ i j := G.payoff i j
  u₂ i j := G.payoff j i

/-- Expected payoff `pᵀ M q` to strategy `p` playing against `q`. -/
def expectedPayoff (G : SymmetricGame A) (p q : MixedStrategy A) : ℝ :=
  bilinearPayoff G.payoff p q

/-- Symmetric Nash equilibrium: `p*` is a best response to itself. -/
def IsSymmetricNash (G : SymmetricGame A) (p : MixedStrategy A) : Prop :=
  ∀ q : MixedStrategy A, G.expectedPayoff q p ≤ G.expectedPayoff p p

/-- Support characterization for symmetric Nash equilibria: `p*` is a symmetric Nash equilibrium
iff every pure action earns at most `(p*)ᵀ M p*`, and every pure action in the support of `p*`
earns exactly `(p*)ᵀ M p*`. -/
theorem isSymmetricNash_iff_support [DecidableEq A] (G : SymmetricGame A) (p : MixedStrategy A) :
    G.IsSymmetricNash p ↔
      (∀ i : A, rowPayoff G.payoff i p ≤ G.expectedPayoff p p) ∧
      (∀ i : A, 0 < p.prob i → rowPayoff G.payoff i p = G.expectedPayoff p p) := by
  exact G.toBimatrix.isRowBestResponse_iff_support_max p p

end SymmetricGame

/-! ### Section 4: Existence of Nash equilibrium in every 2×2 bimatrix game

A 2×2 bimatrix game is a low-dimensional reduction forced when a two-party interaction admits
two effective strategic alternatives per individual (e.g., cooperate/defect, escalate/yield,
comply/dissent). Every such reduction has at least one Nash equilibrium. -/

/-- Every 2×2 bimatrix game has a mixed-strategy Nash equilibrium (possibly pure). -/
theorem bimatrix_2x2_exists_nash (G : BimatrixGame (Fin 2) (Fin 2)) :
    ∃ p q : MixedStrategy (Fin 2), G.IsNash p q := by
  -- Check each of the four pure strategy profiles first.
  by_cases h00 : G.IsPureNash 0 0
  · exact ⟨MixedStrategy.pure 0, MixedStrategy.pure 0, h00.toNash⟩
  by_cases h01 : G.IsPureNash 0 1
  · exact ⟨MixedStrategy.pure 0, MixedStrategy.pure 1, h01.toNash⟩
  by_cases h10 : G.IsPureNash 1 0
  · exact ⟨MixedStrategy.pure 1, MixedStrategy.pure 0, h10.toNash⟩
  by_cases h11 : G.IsPureNash 1 1
  · exact ⟨MixedStrategy.pure 1, MixedStrategy.pure 1, h11.toNash⟩
  -- No pure Nash equilibrium exists: extract the strict best-response cycle inequalities.
  have hnot : ∀ i j : Fin 2, ¬ G.IsPureNash i j →
      G.u₁ i j < G.u₁ (1 - i) j ∨ G.u₂ i j < G.u₂ i (1 - j) := by
    intro i j hnp
    by_contra hall
    push Not at hall
    apply hnp
    constructor
    · intro i'
      fin_cases i <;> fin_cases i'
      · exact le_rfl
      · simpa using hall.1
      · simpa using hall.1
      · exact le_rfl
    · intro j'
      fin_cases j <;> fin_cases j'
      · exact le_rfl
      · simpa using hall.2
      · simpa using hall.2
      · exact le_rfl
  have c00 := hnot 0 0 h00
  have c01 := hnot 0 1 h01
  have c10 := hnot 1 0 h10
  have c11 := hnot 1 1 h11
  simp only [sub_zero, sub_self] at c00 c01 c10 c11
  -- Set shorthand for the payoff differences.
  set a0 := G.u₁ 0 0 - G.u₁ 1 0
  set a1 := G.u₁ 1 1 - G.u₁ 0 1
  set b0 := G.u₂ 0 0 - G.u₂ 0 1
  set b1 := G.u₂ 1 1 - G.u₂ 1 0
  -- Because no pure NE exists, either (a0 > 0, a1 > 0, b0 < 0, b1 < 0) or
  -- (a0 < 0, a1 < 0, b0 > 0, b1 > 0). In both cases a0 + a1 ≠ 0, b0 + b1 ≠ 0,
  -- and the indifference weights s = a1 / (a0 + a1), t = b1 / (b0 + b1) lie in (0, 1).
  have hsigns : (0 < a0 ∧ 0 < a1 ∧ b0 < 0 ∧ b1 < 0) ∨ (a0 < 0 ∧ a1 < 0 ∧ 0 < b0 ∧ 0 < b1) := by
    rcases c00 with h1 | h2
    · -- u₁ 0 0 < u₁ 1 0, so a0 < 0. Then c10 must be column: u₂ 1 0 < u₂ 1 1, so b1 > 0.
      have ha0 : a0 < 0 := by linarith
      have hb1 : 0 < b1 := by
        rcases c10 with h10' | h10'
        · linarith
        · linarith
      have ha1 : a1 < 0 := by
        rcases c11 with h11' | h11'
        · linarith
        · linarith
      have hb0 : 0 < b0 := by
        rcases c01 with h01' | h01'
        · linarith
        · linarith
      exact Or.inr ⟨ha0, ha1, hb0, hb1⟩
    · -- u₂ 0 0 < u₂ 0 1, so b0 < 0.
      have hb0 : b0 < 0 := by linarith
      have ha1 : 0 < a1 := by
        rcases c01 with h01' | h01'
        · linarith
        · linarith
      have hb1 : b1 < 0 := by
        rcases c11 with h11' | h11'
        · linarith
        · linarith
      have ha0 : 0 < a0 := by
        rcases c10 with h10' | h10'
        · linarith
        · linarith
      exact Or.inl ⟨ha0, ha1, hb0, hb1⟩
  have hdenom_a : a0 + a1 ≠ 0 := by
    rcases hsigns with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ <;> linarith
  have hdenom_b : b0 + b1 ≠ 0 := by
    rcases hsigns with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> linarith
  set q0 : ℝ := a1 / (a0 + a1)
  set p0 : ℝ := b1 / (b0 + b1)
  have hq0 : 0 ≤ q0 ∧ q0 ≤ 1 := by
    rcases hsigns with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · refine ⟨div_nonneg h2.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    · refine ⟨div_nonneg_of_nonpos h2.le (by linarith), ?_⟩
      rw [div_le_iff_of_neg (by linarith)]
      linarith
  have hp0 : 0 ≤ p0 ∧ p0 ≤ 1 := by
    rcases hsigns with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · refine ⟨div_nonneg_of_nonpos h2.le (by linarith), ?_⟩
      rw [div_le_iff_of_neg (by linarith)]
      linarith
    · refine ⟨div_nonneg h2.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  let p : MixedStrategy (Fin 2) := MixedStrategy.bernoulli p0 hp0.1 hp0.2
  let q : MixedStrategy (Fin 2) := MixedStrategy.bernoulli q0 hq0.1 hq0.2
  refine ⟨p, q, ?_, ?_⟩
  · -- Row player is indifferent between 0 and 1 under q.
    rw [G.isRowBestResponse_iff_forall_pure]
    have hind : rowPayoff G.u₁ 0 q = rowPayoff G.u₁ 1 q := by
      unfold rowPayoff
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [q, MixedStrategy.bernoulli, ↓reduceIte, Fin.reduceEq]
      have hdiff : (G.u₁ 0 0 * q0 + G.u₁ 0 1 * (1 - q0)) -
          (G.u₁ 1 0 * q0 + G.u₁ 1 1 * (1 - q0)) = (a0 + a1) * q0 - a1 := by
        dsimp [a0, a1]; ring
      have hzero : (a0 + a1) * q0 - a1 = 0 := by
        dsimp [q0]; field_simp [hdenom_a]; ring
      linarith
    have hbilin : bilinearPayoff G.u₁ p q = rowPayoff G.u₁ 0 q := by
      rw [bilinearPayoff_eq_sum_rowPayoff, Fin.sum_univ_two, ← hind]
      simp only [p, MixedStrategy.bernoulli, ↓reduceIte, Fin.reduceEq]
      ring
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [hbilin]
    · simp only [Fin.mk_one, Fin.isValue]; rw [hbilin, hind]
  · -- Column player is indifferent between 0 and 1 under p.
    rw [G.isColBestResponse_iff_forall_pure]
    have hind : colPayoff G.u₂ p 0 = colPayoff G.u₂ p 1 := by
      unfold colPayoff
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [p, MixedStrategy.bernoulli, ↓reduceIte, Fin.reduceEq]
      have hdiff : (p0 * G.u₂ 0 0 + (1 - p0) * G.u₂ 1 0) -
          (p0 * G.u₂ 0 1 + (1 - p0) * G.u₂ 1 1) = (b0 + b1) * p0 - b1 := by
        dsimp [b0, b1]; ring
      have hzero : (b0 + b1) * p0 - b1 = 0 := by
        dsimp [p0]; field_simp [hdenom_b]; ring
      linarith
    have hbilin : bilinearPayoff G.u₂ p q = colPayoff G.u₂ p 0 := by
      rw [bilinearPayoff_eq_sum_colPayoff, Fin.sum_univ_two, ← hind]
      simp only [q, MixedStrategy.bernoulli, ↓reduceIte, Fin.reduceEq]
      ring
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [hbilin]
    · simp only [Fin.mk_one, Fin.isValue]; rw [hbilin, hind]

/-! ### Section 5: von Neumann's Minimax Theorem for Finite Zero-Sum Games -/

/-- A finite two-player zero-sum game between two individuals with action sets `A` and `B`:
the row individual maximizes `payoff`, and the column individual minimizes `payoff`
(equivalently maximizes `-payoff`). -/
structure ZeroSumGame (A B : Type*) [Fintype A] [Fintype B] where
  /-- Payoff transferred from column individual to row individual. -/
  payoff : A → B → ℝ

namespace ZeroSumGame

variable {A B : Type*} [Fintype A] [Fintype B]

/-- View a zero-sum game as a bimatrix game with `u₂ = -u₁`. -/
def toBimatrix (G : ZeroSumGame A B) : BimatrixGame A B where
  u₁ i j := G.payoff i j
  u₂ i j := -G.payoff i j

/-- Row payoff map `p ↦ (j ↦ ∑ i, p i * M i j)` as a continuous linear map. -/
private def rowPayoffMap (M : A → B → ℝ) : (A → ℝ) →L[ℝ] (B → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p j => ∑ i : A, p i * M i j
      map_add' := fun p₁ p₂ => by
        ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r p => by
        ext j; simp [mul_assoc, Finset.mul_sum] }

/-- Continuity of a finite nonempty pointwise infimum of continuous real-valued functions. -/
private theorem continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.inf' hs fun i => f i x) := by
  classical
  refine Finset.Nonempty.cons_induction (fun a => ?_) (fun a s has hs ih => ?_) hs hf
  · intro hf'
    simpa using hf' a (Finset.mem_singleton_self a)
  · intro hf'
    have hfa : Continuous (f a) := hf' a (Finset.mem_cons_self a s)
    have hfs : Continuous (fun x => s.inf' hs fun i => f i x) :=
      ih fun i hi => hf' i (Finset.mem_cons_of_mem hi)
    convert hfa.min hfs using 1
    ext x
    exact Finset.inf'_cons (α := ℝ) hs (fun i => f i x)

/-- **von Neumann Minimax Theorem (1928):**
Every finite nonempty two-player zero-sum game has a saddle point `(p*, q*)` and game value `v`
such that `pᵀ M q* ≤ v ≤ (p*)ᵀ M q` for all mixed strategies `p, q`. -/
theorem minimax [Nonempty A] [Nonempty B] (G : ZeroSumGame A B) :
    ∃ (p : MixedStrategy A) (q : MixedStrategy B) (v : ℝ),
      (∀ p' : MixedStrategy A, bilinearPayoff G.payoff p' q ≤ v) ∧
      (∀ q' : MixedStrategy B, v ≤ bilinearPayoff G.payoff p q') := by
  classical
  -- Step 1: Maximize the continuous security level `g(p) = min_j ∑_i p i * M i j` on `simplexSet A`.
  let g : (A → ℝ) → ℝ := fun p =>
    Finset.univ.inf' Finset.univ_nonempty (fun j : B => ∑ i : A, p i * G.payoff i j)
  have hg_cont : Continuous g := by
    refine continuous_finset_inf' Finset.univ_nonempty fun j _ => ?_
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).mul continuous_const
  have hS_ne : (MixedStrategy.simplexSet A).Nonempty := by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact ⟨(MixedStrategy.pure a₀).prob, (MixedStrategy.pure a₀).mem_simplexSet⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    (MixedStrategy.isCompact_simplexSet A).exists_isMaxOn hS_ne hg_cont.continuousOn
  set v : ℝ := g p₀
  let pStar : MixedStrategy A := MixedStrategy.ofSimplexSet hp₀_mem
  have hv_lower : ∀ j : B, v ≤ colPayoff G.payoff pStar j := by
    intro j
    exact Finset.inf'_le (fun j' : B => ∑ i : A, p₀ i * G.payoff i j') (Finset.mem_univ j)
  have hpStar_bound : ∀ q' : MixedStrategy B, v ≤ bilinearPayoff G.payoff pStar q' := by
    intro q'
    rw [bilinearPayoff_eq_sum_colPayoff]
    calc v = ∑ j : B, v * q'.prob j := by rw [← Finset.mul_sum, q'.sum_eq_one, mul_one]
      _ ≤ ∑ j : B, colPayoff G.payoff pStar j * q'.prob j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv_lower j) (q'.nonneg j)
  -- Step 2: Compact convex image `K = rowPayoffMap '' simplexSet A`.
  let Φ := rowPayoffMap G.payoff
  let K : Set (B → ℝ) := Φ '' MixedStrategy.simplexSet A
  have hK_conv : Convex ℝ K := (MixedStrategy.convex_simplexSet A).linear_image Φ.toLinearMap
  have hK_comp : IsCompact K := (MixedStrategy.isCompact_simplexSet A).image Φ.continuous
  -- Step 3: For every `ε > 0`, separate `K` from the closed convex orthant `{w | ∀ j, v + ε ≤ w j}`.
  have hexists_approx : ∀ ε : ℝ, 0 < ε →
      ∃ q : B → ℝ, q ∈ MixedStrategy.simplexSet B ∧ ∀ i : A, ∑ j : B, G.payoff i j * q j ≤ v + ε := by
    intro ε hε
    let T : Set (B → ℝ) := {w : B → ℝ | ∀ j : B, v + ε ≤ w j}
    have hT_conv : Convex ℝ T := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab j
      dsimp [T] at hw₁ hw₂ ⊢
      have h1 : a * (v + ε) ≤ a * w₁ j := mul_le_mul_of_nonneg_left (hw₁ j) ha
      have h2 : b * (v + ε) ≤ b * w₂ j := mul_le_mul_of_nonneg_left (hw₂ j) hb
      have : a * (v + ε) + b * (v + ε) = v + ε := by rw [← add_mul, hab, one_mul]
      linarith
    have hT_closed : IsClosed T := by
      have hEq : T = ⋂ j : B, {w : B → ℝ | v + ε ≤ w j} := by
        ext w; simp [T]
      rw [hEq]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    have hdisj : Disjoint K T := by
      rw [Set.disjoint_left]
      rintro w ⟨p, hp_mem, rfl⟩ hwT
      have hgp : v + ε ≤ g p := by
        refine Finset.le_inf' Finset.univ_nonempty _ fun j _ => ?_
        exact hwT j
      have hle : g p ≤ v := hp₀_max hp_mem
      linarith
    obtain ⟨f, u₁, u₂, hfK, hu, hfT⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hT_conv hT_closed hdisj
    -- Extract coordinate weights `c j = f (Pi.single j 1)`.
    let c : B → ℝ := fun j => f (Pi.single j (1 : ℝ))
    have hf_eq : ∀ w : B → ℝ, f w = ∑ j : B, c j * w j := by
      intro w
      have hw : w = ∑ j : B, w j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- Each weight `c j ≥ 0` because `T` extends positively along every coordinate axis.
    have hc_nonneg : ∀ j : B, 0 ≤ c j := by
      intro j
      by_contra hneg
      push Not at hneg
      let w₀ : B → ℝ := fun _ => v + ε
      -- Choose `t > 0` large enough that `f (w₀ + t • e_j) ≤ u₂`.
      let t : ℝ := max 0 ((u₂ - f w₀) / c j + 1)
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      let w : B → ℝ := w₀ + t • Pi.single j (1 : ℝ)
      have hwT : w ∈ T := by
        intro k
        dsimp [w, w₀]
        by_cases hk : k = j
        · subst hk; simp [ht_nonneg]
        · simp [Pi.single_eq_of_ne hk]
      have hfw : u₂ < f w := hfT w hwT
      have hfw_eq : f w = f w₀ + t * c j := by
        simp only [w, map_add, map_smul, smul_eq_mul, c]
      have ht_ge : (u₂ - f w₀) / c j + 1 ≤ t := le_max_right _ _
      have hmul : t * c j ≤ ((u₂ - f w₀) / c j + 1) * c j :=
        mul_le_mul_of_nonpos_right ht_ge hneg.le
      have hcalc : ((u₂ - f w₀) / c j + 1) * c j = u₂ - f w₀ + c j := by
        field_simp [hneg.ne]
      linarith
    -- Sum of weights is strictly positive (otherwise `f = 0`, contradicting separation).
    have hc_sum_pos : 0 < ∑ j : B, c j := by
      have hnonneg : 0 ≤ ∑ j : B, c j := Finset.sum_nonneg fun j _ => hc_nonneg j
      by_contra hnpos
      have hzero : ∑ j : B, c j = 0 := le_antisymm (not_lt.mp hnpos) hnonneg
      have hall0 : ∀ j : B, c j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hc_nonneg k).mp hzero j (Finset.mem_univ j)
      have hf0 : ∀ w : B → ℝ, f w = 0 := fun w => by
        rw [hf_eq]; exact Finset.sum_eq_zero fun j _ => by rw [hall0 j, zero_mul]
      have ha : f (Φ p₀) < u₁ := hfK (Φ p₀) ⟨p₀, hp₀_mem, rfl⟩
      have hb : u₂ < f (fun _ => v + ε) := hfT (fun _ => v + ε) (fun _ => le_rfl)
      rw [hf0] at ha hb
      linarith
    -- Normalize `q j = c j / ∑ c`.
    let S : ℝ := ∑ j : B, c j
    let q : B → ℝ := fun j => c j / S
    have hq_mem : q ∈ MixedStrategy.simplexSet B := by
      refine ⟨fun j => div_nonneg (hc_nonneg j) hc_sum_pos.le, ?_⟩
      dsimp [q, S]
      rw [← Finset.sum_div, div_self hc_sum_pos.ne']
    refine ⟨q, hq_mem, fun i => ?_⟩
    -- Pure row strategy `e_i` maps under `Φ` into `K`.
    have he_mem : (MixedStrategy.pure i).prob ∈ MixedStrategy.simplexSet A :=
      (MixedStrategy.pure i).mem_simplexSet
    have hPhi_e : Φ (MixedStrategy.pure i).prob = fun j => G.payoff i j := by
      ext j
      change ∑ a : A, (MixedStrategy.pure i).prob a * G.payoff a j = G.payoff i j
      unfold MixedStrategy.pure ProbDist.pointMass
      simp
    have hfa : f (Φ (MixedStrategy.pure i).prob) < u₁ :=
      hfK _ ⟨_, he_mem, rfl⟩
    have hfb : u₂ < f (fun _ => v + ε) := hfT (fun _ => v + ε) (fun _ => le_rfl)
    rw [hPhi_e, hf_eq] at hfa
    rw [hf_eq] at hfb
    have hfb' : u₂ < S * (v + ε) := by
      simpa [S, ← Finset.sum_mul] using hfb
    have hlt : ∑ j : B, c j * G.payoff i j < S * (v + ε) := by linarith
    have hrew : ∑ j : B, G.payoff i j * q j = (∑ j : B, c j * G.payoff i j) / S := by
      dsimp [q]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, div_le_iff₀ hc_sum_pos]
    linarith
  -- Step 4: Take a sequence `ε_n = 1 / (n + 1)` and extract a limit point `q* ∈ simplexSet B`.
  choose qSeq hqSeq_mem hqSeq_bound using fun n : ℕ =>
    hexists_approx (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨qStarFun, hqStar_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (MixedStrategy.isCompact_simplexSet B).tendsto_subseq hqSeq_mem
  let qStar : MixedStrategy B := MixedStrategy.ofSimplexSet hqStar_mem
  have hqStar_pure : ∀ i : A, rowPayoff G.payoff i qStar ≤ v := by
    intro i
    have hlim_lhs : Tendsto (fun n : ℕ => ∑ j : B, G.payoff i j * qSeq (φ n) j) atTop
        (𝓝 (rowPayoff G.payoff i qStar)) := by
      unfold rowPayoff
      refine tendsto_finsetSum Finset.univ fun j _ => ?_
      exact tendsto_const_nhds.mul ((continuous_apply j).continuousAt.tendsto.comp hφ_tendsto)
    have hlim_rhs : Tendsto (fun n : ℕ => v + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 v) := by
      have h1 : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      simpa using tendsto_const_nhds.add h2
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.Eventually.of_forall fun n => hqSeq_bound (φ n) i)
  refine ⟨pStar, qStar, v, fun p' => ?_, hpStar_bound⟩
  rw [bilinearPayoff_eq_sum_rowPayoff]
  calc ∑ i : A, p'.prob i * rowPayoff G.payoff i qStar
      ≤ ∑ i : A, p'.prob i * v :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hqStar_pure i) (p'.nonneg i)
    _ = v := by rw [← Finset.sum_mul, p'.sum_eq_one, one_mul]

/-- Every finite nonempty two-player zero-sum game admits a mixed-strategy Nash equilibrium. -/
theorem exists_nash [Nonempty A] [Nonempty B] (G : ZeroSumGame A B) :
    ∃ p : MixedStrategy A, ∃ q : MixedStrategy B, G.toBimatrix.IsNash p q := by
  obtain ⟨p, q, v, hp, hq⟩ := G.minimax
  refine ⟨p, q, ?_, ?_⟩
  · intro p'
    exact (hp p').trans (hq q)
  · intro q'
    have hneg : ∀ (a : MixedStrategy A) (b : MixedStrategy B),
        bilinearPayoff G.toBimatrix.u₂ a b = -bilinearPayoff G.payoff a b := by
      intro a b
      unfold toBimatrix bilinearPayoff
      simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [hneg, hneg]
    linarith [hp p, hq q']

end ZeroSumGame

/-! ### Section 6: General `n`-player Nash Existence as a Named Hypothesis -/

/-- Named hypothesis for general finite `n`-player Nash equilibrium existence (Nash 1950, 1951).

Mathlib v4.36.0 does not yet include Brouwer's or Kakutani's fixed-point theorem, so general
finite `n`-player existence is stated here as an explicit named hypothesis rather than a global
postulate. Every finite 2×2 bimatrix game (`bimatrix_2x2_exists_nash`) and every finite two-player
zero-sum game (`ZeroSumGame.exists_nash`) is proved unconditionally above. -/
def GeneralNashExistenceHypothesis : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : NormalFormGame ι A),
    ∃ σ : ∀ i, MixedStrategy (A i), G.IsNashEquilibrium σ

/-! ### Section 7: Geometric Discounting for Repeated Games -/

section Discounting

/-- Geometrically discounted sum `∑' t, δ ^ t * x t`. -/
def disc (δ : ℝ) (x : ℕ → ℝ) : ℝ := ∑' t, δ ^ t * x t

/-- A bounded payoff stream `|x t| ≤ M` is geometrically summable for `0 ≤ δ < 1`. -/
theorem summable_disc {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) :
    Summable (fun t => δ ^ t * x t) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hδ0 hδ1).mul_right M) ?_
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
  exact mul_le_mul_of_nonneg_left (hx t) (pow_nonneg hδ0 t)

/-- Discounted value of a constant stream `c`: `c / (1 - δ)`. -/
theorem disc_const {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (c : ℝ) :
    disc δ (fun _ => c) = c / (1 - δ) := by
  unfold disc
  rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1]
  field_simp

/-- Monotonicity of discounted sums for bounded streams under `0 ≤ δ < 1`. -/
theorem disc_mono {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x y : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) (hy : ∀ t, |y t| ≤ M) (hxy : ∀ t, x t ≤ y t) :
    disc δ x ≤ disc δ y :=
  Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hxy t) (pow_nonneg hδ0 t))
    (summable_disc hδ0 hδ1 hx) (summable_disc hδ0 hδ1 hy)

/-- Splitting a discounted sum after the first `k + 1` periods. -/
theorem disc_split {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) (k : ℕ) :
    disc δ x =
      ∑ t ∈ range (k + 1), δ ^ t * x t + δ ^ (k + 1) * disc δ (fun t => x (t + (k + 1))) := by
  unfold disc
  rw [← (summable_disc hδ0 hδ1 hx).sum_add_tsum_nat_add (k + 1), ← tsum_mul_left]
  congr 1
  refine tsum_congr fun t => ?_
  rw [pow_add]
  ring

/-- Only period `0` contributes to a discounted sum when every subsequent term vanishes. -/
theorem tsum_first {δ : ℝ} {f : ℕ → ℝ} (hf : ∀ t, f (t + 1) = 0) :
    ∑' t, δ ^ t * f t = f 0 := by
  rw [tsum_eq_single 0 (fun t ht => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [hf s, mul_zero])]
  simp

/-- Discounted sum specialization of `tsum_first`. -/
theorem disc_first {δ : ℝ} {f : ℕ → ℝ} (hf : ∀ t, f (t + 1) = 0) :
    disc δ f = f 0 :=
  tsum_first hf

end Discounting

end

end Games.Core

#print axioms Games.Core.MixedStrategy.convex_simplexSet
#print axioms Games.Core.MixedStrategy.isClosed_simplexSet
#print axioms Games.Core.MixedStrategy.isCompact_simplexSet
#print axioms Games.Core.MixedStrategy.mem_simplexSet
#print axioms Games.Core.NormalFormGame.expectedPayoff_pure
#print axioms Games.Core.bilinearPayoff_eq_sum_rowPayoff
#print axioms Games.Core.bilinearPayoff_eq_sum_colPayoff
#print axioms Games.Core.bilinearPayoff_pure_left
#print axioms Games.Core.bilinearPayoff_pure_right
#print axioms Games.Core.BimatrixGame.IsPureNash.toNash
#print axioms Games.Core.BimatrixGame.isRowBestResponse_iff_forall_pure
#print axioms Games.Core.BimatrixGame.isRowBestResponse_iff_support_max
#print axioms Games.Core.BimatrixGame.isColBestResponse_iff_forall_pure
#print axioms Games.Core.SymmetricGame.isSymmetricNash_iff_support
#print axioms Games.Core.bimatrix_2x2_exists_nash
#print axioms Games.Core.ZeroSumGame.minimax
#print axioms Games.Core.ZeroSumGame.exists_nash
#print axioms Games.Core.summable_disc
#print axioms Games.Core.disc_const
#print axioms Games.Core.disc_mono
#print axioms Games.Core.disc_split
#print axioms Games.Core.tsum_first
#print axioms Games.Core.disc_first
