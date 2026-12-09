/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Stepwise Co-Option Reachability on Subset Assembly Graphs

**Tier A** — elementary finite graph reachability (exaptation / co-option assembly pathways for
multi-part molecular machines; cf. Pallen & Matzke 2006, *Nat. Rev. Microbiol.* 4:784–790),
upstreamable, no programme ontology.

A molecular machine consists of `n` parts (`Fin n`). Its target function (e.g. rotary motility)
may require all `n` parts (`targetFn S ↔ S = Finset.univ`), so every proper subset lacks the
target function. Nevertheless, if intermediate subsets carry *other* selected functions (such
as type III secretion, adhesion, or export regulation), single-part stepwise assembly can reach
the full machine `Finset.univ` from an ancestral subset or `∅`.

## Main results (`PROVED` as finite graph-reachability statements)

1. **`cooption_reachable_of_chain`:**
   Given a stepwise assembly chain `S 0, S 1, ..., S k` where each transition adds a single
   part and every intermediate subset carries *some* selected function `viable (S j)`, `S k`
   is reachable from `S 0` in the viable single-part assembly graph — even if `targetFn`
   vanishes on every proper subset.
2. **`cooption_reachable_all_parts_of_order`:**
   For any permutation / ordering `e : Fin n ≃ Fin n` of the `n` parts whose prefixes all
   carry some selected function, `Finset.univ` is reachable from `∅` via `n` viable single-part
   steps.
3. **`not_reachable_if_only_targetFn`:**
   Conversely, if `n ≥ 2` and the *only* viable nonempty subset were `Finset.univ` itself
   (no co-opted intermediate functions), then `Finset.univ` is unreachable from `∅` in single-part
   viable steps.
4. **`t3ss_flagellum_witness` (`ILLUSTRATION`):**
   Explicit 3-part illustration (export core → hook → filament) exhibiting reachability with
   co-option and unreachability without it.
-/

namespace Unification.CellBio.Motors.Cooption

open Finset

/-- Single-part viable assembly step on subsets of `Fin n`: adds one new part `x ∉ S` while
staying inside subsets satisfying `viable`. -/
def ViableStep {n : ℕ} (viable : Finset (Fin n) → Prop) (S T : Finset (Fin n)) : Prop :=
  viable S ∧ viable T ∧ ∃ x : Fin n, x ∉ S ∧ T = insert x S

/-- Target machine function requiring all `n` parts (`S = Finset.univ`). -/
def allPartsFn (n : ℕ) (S : Finset (Fin n)) : Prop :=
  S = Finset.univ

/-- **Stepwise co-option reachability (`PROVED`):**
any chain `S 0, ..., S k` of single-part additions whose intermediate subsets all satisfy
`viable` establishes reachability `ReflTransGen (ViableStep viable) (S 0) (S k)`. -/
theorem cooption_reachable_of_chain {n k : ℕ} {viable : Finset (Fin n) → Prop}
    (S : ℕ → Finset (Fin n))
    (hviable : ∀ i ≤ k, viable (S i))
    (hstep : ∀ i < k, ∃ x : Fin n, x ∉ S i ∧ S (i + 1) = insert x (S i)) :
    Relation.ReflTransGen (ViableStep viable) (S 0) (S k) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
      have hprev := ih (fun i hi => hviable i (Nat.le_succ_of_le hi))
        (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
      exact Relation.ReflTransGen.tail hprev
        ⟨hviable k (Nat.le_succ k), hviable (k + 1) le_rfl, hstep k (Nat.lt_succ_self k)⟩

/-- Prefix subset of the first `i` parts under an assembly ordering `e : Fin n ≃ Fin n`. -/
def prefixParts {n : ℕ} (e : Fin n ≃ Fin n) (i : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => j.val < i).image e

/-- **Full-machine co-option reachability (`PROVED`):**
if there exists an ordering `e : Fin n ≃ Fin n` of the `n` parts such that every prefix subset
carries some selected function (`viable (prefixParts e i)` for `i ≤ n`), then `Finset.univ` is
reachable from `∅` in viable single-part steps — even when `allPartsFn n` is false on every
proper prefix (`i < n`). -/
theorem cooption_reachable_all_parts_of_order {n : ℕ} {viable : Finset (Fin n) → Prop}
    (e : Fin n ≃ Fin n)
    (hviable : ∀ i ≤ n, viable (prefixParts e i)) :
    Relation.ReflTransGen (ViableStep viable) ∅ Finset.univ ∧
      ∀ i < n, ¬ allPartsFn n (prefixParts e i) := by
  have h0 : prefixParts e 0 = ∅ := by
    ext x
    simp [prefixParts]
  have hn : prefixParts e n = Finset.univ := by
    ext x
    simp only [prefixParts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨e.symm x, (e.symm x).isLt, e.apply_symm_apply x⟩
  have hstep : ∀ i < n, ∃ x : Fin n, x ∉ prefixParts e i ∧
      prefixParts e (i + 1) = insert x (prefixParts e i) := by
    intro i hi
    let idx : Fin n := ⟨i, hi⟩
    refine ⟨e idx, ?_, ?_⟩
    · simp only [prefixParts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and]
      intro j hj heq
      have hji := e.injective heq
      have : j.val = i := congrArg Fin.val hji
      omega
    · ext x
      simp only [prefixParts, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · left
          congr 1
          exact Fin.ext heq
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨idx, Nat.lt_succ_self i, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hreach := cooption_reachable_of_chain (prefixParts e) hviable hstep
  rw [h0, hn] at hreach
  refine ⟨hreach, ?_⟩
  intro i hi hall
  unfold allPartsFn at hall
  have hmem : e ⟨i, hi⟩ ∈ prefixParts e i := by
    rw [hall]
    exact Finset.mem_univ _
  simp only [prefixParts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨j, hj, heq⟩ := hmem
  have hval : j.val = i := congrArg Fin.val (e.injective heq)
  omega

/-- **Unreachability when only `∅` and the full set are viable (`PROVED`):**
for `n ≥ 2`, if the only viable subsets are `∅` and `Finset.univ` (no intermediate selected
functions), then `Finset.univ` is unreachable from `∅` via viable single-part steps. -/
theorem not_reachable_if_only_targetFn {n : ℕ} (hn : 2 ≤ n) :
    ¬ Relation.ReflTransGen (ViableStep (fun S : Finset (Fin n) => S = ∅ ∨ S = Finset.univ))
        ∅ Finset.univ := by
  intro hreach
  have hstay : ∀ T,
      Relation.ReflTransGen (ViableStep (fun S : Finset (Fin n) => S = ∅ ∨ S = Finset.univ))
        ∅ T → T = ∅ := by
    intro T h
    induction h with
    | refl => rfl
    | @tail b c _ hstep ih =>
        subst ih
        rcases hstep with ⟨_, hc, x, _, rfl⟩
        rcases hc with h0 | huniv
        · exact absurd h0 (Finset.insert_ne_empty x ∅)
        · have hcard := congrArg Finset.card huniv
          rw [Finset.card_insert_of_notMem (Finset.notMem_empty x), Finset.card_empty,
            Finset.card_univ, Fintype.card_fin] at hcard
          omega
  have heq := hstay Finset.univ hreach
  have hcard := congrArg Finset.card heq
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
  omega

/-- **3-part T3SS → hook → filament co-option witness (`ILLUSTRATION`):**
even though motility (`allPartsFn 3`) requires all 3 parts, equipping subsets with intermediate
functions (`∅`, `{0}` = T3SS export core, `{0, 1}` = export + hook, `{0, 1, 2}` = full
flagellum) makes `Finset.univ` reachable from `∅`, whereas `allPartsFn 3` alone does not. -/
theorem t3ss_flagellum_witness :
    let coopted : Finset (Fin 3) → Prop := fun S =>
      S = ∅ ∨ S = {0} ∨ S = {0, 1} ∨ S = Finset.univ
    Relation.ReflTransGen (ViableStep coopted) ∅ (Finset.univ : Finset (Fin 3)) ∧
      ¬ Relation.ReflTransGen (ViableStep (fun S : Finset (Fin 3) => S = ∅ ∨ S = Finset.univ))
        ∅ Finset.univ := by
  dsimp only
  refine ⟨?_, not_reachable_if_only_targetFn (n := 3) (by omega)⟩
  refine (cooption_reachable_all_parts_of_order (Equiv.refl (Fin 3)) ?_).1
  intro i hi
  interval_cases i
  · left; ext x; simp [prefixParts]
  · right; left; ext x; simp [prefixParts]
  · right; right; left; ext x; simp [prefixParts]; fin_cases x <;> decide
  · right; right; right; ext x; simp [prefixParts]

end Unification.CellBio.Motors.Cooption

#print axioms Unification.CellBio.Motors.Cooption.cooption_reachable_of_chain
#print axioms Unification.CellBio.Motors.Cooption.cooption_reachable_all_parts_of_order
#print axioms Unification.CellBio.Motors.Cooption.not_reachable_if_only_targetFn
#print axioms Unification.CellBio.Motors.Cooption.t3ss_flagellum_witness
