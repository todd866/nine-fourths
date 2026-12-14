/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Two-State Markov Chain Stationarity

Exact detailed-balance and uniqueness theorems for the stationary distribution of a two-state
Markov chain (or continuous-time two-state jump process) with off-diagonal transition rates or
probabilities `qBA` (from state `B` to `A`) and `qAB` (from state `A` to `B`).

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.

## Main results

* `stationaryA`, `stationaryB`: the stationary weights `qBA / (qBA + qAB)` and
  `qAB / (qBA + qAB)`.
* `twoState_stationary_unique`: whenever `qBA + qAB ≠ 0`, `(stationaryA, stationaryB)` sums to
  `1`, satisfies detailed balance `πB · qBA = πA · qAB`, and is the unique normalized solution
  of detailed balance (equivalently, of the stationary balance equations
  `pA = (1 - qAB) pA + qBA pB`, `pB = qAB pA + (1 - qBA) pB`).
* `stationaryA_nonneg`, `stationaryB_nonneg`: nonnegativity under nonnegative transition rates.
-/

namespace Unification.Spine.MarkovChain

noncomputable section

/-- Stationary weight on state `A` given transition rate `qBA` (`B → A`) and `qAB` (`A → B`). -/
def stationaryA (qBA qAB : ℝ) : ℝ := qBA / (qBA + qAB)

/-- Stationary weight on state `B` given transition rate `qBA` (`B → A`) and `qAB` (`A → B`). -/
def stationaryB (qBA qAB : ℝ) : ℝ := qAB / (qBA + qAB)

/-- Stationary weights sum to `1` whenever `qBA + qAB ≠ 0`. -/
theorem stationary_add_eq_one {qBA qAB : ℝ} (hsum : qBA + qAB ≠ 0) :
    stationaryA qBA qAB + stationaryB qBA qAB = 1 := by
  unfold stationaryA stationaryB
  rw [← add_div, div_self hsum]

/-- Detailed balance: `πB · qBA = πA · qAB`. -/
theorem stationary_detailed_balance (qBA qAB : ℝ) :
    stationaryB qBA qAB * qBA = stationaryA qBA qAB * qAB := by
  unfold stationaryA stationaryB
  ring

/-- Nonnegativity of `stationaryA` when transition rates are nonnegative. -/
theorem stationaryA_nonneg {qBA qAB : ℝ} (hBA : 0 ≤ qBA) (hAB : 0 ≤ qAB) :
    0 ≤ stationaryA qBA qAB :=
  div_nonneg hBA (add_nonneg hBA hAB)

/-- Nonnegativity of `stationaryB` when transition rates are nonnegative. -/
theorem stationaryB_nonneg {qBA qAB : ℝ} (hBA : 0 ≤ qBA) (hAB : 0 ≤ qAB) :
    0 ≤ stationaryB qBA qAB :=
  div_nonneg hAB (add_nonneg hBA hAB)

/-- Uniqueness of the stationary distribution of a two-state chain: when `qBA + qAB ≠ 0`,
`(stationaryA qBA qAB, stationaryB qBA qAB)` is the unique pair `(pA, pB)` summing to `1`
and satisfying detailed balance `pB · qBA = pA · qAB`. -/
theorem twoState_stationary_unique {qBA qAB : ℝ} (hsum : qBA + qAB ≠ 0) :
    stationaryA qBA qAB + stationaryB qBA qAB = 1 ∧
      stationaryB qBA qAB * qBA = stationaryA qBA qAB * qAB ∧
      ∀ pA pB : ℝ, pA + pB = 1 → pB * qBA = pA * qAB →
        pA = stationaryA qBA qAB ∧ pB = stationaryB qBA qAB := by
  refine ⟨stationary_add_eq_one hsum, stationary_detailed_balance qBA qAB, ?_⟩
  intro pA pB h1 h2
  unfold stationaryA stationaryB
  constructor
  · rw [eq_div_iff hsum]
    have : pB = 1 - pA := by linarith
    subst this
    linear_combination -h2
  · rw [eq_div_iff hsum]
    have : pA = 1 - pB := by linarith
    subst this
    linear_combination h2

/-- Equivalence between discrete-time invariance `pA = (1 - qAB) pA + qBA pB` and detailed
balance `pB · qBA = pA · qAB`. -/
theorem stationary_eq_iff_detailed_balance (qBA qAB pA pB : ℝ) :
    (1 - qAB) * pA + qBA * pB = pA ↔ pB * qBA = pA * qAB := by
  constructor <;> intro h <;> linarith

end

end Unification.Spine.MarkovChain

#print axioms Unification.Spine.MarkovChain.stationary_add_eq_one
#print axioms Unification.Spine.MarkovChain.stationary_detailed_balance
#print axioms Unification.Spine.MarkovChain.stationaryA_nonneg
#print axioms Unification.Spine.MarkovChain.stationaryB_nonneg
#print axioms Unification.Spine.MarkovChain.twoState_stationary_unique
#print axioms Unification.Spine.MarkovChain.stationary_eq_iff_detailed_balance
