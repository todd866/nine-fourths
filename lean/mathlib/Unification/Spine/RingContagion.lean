/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Threshold-1 Contagion and Best-Response Spread on a Cycle

Deterministic nearest-neighbor contagion on the discrete cycle `ZMod N`: each vertex takes
value `true` at the next step if at least one of its two neighbors is `true` (`orStep`).

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.

## Main results

* `orStep_block_spread`: a contiguous block of length `m ≥ 2` of `true` values grows by one
  position at each end under `orStep`, yielding a block of length `m + 2`.
* `orStep_block_iterate`: after `r` steps the block covers `m + 2r` positions.
* `block_all` / `orStep_spread_all`: on any cycle `ZMod N` (`[NeZero N]`), a contiguous seed
  of at least two `true` values takes over the entire cycle within `N` steps.
* `orStep_allTrue_fixed`: the constant `true` state is absorbing.
* `orStep_single_reverts`: for `N ≥ 3`, a single isolated `true` vertex flips to `false` on
  the next step.
* `twoNeighborBestReply_eq_orStep`: any synchronous two-neighbor binary `2 × 2` payoff update
  with `c < a`, `b < d`, and `d - b < a - c` reduces pointwise to `orStep`.
-/

namespace Unification.Spine.RingContagion

section OrDynamics

variable {N : ℕ}

/-- Nearest-neighbor threshold-1 contagion on `ZMod N`: site `i` becomes `true` iff at least
one neighbor (`i - 1` or `i + 1`) is currently `true`. -/
def orStep (s : ZMod N → Bool) (i : ZMod N) : Bool :=
  s (i - 1) || s (i + 1)

/-- Contiguous block of `m` consecutive `true` sites starting at `j` on `ZMod N`. -/
def Block (s : ZMod N → Bool) (j : ZMod N) (m : ℕ) : Prop :=
  ∀ t : ℕ, t < m → s (j + t) = true

/-- A contiguous block of length `m ≥ 2` grows by one site at each end under `orStep`. -/
theorem orStep_block_spread {s : ZMod N → Bool} {j : ZMod N} {m : ℕ}
    (hm : 2 ≤ m) (hb : Block s j m) :
    Block (orStep s) (j - 1) (m + 2) := by
  intro t ht
  unfold orStep
  rcases Nat.lt_or_ge t 2 with h | h
  · have hbt := hb t (by omega)
    simp only [Bool.or_eq_true]
    right
    have e : j - 1 + (t : ZMod N) + 1 = j + t := by ring
    rw [e]
    exact hbt
  · have hbt := hb (t - 2) (by omega)
    simp only [Bool.or_eq_true]
    left
    have e : j - 1 + (t : ZMod N) - 1 = j + ((t - 2 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [e]
    exact hbt

/-- After `r` iterations of `orStep`, a block of length `m ≥ 2` covers `m + 2r` positions. -/
theorem orStep_block_iterate {s : ZMod N → Bool} {j : ZMod N} {m : ℕ}
    (hm : 2 ≤ m) (hb : Block s j m) (r : ℕ) :
    Block (orStep^[r] s) (j - r) (m + 2 * r) := by
  induction r with
  | zero => simpa using hb
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hsp := orStep_block_spread (by omega) ih
    have e : j - (r : ZMod N) - 1 = j - ((r + 1 : ℕ) : ZMod N) := by push_cast; ring
    rw [e] at hsp
    simpa [Nat.mul_succ, Nat.add_assoc] using hsp

/-- A block of length at least `N` covers the entire cycle `ZMod N`. -/
theorem block_all [NeZero N] {s : ZMod N → Bool} {j : ZMod N} {m : ℕ}
    (hmN : N ≤ m) (hb : Block s j m) (i : ZMod N) : s i = true := by
  have := hb (i - j).val (lt_of_lt_of_le (ZMod.val_lt _) hmN)
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- From any contiguous block of at least two `true` sites, `orStep` reaches all-`true`
within `N` steps. -/
theorem orStep_spread_all [NeZero N] {s : ZMod N → Bool} {j : ZMod N} {m : ℕ}
    (hm : 2 ≤ m) (hb : Block s j m) (i : ZMod N) :
    (orStep^[N] s) i = true :=
  block_all (by omega) (orStep_block_iterate hm hb N) i

/-- All-`true` is a fixed point of `orStep`. -/
theorem orStep_allTrue_fixed :
    orStep (fun _ : ZMod N => true) = fun _ => true := by
  funext i
  rfl

/-- On a cycle of length `N ≥ 3`, a single isolated `true` site reverts to `false` in one step. -/
theorem orStep_single_reverts (hN : 3 ≤ N) (j : ZMod N) :
    orStep (fun i => decide (i = j)) j = false := by
  have h1 : j - 1 ≠ j := by
    intro h
    have h10 : (1 : ZMod N) = 0 := by linear_combination -h
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h10
  have h2 : j + 1 ≠ j := by
    intro h
    have h10 : (1 : ZMod N) = 0 := by linear_combination h
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero h10
  simp [orStep, h1, h2]

end OrDynamics

section TwoNeighborBestReply

variable {N : ℕ}

/-- Payoff matrix entry for a binary `2 × 2` interaction with entries `(a, b; c, d)`. -/
def binPay (a b c d : ℝ) : Bool → Bool → ℝ
  | true, true => a
  | true, false => b
  | false, true => c
  | false, false => d

/-- Synchronous strict best-reply update against two cycle neighbors (ties resolve to `false`). -/
noncomputable def twoNeighborBestReply (a b c d : ℝ) (s : ZMod N → Bool) (i : ZMod N) : Bool := by
  classical
  exact decide
    (binPay a b c d false (s (i - 1)) + binPay a b c d false (s (i + 1)) <
      binPay a b c d true (s (i - 1)) + binPay a b c d true (s (i + 1)))

/-- When `c < a`, `b < d`, and `d - b < a - c`, synchronous two-neighbor best reply equals
`orStep`. -/
theorem twoNeighborBestReply_eq_orStep {a b c d : ℝ}
    (hac : c < a) (hbd : b < d) (hrd : d - b < a - c) (s : ZMod N → Bool) :
    twoNeighborBestReply a b c d s = orStep s := by
  funext i
  unfold twoNeighborBestReply orStep
  cases h1 : s (i - 1) <;> cases h2 : s (i + 1) <;>
    simp only [binPay, Bool.or_false, Bool.or_true] <;>
    first
      | exact decide_eq_true (by linarith)
      | exact decide_eq_false (by intro h; linarith)

end TwoNeighborBestReply

end Unification.Spine.RingContagion

#print axioms Unification.Spine.RingContagion.orStep_block_spread
#print axioms Unification.Spine.RingContagion.orStep_block_iterate
#print axioms Unification.Spine.RingContagion.block_all
#print axioms Unification.Spine.RingContagion.orStep_spread_all
#print axioms Unification.Spine.RingContagion.orStep_allTrue_fixed
#print axioms Unification.Spine.RingContagion.orStep_single_reverts
#print axioms Unification.Spine.RingContagion.twoNeighborBestReply_eq_orStep
