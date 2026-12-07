/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A faithful finite readout bounds distinguishable behaviour

## Proved core

A **faithful readout** is a map from the carrier into `Fin k` such that one-step
behaviour is a function of the readout and the next readout is a function of the
current readout. Nothing in the cardinality theorems assumes a biological carrier.

1. **One step (`behaviours_card_le`).** The set of one-step behaviours has
   cardinality at most `k`.
2. **Futures (`futures_card_le`, `faithful_futures`).** Over every horizon `n`,
   the set of distinguishable readout-futures has cardinality at most `k`.
   Equal readouts determine the same future.
3. **Sharpness (`bound_sharp`).** The identity readout on `Fin k` attains `k`.
4. **Partition entropy rate (`alphabet_card`, `entropy_rate`, `factor_blocks_le`,
   `factor_log_le`).** There are exactly `k ^ n` words of length `n` on a
   `k`-symbol alphabet, so
   `(1 / n) * log(k ^ n) = log k` for `n > 0`. Any behaviour that factors
   through those words distinguishes at most `k ^ n` blocks, and the logarithm
   of that count is at most `n * log k` whenever `k > 0`.
5. **Goodhart for a coordinate projection (`projection_goodhart`,
   `feasible_maximiser_misses_target`, `monotone_proxy_blocks_goodhart`).**
   The proxy is the first coordinate of a pair of natural numbers and the
   target is the sum. If a strict gain in the kept coordinate is strictly
   smaller than the loss in the dropped coordinate, the proxy rises and the
   target falls. On a three-point feasible set the proxy maximiser is strictly
   worse on the target than another feasible point. A target that is a
   nondecreasing function of its proxy admits no such step.

## Premise, not a theorem

Author's thesis: a mechanism whose update is clocked linear algebra on a
faithful finite readout does not reach the complexity a biological system
maintains of itself, and an interpretable mechanism that is not self-maintaining
at the molecular level does not get near that complexity either.

That sentence is `biologicalReach`, recorded as `ClaimStatus.conjecture`.
No theorem above takes it as a hypothesis.
-/

@[expose] public section

namespace Unification.Alignment.Readout

/-! ## Faithful readout -/

/-- Behaviour determined by an autonomous readout into `k` distinguishable states.

`readout` lands in `Fin k`. `observe` and `next` are functions of that readout
alone: one-step behaviour factors through `readout`, and the successor readout
factors through `readout`. -/
structure FaithfulReadout (X : Type*) (k : ℕ) where
  readout : X → Fin k
  next : Fin k → Fin k
  dynamics : X → X
  dynamics_factors : ∀ x, readout (dynamics x) = next (readout x)
  observe : Fin k → Fin k
  behaviour : X → Fin k
  behaviour_factors : ∀ x, behaviour x = observe (readout x)

namespace FaithfulReadout

variable {X : Type*} {k : ℕ}

/-- The readout after `t` autonomous steps is the `t`-th iterate of `next`. -/
theorem readout_iterate (R : FaithfulReadout X k) (x : X) (t : ℕ) :
    R.readout (R.dynamics^[t] x) = R.next^[t] (R.readout x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', R.dynamics_factors, ih]

/-- One-step behaviour is the observation of the readout. -/
theorem behaviour_of_readout (R : FaithfulReadout X k) (x : X) :
    R.behaviour x = R.observe (R.readout x) :=
  R.behaviour_factors x

/-- Horizon-`n` future of the readout, determined by the starting readout. -/
def future (R : FaithfulReadout X k) (x : X) (n : ℕ) : Fin n → Fin k :=
  fun t => R.next^[t.val] (R.readout x)

/-- Equal readouts determine the same future at every horizon. -/
theorem faithful_futures (R : FaithfulReadout X k) {x y : X}
    (h : R.readout x = R.readout y) (n : ℕ) :
    R.future x n = R.future y n := by
  funext t
  simp [future, h]

/-- Distinguishable one-step behaviours number at most `k`. -/
theorem behaviours_card_le (R : FaithfulReadout X k) :
    Nat.card (Set.range R.behaviour) ≤ k := by
  classical
  have hsub : Set.range R.behaviour ⊆ Set.range R.observe := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R.readout x, (R.behaviour_factors x).symm⟩
  have : Fintype (Set.range R.observe) := (Set.finite_range R.observe).fintype
  have : Fintype (Set.range R.behaviour) :=
    (Set.Finite.subset (Set.finite_range R.observe) hsub).fintype
  calc
    Nat.card (Set.range R.behaviour)
        = Fintype.card (Set.range R.behaviour) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Set.range R.observe) :=
        Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Fintype.card (Fin k) := Fintype.card_range_le R.observe
    _ = k := by simp [Fintype.card_fin]

/-- Distinguishable readout-futures over a horizon of length `n` number at most `k`. -/
theorem futures_card_le (R : FaithfulReadout X k) (n : ℕ) :
    Nat.card (Set.range fun x => R.future x n) ≤ k := by
  classical
  let g : Fin k → Fin n → Fin k := fun s t => R.next^[t.val] s
  have hsub : Set.range (fun x => R.future x n) ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R.readout x, rfl⟩
  have : Fintype (Set.range g) := (Set.finite_range g).fintype
  have : Fintype (Set.range fun x => R.future x n) :=
    (Set.Finite.subset (Set.finite_range g) hsub).fintype
  calc
    Nat.card (Set.range fun x => R.future x n)
        = Fintype.card (Set.range fun x => R.future x n) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Set.range g) :=
        Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Fintype.card (Fin k) := Fintype.card_range_le g
    _ = k := by simp [Fintype.card_fin]

end FaithfulReadout

/-- The bound is attained by the identity readout on `Fin k`. -/
theorem bound_sharp (k : ℕ) :
    ∃ R : FaithfulReadout (Fin k) k, Nat.card (Set.range R.behaviour) = k := by
  let R : FaithfulReadout (Fin k) k := {
    readout := id
    next := id
    dynamics := id
    dynamics_factors := fun _ => rfl
    observe := id
    behaviour := id
    behaviour_factors := fun _ => rfl
  }
  refine ⟨R, ?_⟩
  have hb : R.behaviour = id := rfl
  rw [hb, Set.range_id]
  simp [Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## Finite-partition entropy rate -/

/-- A `k`-symbol alphabet has exactly `k ^ n` words of length `n`. -/
theorem alphabet_card (k n : ℕ) : Fintype.card (Fin n → Fin k) = k ^ n := by
  simp [Fintype.card_fin]

/-- Exponential rate of the full `k`-symbol shift: `(1 / n) log(k ^ n) = log k`. -/
theorem entropy_rate (k n : ℕ) (_hk : 0 < k) (hn : 0 < n) :
    (n : ℝ)⁻¹ * Real.log (Fintype.card (Fin n → Fin k) : ℝ) = Real.log (k : ℝ) := by
  rw [alphabet_card, Nat.cast_pow, Real.log_pow]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- A behaviour that factors through length-`n` readout words distinguishes at most
`k ^ n` blocks. -/
theorem factor_blocks_le {β : Type*} (k n : ℕ) (f : (Fin n → Fin k) → β) :
    Nat.card (Set.range f) ≤ k ^ n := by
  classical
  have : Fintype (Set.range f) := (Set.finite_range f).fintype
  calc
    Nat.card (Set.range f) = Fintype.card (Set.range f) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Fin n → Fin k) := Fintype.card_range_le f
    _ = k ^ n := alphabet_card k n

/-- The log of a factored block count is at most the full-alphabet ceiling `n log k`. -/
theorem factor_log_le {β : Type*} (k n : ℕ) (hk : 0 < k) (f : (Fin n → Fin k) → β) :
    Real.log (Nat.card (Set.range f) : ℝ) ≤ (n : ℝ) * Real.log (k : ℝ) := by
  have hle : Nat.card (Set.range f) ≤ k ^ n := factor_blocks_le k n f
  have hceil : Real.log ((k ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (k : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rcases Nat.eq_zero_or_pos (Nat.card (Set.range f)) with h0 | hp
  · rw [h0, Nat.cast_zero, Real.log_zero]
    have hone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hone
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
    positivity
  · have hpos : (0 : ℝ) < (Nat.card (Set.range f) : ℝ) := by exact_mod_cast hp
    have hcast : (Nat.card (Set.range f) : ℝ) ≤ ((k ^ n : ℕ) : ℝ) := by exact_mod_cast hle
    calc
      Real.log (Nat.card (Set.range f) : ℝ)
          ≤ Real.log ((k ^ n : ℕ) : ℝ) := Real.log_le_log hpos hcast
      _ = (n : ℝ) * Real.log (k : ℝ) := hceil

/-! ## Goodhart: a coordinate projection -/

/-- Proxy: the kept coordinate. -/
def kept (p : ℕ × ℕ) : ℕ := p.1

/-- Target: the sum of the kept coordinate and the dropped coordinate. -/
def both (p : ℕ × ℕ) : ℕ := p.1 + p.2

/-- A strict gain in the kept coordinate that is strictly smaller than the loss in
the dropped coordinate lowers the sum. -/
theorem dropped_coordinate_overcompensates (x y x' y' : ℕ)
    (hdrop : y' ≤ y) (hgain : x' - x < y - y') (hup : x < x') :
    x' + y' < x + y := by
  omega

/-- **Goodhart for a projection.** Under `dropped_coordinate_overcompensates`,
replacing `(x, y)` by `(x', y')` strictly raises the proxy and strictly lowers
the target. -/
theorem projection_goodhart (x y x' y' : ℕ)
    (hdrop : y' ≤ y) (hgain : x' - x < y - y') (hup : x < x') :
    kept (x, y) < kept (x', y') ∧ both (x', y') < both (x, y) := by
  constructor
  · simpa [kept] using hup
  · simpa [both] using dropped_coordinate_overcompensates x y x' y' hdrop hgain hup

/-- A target that is a nondecreasing function of its proxy admits no Goodhart step. -/
theorem monotone_proxy_blocks_goodhart {X : Type*}
    (proxy target : X → ℕ)
    (hmono : ∀ s s', proxy s ≤ proxy s' → target s ≤ target s')
    {s s' : X} (hup : proxy s < proxy s') :
    target s ≤ target s' :=
  hmono s s' (le_of_lt hup)

/-- Three feasible points in the plane. `proxyBest` maximises the kept coordinate.
`hidden` has a strictly higher sum. -/
inductive Feasible where
  | hidden
  | proxyBest
  | mid
  deriving DecidableEq

/-- Embedding of the feasible set. The proxy is `kept` of this pair. -/
def embed : Feasible → ℕ × ℕ
  | .hidden => (0, 5)
  | .proxyBest => (3, 0)
  | .mid => (1, 1)

/-- The numbers of the feasible step meet the overcompensation condition. -/
theorem feasible_overcompensates :
    kept (embed Feasible.hidden) < kept (embed Feasible.proxyBest) ∧
      both (embed Feasible.proxyBest) < both (embed Feasible.hidden) := by
  decide

/-- The same step is the general projection lemma at `(0, 5)` and `(3, 0)`. -/
theorem feasible_step_is_projection :
    kept (0, 5) < kept (3, 0) ∧ both (3, 0) < both (0, 5) :=
  projection_goodhart 0 5 3 0 (by decide) (by decide) (by decide)

theorem feasible_proxy_maximiser (p : Feasible) :
    kept (embed p) ≤ kept (embed Feasible.proxyBest) := by
  cases p <;> decide

/-- Optimising the proxy on this feasible set strictly lowers the target. -/
theorem feasible_maximiser_misses_target :
    (∀ p : Feasible, kept (embed p) ≤ kept (embed Feasible.proxyBest)) ∧
      both (embed Feasible.proxyBest) < both (embed Feasible.hidden) :=
  ⟨feasible_proxy_maximiser, feasible_overcompensates.2⟩

/-! ## Premise -/

/-- Epistemic status. `conjecture` records a premise. It is not a proof. -/
inductive ClaimStatus where
  | proved
  | conjecture
  deriving DecidableEq

/-- Author's thesis: clocked linear algebra on a faithful finite readout
does not reach the complexity a biological system maintains of itself, and an
interpretable mechanism that is not self-maintaining at the molecular level
does not get near that complexity. Premise. -/
def biologicalReach : ClaimStatus := .conjecture

theorem biologicalReach_is_conjecture :
    biologicalReach = ClaimStatus.conjecture := rfl

/-! ## Axiom audit -/

#print axioms FaithfulReadout.readout_iterate
#print axioms FaithfulReadout.behaviour_of_readout
#print axioms FaithfulReadout.faithful_futures
#print axioms FaithfulReadout.behaviours_card_le
#print axioms FaithfulReadout.futures_card_le
#print axioms bound_sharp
#print axioms alphabet_card
#print axioms entropy_rate
#print axioms factor_blocks_le
#print axioms factor_log_le
#print axioms dropped_coordinate_overcompensates
#print axioms projection_goodhart
#print axioms monotone_proxy_blocks_goodhart
#print axioms feasible_overcompensates
#print axioms feasible_step_is_projection
#print axioms feasible_proxy_maximiser
#print axioms feasible_maximiser_misses_target
#print axioms biologicalReach_is_conjecture

end Unification.Alignment.Readout
