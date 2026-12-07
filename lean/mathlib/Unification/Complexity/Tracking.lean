/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.Complexity.Source
import Unification.Metatime
import Unification.TimeFromReversibleWhole
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic

/-!
# Solving versus Tracking: Conjugate Evolution and One-Registration Readout

Ontological frame (author's thesis): although a finite polynomial procedure
cannot solve an infinite-dimensional problem source, one can construct a system of
isomorphic complexity that evolves conjugate to the source—it does not search for a
solution, it evolves isomorphically to the system it tracks, and reading out an answer
is a single registration at a cut.

## Main results

1. **Conjugate tracking (`ConjugateTracker`, `ConjugateTracker.future_eq`,
   `ConjugateTracker.realizedFutures_eq`, `ConjugateTracker.reproduces`).**
   A conjugate tracker carries a bijection `iso : X ≃ Y` commuting with the dynamics
   (`iso ∘ T = U ∘ iso`) and matching the cut readout. Conjugacy transports every
   iterate and reproduces every future of the source directly, with zero search.
   Conjugacy is an equivalence relation (`refl`, `symm`, `trans`) and preserves
   reversibility (`ofReversible`).
2. **Dimensional matching / size lower bound (`injectiveTracker_card_le`,
   `conjugateTracker_card_eq`, `injectiveTracker_mk_le`, `conjugateTracker_mk_eq`,
   `injectiveTracker_infinite_of_infinite`, `conjugateTracker_no_finite_tracker_of_infinite_futures`,
   `injectiveTracker_box_dim_le`).**
   Any injective tracker must have `|X| ≤ |Y|` (and cardinal `mk X ≤ mk Y`); an
   infinite source forces an infinite tracker; on `Box d B` with `B ≥ 1`, injective
   tracking forces `d_X ≤ d_Y`.
3. **Loss under non-injective factor tracking (`FactorTracker.merges_fiber`,
   `FactorTracker.noninjective_loses_distinction`, `FactorTracker.missed_futures_card_ge`,
   `FactorTracker.missed_futures_infinite`, `FactorTracker.faithful_source_missed_card_ge`).**
   A tracker that is only a factor map collapses distinct source states on its fibers.
   When `Y` is finite, at least `|realizedFutures S| - |Y|` futures of `S` are missed
   (and infinitely many when `S` has infinitely many futures).
4. **One registration at the readout cut (`singleReadoutClock`,
   `singleReadoutClock_count_before`, `singleReadoutClock_count_at_or_after`,
   `singleReadoutClock_writes_card_one`, `singleReadoutClock_silent_evolution`,
   `tracker_one_registration_vs_box_search`).**
   Linked directly to `Metatime.RegisteredClock` and `Metatime.SilentChange`: a
   continuous tracking trajectory evolves with zero completed registrations on `[0, T)`
   and commits exactly `1` registration at readout time `T`, contrasted with `(B + 1) ^ d`
   registrations for clocked exhaustive box search.
-/

namespace Unification.Complexity.Tracking

open Unification.Metatime (ForwardWhole RegisteredClock SilentChange
  positive_measure_of_displacement)
open Unification.TimeFromReversibleWhole (ReversibleWhole)
open Unification.Complexity.Source (ProblemSource Box box_card_eq boxSearchCost
  finite_source_futures_finite finite_source_futures_ncard_le)

/-! ### 1. Conjugate Tracking (Isomorphic Evolution) -/

/-- A conjugate tracker for a problem source `S : ProblemSource X O`: a dynamical whole
on `Y` connected to `S` by a bijection `iso : X ≃ Y` commuting with the dynamics and
preserving the cut readout. -/
structure ConjugateTracker {X O : Type*} (S : ProblemSource X O) (Y : Type*) where
  /-- Tracker's own dynamics. -/
  whole : ForwardWhole Y
  /-- Bijection witnessing isomorphic state-space structure. -/
  iso : X ≃ Y
  /-- Conjugacy: evolving in `S` and transporting equals evolving in the tracker. -/
  commutes : ∀ x : X, iso (S.whole.T x) = whole.T (iso x)
  /-- Cut readout on the tracker. -/
  readout : Y → O
  /-- Readout agrees with the source's cut through the conjugacy. -/
  readout_eq : ∀ x : X, readout (iso x) = S.cut x

namespace ConjugateTracker

variable {X Y Z O : Type*}

/-- View a conjugate tracker as a `ProblemSource` on `Y`. -/
def toSource {S : ProblemSource X O} (tr : ConjugateTracker S Y) : ProblemSource Y O :=
  ⟨tr.whole, tr.readout⟩

/-- Identity self-tracking: every source is conjugate to itself. -/
def refl (S : ProblemSource X O) : ConjugateTracker S X where
  whole := S.whole
  iso := Equiv.refl X
  commutes _ := rfl
  readout := S.cut
  readout_eq _ := rfl

/-- Symmetry of conjugacy: if `Y` tracks `S`, then `S` tracks `Y`. -/
def symm {S : ProblemSource X O} (tr : ConjugateTracker S Y) :
    ConjugateTracker tr.toSource X where
  whole := S.whole
  iso := tr.iso.symm
  commutes y := by
    have h := tr.commutes (tr.iso.symm y)
    rw [Equiv.apply_symm_apply] at h
    exact (Equiv.symm_apply_eq tr.iso).mpr h.symm
  readout := S.cut
  readout_eq y := by
    have h := tr.readout_eq (tr.iso.symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of conjugacy: a tracker of a tracker is a tracker of the source. -/
def trans {S : ProblemSource X O} (tr₁ : ConjugateTracker S Y)
    (tr₂ : ConjugateTracker tr₁.toSource Z) : ConjugateTracker S Z where
  whole := tr₂.whole
  iso := tr₁.iso.trans tr₂.iso
  commutes x := by
    change tr₂.iso (tr₁.iso (S.whole.T x)) = tr₂.whole.T (tr₂.iso (tr₁.iso x))
    rw [tr₁.commutes x]
    exact tr₂.commutes (tr₁.iso x)
  readout := tr₂.readout
  readout_eq x := by
    change tr₂.readout (tr₂.iso (tr₁.iso x)) = S.cut x
    exact (tr₂.readout_eq (tr₁.iso x)).trans (tr₁.readout_eq x)

/-- Conjugacy transports every forward iterate: `iso (T^[t] x) = U^[t] (iso x)`. -/
theorem iterate_commutes {S : ProblemSource X O} (tr : ConjugateTracker S Y) (t : ℕ) (x : X) :
    tr.iso (S.whole.T^[t] x) = tr.whole.T^[t] (tr.iso x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tr.commutes, ih]

/-- **Zero-search transport:** reading out the tracker along its own autonomous evolution
from `iso x` recovers `S`'s cut at every step `t`, with no search. -/
theorem direct_evolution_readout {S : ProblemSource X O} (tr : ConjugateTracker S Y)
    (t : ℕ) (x : X) :
    tr.readout (tr.whole.T^[t] (tr.iso x)) = S.cut (S.whole.T^[t] x) := by
  rw [← tr.iterate_commutes t x, tr.readout_eq]

/-- A conjugate tracker reproduces the exact future of every source state `x`. -/
theorem future_eq {S : ProblemSource X O} (tr : ConjugateTracker S Y) (x : X) :
    tr.toSource.future (tr.iso x) = S.future x := by
  funext t
  exact tr.direct_evolution_readout t x

/-- A conjugate tracker reproduces the exact horizon-`t` cut history of every source state. -/
theorem cutHistory_eq {S : ProblemSource X O} (tr : ConjugateTracker S Y) (t : ℕ) (x : X) :
    tr.toSource.cutHistory t (tr.iso x) = S.cutHistory t x := by
  funext i
  exact tr.direct_evolution_readout i.val x

/-- The family of realized cut-futures of a conjugate tracker equals that of the source. -/
theorem realizedFutures_eq {S : ProblemSource X O} (tr : ConjugateTracker S Y) :
    tr.toSource.realizedFutures = S.realizedFutures := by
  ext f
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨tr.iso.symm y, ?_⟩
    have h := tr.future_eq (tr.iso.symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨x, rfl⟩
    exact ⟨tr.iso x, tr.future_eq x⟩

/-- The family of realized horizon-`t` cut histories of a conjugate tracker equals that
of the source. -/
theorem realizedCutHistories_eq {S : ProblemSource X O} (tr : ConjugateTracker S Y) (t : ℕ) :
    tr.toSource.realizedCutHistories t = S.realizedCutHistories t := by
  ext h
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨tr.iso.symm y, ?_⟩
    have hc := tr.cutHistory_eq t (tr.iso.symm y)
    rw [Equiv.apply_symm_apply] at hc
    exact hc.symm
  · rintro ⟨x, rfl⟩
    exact ⟨tr.iso x, tr.cutHistory_eq t x⟩

/-- Every conjugate tracker reproduces its source. -/
theorem reproduces {S : ProblemSource X O} (tr : ConjugateTracker S Y) :
    ProblemSource.Reproduces tr.toSource S := by
  rw [ProblemSource.Reproduces, tr.realizedFutures_eq]

/-- A conjugate tracker of a `ReversibleWhole` inherits a `ReversibleWhole` structure on `Y`. -/
def inducedReversible {W : ReversibleWhole X} {cut : X → O}
    (tr : ConjugateTracker (ProblemSource.ofReversible W cut) Y) : ReversibleWhole Y where
  T := (tr.iso.symm.trans W.T).trans tr.iso

theorem inducedReversible_toForwardWhole_eq {W : ReversibleWhole X} {cut : X → O}
    (tr : ConjugateTracker (ProblemSource.ofReversible W cut) Y) :
    (tr.inducedReversible).toForwardWhole = tr.whole := by
  unfold inducedReversible ReversibleWhole.toForwardWhole
  cases h : tr.whole with
  | mk U =>
    congr 1
    funext y
    change tr.iso (W.T (tr.iso.symm y)) = U y
    have hc := tr.commutes (tr.iso.symm y)
    rw [h] at hc
    simpa [ProblemSource.ofReversible, ReversibleWhole.toForwardWhole] using hc

end ConjugateTracker

/-! ### 2. Injective Trackers and Dimensional / Size Lower Bounds -/

/-- An injective tracker (dynamical embedding): embeds the source state space `X`
injectively into a tracker state space `Y`, commuting with dynamics and readout. -/
structure InjectiveTracker {X O : Type*} (S : ProblemSource X O) (Y : Type*) where
  whole : ForwardWhole Y
  embed : X → Y
  injective : Function.Injective embed
  commutes : ∀ x : X, embed (S.whole.T x) = whole.T (embed x)
  readout : Y → O
  readout_eq : ∀ x : X, readout (embed x) = S.cut x

/-- Every conjugate tracker is in particular an injective tracker. -/
def ConjugateTracker.toInjective {X Y O : Type*} {S : ProblemSource X O}
    (tr : ConjugateTracker S Y) : InjectiveTracker S Y where
  whole := tr.whole
  embed := tr.iso
  injective := tr.iso.injective
  commutes := tr.commutes
  readout := tr.readout
  readout_eq := tr.readout_eq

/-- View an injective tracker as a `ProblemSource`. -/
def InjectiveTracker.toSource {X Y O : Type*} {S : ProblemSource X O}
    (tr : InjectiveTracker S Y) : ProblemSource Y O :=
  ⟨tr.whole, tr.readout⟩

theorem InjectiveTracker.iterate_commutes {X Y O : Type*} {S : ProblemSource X O}
    (tr : InjectiveTracker S Y) (t : ℕ) (x : X) :
    tr.embed (S.whole.T^[t] x) = tr.whole.T^[t] (tr.embed x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tr.commutes, ih]

theorem InjectiveTracker.future_eq {X Y O : Type*} {S : ProblemSource X O}
    (tr : InjectiveTracker S Y) (x : X) :
    tr.toSource.future (tr.embed x) = S.future x := by
  funext t
  show tr.readout (tr.whole.T^[t] (tr.embed x)) = S.cut (S.whole.T^[t] x)
  rw [← tr.iterate_commutes t x, tr.readout_eq]

theorem InjectiveTracker.reproduces {X Y O : Type*} {S : ProblemSource X O}
    (tr : InjectiveTracker S Y) :
    ProblemSource.Reproduces tr.toSource S := by
  rintro _ ⟨x, rfl⟩
  exact ⟨tr.embed x, tr.future_eq x⟩

/-- **Finite size lower bound:** an injective tracker must have at least as many states
as the source (`|X| ≤ |Y|`). -/
theorem injectiveTracker_card_le {X Y O : Type*} [Fintype X] [Fintype Y]
    {S : ProblemSource X O} (tr : InjectiveTracker S Y) :
    Fintype.card X ≤ Fintype.card Y :=
  Fintype.card_le_of_injective tr.embed tr.injective

/-- A finite conjugate tracker has exact cardinality equal to the source (`|X| = |Y|`). -/
theorem conjugateTracker_card_eq {X Y O : Type*} [Fintype X] [Fintype Y]
    {S : ProblemSource X O} (tr : ConjugateTracker S Y) :
    Fintype.card X = Fintype.card Y :=
  Fintype.card_congr tr.iso

/-- **Cardinal lower bound:** for arbitrary (possibly infinite) state spaces in the same
universe, an injective tracker requires `Cardinal.mk X ≤ Cardinal.mk Y`. -/
theorem injectiveTracker_mk_le {X Y : Type u} {O : Type*} {S : ProblemSource X O}
    (tr : InjectiveTracker S Y) :
    Cardinal.mk X ≤ Cardinal.mk Y :=
  Cardinal.mk_le_of_injective tr.injective

/-- For arbitrary state spaces in the same universe, a conjugate tracker has equal
cardinality to the source. -/
theorem conjugateTracker_mk_eq {X Y : Type u} {O : Type*} {S : ProblemSource X O}
    (tr : ConjugateTracker S Y) :
    Cardinal.mk X = Cardinal.mk Y :=
  Cardinal.mk_congr tr.iso

/-- **Infinite source forces infinite tracker:** an injective tracker of an infinite-state
source must itself have an infinite state space. -/
theorem injectiveTracker_infinite_of_infinite {X Y O : Type*} [Infinite X]
    {S : ProblemSource X O} (tr : InjectiveTracker S Y) :
    Infinite Y :=
  Infinite.of_injective tr.embed tr.injective

/-- A conjugate tracker of an infinite-state source must itself be infinite. -/
theorem conjugateTracker_infinite_of_infinite {X Y O : Type*} [Infinite X]
    {S : ProblemSource X O} (tr : ConjugateTracker S Y) :
    Infinite Y :=
  injectiveTracker_infinite_of_infinite tr.toInjective

/-- No finite-state system can be conjugate to a source with infinitely many futures. -/
theorem conjugateTracker_no_finite_tracker_of_infinite_futures {X Y O : Type*} [Fintype Y]
    {S : ProblemSource X O} (hInf : S.realizedFutures.Infinite) :
    ¬ Nonempty (ConjugateTracker S Y) := by
  rintro ⟨tr⟩
  have hFin : tr.toSource.realizedFutures.Finite := finite_source_futures_finite tr.toSource
  rw [tr.realizedFutures_eq] at hFin
  exact hInf hFin

/-- **Box-dimension lower bound:** injectively tracking a `dX`-dimensional box source
inside a `dY`-dimensional box of the same nontrivial base `B ≥ 1` requires `dX ≤ dY`. -/
theorem injectiveTracker_box_dim_le {O : Type*} {dX dY B : ℕ} (hB : 1 ≤ B)
    {S : ProblemSource (Box dX B) O} (tr : InjectiveTracker S (Box dY B)) :
    dX ≤ dY := by
  have hcard := injectiveTracker_card_le tr
  rw [box_card_eq, box_card_eq] at hcard
  by_contra hlt
  push Not at hlt
  have hstrict : (B + 1) ^ dY < (B + 1) ^ dX := Nat.pow_lt_pow_right (by omega) hlt
  omega

/-! ### 3. Factor (Non-Injective) Trackers Lose Futures -/

/-- A factor tracker: a semiconjugacy `proj : X → Y` (not required to be injective)
commuting with the dynamics (`proj ∘ T = U ∘ proj`). -/
structure FactorTracker {X O : Type*} (S : ProblemSource X O) (Y : Type*) where
  whole : ForwardWhole Y
  proj : X → Y
  commutes : ∀ x : X, proj (S.whole.T x) = whole.T (proj x)
  readout : Y → O

namespace FactorTracker

variable {X Y O : Type*}

/-- View a factor tracker as a `ProblemSource`. -/
def toSource {S : ProblemSource X O} (tr : FactorTracker S Y) : ProblemSource Y O :=
  ⟨tr.whole, tr.readout⟩

/-- Semiconjugacy commutes with every forward iterate. -/
theorem iterate_commutes {S : ProblemSource X O} (tr : FactorTracker S Y) (t : ℕ) (x : X) :
    tr.proj (S.whole.T^[t] x) = tr.whole.T^[t] (tr.proj x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tr.commutes, ih]

/-- Two source states on the same fiber of `proj` produce identical futures in the tracker. -/
theorem merges_fiber {S : ProblemSource X O} (tr : FactorTracker S Y) {x₁ x₂ : X}
    (h : tr.proj x₁ = tr.proj x₂) :
    tr.toSource.future (tr.proj x₁) = tr.toSource.future (tr.proj x₂) := by
  rw [h]

/-- Whenever a factor merges two source states with distinct futures, it fails to track at
least one of them faithfully. -/
theorem loses_distinction_on_fiber {S : ProblemSource X O} (tr : FactorTracker S Y)
    {x₁ x₂ : X} (hFiber : tr.proj x₁ = tr.proj x₂) (hDiff : S.future x₁ ≠ S.future x₂) :
    tr.toSource.future (tr.proj x₁) ≠ S.future x₁ ∨
      tr.toSource.future (tr.proj x₂) ≠ S.future x₂ := by
  by_contra hBoth
  push Not at hBoth
  apply hDiff
  rw [← hBoth.1, ← hBoth.2, hFiber]

/-- On any observable source (`S.future` injective), every non-injective factor tracker
fails to track at least one state's future. -/
theorem noninjective_loses_distinction {S : ProblemSource X O} (tr : FactorTracker S Y)
    (hObs : Function.Injective S.future) (hNotInj : ¬ Function.Injective tr.proj) :
    ∃ x : X, tr.toSource.future (tr.proj x) ≠ S.future x := by
  have hPair : ∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ tr.proj x₁ = tr.proj x₂ := by
    by_contra h
    push Not at h
    apply hNotInj
    intro a b hab
    by_contra hne
    exact h a b hne hab
  obtain ⟨x₁, x₂, hne, hFiber⟩ := hPair
  have hDiff : S.future x₁ ≠ S.future x₂ := fun heq => hne (hObs heq)
  rcases tr.loses_distinction_on_fiber hFiber hDiff with h1 | h2
  · exact ⟨x₁, h1⟩
  · exact ⟨x₂, h2⟩

/-- A finite factor tracker realizes at most `|Y|` futures. -/
theorem futures_ncard_le [Fintype Y] {S : ProblemSource X O} (tr : FactorTracker S Y) :
    tr.toSource.realizedFutures.ncard ≤ Fintype.card Y :=
  finite_source_futures_ncard_le tr.toSource

/-- **Quantitative cardinality bound on lost futures:** for any finite factor `Y` and any
source `S` with finitely many realized futures, the set of source futures absent from the
tracker has cardinality at least `|realizedFutures S| - |Y|`. -/
theorem missed_futures_card_ge [Fintype Y] {S : ProblemSource X O}
    (tr : FactorTracker S Y) (hFin : S.realizedFutures.Finite) :
    S.realizedFutures.ncard - Fintype.card Y ≤
      (S.realizedFutures \ tr.toSource.realizedFutures).ncard := by
  have hSub : S.realizedFutures ⊆
      (S.realizedFutures \ tr.toSource.realizedFutures) ∪ tr.toSource.realizedFutures := by
    intro f hf
    by_cases hmem : f ∈ tr.toSource.realizedFutures
    · exact Or.inr hmem
    · exact Or.inl ⟨hf, hmem⟩
  have hFinDiff : (S.realizedFutures \ tr.toSource.realizedFutures).Finite :=
    hFin.sdiff
  have hFinTr : tr.toSource.realizedFutures.Finite :=
    finite_source_futures_finite tr.toSource
  have h1 : S.realizedFutures.ncard ≤
      ((S.realizedFutures \ tr.toSource.realizedFutures) ∪
        tr.toSource.realizedFutures).ncard :=
    Set.ncard_le_ncard hSub (hFinDiff.union hFinTr)
  have h2 : ((S.realizedFutures \ tr.toSource.realizedFutures) ∪
        tr.toSource.realizedFutures).ncard ≤
      (S.realizedFutures \ tr.toSource.realizedFutures).ncard +
        tr.toSource.realizedFutures.ncard :=
    Set.ncard_union_le _ _
  have h3 := tr.futures_ncard_le
  omega

/-- On a finite observable source (`S.future` injective), a finite factor tracker `Y` misses
at least `|X| - |Y|` realized futures of `S`. -/
theorem faithful_source_missed_card_ge [Fintype X] [Fintype Y] {S : ProblemSource X O}
    (tr : FactorTracker S Y) (hObs : Function.Injective S.future) :
    Fintype.card X - Fintype.card Y ≤
      (S.realizedFutures \ tr.toSource.realizedFutures).ncard := by
  have hCard : S.realizedFutures.ncard = Fintype.card X := by
    rw [ProblemSource.realizedFutures, ← Set.image_univ,
      Set.ncard_image_of_injective _ hObs, Set.ncard_univ, Nat.card_eq_fintype_card]
  have h := tr.missed_futures_card_ge (Set.finite_range S.future)
  rwa [hCard] at h

/-- Any finite factor tracker of an infinite-futures source misses infinitely many futures. -/
theorem missed_futures_infinite [Fintype Y] {S : ProblemSource X O}
    (tr : FactorTracker S Y) (hInf : S.realizedFutures.Infinite) :
    (S.realizedFutures \ tr.toSource.realizedFutures).Infinite :=
  hInf.diff (finite_source_futures_finite tr.toSource)

end FactorTracker

/-! ### 4. Reading Out an Answer Is One Registration at a Cut (`Metatime.RegisteredClock`) -/

/-- Helper: clamping a real number to `[0, 1]` is `1`-Lipschitz and monotone. -/
private theorem clamp01_sub_le {a b : ℝ} (hab : a ≤ b) :
    max 0 (min 1 b) - max 0 (min 1 a) ≤ b - a := by
  rcases le_total b 0 with hb0 | hb0
  · have ha0 : a ≤ 0 := hab.trans hb0
    rw [min_eq_right (hb0.trans zero_le_one), max_eq_left hb0,
        min_eq_right (ha0.trans zero_le_one), max_eq_left ha0]
    linarith
  · rcases le_total 1 a with ha1 | ha1
    · have hb1 : 1 ≤ b := ha1.trans hab
      rw [min_eq_left hb1, max_eq_right zero_le_one,
          min_eq_left ha1, max_eq_right zero_le_one]
      linarith
    · rcases le_total a 0 with ha0 | ha0
      · rcases le_total b 1 with hb1 | hb1
        · rw [min_eq_right hb1, max_eq_right hb0,
              min_eq_right (ha0.trans zero_le_one), max_eq_left ha0]
          linarith
        · rw [min_eq_left hb1, max_eq_right zero_le_one,
              min_eq_right (ha0.trans zero_le_one), max_eq_left ha0]
          linarith
      · rcases le_total b 1 with hb1 | hb1
        · rw [min_eq_right hb1, max_eq_right hb0,
              min_eq_right ha1, max_eq_right ha0]
        · rw [min_eq_left hb1, max_eq_right zero_le_one,
              min_eq_right ha1, max_eq_right ha0]
          linarith

/-- A `Metatime.RegisteredClock` that commits zero registrations during the tracking
evolution `t < T` and completes exactly one registration at readout time `T`, ramping
within the finite-bandwidth window `[T - δ, T]` at service rate `1 / δ`. -/
noncomputable def singleReadoutClock (T δ : ℝ) (hδ : 0 < δ) : RegisteredClock where
  work t := max 0 (min 1 ((t - (T - δ)) / δ))
  work_nonneg _ := le_max_left 0 _
  work_mono s t hst := by
    apply max_le_max_left 0
    apply min_le_min_left 1
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  ownTime := id
  time_mono := monotone_id
  channel := ⟨1 / δ, by positivity⟩
  rate_bound s t hst := by
    have hdiv : (s - (T - δ)) / δ ≤ (t - (T - δ)) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    have hcl := clamp01_sub_le hdiv
    have hdiff : (t - (T - δ)) / δ - (s - (T - δ)) / δ = (1 / δ) * (t - s) := by
      field_simp [hδ.ne']
      ring
    simpa [hdiff] using hcl

/-- Before readout time `T`, the tracker's registered clock has `0` completed writes. -/
theorem singleReadoutClock_count_before (T δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : t < T) :
    (singleReadoutClock T δ hδ).count t = 0 := by
  unfold RegisteredClock.count singleReadoutClock
  dsimp only
  apply Nat.floor_eq_zero.mpr
  apply max_lt zero_lt_one
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [div_lt_one hδ]
  linarith

/-- At or after readout time `T`, the tracker's registered clock holds exactly `1` write. -/
theorem singleReadoutClock_count_at_or_after (T δ : ℝ) (hδ : 0 < δ) {t : ℝ} (ht : T ≤ t) :
    (singleReadoutClock T δ hδ).count t = 1 := by
  unfold RegisteredClock.count singleReadoutClock
  dsimp only
  have hge : 1 ≤ (t - (T - δ)) / δ := by
    rw [one_le_div hδ]
    linarith
  rw [min_eq_left hge, max_eq_right zero_le_one]
  exact Nat.floor_one

/-- **One registration at the readout cut:** over `(0, T]`, reading out the tracker commits
exactly `1` registration (`(writes 0 T).card = 1`). -/
theorem singleReadoutClock_writes_card_one {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ((singleReadoutClock T δ hδ).writes 0 T).card = 1 := by
  unfold RegisteredClock.writes
  rw [singleReadoutClock_count_before T δ hδ hT,
      singleReadoutClock_count_at_or_after T δ hδ le_rfl]
  simp

/-- **Silent evolution before readout:** any continuous, non-constant tracking trajectory
evolving on `[0, T']` before readout time `T` (`0 < T' < T`) exhibits genuine
`Metatime.SilentChange` against `singleReadoutClock` (zero registrations during tracking). -/
theorem singleReadoutClock_silent_evolution {Y : Type*} [MetricSpace Y]
    {T T' δ : ℝ} (hT' : 0 < T') (hBefore : T' < T) (hδ : 0 < δ)
    {y : ℝ → Y} (hy : ContinuousWithinAt y (Set.Icc 0 T') T') (hne : y 0 ≠ y T') :
    SilentChange y (singleReadoutClock T δ hδ) := by
  refine ⟨0, T', hT', positive_measure_of_displacement hT' hy hne, ?_, dist_pos.mpr hne⟩
  rw [singleReadoutClock_count_before T δ hδ (hT'.trans hBefore),
      singleReadoutClock_count_before T δ hδ hBefore]

/-- Helper: clamping a real number to `[0, N]` is `1`-Lipschitz. -/
private theorem clamp0N_sub_le {N a b : ℝ} (hN : 0 ≤ N) (hab : a ≤ b) :
    max 0 (min N b) - max 0 (min N a) ≤ b - a := by
  rcases le_total b 0 with hb0 | hb0
  · have ha0 : a ≤ 0 := hab.trans hb0
    rw [min_eq_right (hb0.trans hN), max_eq_left hb0,
        min_eq_right (ha0.trans hN), max_eq_left ha0]
    linarith
  · rcases le_total N a with haN | haN
    · have hbN : N ≤ b := haN.trans hab
      rw [min_eq_left hbN, max_eq_right hN,
          min_eq_left haN, max_eq_right hN]
      linarith
    · rcases le_total a 0 with ha0 | ha0
      · rcases le_total b N with hbN | hbN
        · rw [min_eq_right hbN, max_eq_right hb0,
              min_eq_right (ha0.trans hN), max_eq_left ha0]
          linarith
        · rw [min_eq_left hbN, max_eq_right hN,
              min_eq_right (ha0.trans hN), max_eq_left ha0]
          linarith
      · rcases le_total b N with hbN | hbN
        · rw [min_eq_right hbN, max_eq_right hb0,
              min_eq_right haN, max_eq_right ha0]
        · rw [min_eq_left hbN, max_eq_right hN,
              min_eq_right haN, max_eq_right ha0]
          linarith

/-- A clocked procedure that commits `N` discrete registrations linearly across `(0, T]`. -/
noncomputable def clockedSearchClock (N : ℕ) (T : ℝ) (hN : 1 ≤ N) (hT : 0 < T) :
    RegisteredClock where
  work t := max 0 (min (N : ℝ) ((N : ℝ) / T * t))
  work_nonneg _ := le_max_left 0 _
  work_mono s t hst := by
    apply max_le_max_left 0
    apply min_le_min_left (N : ℝ)
    have hrate : 0 ≤ (N : ℝ) / T := by positivity
    exact mul_le_mul_of_nonneg_left hst hrate
  ownTime := id
  time_mono := monotone_id
  channel := ⟨(N : ℝ) / T, by
    have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hNp hT⟩
  rate_bound s t hst := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hrate : 0 ≤ (N : ℝ) / T := div_nonneg hN0 hT.le
    have hab : (N : ℝ) / T * s ≤ (N : ℝ) / T * t := mul_le_mul_of_nonneg_left hst hrate
    have hcl := clamp0N_sub_le hN0 hab
    simpa [mul_sub] using hcl

/-- A clocked search committing `N` registrations over `(0, T]` records exactly `N` writes. -/
theorem clockedSearchClock_writes_card (N : ℕ) {T : ℝ} (hN : 1 ≤ N) (hT : 0 < T) :
    ((clockedSearchClock N T hN hT).writes 0 T).card = N := by
  unfold RegisteredClock.writes RegisteredClock.count clockedSearchClock
  dsimp only
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h0 : max 0 (min (N : ℝ) ((N : ℝ) / T * 0)) = 0 := by
    rw [mul_zero, min_eq_right hN0, max_self]
  have hT_eq : max 0 (min (N : ℝ) ((N : ℝ) / T * T)) = (N : ℝ) := by
    rw [div_mul_cancel₀ _ hT.ne', min_self, max_eq_right hN0]
  rw [h0, hT_eq, Nat.floor_zero, Nat.floor_natCast]
  simp

/-- **Tracking vs. exhaustive box search registration gap:** over `(0, T]`, a conjugate
tracker commits `1` registration at readout while clocked exhaustive search over `Box d B`
commits `(B + 1) ^ d` registrations (strictly greater for every `d ≥ 1`, `B ≥ 1`). -/
theorem tracker_one_registration_vs_box_search (d B : ℕ) {T δ : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) :
    have hpos : 1 ≤ boxSearchCost d B := Nat.one_le_pow d (B + 1) (Nat.succ_pos B)
    ((singleReadoutClock T δ hδ).writes 0 T).card = 1 ∧
    ((clockedSearchClock (boxSearchCost d B) T hpos hT).writes 0 T).card = (B + 1) ^ d ∧
    (1 ≤ d → 1 ≤ B →
      ((singleReadoutClock T δ hδ).writes 0 T).card <
        ((clockedSearchClock (boxSearchCost d B) T hpos hT).writes 0 T).card) := by
  have hpos : 1 ≤ boxSearchCost d B := Nat.one_le_pow d (B + 1) (Nat.succ_pos B)
  refine ⟨singleReadoutClock_writes_card_one hT hδ,
    clockedSearchClock_writes_card (boxSearchCost d B) hpos hT, fun hd hB => ?_⟩
  rw [singleReadoutClock_writes_card_one hT hδ,
      clockedSearchClock_writes_card (boxSearchCost d B) hpos hT]
  unfold boxSearchCost
  have hbase : 2 ≤ B + 1 := by omega
  calc
    1 < 2 := by decide
    _ = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    _ ≤ (B + 1) ^ d := Nat.pow_le_pow_left hbase d

end Unification.Complexity.Tracking

#print axioms Unification.Complexity.Tracking.ConjugateTracker.iterate_commutes
#print axioms Unification.Complexity.Tracking.ConjugateTracker.direct_evolution_readout
#print axioms Unification.Complexity.Tracking.ConjugateTracker.future_eq
#print axioms Unification.Complexity.Tracking.ConjugateTracker.cutHistory_eq
#print axioms Unification.Complexity.Tracking.ConjugateTracker.realizedFutures_eq
#print axioms Unification.Complexity.Tracking.ConjugateTracker.realizedCutHistories_eq
#print axioms Unification.Complexity.Tracking.ConjugateTracker.reproduces
#print axioms Unification.Complexity.Tracking.ConjugateTracker.inducedReversible_toForwardWhole_eq
#print axioms Unification.Complexity.Tracking.InjectiveTracker.iterate_commutes
#print axioms Unification.Complexity.Tracking.InjectiveTracker.future_eq
#print axioms Unification.Complexity.Tracking.InjectiveTracker.reproduces
#print axioms Unification.Complexity.Tracking.injectiveTracker_card_le
#print axioms Unification.Complexity.Tracking.conjugateTracker_card_eq
#print axioms Unification.Complexity.Tracking.injectiveTracker_mk_le
#print axioms Unification.Complexity.Tracking.conjugateTracker_mk_eq
#print axioms Unification.Complexity.Tracking.injectiveTracker_infinite_of_infinite
#print axioms Unification.Complexity.Tracking.conjugateTracker_infinite_of_infinite
#print axioms Unification.Complexity.Tracking.conjugateTracker_no_finite_tracker_of_infinite_futures
#print axioms Unification.Complexity.Tracking.injectiveTracker_box_dim_le
#print axioms Unification.Complexity.Tracking.FactorTracker.iterate_commutes
#print axioms Unification.Complexity.Tracking.FactorTracker.merges_fiber
#print axioms Unification.Complexity.Tracking.FactorTracker.loses_distinction_on_fiber
#print axioms Unification.Complexity.Tracking.FactorTracker.noninjective_loses_distinction
#print axioms Unification.Complexity.Tracking.FactorTracker.futures_ncard_le
#print axioms Unification.Complexity.Tracking.FactorTracker.missed_futures_card_ge
#print axioms Unification.Complexity.Tracking.FactorTracker.faithful_source_missed_card_ge
#print axioms Unification.Complexity.Tracking.FactorTracker.missed_futures_infinite
#print axioms Unification.Complexity.Tracking.singleReadoutClock_count_before
#print axioms Unification.Complexity.Tracking.singleReadoutClock_count_at_or_after
#print axioms Unification.Complexity.Tracking.singleReadoutClock_writes_card_one
#print axioms Unification.Complexity.Tracking.singleReadoutClock_silent_evolution
#print axioms Unification.Complexity.Tracking.clockedSearchClock_writes_card
#print axioms Unification.Complexity.Tracking.tracker_one_registration_vs_box_search
