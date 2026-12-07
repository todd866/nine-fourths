/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Camera vs. engine: performativity, equilibrium selection, and identification failure

Donald MacKenzie (2006), *An Engine, Not a Camera*, MIT Press
(DOI `10.7551/mitpress/9780262134606.001.0001`); Donald MacKenzie and
Yuval Millo (2003), "Constructing a Market, Performing Theory: The Historical
Sociology of a Financial Derivatives Exchange," *American Journal of Sociology*
**109**(1), 107–145 (DOI `10.1086/374404`); Robert J. Aumann (1974),
"Subjectivity and correlation in randomized strategies," *Journal of
Mathematical Economics* **1**(1), 67–96 (DOI `10.1016/0304-4068(74)90037-8`),
and Robert J. Aumann (1987), "Correlated Equilibrium as an Expression of
Bayesian Rationality," *Econometrica* **55**(1), 1 (DOI `10.2307/1911154`).

Author's thesis: economics supplies rules for games that individuals can play,
not necessarily the only game individuals can play.

Players throughout are **individuals** (`i : ι`), never firms, states, or
groups treated as unitary agents.

## Main results

1. **Camera vs. engine (`PublicationSystem`).** A publication system is a
   *camera* if the realized outcome does not depend on which theory is
   published, and an *engine* if it does (`isEngine_iff_not_isCamera`).
   In a camera, two incompatible theories cannot both be self-fulfilling
   (`camera_not_both_selfFulfilling`); conversely, if two incompatible theories
   are each self-fulfilling, the system is necessarily an engine
   (`engine_of_two_selfFulfilling`).
2. **Public theory as an Aumann correlated equilibrium.** Any probability
   distribution over Nash equilibria of a normal-form game `G` forms a public
   correlated equilibrium (`nash_support_isPublicCorrelatedEq`), and hence an
   Aumann correlated equilibrium (`IsPublicCorrelatedEq.isCorrelatedEq`).
   When `G` has two distinct strict Nash equilibria `s₁ ≠ s₂`, publishing
   either theory acts as a strictly self-enforcing public signal, so both
   incompatible theories are self-fulfilling and the game is an engine
   (`multiple_strict_eq_engine`). Instantiated unconditionally on a concrete
   two-individual coordination game (`conventionGame_is_engine`).
3. **Identification failure (connection to `Games.Papers.GameTheoreticFalsifiability`).** Predictive success of
   a published theory does *not* identify that its game has a unique
   equilibrium (`predictive_success_does_not_identify_unique_eq`), nor that
   its payoff structure is the only game compatible with the observed play
   (`observed_play_underdetermines_game`).
4. **Counter-case: precisely when economics is a camera.**
   * If every published theory can only settle at a Nash equilibrium and `G`
     has a unique Nash equilibrium, the system is a camera
     (`camera_of_unique_nash`).
   * Stronger still: if every individual has a strictly dominant action `d i`,
     then **every** Aumann correlated equilibrium puts all positive probability
     on `d` (`strict_dominance_unique_correlated_eq`). Thus any belief-mediated
     publication device is a camera (`camera_of_strict_dominance`), regardless
     of what theory is announced.
-/

namespace Unification.Engine.Performativity

open scoped BigOperators

/-! ## Normal-form games of individuals -/

/-- A normal-form game whose players `i : ι` are **individuals**, each choosing
an action in `A i` and receiving a real-valued payoff from the action profile. -/
structure NormalGame (ι : Type*) (A : ι → Type*) where
  payoff : (i : ι) → ((j : ι) → A j) → ℝ

namespace NormalGame

variable {ι : Type*} {A : ι → Type*}

/-- Pure-strategy Nash equilibrium: no individual can strictly improve their
payoff by unilaterally changing their own action. -/
def IsNashEq [DecidableEq ι] (G : NormalGame ι A) (s : (j : ι) → A j) : Prop :=
  ∀ (i : ι) (a' : A i), G.payoff i (Function.update s i a') ≤ G.payoff i s

/-- Strict pure-strategy Nash equilibrium: every unilateral deviation by any
individual strictly lowers that individual's payoff. -/
def IsStrictNashEq [DecidableEq ι] (G : NormalGame ι A) (s : (j : ι) → A j) : Prop :=
  ∀ (i : ι) (a' : A i), a' ≠ s i → G.payoff i (Function.update s i a') < G.payoff i s

lemma IsStrictNashEq.isNashEq [DecidableEq ι] {G : NormalGame ι A} {s : (j : ι) → A j}
    (hs : G.IsStrictNashEq s) : G.IsNashEq s := by
  intro i a'
  by_cases h : a' = s i
  · subst h
    simp
  · exact le_of_lt (hs i a' h)

/-- An action `d i` is **strictly dominant** for individual `i` if, against
every profile of others' actions, playing `d i` yields strictly more than any
other action `a' ≠ d i`. -/
def IsStrictlyDominant [DecidableEq ι] (G : NormalGame ι A) (i : ι) (di : A i) : Prop :=
  ∀ (s : (j : ι) → A j) (a' : A i), a' ≠ di →
    G.payoff i (Function.update s i a') < G.payoff i (Function.update s i di)

/-! ## Correlated equilibrium (Aumann 1974, 1987) -/

/-- A probability distribution over a finite signal space `Ω`. -/
structure SignalDist (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω, prob ω = 1

/-- **Aumann (1974, 1987) correlated equilibrium.** A signal distribution `μ`
and recommendation rule `rec : Ω → ((j : ι) → A j)` form a correlated
equilibrium if no individual `i` can increase expected payoff by applying any
deviation map `δ : A i → A i` to their recommended action. -/
def IsCorrelatedEq [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    (G : NormalGame ι A) (μ : SignalDist Ω) (rec : Ω → (j : ι) → A j) : Prop :=
  ∀ (i : ι) (δ : A i → A i),
    ∑ ω : Ω, μ.prob ω * G.payoff i (Function.update (rec ω) i (δ (rec ω i))) ≤
    ∑ ω : Ω, μ.prob ω * G.payoff i (rec ω)

/-- **Public-signal correlated equilibrium.** Stronger obedience condition when
the signal `ω` (for instance, a published theory) is publicly observed by all
individuals: no individual `i` can improve expected payoff by any signal-contingent
deviation `dev : Ω → A i`. -/
def IsPublicCorrelatedEq [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    (G : NormalGame ι A) (μ : SignalDist Ω) (rec : Ω → (j : ι) → A j) : Prop :=
  ∀ (i : ι) (dev : Ω → A i),
    ∑ ω : Ω, μ.prob ω * G.payoff i (Function.update (rec ω) i (dev ω)) ≤
    ∑ ω : Ω, μ.prob ω * G.payoff i (rec ω)

/-- Every public-signal correlated equilibrium is an Aumann correlated
equilibrium. -/
theorem IsPublicCorrelatedEq.isCorrelatedEq [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    {G : NormalGame ι A} {μ : SignalDist Ω} {rec : Ω → (j : ι) → A j}
    (h : G.IsPublicCorrelatedEq μ rec) : G.IsCorrelatedEq μ rec := by
  intro i δ
  exact h i (fun ω => δ (rec ω i))

/-- Any probability distribution supported on Nash equilibria of `G` is a
public-signal correlated equilibrium (and hence an Aumann correlated
equilibrium). -/
theorem nash_support_isPublicCorrelatedEq [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    {G : NormalGame ι A} (μ : SignalDist Ω) (rec : Ω → (j : ι) → A j)
    (hsupp : ∀ ω, 0 < μ.prob ω → G.IsNashEq (rec ω)) :
    G.IsPublicCorrelatedEq μ rec := by
  intro i dev
  apply Finset.sum_le_sum
  intro ω _
  rcases eq_or_lt_of_le (μ.prob_nonneg ω) with h0 | hpos
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (hsupp ω hpos i (dev ω)) (le_of_lt hpos)

/-- Deterministic (unit-signal) distribution representing a single publicly
announced theory. -/
def publicPointMass : SignalDist Unit where
  prob := fun _ => 1
  prob_nonneg := fun _ => by norm_num
  prob_sum := by simp

/-- Publishing a strict Nash equilibrium `s` as a public signal yields an
Aumann correlated equilibrium in which every unilateral deviation by any
individual strictly lowers payoff. -/
theorem strict_nash_public_signal [DecidableEq ι] {G : NormalGame ι A}
    {s : (j : ι) → A j} (hs : G.IsStrictNashEq s) :
    G.IsPublicCorrelatedEq publicPointMass (fun _ => s) ∧
    G.IsCorrelatedEq publicPointMass (fun _ => s) ∧
    (∀ (i : ι) (a' : A i), a' ≠ s i →
      ∑ ω : Unit, publicPointMass.prob ω * G.payoff i (Function.update s i a') <
      ∑ ω : Unit, publicPointMass.prob ω * G.payoff i s) := by
  have hpub : G.IsPublicCorrelatedEq publicPointMass (fun _ => s) :=
    nash_support_isPublicCorrelatedEq publicPointMass (fun _ => s) (fun _ _ => hs.isNashEq)
  refine ⟨hpub, hpub.isCorrelatedEq, ?_⟩
  intro i a' hne
  simpa [publicPointMass] using hs i a' hne

/-- **Strict dominance eliminates all equilibrium multiplicity, even under
arbitrary Aumann correlation.** If every individual `i` has a strictly dominant
action `d i`, then every Aumann correlated equilibrium places all positive
probability exclusively on `d`. -/
theorem strict_dominance_unique_correlated_eq [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    {G : NormalGame ι A} {d : (j : ι) → A j}
    (hdom : ∀ i, G.IsStrictlyDominant i (d i))
    {μ : SignalDist Ω} {rec : Ω → (j : ι) → A j}
    (hce : G.IsCorrelatedEq μ rec) :
    ∀ ω, 0 < μ.prob ω → rec ω = d := by
  intro ω₀ hω₀
  funext i
  by_contra hne
  have hle : ∀ ω ∈ (Finset.univ : Finset Ω),
      μ.prob ω * G.payoff i (rec ω) ≤
      μ.prob ω * G.payoff i (Function.update (rec ω) i (d i)) := by
    intro ω _
    by_cases heq : rec ω i = d i
    · have hupd : Function.update (rec ω) i (d i) = rec ω := by
        rw [← heq, Function.update_eq_self]
      rw [hupd]
    · have hlt : G.payoff i (rec ω) < G.payoff i (Function.update (rec ω) i (d i)) := by
        have hself := hdom i (rec ω) (rec ω i) heq
        simpa [Function.update_eq_self] using hself
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (μ.prob_nonneg ω)
  have hstrict :
      μ.prob ω₀ * G.payoff i (rec ω₀) <
      μ.prob ω₀ * G.payoff i (Function.update (rec ω₀) i (d i)) := by
    have hself := hdom i (rec ω₀) (rec ω₀ i) hne
    have hlt : G.payoff i (rec ω₀) < G.payoff i (Function.update (rec ω₀) i (d i)) := by
      simpa [Function.update_eq_self] using hself
    exact mul_lt_mul_of_pos_left hlt hω₀
  have hsum_lt :
      ∑ ω : Ω, μ.prob ω * G.payoff i (rec ω) <
      ∑ ω : Ω, μ.prob ω * G.payoff i (Function.update (rec ω) i (d i)) :=
    Finset.sum_lt_sum hle ⟨ω₀, Finset.mem_univ ω₀, hstrict⟩
  have hobey := hce i (fun _ => d i)
  linarith

/-- Corollary: if every individual has a strictly dominant action `d i`, then
`d` is the unique Nash equilibrium of `G` (and is strict). -/
theorem strict_dominance_unique_nash [DecidableEq ι] {G : NormalGame ι A}
    {d : (j : ι) → A j} (hdom : ∀ i, G.IsStrictlyDominant i (d i)) :
    G.IsStrictNashEq d ∧ ∀ s, G.IsNashEq s → s = d := by
  refine ⟨?_, ?_⟩
  · intro i a' hne
    have h := hdom i d a' hne
    simpa [Function.update_eq_self] using h
  · intro s hs
    have hce : G.IsCorrelatedEq publicPointMass (fun _ => s) :=
      (nash_support_isPublicCorrelatedEq publicPointMass (fun _ => s) (fun _ _ => hs)).isCorrelatedEq
    exact strict_dominance_unique_correlated_eq hdom hce () (by simp [publicPointMass])

end NormalGame

/-! ## Camera vs. engine publication systems (MacKenzie 2006) -/

/-- A publication system pairs what each published theory predicts with what
outcome is actually realized once individuals observe the theory. -/
structure PublicationSystem (Theory Outcome : Type*) where
  predict : Theory → Outcome
  realize : Theory → Outcome

namespace PublicationSystem

variable {Theory Outcome : Type*}

/-- **Camera model (MacKenzie 2006):** the realized outcome does not depend on
which theory is published. -/
def IsCamera (S : PublicationSystem Theory Outcome) : Prop :=
  ∀ T₁ T₂ : Theory, S.realize T₁ = S.realize T₂

/-- **Engine model (MacKenzie 2006):** the realized outcome genuinely depends
on which theory is published. -/
def IsEngine (S : PublicationSystem Theory Outcome) : Prop :=
  ∃ T₁ T₂ : Theory, S.realize T₁ ≠ S.realize T₂

/-- Camera and engine partition all publication systems. -/
theorem isEngine_iff_not_isCamera (S : PublicationSystem Theory Outcome) :
    S.IsEngine ↔ ¬ S.IsCamera := by
  unfold IsEngine IsCamera
  constructor
  · rintro ⟨T₁, T₂, hne⟩ hcam
    exact hne (hcam T₁ T₂)
  · intro hnot
    by_contra hall
    apply hnot
    intro T₁ T₂
    by_contra hne
    exact hall ⟨T₁, T₂, hne⟩

/-- A published theory `T` is **self-fulfilling** (Barnesian performativity
when `S` is an engine) if publishing `T` realizes `T`'s own prediction. -/
def IsSelfFulfilling (S : PublicationSystem Theory Outcome) (T : Theory) : Prop :=
  S.realize T = S.predict T

/-- Two theories are **incompatible** if they predict different outcomes. -/
def Incompatible (S : PublicationSystem Theory Outcome) (T₁ T₂ : Theory) : Prop :=
  S.predict T₁ ≠ S.predict T₂

/-- In a camera model, two incompatible theories cannot both be self-fulfilling. -/
theorem camera_not_both_selfFulfilling (S : PublicationSystem Theory Outcome)
    (hcam : S.IsCamera) {T₁ T₂ : Theory} (hincomp : S.Incompatible T₁ T₂) :
    ¬ (S.IsSelfFulfilling T₁ ∧ S.IsSelfFulfilling T₂) := by
  rintro ⟨h₁, h₂⟩
  apply hincomp
  rw [← h₁, ← h₂]
  exact hcam T₁ T₂

/-- Conversely, if two incompatible theories are each self-fulfilling, the
system is necessarily an engine, never a camera. -/
theorem engine_of_two_selfFulfilling (S : PublicationSystem Theory Outcome)
    {T₁ T₂ : Theory} (hincomp : S.Incompatible T₁ T₂)
    (h₁ : S.IsSelfFulfilling T₁) (h₂ : S.IsSelfFulfilling T₂) :
    S.IsEngine :=
  ⟨T₁, T₂, by rw [h₁, h₂]; exact hincomp⟩

/-- **Counter-case 1 (unique Nash equilibrium ⇒ camera).** If a game `G` has a
unique Nash equilibrium and every published theory can only induce a Nash
equilibrium of `G`, then publication is a camera. -/
theorem camera_of_unique_nash {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : NormalGame ι A) (S : PublicationSystem Theory ((j : ι) → A j))
    (huniq : ∃! s, G.IsNashEq s)
    (heq : ∀ T, G.IsNashEq (S.realize T)) :
    S.IsCamera := by
  obtain ⟨s₀, _, honly⟩ := huniq
  intro T₁ T₂
  rw [honly (S.realize T₁) (heq T₁), honly (S.realize T₂) (heq T₂)]

/-- **Counter-case 2 (strict dominance ⇒ camera under any Aumann correlation).**
If every individual has a strictly dominant action `d i`, and each published
theory `T` induces any Aumann correlated equilibrium whose public realization
has positive weight, then the realized outcome is forced to be `d` for every
theory: economics is strictly a camera. -/
theorem camera_of_strict_dominance {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    {Ω : Type*} [Fintype Ω]
    (G : NormalGame ι A) {d : (j : ι) → A j}
    (hdom : ∀ i, G.IsStrictlyDominant i (d i))
    (S : PublicationSystem Theory ((j : ι) → A j))
    (hcorr : ∀ T, ∃ (μ : NormalGame.SignalDist Ω) (rec : Ω → (j : ι) → A j) (ω : Ω),
      G.IsCorrelatedEq μ rec ∧ 0 < μ.prob ω ∧ S.realize T = rec ω) :
    S.IsCamera := by
  intro T₁ T₂
  obtain ⟨μ₁, rec₁, ω₁, hce₁, hpos₁, hreal₁⟩ := hcorr T₁
  obtain ⟨μ₂, rec₂, ω₂, hce₂, hpos₂, hreal₂⟩ := hcorr T₂
  rw [hreal₁, hreal₂,
    NormalGame.strict_dominance_unique_correlated_eq hdom hce₁ ω₁ hpos₁,
    NormalGame.strict_dominance_unique_correlated_eq hdom hce₂ ω₂ hpos₂]

end PublicationSystem

/-! ## Multiple strict equilibria make publication an engine -/

/-- When a game `G` has two distinct strict Nash equilibria `s₁ ≠ s₂`,
publishing a binary theory `b : Bool` that recommends `s₁` (for `false`) or
`s₂` (for `true`) defines a publication system in which:
1. Both theories induce strictly self-enforcing Aumann correlated equilibria;
2. The two theories are mutually incompatible (`s₁ ≠ s₂`);
3. Both theories are self-fulfilling;
4. The publication system is an **engine**, not a camera. -/
def equilibriumSelectionSystem {ι : Type*} {A : ι → Type*}
    (s₁ s₂ : (j : ι) → A j) : PublicationSystem Bool ((j : ι) → A j) where
  predict b := cond b s₂ s₁
  realize b := cond b s₂ s₁

theorem multiple_strict_eq_engine {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : NormalGame ι A) {s₁ s₂ : (j : ι) → A j}
    (hs₁ : G.IsStrictNashEq s₁) (hs₂ : G.IsStrictNashEq s₂) (hne : s₁ ≠ s₂) :
    let S := equilibriumSelectionSystem s₁ s₂
    G.IsCorrelatedEq NormalGame.publicPointMass (fun _ => S.realize false) ∧
    G.IsCorrelatedEq NormalGame.publicPointMass (fun _ => S.realize true) ∧
    S.Incompatible false true ∧
    S.IsSelfFulfilling false ∧
    S.IsSelfFulfilling true ∧
    S.IsEngine := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · exact (NormalGame.strict_nash_public_signal hs₁).2.1
  · exact (NormalGame.strict_nash_public_signal hs₂).2.1
  · exact hne
  · exact @PublicationSystem.engine_of_two_selfFulfilling _ _
      (equilibriumSelectionSystem s₁ s₂) false true hne rfl rfl

/-! ## Concrete two-individual games and the identification failure -/

/-- A two-individual convention game (`Fin 2`, actions `Bool`): both individuals
receive payoff `2` when they coordinate on the same convention (`false, false`
or `true, true`) and `0` when they mismatch. -/
def conventionGame : NormalGame (Fin 2) (fun _ => Bool) where
  payoff _ s := if s 0 = s 1 then 2 else 0

/-- A two-individual strict-dominance game (`Fin 2`, actions `Bool`): each
individual strictly prefers `false` (`payoff = 2`) over `true` (`payoff = 0`),
regardless of the other individual's action. -/
def dominanceGame : NormalGame (Fin 2) (fun _ => Bool) where
  payoff i s := if s i = false then 2 else 0

/-- Constant profile where both individuals choose `false`. -/
def allFalse : Fin 2 → Bool := fun _ => false

/-- Constant profile where both individuals choose `true`. -/
def allTrue : Fin 2 → Bool := fun _ => true

lemma allFalse_ne_allTrue : allFalse ≠ allTrue := by
  intro h
  have := congr_fun h 0
  simp [allFalse, allTrue] at this

lemma conventionGame_allFalse_strict : conventionGame.IsStrictNashEq allFalse := by
  intro i a' hne
  match i with
  | ⟨0, _⟩ =>
    cases a'
    · exact absurd rfl hne
    · simp [conventionGame, allFalse]
  | ⟨1, _⟩ =>
    cases a'
    · exact absurd rfl hne
    · simp [conventionGame, allFalse]

lemma conventionGame_allTrue_strict : conventionGame.IsStrictNashEq allTrue := by
  intro i a' hne
  match i with
  | ⟨0, _⟩ =>
    cases a'
    · simp [conventionGame, allTrue]
    · exact absurd rfl hne
  | ⟨1, _⟩ =>
    cases a'
    · simp [conventionGame, allTrue]
    · exact absurd rfl hne

lemma dominanceGame_false_dominant :
    ∀ i : Fin 2, dominanceGame.IsStrictlyDominant i false := by
  intro i s a' hne
  cases a'
  · exact absurd rfl hne
  · simp [dominanceGame]

/-- Unconditional instantiation: `conventionGame` admits two incompatible,
self-fulfilling theories, making publication an engine. -/
theorem conventionGame_is_engine :
    let S := equilibriumSelectionSystem allFalse allTrue
    conventionGame.IsCorrelatedEq NormalGame.publicPointMass (fun _ => S.realize false) ∧
    conventionGame.IsCorrelatedEq NormalGame.publicPointMass (fun _ => S.realize true) ∧
    S.Incompatible false true ∧
    S.IsSelfFulfilling false ∧
    S.IsSelfFulfilling true ∧
    S.IsEngine :=
  multiple_strict_eq_engine conventionGame
    conventionGame_allFalse_strict conventionGame_allTrue_strict allFalse_ne_allTrue

/-- Unconditional instantiation of the counter-case: `dominanceGame` forces
every Aumann correlated equilibrium to place all mass on `allFalse`. -/
theorem dominanceGame_unique_eq :
    dominanceGame.IsStrictNashEq allFalse ∧
    (∀ s, dominanceGame.IsNashEq s → s = allFalse) :=
  NormalGame.strict_dominance_unique_nash dominanceGame_false_dominant

/-!
## Corollary: the identification failure

In `Games.Papers.GameTheoreticFalsifiability`,
realized action records fail to identify the underlying strategic object
because counterfactual moves and alternative equilibria are absent from the
realized trace. Here is the exact performativity corollary:

Observing that a published theory predicting `allFalse` succeeds with 100%
accuracy—and even that every individual is playing a strict best response at
`allFalse`—does **not** distinguish `dominanceGame` (a camera world where
`allFalse` is the unique equilibrium) from `conventionGame` (an engine world
where an incompatible theory predicting `allTrue` would also have been
strictly self-fulfilling).
-/

/-- **Identification failure.** `dominanceGame` and `conventionGame` are
distinct games (with different off-equilibrium payoffs and different
equilibrium sets) that nevertheless agree on:
1. the observed realized profile `allFalse`,
2. the realized payoffs (`2` for every individual) at `allFalse`,
3. strict Nash stability of `allFalse`, and
4. 100% predictive accuracy of a theory predicting `allFalse`;
yet `dominanceGame` has `allFalse` as its *unique* equilibrium (camera regime)
whereas `conventionGame` also has `allTrue` as a strict equilibrium (engine
regime). -/
theorem predictive_success_does_not_identify_unique_eq :
    dominanceGame ≠ conventionGame ∧
    (∀ i, dominanceGame.payoff i allFalse = conventionGame.payoff i allFalse) ∧
    dominanceGame.IsStrictNashEq allFalse ∧
    conventionGame.IsStrictNashEq allFalse ∧
    (∀ s, dominanceGame.IsNashEq s → s = allFalse) ∧
    (∃ s, s ≠ allFalse ∧ conventionGame.IsStrictNashEq s) := by
  refine ⟨?_, ?_, dominanceGame_unique_eq.1, conventionGame_allFalse_strict,
    dominanceGame_unique_eq.2, ⟨allTrue, allFalse_ne_allTrue.symm, conventionGame_allTrue_strict⟩⟩
  · intro heq
    have h := congr_fun (congr_fun (congrArg NormalGame.payoff heq) 0) allTrue
    simp [dominanceGame, conventionGame, allTrue] at h
  · intro i
    simp [dominanceGame, conventionGame, allFalse]

/-- **General off-equilibrium non-identifiability.**
Any observation map `obs` that records only the realized profile `s*` and the
payoffs realized at `s*` is non-injective on the space of games: specifically,
`dominanceGame` and `conventionGame` have identical realized profile and
identical realized payoffs at `allFalse`, yet distinct game structures. -/
theorem observed_play_underdetermines_game :
    ∃ G₁ G₂ : NormalGame (Fin 2) (fun _ => Bool),
      G₁ ≠ G₂ ∧
      G₁.IsStrictNashEq allFalse ∧
      G₂.IsStrictNashEq allFalse ∧
      (∀ i, G₁.payoff i allFalse = G₂.payoff i allFalse) ∧
      (∀ s, G₁.IsNashEq s → s = allFalse) ∧
      (∃ s, s ≠ allFalse ∧ G₂.IsStrictNashEq s) := by
  let ⟨h1, h2, h3, h4, h5, h6⟩ := predictive_success_does_not_identify_unique_eq
  exact ⟨dominanceGame, conventionGame, h1, h3, h4, h2, h5, h6⟩

#print axioms Unification.Engine.Performativity.NormalGame.nash_support_isPublicCorrelatedEq
#print axioms Unification.Engine.Performativity.NormalGame.strict_dominance_unique_correlated_eq
#print axioms Unification.Engine.Performativity.PublicationSystem.camera_not_both_selfFulfilling
#print axioms Unification.Engine.Performativity.PublicationSystem.engine_of_two_selfFulfilling
#print axioms Unification.Engine.Performativity.PublicationSystem.camera_of_unique_nash
#print axioms Unification.Engine.Performativity.PublicationSystem.camera_of_strict_dominance
#print axioms Unification.Engine.Performativity.multiple_strict_eq_engine
#print axioms Unification.Engine.Performativity.conventionGame_is_engine
#print axioms Unification.Engine.Performativity.predictive_success_does_not_identify_unique_eq

end Unification.Engine.Performativity
