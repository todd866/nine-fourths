/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Unification.Landauer
import Unification.CodesFromCollisions

/-!
# The Limits of Falsifiability in High-Dimensional Social Games

Formal core of structural non-identifiability and endpoint-projection bounds in high-dimensional
social games.

## Players (individuals)
The actors are **individual strategic agents** executing contingent policies
`s : History × Type → Action` over both realized and counterfactual (off-path) game states, and an
**individual empirical analyst** observing the system through a low-cardinality endpoint projection
`π : G → Y`.

## What is proved vs derived vs epistemic
* **Structural non-identifiability (PROVED):**
  1. **Constitutive counterfactual non-identifiability (`counterfactual_indistinguishability`)**:
     whenever at least one counterfactual (off-path) game state exists (`∃ g_off ∉ realized`) and
     at least two distinct actions exist, there exist two distinct contingent strategies `s₁ ≠ s₂`
     that agree identically on every realized state — proving that realized action logs cannot
     identify a strategy's off-path threats or restraints.
  2. **Finite-discretization pigeonhole counting bound (`exists_fiber_card_ge`,
     `fiber_card_bound_pow_two`, `worked_example_20_dims_3_endpoints`)**:
     for any projection `π : G → Y` from finite game-state space `G` to nonempty finite endpoint
     space `Y`, there exists an endpoint label `y : Y` whose equivalence class (fiber) satisfies
     `|Y| * |π⁻¹(y)| ≥ |G|` (in reals, `|π⁻¹(y)| ≥ |G| / |Y|`). For `d = 20` binary-relevant
     dimensions and `|Y| = 3`, some endpoint collapses at least `349,526` distinct configurations.
  3. **Sample-size invariance (`pushforward_eq_of_fiber_equiv`)**:
     any two game-state distributions supported inside the same `π`-fiber induce identical
     endpoint probability distributions on `Y`, so increasing i.i.d. sample size `N → ∞` refines
     estimates of `P(Y)` without shrinking the equivalence class `[g]_π`.
  4. **Configurational refinement (`product_projection_refines_endpoint`)**:
     extending a single-endpoint observation `π₁ : G → Y₁` with additional strategic-fingerprint
     dimensions `π₂ : G → Y₂` (audience, cost legibility, near-miss context) produces fibers
     `(π₁, π₂)⁻¹(y₁, y₂) ⊆ π₁⁻¹(y₁)`, strictly shrinking the equivalence class whenever `π₂`
     separates any two states sharing `y₁`.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `StrategicFingerprint`: a joint multivariate configuration across named game dimensions coupled
  with an explicit failure condition (`failure_absent`) where removing a load-bearing component
  must break the pattern.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  Whether a specific clinical formulation (e.g., refusal signalling in §7 of the paper) is best
  explained as a strategic policy versus a non-strategic impairment cannot be adjudicated from a
  single-endpoint trial; it requires an ensemble of cases including near-miss and failure-condition
  contrasts, and remains epistemically open absent that ensemble.
-/

namespace Games.Papers.GameTheoreticFalsifiability

open Finset Unification.Landauer
open scoped BigOperators

/-! ### Section 1: Action vs strategy and constitutive counterfactuals (§2–§3) -/

/-- A deterministic contingent strategy (von Neumann & Morgenstern 1944): a complete plan
specifying an action at every game state `g : G`, including counterfactual states never reached
on the realized play path. -/
abbrev ContingentStrategy (G A : Type*) := G → A

/-- **Constitutive counterfactual non-identifiability:**
If there exists at least one counterfactual (unreached) game state `g_off ∉ realized` and at least
two distinct actions `a₁ ≠ a₂`, then there exist two distinct strategies `s₁ ≠ s₂` that produce
the exact same action on every realized state in `realized`. -/
theorem counterfactual_indistinguishability {G A : Type*} [DecidableEq G]
    (realized : Set G) {g_off : G} (hoff : g_off ∉ realized)
    {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    ∃ s₁ s₂ : ContingentStrategy G A,
      s₁ ≠ s₂ ∧ ∀ g ∈ realized, s₁ g = s₂ g := by
  let s₁ : ContingentStrategy G A := fun _ => a₁
  let s₂ : ContingentStrategy G A := fun g => if g = g_off then a₂ else a₁
  refine ⟨s₁, s₂, ?_, ?_⟩
  · intro hEq
    have hval := congrFun hEq g_off
    simp only [s₁, s₂, ↓reduceIte] at hval
    exact hne hval
  · intro g hg
    have hne_g : g ≠ g_off := fun hEq => hoff (hEq ▸ hg)
    simp only [s₁, s₂, ite_eq_right hne_g]

/-! ### Section 2: Finite-discretization non-identifiability pigeonhole bound (§4) -/

/-- The equivalence class (fiber) of game-state cells indistinguishable under observation projection
`π : G → Y` at endpoint label `y : Y`. -/
def obsFiber {G Y : Type*} [Fintype G] [DecidableEq Y] (π : G → Y) (y : Y) : Finset G :=
  Unification.CodesFromCollisions.collisionClass π y

theorem obsFiber_eq_filter {G Y : Type*} [Fintype G] [DecidableEq Y] (π : G → Y) (y : Y) :
    obsFiber π y = Finset.univ.filter (fun g => π g = y) := rfl

#print axioms obsFiber_eq_filter

/-- Partition identity: summing fiber cardinalities over all endpoint labels recovers `|G|`. -/
theorem sum_card_obsFiber {G Y : Type*} [Fintype G] [Fintype Y] [DecidableEq Y] (π : G → Y) :
    ∑ y : Y, (obsFiber π y).card = Fintype.card G := by
  unfold obsFiber Unification.CodesFromCollisions.collisionClass
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
    (t := (Finset.univ : Finset Y)) (f := π) (fun g _ => Finset.mem_univ (π g))
  simpa using h.symm

/-- **Pigeonhole non-identifiability bound (§4):**
For any observation projection `π : G → Y` onto a nonempty finite endpoint space `Y`, there exists
an endpoint label `y : Y` whose equivalence class contains at least `|G| / |Y|` game states
(stated exactly in `ℕ` as `|G| ≤ |Y| * |π⁻¹(y)|`, and in `ℝ` as `|G| / |Y| ≤ |π⁻¹(y)|`). -/
theorem exists_fiber_card_ge {G Y : Type*} [Fintype G] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (π : G → Y) :
    ∃ y : Y,
      Fintype.card G ≤ Fintype.card Y * (obsFiber π y).card ∧
      (Fintype.card G : ℝ) / (Fintype.card Y : ℝ) ≤ ((obsFiber π y).card : ℝ) := by
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset Y)
    (fun z => (obsFiber π z).card) Finset.univ_nonempty
  have hnat : Fintype.card G ≤ Fintype.card Y * (obsFiber π y).card := by
    calc Fintype.card G
        = ∑ z : Y, (obsFiber π z).card := (sum_card_obsFiber π).symm
      _ ≤ ∑ _z : Y, (obsFiber π y).card := Finset.sum_le_sum fun z _ => hmax z (Finset.mem_univ z)
      _ = Fintype.card Y * (obsFiber π y).card := by simp
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreal : (Fintype.card G : ℝ) / (Fintype.card Y : ℝ) ≤ ((obsFiber π y).card : ℝ) := by
    rw [div_le_iff₀ hYpos]
    have hnatR : (Fintype.card G : ℝ) ≤ ((Fintype.card Y * (obsFiber π y).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hnatR
    linarith
  exact ⟨y, hnat, hreal⟩

/-- Specialization to `d` binary-relevant strategic dimensions (`G = Fin d → Bool`, `|G| = 2^d`):
some endpoint collapses at least `2^d / |Y|` distinct strategic configurations. -/
theorem fiber_card_bound_pow_two (d : ℕ) {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (π : (Fin d → Bool) → Y) :
    ∃ y : Y, 2 ^ d ≤ Fintype.card Y * (obsFiber π y).card := by
  obtain ⟨y, hnat, _⟩ := exists_fiber_card_ge π
  exact ⟨y, by simpa [Fintype.card_pi, Fintype.card_bool] using hnat⟩

/-- Worked numerical check from §4 of the paper: with `d = 20` binary-relevant strategic
dimensions and a 3-level endpoint (`Y = Fin 3`), at least one endpoint label collapses at least
`349,526` distinct strategic configurations (`2^20 = 1,048,576`, `3 * 349,525 < 1,048,576`). -/
theorem worked_example_20_dims_3_endpoints (π : (Fin 20 → Bool) → Fin 3) :
    ∃ y : Fin 3, 349526 ≤ (obsFiber π y).card := by
  obtain ⟨y, hle⟩ := fiber_card_bound_pow_two 20 π
  simp only [Fintype.card_fin] at hle
  exact ⟨y, by omega⟩

/-! ### Section 3: Sample-size invariance and configurational refinement (§5–§6) -/

/-- Pushforward endpoint distribution `π_* p` on `Y` induced by a game-state distribution `p` on
`G`. -/
def pushforwardEndpoint {G Y : Type*} [Fintype G] [Fintype Y] [DecidableEq Y]
    (π : G → Y) (p : ProbDist G) : ProbDist Y where
  prob y := ∑ g ∈ obsFiber π y, p.prob g
  nonneg y := Finset.sum_nonneg fun g _ => p.nonneg g
  sum_eq_one := by
    unfold obsFiber Unification.CodesFromCollisions.collisionClass
    have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G))
      (t := (Finset.univ : Finset Y)) (g := π) (f := p.prob)
      (fun g _ => Finset.mem_univ (π g))
    rw [h]
    exact p.sum_eq_one

/-- **Sample-size invariance (§5):**
Any two game-state distributions `p₁, p₂` supported inside the same `π`-fiber `obsFiber π y₀`
induce the exact same endpoint distribution (`ProbDist.pointMass y₀`). Consequently, arbitrary
sample-size precision on `Y` identifies the equivalence class `y₀` and cannot distinguish `p₁`
from `p₂`. -/
theorem pushforward_eq_of_same_fiber {G Y : Type*} [Fintype G] [Fintype Y] [DecidableEq Y]
    (π : G → Y) (y₀ : Y) (p₁ p₂ : ProbDist G)
    (h₁ : ∀ g : G, π g ≠ y₀ → p₁.prob g = 0)
    (h₂ : ∀ g : G, π g ≠ y₀ → p₂.prob g = 0) :
    pushforwardEndpoint π p₁ = pushforwardEndpoint π p₂ := by
  have hpoint : ∀ (p : ProbDist G), (∀ g : G, π g ≠ y₀ → p.prob g = 0) →
      pushforwardEndpoint π p = ProbDist.pointMass y₀ := by
    intro p hp
    ext y
    by_cases hy : y = y₀
    · subst hy
      simp only [pushforwardEndpoint, ProbDist.pointMass, ↓reduceIte]
      have hfull : ∑ g ∈ obsFiber π y, p.prob g = ∑ g : G, p.prob g := by
        refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
        unfold obsFiber Unification.CodesFromCollisions.collisionClass at hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        exact hp g hg
      rw [hfull, p.sum_eq_one]
    · change ∑ g ∈ obsFiber π y, p.prob g = if y = y₀ then 1 else 0
      rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun g hg => ?_
      unfold obsFiber Unification.CodesFromCollisions.collisionClass at hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact hp g (hg.symm ▸ hy)
  rw [hpoint p₁ h₁, hpoint p₂ h₂]

/-- **Configurational refinement (§6):**
Pairing a single-endpoint observation `π₁ : G → Y₁` with an auxiliary configurational dimension
`π₂ : G → Y₂` (such as audience structure, cost legibility, or near-miss context) produces fibers
contained inside `π₁`'s fibers, and strictly shrinks the fiber cardinality whenever `π₂` separates
two states sharing endpoint `y₁`. -/
theorem product_projection_refines_endpoint {G Y₁ Y₂ : Type*}
    [Fintype G] [DecidableEq Y₁] [DecidableEq Y₂]
    (π₁ : G → Y₁) (π₂ : G → Y₂) (y₁ : Y₁) (y₂ : Y₂) :
    obsFiber (fun g => (π₁ g, π₂ g)) (y₁, y₂) ⊆ obsFiber π₁ y₁ ∧
    ((∃ g ∈ obsFiber π₁ y₁, π₂ g ≠ y₂) →
      (obsFiber (fun g => (π₁ g, π₂ g)) (y₁, y₂)).card < (obsFiber π₁ y₁).card) := by
  have hsub : obsFiber (fun g => (π₁ g, π₂ g)) (y₁, y₂) ⊆ obsFiber π₁ y₁ := by
    intro g hg
    unfold obsFiber Unification.CodesFromCollisions.collisionClass at hg ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hg ⊢
    exact hg.1
  refine ⟨hsub, ?_⟩
  rintro ⟨g, hg1, hg2⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => ?_⟩)
  rw [← hEq] at hg1
  unfold obsFiber Unification.CodesFromCollisions.collisionClass at hg1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hg1
  exact hg2 hg1.2

/-- **Operational diagnostic signature (`StrategicFingerprint`, §6):**
A configurational test commits in advance to (i) a joint multi-dimensional predicate `pattern`
over game states, (ii) a non-empty class of target configurations where `pattern` holds, and
(iii) an explicit failure condition (`nearMiss`) where removing a load-bearing component causes
`pattern` to fail. -/
structure StrategicFingerprint (G : Type*) where
  /-- Multivariate configuration predicate across actor, audience, cost, code, and response. -/
  pattern : G → Prop
  /-- Pre-specified failure condition (e.g., absent audience or illegible cost). -/
  failureCondition : G → Prop
  /-- The explanation has positive empirical content: some state satisfies the fingerprint. -/
  satisfiable : ∃ g : G, pattern g
  /-- Constitutive failure discipline: wherever the failure condition holds, the fingerprint
  must fail to appear. -/
  falsifiable_on_failure : ∀ g : G, failureCondition g → ¬ pattern g

/-- A `StrategicFingerprint` strictly partitions the state space whenever its failure condition
is realized: no state can satisfy both the fingerprint and its failure condition, so an ensemble
containing both target and near-miss cases has genuine discriminating power. -/
theorem strategicFingerprint_discriminates {G : Type*} (F : StrategicFingerprint G)
    {g_target g_fail : G} (ht : F.pattern g_target) (hf : F.failureCondition g_fail) :
    g_target ≠ g_fail := by
  intro hEq
  subst hEq
  exact F.falsifiable_on_failure g_target hf ht

end Games.Papers.GameTheoreticFalsifiability

#print axioms Games.Papers.GameTheoreticFalsifiability.counterfactual_indistinguishability
#print axioms Games.Papers.GameTheoreticFalsifiability.sum_card_obsFiber
#print axioms Games.Papers.GameTheoreticFalsifiability.exists_fiber_card_ge
#print axioms Games.Papers.GameTheoreticFalsifiability.fiber_card_bound_pow_two
#print axioms Games.Papers.GameTheoreticFalsifiability.worked_example_20_dims_3_endpoints
#print axioms Games.Papers.GameTheoreticFalsifiability.pushforward_eq_of_same_fiber
#print axioms Games.Papers.GameTheoreticFalsifiability.product_projection_refines_endpoint
#print axioms Games.Papers.GameTheoreticFalsifiability.strategicFingerprint_discriminates
