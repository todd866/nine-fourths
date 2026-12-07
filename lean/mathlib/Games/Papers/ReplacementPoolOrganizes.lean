/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When the Replacement Pool Organizes: Selectorate Theory and Elite Overproduction

Formal core of selectorate theory, elite overproduction, and counter-elite coordination.

## Players (individuals, never reified "the elite" or "the regime")
The strategic actors are:
* an **individual incumbent leader** distributing private-goods flow `g_in` to members of the
  winning coalition `W`;
* **individual coalition members** inside `W` choosing between loyalty to the incumbent and
  defection to a challenger;
* **individual credentialed aspirants** in the replacement pool `S \ W` choosing whether to compete
  individually for inclusion in the incumbent's coalition (substitutability, low `κ`) or coordinate
  into a counter-coalition against the incumbent (high `κ`).

## What is proved vs derived vs epistemic
* **Incentive structure & equilibrium (PROVED):**
  1. **Selectorate loyalty-norm equilibrium under substitutability (`loyalty_norm_iff`,
     `deeper_pool_lowers_retention_rent`)**:
     when aspirants in `S \ W` are uncoordinated substitutes (`κ = 0`), a coalition member's
     expected outside payoff from defecting to a challenger is `(W / S) * g_out`. Loyalty strictly
     dominates individual defection iff `(W / S) * g_out < g_in`. Increasing the selectorate `S`
     at fixed `W` strictly reduces the minimum retention rent `(W / S) * g_out`.
  2. **Coordination breaks the loyalty norm (`coordination_breaks_loyalty_norm`,
     `critical_coordination_threshold`)**:
     when counter-elite coordination capacity `κ ∈ [0, 1]` raises a defector's effective inclusion
     probability from `W / S` to `p_eff(W, S, κ) = W / S + κ * (1 - W / S)` (interpolating from
     substitutability at `κ = 0` to coordinated counter-coalition guarantee at `κ = 1`), loyalty
     breaks strictly whenever `κ > (g_in / g_out - W / S) / (1 - W / S)`.
  3. **Gating synthesis identity `D = κ A` (`destabilization_corner_regimes`,
     `low_WS_high_kA_simultaneously_feasible`)**:
     for aspirant surplus `A = max(C - E, 0)` and gating parameter `κ ∈ [0, 1]`, the accounting
     pressure `D = κ * A` stays below any positive crisis threshold `τ > 0` in both low-`κ`
     (siloed architecture) and low-`A` (no elite overproduction) corners, yet can exceed `τ`
     simultaneously with an arbitrarily small selectorate ratio `W / S` — proving formal
     independence of challenger-side `κ A` from incumbent-side `W / S`.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `CounterEliteCoordinationSignature`: ex-ante regime architecture scoring (`κ` above the loyalty-
  breakdown threshold coupled with positive aspirant surplus `A > 0` driving `κ A ≥ τ`).
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  Whether Tokugawa-to-Bakumatsu Japan, late Qing China, and late Soviet glasnost instantiate the
  exact architectural shift in `κ` on fixed cultural substrates is an interpretive comparative-
  historical design; as §1 and §4 of the paper explicitly state, `D = κ A` is an illustrative
  accounting extension of Turchin's EMP term rather than a derived physical law.

## References
* B. Bueno de Mesquita, A. Smith, R. M. Siverson & J. D. Morrow, *The Logic of Political Survival*,
  MIT Press (2003).
* A. S. Marcum & J. N. Brown, *Overthrowing the "loyalty norm": The prevalence and success of
  coups in small-coalition systems, 1950 to 1999*, J. Confl. Resolut. **60** (2016), 256–282,
  DOI: `10.1177/0022002714540469`.
* M. Granovetter, *Threshold models of collective behavior*, Am. J. Sociol. **83** (1978),
  1420–1443, DOI: `10.1086/226707`.
* T. Kuran, *Now out of never: The element of surprise in the East European revolution of 1989*,
  World Politics **44** (1991), 7–48, DOI: `10.2307/2010422`.
-/

namespace Games.Papers.ReplacementPoolOrganizes

noncomputable section

/-! ### Section 1: Selectorate loyalty norm and breakdown under counter-elite coordination -/

/-- Parameters of an individual coalition member's loyalty-vs-defection choice in a selectorate
polity with winning coalition size `W`, selectorate size `S` (`0 < W < S`), incumbent private-goods
flow `g_in`, challenger private-goods prize `g_out`, and replacement-pool coordination capacity
`κ ∈ [0, 1]`. -/
structure SelectorateCoordinationParams where
  W : ℝ
  S : ℝ
  g_in : ℝ
  g_out : ℝ
  κ : ℝ
  hW_pos : 0 < W
  hWS : W < S
  hgin_pos : 0 < g_in
  hgout_pos : 0 < g_out
  hκ_nonneg : 0 ≤ κ
  hκ_le : κ ≤ 1

namespace SelectorateCoordinationParams

/-- Selectorate ratio `W / S ∈ (0, 1)`: incumbent-side baseline reselection probability under
individual substitutability. -/
def wsRatio (P : SelectorateCoordinationParams) : ℝ := P.W / P.S

theorem wsRatio_bounds (P : SelectorateCoordinationParams) :
    0 < P.wsRatio ∧ P.wsRatio < 1 := by
  have hS : 0 < P.S := lt_trans P.hW_pos P.hWS
  exact ⟨div_pos P.hW_pos hS, (div_lt_one hS).mpr P.hWS⟩

/-- Effective defection-inclusion probability `p_eff(κ) = W / S + κ * (1 - W / S)` interpolating
linearly between atomized substitutability (`κ = 0`, `p_eff = W / S`) and fully coordinated
counter-coalition commitment (`κ = 1`, `p_eff = 1`). -/
def effectiveDefectionProb (P : SelectorateCoordinationParams) : ℝ :=
  P.wsRatio + P.κ * (1 - P.wsRatio)

/-- Expected outside payoff to an individual coalition member who defects. -/
def defectionPayoff (P : SelectorateCoordinationParams) : ℝ :=
  P.effectiveDefectionProb * P.g_out

/-- **Selectorate loyalty-norm equilibrium under substitutability (`κ = 0`):**
When aspirants in `S \ W` are uncoordinated substitutes (`κ = 0`), loyalty strictly dominates
individual defection iff `(W / S) * g_out < g_in`. -/
theorem loyalty_norm_under_substitutability (P : SelectorateCoordinationParams) (hκ0 : P.κ = 0) :
    P.defectionPayoff < P.g_in ↔ P.wsRatio * P.g_out < P.g_in := by
  unfold defectionPayoff effectiveDefectionProb
  rw [hκ0, zero_mul, add_zero]

/-- **Deeper uncoordinated replacement pool lowers retention rent:**
Under substitutability (`κ = 0`), enlarging the selectorate `S₁ < S₂` at fixed `W` strictly
lowers the minimum retention rent `(W / S) * g_out` required to hold a coalition member loyal. -/
theorem deeper_pool_lowers_retention_rent {W S₁ S₂ g_out : ℝ}
    (hW : 0 < W) (hS₁ : 0 < S₁) (hS : S₁ < S₂) (hg : 0 < g_out) :
    (W / S₂) * g_out < (W / S₁) * g_out :=
  mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hW hS₁ hS) hg

/-- **Critical coordination threshold breaking the loyalty norm:**
When `g_in < g_out` (the challenger offers a competitive private-goods prize if victorious),
individual defection strictly beats loyalty (`g_in < defectionPayoff`) iff coordination capacity
`κ` strictly exceeds the critical threshold `(g_in / g_out - W / S) / (1 - W / S)`. -/
theorem coordination_breaks_loyalty_norm (P : SelectorateCoordinationParams) :
    P.g_in < P.defectionPayoff ↔
      (P.g_in / P.g_out - P.wsRatio) / (1 - P.wsRatio) < P.κ := by
  have h1m : 0 < 1 - P.wsRatio := sub_pos.mpr P.wsRatio_bounds.2
  unfold defectionPayoff effectiveDefectionProb
  rw [div_lt_iff₀ h1m]
  have hdiv : P.g_in / P.g_out < P.wsRatio + P.κ * (1 - P.wsRatio) ↔
      P.g_in < (P.wsRatio + P.κ * (1 - P.wsRatio)) * P.g_out :=
    div_lt_iff₀ P.hgout_pos
  rw [← hdiv]
  constructor <;> intro h <;> linarith

end SelectorateCoordinationParams

/-! ### Section 2: Gating synthesis identity `D = κ A` and independence from `W / S` (§4) -/

/-- Aspirant surplus `A = max (C - E) 0` (credentialed aspirants minus absorbing elite slots). -/
def aspirantSurplus (C E : ℝ) : ℝ := max (C - E) 0

/-- Effective destabilization pressure `D = κ * A`
(supplying the unscored coordination factor in Turchin's EMP term). -/
def destabilizationPressure (κ C E : ℝ) : ℝ := κ * aspirantSurplus C E

/-- **Corner regimes of the gating synthesis `D = κ A`:**
1. Low coordination (`κ = 0`, siloed architecture) yields zero destabilization pressure (`D = 0`)
   for ANY aspirant surplus `A`.
2. Zero surplus (`C ≤ E`, absorbing elite tier) yields zero destabilization pressure (`D = 0`)
   for ANY coordination capacity `κ`.
3. Positive crisis pressure (`τ ≤ D`) requires BOTH positive surplus (`0 < C - E`) AND positive
   coordination capacity (`0 < κ`), specifically `τ / (C - E) ≤ κ`. -/
theorem destabilization_corner_regimes (κ C E τ : ℝ) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    destabilizationPressure 0 C E = 0 ∧
    (C ≤ E → destabilizationPressure κ C E = 0) ∧
    (τ ≤ destabilizationPressure κ C E → 0 < κ ∧ E < C ∧ τ / (C - E) ≤ κ) := by
  refine ⟨by simp [destabilizationPressure], fun hCE => ?_, fun hD => ?_⟩
  · unfold destabilizationPressure aspirantSurplus
    rw [max_eq_right (by linarith : C - E ≤ 0), mul_zero]
  · have hκ_pos : 0 < κ := by
      by_contra hle
      push Not at hle
      have h0 : κ = 0 := le_antisymm hle hκ
      rw [h0] at hD
      simp [destabilizationPressure] at hD
      linarith
    have hCE : E < C := by
      by_contra hle
      push Not at hle
      have h0 : destabilizationPressure κ C E = 0 := by
        unfold destabilizationPressure aspirantSurplus
        rw [max_eq_right (by linarith : C - E ≤ 0), mul_zero]
      linarith
    refine ⟨hκ_pos, hCE, ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < C - E)]
    unfold destabilizationPressure aspirantSurplus at hD
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ C - E)] at hD
    linarith

/-- **Formal independence of `κ A` from `W / S` (§4):**
For every arbitrarily small selectorate ratio ceiling `ε > 0` (arbitrarily BdM-stable `W / S < ε`)
and every arbitrarily large destabilization threshold `τ > 0` (arbitrarily SDT-vulnerable
`τ ≤ κ A`), there exists a polity simultaneously satisfying `W / S < ε`, `τ ≤ κ A`, and
loyalty-norm breakdown (`g_in < defectionPayoff`). -/
theorem low_WS_high_kA_simultaneously_feasible {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ (P : SelectorateCoordinationParams) (C E : ℝ),
      P.wsRatio < ε ∧
      τ ≤ destabilizationPressure P.κ C E ∧
      P.g_in < P.defectionPayoff := by
  let S : ℝ := max 2 (2 / ε)
  have hS_ge2 : 2 ≤ S := le_max_left _ _
  have hS_gt1 : 1 < S := by linarith
  have hS_gt : 1 / S < ε := by
    have hS_pos : 0 < S := by linarith
    rw [div_lt_iff₀ hS_pos]
    have hge : 2 / ε ≤ S := le_max_right _ _
    have hmul : 2 ≤ ε * S := (div_le_iff₀ hε).mp hge |> fun h => by linarith
    linarith
  let P : SelectorateCoordinationParams :=
    { W := 1
      S := S
      g_in := 1 / 2
      g_out := 1
      κ := 1
      hW_pos := one_pos
      hWS := hS_gt1
      hgin_pos := by norm_num
      hgout_pos := one_pos
      hκ_nonneg := zero_le_one
      hκ_le := le_rfl }
  refine ⟨P, τ, 0, ?_, ?_, ?_⟩
  · simpa [SelectorateCoordinationParams.wsRatio, P] using hS_gt
  · unfold destabilizationPressure aspirantSurplus
    simp only [P, sub_zero, one_mul, max_eq_left hτ.le, le_rfl]
  · unfold SelectorateCoordinationParams.defectionPayoff
      SelectorateCoordinationParams.effectiveDefectionProb
    simp only [P, one_mul, mul_one]
    linarith

/-- **Operational diagnostic signature (`CounterEliteCoordinationSignature`):**
A regime sits in the structural-demographic-vulnerable counter-elite phase iff its ex-ante
coordination capacity `κ` exceeds the loyalty-breakdown threshold AND `κ A` meets or exceeds the
destabilization threshold `τ`. -/
def CounterEliteCoordinationSignature (P : SelectorateCoordinationParams) (C E τ : ℝ) : Prop :=
  (P.g_in / P.g_out - P.wsRatio) / (1 - P.wsRatio) < P.κ ∧
  τ ≤ destabilizationPressure P.κ C E

theorem counter_elite_phase_exhibits_signature (P : SelectorateCoordinationParams)
    (C E τ : ℝ) (hbreak : P.g_in < P.defectionPayoff)
    (hpress : τ ≤ destabilizationPressure P.κ C E) :
    CounterEliteCoordinationSignature P C E τ :=
  ⟨(P.coordination_breaks_loyalty_norm).mp hbreak, hpress⟩

end

end Games.Papers.ReplacementPoolOrganizes

#print axioms Games.Papers.ReplacementPoolOrganizes.SelectorateCoordinationParams.wsRatio_bounds
#print axioms Games.Papers.ReplacementPoolOrganizes.SelectorateCoordinationParams.loyalty_norm_under_substitutability
#print axioms Games.Papers.ReplacementPoolOrganizes.SelectorateCoordinationParams.deeper_pool_lowers_retention_rent
#print axioms Games.Papers.ReplacementPoolOrganizes.SelectorateCoordinationParams.coordination_breaks_loyalty_norm
#print axioms Games.Papers.ReplacementPoolOrganizes.destabilization_corner_regimes
#print axioms Games.Papers.ReplacementPoolOrganizes.low_WS_high_kA_simultaneously_feasible
#print axioms Games.Papers.ReplacementPoolOrganizes.counter_elite_phase_exhibits_signature
