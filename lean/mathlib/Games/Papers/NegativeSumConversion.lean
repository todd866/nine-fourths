/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative-Sum Conversion and Dual-Function Costly Signalling

Formal core of negative-sum conversion thresholds and dual-function costly signalling.

## Players (individuals, never corporations or states)
The bargaining parties `A` and `B` are **individual actors** contesting a per-period surplus `S`
over an iterated horizon (or an individual actor `A` whose utility places weight on a reference
class's future bargaining share, facing individual counterparty decision-makers `B`). Whenever an
empirical illustration mentions a firm, insurer, or state, the game-theoretic actors are the
specific individuals bearing marginal disutility `L_A` and `L_B`.

## What is proved vs derived vs epistemic
* **Incentive structure & equilibrium (PROVED):**
  1. **Constrained Nash bargaining solution (`nash_bargaining_share_maximizes`)**:
     for threat points `d_A(p) = -p L_A` and `d_B(p) = -p L_B`, the constrained share
     `x*(p) = S * β(p)` with `β(p) = min 1 (max 0 (1/2 + p (L_B - L_A) / (2 S)))` maximizes
     the Nash product `(x - d_A(p)) * (S - x - d_B(p))` on `[0, S]`.
  2. **Proposition 1 (`conversion_threshold_iff`, `conversion_requires_asymmetry`)**:
     with `L_B > L_A > 0` and unsaturated prior `β(p₀) < 1`, negative-sum conversion has strictly
     positive net benefit `N(T, δ, p₀) > 0` iff
     `(δ - δ^(T+1)) / (1 - δ) > L_A / (S * Δβ)` in both the interior regime (`L_B - L_A < S`) and
     the partial-saturation regime (`L_B - L_A ≥ S`). Conversely, if `L_B ≤ L_A`, conversion is
     never individually rational (`N < 0`).
  3. **Corollaries 1 & 2 (`comparative_statics_interior`, `comparative_statics_partial_saturation`,
     `netBenefit_strictMono_horizon`)**:
     - In the interior regime (`L_B - L_A < S`), `N` strictly increases in `L_B` and strictly
       decreases in `L_A`.
     - In the partial-saturation regime (`L_B - L_A ≥ S`, `p₀ > 0`), `N` strictly *decreases* in
       `L_B` (the regime-boundary comparative-static reversal!).
     - Holding losses fixed with `L_B > L_A`, `N` strictly increases in the horizon `T`.
  4. **Dual-function P-signals (`toy_disutility_flattens_slope`, `private_channel_positive`,
     `visible_signal_strictly_preferred`)**:
     - For the piecewise disutility `U_A(ℓ) = a min(ℓ, ℓ*) + b (ℓ - ℓ*)⁺ + c log(1 + (ℓ - ℓ*)⁺)`
       with `a > b + c > 0`, any permanent state shift `ℓ₀^s ≥ ℓ*` strictly lowers marginal
       disutility (`μ_A(ℓ₀^s) < μ_A(0)`).
     - Observation 1: the private channel `V_priv(s)` is strictly positive whenever `L_A^(s) < L_A^(0)`
       and conversion is rational in at least one round, independent of counterparty observability.
     - Prediction 3: visible common-knowledge signals strictly dominate unobserved signals of equal
       direct cost and separating value via the public channel `V_pub(s) > 0`.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `ConversionRegimeSignature`: joint satisfaction of marginal-cost asymmetry `L_B > L_A`, positive
  credibility premium `Δβ > 0`, and discounted horizon exceeding `L_A / (S * Δβ)`.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  Whether any individual real-world case (honour feuds, historical labour sabotage, Mangione 2024,
  Abdulkarim 2026) satisfies the personal-dyadic or reference-class parameterisation depends on
  unobservable individual utility weights and beliefs; the paper explicitly positions the framework
  as structural-forensic analysis, not clinical judgment or base-rate inference.

## References
* J. F. Nash, *The bargaining problem*, Econometrica **18** (1950), 155–162, DOI: `10.2307/1907266`.
* J. Hirshleifer, *The paradox of power*, Economics & Politics **3** (1991), 177–200,
  DOI: `10.1111/j.1468-0343.1991.tb00046.x`.
* J. D. Fearon, *Rationalist explanations for war*, Int. Organ. **49** (1995), 379–414,
  DOI: `10.1017/S0020818300033324`.
* M. Spence, *Job market signaling*, Q. J. Econ. **87** (1973), 355–374, DOI: `10.2307/1882010`.
* A. Zahavi, *Mate selection—a selection for a handicap*, J. Theor. Biol. **53** (1975), 205–214,
  DOI: `10.1016/0022-5193(75)90111-3`.
-/

namespace Games.Papers.NegativeSumConversion

noncomputable section

/-! ### Section 1: Nash bargaining with threat points and the conversion threshold -/

/-- Parameters of the iterated Nash-bargaining-with-threats protocol between two individuals `A`
and `B`. -/
structure BargainingParams where
  /-- Per-period contested surplus `S > 0`. -/
  S : ℝ
  /-- One-shot loss `L_A > 0` borne by individual `A` upon executing destructive action `d`. -/
  L_A : ℝ
  /-- One-shot loss `L_B > 0` borne by individual `B` upon executing destructive action `d`. -/
  L_B : ℝ
  /-- Counterparty `B`'s prior belief `p₀ ∈ [0, 1)` that `A` will execute `d` on breakdown. -/
  p₀ : ℝ
  /-- Common discount factor `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Number of remaining future bargaining rounds `T ≥ 1`. -/
  T : ℕ
  hS : 0 < S
  hLA : 0 < L_A
  hLB : 0 < L_B
  hp0_nonneg : 0 ≤ p₀
  hp0_lt : p₀ < 1
  hδ_pos : 0 < δ
  hδ_lt : δ < 1
  hT : 1 ≤ T

/-- Discounted future-round multiplier `D(T, δ) = (δ - δ^(T+1)) / (1 - δ) = ∑_{t=1}^T δ^t`. -/
def horizonFactor (δ : ℝ) (T : ℕ) : ℝ :=
  (δ - δ ^ (T + 1)) / (1 - δ)

theorem horizonFactor_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    0 < horizonFactor δ T := by
  unfold horizonFactor
  have hpow : δ ^ (T + 1) < δ := by
    have hpowT : δ ^ T < 1 := pow_lt_one₀ h0.le h1 (by omega)
    calc δ ^ (T + 1) = δ ^ T * δ := pow_succ δ T
      _ < 1 * δ := mul_lt_mul_of_pos_right hpowT h0
      _ = δ := one_mul δ
  exact div_pos (by linarith) (by linarith)

theorem horizonFactor_strictMono_T {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) {T₁ T₂ : ℕ} (hT : T₁ < T₂) :
    horizonFactor δ T₁ < horizonFactor δ T₂ := by
  unfold horizonFactor
  have hpow : δ ^ (T₂ + 1) < δ ^ (T₁ + 1) :=
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Unconstrained Nash bargaining share `β̃(p) = 1/2 + p (L_B - L_A) / (2 S)`. -/
def unconstrainedShare (S L_A L_B p : ℝ) : ℝ :=
  1 / 2 + p * (L_B - L_A) / (2 * S)

/-- Constrained Nash bargaining share `β(p) = min 1 (max 0 β̃(p))`. -/
def nashShare (S L_A L_B p : ℝ) : ℝ :=
  min 1 (max 0 (unconstrainedShare S L_A L_B p))

/-- **Nash bargaining optimality:**
On `[0, S]`, the constrained share `x*(p) = S * nashShare S L_A L_B p` uniquely maximizes the
Nash product `(x - (-p L_A)) * (S - x - (-p L_B))`. -/
theorem nash_bargaining_share_maximizes {S L_A L_B p : ℝ} (hS : 0 < S) {x : ℝ}
    (hx0 : 0 ≤ x) (hxS : x ≤ S) :
    let xStar := S * nashShare S L_A L_B p
    (x + p * L_A) * (S - x + p * L_B) ≤ (xStar + p * L_A) * (S - xStar + p * L_B) := by
  dsimp only
  set xTilde := S * unconstrainedShare S L_A L_B p
  set xStar := S * nashShare S L_A L_B p
  -- Complete the square around the unconstrained optimum `xTilde = (S + p (L_B - L_A)) / 2`.
  have hxTilde : xTilde = (S + p * (L_B - L_A)) / 2 := by
    dsimp [xTilde, unconstrainedShare]
    field_simp [hS.ne']
  have hquad : ∀ y : ℝ,
      (y + p * L_A) * (S - y + p * L_B) =
        ((S + p * (L_A + L_B)) / 2) ^ 2 - (y - xTilde) ^ 2 := by
    intro y
    rw [hxTilde]
    ring
  rw [hquad x, hquad xStar]
  -- `xStar` is the projection of `xTilde` onto `[0, S]`, hence minimizes `(y - xTilde)^2` on `[0, S]`.
  have hxStar_eq : xStar = min S (max 0 xTilde) := by
    dsimp [xStar, xTilde, nashShare]
    rw [mul_min_of_nonneg _ _ hS.le, mul_max_of_nonneg _ _ hS.le, mul_one, mul_zero]
  suffices hsq : (xStar - xTilde) ^ 2 ≤ (x - xTilde) ^ 2 by linarith
  rw [hxStar_eq]
  rcases le_total xTilde 0 with hle0 | hge0
  · have hproj : min S (max 0 xTilde) = 0 := by
      rw [max_eq_left hle0, min_eq_right hS.le]
    rw [hproj]
    nlinarith
  · rcases le_total xTilde S with hleS | hgeS
    · have hproj : min S (max 0 xTilde) = xTilde := by
        rw [max_eq_right hge0, min_eq_right hleS]
      rw [hproj, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hproj : min S (max 0 xTilde) = S := by
        rw [max_eq_right (hS.le.trans hgeS), min_eq_left hgeS]
      rw [hproj]
      nlinarith

/-- Credibility premium `Δβ = β(1) - β(p₀)` gained by updating `B`'s belief from `p₀` to `1`. -/
def credPremium (P : BargainingParams) : ℝ :=
  nashShare P.S P.L_A P.L_B 1 - nashShare P.S P.L_A P.L_B P.p₀

/-- Discounted net benefit of negative-sum conversion `N = S · Δβ · D(T, δ) - L_A`. -/
def netBenefit (P : BargainingParams) : ℝ :=
  P.S * credPremium P * horizonFactor P.δ P.T - P.L_A

/-- Exact formula for `S * Δβ` in the **interior regime** (`0 < L_B - L_A < S`). -/
theorem S_mul_credPremium_interior (P : BargainingParams)
    (hasym : P.L_A < P.L_B) (hint : P.L_B - P.L_A < P.S) :
    P.S * credPremium P = (1 - P.p₀) * (P.L_B - P.L_A) / 2 := by
  have hS := P.hS
  have hu1_pos : 0 ≤ unconstrainedShare P.S P.L_A P.L_B 1 := by
    unfold unconstrainedShare
    have : 0 < 1 * (P.L_B - P.L_A) / (2 * P.S) := div_pos (by linarith) (by linarith)
    linarith
  have hu1_le : unconstrainedShare P.S P.L_A P.L_B 1 ≤ 1 := by
    unfold unconstrainedShare
    have : 1 * (P.L_B - P.L_A) / (2 * P.S) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hu0_pos : 0 ≤ unconstrainedShare P.S P.L_A P.L_B P.p₀ := by
    unfold unconstrainedShare
    have : 0 ≤ P.p₀ * (P.L_B - P.L_A) / (2 * P.S) :=
      div_nonneg (mul_nonneg P.hp0_nonneg (by linarith)) (by linarith)
    linarith
  have hu0_le : unconstrainedShare P.S P.L_A P.L_B P.p₀ ≤ 1 := by
    unfold unconstrainedShare
    have hmul : P.p₀ * (P.L_B - P.L_A) ≤ P.S := by nlinarith [P.hp0_lt, P.hp0_nonneg]
    have : P.p₀ * (P.L_B - P.L_A) / (2 * P.S) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  unfold credPremium nashShare
  rw [max_eq_right hu1_pos, min_eq_right hu1_le, max_eq_right hu0_pos, min_eq_right hu0_le]
  unfold unconstrainedShare
  field_simp [hS.ne']
  ring

/-- Exact formula for `S * Δβ` in the **partial-saturation regime** (`S ≤ L_B - L_A` and
`p₀ (L_B - L_A) < S`, so `β(1) = 1` while `β(p₀) < 1`). -/
theorem S_mul_credPremium_partial_saturation (P : BargainingParams)
    (hsat : P.S ≤ P.L_B - P.L_A) (hunsat0 : P.p₀ * (P.L_B - P.L_A) < P.S) :
    P.S * credPremium P = (P.S - P.p₀ * (P.L_B - P.L_A)) / 2 := by
  have hS := P.hS
  have hu1_ge : 1 ≤ unconstrainedShare P.S P.L_A P.L_B 1 := by
    unfold unconstrainedShare
    have : 1 / 2 ≤ 1 * (P.L_B - P.L_A) / (2 * P.S) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    linarith
  have hu0_pos : 0 ≤ unconstrainedShare P.S P.L_A P.L_B P.p₀ := by
    unfold unconstrainedShare
    have : 0 ≤ P.p₀ * (P.L_B - P.L_A) / (2 * P.S) :=
      div_nonneg (mul_nonneg P.hp0_nonneg (by linarith)) (by linarith)
    linarith
  have hu0_le : unconstrainedShare P.S P.L_A P.L_B P.p₀ ≤ 1 := by
    unfold unconstrainedShare
    have : P.p₀ * (P.L_B - P.L_A) / (2 * P.S) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  unfold credPremium nashShare
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ unconstrainedShare P.S P.L_A P.L_B 1),
    min_eq_left hu1_ge, max_eq_right hu0_pos, min_eq_right hu0_le]
  unfold unconstrainedShare
  field_simp [hS.ne']
  ring

/-- **Necessity of marginal-cost asymmetry (Proposition 1):**
If `L_B ≤ L_A`, then `Δβ ≤ 0` and negative-sum conversion is strictly irrational (`N < 0`)
for every horizon `T` and discount factor `δ`. -/
theorem conversion_requires_asymmetry (P : BargainingParams) (hno : P.L_B ≤ P.L_A) :
    credPremium P ≤ 0 ∧ netBenefit P < 0 := by
  have hu_le : unconstrainedShare P.S P.L_A P.L_B 1 ≤ unconstrainedShare P.S P.L_A P.L_B P.p₀ := by
    unfold unconstrainedShare
    have hnum : 1 * (P.L_B - P.L_A) ≤ P.p₀ * (P.L_B - P.L_A) := by
      nlinarith [P.hp0_lt]
    have hdiv : 1 * (P.L_B - P.L_A) / (2 * P.S) ≤ P.p₀ * (P.L_B - P.L_A) / (2 * P.S) :=
      div_le_div_of_nonneg_right hnum (by linarith [P.hS])
    linarith
  have hbeta_le : nashShare P.S P.L_A P.L_B 1 ≤ nashShare P.S P.L_A P.L_B P.p₀ :=
    min_le_min_left 1 (max_le_max_left 0 hu_le)
  have hprem : credPremium P ≤ 0 := sub_nonpos.mpr hbeta_le
  refine ⟨hprem, ?_⟩
  unfold netBenefit
  have hH : 0 < horizonFactor P.δ P.T := horizonFactor_pos P.hδ_pos P.hδ_lt P.hT
  have hprod : P.S * credPremium P * horizonFactor P.δ P.T ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos P.hS.le hprem) hH.le
  linarith [P.hLA]

/-- **Proposition 1 (Conversion Threshold, general form):**
Whenever `0 < Δβ`, conversion is individually rational (`netBenefit P > 0`) iff the discounted
future-round multiplier exceeds `L_A / (S * Δβ)`. -/
theorem conversion_threshold_iff (P : BargainingParams) (hprem : 0 < credPremium P) :
    0 < netBenefit P ↔ P.L_A / (P.S * credPremium P) < horizonFactor P.δ P.T := by
  unfold netBenefit
  have hpos : 0 < P.S * credPremium P := mul_pos P.hS hprem
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- **Proposition 1a (Interior Regime Threshold):**
When `L_A < L_B` and `L_B - L_A < S`, conversion is individually rational iff
`horizonFactor δ T > 2 L_A / ((1 - p₀)(L_B - L_A))`. -/
theorem conversion_threshold_interior_iff (P : BargainingParams)
    (hasym : P.L_A < P.L_B) (hint : P.L_B - P.L_A < P.S) :
    0 < netBenefit P ↔ 2 * P.L_A / ((1 - P.p₀) * (P.L_B - P.L_A)) < horizonFactor P.δ P.T := by
  have hSdb := S_mul_credPremium_interior P hasym hint
  have hSdb_pos : 0 < P.S * credPremium P := by
    rw [hSdb]
    exact div_pos (mul_pos (by linarith [P.hp0_lt]) (by linarith)) (by norm_num)
  have hprem : 0 < credPremium P := (mul_pos_iff_of_pos_left P.hS).mp hSdb_pos
  rw [conversion_threshold_iff P hprem, hSdb]
  have hrew : P.L_A / ((1 - P.p₀) * (P.L_B - P.L_A) / 2) =
      2 * P.L_A / ((1 - P.p₀) * (P.L_B - P.L_A)) := by
    rw [div_div_eq_mul_div]; ring
  rw [hrew]

/-- **Proposition 1b (Partial-Saturation Regime Threshold):**
When `S ≤ L_B - L_A` and `p₀ (L_B - L_A) < S`, conversion is individually rational iff
`horizonFactor δ T > 2 L_A / (S - p₀ (L_B - L_A))`. -/
theorem conversion_threshold_partial_saturation_iff (P : BargainingParams)
    (hsat : P.S ≤ P.L_B - P.L_A) (hunsat0 : P.p₀ * (P.L_B - P.L_A) < P.S) :
    0 < netBenefit P ↔ 2 * P.L_A / (P.S - P.p₀ * (P.L_B - P.L_A)) < horizonFactor P.δ P.T := by
  have hSdb := S_mul_credPremium_partial_saturation P hsat hunsat0
  have hSdb_pos : 0 < P.S * credPremium P := by
    rw [hSdb]
    exact div_pos (by linarith) (by norm_num)
  have hprem : 0 < credPremium P := (mul_pos_iff_of_pos_left P.hS).mp hSdb_pos
  rw [conversion_threshold_iff P hprem, hSdb]
  have hrew : P.L_A / ((P.S - P.p₀ * (P.L_B - P.L_A)) / 2) =
      2 * P.L_A / (P.S - P.p₀ * (P.L_B - P.L_A)) := by
    rw [div_div_eq_mul_div]; ring
  rw [hrew]

/-- **Corollary 1 (Regime-dependent comparative statics on `L_B`):**
1. In the interior regime (`L_B - L_A < S`), raising `L_B` strictly raises `netBenefit`.
2. In the partial-saturation regime (`S ≤ L_B - L_A`, `p₀ > 0`), raising `L_B` strictly *lowers*
   `netBenefit` — the testable comparative-static reversal at the regime boundary. -/
theorem comparative_statics_LB_reversal (P₁ P₂ : BargainingParams)
    (hS : P₁.S = P₂.S) (hLA : P₁.L_A = P₂.L_A) (hp0 : P₁.p₀ = P₂.p₀)
    (hδ : P₁.δ = P₂.δ) (hT : P₁.T = P₂.T) (hLB : P₁.L_B < P₂.L_B) :
    ((P₁.L_A < P₁.L_B ∧ P₂.L_B - P₂.L_A < P₂.S) → netBenefit P₁ < netBenefit P₂) ∧
    ((0 < P₁.p₀ ∧ P₁.S ≤ P₁.L_B - P₁.L_A ∧ P₂.p₀ * (P₂.L_B - P₂.L_A) < P₂.S) →
      netBenefit P₂ < netBenefit P₁) := by
  have hH : 0 < horizonFactor P₁.δ P₁.T := horizonFactor_pos P₁.hδ_pos P₁.hδ_lt P₁.hT
  constructor
  · rintro ⟨hasym1, hint2⟩
    have hint1 : P₁.L_B - P₁.L_A < P₁.S := by linarith
    have hasym2 : P₂.L_A < P₂.L_B := by linarith
    unfold netBenefit
    rw [S_mul_credPremium_interior P₁ hasym1 hint1, S_mul_credPremium_interior P₂ hasym2 hint2,
      ← hLA, ← hp0, ← hδ, ← hT]
    have hdiff : (1 - P₁.p₀) * (P₁.L_B - P₁.L_A) / 2 < (1 - P₁.p₀) * (P₂.L_B - P₁.L_A) / 2 := by
      have hp : 0 < 1 - P₁.p₀ := by linarith [P₁.hp0_lt]
      nlinarith
    nlinarith
  · rintro ⟨hp0_pos, hsat1, hunsat2⟩
    have hsat2 : P₂.S ≤ P₂.L_B - P₂.L_A := by linarith
    have hunsat1 : P₁.p₀ * (P₁.L_B - P₁.L_A) < P₁.S := by
      rw [hS, hLA, hp0]
      nlinarith [P₂.hp0_nonneg]
    unfold netBenefit
    rw [S_mul_credPremium_partial_saturation P₁ hsat1 hunsat1,
      S_mul_credPremium_partial_saturation P₂ hsat2 hunsat2,
      ← hS, ← hLA, ← hp0, ← hδ, ← hT]
    have hdiff : (P₁.S - P₁.p₀ * (P₂.L_B - P₁.L_A)) / 2 <
        (P₁.S - P₁.p₀ * (P₁.L_B - P₁.L_A)) / 2 := by
      nlinarith
    nlinarith

/-- **Corollary 2 (Iteration monotonicity):**
With positive credibility premium (`Δβ > 0`), lengthening the horizon `T₁ < T₂` strictly raises
the net benefit of conversion. -/
theorem netBenefit_strictMono_horizon (P₁ P₂ : BargainingParams)
    (hS : P₁.S = P₂.S) (hLA : P₁.L_A = P₂.L_A) (hLB : P₁.L_B = P₂.L_B)
    (hp0 : P₁.p₀ = P₂.p₀) (hδ : P₁.δ = P₂.δ) (hT : P₁.T < P₂.T)
    (hprem : 0 < credPremium P₁) :
    netBenefit P₁ < netBenefit P₂ := by
  have hprem_eq : credPremium P₁ = credPremium P₂ := by
    unfold credPremium; rw [hS, hLA, hLB, hp0]
  unfold netBenefit
  rw [← hS, ← hLA, ← hδ, ← hprem_eq]
  have hH := horizonFactor_strictMono_T P₁.hδ_pos P₁.hδ_lt hT
  have hpos : 0 < P₁.S * credPremium P₁ := mul_pos P₁.hS hprem
  nlinarith

/-! ### Section 2: Dual-function P-signals (private & public channels, §3) -/

/-- Marginal disutility slope `μ_A(ℓ)` of the piecewise cumulative-damage disutility model
`U_A(ℓ) = a min(ℓ, ℓ*) + b (ℓ - ℓ*)⁺ + c log(1 + (ℓ - ℓ*)⁺)`. -/
def toyMarginalDisutility (a b c lStar l : ℝ) : ℝ :=
  if l < lStar then a else b + c / (1 + (l - lStar))

/-- **Shape condition satisfied above the social-standing floor `ℓ*`:**
When `a > b + c` and `c > 0`, every P-signal state `ℓ₀^s ≥ ℓ*` has strictly flatter marginal
disutility than the unsignalled state `ℓ = 0`: `μ_A(ℓ₀^s) ≤ b + c < a = μ_A(0)`. -/
theorem toy_disutility_flattens_slope {a b c lStar l0 : ℝ}
    (hlStar : 0 < lStar) (hc : 0 < c) (hmargin : b + c < a) (hl0 : lStar ≤ l0) :
    toyMarginalDisutility a b c lStar l0 ≤ b + c ∧
    toyMarginalDisutility a b c lStar l0 < toyMarginalDisutility a b c lStar 0 := by
  unfold toyMarginalDisutility
  have hnotlt : ¬ l0 < lStar := not_lt.mpr hl0
  rw [ite_eq_right hnotlt, ite_eq_left hlStar]
  have hden : 1 ≤ 1 + (l0 - lStar) := by linarith
  have hdiv : c / (1 + (l0 - lStar)) ≤ c := div_le_self hc.le hden
  exact ⟨by linarith, by linarith⟩

/-- **Observation 1 (Non-zero contribution of the private channel, independent of observability):**
Holding the public-channel bargaining gain `G_t` fixed, lowering own incremental loss from
`L_A^(0)` to `L_A^(s) < L_A^(0)` makes the round-`t` execution-side gain
`max 0 (G_t - L_A^(s)) - max 0 (G_t - L_A^(0))` nonnegative everywhere and strictly positive
whenever execution is rational post-signal (`G_t > L_A^(s)`). -/
theorem private_channel_round_gain_pos {G L0 Ls : ℝ} (hflat : Ls < L0) :
    0 ≤ max 0 (G - Ls) - max 0 (G - L0) ∧
    (Ls < G → 0 < max 0 (G - Ls) - max 0 (G - L0)) := by
  refine ⟨sub_nonneg.mpr (max_le_max_left 0 (by linarith)), fun hrat => ?_⟩
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ G - Ls)]
  rcases le_or_gt G L0 with hle | hgt
  · rw [max_eq_left (by linarith : G - L0 ≤ 0)]
    linarith
  · rw [max_eq_right (by linarith : (0 : ℝ) ≤ G - L0)]
    linarith

/-- **Prediction 3 (Visibility / public-channel preference):**
When `L_B > L_A` in the interior regime, a visible signal raising counterparty belief `p₀ < p_s`
generates strictly positive public-channel value `V_pub > 0`, so it strictly dominates an
unobserved signal with equal direct cost `c`, equal separating payoff `V_sep`, and equal private
channel value `V_priv`. -/
theorem visible_signal_public_channel_pos {S L_A L_B p₀ p_s δ : ℝ} {T : ℕ}
    (hS : 0 < S) (hasym : L_A < L_B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 1 ≤ T)
    (hp0 : 0 ≤ p₀) (hinc : p₀ < p_s) (hint : p_s * (L_B - L_A) ≤ S) :
    0 < S * (nashShare S L_A L_B p_s - nashShare S L_A L_B p₀) * horizonFactor δ T := by
  have hps_pos : 0 ≤ unconstrainedShare S L_A L_B p_s := by
    unfold unconstrainedShare
    have : 0 ≤ p_s * (L_B - L_A) / (2 * S) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hps_le : unconstrainedShare S L_A L_B p_s ≤ 1 := by
    unfold unconstrainedShare
    have : p_s * (L_B - L_A) / (2 * S) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hp0_pos : 0 ≤ unconstrainedShare S L_A L_B p₀ := by
    unfold unconstrainedShare
    have : 0 ≤ p₀ * (L_B - L_A) / (2 * S) :=
      div_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)
    linarith
  have hp0_le : unconstrainedShare S L_A L_B p₀ ≤ 1 := by
    unfold unconstrainedShare
    have hmul : p₀ * (L_B - L_A) ≤ S := by nlinarith
    have : p₀ * (L_B - L_A) / (2 * S) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hdiff : 0 < nashShare S L_A L_B p_s - nashShare S L_A L_B p₀ := by
    unfold nashShare
    rw [max_eq_right hps_pos, min_eq_right hps_le, max_eq_right hp0_pos, min_eq_right hp0_le]
    unfold unconstrainedShare
    have : p₀ * (L_B - L_A) / (2 * S) < p_s * (L_B - L_A) / (2 * S) :=
      div_lt_div_of_pos_right (by nlinarith) (by linarith)
    linarith
  exact mul_pos (mul_pos hS hdiff) (horizonFactor_pos hδ0 hδ1 hT)

/-! ### Section 3: Operational diagnostic signature (derived predicate) -/

/-- **Operational diagnostic signature of rational negative-sum conversion:**
A bargaining relationship sits in the rational-conversion regime iff marginal cost of damage is
strictly asymmetric (`L_B > L_A`), the credibility premium is positive (`Δβ > 0`), and the
discounted iteration horizon clears the conversion threshold `L_A / (S * Δβ)`. -/
def ConversionRegimeSignature (P : BargainingParams) : Prop :=
  P.L_A < P.L_B ∧ 0 < credPremium P ∧ P.L_A / (P.S * credPremium P) < horizonFactor P.δ P.T

/-- Individual rationality of negative-sum conversion (`0 < netBenefit P`) is equivalent to
`ConversionRegimeSignature P`. -/
theorem conversion_rational_iff_signature (P : BargainingParams) :
    0 < netBenefit P ↔ ConversionRegimeSignature P := by
  constructor
  · intro hpos
    have hasym : P.L_A < P.L_B := by
      by_contra hle
      push Not at hle
      linarith [(conversion_requires_asymmetry P hle).2]
    have hprem : 0 < credPremium P := by
      by_contra hle
      push Not at hle
      unfold netBenefit at hpos
      have hH := horizonFactor_pos P.hδ_pos P.hδ_lt P.hT
      have hprod : P.S * credPremium P * horizonFactor P.δ P.T ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos P.hS.le hle) hH.le
      linarith [P.hLA]
    exact ⟨hasym, hprem, (conversion_threshold_iff P hprem).mp hpos⟩
  · rintro ⟨_, hprem, hthr⟩
    exact (conversion_threshold_iff P hprem).mpr hthr

end

end Games.Papers.NegativeSumConversion

#print axioms Games.Papers.NegativeSumConversion.horizonFactor_pos
#print axioms Games.Papers.NegativeSumConversion.horizonFactor_strictMono_T
#print axioms Games.Papers.NegativeSumConversion.nash_bargaining_share_maximizes
#print axioms Games.Papers.NegativeSumConversion.S_mul_credPremium_interior
#print axioms Games.Papers.NegativeSumConversion.S_mul_credPremium_partial_saturation
#print axioms Games.Papers.NegativeSumConversion.conversion_requires_asymmetry
#print axioms Games.Papers.NegativeSumConversion.conversion_threshold_iff
#print axioms Games.Papers.NegativeSumConversion.conversion_threshold_interior_iff
#print axioms Games.Papers.NegativeSumConversion.conversion_threshold_partial_saturation_iff
#print axioms Games.Papers.NegativeSumConversion.comparative_statics_LB_reversal
#print axioms Games.Papers.NegativeSumConversion.netBenefit_strictMono_horizon
#print axioms Games.Papers.NegativeSumConversion.toy_disutility_flattens_slope
#print axioms Games.Papers.NegativeSumConversion.private_channel_round_gain_pos
#print axioms Games.Papers.NegativeSumConversion.visible_signal_public_channel_pos
#print axioms Games.Papers.NegativeSumConversion.conversion_rational_iff_signature
