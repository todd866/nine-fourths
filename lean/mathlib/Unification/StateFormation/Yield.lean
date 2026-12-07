/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# State formation: short-run extraction vs. sustainable yield

A complexity reservoir `C` (the high-dimensional activity of individuals)
regenerates logistically at rate `r * C * (1 - C / K)`. Individuals holding
extracting roles operate a legible layer of tightness `τ ≥ 0` (census, tax,
money, finance), extracting flow `Y(τ, C) = τ * C` and converting a fraction
`η > 0` of that flow into concentrated stock `M` (monuments, cities, armies)
that depreciates at rate `δ > 0`:

  dC/dt = r * C * (1 - C / K) - τ * C
  dM/dt = η * τ * C - δ * M.

This is the Schaefer (1954) / Gordon (1954) surplus-production geometry read
on a social complexity reservoir.

## What is proved

1. **Short-run incentive (`shortRunYield_strictMono`, `shortRunStockDrift_strictMono`):**
   At any fixed positive reservoir `C > 0`, tightening `τ` strictly raises
   instantaneous extracted flow `τ * C` and the instantaneous rate of
   concentrated stock accumulation `η * τ * C - δ * M`.
2. **Equilibrium reservoir depletion (`eqReservoir_strictAnti`, `netDrift_neg_of_ge_r`):**
   For `0 ≤ τ < r`, the unique positive reservoir equilibrium is
   `C*(τ) = K * (1 - τ / r)`, which is strictly decreasing in `τ`. For `τ ≥ r`,
   net reservoir drift is strictly negative at every `C > 0`.
3. **Hump-shaped sustainable yield (`eqYield_eq_quadratic`, `eqYield_le_msy`,
   `eqYield_strictMono_below_msy`, `eqYield_strictAnti_above_msy`):**
   Equilibrium extracted flow `Y*(τ) = τ * C*(τ)` attains its unique global
   maximum `r * K / 4` at `τ_MSY = r / 2` (where `C*(τ_MSY) = K / 2`). Below
   `τ_MSY`, tighter extraction raises sustainable yield; above `τ_MSY`, tighter
   extraction lowers both sustainable yield and equilibrium concentrated stock
   `M*(τ) = (η / δ) * Y*(τ)`.
4. **Short-run vs. long-run reversal (`shortRun_vs_longRun_reversal`):**
   Starting at equilibrium `C*(τ₁)` with `τ_MSY ≤ τ₁ < τ₂ < r`, tightening from
   `τ₁` to `τ₂` strictly increases short-run extraction while strictly reducing
   the new equilibrium reservoir, sustainable yield, and equilibrium stock.
5. **Scope counterexample (`feedback_eqYield_strictMono`):**
   If tightening the legible layer accelerates reservoir regeneration at rate
   `r(τ) = r₀ + α * τ` with `α > 1` (legibility feeding back into `C` faster
   than it draws), then the interior equilibrium stays bounded above
   `K * (1 - 1 / α) > 0` and sustainable yield rises strictly for all `τ ≥ 0`
   with no downturn.
-/

namespace Unification.StateFormation.Yield

noncomputable section

/-- Logistic regeneration parameters for the complexity reservoir `C`. -/
structure LogisticReservoir where
  /-- Intrinsic regeneration rate of the reservoir. -/
  r : ℝ
  /-- Unextracted carrying capacity of the reservoir. -/
  K : ℝ
  hr : 0 < r
  hK : 0 < K

/-- Conversion parameters from extracted flow into concentrated stock `M`
(monuments, cities, armies). -/
structure StockConversion where
  /-- Conversion efficiency from extracted flow into stock `M`. -/
  η : ℝ
  /-- Depreciation / maintenance rate of stock `M`. -/
  δ : ℝ
  hη : 0 < η
  hδ : 0 < δ

/-- Logistic regeneration rate `r * C * (1 - C / K)` of the reservoir `C`. -/
def LogisticReservoir.regen (p : LogisticReservoir) (C : ℝ) : ℝ :=
  p.r * C * (1 - C / p.K)

/-- Instantaneous (short-run) extracted flow at tightness `τ` and reservoir `C`. -/
def shortRunYield (τ C : ℝ) : ℝ :=
  τ * C

/-- Net drift `dC/dt = r * C * (1 - C / K) - τ * C` of the reservoir. -/
def LogisticReservoir.netDrift (p : LogisticReservoir) (τ C : ℝ) : ℝ :=
  p.regen C - shortRunYield τ C

/-- Instantaneous drift `dM/dt = η * τ * C - δ * M` of concentrated stock `M`. -/
def StockConversion.stockDrift (s : StockConversion) (τ C M : ℝ) : ℝ :=
  s.η * shortRunYield τ C - s.δ * M

/-- Positive-branch reservoir equilibrium `C*(τ) = K * (1 - τ / r)`.
Physically positive for `τ < r`; past `τ = r`, the reservoir collapses to `0`. -/
def LogisticReservoir.eqReservoir (p : LogisticReservoir) (τ : ℝ) : ℝ :=
  p.K * (1 - τ / p.r)

/-- Equilibrium extracted flow (sustainable yield) `Y*(τ) = τ * C*(τ)` on the
interior branch `0 ≤ τ ≤ r`. -/
def LogisticReservoir.eqYield (p : LogisticReservoir) (τ : ℝ) : ℝ :=
  shortRunYield τ (p.eqReservoir τ)

/-- Equilibrium concentrated stock `M*(τ) = (η / δ) * Y*(τ)` solving `dM/dt = 0`. -/
def eqStock (p : LogisticReservoir) (s : StockConversion) (τ : ℝ) : ℝ :=
  (s.η / s.δ) * p.eqYield τ

/-- Maximum-sustainable-yield tightness `τ_MSY = r / 2`. -/
def LogisticReservoir.tauMSY (p : LogisticReservoir) : ℝ :=
  p.r / 2

/-- Maximum sustainable yield `Y_MSY = r * K / 4`. -/
def LogisticReservoir.msy (p : LogisticReservoir) : ℝ :=
  p.r * p.K / 4

/-! ### Part (a): Short-run output rises with tightness at fixed reservoir -/

/-- At fixed positive reservoir `C`, tightening `τ` strictly raises short-run
extracted output. -/
theorem shortRunYield_strictMono {C : ℝ} (hC : 0 < C) :
    StrictMono (fun τ => shortRunYield τ C) := by
  intro τ₁ τ₂ hτ
  unfold shortRunYield
  exact mul_lt_mul_of_pos_right hτ hC

/-- At fixed positive reservoir `C` and fixed stock `M`, tightening `τ` strictly
raises the rate of concentrated stock accumulation `dM/dt`. -/
theorem shortRunStockDrift_strictMono (s : StockConversion) {C : ℝ} (hC : 0 < C) (M : ℝ) :
    StrictMono (fun τ => s.stockDrift τ C M) := by
  intro τ₁ τ₂ hτ
  unfold StockConversion.stockDrift shortRunYield
  have h1 : s.η * (τ₁ * C) < s.η * (τ₂ * C) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hτ hC) s.hη
  linarith

/-! ### Reservoir equilibrium and monotone depletion -/

/-- Factored form of the net reservoir drift:
`dC/dt = (r / K) * C * (C*(τ) - C)`. -/
theorem netDrift_eq_factored (p : LogisticReservoir) (τ C : ℝ) :
    p.netDrift τ C = (p.r / p.K) * C * (p.eqReservoir τ - C) := by
  unfold LogisticReservoir.netDrift LogisticReservoir.regen shortRunYield
    LogisticReservoir.eqReservoir
  have hr : p.r ≠ 0 := ne_of_gt p.hr
  have hK : p.K ≠ 0 := ne_of_gt p.hK
  field_simp [hr, hK]
  ring

/-- For `C > 0`, `C` is a reservoir equilibrium iff `C = C*(τ)`. -/
theorem netDrift_eq_zero_iff (p : LogisticReservoir) (τ : ℝ) {C : ℝ} (hC : 0 < C) :
    p.netDrift τ C = 0 ↔ C = p.eqReservoir τ := by
  rw [netDrift_eq_factored]
  have hcoeff : 0 < (p.r / p.K) * C := mul_pos (div_pos p.hr p.hK) hC
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | hdiff
    · exact absurd h0 (ne_of_gt hcoeff)
    · linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- The interior reservoir equilibrium is strictly positive iff `τ < r`. -/
theorem eqReservoir_pos_iff (p : LogisticReservoir) (τ : ℝ) :
    0 < p.eqReservoir τ ↔ τ < p.r := by
  unfold LogisticReservoir.eqReservoir
  have hK := p.hK
  have hr := p.hr
  constructor
  · intro h
    have h1 : 0 < 1 - τ / p.r := by nlinarith
    have h2 : τ / p.r < 1 := by linarith
    exact (div_lt_one hr).mp h2
  · intro h
    have h2 : τ / p.r < 1 := (div_lt_one hr).mpr h
    nlinarith

/-- Equilibrium concentrated stock solves `dM/dt = 0` at `(τ, C*(τ))`. -/
theorem stockDrift_eq_zero_at_eq (p : LogisticReservoir) (s : StockConversion) (τ : ℝ) :
    s.stockDrift τ (p.eqReservoir τ) (eqStock p s τ) = 0 := by
  unfold StockConversion.stockDrift eqStock LogisticReservoir.eqYield
  have hδ : s.δ ≠ 0 := ne_of_gt s.hδ
  field_simp [hδ]
  ring

/-- Tighter extraction strictly lowers the equilibrium complexity reservoir. -/
theorem eqReservoir_strictAnti (p : LogisticReservoir) :
    StrictAnti p.eqReservoir := by
  intro τ₁ τ₂ hτ
  unfold LogisticReservoir.eqReservoir
  have hdiv : τ₁ / p.r < τ₂ / p.r := div_lt_div_of_pos_right hτ p.hr
  have hsub : 1 - τ₂ / p.r < 1 - τ₁ / p.r := by linarith
  exact mul_lt_mul_of_pos_left hsub p.hK

/-- When extraction tightness reaches or exceeds the intrinsic regeneration rate
(`τ ≥ r`), net reservoir drift is strictly negative for every `C > 0`. -/
theorem netDrift_neg_of_ge_r (p : LogisticReservoir) {τ C : ℝ} (hτ : p.r ≤ τ) (hC : 0 < C) :
    p.netDrift τ C < 0 := by
  rw [netDrift_eq_factored]
  have hcoeff : 0 < (p.r / p.K) * C := mul_pos (div_pos p.hr p.hK) hC
  have heq : p.eqReservoir τ ≤ 0 := by
    unfold LogisticReservoir.eqReservoir
    have h1 : 1 ≤ τ / p.r := (one_le_div p.hr).mpr hτ
    nlinarith [p.hK]
  have hdiff : p.eqReservoir τ - C < 0 := by linarith
  exact mul_neg_of_pos_of_neg hcoeff hdiff

/-- At `τ_MSY = r / 2`, the equilibrium reservoir sits at half carrying capacity. -/
theorem eqReservoir_at_tauMSY (p : LogisticReservoir) :
    p.eqReservoir p.tauMSY = p.K / 2 := by
  unfold LogisticReservoir.eqReservoir LogisticReservoir.tauMSY
  have hr : p.r ≠ 0 := ne_of_gt p.hr
  field_simp [hr]
  ring

/-! ### Part (b): Sustainable yield is hump-shaped in tightness `τ` -/

/-- Exact completing-the-square identity for sustainable yield:
`Y*(τ) = r * K / 4 - (K / r) * (τ - r / 2)^2`. -/
theorem eqYield_eq_quadratic (p : LogisticReservoir) (τ : ℝ) :
    p.eqYield τ = p.msy - (p.K / p.r) * (τ - p.tauMSY) ^ 2 := by
  unfold LogisticReservoir.eqYield shortRunYield LogisticReservoir.eqReservoir
    LogisticReservoir.msy LogisticReservoir.tauMSY
  have hr : p.r ≠ 0 := ne_of_gt p.hr
  field_simp [hr]
  ring

/-- `Y*(τ)` never exceeds `Y_MSY = r * K / 4`. -/
theorem eqYield_le_msy (p : LogisticReservoir) (τ : ℝ) :
    p.eqYield τ ≤ p.msy := by
  rw [eqYield_eq_quadratic]
  have hnonneg : 0 ≤ (p.K / p.r) * (τ - p.tauMSY) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos p.hK p.hr)) (sq_nonneg _)
  linarith

/-- Sustainable yield attains `Y_MSY` if and only if `τ = τ_MSY`. -/
theorem eqYield_eq_msy_iff (p : LogisticReservoir) (τ : ℝ) :
    p.eqYield τ = p.msy ↔ τ = p.tauMSY := by
  rw [eqYield_eq_quadratic]
  have hKr : 0 < p.K / p.r := div_pos p.hK p.hr
  constructor
  · intro h
    have hmul : (p.K / p.r) * (τ - p.tauMSY) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | hsq
    · exact absurd h0 (ne_of_gt hKr)
    · have hdiff : τ - p.tauMSY = 0 := sq_eq_zero_iff.mp hsq
      linarith
  · intro h
    rw [h, sub_self, zero_pow (by norm_num), mul_zero, sub_zero]

/-- Below `τ_MSY`, tighter extraction strictly raises sustainable yield. -/
theorem eqYield_strictMono_below_msy (p : LogisticReservoir)
    {τ₁ τ₂ : ℝ} (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ p.tauMSY) :
    p.eqYield τ₁ < p.eqYield τ₂ := by
  rw [eqYield_eq_quadratic, eqYield_eq_quadratic]
  have hKr : 0 < p.K / p.r := div_pos p.hK p.hr
  have hsq : (τ₂ - p.tauMSY) ^ 2 < (τ₁ - p.tauMSY) ^ 2 := by
    nlinarith
  nlinarith

/-- Above `τ_MSY`, tighter extraction strictly lowers sustainable yield. -/
theorem eqYield_strictAnti_above_msy (p : LogisticReservoir)
    {τ₁ τ₂ : ℝ} (h1 : p.tauMSY ≤ τ₁) (h12 : τ₁ < τ₂) :
    p.eqYield τ₂ < p.eqYield τ₁ := by
  rw [eqYield_eq_quadratic, eqYield_eq_quadratic]
  have hKr : 0 < p.K / p.r := div_pos p.hK p.hr
  have hsq : (τ₁ - p.tauMSY) ^ 2 < (τ₂ - p.tauMSY) ^ 2 := by
    nlinarith
  nlinarith

/-- Above `τ_MSY`, tighter extraction strictly lowers equilibrium concentrated
stock `M*(τ)`. -/
theorem eqStock_strictAnti_above_msy (p : LogisticReservoir) (s : StockConversion)
    {τ₁ τ₂ : ℝ} (h1 : p.tauMSY ≤ τ₁) (h12 : τ₁ < τ₂) :
    eqStock p s τ₂ < eqStock p s τ₁ := by
  unfold eqStock
  exact mul_lt_mul_of_pos_left (eqYield_strictAnti_above_msy p h1 h12) (div_pos s.hη s.hδ)

/-- **Short-run vs. long-run reversal past `τ_MSY`.**
Starting at equilibrium `C*(τ₁)` with `τ_MSY ≤ τ₁ < τ₂ < r`, tightening the
legible layer from `τ₁` to `τ₂` strictly increases instantaneous extracted
output at the pre-tightening reservoir, while strictly lowering the new
equilibrium reservoir, the new sustainable yield, and the new equilibrium
concentrated stock. -/
theorem shortRun_vs_longRun_reversal (p : LogisticReservoir) (s : StockConversion)
    {τ₁ τ₂ : ℝ} (h1 : p.tauMSY ≤ τ₁) (h12 : τ₁ < τ₂) (h2r : τ₂ < p.r) :
    shortRunYield τ₁ (p.eqReservoir τ₁) < shortRunYield τ₂ (p.eqReservoir τ₁) ∧
    0 < p.eqReservoir τ₂ ∧
    p.eqReservoir τ₂ < p.eqReservoir τ₁ ∧
    p.eqYield τ₂ < p.eqYield τ₁ ∧
    eqStock p s τ₂ < eqStock p s τ₁ := by
  have hC1pos : 0 < p.eqReservoir τ₁ := (eqReservoir_pos_iff p τ₁).mpr (lt_trans h12 h2r)
  have hC2pos : 0 < p.eqReservoir τ₂ := (eqReservoir_pos_iff p τ₂).mpr h2r
  exact ⟨shortRunYield_strictMono hC1pos h12, hC2pos, eqReservoir_strictAnti p h12,
    eqYield_strictAnti_above_msy p h1 h12, eqStock_strictAnti_above_msy p s h1 h12⟩

/-! ### Scope counterexample: regeneration rising with legibility -/

/-- Counterexample reservoir where tightening the legible layer raises the
regeneration rate linearly as `r(τ) = r₀ + α * τ`. -/
def feedbackEqReservoir (r₀ α K τ : ℝ) : ℝ :=
  K * (1 - τ / (r₀ + α * τ))

/-- Equilibrium yield under legibility-boosted regeneration `r(τ) = r₀ + α * τ`. -/
def feedbackEqYield (r₀ α K τ : ℝ) : ℝ :=
  τ * feedbackEqReservoir r₀ α K τ

/-- When legibility feeds back into reservoir regeneration faster than extraction
(`α > 1`), the equilibrium reservoir stays bounded strictly above `K * (1 - 1 / α) > 0`
for all `τ ≥ 0`. -/
theorem feedback_eqReservoir_lower_bound {r₀ α K τ : ℝ}
    (hr₀ : 0 < r₀) (hα : 1 < α) (hK : 0 < K) (hτ : 0 ≤ τ) :
    K * (1 - 1 / α) < feedbackEqReservoir r₀ α K τ := by
  unfold feedbackEqReservoir
  have hαpos : 0 < α := by linarith
  have hden : 0 < r₀ + α * τ := by nlinarith
  have hfrac : τ / (r₀ + α * τ) < 1 / α := by
    rw [div_lt_div_iff₀ hden hαpos]
    nlinarith
  nlinarith

/-- **Counterexample to hump-shaped sustainable yield:** when legibility boosts
regeneration as `r(τ) = r₀ + α * τ` with `α > 1`, equilibrium yield is strictly
increasing for all `τ ≥ 0` — there is no `τ_MSY` downturn. -/
theorem feedback_eqYield_strictMono {r₀ α K : ℝ}
    (hr₀ : 0 < r₀) (hα : 1 < α) (hK : 0 < K)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (h12 : τ₁ < τ₂) :
    feedbackEqYield r₀ α K τ₁ < feedbackEqYield r₀ α K τ₂ := by
  unfold feedbackEqYield feedbackEqReservoir
  have hτ₂ : 0 < τ₂ := by linarith
  have hden₁ : 0 < r₀ + α * τ₁ := by nlinarith
  have hden₂ : 0 < r₀ + α * τ₂ := by nlinarith
  have hdiff :
      τ₂ * (K * (1 - τ₂ / (r₀ + α * τ₂))) - τ₁ * (K * (1 - τ₁ / (r₀ + α * τ₁))) =
      K * (τ₂ - τ₁) *
        (r₀ ^ 2 + r₀ * (α - 1) * (τ₁ + τ₂) + α * (α - 1) * τ₁ * τ₂) /
        ((r₀ + α * τ₁) * (r₀ + α * τ₂)) := by
    have hd1 : r₀ + α * τ₁ ≠ 0 := ne_of_gt hden₁
    have hd2 : r₀ + α * τ₂ ≠ 0 := ne_of_gt hden₂
    field_simp [hd1, hd2]
    ring
  have hnum : 0 < K * (τ₂ - τ₁) *
      (r₀ ^ 2 + r₀ * (α - 1) * (τ₁ + τ₂) + α * (α - 1) * τ₁ * τ₂) := by
    have hKdiff : 0 < K * (τ₂ - τ₁) := mul_pos hK (by linarith)
    have hpoly : 0 < r₀ ^ 2 + r₀ * (α - 1) * (τ₁ + τ₂) + α * (α - 1) * τ₁ * τ₂ := by
      have h1 : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀
      have hα1 : 0 ≤ α - 1 := by linarith
      have hα0 : 0 ≤ α := by linarith
      have hsum : 0 ≤ τ₁ + τ₂ := by linarith
      have h2 : 0 ≤ r₀ * (α - 1) * (τ₁ + τ₂) := by positivity
      have h3 : 0 ≤ α * (α - 1) * τ₁ * τ₂ := by positivity
      linarith
    exact mul_pos hKdiff hpoly
  have hpos : 0 < τ₂ * (K * (1 - τ₂ / (r₀ + α * τ₂))) -
      τ₁ * (K * (1 - τ₁ / (r₀ + α * τ₁))) := by
    rw [hdiff]
    exact div_pos hnum (mul_pos hden₁ hden₂)
  linarith

end

end Unification.StateFormation.Yield

#print axioms Unification.StateFormation.Yield.shortRunYield_strictMono
#print axioms Unification.StateFormation.Yield.shortRunStockDrift_strictMono
#print axioms Unification.StateFormation.Yield.eqReservoir_strictAnti
#print axioms Unification.StateFormation.Yield.eqYield_eq_quadratic
#print axioms Unification.StateFormation.Yield.eqYield_le_msy
#print axioms Unification.StateFormation.Yield.eqYield_strictMono_below_msy
#print axioms Unification.StateFormation.Yield.eqYield_strictAnti_above_msy
#print axioms Unification.StateFormation.Yield.shortRun_vs_longRun_reversal
#print axioms Unification.StateFormation.Yield.feedback_eqYield_strictMono
