/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Meteorology.Moisture

/-!
# Steadman (1994) Apparent Temperature

This module formalises the Steadman apparent temperature with solar radiation used by the Isobar
weather core (`crates/isobar-core`, `feels` module; `web/src/lib/feels.ts`) and the Australian
Bureau of Meteorology:
```
  AT(Ta, e, ws, Q) = Ta + 0.348 · e - 0.70 · ws + 0.70 · Q / (ws + 10) - 4.25
```
where:
* `Ta` is air temperature (°C),
* `e` is water vapour pressure (hPa),
* `ws` is 10 m wind speed (m/s),
* `Q` is net radiation absorbed per unit body surface area (W/m²; in Isobar `0.1 · shortwave`,
  and `0` at night).

## Wind-speed monotonicity condition (exact derivation)

For any `0 ≤ ws₁ < ws₂`:
```
  AT(ws₂) - AT(ws₁) = -0.70 · (ws₂ - ws₁) · (1 + Q / ((ws₁ + 10) · (ws₂ + 10))).
```
Both the convective term `-0.70 · ws` and the wind-attenuated radiation term
`+0.70 · Q / (ws + 10)` decrease with `ws` whenever `Q ≥ 0`. Thus:
* `AT(ws₂) < AT(ws₁)` holds **if and only if** `-((ws₁ + 10) · (ws₂ + 10)) < Q`
  (`apparentTemp_ws_lt_iff`).
* Locally, `∂AT / ∂ws = -0.70 · (1 + Q / (ws + 10)²) < 0` iff `-(ws + 10)² < Q`
  (`hasDerivAt_apparentTemp_ws`).
* Globally on `ws ≥ 0`, `AT` is strictly decreasing in `ws` **if and only if** `-100 ≤ Q`
  (`apparentTemp_strictAntiOn_ws_iff`, sharp at `Q = -100`), and in particular for **all**
  nonnegative solar radiation `Q ≥ 0` (`apparentTemp_strictAntiOn_ws_of_nonneg`). There is no upper
  bound on positive `Q`: increasing wind always lowers `AT` when `Q ≥ 0`. Only strongly negative
  radiative cooling `Q < -100` W/m² can locally reverse the sign at low wind speeds
  (`apparentTemp_ws_gt_of_lt_neg_prod`).

## Main results

1. `apparentTemp_strictMono_Ta`: `AT` is strictly increasing in air temperature `Ta`.
2. `apparentTemp_strictMono_e`: `AT` is strictly increasing in vapour pressure `e`.
3. `apparentTemp_strictMono_Q`: `AT` is strictly increasing in radiation `Q` for `ws ≥ 0`.
4. `apparentTemp_ws_lt_iff`, `hasDerivAt_apparentTemp_ws`, `apparentTemp_ws_deriv_neg_iff`,
   `apparentTemp_strictAntiOn_ws_iff`, `apparentTemp_strictAntiOn_ws_of_ge_neg_hundred`,
   `apparentTemp_strictAntiOn_ws_of_nonneg`: exact pairwise and global wind-speed monotonicity
   equivalences (sharp at `-100`) and wind-speed derivative.
5. `apparentTemp_le_of_Q_eq_zero`: with `Q = 0` and `ws ≥ 0`, `AT ≤ Ta + 0.348 · e - 4.25`.
6. `apparentTemp_strictMonoOn_dewPoint`: composing with `Moisture.satVapourPressure`, `AT` is
   strictly increasing in dew point on `Td > -237.7`.
-/

namespace Meteorology.Apparent

open Meteorology.Moisture

noncomputable section

/-- Steadman (1994) apparent temperature (°C) with radiation term:
`AT(Ta, e, ws, Q) = Ta + 0.348 · e - 0.70 · ws + 0.70 · Q / (ws + 10) - 4.25`. -/
def apparentTemp (Ta e ws Q : ℝ) : ℝ :=
  Ta + 0.348 * e - 0.70 * ws + 0.70 * Q / (ws + 10) - 4.25

/-- Apparent temperature is strictly increasing in air temperature `Ta`. -/
theorem apparentTemp_strictMono_Ta (e ws Q : ℝ) :
    StrictMono (fun Ta => apparentTemp Ta e ws Q) := by
  intro Ta₁ Ta₂ hlt
  unfold apparentTemp
  linarith

/-- Apparent temperature is strictly increasing in water vapour pressure `e`. -/
theorem apparentTemp_strictMono_e (Ta ws Q : ℝ) :
    StrictMono (fun e => apparentTemp Ta e ws Q) := by
  intro e₁ e₂ hlt
  unfold apparentTemp
  linarith

/-- Apparent temperature is strictly increasing in absorbed radiation `Q` for any `ws ≥ 0`. -/
theorem apparentTemp_strictMono_Q (Ta e : ℝ) {ws : ℝ} (hws : 0 ≤ ws) :
    StrictMono (fun Q => apparentTemp Ta e ws Q) := by
  intro Q₁ Q₂ hlt
  unfold apparentTemp
  have hden : 0 < ws + 10 := by linarith
  have hdiv : 0.70 * Q₁ / (ws + 10) < 0.70 * Q₂ / (ws + 10) :=
    div_lt_div_of_pos_right (by linarith) hden
  linarith

/-- Exact difference identity for varying wind speed `ws₁` to `ws₂`:
`AT(ws₂) - AT(ws₁) = -0.70 · (ws₂ - ws₁) · (1 + Q / ((ws₁ + 10) · (ws₂ + 10)))`. -/
lemma apparentTemp_ws_sub (Ta e Q : ℝ) {ws₁ ws₂ : ℝ}
    (h1 : ws₁ + 10 ≠ 0) (h2 : ws₂ + 10 ≠ 0) :
    apparentTemp Ta e ws₂ Q - apparentTemp Ta e ws₁ Q =
      -(0.70 : ℝ) * (ws₂ - ws₁) * (1 + Q / ((ws₁ + 10) * (ws₂ + 10))) := by
  unfold apparentTemp
  field_simp [h1, h2]
  ring

/-- **Exact wind-speed decrease criterion:** for `0 ≤ ws₁ < ws₂`, apparent temperature is
strictly lower at `ws₂` than at `ws₁` if and only if `-((ws₁ + 10) · (ws₂ + 10)) < Q`. -/
theorem apparentTemp_ws_lt_iff (Ta e Q : ℝ) {ws₁ ws₂ : ℝ}
    (hws₁ : 0 ≤ ws₁) (hlt : ws₁ < ws₂) :
    apparentTemp Ta e ws₂ Q < apparentTemp Ta e ws₁ Q ↔
      -((ws₁ + 10) * (ws₂ + 10)) < Q := by
  have h1 : 0 < ws₁ + 10 := by linarith
  have h2 : 0 < ws₂ + 10 := by linarith
  have hprod : 0 < (ws₁ + 10) * (ws₂ + 10) := mul_pos h1 h2
  have hpref : 0 < (0.70 : ℝ) * (ws₂ - ws₁) := by nlinarith
  have hsub := apparentTemp_ws_sub Ta e Q h1.ne' h2.ne'
  constructor
  · intro hAT
    have hneg : -(0.70 : ℝ) * (ws₂ - ws₁) * (1 + Q / ((ws₁ + 10) * (ws₂ + 10))) < 0 := by
      linarith
    have hfac : 0 < 1 + Q / ((ws₁ + 10) * (ws₂ + 10)) := by
      nlinarith
    have hq : -1 < Q / ((ws₁ + 10) * (ws₂ + 10)) := by linarith
    have hmul := (lt_div_iff₀ hprod).mp hq
    linarith
  · intro hQ
    have hq : -1 < Q / ((ws₁ + 10) * (ws₂ + 10)) := by
      rw [lt_div_iff₀ hprod]
      linarith
    have hfac : 0 < 1 + Q / ((ws₁ + 10) * (ws₂ + 10)) := by linarith
    have hneg : -(0.70 : ℝ) * (ws₂ - ws₁) * (1 + Q / ((ws₁ + 10) * (ws₂ + 10))) < 0 := by
      nlinarith
    linarith

/-- Sharp converse for strong net radiative cooling: if `Q < -((ws₁ + 10) · (ws₂ + 10))` with
`0 ≤ ws₁ < ws₂`, increasing wind speed raises apparent temperature. -/
theorem apparentTemp_ws_gt_of_lt_neg_prod (Ta e Q : ℝ) {ws₁ ws₂ : ℝ}
    (hws₁ : 0 ≤ ws₁) (hlt : ws₁ < ws₂) (hQ : Q < -((ws₁ + 10) * (ws₂ + 10))) :
    apparentTemp Ta e ws₁ Q < apparentTemp Ta e ws₂ Q := by
  have h1 : 0 < ws₁ + 10 := by linarith
  have h2 : 0 < ws₂ + 10 := by linarith
  have hprod : 0 < (ws₁ + 10) * (ws₂ + 10) := mul_pos h1 h2
  have hpref : 0 < (0.70 : ℝ) * (ws₂ - ws₁) := by nlinarith
  have hsub := apparentTemp_ws_sub Ta e Q h1.ne' h2.ne'
  have hq : Q / ((ws₁ + 10) * (ws₂ + 10)) < -1 := by
    rw [div_lt_iff₀ hprod]
    linarith
  have hfac : 1 + Q / ((ws₁ + 10) * (ws₂ + 10)) < 0 := by linarith
  have hpos : 0 < -(0.70 : ℝ) * (ws₂ - ws₁) * (1 + Q / ((ws₁ + 10) * (ws₂ + 10))) := by
    nlinarith
  linarith

/-- Exact derivative of apparent temperature with respect to wind speed `ws` (for `ws + 10 ≠ 0`):
`∂AT/∂ws = -0.70 · (1 + Q / (ws + 10)²)`. -/
theorem hasDerivAt_apparentTemp_ws (Ta e Q : ℝ) {ws : ℝ} (hws : ws + 10 ≠ 0) :
    HasDerivAt (fun w => apparentTemp Ta e w Q)
      (-(0.70 : ℝ) * (1 + Q / (ws + 10) ^ 2)) ws := by
  have h_lin : HasDerivAt (fun w : ℝ => Ta + 0.348 * e - 0.70 * w) (-(0.70 : ℝ)) ws := by
    have h1 : HasDerivAt (fun w : ℝ => (Ta + 0.348 * e) + -(0.70 : ℝ) * w) (-(0.70 : ℝ)) ws := by
      simpa using ((hasDerivAt_id ws).const_mul (-(0.70 : ℝ))).const_add (Ta + 0.348 * e)
    convert h1 using 1
    ext w
    ring
  have h_den : HasDerivAt (fun w : ℝ => w + 10) 1 ws := by
    simpa using (hasDerivAt_id ws).add_const (10 : ℝ)
  have h_inv : HasDerivAt (fun w : ℝ => (w + 10)⁻¹) (-(1 : ℝ) / (ws + 10) ^ 2) ws :=
    h_den.inv hws
  have h_rad : HasDerivAt (fun w : ℝ => 0.70 * Q / (w + 10))
      (0.70 * Q * (-(1 : ℝ) / (ws + 10) ^ 2)) ws := by
    simpa [div_eq_mul_inv] using h_inv.const_mul (0.70 * Q)
  have h_sum : HasDerivAt (fun w : ℝ =>
      (Ta + 0.348 * e - 0.70 * w) + 0.70 * Q / (w + 10) - 4.25)
      (-(0.70 : ℝ) + 0.70 * Q * (-(1 : ℝ) / (ws + 10) ^ 2)) ws :=
    (h_lin.add h_rad).sub_const (4.25 : ℝ)
  change HasDerivAt (fun w : ℝ =>
      (Ta + 0.348 * e - 0.70 * w) + 0.70 * Q / (w + 10) - 4.25)
      (-(0.70 : ℝ) * (1 + Q / (ws + 10) ^ 2)) ws
  convert h_sum using 1
  field_simp [hws]
  ring

/-- **Local wind-speed derivative sign equivalence:** at any `ws ≥ 0`, if
`HasDerivAt (fun w => apparentTemp Ta e w Q) dAT ws`, then `dAT < 0` if and only if
`-(ws + 10)² < Q`. -/
theorem apparentTemp_ws_deriv_neg_iff (Ta e Q : ℝ) {ws dAT : ℝ} (hws : 0 ≤ ws)
    (hd : HasDerivAt (fun w => apparentTemp Ta e w Q) dAT ws) :
    dAT < 0 ↔ -((ws + 10) ^ 2) < Q := by
  have hpos : 0 < ws + 10 := by linarith
  have hd' := hasDerivAt_apparentTemp_ws Ta e Q hpos.ne'
  rw [hd.unique hd']
  have hsq : 0 < (ws + 10) ^ 2 := pow_pos hpos 2
  constructor
  · intro h
    have h1 : -1 < Q / (ws + 10) ^ 2 := by linarith
    have h2 := (lt_div_iff₀ hsq).mp h1
    linarith
  · intro h
    have h1 : -1 < Q / (ws + 10) ^ 2 := by
      rw [lt_div_iff₀ hsq]
      linarith
    linarith

/-- **Global wind-chill monotonicity (`-100 ≤ Q`):** on `ws ≥ 0`, apparent temperature is
strictly decreasing in wind speed whenever `Q ≥ -100` W/m². -/
theorem apparentTemp_strictAntiOn_ws_of_ge_neg_hundred (Ta e : ℝ) {Q : ℝ} (hQ : -100 ≤ Q) :
    StrictAntiOn (fun ws => apparentTemp Ta e ws Q) (Set.Ici (0 : ℝ)) := by
  intro ws₁ hws₁ ws₂ hws₂ hlt
  rw [Set.mem_Ici] at hws₁ hws₂
  rw [apparentTemp_ws_lt_iff Ta e Q hws₁ hlt]
  have hprod : (100 : ℝ) < (ws₁ + 10) * (ws₂ + 10) := by nlinarith
  linarith

/-- **Sharp global wind-chill threshold (`Q ≥ -100` W/m²):** on `ws ≥ 0`, apparent temperature is
strictly decreasing in wind speed if and only if `-100 ≤ Q`. For any `Q < -100`, sufficiently
small wind increases from calm raise apparent temperature. -/
theorem apparentTemp_strictAntiOn_ws_iff (Ta e Q : ℝ) :
    StrictAntiOn (fun ws => apparentTemp Ta e ws Q) (Set.Ici (0 : ℝ)) ↔ -100 ≤ Q := by
  constructor
  · intro hanti
    by_contra hlt
    push Not at hlt
    have hpos : (0 : ℝ) < (-Q - 100) / 20 := by linarith
    have h1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hpos.le) hpos
    have h2 := apparentTemp_ws_gt_of_lt_neg_prod Ta e Q le_rfl hpos (by nlinarith)
    exact lt_asymm h1 h2
  · exact apparentTemp_strictAntiOn_ws_of_ge_neg_hundred Ta e

/-- **Solar-regime wind-chill monotonicity (`Q ≥ 0`):** for any nonnegative absorbed radiation
`Q ≥ 0`, apparent temperature is strictly decreasing in wind speed on `ws ≥ 0`. -/
theorem apparentTemp_strictAntiOn_ws_of_nonneg (Ta e : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) :
    StrictAntiOn (fun ws => apparentTemp Ta e ws Q) (Set.Ici (0 : ℝ)) :=
  apparentTemp_strictAntiOn_ws_of_ge_neg_hundred Ta e (by linarith)

/-- Exact formula with zero radiation (`Q = 0`, night / shade):
`AT(Ta, e, ws, 0) = Ta + 0.348 · e - 0.70 · ws - 4.25`. -/
lemma apparentTemp_Q_zero (Ta e ws : ℝ) :
    apparentTemp Ta e ws 0 = Ta + 0.348 * e - 0.70 * ws - 4.25 := by
  unfold apparentTemp
  ring

/-- **Zero-radiation upper bound:** with `Q = 0` and `ws ≥ 0`,
`AT(Ta, e, ws, 0) ≤ Ta + 0.348 · e - 4.25`, with equality at calm wind `ws = 0`. -/
theorem apparentTemp_le_of_Q_eq_zero (Ta e : ℝ) {ws : ℝ} (hws : 0 ≤ ws) :
    apparentTemp Ta e ws 0 ≤ Ta + 0.348 * e - 4.25 := by
  rw [apparentTemp_Q_zero]
  linarith

/-- At calm wind (`ws = 0`) and zero radiation (`Q = 0`), the bound is attained exactly. -/
theorem apparentTemp_Q_zero_ws_zero (Ta e : ℝ) :
    apparentTemp Ta e 0 0 = Ta + 0.348 * e - 4.25 := by
  rw [apparentTemp_Q_zero]
  ring

/-- Composing with Magnus saturation vapour pressure, apparent temperature is strictly increasing
in dew-point temperature `Td` on `Td > -237.7`. -/
theorem apparentTemp_strictMonoOn_dewPoint (Ta ws Q : ℝ) :
    StrictMonoOn (fun Td => apparentTemp Ta (satVapourPressure Td) ws Q) (Set.Ioi (-magnusC)) := by
  intro Td₁ h1 Td₂ h2 hlt
  exact apparentTemp_strictMono_e Ta ws Q (satVapourPressure_strictMonoOn h1 h2 hlt)

end

end Meteorology.Apparent

-- Print foundations for every theorem in Meteorology.Apparent
#print axioms Meteorology.Apparent.apparentTemp_strictMono_Ta
#print axioms Meteorology.Apparent.apparentTemp_strictMono_e
#print axioms Meteorology.Apparent.apparentTemp_strictMono_Q
#print axioms Meteorology.Apparent.apparentTemp_ws_sub
#print axioms Meteorology.Apparent.apparentTemp_ws_lt_iff
#print axioms Meteorology.Apparent.apparentTemp_ws_gt_of_lt_neg_prod
#print axioms Meteorology.Apparent.hasDerivAt_apparentTemp_ws
#print axioms Meteorology.Apparent.apparentTemp_ws_deriv_neg_iff
#print axioms Meteorology.Apparent.apparentTemp_strictAntiOn_ws_of_ge_neg_hundred
#print axioms Meteorology.Apparent.apparentTemp_strictAntiOn_ws_iff
#print axioms Meteorology.Apparent.apparentTemp_strictAntiOn_ws_of_nonneg
#print axioms Meteorology.Apparent.apparentTemp_Q_zero
#print axioms Meteorology.Apparent.apparentTemp_le_of_Q_eq_zero
#print axioms Meteorology.Apparent.apparentTemp_Q_zero_ws_zero
#print axioms Meteorology.Apparent.apparentTemp_strictMonoOn_dewPoint
