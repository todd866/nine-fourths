/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Magnus Saturation Vapour Pressure and Dew Point

This module formalises the Magnus–Tetens saturation vapour pressure curve used by the Isobar
weather core (`crates/isobar-core`, `moisture` module; `web/src/lib/feels.ts`):
```
  e_s(T) = 6.105 · exp(17.27 · T / (237.7 + T))   [hPa, T in °C]
```
and its exact analytical inverse, the dew-point temperature:
```
  Td(e) = 237.7 · ln(e / 6.105) / (17.27 - ln(e / 6.105))   [°C, e in hPa].
```

## Domain note

On the physical Magnus domain `T > -237.7 °C`, the exponent `17.27 · T / (237.7 + T)` maps
`(-237.7, +∞)` strictly monotonically onto `(-∞, 17.27)`, so `e_s` maps `(-237.7, +∞)`
bijectively onto `(0, 6.105 · exp(17.27))` (`≈ 1.94 × 10⁸ hPa`, far above atmospheric vapour
pressures). The upper bound `magnusUpperBound = 6.105 · exp(17.27)` is the exact domain boundary
where `17.27 - ln(e / 6.105) > 0`.

## Main results

1. `satVapourPressure_pos`: `e_s(T) > 0` for all `T : ℝ`.
2. `satVapourPressure_strictMonoOn`: `e_s` is strictly increasing on `T > -237.7`.
3. `satVapourPressure_dewPoint` and `dewPoint_satVapourPressure`: `e_s(Td(e)) = e` on
   `(0, magnusUpperBound)` and `Td(e_s(T)) = T` on `(-237.7, +∞)`.
4. `dewPoint_le_iff_le_satVapourPressure` and `dewPoint_le_iff_relativeHumidity_le_one`:
   `Td(e) ≤ T ↔ e ≤ e_s(T) ↔ RH(e, T) ≤ 1` for `0 < e < magnusUpperBound` and `T > -237.7`.
5. `dewPoint_strictMonoOn`: `Td` is strictly increasing in `e` on `(0, magnusUpperBound)`.
-/

namespace Meteorology.Moisture

noncomputable section

/-- Magnus reference saturation vapour pressure at `0 °C` (`6.105 hPa`, Steadman / BOM / Isobar). -/
def magnusA : ℝ := 6.105

/-- Magnus dimensionless numerator coefficient (`17.27`). -/
def magnusB : ℝ := 17.27

/-- Magnus denominator temperature offset (`237.7 °C`). -/
def magnusC : ℝ := 237.7

/-- Asymptotic upper bound of the Magnus curve as `T → +∞`: `6.105 · exp(17.27)` hPa. -/
def magnusUpperBound : ℝ := magnusA * Real.exp magnusB

/-- Dimensionless Magnus exponent `17.27 · T / (237.7 + T)`. -/
def magnusExponent (T : ℝ) : ℝ := magnusB * T / (magnusC + T)

/-- Magnus saturation vapour pressure `e_s(T) = 6.105 · exp(17.27 · T / (237.7 + T))` in hPa,
with temperature `T` in degrees Celsius. -/
def satVapourPressure (T : ℝ) : ℝ :=
  magnusA * Real.exp (magnusExponent T)

/-- Dew-point temperature `Td(e)` in °C, the exact inverse of `satVapourPressure` via `Real.log`:
`Td(e) = 237.7 · ln(e / 6.105) / (17.27 - ln(e / 6.105))`. -/
def dewPoint (e : ℝ) : ℝ :=
  magnusC * Real.log (e / magnusA) / (magnusB - Real.log (e / magnusA))

/-- Relative humidity as a fraction `RH(e, T) = e / e_s(T)` (`1` corresponds to `100%`). -/
def relativeHumidity (e T : ℝ) : ℝ :=
  e / satVapourPressure T

/-- Actual vapour pressure `e = RH · e_s(T)` from fractional relative humidity `rh` and air
temperature `T` (°C). -/
def vapourPressureFromRH (rh T : ℝ) : ℝ :=
  rh * satVapourPressure T

lemma magnusA_pos : 0 < magnusA := by
  unfold magnusA
  norm_num

lemma magnusB_pos : 0 < magnusB := by
  unfold magnusB
  norm_num

lemma magnusC_pos : 0 < magnusC := by
  unfold magnusC
  norm_num

lemma magnusUpperBound_pos : 0 < magnusUpperBound :=
  mul_pos magnusA_pos (Real.exp_pos _)

/-- Saturation vapour pressure is strictly positive for every real temperature `T`. -/
theorem satVapourPressure_pos (T : ℝ) : 0 < satVapourPressure T :=
  mul_pos magnusA_pos (Real.exp_pos _)

/-- Algebraic decomposition of the Magnus exponent for `T > -237.7`:
`17.27 · T / (237.7 + T) = 17.27 - 17.27 · 237.7 / (237.7 + T)`. -/
lemma magnusExponent_eq_sub {T : ℝ} (hT : -magnusC < T) :
    magnusExponent T = magnusB - magnusB * magnusC / (magnusC + T) := by
  have hden : magnusC + T ≠ 0 := by linarith
  unfold magnusExponent
  field_simp [hden]
  ring

/-- For `T > -237.7`, the Magnus exponent lies strictly below its horizontal asymptote `17.27`. -/
lemma magnusExponent_lt_magnusB {T : ℝ} (hT : -magnusC < T) :
    magnusExponent T < magnusB := by
  rw [magnusExponent_eq_sub hT]
  have hden : 0 < magnusC + T := by linarith
  have hfrac : 0 < magnusB * magnusC / (magnusC + T) :=
    div_pos (mul_pos magnusB_pos magnusC_pos) hden
  linarith

/-- For `T > -237.7`, `e_s(T)` lies strictly below `magnusUpperBound = 6.105 · exp(17.27)`. -/
theorem satVapourPressure_lt_upperBound {T : ℝ} (hT : -magnusC < T) :
    satVapourPressure T < magnusUpperBound :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (magnusExponent_lt_magnusB hT)) magnusA_pos

/-- The Magnus exponent is strictly increasing on `T > -237.7`. -/
lemma magnusExponent_strictMonoOn :
    StrictMonoOn magnusExponent (Set.Ioi (-magnusC)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rw [Set.mem_Ioi] at hT₁ hT₂
  rw [magnusExponent_eq_sub hT₁, magnusExponent_eq_sub hT₂]
  have h1 : 0 < magnusC + T₁ := by linarith
  have h12 : magnusC + T₁ < magnusC + T₂ := by linarith
  have hnum : 0 < magnusB * magnusC := mul_pos magnusB_pos magnusC_pos
  have hdiv : magnusB * magnusC / (magnusC + T₂) < magnusB * magnusC / (magnusC + T₁) :=
    div_lt_div_of_pos_left hnum h1 h12
  linarith

/-- Magnus saturation vapour pressure `e_s(T)` is strictly increasing on `T > -237.7`. -/
theorem satVapourPressure_strictMonoOn :
    StrictMonoOn satVapourPressure (Set.Ioi (-magnusC)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  unfold satVapourPressure
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (magnusExponent_strictMonoOn hT₁ hT₂ hlt)) magnusA_pos

/-- Pointwise strict order equivalence for `e_s` on `T > -237.7`. -/
theorem satVapourPressure_lt_iff {T₁ T₂ : ℝ} (hT₁ : -magnusC < T₁) (hT₂ : -magnusC < T₂) :
    satVapourPressure T₁ < satVapourPressure T₂ ↔ T₁ < T₂ :=
  satVapourPressure_strictMonoOn.lt_iff_lt hT₁ hT₂

/-- Pointwise weak order equivalence for `e_s` on `T > -237.7`. -/
theorem satVapourPressure_le_iff {T₁ T₂ : ℝ} (hT₁ : -magnusC < T₁) (hT₂ : -magnusC < T₂) :
    satVapourPressure T₁ ≤ satVapourPressure T₂ ↔ T₁ ≤ T₂ :=
  satVapourPressure_strictMonoOn.le_iff_le hT₁ hT₂

/-- On the Magnus image `(0, magnusUpperBound)`, `ln(e / 6.105) < 17.27`. -/
lemma log_div_magnusA_lt_magnusB {e : ℝ} (he : 0 < e) (hup : e < magnusUpperBound) :
    Real.log (e / magnusA) < magnusB := by
  have hdiv_pos : 0 < e / magnusA := div_pos he magnusA_pos
  have hdiv_lt : e / magnusA < Real.exp magnusB := by
    rw [div_lt_iff₀ magnusA_pos]
    simpa [magnusUpperBound, mul_comm] using hup
  calc
    Real.log (e / magnusA) < Real.log (Real.exp magnusB) :=
      Real.log_lt_log hdiv_pos hdiv_lt
    _ = magnusB := Real.log_exp magnusB

/-- On `(0, magnusUpperBound)`, the dew point lies strictly inside the Magnus domain
`Td(e) > -237.7`. -/
theorem dewPoint_gt_neg_magnusC {e : ℝ} (he : 0 < e) (hup : e < magnusUpperBound) :
    -magnusC < dewPoint e := by
  have hlog : Real.log (e / magnusA) < magnusB := log_div_magnusA_lt_magnusB he hup
  have hden : 0 < magnusB - Real.log (e / magnusA) := by linarith
  have hsum : magnusC + dewPoint e =
      magnusC * magnusB / (magnusB - Real.log (e / magnusA)) := by
    unfold dewPoint
    field_simp [hden.ne']
    ring
  have hpos : 0 < magnusC + dewPoint e := by
    rw [hsum]
    exact div_pos (mul_pos magnusC_pos magnusB_pos) hden
  linarith

/-- **Exact right-inverse property (`e_s(Td(e)) = e`):** for every vapour pressure
`e ∈ (0, 6.105 · exp(17.27))`, evaluating Magnus saturation vapour pressure at the dew point
recovers `e` exactly. -/
theorem satVapourPressure_dewPoint {e : ℝ} (he : 0 < e) (hup : e < magnusUpperBound) :
    satVapourPressure (dewPoint e) = e := by
  have hlog : Real.log (e / magnusA) < magnusB := log_div_magnusA_lt_magnusB he hup
  have hden : 0 < magnusB - Real.log (e / magnusA) := by linarith
  have hsum_pos : 0 < magnusC + dewPoint e := by
    linarith [dewPoint_gt_neg_magnusC he hup]
  have hexp : magnusExponent (dewPoint e) = Real.log (e / magnusA) := by
    unfold magnusExponent dewPoint
    have hden' : magnusB - Real.log (e / magnusA) ≠ 0 := hden.ne'
    have hsum' : magnusC + magnusC * Real.log (e / magnusA) /
        (magnusB - Real.log (e / magnusA)) ≠ 0 := by
      simpa [dewPoint] using hsum_pos.ne'
    field_simp [hden', hsum', magnusB_pos.ne', magnusC_pos.ne']
    ring
  unfold satVapourPressure
  rw [hexp, Real.exp_log (div_pos he magnusA_pos)]
  field_simp [magnusA_pos.ne']

/-- **Exact left-inverse property (`Td(e_s(T)) = T`):** at saturation (`e = e_s(T)`), the dew
point equals the air temperature `T` for every `T > -237.7`. -/
theorem dewPoint_satVapourPressure {T : ℝ} (hT : -magnusC < T) :
    dewPoint (satVapourPressure T) = T := by
  have hdenT : 0 < magnusC + T := by linarith
  have hlog : Real.log (satVapourPressure T / magnusA) = magnusExponent T := by
    unfold satVapourPressure
    rw [mul_div_cancel_left₀ _ magnusA_pos.ne', Real.log_exp]
  have hsub : magnusB - magnusExponent T = magnusB * magnusC / (magnusC + T) := by
    rw [magnusExponent_eq_sub hT]
    ring
  have hsub_ne : magnusB - magnusExponent T ≠ 0 := by
    rw [hsub]
    exact (div_pos (mul_pos magnusB_pos magnusC_pos) hdenT).ne'
  unfold dewPoint
  rw [hlog]
  unfold magnusExponent at hsub_ne ⊢
  field_simp [hdenT.ne', hsub_ne, magnusB_pos.ne', magnusC_pos.ne']
  ring

/-- **Saturation equivalence (`Td(e) ≤ T ↔ e ≤ e_s(T)`):** on the Magnus domain `T > -237.7`
and `0 < e < 6.105 · exp(17.27)`, the dew point is at most the air temperature if and only if
actual vapour pressure does not exceed saturation vapour pressure. -/
theorem dewPoint_le_iff_le_satVapourPressure {e T : ℝ}
    (he : 0 < e) (hup : e < magnusUpperBound) (hT : -magnusC < T) :
    dewPoint e ≤ T ↔ e ≤ satVapourPressure T := by
  have hTd : -magnusC < dewPoint e := dewPoint_gt_neg_magnusC he hup
  rw [← satVapourPressure_le_iff hTd hT, satVapourPressure_dewPoint he hup]

/-- Strict saturation equivalence (`Td(e) < T ↔ e < e_s(T)`). -/
theorem dewPoint_lt_iff_lt_satVapourPressure {e T : ℝ}
    (he : 0 < e) (hup : e < magnusUpperBound) (hT : -magnusC < T) :
    dewPoint e < T ↔ e < satVapourPressure T := by
  have hTd : -magnusC < dewPoint e := dewPoint_gt_neg_magnusC he hup
  rw [← satVapourPressure_lt_iff hTd hT, satVapourPressure_dewPoint he hup]

/-- **Relative-humidity equivalence (`RH ≤ 100% ↔ Td ≤ T`):** on the Magnus domain `T > -237.7`
and `0 < e < 6.105 · exp(17.27)`, relative humidity is at most `1` (100%) if and only if dew point
is at most air temperature. -/
theorem dewPoint_le_iff_relativeHumidity_le_one {e T : ℝ}
    (he : 0 < e) (hup : e < magnusUpperBound) (hT : -magnusC < T) :
    dewPoint e ≤ T ↔ relativeHumidity e T ≤ 1 := by
  rw [dewPoint_le_iff_le_satVapourPressure he hup hT]
  unfold relativeHumidity
  exact (div_le_one (satVapourPressure_pos T)).symm

/-- For any sub-saturated or saturated fractional relative humidity `0 < rh ≤ 1` and
`T > -237.7`, the resulting dew point never exceeds the air temperature (`Td ≤ T`). -/
theorem dewPoint_vapourPressureFromRH_le {rh T : ℝ}
    (hrh_pos : 0 < rh) (hrh_le : rh ≤ 1) (hT : -magnusC < T) :
    dewPoint (vapourPressureFromRH rh T) ≤ T := by
  have hes : 0 < satVapourPressure T := satVapourPressure_pos T
  have he_pos : 0 < vapourPressureFromRH rh T := mul_pos hrh_pos hes
  have he_le : vapourPressureFromRH rh T ≤ satVapourPressure T := by
    unfold vapourPressureFromRH
    nlinarith
  have he_up : vapourPressureFromRH rh T < magnusUpperBound :=
    lt_of_le_of_lt he_le (satVapourPressure_lt_upperBound hT)
  exact (dewPoint_le_iff_le_satVapourPressure he_pos he_up hT).mpr he_le

/-- Dew point `Td(e)` is strictly increasing in vapour pressure `e` on `(0, magnusUpperBound)`. -/
theorem dewPoint_strictMonoOn :
    StrictMonoOn dewPoint (Set.Ioo 0 magnusUpperBound) := by
  intro e₁ he₁ e₂ he₂ hlt
  have hTd₁ : -magnusC < dewPoint e₁ := dewPoint_gt_neg_magnusC he₁.1 he₁.2
  have hTd₂ : -magnusC < dewPoint e₂ := dewPoint_gt_neg_magnusC he₂.1 he₂.2
  rw [← satVapourPressure_lt_iff hTd₁ hTd₂,
    satVapourPressure_dewPoint he₁.1 he₁.2,
    satVapourPressure_dewPoint he₂.1 he₂.2]
  exact hlt

/-- Pointwise strict order equivalence for dew point on `(0, magnusUpperBound)`. -/
theorem dewPoint_lt_iff {e₁ e₂ : ℝ}
    (he₁ : 0 < e₁) (hup₁ : e₁ < magnusUpperBound)
    (he₂ : 0 < e₂) (hup₂ : e₂ < magnusUpperBound) :
    dewPoint e₁ < dewPoint e₂ ↔ e₁ < e₂ :=
  dewPoint_strictMonoOn.lt_iff_lt ⟨he₁, hup₁⟩ ⟨he₂, hup₂⟩

end

end Meteorology.Moisture

-- Print foundations for every theorem in Meteorology.Moisture
#print axioms Meteorology.Moisture.magnusA_pos
#print axioms Meteorology.Moisture.magnusB_pos
#print axioms Meteorology.Moisture.magnusC_pos
#print axioms Meteorology.Moisture.magnusUpperBound_pos
#print axioms Meteorology.Moisture.satVapourPressure_pos
#print axioms Meteorology.Moisture.magnusExponent_eq_sub
#print axioms Meteorology.Moisture.magnusExponent_lt_magnusB
#print axioms Meteorology.Moisture.satVapourPressure_lt_upperBound
#print axioms Meteorology.Moisture.magnusExponent_strictMonoOn
#print axioms Meteorology.Moisture.satVapourPressure_strictMonoOn
#print axioms Meteorology.Moisture.satVapourPressure_lt_iff
#print axioms Meteorology.Moisture.satVapourPressure_le_iff
#print axioms Meteorology.Moisture.log_div_magnusA_lt_magnusB
#print axioms Meteorology.Moisture.dewPoint_gt_neg_magnusC
#print axioms Meteorology.Moisture.satVapourPressure_dewPoint
#print axioms Meteorology.Moisture.dewPoint_satVapourPressure
#print axioms Meteorology.Moisture.dewPoint_le_iff_le_satVapourPressure
#print axioms Meteorology.Moisture.dewPoint_lt_iff_lt_satVapourPressure
#print axioms Meteorology.Moisture.dewPoint_le_iff_relativeHumidity_le_one
#print axioms Meteorology.Moisture.dewPoint_vapourPressureFromRH_le
#print axioms Meteorology.Moisture.dewPoint_strictMonoOn
#print axioms Meteorology.Moisture.dewPoint_lt_iff
