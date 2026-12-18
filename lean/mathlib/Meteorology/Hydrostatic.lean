/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hydrostatic Balance and the Isothermal Scale Height

This module formalises vertical hydrostatic balance coupled with the ideal gas law:
```
  ρ = p / (R · T),        dp/dz = -ρ · g
```
For an isothermal atmosphere (constant specific gas constant `R`, temperature `T`, and gravity
`g`), the unique pressure profile with surface pressure `p(0) = p₀` is the barometric exponential:
```
  p(z) = p₀ · exp(-g · z / (R · T)) = p₀ · exp(-z / H),      H = R · T / g.
```

## Main results

1. `scaleHeight_pos` and `isothermalPressure_eq_scaleHeight`: `H = R · T / g > 0` and
   `p(z) = p₀ · exp(-z / H)`.
2. `isothermalPressure_zero`, `isothermalPressure_pos`, `isothermalPressure_scaleHeight`:
   `p(0) = p₀`, `p(z) > 0` for `p₀ > 0`, and `p(H) = p₀ · exp(-1)`.
3. `hasDerivAt_isothermalPressure`: `HasDerivAt (isothermalPressure p₀ g R T) (-ρ(z) · g) z`.
4. `isothermalPressure_unique`: on any convex altitude domain `s` with `0 ∈ s` and physical
   constants `g, R, T > 0`, any function `p : ℝ → ℝ` with `p(0) = p₀` satisfying
   `HasDerivWithinAt p (-(idealGasDensity R T (p z) * g)) s z` for all `z ∈ s` equals
   `isothermalPressure p₀ g R T` on `s` (proved via the integrating factor
   `z ↦ p(z) · exp(g · z / (R · T))`).
5. `isothermalPressure_strictAnti`: pressure decreases strictly with altitude `z`.
-/

namespace Meteorology.Hydrostatic

noncomputable section

/-- Ideal gas density `ρ = p / (R · T)` for specific gas constant `R`, temperature `T` (K), and
pressure `p`. -/
def idealGasDensity (R T p : ℝ) : ℝ :=
  p / (R * T)

/-- Atmospheric scale height `H = R · T / g`. -/
def scaleHeight (R T g : ℝ) : ℝ :=
  R * T / g

/-- Isothermal hydrostatic pressure profile `p(z) = p₀ · exp(-g · z / (R · T))`. -/
def isothermalPressure (p₀ g R T z : ℝ) : ℝ :=
  p₀ * Real.exp (-(g * z / (R * T)))

/-- The scale height `H = R · T / g` is strictly positive for positive `R`, `T`, `g`. -/
theorem scaleHeight_pos {R T g : ℝ} (hR : 0 < R) (hT : 0 < T) (hg : 0 < g) :
    0 < scaleHeight R T g :=
  div_pos (mul_pos hR hT) hg

/-- Expressing the isothermal pressure profile in terms of the scale height `H = R · T / g`:
`p(z) = p₀ · exp(-z / H)`. -/
theorem isothermalPressure_eq_scaleHeight (p₀ : ℝ) {g R T : ℝ}
    (hg : g ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) (z : ℝ) :
    isothermalPressure p₀ g R T z = p₀ * Real.exp (-(z / scaleHeight R T g)) := by
  unfold isothermalPressure scaleHeight
  congr 2
  field_simp [hg, hR, hT]

/-- Surface boundary condition: `p(0) = p₀`. -/
theorem isothermalPressure_zero (p₀ g R T : ℝ) :
    isothermalPressure p₀ g R T 0 = p₀ := by
  unfold isothermalPressure
  simp

/-- Positivity: if `p₀ > 0`, the isothermal pressure profile is strictly positive at every
altitude `z`. -/
theorem isothermalPressure_pos {p₀ : ℝ} (hp₀ : 0 < p₀) (g R T z : ℝ) :
    0 < isothermalPressure p₀ g R T z :=
  mul_pos hp₀ (Real.exp_pos _)

/-- Over one scale height `z = H = R · T / g`, isothermal pressure falls by `e⁻¹`. -/
theorem isothermalPressure_scaleHeight (p₀ : ℝ) {g R T : ℝ}
    (hg : g ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) :
    isothermalPressure p₀ g R T (scaleHeight R T g) = p₀ * Real.exp (-1) := by
  unfold isothermalPressure scaleHeight
  congr 2
  have : g * (R * T / g) / (R * T) = 1 := by
    field_simp [hg, hR, hT]
  rw [this]

/-- In an isothermal atmosphere with `p₀, g, R, T > 0`, pressure decreases strictly with height. -/
theorem isothermalPressure_strictAnti {p₀ g R T : ℝ}
    (hp₀ : 0 < p₀) (hg : 0 < g) (hR : 0 < R) (hT : 0 < T) :
    StrictAnti (isothermalPressure p₀ g R T) := by
  intro z₁ z₂ hlt
  unfold isothermalPressure
  have hRT : 0 < R * T := mul_pos hR hT
  have hexp : -(g * z₂ / (R * T)) < -(g * z₁ / (R * T)) := by
    have h1 : g * z₁ / (R * T) < g * z₂ / (R * T) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hg) hRT
    linarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hexp) hp₀

/-- **Hydrostatic differential equation (`dp/dz = -ρ · g`):** the isothermal barometric profile
`p(z) = p₀ · exp(-g · z / (R · T))` satisfies `HasDerivAt p (-(idealGasDensity R T (p z) * g)) z`
at every altitude `z`. -/
theorem hasDerivAt_isothermalPressure (p₀ g R T z : ℝ) :
    HasDerivAt (isothermalPressure p₀ g R T)
      (-(idealGasDensity R T (isothermalPressure p₀ g R T z) * g)) z := by
  have h_lin : HasDerivAt (fun x : ℝ => -(g * x / (R * T))) (-(g / (R * T))) z := by
    have h1 : HasDerivAt (fun x : ℝ => -(g / (R * T)) * x) (-(g / (R * T))) z := by
      simpa using (hasDerivAt_id z).const_mul (-(g / (R * T)))
    convert h1 using 1
    ext x
    ring
  have h_exp : HasDerivAt (fun x : ℝ => Real.exp (-(g * x / (R * T))))
      (Real.exp (-(g * z / (R * T))) * -(g / (R * T))) z :=
    h_lin.exp
  have h_mul : HasDerivAt (fun x : ℝ => p₀ * Real.exp (-(g * x / (R * T))))
      (p₀ * (Real.exp (-(g * z / (R * T))) * -(g / (R * T)))) z :=
    h_exp.const_mul p₀
  change HasDerivAt (fun x : ℝ => p₀ * Real.exp (-(g * x / (R * T)))) _ z
  convert h_mul using 1
  unfold idealGasDensity isothermalPressure
  ring

/-- **Uniqueness of the isothermal hydrostatic solution on a convex altitude domain:** for physical
constants `g, R, T > 0` and any convex set `s ⊆ ℝ` containing `0`, any pressure profile `p : ℝ → ℝ`
with `p(0) = p₀` satisfying the isothermal hydrostatic equation `dp/dz = -ρ g` within `s` coincides
with `isothermalPressure p₀ g R T` throughout `s`. -/
theorem isothermalPressure_unique {s : Set ℝ} {p : ℝ → ℝ} {p₀ g R T : ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hg : 0 < g) (hR : 0 < R) (hT : 0 < T)
    (hp0 : p 0 = p₀)
    (hode : ∀ z ∈ s, HasDerivWithinAt p (-(idealGasDensity R T (p z) * g)) s z) :
    ∀ z ∈ s, p z = isothermalPressure p₀ g R T z := by
  have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'
  let q : ℝ → ℝ := fun z => p z * Real.exp (g * z / (R * T))
  have hq : ∀ z ∈ s, HasDerivWithinAt q 0 s z := by
    intro z hz
    have h_lin : HasDerivAt (fun x : ℝ => g * x / (R * T)) (g / (R * T)) z := by
      have h1 : HasDerivAt (fun x : ℝ => (g / (R * T)) * x) (g / (R * T)) z := by
        simpa using (hasDerivAt_id z).const_mul (g / (R * T))
      convert h1 using 1
      ext x
      ring
    have h_exp : HasDerivWithinAt (fun x : ℝ => Real.exp (g * x / (R * T)))
        (Real.exp (g * z / (R * T)) * (g / (R * T))) s z :=
      h_lin.exp.hasDerivWithinAt
    have h_prod := (hode z hz).mul h_exp
    convert h_prod using 1
    unfold idealGasDensity
    field_simp [hRT, hg.ne']
    ring
  intro z hz
  have hnorm : ‖q z - q 0‖ ≤ 0 * ‖z - 0‖ :=
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℝ)) hq
      (fun _ _ => by simp) h0 hz
  have hconst : q z = q 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
  have hq0 : q 0 = p₀ := by
    simp [q, hp0]
  have hqz : p z * Real.exp (g * z / (R * T)) = p₀ := hconst.trans hq0
  calc
    p z = p z * Real.exp (g * z / (R * T)) * Real.exp (-(g * z / (R * T))) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = isothermalPressure p₀ g R T z := by
      rw [hqz]
      rfl

end

end Meteorology.Hydrostatic

-- Print foundations for every theorem in Meteorology.Hydrostatic
#print axioms Meteorology.Hydrostatic.scaleHeight_pos
#print axioms Meteorology.Hydrostatic.isothermalPressure_eq_scaleHeight
#print axioms Meteorology.Hydrostatic.isothermalPressure_zero
#print axioms Meteorology.Hydrostatic.isothermalPressure_pos
#print axioms Meteorology.Hydrostatic.isothermalPressure_scaleHeight
#print axioms Meteorology.Hydrostatic.isothermalPressure_strictAnti
#print axioms Meteorology.Hydrostatic.hasDerivAt_isothermalPressure
#print axioms Meteorology.Hydrostatic.isothermalPressure_unique
