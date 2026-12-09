/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geostrophic Balance and Hemispheric Circulation

This module formalises horizontal geostrophic balance on `ℝ²` (in standard meteorological
east–north coordinates `(x, y)` with vertical unit vector `k = (0, 0, 1)`):
```
  f · (k × v_g) = -(1 / ρ) · ∇p
```
whose unique solution for density `ρ > 0` and Coriolis parameter `f ≠ 0` is the geostrophic wind:
```
  v_g = (1 / (ρ · f)) · (k × ∇p) = (-(∂p/∂y) / (ρ f), (∂p/∂x) / (ρ f)).
```

## Main results

1. `geostrophicWind_balance` and `geostrophicWind_unique`: `v_g` is the unique vector satisfying
   `f · (k × v_g) = -(1 / ρ) · ∇p`.
2. `geostrophicWind_dot_gradP`: `v_g · ∇p = 0` — geostrophic wind is orthogonal to the pressure
   gradient and therefore flows strictly along isobars.
3. `geostrophicWind_norm` and `geostrophicWind_norm_strictMono`:
   `|v_g| = |∇p| / (ρ · |f|)` — tighter isobars (larger `|∇p|`) produce proportionally stronger
   geostrophic wind.
4. `cross2D_geostrophicWind`: for any radial displacement `r` from a pressure centre, the
   vertical (`k`) component of the angular momentum cross product `r × v_g` satisfies
   `cross2D r v_g = (r · ∇p) / (ρ · f)`.
5. `southern_hemisphere_low_clockwise` (and Northern/High/Buys Ballot companions): in the
   Southern Hemisphere (`f < 0`, `ρ > 0`), around a low-pressure centre (`r · ∇p > 0`, pressure
   increasing radially outward), `cross2D r v_g < 0` — circulation is **clockwise**.
-/

namespace Meteorology.Geostrophic

noncomputable section

/-- Horizontal vector in east–north meteorological coordinates `ℝ² = ℝ × ℝ`. -/
abbrev Vec2 := ℝ × ℝ

/-- Euclidean inner product `u · v = u₁ v₁ + u₂ v₂` on `ℝ²`. -/
def dot (u v : Vec2) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Signed 2D cross product (vertical `k`-component of `u × v`): `u₁ v₂ - u₂ v₁`.
Positive values correspond to counterclockwise rotation from `u` to `v`; negative values
correspond to clockwise rotation. -/
def cross2D (u v : Vec2) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Counterclockwise 90° rotation representing the 3D cross product `k × v = (-v₂, v₁)`. -/
def rot90 (v : Vec2) : Vec2 :=
  (-v.2, v.1)

/-- Scalar multiplication on `ℝ²`. -/
def smul2 (c : ℝ) (v : Vec2) : Vec2 :=
  (c * v.1, c * v.2)

/-- Squared Euclidean norm `|v|² = v₁² + v₂²`. -/
def normSq (v : Vec2) : ℝ :=
  dot v v

/-- Euclidean norm `|v| = √(v₁² + v₂²)`. -/
def vecNorm (v : Vec2) : ℝ :=
  Real.sqrt (normSq v)

/-- Geostrophic wind `v_g = (1 / (ρ · f)) · (k × ∇p)` for air density `ρ`, Coriolis parameter
`f`, and horizontal pressure gradient `gradP = ∇p`. -/
def geostrophicWind (ρ f : ℝ) (gradP : Vec2) : Vec2 :=
  smul2 (1 / (ρ * f)) (rot90 gradP)

theorem normSq_nonneg (v : Vec2) : 0 ≤ normSq v := by
  unfold normSq dot
  nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]

theorem normSq_pos_of_ne_zero {v : Vec2} (hv : v ≠ (0, 0)) : 0 < normSq v := by
  unfold normSq dot
  rcases v with ⟨x, y⟩
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (Prod.ext h.1 h.2)
  rcases hne with hx | hy
  · have : 0 < x * x := mul_self_pos.mpr hx
    nlinarith [mul_self_nonneg y]
  · have : 0 < y * y := mul_self_pos.mpr hy
    nlinarith [mul_self_nonneg x]

theorem vecNorm_nonneg (v : Vec2) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

theorem rot90_rot90 (v : Vec2) : rot90 (rot90 v) = smul2 (-1) v := by
  rcases v with ⟨x, y⟩
  unfold rot90 smul2
  ext <;> ring

/-- **Geostrophic balance:** `v_g` satisfies `f · (k × v_g) = -(1 / ρ) · ∇p` whenever
`ρ ≠ 0` and `f ≠ 0`. -/
theorem geostrophicWind_balance {ρ f : ℝ} (hρ : ρ ≠ 0) (hf : f ≠ 0) (gradP : Vec2) :
    smul2 f (rot90 (geostrophicWind ρ f gradP)) = smul2 (-(1 / ρ)) gradP := by
  rcases gradP with ⟨px, py⟩
  unfold geostrophicWind smul2 rot90
  ext <;> field_simp [hρ, hf]

/-- **Uniqueness of geostrophic wind:** any horizontal wind `v` satisfying
`f · (k × v) = -(1 / ρ) · ∇p` with `ρ ≠ 0` and `f ≠ 0` equals `geostrophicWind ρ f gradP`. -/
theorem geostrophicWind_unique {ρ f : ℝ} (hρ : ρ ≠ 0) (hf : f ≠ 0) {gradP v : Vec2}
    (hbal : smul2 f (rot90 v) = smul2 (-(1 / ρ)) gradP) :
    v = geostrophicWind ρ f gradP := by
  rcases gradP with ⟨px, py⟩
  rcases v with ⟨vx, vy⟩
  unfold smul2 rot90 at hbal
  have h1 : f * -vy = -(1 / ρ) * px := congrArg Prod.fst hbal
  have h2 : f * vx = -(1 / ρ) * py := congrArg Prod.snd hbal
  unfold geostrophicWind smul2 rot90
  ext
  · have hvx : f * vx = f * (1 / (ρ * f) * -py) := by
      rw [h2]
      field_simp [hρ, hf]
    exact mul_left_cancel₀ hf hvx
  · have hvy : f * vy = f * (1 / (ρ * f) * px) := by
      have : f * vy = (1 / ρ) * px := by linarith
      rw [this]
      field_simp [hρ, hf]
    exact mul_left_cancel₀ hf hvy

/-- **Isobar alignment (`v_g ⊥ ∇p`):** the geostrophic wind is orthogonal to the horizontal
pressure gradient, so geostrophic flow runs parallel to isobars. -/
theorem geostrophicWind_dot_gradP (ρ f : ℝ) (gradP : Vec2) :
    dot (geostrophicWind ρ f gradP) gradP = 0 := by
  rcases gradP with ⟨px, py⟩
  unfold geostrophicWind smul2 rot90 dot
  ring

/-- **Geostrophic wind speed (`|v_g| = |∇p| / (ρ · |f|)`):** for `ρ > 0` and `f ≠ 0`, the speed
of the geostrophic wind is proportional to the magnitude of the pressure gradient and inversely
proportional to `ρ · |f|`. -/
theorem geostrophicWind_norm {ρ f : ℝ} (hρ : 0 < ρ) (hf : f ≠ 0) (gradP : Vec2) :
    vecNorm (geostrophicWind ρ f gradP) = vecNorm gradP / (ρ * |f|) := by
  rcases gradP with ⟨px, py⟩
  unfold vecNorm normSq geostrophicWind smul2 rot90 dot
  have hsq :
      (1 / (ρ * f) * -py) * (1 / (ρ * f) * -py) +
        (1 / (ρ * f) * px) * (1 / (ρ * f) * px) =
      (1 / (ρ * f)) ^ 2 * (px * px + py * py) := by
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have habs : |1 / (ρ * f)| = 1 / (ρ * |f|) := by
    rw [abs_div, abs_one, abs_mul, abs_of_pos hρ]
  rw [habs]
  have hden : ρ * |f| ≠ 0 := (mul_pos hρ (abs_pos.mpr hf)).ne'
  field_simp [hden]

/-- **Tighter isobars give stronger wind:** for fixed `ρ > 0` and `f ≠ 0`, strictly larger
pressure gradient magnitude `|∇p₁| < |∇p₂|` implies strictly greater geostrophic wind speed. -/
theorem geostrophicWind_norm_strictMono {ρ f : ℝ} (hρ : 0 < ρ) (hf : f ≠ 0)
    {gradP₁ gradP₂ : Vec2} (hlt : vecNorm gradP₁ < vecNorm gradP₂) :
    vecNorm (geostrophicWind ρ f gradP₁) < vecNorm (geostrophicWind ρ f gradP₂) := by
  rw [geostrophicWind_norm hρ hf gradP₁, geostrophicWind_norm hρ hf gradP₂]
  exact div_lt_div_of_pos_right hlt (mul_pos hρ (abs_pos.mpr hf))

/-- **Signed circulation identity:** for any radial displacement vector `r` from a pressure
centre, the vertical component of `r × v_g` satisfies `cross2D r v_g = (r · ∇p) / (ρ · f)`. -/
theorem cross2D_geostrophicWind (ρ f : ℝ) (r gradP : Vec2) :
    cross2D r (geostrophicWind ρ f gradP) = dot r gradP / (ρ * f) := by
  rcases r with ⟨rx, ry⟩
  rcases gradP with ⟨px, py⟩
  unfold cross2D geostrophicWind smul2 rot90 dot
  ring

/-- **Southern Hemisphere low-pressure circulation is clockwise:** for `ρ > 0`, Southern
Hemisphere Coriolis parameter `f < 0`, and any displacement `r` from a low centre along which
pressure increases outward (`r · ∇p > 0`), the signed cross product `cross2D r v_g` is strictly
negative (clockwise rotation). -/
theorem southern_hemisphere_low_clockwise {ρ f : ℝ} (hρ : 0 < ρ) (hf : f < 0)
    {r gradP : Vec2} (hlow : 0 < dot r gradP) :
    cross2D r (geostrophicWind ρ f gradP) < 0 := by
  rw [cross2D_geostrophicWind]
  have hden : ρ * f < 0 := mul_neg_of_pos_of_neg hρ hf
  exact div_neg_of_pos_of_neg hlow hden

/-- **Northern Hemisphere low-pressure circulation is counterclockwise:** for `ρ > 0`, `f > 0`,
and outward pressure gradient (`r · ∇p > 0`), `cross2D r v_g > 0`. -/
theorem northern_hemisphere_low_counterclockwise {ρ f : ℝ} (hρ : 0 < ρ) (hf : 0 < f)
    {r gradP : Vec2} (hlow : 0 < dot r gradP) :
    0 < cross2D r (geostrophicWind ρ f gradP) := by
  rw [cross2D_geostrophicWind]
  exact div_pos hlow (mul_pos hρ hf)

/-- **Southern Hemisphere high-pressure circulation is counterclockwise:** around a high centre
(`r · ∇p < 0`, pressure decreasing radially outward) with `f < 0` and `ρ > 0`,
`cross2D r v_g > 0`. -/
theorem southern_hemisphere_high_counterclockwise {ρ f : ℝ} (hρ : 0 < ρ) (hf : f < 0)
    {r gradP : Vec2} (hhigh : dot r gradP < 0) :
    0 < cross2D r (geostrophicWind ρ f gradP) := by
  rw [cross2D_geostrophicWind]
  exact div_pos_of_neg_of_neg hhigh (mul_neg_of_pos_of_neg hρ hf)

/-- **Buys Ballot's law (Southern Hemisphere):** for any nonzero pressure gradient `∇p ≠ 0` with
`ρ > 0` and `f < 0`, `cross2D ∇p v_g < 0` (the wind is rotated 90° clockwise from `∇p`, so with
your back to the wind, lower pressure lies to your right). -/
theorem buys_ballot_southern_hemisphere {ρ f : ℝ} (hρ : 0 < ρ) (hf : f < 0)
    {gradP : Vec2} (hne : gradP ≠ (0, 0)) :
    cross2D gradP (geostrophicWind ρ f gradP) < 0 :=
  southern_hemisphere_low_clockwise hρ hf (normSq_pos_of_ne_zero hne)

end

end Meteorology.Geostrophic

-- Print foundations for every theorem in Meteorology.Geostrophic
#print axioms Meteorology.Geostrophic.normSq_nonneg
#print axioms Meteorology.Geostrophic.normSq_pos_of_ne_zero
#print axioms Meteorology.Geostrophic.vecNorm_nonneg
#print axioms Meteorology.Geostrophic.rot90_rot90
#print axioms Meteorology.Geostrophic.geostrophicWind_balance
#print axioms Meteorology.Geostrophic.geostrophicWind_unique
#print axioms Meteorology.Geostrophic.geostrophicWind_dot_gradP
#print axioms Meteorology.Geostrophic.geostrophicWind_norm
#print axioms Meteorology.Geostrophic.geostrophicWind_norm_strictMono
#print axioms Meteorology.Geostrophic.cross2D_geostrophicWind
#print axioms Meteorology.Geostrophic.southern_hemisphere_low_clockwise
#print axioms Meteorology.Geostrophic.northern_hemisphere_low_counterclockwise
#print axioms Meteorology.Geostrophic.southern_hemisphere_high_counterclockwise
#print axioms Meteorology.Geostrophic.buys_ballot_southern_hemisphere
