/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Meteorology.Hydrostatic

/-!
# Potential Temperature and the Dry Adiabatic Lapse Rate

This module formalises Poisson's potential temperature:
```
  θ(T, p) = T · (p₀ / p)^(R / cp)
```
and derives the dry adiabatic lapse rate `Γ_d = g / cp` from hydrostatic balance (`dp/dz = -ρ g`,
`ρ = p / (R · T)`) and conservation of potential temperature (`dθ/dz = 0`).

## Main results

1. `potentialTemp_pos` and `potentialTemp_at_ref`: `θ > 0` for positive `T, p, p₀`, and
   `θ(T, p₀) = T`.
2. `hasDerivAt_potentialTemp`: general vertical derivative along any differentiable profile
   `(T(z), p(z))` with `p(z) > 0`:
   `dθ/dz = (dT/dz - (R / cp) · T · (dp/dz) / p) · (p₀ / p)^(R / cp)`.
3. `hasDerivAt_potentialTemp_hydrostatic`: substituting hydrostatic balance `dp/dz = -p g / (R T)`
   yields `dθ/dz = (dT/dz + g / cp) · (p₀ / p)^(R / cp)`.
4. `dry_adiabatic_lapse_rate` and `dry_adiabatic_lapse_rate_of_const_potentialTemp`:
   along a dry adiabat (`dθ/dz = 0` or constant `θ`), `dT/dz = -g / cp`.
5. `dry_adiabat_temp_linear`: a globally dry-adiabatic hydrostatic column has exact linear
   temperature profile `T(z) = T(0) - (g / cp) · z`.
6. `static_stability_iff`: a hydrostatic layer is statically stable (`dθ/dz > 0`) if and only if
   the environmental lapse rate `-dT/dz` is strictly less than the dry adiabatic lapse rate `g / cp`.
-/

namespace Meteorology.Adiabat

open Filter Topology Meteorology.Hydrostatic

noncomputable section

/-- Potential temperature `θ = T · (p₀ / p)^(R / cp)` for reference pressure `p₀`, specific gas
constant `R`, specific heat capacity at constant pressure `cp`, temperature `T` (K), and
pressure `p`. -/
def potentialTemp (p₀ R cp T p : ℝ) : ℝ :=
  T * (p₀ / p) ^ (R / cp)

/-- Dry adiabatic lapse rate `Γ_d = g / cp`. -/
def dryAdiabaticLapseRate (g cp : ℝ) : ℝ :=
  g / cp

/-- Potential temperature is strictly positive when `p₀, T, p > 0`. -/
theorem potentialTemp_pos {p₀ R cp T p : ℝ} (hp₀ : 0 < p₀) (hT : 0 < T) (hp : 0 < p) :
    0 < potentialTemp p₀ R cp T p :=
  mul_pos hT (Real.rpow_pos_of_pos (div_pos hp₀ hp) _)

/-- At the reference pressure `p = p₀ > 0`, potential temperature equals actual temperature `T`. -/
theorem potentialTemp_at_ref {p₀ : ℝ} (hp₀ : 0 < p₀) (R cp T : ℝ) :
    potentialTemp p₀ R cp T p₀ = T := by
  unfold potentialTemp
  rw [div_self hp₀.ne', Real.one_rpow, mul_one]

/-- Factorisation separating reference pressure `p₀` from local pressure `p` when `p₀, p > 0`:
`θ(T, p) = T · p₀^(R / cp) · p^(-(R / cp))`. -/
theorem potentialTemp_eq_mul_rpow_neg {p₀ R cp T p : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p) :
    potentialTemp p₀ R cp T p = T * p₀ ^ (R / cp) * p ^ (-(R / cp)) := by
  unfold potentialTemp
  rw [Real.div_rpow hp₀.le hp.le, div_eq_mul_inv, ← Real.rpow_neg hp.le, mul_assoc]

/-- **Vertical derivative of potential temperature:** along any differentiable temperature and
pressure profiles `(T(z), p(z))` with `p(z) > 0` and `p₀ > 0`,
`dθ/dz = (dT - (R / cp) · T(z) · (dp / p(z))) · (p₀ / p(z))^(R / cp)`. -/
theorem hasDerivAt_potentialTemp {T p : ℝ → ℝ} {p₀ R cp dT dp z : ℝ}
    (hp₀ : 0 < p₀) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z) (hp : HasDerivAt p dp z) :
    HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x))
      ((dT - (R / cp) * T z * (dp / p z)) * (p₀ / p z) ^ (R / cp)) z := by
  set α : ℝ := R / cp
  have hev : (fun x => potentialTemp p₀ R cp (T x) (p x)) =ᶠ[𝓝 z]
      (fun x => T x * p₀ ^ α * (p x) ^ (-α)) := by
    have hp_pos : ∀ᶠ x in 𝓝 z, 0 < p x := hp.continuousAt.eventually (lt_mem_nhds hpz)
    filter_upwards [hp_pos] with x hx
    exact potentialTemp_eq_mul_rpow_neg hp₀ hx
  have h1 : HasDerivAt (fun x => T x * p₀ ^ α) (dT * p₀ ^ α) z :=
    hT.mul_const (p₀ ^ α)
  have h2 : HasDerivAt (fun x => (p x) ^ (-α)) (dp * (-α) * (p z) ^ (-α - 1)) z :=
    hp.rpow_const (Or.inl hpz.ne')
  have hprod : HasDerivAt (fun x => T x * p₀ ^ α * (p x) ^ (-α))
      (dT * p₀ ^ α * (p z) ^ (-α) +
        T z * p₀ ^ α * (dp * (-α) * (p z) ^ (-α - 1))) z :=
    h1.mul h2
  have hEq :
      dT * p₀ ^ α * (p z) ^ (-α) +
          T z * p₀ ^ α * (dp * (-α) * (p z) ^ (-α - 1)) =
        (dT - α * T z * (dp / p z)) * (p₀ / p z) ^ α := by
    have hpow_sub : (p z) ^ (-α - 1) = (p z) ^ (-α) / p z := by
      rw [Real.rpow_sub hpz, Real.rpow_one]
    have hdiv_pow : (p₀ / p z) ^ α = p₀ ^ α * (p z) ^ (-α) := by
      rw [Real.div_rpow hp₀.le hpz.le, div_eq_mul_inv, ← Real.rpow_neg hpz.le]
    rw [hpow_sub, hdiv_pow]
    ring
  rw [hEq] at hprod
  exact hprod.congr_of_eventuallyEq hev

/-- **Potential-temperature gradient in a hydrostatic atmosphere:** combining
`hasDerivAt_potentialTemp` with hydrostatic balance `dp/dz = -(p / (R · T)) · g` yields
`dθ/dz = (dT/dz + g / cp) · (p₀ / p)^(R / cp)`. -/
theorem hasDerivAt_potentialTemp_hydrostatic {T p : ℝ → ℝ} {p₀ R cp g dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z) :
    HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x))
      ((dT + dryAdiabaticLapseRate g cp) * (p₀ / p z) ^ (R / cp)) z := by
  have h := hasDerivAt_potentialTemp (R := R) (cp := cp) hp₀ hpz hT hhydro
  convert h using 1
  unfold dryAdiabaticLapseRate idealGasDensity
  field_simp [hR.ne', hTz.ne', hpz.ne']
  ring

/-- **Dry adiabatic lapse rate (`dT/dz = -g / cp` from `dθ/dz = 0`):** in a hydrostatic ideal-gas
atmosphere with `p₀, R, T(z), p(z) > 0`, vanishing vertical potential-temperature gradient forces
`dT/dz = -g / cp`. -/
theorem dry_adiabatic_lapse_rate {T p : ℝ → ℝ} {p₀ R cp g dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z)
    (hadiab : HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x)) 0 z) :
    dT = -dryAdiabaticLapseRate g cp := by
  have hθ := hasDerivAt_potentialTemp_hydrostatic (cp := cp) hp₀ hR hTz hpz hT hhydro
  have hzero : (dT + dryAdiabaticLapseRate g cp) * (p₀ / p z) ^ (R / cp) = 0 :=
    hθ.unique hadiab
  have hpos : 0 < (p₀ / p z) ^ (R / cp) := Real.rpow_pos_of_pos (div_pos hp₀ hpz) _
  have hsum : dT + dryAdiabaticLapseRate g cp = 0 := by
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact h1
    · exact absurd h2 hpos.ne'
  linarith

/-- Along an exact dry adiabat where `θ(T(x), p(x)) = θ₀` is constant, hydrostatic balance forces
`dT/dz = -g / cp`. -/
theorem dry_adiabatic_lapse_rate_of_const_potentialTemp {T p : ℝ → ℝ} {p₀ R cp g θ₀ dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z)
    (hconst : ∀ x, potentialTemp p₀ R cp (T x) (p x) = θ₀) :
    dT = -dryAdiabaticLapseRate g cp := by
  have hadiab : HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x)) 0 z := by
    have hfun : (fun x => potentialTemp p₀ R cp (T x) (p x)) = fun _ => θ₀ := funext hconst
    rw [hfun]
    exact hasDerivAt_const z θ₀
  exact dry_adiabatic_lapse_rate hp₀ hR hTz hpz hT hhydro hadiab

/-- **Linear temperature profile of a dry-adiabatic hydrostatic column:** if `T` is differentiable
on `ℝ`, `θ` is constant everywhere, and hydrostatic balance holds at every altitude, then
`T(z) = T(0) - (g / cp) · z`. -/
theorem dry_adiabat_temp_linear {T p : ℝ → ℝ} {p₀ R cp g θ₀ : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R)
    (hTpos : ∀ z, 0 < T z) (hppos : ∀ z, 0 < p z)
    (hTdiff : Differentiable ℝ T)
    (hhydro : ∀ z, HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z)
    (hconst : ∀ z, potentialTemp p₀ R cp (T z) (p z) = θ₀) :
    ∀ z, T z = T 0 - dryAdiabaticLapseRate g cp * z := by
  let f : ℝ → ℝ := fun z => T z + dryAdiabaticLapseRate g cp * z
  have hf : ∀ z, HasDerivAt f 0 z := by
    intro z
    have hTz : HasDerivAt T (deriv T z) z := (hTdiff z).hasDerivAt
    have hdT : deriv T z = -dryAdiabaticLapseRate g cp :=
      dry_adiabatic_lapse_rate_of_const_potentialTemp hp₀ hR (hTpos z) (hppos z)
        hTz (hhydro z) hconst
    have hlin : HasDerivAt (fun x : ℝ => dryAdiabaticLapseRate g cp * x)
        (dryAdiabaticLapseRate g cp) z := by
      simpa using (hasDerivAt_id z).const_mul (dryAdiabaticLapseRate g cp)
    have hsum := hTz.add hlin
    convert hsum using 1
    linarith
  have hf_diff : Differentiable ℝ f := fun z => (hf z).differentiableAt
  have hf_deriv : ∀ z, deriv f z = 0 := fun z => (hf z).deriv
  intro z
  have hEq : f z = f 0 := is_const_of_deriv_eq_zero hf_diff hf_deriv z 0
  have h0 : f 0 = T 0 := by simp [f]
  have hfz : T z + dryAdiabaticLapseRate g cp * z = T 0 := hEq.trans h0
  linarith

/-- **Dry static stability criterion:** in a hydrostatic layer (`p₀, R, T(z), p(z) > 0`), the
vertical potential-temperature gradient `dθ/dz` is strictly positive if and only if the
environmental lapse rate `-dT/dz` is strictly less than the dry adiabatic lapse rate `g / cp`. -/
theorem static_stability_iff {p₀ R cp g dT pz : ℝ} (hp₀ : 0 < p₀) (hpz : 0 < pz) :
    0 < (dT + dryAdiabaticLapseRate g cp) * (p₀ / pz) ^ (R / cp) ↔
      -dT < dryAdiabaticLapseRate g cp := by
  have hpos : 0 < (p₀ / pz) ^ (R / cp) := Real.rpow_pos_of_pos (div_pos hp₀ hpz) _
  constructor
  · intro h
    have hsum : 0 < dT + dryAdiabaticLapseRate g cp := pos_of_mul_pos_left h hpos.le
    linarith
  · intro h
    exact mul_pos (by linarith) hpos

end

end Meteorology.Adiabat

-- Print foundations for every theorem in Meteorology.Adiabat
#print axioms Meteorology.Adiabat.potentialTemp_pos
#print axioms Meteorology.Adiabat.potentialTemp_at_ref
#print axioms Meteorology.Adiabat.potentialTemp_eq_mul_rpow_neg
#print axioms Meteorology.Adiabat.hasDerivAt_potentialTemp
#print axioms Meteorology.Adiabat.hasDerivAt_potentialTemp_hydrostatic
#print axioms Meteorology.Adiabat.dry_adiabatic_lapse_rate
#print axioms Meteorology.Adiabat.dry_adiabatic_lapse_rate_of_const_potentialTemp
#print axioms Meteorology.Adiabat.dry_adiabat_temp_linear
#print axioms Meteorology.Adiabat.static_stability_iff
