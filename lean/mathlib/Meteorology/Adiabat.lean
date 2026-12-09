/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Meteorology.Hydrostatic

/-!
# Potential Temperature and the Hydrostatic Isentropic Lapse Rate

This module formalises Poisson's potential temperature definition:
```
  θ(T, p) = T · (p₀ / p)^(R / cp)
```
and derives the dry adiabatic lapse rate `Γ_d = g / cp` for a **hydrostatic isentropic column**,
where the same temperature profile `T(z)` enters both Poisson's formula `θ(T(z), p(z))` and the
ideal-gas hydrostatic balance `dp/dz = -ρ g`, `ρ = p / (R · T)`. Note that this module starts from
Poisson's formula for `θ` rather than formalising the first law of thermodynamics or a separate
displaced parcel temperature `T_parcel ≠ T_env`.

## Main results

1. `potentialTemp_pos` and `potentialTemp_at_ref`: `θ > 0` for positive `T, p, p₀`, and
   `θ(T, p₀) = T`.
2. `hasDerivWithinAt_potentialTemp` and `hasDerivAt_potentialTemp`: vertical derivative along any
   differentiable profile `(T(z), p(z))` with `p(z) > 0` and `p₀ > 0`:
   `dθ/dz = (dT/dz - (R / cp) · T · (dp/dz) / p) · (p₀ / p)^(R / cp)`.
3. `hasDerivWithinAt_potentialTemp_hydrostatic` and `hasDerivAt_potentialTemp_hydrostatic`:
   substituting hydrostatic balance `dp/dz = -p g / (R T)` (with `p₀, R, cp, T(z), p(z) > 0`)
   yields `dθ/dz = (dT/dz + g / cp) · (p₀ / p)^(R / cp)`.
4. `dry_adiabatic_lapse_rate` and `dry_adiabatic_lapse_rate_of_const_potentialTemp`:
   in a hydrostatic isentropic column (`dθ/dz = 0` or constant `θ`, `cp > 0`), `dT/dz = -g / cp`.
5. `dry_adiabat_temp_linear` and `dry_adiabat_temp_linear_satisfiable`: on any convex altitude
   domain `s ∋ 0`, a hydrostatic isentropic column has exact linear temperature profile
   `T(z) = T(0) - (g / cp) · z` on `s`; moreover, for every `T₀, p₀, R, cp, g > 0` and
   `0 ≤ H < cp · T₀ / g`, an explicit polytropic column on `[0, H]` satisfies all hypotheses
   (showing non-vacuity on bounded domains below the top `cp · T₀ / g`).
6. `static_stability_iff`: for a hydrostatic profile `(T, p)` with `HasDerivAt (θ ∘ (T, p)) dθ z`,
   `0 < dθ` holds if and only if the column lapse rate `-dT` is strictly less than `g / cp`.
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

/-- Helper factorisation separating reference pressure `p₀` from local pressure `p` when
`p₀, p > 0`: `θ(T, p) = T · p₀^(R / cp) · p^(-(R / cp))`. -/
lemma potentialTemp_eq_mul_rpow_neg {p₀ R cp T p : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p) :
    potentialTemp p₀ R cp T p = T * p₀ ^ (R / cp) * p ^ (-(R / cp)) := by
  unfold potentialTemp
  rw [Real.div_rpow hp₀.le hp.le, div_eq_mul_inv, ← Real.rpow_neg hp.le, mul_assoc]

/-- **Vertical derivative of potential temperature within a set `s`:** along any temperature and
pressure profiles `(T(z), p(z))` differentiable within `s` at `z` with `p(z) > 0` and `p₀ > 0`,
`dθ/dz = (dT - (R / cp) · T(z) · (dp / p(z))) · (p₀ / p(z))^(R / cp)`. -/
theorem hasDerivWithinAt_potentialTemp {s : Set ℝ} {T p : ℝ → ℝ} {p₀ R cp dT dp z : ℝ}
    (hp₀ : 0 < p₀) (hpz : 0 < p z)
    (hT : HasDerivWithinAt T dT s z) (hp : HasDerivWithinAt p dp s z) :
    HasDerivWithinAt (fun x => potentialTemp p₀ R cp (T x) (p x))
      ((dT - (R / cp) * T z * (dp / p z)) * (p₀ / p z) ^ (R / cp)) s z := by
  set α : ℝ := R / cp
  have hev : (fun x => potentialTemp p₀ R cp (T x) (p x)) =ᶠ[𝓝[s] z]
      (fun x => T x * p₀ ^ α * (p x) ^ (-α)) := by
    have hp_pos : ∀ᶠ x in 𝓝[s] z, 0 < p x := hp.continuousWithinAt.eventually (lt_mem_nhds hpz)
    filter_upwards [hp_pos] with x hx
    exact potentialTemp_eq_mul_rpow_neg hp₀ hx
  have heqz : potentialTemp p₀ R cp (T z) (p z) = T z * p₀ ^ α * (p z) ^ (-α) :=
    potentialTemp_eq_mul_rpow_neg hp₀ hpz
  have h1 : HasDerivWithinAt (fun x => T x * p₀ ^ α) (dT * p₀ ^ α) s z :=
    hT.mul_const (p₀ ^ α)
  have h2 : HasDerivWithinAt (fun x => (p x) ^ (-α)) (dp * (-α) * (p z) ^ (-α - 1)) s z :=
    hp.rpow_const (Or.inl hpz.ne')
  have hprod : HasDerivWithinAt (fun x => T x * p₀ ^ α * (p x) ^ (-α))
      (dT * p₀ ^ α * (p z) ^ (-α) +
        T z * p₀ ^ α * (dp * (-α) * (p z) ^ (-α - 1))) s z :=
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
  exact hprod.congr_of_eventuallyEq hev heqz

/-- **Vertical derivative of potential temperature:** along any differentiable temperature and
pressure profiles `(T(z), p(z))` with `p(z) > 0` and `p₀ > 0`,
`dθ/dz = (dT - (R / cp) · T(z) · (dp / p(z))) · (p₀ / p(z))^(R / cp)`. -/
theorem hasDerivAt_potentialTemp {T p : ℝ → ℝ} {p₀ R cp dT dp z : ℝ}
    (hp₀ : 0 < p₀) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z) (hp : HasDerivAt p dp z) :
    HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x))
      ((dT - (R / cp) * T z * (dp / p z)) * (p₀ / p z) ^ (R / cp)) z := by
  rw [← hasDerivWithinAt_univ] at hT hp ⊢
  exact hasDerivWithinAt_potentialTemp hp₀ hpz hT hp

/-- **Potential-temperature gradient in a hydrostatic column within `s`:** combining
`hasDerivWithinAt_potentialTemp` with ideal-gas hydrostatic balance `dp/dz = -(p / (R · T)) · g`
(with the same `T(z)` in `θ` and `ρ`, and `p₀, R, cp, T(z), p(z) > 0`) yields
`dθ/dz = (dT/dz + g / cp) · (p₀ / p)^(R / cp)`. -/
theorem hasDerivWithinAt_potentialTemp_hydrostatic {s : Set ℝ} {T p : ℝ → ℝ}
    {p₀ R cp g dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivWithinAt T dT s z)
    (hhydro : HasDerivWithinAt p (-(idealGasDensity R (T z) (p z) * g)) s z) :
    HasDerivWithinAt (fun x => potentialTemp p₀ R cp (T x) (p x))
      ((dT + dryAdiabaticLapseRate g cp) * (p₀ / p z) ^ (R / cp)) s z := by
  have h := hasDerivWithinAt_potentialTemp (R := R) (cp := cp) hp₀ hpz hT hhydro
  convert h using 1
  unfold dryAdiabaticLapseRate idealGasDensity
  field_simp [hR.ne', hcp.ne', hTz.ne', hpz.ne']
  ring

/-- **Potential-temperature gradient in a hydrostatic column:** combining
`hasDerivAt_potentialTemp` with ideal-gas hydrostatic balance `dp/dz = -(p / (R · T)) · g`
(with the same `T(z)` in `θ` and `ρ`, and `p₀, R, cp, T(z), p(z) > 0`) yields
`dθ/dz = (dT/dz + g / cp) · (p₀ / p)^(R / cp)`. -/
theorem hasDerivAt_potentialTemp_hydrostatic {T p : ℝ → ℝ} {p₀ R cp g dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z) :
    HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x))
      ((dT + dryAdiabaticLapseRate g cp) * (p₀ / p z) ^ (R / cp)) z := by
  rw [← hasDerivWithinAt_univ] at hT hhydro ⊢
  exact hasDerivWithinAt_potentialTemp_hydrostatic hp₀ hR hcp hTz hpz hT hhydro

/-- **Hydrostatic isentropic lapse rate (`dT/dz = -g / cp` from `dθ/dz = 0`):** in a hydrostatic
ideal-gas column with `p₀, R, cp, T(z), p(z) > 0` (the same `T(z)` appearing in Poisson's `θ` and
hydrostatic density `ρ = p / (R · T)`), vanishing vertical potential-temperature gradient forces
`dT/dz = -g / cp`. (This is a column relation from Poisson's definition of `θ`, not a separate
first-law parcel derivation.) -/
theorem dry_adiabatic_lapse_rate {T p : ℝ → ℝ} {p₀ R cp g dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z)
    (hadiab : HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x)) 0 z) :
    dT = -dryAdiabaticLapseRate g cp := by
  have hθ := hasDerivAt_potentialTemp_hydrostatic (cp := cp) hp₀ hR hcp hTz hpz hT hhydro
  have hzero : (dT + dryAdiabaticLapseRate g cp) * (p₀ / p z) ^ (R / cp) = 0 :=
    hθ.unique hadiab
  have hpos : 0 < (p₀ / p z) ^ (R / cp) := Real.rpow_pos_of_pos (div_pos hp₀ hpz) _
  have hsum : dT + dryAdiabaticLapseRate g cp = 0 := by
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact h1
    · exact absurd h2 hpos.ne'
  linarith

/-- In a hydrostatic column where `θ(T(x), p(x)) = θ₀` is constant in a neighbourhood of `z`
(here on all of `ℝ` for simplicity at a single point `z`), with `p₀, R, cp, T(z), p(z) > 0`,
`dT/dz = -g / cp`. -/
theorem dry_adiabatic_lapse_rate_of_const_potentialTemp {T p : ℝ → ℝ} {p₀ R cp g θ₀ dT z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z)
    (hconst : ∀ x, potentialTemp p₀ R cp (T x) (p x) = θ₀) :
    dT = -dryAdiabaticLapseRate g cp := by
  have hadiab : HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x)) 0 z := by
    have hfun : (fun x => potentialTemp p₀ R cp (T x) (p x)) = fun _ => θ₀ := funext hconst
    rw [hfun]
    exact hasDerivAt_const z θ₀
  exact dry_adiabatic_lapse_rate hp₀ hR hcp hTz hpz hT hhydro hadiab

/-- **Linear temperature profile of a hydrostatic isentropic column on a convex domain:**
on any convex altitude set `s ⊆ ℝ` containing `0`, if `p₀, R, cp > 0`, `T` and `p` are positive on
`s`, `T` is differentiable on `s`, hydrostatic balance `dp/dz = -ρ g` holds within `s`, and
potential temperature `θ` is constant on `s`, then `T(z) = T(0) - (g / cp) · z` for all `z ∈ s`. -/
theorem dry_adiabat_temp_linear {s : Set ℝ} {T p : ℝ → ℝ} {p₀ R cp g θ₀ : ℝ}
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp)
    (hTpos : ∀ z ∈ s, 0 < T z) (hppos : ∀ z ∈ s, 0 < p z)
    (hTdiff : DifferentiableOn ℝ T s)
    (hhydro : ∀ z ∈ s, HasDerivWithinAt p (-(idealGasDensity R (T z) (p z) * g)) s z)
    (hconst : ∀ z ∈ s, potentialTemp p₀ R cp (T z) (p z) = θ₀) :
    ∀ z ∈ s, T z = T 0 - dryAdiabaticLapseRate g cp * z := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · let I : Set ℝ := Set.Icc (min (0 : ℝ) z) (max (0 : ℝ) z)
    have hIsub : I ⊆ s := hs.ordConnected.uIcc_subset h0 hz
    have hlt : min (0 : ℝ) z < max (0 : ℝ) z := min_lt_max.mpr (Ne.symm hz0)
    have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlt
    let f : ℝ → ℝ := fun x => T x + dryAdiabaticLapseRate g cp * x
    have hf : ∀ x ∈ I, HasDerivWithinAt f 0 I x := by
      intro x hx
      have hx_s : x ∈ s := hIsub hx
      have hTx : HasDerivWithinAt T (derivWithin T I x) I x :=
        ((hTdiff x hx_s).mono hIsub).hasDerivWithinAt
      have hhydro_x : HasDerivWithinAt p (-(idealGasDensity R (T x) (p x) * g)) I x :=
        (hhydro x hx_s).mono hIsub
      have hθ := hasDerivWithinAt_potentialTemp_hydrostatic hp₀ hR hcp
        (hTpos x hx_s) (hppos x hx_s) hTx hhydro_x
      have hθ0 : HasDerivWithinAt (fun y => potentialTemp p₀ R cp (T y) (p y)) 0 I x :=
        (hasDerivWithinAt_const x I θ₀).congr (fun y hy => hconst y (hIsub hy)) (hconst x hx_s)
      have hzero :
          (derivWithin T I x + dryAdiabaticLapseRate g cp) * (p₀ / p x) ^ (R / cp) = 0 :=
        (hθ.derivWithin (hU x hx)).symm.trans (hθ0.derivWithin (hU x hx))
      have hpos : 0 < (p₀ / p x) ^ (R / cp) :=
        Real.rpow_pos_of_pos (div_pos hp₀ (hppos x hx_s)) _
      have hdT : derivWithin T I x = -dryAdiabaticLapseRate g cp := by
        rcases mul_eq_zero.mp hzero with h1 | h2
        · linarith
        · exact absurd h2 hpos.ne'
      have hlin : HasDerivWithinAt (fun y : ℝ => dryAdiabaticLapseRate g cp * y)
          (dryAdiabaticLapseRate g cp) I x := by
        simpa using ((hasDerivAt_id x).const_mul (dryAdiabaticLapseRate g cp)).hasDerivWithinAt
      have hsum := hTx.add hlin
      convert hsum using 1
      linarith
    have h0I : (0 : ℝ) ∈ I := ⟨min_le_left _ _, le_max_left _ _⟩
    have hzI : z ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
    have hnorm : ‖f z - f 0‖ ≤ 0 * ‖z - 0‖ :=
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun _ => (0 : ℝ)) hf (fun _ _ => by simp) h0I hzI
    have hEq : f z = f 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hnorm))
    have h0val : f 0 = T 0 := by simp [f]
    have hfz : T z + dryAdiabaticLapseRate g cp * z = T 0 := hEq.trans h0val
    linarith

/-- **Satisfiability witness for `dry_adiabat_temp_linear`:** for any physical constants
`T₀, p₀, R, cp, g > 0` and any finite column height `0 ≤ H < cp · T₀ / g`, the explicit
dry-adiabatic polytropic column `T(z) = T₀ - (g / cp) · z`, `p(z) = p₀ · (T(z) / T₀)^(cp / R)`
satisfies every hypothesis of `dry_adiabat_temp_linear` on the convex interval `s = [0, H]`.
In particular, the hypotheses of `dry_adiabat_temp_linear` are non-vacuous. -/
theorem dry_adiabat_temp_linear_satisfiable {T₀ p₀ R cp g H : ℝ}
    (hT₀ : 0 < T₀) (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp) (hg : 0 < g)
    (hH0 : 0 ≤ H) (hH : H < cp * T₀ / g) :
    Convex ℝ (Set.Icc (0 : ℝ) H) ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) H ∧
    ∃ T p : ℝ → ℝ,
      T 0 = T₀ ∧ p 0 = p₀ ∧
      (∀ z ∈ Set.Icc (0 : ℝ) H, 0 < T z) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) H, 0 < p z) ∧
      DifferentiableOn ℝ T (Set.Icc (0 : ℝ) H) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) H,
        HasDerivWithinAt p (-(idealGasDensity R (T z) (p z) * g)) (Set.Icc (0 : ℝ) H) z) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) H, potentialTemp p₀ R cp (T z) (p z) = T₀) := by
  let T : ℝ → ℝ := fun z => T₀ - dryAdiabaticLapseRate g cp * z
  let p : ℝ → ℝ := fun z => p₀ * (T z / T₀) ^ (cp / R)
  have hTpos : ∀ z ∈ Set.Icc (0 : ℝ) H, 0 < T z := by
    intro z hz
    have hΓ : 0 < dryAdiabaticLapseRate g cp := div_pos hg hcp
    have hlt : dryAdiabaticLapseRate g cp * z < dryAdiabaticLapseRate g cp * (cp * T₀ / g) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hz.2 hH) hΓ
    have htop : dryAdiabaticLapseRate g cp * (cp * T₀ / g) = T₀ := by
      unfold dryAdiabaticLapseRate
      field_simp [hg.ne', hcp.ne']
    show 0 < T₀ - dryAdiabaticLapseRate g cp * z
    linarith
  have hppos : ∀ z ∈ Set.Icc (0 : ℝ) H, 0 < p z := by
    intro z hz
    exact mul_pos hp₀ (Real.rpow_pos_of_pos (div_pos (hTpos z hz) hT₀) _)
  have hTdiff : DifferentiableOn ℝ T (Set.Icc (0 : ℝ) H) :=
    ((differentiable_id.const_mul (dryAdiabaticLapseRate g cp)).const_sub T₀).differentiableOn
  have hhydro : ∀ z ∈ Set.Icc (0 : ℝ) H,
      HasDerivWithinAt p (-(idealGasDensity R (T z) (p z) * g)) (Set.Icc (0 : ℝ) H) z := by
    intro z hz
    have hTz : 0 < T z := hTpos z hz
    have hq : 0 < T z / T₀ := div_pos hTz hT₀
    have hlin : HasDerivAt (fun x : ℝ => dryAdiabaticLapseRate g cp * x)
        (dryAdiabaticLapseRate g cp) z := by
      simpa using (hasDerivAt_id z).const_mul (dryAdiabaticLapseRate g cp)
    have hTderiv : HasDerivAt T (-dryAdiabaticLapseRate g cp) z :=
      hlin.const_sub T₀
    have hqderiv : HasDerivAt (fun x => T x / T₀) (-dryAdiabaticLapseRate g cp / T₀) z :=
      hTderiv.div_const T₀
    have hrpow : HasDerivAt (fun x => (T x / T₀) ^ (cp / R))
        ((-dryAdiabaticLapseRate g cp / T₀) * (cp / R) * (T z / T₀) ^ (cp / R - 1)) z :=
      hqderiv.rpow_const (Or.inl hq.ne')
    have hpderiv : HasDerivAt p
        (p₀ * ((-dryAdiabaticLapseRate g cp / T₀) * (cp / R) * (T z / T₀) ^ (cp / R - 1))) z :=
      hrpow.const_mul p₀
    have hEq :
        p₀ * ((-dryAdiabaticLapseRate g cp / T₀) * (cp / R) * (T z / T₀) ^ (cp / R - 1)) =
          -(idealGasDensity R (T z) (p z) * g) := by
      have hpow_sub : (T z / T₀) ^ (cp / R - 1) = (T z / T₀) ^ (cp / R) / (T z / T₀) := by
        rw [Real.rpow_sub hq, Real.rpow_one]
      rw [hpow_sub]
      unfold dryAdiabaticLapseRate idealGasDensity
      dsimp only [p]
      field_simp [hcp.ne', hT₀.ne', hR.ne', hTz.ne']
    rw [hEq] at hpderiv
    exact hpderiv.hasDerivWithinAt
  have hconst : ∀ z ∈ Set.Icc (0 : ℝ) H, potentialTemp p₀ R cp (T z) (p z) = T₀ := by
    intro z hz
    have hTz : 0 < T z := hTpos z hz
    have hq : 0 < T z / T₀ := div_pos hTz hT₀
    unfold potentialTemp
    dsimp only [p]
    have hdiv : p₀ / (p₀ * (T z / T₀) ^ (cp / R)) = ((T z / T₀) ^ (cp / R))⁻¹ := by
      rw [div_mul_eq_div_div, div_self hp₀.ne', one_div]
    rw [hdiv, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le]
    have hexp : -(cp / R) * (R / cp) = -1 := by
      field_simp [hR.ne', hcp.ne']
    rw [hexp, Real.rpow_neg_one]
    field_simp [hTz.ne', hT₀.ne']
  refine ⟨convex_Icc 0 H, ⟨le_rfl, hH0⟩, T, p, ?_, ?_, hTpos, hppos, hTdiff, hhydro, hconst⟩
  · simp [T]
  · simp [p, T, div_self hT₀.ne', Real.one_rpow]

/-- **Dry static stability criterion:** in a hydrostatic ideal-gas column (`p₀, R, cp, T(z), p(z) > 0`,
`HasDerivAt T dT z`, `HasDerivAt p (-ρ g) z`) with `HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x)) dθ z`,
the vertical potential-temperature gradient `dθ` is strictly positive if and only if the column
lapse rate `-dT` is strictly less than the dry adiabatic lapse rate `g / cp`. -/
theorem static_stability_iff {T p : ℝ → ℝ} {p₀ R cp g dT dθ z : ℝ}
    (hp₀ : 0 < p₀) (hR : 0 < R) (hcp : 0 < cp) (hTz : 0 < T z) (hpz : 0 < p z)
    (hT : HasDerivAt T dT z)
    (hhydro : HasDerivAt p (-(idealGasDensity R (T z) (p z) * g)) z)
    (hθ : HasDerivAt (fun x => potentialTemp p₀ R cp (T x) (p x)) dθ z) :
    0 < dθ ↔ -dT < dryAdiabaticLapseRate g cp := by
  have hθ' := hasDerivAt_potentialTemp_hydrostatic hp₀ hR hcp hTz hpz hT hhydro
  rw [hθ.unique hθ']
  have hpos : 0 < (p₀ / p z) ^ (R / cp) := Real.rpow_pos_of_pos (div_pos hp₀ hpz) _
  constructor
  · intro h
    have hsum : 0 < dT + dryAdiabaticLapseRate g cp := pos_of_mul_pos_left h hpos.le
    linarith
  · intro h
    exact mul_pos (by linarith) hpos

end

end Meteorology.Adiabat

-- Print foundations for every theorem and lemma in Meteorology.Adiabat
#print axioms Meteorology.Adiabat.potentialTemp_pos
#print axioms Meteorology.Adiabat.potentialTemp_at_ref
#print axioms Meteorology.Adiabat.potentialTemp_eq_mul_rpow_neg
#print axioms Meteorology.Adiabat.hasDerivWithinAt_potentialTemp
#print axioms Meteorology.Adiabat.hasDerivAt_potentialTemp
#print axioms Meteorology.Adiabat.hasDerivWithinAt_potentialTemp_hydrostatic
#print axioms Meteorology.Adiabat.hasDerivAt_potentialTemp_hydrostatic
#print axioms Meteorology.Adiabat.dry_adiabatic_lapse_rate
#print axioms Meteorology.Adiabat.dry_adiabatic_lapse_rate_of_const_potentialTemp
#print axioms Meteorology.Adiabat.dry_adiabat_temp_linear
#print axioms Meteorology.Adiabat.dry_adiabat_temp_linear_satisfiable
#print axioms Meteorology.Adiabat.static_stability_iff
