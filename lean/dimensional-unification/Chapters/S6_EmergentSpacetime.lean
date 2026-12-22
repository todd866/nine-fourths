import DimensionalUnification.Core.Horizon

/-!
# Chapter 6: Emergent `3+1` Spacetime and Thermodynamic Gravity

Three convergent results establish the macroscopic `3+1` anchor geometry and its thermodynamic
gravity equation:

1. **Route A to `d = 3` (escape + orbital stability):**
   For the central effective potential `V_eff(d, L, GM, r) = L²/(2r²) - GM/r^(d-2)` (`d ≥ 3`),
   a circular orbit (`V_eff'(r₀) = 0`) is radially stable (`V_eff''(r₀) > 0`) **if and only if
   `d < 4`** (`ehrenfest_stability_iff_lt_four`). Combined with escape/transience (`3 ≤ d`), this
   uniquely selects **`d = 3`** (`dim_three_of_escape_and_stability`).
   COMPARISON, not an emergent derivation: Route A places orbits in a Newtonian potential in an
   assumed `d`-dimensional space. In the programme spacetime is emergent (nine-fourths
   `docs/ONTOLOGY.md`, premises 1, 3, 25), so Route A only checks that the emergent `d = 3` is
   the one in which assumed-space orbits are stable.
2. **Route B to `d = 3` (`9/4` reversible efficiency + record packing):**
   For whole exponent `w = 9/4` and cubic non-cancelling record work `m = 3`, a spatial dimension
   `d` satisfies `d = w / (m - w)` **if and only if `d = 3`**, yielding record time exponent
   `3 / (d + 1) = 3 / 4` (`nine_fourths_matching_dim_eq_three`). The input `w = 9/4` is derived
   in `IsotropyFromSync` (`nine_fourths_of_sync`) from synchronisation of the record's own
   counts, given the named hypothesis `SeparationsShared`; no space, metric or clock enters.
3. **Thermodynamic gravity (Jacobson 1995, null-cone characterization):**
   Over a connected spacetime region of dimension `D ≥ 3` (specifically `D = 4 = 3 + 1`) equipped
   with `SpacetimeHorizonField`, the Clausius equilibrium law `δQ = T_U η δA` across all null
   horizon generators holds **if and only if** Einstein's field equation
   `R - (1/2 tr_G R) G + Λ G = 8π G_N T` holds with `G_N = 1 / (4 ħ η)`
   (`clausius_iff_einstein_standard`).

**Scope note on gravity inputs:** deriving `SpacetimeHorizonField`'s geometric/balance fields
from a link-count field (`LinkField`, `Whole.Links`, `Whole.Balanced`, uniform `Λ`) is tracked
as the active frontier in `todd866/nine-fourths` (`WholeField.lean`, PR `#448`).

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S6

open Matrix

/-! ## Section 1: Route A to `d = 3` — Ehrenfest Orbital Stability -/

/-- Effective central potential in `d` spatial dimensions (`d ≥ 3`). -/
noncomputable def effectivePotential (d : ℕ) (L GM r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) - GM / r ^ (d - 2)

/-- First radial derivative of `effectivePotential` for `r ≠ 0` and `d ≥ 3`. -/
noncomputable def effPotDeriv (d : ℕ) (L GM r : ℝ) : ℝ :=
  -L ^ 2 / r ^ 3 + ((d - 2 : ℕ) : ℝ) * GM / r ^ (d - 1)

/-- Second radial derivative of `effectivePotential` for `r ≠ 0` and `d ≥ 3`. -/
noncomputable def effPotSecondDeriv (d : ℕ) (L GM r : ℝ) : ℝ :=
  3 * L ^ 2 / r ^ 4 - ((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * GM / r ^ d

theorem hasDerivAt_effectivePotential {d : ℕ} (hd : 3 ≤ d) {L GM r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effectivePotential d L GM) (effPotDeriv d L GM r) r := by
  have h1 : HasDerivAt (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) (-L ^ 2 / r ^ 3) r := by
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * r) r := by
      have := (hasDerivAt_pow 2 r).const_mul 2
      convert this using 1; ring
    have hden_ne : 2 * r ^ 2 ≠ 0 := by positivity
    have := (hasDerivAt_const r (L ^ 2)).div hpow hden_ne
    convert this using 1
    field_simp [hr]
    ring
  have h2 : HasDerivAt (fun x : ℝ => GM / x ^ (d - 2))
      (-(((d - 2 : ℕ) : ℝ) * GM / r ^ (d - 1))) r := by
    have hpow := hasDerivAt_pow (d - 2) r
    have hden_ne : r ^ (d - 2) ≠ 0 := pow_ne_zero _ hr
    have := (hasDerivAt_const r GM).div hpow hden_ne
    convert this using 1
    have hsub1 : d - 2 - 1 = d - 3 := by omega
    have hpow_eq : r ^ (d - 1) = r ^ (d - 2) * r := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    have hpow_eq2 : r ^ (d - 2) = r ^ (d - 3) * r := by
      rw [show d - 2 = (d - 3) + 1 by omega, pow_succ]
    rw [hsub1, hpow_eq, hpow_eq2]
    field_simp [hr]
    ring
  convert h1.sub h2 using 1
  · funext x; rfl
  · unfold effPotDeriv; ring

theorem hasDerivAt_effPotDeriv {d : ℕ} (hd : 3 ≤ d) {L GM r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (effPotDeriv d L GM) (effPotSecondDeriv d L GM r) r := by
  have h1 : HasDerivAt (fun x : ℝ => -L ^ 2 / x ^ 3) (3 * L ^ 2 / r ^ 4) r := by
    have hden_ne : r ^ 3 ≠ 0 := pow_ne_zero _ hr
    have := (hasDerivAt_const r (-L ^ 2)).div (hasDerivAt_pow 3 r) hden_ne
    convert this using 1
    field_simp [hr]
    ring
  have h2 : HasDerivAt (fun x : ℝ => ((d - 2 : ℕ) : ℝ) * GM / x ^ (d - 1))
      (-(((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * GM / r ^ d)) r := by
    have hden_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr
    have := (hasDerivAt_const r (((d - 2 : ℕ) : ℝ) * GM)).div (hasDerivAt_pow (d - 1) r) hden_ne
    convert this using 1
    have hsub : d - 1 - 1 = d - 2 := by omega
    have hpow_eq : r ^ d = r ^ (d - 1) * r := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
    have hpow_eq2 : r ^ (d - 1) = r ^ (d - 2) * r := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega]
      rw [pow_succ]
    rw [hsub, hpow_eq, hpow_eq2]
    field_simp [hr]
    ring
  convert h1.add h2 using 1
  · funext x; rfl
  · unfold effPotSecondDeriv; ring

/-- **Ehrenfest stability criterion:** at a circular orbit (`effPotDeriv d L GM r₀ = 0`) with
`d ≥ 3`, `GM > 0`, and `r₀ > 0`, radial stability (`0 < effPotSecondDeriv d L GM r₀`) holds iff
**`d < 4`**. -/
theorem ehrenfest_stability_iff_lt_four {d : ℕ} (hd : 3 ≤ d)
    {L GM r₀ : ℝ} (hGM : 0 < GM) (hr₀ : 0 < r₀)
    (hcirc : effPotDeriv d L GM r₀ = 0) :
    0 < effPotSecondDeriv d L GM r₀ ↔ d < 4 := by
  have hLsq : L ^ 2 / r₀ ^ 4 = ((d - 2 : ℕ) : ℝ) * GM / r₀ ^ d := by
    unfold effPotDeriv at hcirc
    rw [neg_div] at hcirc
    have hmul : L ^ 2 / r₀ ^ 3 = ((d - 2 : ℕ) : ℝ) * GM / r₀ ^ (d - 1) := by linarith
    have hpow1 : r₀ ^ 4 = r₀ ^ 3 * r₀ := by ring
    have hpow2 : r₀ ^ d = r₀ ^ (d - 1) * r₀ := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow1, hpow2, ← div_div, ← div_div, hmul]
  have hcurv : effPotSecondDeriv d L GM r₀ =
      ((d - 2 : ℕ) : ℝ) * (4 - (d : ℝ)) * (GM / r₀ ^ d) := by
    unfold effPotSecondDeriv
    have hrew : 3 * L ^ 2 / r₀ ^ 4 = 3 * (L ^ 2 / r₀ ^ 4) := by ring
    rw [hrew, hLsq]
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hcast]
    ring
  rw [hcurv]
  have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscale_pos : 0 < GM / r₀ ^ d := div_pos hGM (pow_pos hr₀ d)
  constructor
  · intro hpos
    have h4 : 0 < 4 - (d : ℝ) := by
      by_contra hle
      push Not at hle
      have : ((d - 2 : ℕ) : ℝ) * (4 - (d : ℝ)) * (GM / r₀ ^ d) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd2_pos.le hle) hscale_pos.le
      linarith
    have hltR : (d : ℝ) < 4 := by linarith
    exact_mod_cast hltR
  · intro hlt
    have h4 : 0 < 4 - (d : ℝ) := by
      have : (d : ℝ) < 4 := by exact_mod_cast hlt
      linarith
    exact mul_pos (mul_pos hd2_pos h4) hscale_pos

/-- **Route A uniquely selects `d = 3`** (a comparison within assumed `d`-dimensional space, not
an emergent derivation): combining escape/transience (`3 ≤ d`) and radial
stability of a circular orbit yields `d = 3`. -/
theorem dim_three_of_escape_and_stability {d : ℕ} (hd : 3 ≤ d)
    {L GM r₀ : ℝ} (hGM : 0 < GM) (hr₀ : 0 < r₀)
    (hcirc : effPotDeriv d L GM r₀ = 0)
    (hstab : 0 < effPotSecondDeriv d L GM r₀) :
    d = 3 := by
  have hlt := (ehrenfest_stability_iff_lt_four hd hGM hr₀ hcirc).mp hstab
  omega

/-! ## Section 2: Route B to `d = 3` — `9/4` Efficiency and Record Packing -/

/-- For whole exponent `w = 9/4` and cubic non-cancelling record work `m = 3`, a spatial
dimension `d` keeps pace with the reversible whole iff **`d = 3`**, with record time exponent
`3 / (d + 1) = 3 / 4`. -/
theorem nine_fourths_matching_dim_eq_three (d : ℕ) :
    ((d : ℝ) = ((9 : ℝ) / 4) / (3 - (9 : ℝ) / 4)) ↔ d = 3 := by
  have hval : ((9 : ℝ) / 4) / (3 - (9 : ℝ) / 4) = 3 := by norm_num
  rw [hval]
  exact_mod_cast Iff.rfl

theorem record_time_exponent_at_three : (3 : ℝ) / ((3 : ℕ) + 1 : ℝ) = (3 : ℝ) / 4 := by
  norm_num

/-! Section 3, thermodynamic gravity, is `Core/Horizon.lean`. -/

end DimensionalUnification.S6
