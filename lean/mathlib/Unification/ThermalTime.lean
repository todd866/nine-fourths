import Unification.BlackHole
import Unification.MeasuredSpacetime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermal time and the Tolman–Ehrenfest law

Connes and Rovelli (1994) propose that the statistical state of a system fixes
its time flow: the thermal time of a state is the modular flow of that state.
Rovelli and Smerlak (2011) read the Tolman–Ehrenfest law with it: a system in
equilibrium in a gravitational field is not at uniform temperature, and the local
temperature is the rate of thermal time against proper time.

This module keeps only the arithmetic of that reading. A static spacetime
enters as a lapse `N : M → ℝ`, with `N x > 0`: Killing time `t` and proper time
are related by `properTime N x t = N x * t`. A Gibbs state `e^{-β H}` for the
Killing-time Hamiltonian enters as its inverse temperature `β`, with the
temperature of the Killing clock written `killingTemperature β = 1 / β`
(`k_B = 1`, the unit of `Unification.Unruh.gibbsWeight`, whose exponent is
`β ħ ω`).

**Definitions taken from the literature, not derived here.** The thermal time
of a Gibbs state is its modular flow parameter. For `e^{-β H}` that flow is the
Hamiltonian flow with `t = ħ β θ` (Connes and Rovelli 1994; Rovelli and Smerlak
2011, eq. 5, in units `ħ = k_B = 1`). The sign is the one Connes and Rovelli
choose: they reverse the usual sign of the modular group (their footnote 3), so
thermal time runs the same way as Hamiltonian time; in the usual sign the same
modular parameter is `−t / (ħ β)`. This is `modularTime` and
`killingTime_eq_scale`. Nothing here constructs a modular operator or proves a
Tomita–Takesaki statement. Rovelli and Smerlak set `ħ = 1`, where the modular
parameter and `thermalTime ħ β t = t / β` coincide.

**What is proved.**
- `thermalTimeOfProper_hasDeriv`: along a static worldline, thermal time is a
  linear function of proper time with slope `killingTemperature β / N x`.
  That slope is `localTemperature`, the definition of Rovelli and Smerlak.
- `tolmanEhrenfest`: `localTemperature · N` is the same constant at every point.
- `globalThermalTime_of_tolman`, `equal_thermal_readings_iff`: conversely, a
  field of rates whose product with `N` is a *positive* constant gives one
  global thermal time. Constant zero gives agreement only: all readings are
  zero and `θ` is not injective.
- `same_reading_iff_constant`: the clocks agree if and only if `T · N` is
  constant, zero included.
- `temperatureField_iff_gibbs`: such a field is `localTemperature N ħ β` for
  a positive `β`, with `1 / β` the constant. That is a statement about rate
  fields. No Hamiltonian, state or equilibrium condition is formalised, so it
  is not a characterisation of Gibbs states.
- `rindler_localTemperature`, `measurer_temperature_is_tolman_scaled`: the
  Rindler lapse `N x = a x / c²` gives `ħ c / (2π x)`, which at `x = ℓ` is the
  measurer temperature of `Unification.MeasuredSpacetime`.
- `rindler_localTemperature_strictAnti`,
  `schwarzschild_localTemperature_strictAnti`: two lapses with `N` not
  constant and the resulting temperature field not constant.
-/

namespace Unification.ThermalTime

open Unification.Unruh
open Filter
open scoped Topology

noncomputable section

variable {M : Type*}

theorem unruhTemperature_pos {ħ κ : ℝ} (_hħ : 0 < ħ) (hκ : 0 < κ) :
    0 < unruhTemperature ħ κ := by
  unfold unruhTemperature
  positivity

/-! ### 1. Thermal time of a Gibbs state -/

/-- Temperature of the Killing clock, written `T_∞` in the Tolman–Ehrenfest
law: the inverse of the inverse temperature `β` (`k_B = 1`). -/
def killingTemperature (β : ℝ) : ℝ := 1 / β

theorem killingTemperature_eq (β : ℝ) : killingTemperature β = 1 / β := rfl

/-- A Gibbs state whose temperature is `θ` has inverse temperature `1 / θ`. -/
theorem killingTemperature_one_div {θ : ℝ} :
    killingTemperature (1 / θ) = θ := one_div_one_div θ

/-- Modular time `θ` of the Gibbs state `e^{-β H}`: the parameter of its
modular flow, in the sign convention of Connes and Rovelli (reversed from the
usual one). The Killing time is `ħ β θ`. -/
def modularTime (ħ β : ℝ) (t : ℝ) : ℝ := t / (ħ * β)

/-- Thermal time in the normalisation of Rovelli and Smerlak (`ħ = 1`): the
modular time multiplied by `ħ`, so that one unit of Killing time at temperature
`1 / β` is `1 / β` units of thermal time. -/
def thermalTime (_ħ β : ℝ) (t : ℝ) : ℝ := t / β

/-- **The thermal-time scaling of a Gibbs state.** The Killing time is the
modular time scaled by `ħ β`. The scaling is literature input (Connes and
Rovelli 1994; Rovelli and Smerlak 2011, eq. 5); this is the arithmetic of the
two parameters. -/
theorem killingTime_eq_scale {ħ β : ℝ} (h : ħ * β ≠ 0) (t : ℝ) :
    (ħ * β) * modularTime ħ β t = t :=
  calc (ħ * β) * modularTime ħ β t = t / (ħ * β) * (ħ * β) := mul_comm _ _
    _ = t := div_mul_cancel₀ t h

theorem modularTime_eq {ħ β : ℝ} (t : ℝ) :
    modularTime ħ β t = thermalTime ħ β t / ħ := by
  unfold modularTime thermalTime
  rw [div_div, mul_comm β ħ]

/-- Thermal time is the modular time scaled by `ħ`. -/
theorem thermalTime_eq_hbar_mul {ħ β : ℝ} (hħ : ħ ≠ 0) (t : ℝ) :
    thermalTime ħ β t = ħ * modularTime ħ β t := by
  have hinv : (ħ * β)⁻¹ = ħ⁻¹ * β⁻¹ := by
    rw [mul_inv_rev ħ β, mul_comm]
  unfold thermalTime modularTime
  rw [div_eq_mul_inv, div_eq_mul_inv, hinv]
  calc t * β⁻¹ = (ħ * ħ⁻¹) * (t * β⁻¹) := by rw [mul_inv_cancel₀ hħ, one_mul]
    _ = ħ * (t * (ħ⁻¹ * β⁻¹)) := by ring

/-- Thermal time is Killing time at the rate `1 / β`. -/
theorem thermalTime_eq_killingTemperature (ħ β : ℝ) (t : ℝ) :
    thermalTime ħ β t = killingTemperature β * t := by
  rw [killingTemperature_eq]
  unfold thermalTime
  rw [div_eq_mul_inv, one_div, mul_comm]

/-! ### 2. Proper time and local temperature -/

/-- Proper time elapsed along the static worldline through `x` while Killing
time `t` elapses: `dτ = N dt`. -/
def properTime (N : M → ℝ) (x : M) (t : ℝ) : ℝ := N x * t

/-- Thermal time elapsed along the static worldline through `x`, as a function
of the proper time `τ` elapsed there. Inverting `τ = N x · t` gives
`t = τ / N x`. -/
def thermalTimeOfProper (N : M → ℝ) (x : M) (ħ β : ℝ) : ℝ → ℝ :=
  fun τ => thermalTime ħ β (τ / N x)

/-- Thermal time is linear in proper time. -/
theorem thermalTimeOfProper_apply (N : M → ℝ) (x : M) (ħ β : ℝ) (τ : ℝ) :
    thermalTimeOfProper N x ħ β τ = thermalTime ħ β 1 * (τ / N x) := by
  unfold thermalTimeOfProper thermalTime
  rw [div_eq_mul_inv, one_div]
  ring

theorem thermalTimeOfProper_eq {N : M → ℝ} {x : M} (hN : N x ≠ 0) (ħ β : ℝ)
    (t : ℝ) :
    thermalTimeOfProper N x ħ β (properTime N x t) = thermalTime ħ β t := by
  unfold thermalTimeOfProper properTime
  congr 1
  field_simp [hN]

/-- Along a static worldline, thermal time is linear in proper time. The
auxiliary form carries the slope before simplification. -/
private theorem thermalTimeOfProper_hasDeriv_aux (N : M → ℝ) (x : M) (ħ β : ℝ)
    (τ₀ : ℝ) :
    HasDerivAt (thermalTimeOfProper N x ħ β) (thermalTime ħ β 1 * (1 / N x)) τ₀ := by
  have hfun : thermalTimeOfProper N x ħ β =
      (fun _ => thermalTime ħ β 1) * fun τ => id τ / N x := by
    funext τ
    exact thermalTimeOfProper_apply N x ħ β τ
  have h1 := (hasDerivAt_const τ₀ (thermalTime ħ β 1)).mul
    ((hasDerivAt_id τ₀).div_const (N x))
  rw [zero_mul, zero_add] at h1
  rw [hfun]
  exact h1

/-- Along a static worldline, thermal time is linear in proper time with slope
`killingTemperature β / N x`. -/
theorem thermalTimeOfProper_hasDeriv (N : M → ℝ) (x : M) (ħ β : ℝ) (τ₀ : ℝ) :
    HasDerivAt (thermalTimeOfProper N x ħ β) (killingTemperature β / N x) τ₀ := by
  refine (thermalTimeOfProper_hasDeriv_aux N x ħ β τ₀).congr_deriv ?_
  rw [thermalTime, killingTemperature_eq]
  ring

/-- **Local temperature** (Rovelli and Smerlak 2011, eq. 8): the rate of
thermal time per unit proper time at `x`. -/
def localTemperature (N : M → ℝ) (ħ β : ℝ) (x : M) : ℝ :=
  deriv (thermalTimeOfProper N x ħ β) 0

/-- The rate is `T_∞ / N x`: local temperature is the Killing temperature
divided by the lapse. -/
theorem localTemperature_eq (N : M → ℝ) (ħ β : ℝ) (x : M) :
    localTemperature N ħ β x = killingTemperature β / N x := by
  unfold localTemperature
  exact (thermalTimeOfProper_hasDeriv N x ħ β 0).deriv

/-- A Gibbs state of temperature `θ` is locally at `θ / N x`. -/
theorem localTemperature_one_div (N : M → ℝ) (x : M) (ħ θ : ℝ) :
    localTemperature N ħ (1 / θ) x = θ / N x := by
  rw [localTemperature_eq, killingTemperature_one_div]

/-- Temperature is the speed of thermal time against proper time, at every
starting proper time. -/
theorem thermalTime_rate (N : M → ℝ) (ħ β : ℝ) (x : M) (τ₀ : ℝ) :
    HasDerivAt (thermalTimeOfProper N x ħ β) (localTemperature N ħ β x) τ₀ := by
  rw [localTemperature_eq]
  exact thermalTimeOfProper_hasDeriv N x ħ β τ₀

theorem localTemperature_pos {N : M → ℝ} {ħ β : ℝ} {x : M} (hβ : 0 < β)
    (hN : 0 < N x) : 0 < localTemperature N ħ β x := by
  rw [localTemperature_eq]
  exact div_pos (one_div_pos.mpr hβ) hN

/-- Thermal time is local temperature times proper time. -/
theorem thermalTime_eq_rate_mul_proper {N : M → ℝ} {x : M} (hN : N x ≠ 0)
    {ħ β : ℝ} (t : ℝ) :
    thermalTime ħ β t = localTemperature N ħ β x * properTime N x t := by
  rw [thermalTime_eq_killingTemperature, localTemperature_eq, properTime]
  calc killingTemperature β * t
      = killingTemperature β / N x * N x * t := by rw [div_mul_cancel₀ _ hN]
    _ = killingTemperature β / N x * (N x * t) := by ring

/-! ### 3. Tolman–Ehrenfest -/

/-- **Tolman–Ehrenfest.** Local temperature times lapse is constant: the
temperature `T_∞` of the Killing clock. -/
theorem tolmanEhrenfest {N : M → ℝ} {x : M} (hN : N x ≠ 0) (ħ β : ℝ) :
    localTemperature N ħ β x * N x = killingTemperature β := by
  rw [localTemperature_eq, div_mul_cancel₀ _ hN]

theorem tolmanEhrenfest_of_temperature {N : M → ℝ} {x : M} (hN : N x ≠ 0) {ħ θ : ℝ} :
    localTemperature N ħ (1 / θ) x * N x = θ := by
  rw [localTemperature_one_div N x ħ θ, div_mul_cancel₀ _ hN]

/-- The same statement in the form of the law: there is a temperature `T₀`
such that `T_loc x · N x = T₀` at every point. -/
theorem tolmanEhrenfest_constant (N : M → ℝ) (hN : ∀ x, N x ≠ 0) (ħ β : ℝ) :
    ∃ T₀ : ℝ, ∀ x, localTemperature N ħ β x * N x = T₀ :=
  ⟨killingTemperature β, fun x => tolmanEhrenfest (hN x) ħ β⟩

/-- The lapse is the ratio of the Killing temperature to the local one. -/
theorem lapse_eq_killingTemperature_div {N : M → ℝ} {ħ β : ℝ} {x : M}
    (hβ : 0 < β) (hN : 0 < N x) :
    N x = killingTemperature β / localTemperature N ħ β x := by
  have hT : localTemperature N ħ β x ≠ 0 := (localTemperature_pos hβ hN).ne'
  rw [eq_div_iff hT, mul_comm]
  exact tolmanEhrenfest hN.ne' ħ β

/-- A larger positive number has the smaller inverse. -/
private theorem inv_lt_inv_of_lt {a b : ℝ} (hb : 0 < b) (h : b < a) : a⁻¹ < b⁻¹ := by
  have ha : 0 < a := lt_trans hb h
  have h1 : a⁻¹ * (a * b) = b := by
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have h2 : b⁻¹ * (a * b) = a := by
    rw [show a * b = b * a from mul_comm a b, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  apply lt_of_mul_lt_mul_right ?_ (mul_pos ha hb).le
  rw [h1, h2]
  exact h

/-- Where the lapse is smaller, it is hotter: the lapse varies and the
temperature varies against it. -/
theorem localTemperature_strictAnti {N : M → ℝ} {ħ β : ℝ} {x y : M} (hβ : 0 < β)
    (hy : 0 < N y) (hxy : N y < N x) :
    localTemperature N ħ β x < localTemperature N ħ β y := by
  rw [localTemperature_eq, localTemperature_eq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (inv_lt_inv_of_lt hy hxy) (one_div_pos.mpr hβ)

/-! ### 4. Converse: one global time from the local temperatures -/

/-- **A Tolman–Ehrenfest field of rates gives one global thermal time.** If
local rates `T x` (thermal time per unit proper time at `x`) satisfy
`T x · N x = T₀` with `T₀ > 0`, there is a single thermal time `θ` for the
whole Killing time: at every point it equals the local rate times the
proper time there, and two intervals of equal global thermal time are equal
Killing times. -/
theorem globalThermalTime_of_tolman (T N : M → ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (htol : ∀ x, T x * N x = T₀) :
    ∃ θ : ℝ → ℝ, (∀ x t, θ t = T x * properTime N x t) ∧
      ∀ t₁ t₂, (θ t₁ = θ t₂ ↔ t₁ = t₂) := by
  refine ⟨fun t => T₀ * t, fun x t => ?_, fun t₁ t₂ => ?_⟩
  · rw [properTime, ← htol x]
    ring
  · constructor
    · intro h
      exact mul_left_cancel₀ hT₀.ne' h
    · intro h
      rw [h]

/-- Two thermal clocks, at `x` and at `y`, that have counted the same thermal
time have lived the same Killing time. -/
theorem equal_thermal_readings_iff (T N : M → ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (htol : ∀ x, T x * N x = T₀) (x y : M) (t₁ t₂ : ℝ) :
    T x * properTime N x t₁ = T y * properTime N y t₂ ↔ t₁ = t₂ := by
  have hx : T x * properTime N x t₁ = T₀ * t₁ := by
    rw [properTime, ← mul_assoc, htol x]
  have hy : T y * properTime N y t₂ = T₀ * t₂ := by
    rw [properTime, ← mul_assoc, htol y]
  rw [hx, hy]
  constructor
  · intro h
    exact mul_left_cancel₀ hT₀.ne' h
  · intro h
    rw [h]

/-- All local clocks count the same thermal time, for the same elapsed Killing
time, if and only if `T · N` is constant. -/
theorem same_reading_iff_constant (T N : M → ℝ) :
    (∀ x y t, T x * properTime N x t = T y * properTime N y t) ↔
      ∃ T₀ : ℝ, ∀ x, T x * N x = T₀ := by
  constructor
  · intro h
    by_cases hM : Nonempty M
    · rcases hM with ⟨x₀⟩
      exact ⟨T x₀ * N x₀, fun x => by simpa [properTime] using h x x₀ 1⟩
    · exact ⟨0, fun x => absurd ⟨x⟩ hM⟩
  · rintro ⟨T₀, hT⟩ x y t
    rw [properTime, properTime, ← mul_assoc, ← mul_assoc, hT x, hT y]

/-- **Which rate fields have a Killing temperature.** A field `T` is the
local-temperature field `localTemperature N ħ β` of some `β > 0` if and only if
`T · N` is a positive constant. That constant is the Killing temperature
`1 / β`, whatever `ħ` is: `localTemperature` does not depend on `ħ`.

This does not characterise Gibbs states. No Hamiltonian, state or equilibrium
condition is formalised in this module; a Gibbs state enters only as the
number `β`. The witnesses `ħ = 1` and `β = 1 / T₀` are a choice made for the
proof: every `ħ > 0` and every `β` with `1 / β = T₀` fit as well. -/
theorem temperatureField_iff_gibbs (N T : M → ℝ) (hN : ∀ x, 0 < N x) :
    (∃ T₀ : ℝ, 0 < T₀ ∧ ∀ x, T x * N x = T₀) ↔
      ∃ ħ β : ℝ, 0 < ħ ∧ 0 < β ∧ ∀ x, T x = localTemperature N ħ β x := by
  constructor
  · rintro ⟨T₀, hT₀, htol⟩
    refine ⟨1, 1 / T₀, zero_lt_one, one_div_pos.mpr hT₀, fun x => ?_⟩
    rw [localTemperature_one_div _ _ _]
    exact (eq_div_iff (hN x).ne').mpr (htol x)
  · rintro ⟨ħ, β, _, hβ, hT⟩
    refine ⟨killingTemperature β, one_div_pos.mpr hβ, fun x => ?_⟩
    rw [hT x]
    exact tolmanEhrenfest (hN x).ne' ħ β

/-! ### 5. Rindler: the measurer temperature is a Tolman-scaled temperature -/

/-- Lapse of Rindler coordinates with proper acceleration `a`: `N x = a x / c²`.
In units `c = 1` this is `N x = a x`. `N x = 1` at `x = c² / a`, where the
uniformly accelerated observer at acceleration `a` sits. -/
def rindlerLapse (a c : ℝ) : ℝ → ℝ :=
  fun x => a * x / c ^ 2

theorem rindlerLapse_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    0 < rindlerLapse a c x := by
  unfold rindlerLapse
  positivity

theorem rindlerLapse_reference {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    rindlerLapse a c (c ^ 2 / a) = 1 := by
  unfold rindlerLapse
  field_simp [ha.ne', hc.ne']

theorem rindlerLapse_nonconstant {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    rindlerLapse a c 1 ≠ rindlerLapse a c 2 := by
  unfold rindlerLapse
  intro h
  field_simp [ha.ne', hc.ne'] at h
  nlinarith

/-- The Gibbs state of the Rindler wedge at proper acceleration `a` has Killing
temperature `unruhTemperature ħ (a / c)`, the temperature of
`Unification.Unruh.gibbs_iff_unruhTemperature` at the reference slice `N = 1`.
Its local temperature at proper distance `x` from the horizon is `ħ c / (2π x)`:
independent of `a`. -/
theorem rindler_localTemperature {a c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : 0 < x) (ħ : ℝ) :
    localTemperature (rindlerLapse a c) ħ (1 / unruhTemperature ħ (a / c)) x =
      ħ * c / (2 * Real.pi * x) := by
  rw [localTemperature_one_div _ _ _]
  unfold rindlerLapse unruhTemperature
  field_simp [ha.ne', hc.ne', hx.ne', Real.pi_ne_zero]

/-- The Rindler temperature falls with proper distance from the horizon. -/
theorem rindler_localTemperature_strictAnti {a c ħ β x y : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hβ : 0 < β) (hx : 0 < x) (hxy : x < y) :
    localTemperature (rindlerLapse a c) ħ β y < localTemperature (rindlerLapse a c) ħ β x := by
  refine localTemperature_strictAnti hβ (rindlerLapse_pos ha hc hx) ?_
  unfold rindlerLapse
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy ha)
    (inv_pos.mpr (sq_pos_of_pos hc))

/-- The measurer sits on the reference slice of its own Rindler coordinates:
at `x = ℓ` the lapse is one and its proper clock is the Killing clock. -/
theorem measurer_rindlerLapse {d : ℕ} (m : MeasuredSpacetime.Measurer d) :
    rindlerLapse m.acceleration m.c m.ℓ = 1 := by
  unfold rindlerLapse MeasuredSpacetime.Measurer.acceleration
  field_simp [m.c_pos.ne', m.ℓ_pos.ne']

/-- **The measurer temperature is a Tolman-scaled temperature.** For the Rindler
Gibbs state of a measurer (proper acceleration `c² / ℓ`, inverse temperature
`1 / m.temperature`), the local temperature at proper distance `x` from the
horizon is `ħ c / (2π x)`. -/
theorem measurer_temperature_is_tolman_scaled {d : ℕ}
    (m : MeasuredSpacetime.Measurer d) {x : ℝ} (hx : 0 < x) :
    localTemperature (rindlerLapse m.acceleration m.c) m.ħ (1 / m.temperature) x =
      m.ħ * m.c / (2 * Real.pi * x) := by
  simp only [MeasuredSpacetime.Measurer.temperature, MeasuredSpacetime.Measurer.boost,
    MeasuredSpacetime.Measurer.acceleration]
  exact rindler_localTemperature (div_pos (sq_pos_of_pos m.c_pos) m.ℓ_pos) m.c_pos hx (ħ := m.ħ)

/-- At the measurer, at proper distance `ℓ`, that temperature is the measurer
temperature `T = ħ c / (2π ℓ)`. -/
theorem measurer_temperature_eq_rindler_localTemperature {d : ℕ}
    (m : MeasuredSpacetime.Measurer d) :
    localTemperature (rindlerLapse m.acceleration m.c) m.ħ (1 / m.temperature) m.ℓ =
      m.temperature := by
  rw [measurer_temperature_is_tolman_scaled m m.ℓ_pos]
  exact (MeasuredSpacetime.measurer_temperature m).symm

/-- The Hawking temperature of a Schwarzschild black hole is the Unruh
temperature at boost `c³ / (4 G M)`, the surface gravity `c⁴ / (4 G M)` divided
by `c`, divided by `k_B`. That this is the boost of the horizon is literature
input (Hawking 1975); the identity of the two formulas is arithmetic. -/
theorem hawking_eq_unruh_surfaceGravity (pc : BlackHole.PhysicalConstants) {mass : ℝ}
    (hmass : mass ≠ 0) :
    BlackHole.hawkingTemp pc mass =
      unruhTemperature pc.ħ (pc.c ^ 3 / (4 * pc.G * mass)) / pc.kB := by
  unfold BlackHole.hawkingTemp unruhTemperature
  field_simp [hmass, pc.hG.ne', pc.hc.ne', pc.hkB.ne', Real.pi_ne_zero]
  ring

/-! ### 6. Schwarzschild: a gravitational example -/

/-- The lapse of the Schwarzschild exterior, `N r = √(1 - r_s / r)`. With
Killing temperature `θ`, the local temperature is `θ / N r`. -/
theorem schwarzschild_localTemperature (rs r θ ħ : ℝ) :
    localTemperature (BlackHole.redshift rs) ħ (1 / θ) r =
      θ / BlackHole.redshift rs r :=
  localTemperature_one_div _ _ _ _

/-- Far away the lapse tends to one and the local temperature to the Killing
temperature: `θ` is `T_∞`. -/
theorem schwarzschild_localTemperature_tendsto_atTop (rs ħ θ : ℝ) :
    Filter.Tendsto (fun r => localTemperature (BlackHole.redshift rs) ħ (1 / θ) r)
      Filter.atTop (𝓝 θ) := by
  rw [show (fun r => localTemperature (BlackHole.redshift rs) ħ (1 / θ) r) =
      fun r => θ / BlackHole.redshift rs r from by
    funext r
    exact schwarzschild_localTemperature rs r θ ħ]
  have hid : Filter.Tendsto (id : ℝ → ℝ) (𝓝 1) (𝓝 1) :=
    (continuous_id (X := ℝ)).tendsto 1
  have hdiv : Filter.Tendsto (fun u : ℝ => θ / u) (𝓝 1) (𝓝 (θ / 1)) :=
    Filter.Tendsto.div tendsto_const_nhds hid (one_ne_zero)
  rw [div_one] at hdiv
  exact Filter.Tendsto.comp hdiv (BlackHole.redshift_tendsto_atTop rs)

/-- Toward the horizon the lapse tends to zero and the local temperature
diverges. -/
theorem schwarzschild_localTemperature_tendsto_horizon {rs : ℝ} (hrs : 0 < rs)
    (hθ : 0 < θ) (ħ : ℝ) :
    Filter.Tendsto (fun r => localTemperature (BlackHole.redshift rs) ħ (1 / θ) r)
      (𝓝[>] rs) Filter.atTop := by
  have hpos : ∀ᶠ r in 𝓝[>] rs, 0 < BlackHole.redshift rs r :=
    Filter.mem_of_superset self_mem_nhdsWithin
      (fun r hr => BlackHole.redshift_pos hrs (Set.mem_Ioi.mp hr))
  have h1 : Filter.Tendsto (BlackHole.redshift rs) (𝓝[>] rs) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (BlackHole.redshift_tendsto_horizon hrs) hpos
  have hinv : Filter.Tendsto (fun r => (BlackHole.redshift rs r)⁻¹) (𝓝[>] rs) Filter.atTop :=
    Filter.Tendsto.comp tendsto_inv_nhdsGT_zero h1
  rw [show (fun r => localTemperature (BlackHole.redshift rs) ħ (1 / θ) r) =
      fun r => θ * (BlackHole.redshift rs r)⁻¹ from by
    funext r
    rw [schwarzschild_localTemperature, div_eq_mul_inv]]
  exact Filter.Tendsto.const_mul_atTop hθ hinv

/-- It is hotter than at infinity at every radius outside the horizon. -/
theorem schwarzschild_localTemperature_gt {rs r θ : ℝ} (hrs : 0 < rs) (hr : rs < r)
    (hθ : 0 < θ) (ħ : ℝ) :
    θ < localTemperature (BlackHole.redshift rs) ħ (1 / θ) r := by
  have hN : 0 < BlackHole.redshift rs r := BlackHole.redshift_pos hrs hr
  rw [schwarzschild_localTemperature]
  apply lt_of_mul_lt_mul_right ?_ hN.le
  rw [div_mul_cancel₀ _ hN.ne']
  simpa using mul_lt_mul_of_pos_left (BlackHole.redshift_lt_one hrs hr) hθ

/-- The Schwarzschild lapse is not constant and neither is the temperature:
closer to the horizon is hotter. -/
theorem schwarzschild_localTemperature_strictAnti {rs r₁ r₂ θ : ℝ} (hrs : 0 < rs)
    (hθ : 0 < θ) (h₁ : rs < r₁) (h₂ : r₁ < r₂) (ħ : ℝ) :
    localTemperature (BlackHole.redshift rs) ħ (1 / θ) r₂ <
      localTemperature (BlackHole.redshift rs) ħ (1 / θ) r₁ :=
  localTemperature_strictAnti (one_div_pos.mpr hθ)
    (BlackHole.redshift_pos hrs h₁)
    (BlackHole.redshift_strictMonoOn_Ioi hrs (Set.mem_Ioi.mpr h₁)
      (Set.mem_Ioi.mpr (lt_trans h₁ h₂)) h₂)

end

end Unification.ThermalTime

#print axioms Unification.ThermalTime.unruhTemperature_pos
#print axioms Unification.ThermalTime.killingTemperature_eq
#print axioms Unification.ThermalTime.killingTemperature_one_div
#print axioms Unification.ThermalTime.killingTime_eq_scale
#print axioms Unification.ThermalTime.modularTime_eq
#print axioms Unification.ThermalTime.thermalTime_eq_hbar_mul
#print axioms Unification.ThermalTime.thermalTime_eq_killingTemperature
#print axioms Unification.ThermalTime.thermalTimeOfProper_apply
#print axioms Unification.ThermalTime.thermalTimeOfProper_eq
#print axioms Unification.ThermalTime.thermalTimeOfProper_hasDeriv_aux
#print axioms Unification.ThermalTime.thermalTimeOfProper_hasDeriv
#print axioms Unification.ThermalTime.localTemperature_eq
#print axioms Unification.ThermalTime.localTemperature_one_div
#print axioms Unification.ThermalTime.thermalTime_rate
#print axioms Unification.ThermalTime.localTemperature_pos
#print axioms Unification.ThermalTime.thermalTime_eq_rate_mul_proper
#print axioms Unification.ThermalTime.tolmanEhrenfest
#print axioms Unification.ThermalTime.tolmanEhrenfest_of_temperature
#print axioms Unification.ThermalTime.tolmanEhrenfest_constant
#print axioms Unification.ThermalTime.lapse_eq_killingTemperature_div
#print axioms Unification.ThermalTime.inv_lt_inv_of_lt
#print axioms Unification.ThermalTime.localTemperature_strictAnti
#print axioms Unification.ThermalTime.globalThermalTime_of_tolman
#print axioms Unification.ThermalTime.equal_thermal_readings_iff
#print axioms Unification.ThermalTime.same_reading_iff_constant
#print axioms Unification.ThermalTime.temperatureField_iff_gibbs
#print axioms Unification.ThermalTime.rindlerLapse_pos
#print axioms Unification.ThermalTime.rindlerLapse_reference
#print axioms Unification.ThermalTime.rindlerLapse_nonconstant
#print axioms Unification.ThermalTime.rindler_localTemperature
#print axioms Unification.ThermalTime.rindler_localTemperature_strictAnti
#print axioms Unification.ThermalTime.measurer_rindlerLapse
#print axioms Unification.ThermalTime.measurer_temperature_is_tolman_scaled
#print axioms Unification.ThermalTime.measurer_temperature_eq_rindler_localTemperature
#print axioms Unification.ThermalTime.hawking_eq_unruh_surfaceGravity
#print axioms Unification.ThermalTime.schwarzschild_localTemperature
#print axioms Unification.ThermalTime.schwarzschild_localTemperature_tendsto_atTop
#print axioms Unification.ThermalTime.schwarzschild_localTemperature_tendsto_horizon
#print axioms Unification.ThermalTime.schwarzschild_localTemperature_gt
#print axioms Unification.ThermalTime.schwarzschild_localTemperature_strictAnti
