import Unification.WriteRate
import Unification.RegistrationHeat.SchwarzschildMechanics

/-!
# The speed limit of a registration, supplied by Margolus–Levitin and Mandelstam–Tamm

`RegistrationHeat/Law.lean` uses `SpeedLimit ħ E t` (`π ħ/(2E) ≤ t`) as a **NAMED HYPOTHESIS**
in `speedLimit_energy_ge` and `landauer_dominates_iff` (section D's referee objection 6: the
crossover of the Landauer and the speed-limit floors at the rate `(2 ln 2/π) k_B T/ħ`).
`Unification.WriteRate` proves both quantum speed limits for a finite state written in the
energy eigenbasis (weights `pᵢ`, energies `Eᵢ`; the overlap with the evolved state is
`Σ pᵢ e^{−iEᵢt/ħ}`): Mandelstam–Tamm (1945) `t ≥ πħ/(2ΔE)` (`write_time_ge`) and
Margolus–Levitin (1998) `t ≥ πħ/(2(⟨E⟩ − E₀))` (`margolus_levitin_time_ge`).

This module discharges the hypothesis for every registration that takes a finite state to an
orthogonal one, and evaluates the crossover at a horizon.

**THEOREMS.**
* `speedLimit_of_margolusLevitin`, `speedLimit_of_mandelstamTamm`: `SpeedLimit` holds with `E`
  the mean energy above the ground level, or the energy spread.
* `registration_energy_ge_ml`: a registration made by orthogonalising a finite state in time
  `1/ν`, whose excitation also pays the Landauer floor, has excitation at least
  `max (k_B T ln 2) (πħν/2)`: `speedLimit_energy_ge` with its hypothesis proved.
* `crossover_at_unruh`: at the Unruh temperature `k_B T = ħκ/2π` the crossover rate is
  `(ln 2/π²) κ`; `crossover_at_hawking`: at the Schwarzschild Hawking temperature it is
  `(ln 2/π²) κ/c` with `κ = c⁴/(4GM)`. In both, `ħ` cancels.
* `thermal_rate_speed_floor`: at one registration per thermal time `ħ/(k_B T)` the speed-limit
  floor is `π/(2 ln 2) ≈ 2.27` times Landauer's, strictly above it.
-/

namespace Unification.RegistrationCore.SpeedLimits

open Real Unification.WriteRate Unification.Landauer

variable {ι : Type*} [Fintype ι]

/-- **THEOREM** (Margolus–Levitin supplies the speed limit). If the state with weights `p` and
energies `E ≥ E₀` reaches an orthogonal state at `t ≥ 0`, `SpeedLimit` holds with the mean
excitation `⟨E⟩ − E₀`. -/
theorem speedLimit_of_margolusLevitin (p : ProbDist ι) (E : ι → ℝ) (E₀ : ℝ)
    (hE : ∀ i, E₀ ≤ E i) {ħ t : ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t) (hw : overlap p E ħ t = 0) :
    SpeedLimit ħ (excitationAbove p E E₀) t :=
  margolus_levitin_time_ge p E E₀ hE hħ ht hw

/-- **THEOREM** (Mandelstam–Tamm supplies the speed limit). Same, with the energy spread `ΔE`. -/
theorem speedLimit_of_mandelstamTamm (p : ProbDist ι) (E : ι → ℝ) {ħ t : ℝ} (hħ : 0 < ħ)
    (ht : 0 ≤ t) (hw : overlap p E ħ t = 0) : SpeedLimit ħ (energySpread p E) t :=
  write_time_ge p E hħ ht hw

/-- **THEOREM** (two floors, no hypothesis left). A registration made by orthogonalising a
finite state in time `1/ν` (`ν > 0`), whose excitation `⟨E⟩ − E₀` also pays Landauer's floor
`k_B T ln 2`, has excitation at least `max (k_B T ln 2) (πħν/2)`. -/
theorem registration_energy_ge_ml (p : ProbDist ι) (E : ι → ℝ) (E₀ : ℝ) (hE : ∀ i, E₀ ≤ E i)
    {ħ kB T ν : ℝ} (hħ : 0 < ħ) (hν : 0 < ν) (hw : overlap p E ħ (1 / ν) = 0)
    (hL : kB * T * Real.log 2 ≤ excitationAbove p E E₀) (hkT : 0 < kB * T) :
    max (kB * T * Real.log 2) (π * ħ * ν / 2) ≤ excitationAbove p E E₀ := by
  have hpos : 0 < excitationAbove p E E₀ :=
    lt_of_lt_of_le (mul_pos hkT (Real.log_pos one_lt_two)) hL
  exact speedLimit_energy_ge hpos hν hL
    (speedLimit_of_margolusLevitin p E E₀ hE hħ (one_div_pos.2 hν).le hw)

/-- **THEOREM** (the crossover at the Unruh temperature). With `k_B T = ħκ/2π`, the rate below
which Landauer's floor dominates is `(2 ln 2/π) k_B T/ħ = (ln 2/π²) κ`. -/
theorem crossover_at_unruh {ħ kB T κ : ℝ} (hħ : 0 < ħ) (hT : kB * T = ħ * κ / (2 * π)) :
    2 * Real.log 2 / π * (kB * T / ħ) = Real.log 2 / π ^ 2 * κ := by
  rw [hT]; have := Real.pi_pos.ne'; have := hħ.ne'
  field_simp

/-- **THEOREM** (one registration per thermal time). At the rate `ν = k_B T/ħ` the speed-limit
floor `πħν/2` is `π/(2 ln 2)` times Landauer's floor `k_B T ln 2`, and strictly above it. -/
theorem thermal_rate_speed_floor {ħ kB T : ℝ} (hħ : 0 < ħ) (hkT : 0 < kB * T) :
    π * ħ * (kB * T / ħ) / 2 = π / (2 * Real.log 2) * (kB * T * Real.log 2) ∧
      kB * T * Real.log 2 < π * ħ * (kB * T / ħ) / 2 := by
  have hl := Real.log_pos one_lt_two
  have hl2 : Real.log 2 < π / 2 := by
    have := Real.log_two_lt_d9; have := Real.pi_gt_three; linarith
  refine ⟨by field_simp, ?_⟩
  have e : π * ħ * (kB * T / ħ) / 2 = kB * T * (π / 2) := by field_simp
  rw [e]; exact mul_lt_mul_of_pos_left hl2 hkT

open Unification.BlackHole in
/-- **THEOREM** (the crossover at the Hawking temperature). For a Schwarzschild hole of mass
`M > 0`, `(2 ln 2/π) k_B T_H/ħ = (ln 2/π²) κ/c`, `κ = c⁴/(4GM)`. -/
theorem crossover_at_hawking (pc : PhysicalConstants) {M : ℝ} (hM : 0 < M) :
    2 * Real.log 2 / π * (pc.kB * hawkingTemp pc M / pc.ħ) =
      Real.log 2 / π ^ 2 * (SchwarzschildMechanics.surfaceGravity pc M / pc.c) := by
  rw [SchwarzschildMechanics.hawkingTemp_eq_surfaceGravity pc hM]
  have := Real.pi_pos.ne'; have := pc.hħ.ne'; have := pc.hc.ne'; have := pc.hkB.ne'
  field_simp

end Unification.RegistrationCore.SpeedLimits

#print axioms Unification.RegistrationCore.SpeedLimits.speedLimit_of_margolusLevitin
#print axioms Unification.RegistrationCore.SpeedLimits.speedLimit_of_mandelstamTamm
#print axioms Unification.RegistrationCore.SpeedLimits.registration_energy_ge_ml
#print axioms Unification.RegistrationCore.SpeedLimits.crossover_at_unruh
#print axioms Unification.RegistrationCore.SpeedLimits.crossover_at_hawking
#print axioms Unification.RegistrationCore.SpeedLimits.thermal_rate_speed_floor
