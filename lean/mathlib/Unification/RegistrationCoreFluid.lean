import Unification.RegistrationCore
import Unification.OscillatorNavierStokes.EnergyClock

/-!
# The fluid's outside count: dissipated energy in fixed quanta

Along a solenoidal real solution of Galerkin Navier–Stokes with viscosity `ν ≥ 0`, the energy the
resolved modes have handed to the bath, counted in quanta `ε₀`, is a
`RegistrationCore.TickCount` (`dissipationCount`). It is the count an outside system keeps of the
flow when each registration costs it a fixed energy.

The count exists because of viscosity. In the reversible whole the exchange with the bath has no
sign, energy returns, and there is nothing monotone to count; `EnergyClock.energyClock_integral`
gives the exchanged energy there, not a count. Viscosity is the registration that makes one.

**THEOREMS.**
* `dissipationCount_ends`: the count ends, at no more than `E(0)/ε₀`.
* `dissipation_budget`: it is paid from the energy at the fixed price `ε₀`, the hypothesis of
  `RegistrationCore.two_clocks`.
* `fluid_outside_two_clocks`: any unending count along the same history shares no clock with it,
  and advances without bound per bounded advance of it.

**RESTRICTION.** Galerkin truncation. The unending inside count is a hypothesis here; the channel
count of `OscillatorNavierStokes.RegistrationClock` is the candidate, on `[0, T★)`.
-/

namespace Unification.RegistrationCore.Fluid

open Unification.OscillatorNavierStokes Unification.Triads

variable {T : Truncation} {ν : ℝ} {x : ℝ → Coord T → ℂ}

theorem viscousLoss_nonneg (hν : 0 ≤ ν) (y : Coord T → ℂ) : 0 ≤ viscousLoss ν y := by
  unfold viscousLoss viscousRate
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun p _ => ?_)
  have hk : (0 : ℝ) ≤ (waveNormSq p.1.1 : ℝ) :=
    Int.cast_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  exact mul_nonneg (mul_nonneg hν hk) (by positivity)

theorem shadowEnergy_antitone (hν : 0 ≤ ν)
    (hNS : ∀ s p, HasDerivAt (fun r => x r p)
      ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
        viscousTerm T ν (toField T (x s)) p.1) p.2) s)
    (hp : PhysicalPath x) : Antitone fun r => shadowEnergy (x r) := by
  refine antitone_of_deriv_nonpos
    (fun s => (navierStokes_energy_hasDerivAt ν hNS hp s).differentiableAt) fun s => ?_
  rw [(navierStokes_energy_hasDerivAt ν hNS hp s).deriv]
  linarith [viscousLoss_nonneg hν (x s)]

/-- The outside count of a viscous flow: energy handed to the bath since label `0`, in quanta
`ε₀`. -/
noncomputable def dissipationCount (hν : 0 ≤ ν)
    (hNS : ∀ s p, HasDerivAt (fun r => x r p)
      ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
        viscousTerm T ν (toField T (x s)) p.1) p.2) s)
    (hp : PhysicalPath x) {ε₀ : ℝ} (hε : 0 < ε₀) : TickCount ℝ where
  count t := (shadowEnergy (x 0) - shadowEnergy (x t)) / ε₀
  mono := fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_left (shadowEnergy_antitone hν hNS hp h) _) hε.le

variable (hν : 0 ≤ ν)
  (hNS : ∀ s p, HasDerivAt (fun r => x r p)
    ((navierQuad T (toField T (x s)) (toField T (x s)) p.1 +
      viscousTerm T ν (toField T (x s)) p.1) p.2) s)
  (hp : PhysicalPath x) {ε₀ : ℝ} (hε : 0 < ε₀)

/-- **THEOREM**. The count is paid from the energy at the fixed price `ε₀`. -/
theorem dissipation_budget (p₀ p : ℝ) :
    ε₀ * ((dissipationCount hν hNS hp hε).count p - (dissipationCount hν hNS hp hε).count p₀) ≤
      shadowEnergy (x p₀) - shadowEnergy (x p) := by
  simp only [dissipationCount]
  have := hε.ne'
  field_simp
  linarith

theorem shadowEnergy_nonneg (y : Coord T → ℂ) : 0 ≤ shadowEnergy y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **THEOREM**. The outside count ends. -/
theorem dissipationCount_ends : (dissipationCount hν hNS hp hε).Ends :=
  TickCount.ends_of_budget hε (fun p => shadowEnergy_nonneg (x p)) 0
    (fun p => dissipation_budget hν hNS hp hε 0 p)

/-- **THEOREM** (the fluid and its outside count). Any unending count along the same history
shares no clock with the dissipation count, and advances by any amount while the dissipation
count advances by at most a fixed amount. -/
theorem fluid_outside_two_clocks {A : TickCount ℝ} (hA : A.Unending) (p₀ : ℝ) :
    (dissipationCount hν hNS hp hε).Ends ∧ ¬ A.SharedClock (dissipationCount hν hNS hp hε) ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ A.elapsed p₀ p ∧
        (dissipationCount hν hNS hp hε).elapsed p₀ p ≤ M :=
  two_clocks hA hε (fun p => shadowEnergy_nonneg (x p)) p₀
    (fun p => dissipation_budget hν hNS hp hε p₀ p)

end Unification.RegistrationCore.Fluid

#print axioms Unification.RegistrationCore.Fluid.dissipationCount_ends
#print axioms Unification.RegistrationCore.Fluid.fluid_outside_two_clocks
