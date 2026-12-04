import Unification.DepositedFeedback.Jeans

/-!
# The dust source seen by a horizon and by a local density mode

The spine takes globally regular expanding FLRW histories. An Einstein–de Sitter
expansion is singular at cosmic time zero, so identify its Hubble function only
in a neighbourhood of the positive observation time. The pressureless density
is left free. The horizon balance then selects the same density coefficient
that drives the local Jeans equation. The horizon does not steer that mode
through an additional physical force.
-/
namespace Unification.CosmologicalFeedback

open Filter
open scoped Topology

private theorem hasDerivAt_edsH {t : ℝ} (ht : 0 < t) :
    HasDerivAt edsH (-edsSource t) t := by
  have h := (hasDerivAt_const (x := t) (2 : ℝ)).div
    ((hasDerivAt_id t).const_mul 3) (by simpa using ht.ne')
  convert h using 1
  · rfl
  unfold edsSource
  simp
  ring

/-- Under the Einstein–de Sitter expansion rate and zero pressure, apparent
horizon heat balance determines the Jeans source. The heat flow selected by
this balance is constant in time, with power 3 c⁵/(2 G). -/
theorem eds_horizon_selects_source {pc : BlackHole.PhysicalConstants} {Cell : Type*}
    (U : Cosmology.FLRWHistory pc) {t : ℝ} (ht : 0 < t)
    (expansion : U.H =ᶠ[𝓝 t] edsH) (dust : U.p t = 0)
    (reg : Registration.Registrar Cell) (temp : reg.kT = (Cosmology.apparentBath U t).kT) :
    (Cosmology.apparentHeatFlux U t = reg.minHeat (deriv (Cosmology.apparentBits U) t) ↔
      4 * Real.pi * pc.G * U.ρ t = edsSource t) ∧
    reg.minHeat (deriv (Cosmology.apparentBits U) t) = 3*pc.c^5/(2*pc.G) := by
  have hprime : U.H' t = -edsSource t := by
    rw [← (U.hH_deriv t).deriv, expansion.deriv_eq, (hasDerivAt_edsH ht).deriv]
  constructor
  · rw [Cosmology.apparent_registration_iff_friedmann_raychaudhuri U t reg temp, hprime, dust]
    simp only [zero_div, add_zero]
    constructor <;> intro h <;> linarith
  · rw [Cosmology.apparent_registration_heat_rate_eq U t reg temp, hprime, expansion.self_of_nhds]
    unfold edsSource edsH
    field_simp [pc.hG.ne', ht.ne']

/-- At a nonzero contrast, the horizon balance and the exact numerical source
in the local linear perturbation equation are equivalent, given the same
pressureless background and the Newtonian perturbation laws. -/
theorem eds_horizon_iff_jeans_source {pc : BlackHole.PhysicalConstants} {Cell : Type*}
    (U : Cosmology.FLRWHistory pc) {t : ℝ} (ht : 0 < t)
    (expansion : U.H =ᶠ[𝓝 t] edsH) (dust : U.p t = 0)
    (reg : Registration.Registrar Cell) (temp : reg.kT = (Cosmology.apparentBath U t).kT)
    {a : ℝ → ℝ} {k : ℝ} (m : DustMode a U.H (fun s => 4*Real.pi*pc.G*U.ρ s) k)
    (nonzero : m.contrast t ≠ 0) :
    Cosmology.apparentHeatFlux U t = reg.minHeat (deriv (Cosmology.apparentBits U) t) ↔
      deriv (deriv m.contrast) t + 2 * U.H t * deriv m.contrast t =
        edsSource t * m.contrast t := by
  rw [(eds_horizon_selects_source U ht expansion dust reg temp).1,
    jeans_on_FLRW U m ht, mul_left_inj' nonzero]

end Unification.CosmologicalFeedback
