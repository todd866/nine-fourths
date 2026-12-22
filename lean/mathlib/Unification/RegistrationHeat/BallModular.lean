import Unification.Geometry.ConformalBall
import Unification.RegistrationHeat.RindlerModes
import Unification.RegistrationHeat.Whole

/-!
# The small ball's modular energy from the wedge

For conformal matter with an energy density `ε_u`, the charge a small ball takes in the rest frame
`u` is `coef · T(u,u)`, up to an error set by how fast the density varies;
`coef = Ω_{d−2} ℓ^d/(d² − 1)`. For cuts that shrink to a point this gives the `charge` assumption of
`Whole`. One hypothesis is left, `ConformalCharge`. Section AX of
`docs/archive/REGISTRATION_HEAT_LOG.md`.

* `ballModes`, `ballModes_modular`, `ballModes_kms_iff`: the patterns of `RindlerModes` carried to
  the ball. The ball's cut is thermal for the ball's own flow `ζ̂` (`Geometry/ConformalBall.lean`),
  with period `2π`.
* `ConformalCharge` (NAMED HYPOTHESIS): the ball's charge is the integral over its slice of an
  energy density weighted by `ζ̂`, and that density is `T(u,u)` at the centre.
* `ballModularEnergy_of_affine`: a density with a constant gradient gives `coef · T(u,u)` exactly.
* `modular_energy_bound`, `modular_energy_bound_grad`: with a gradient of at most `L` the error is
  at most `L ℓ coef`. `modular_energy_bound2`: beyond a constant gradient it is second order in `ℓ`.
* `charge_of_conformal`: cuts whose radius goes to zero, with `X = 0` and one such `L` in each
  frame, have `charge`.

**NOT SHOWN.** `ConformalCharge` from the patterns: how their charge spreads over the slice as
energy.
-/

namespace Unification.RegistrationCore.BallModular

open MeasurementAsErasure Matrix Filter Topology MeasureTheory
open Unification.Geometry.ConformalBall
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.CutEntropy
open Unification.RegistrationCore.CutEquilibrium
open Unification.RegistrationCore.RindlerModes
open Unification.RegistrationCore.FoldThermo (ham partition)
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec)

noncomputable section

/-! ## The ball's modes -/

section Modes

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The ball's modes: finitely many patterns of the ball's diamond, mode `j` turning at frequency
ratio `ν_j > 0` against the ball's own flow `ζ̂` (a ratio, no clock: premise 25). By
`ConformalBall.pullback_mode` each is a wedge pattern of boost frequency `ν_j`, so it is a
`WedgeModes` with `ω_j = ν_j` and the flow's own rate `κ = 1`. -/
def ballModes (ħ : ℝ) (hħ : 0 < ħ) (ν : J → ℝ) (hν : ∀ j, 0 < ν j) : WedgeModes J where
  ħ := ħ
  ħ_pos := hħ
  κ := 1
  κ_pos := one_pos
  ω := ν
  ω_pos := hν

/-- **THEOREM** (the ball's cut is thermal against `ζ̂` at `2π`). The cut's modular Hamiltonian is
`(2π/ħ) B + ln Z` with `B = Σ_j ħ ν_j n̂_j`, the `ζ̂`-charge of the modes. -/
theorem ballModes_modular (ħ : ℝ) (hħ : 0 < ħ) (ν : J → ℝ) (hν : ∀ j, 0 < ν j) (N : ℕ) :
    modHam ((ballModes ħ hħ ν hν).cutState N) =
      ((2 * Real.pi / ħ : ℝ) : ℂ) • ham (ballModes ħ hħ ν hν).boostEig +
        ((Real.log (partition ((ballModes ħ hħ ν hν).boostEig (N := N))
          (2 * Real.pi / ħ)) : ℝ) : ℂ) • (1 : Matrix (Levels J N) (Levels J N) ℂ) :=
  (ballModes ħ hħ ν hν).modHam_cut N

omit [DecidableEq J] in
theorem ballModes_boostEig (ħ : ℝ) (hħ : 0 < ħ) (ν : J → ℝ) (hν : ∀ j, 0 < ν j) {N : ℕ}
    (c : Levels J N) :
    (ballModes ħ hħ ν hν).boostEig c = ∑ j, ħ * ν j * ((c j : ℕ) : ℝ) := by
  simp [WedgeModes.boostEig, ballModes]

/-- **THEOREM** (one period is one full turn of `ζ̂`). With one mode at least and `N ≥ 1`, the
cut's state is KMS for the flow of `ζ̂` at imaginary parameter `iθ` exactly when `θ = 2π`. -/
theorem ballModes_kms_iff [Nonempty J] (ħ : ℝ) (hħ : 0 < ħ) (ν : J → ℝ) (hν : ∀ j, 0 < ν j)
    {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    (∀ A B : Matrix (Levels J N) (Levels J N) ℂ,
      (((ballModes ħ hħ ν hν).cutState N).mat * A *
          ((ballModes ħ hħ ν hν).modular N).boostFlow ((θ : ℂ) * Complex.I) B).trace =
        (((ballModes ħ hħ ν hν).cutState N).mat * B * A).trace) ↔ θ = 2 * Real.pi :=
  (ballModes ħ hħ ν hν).kms_boost_angle_iff hN θ

end Modes

/-! ## The charge from an energy density -/

section Charge

variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]

/-- The ball's slice in a rest frame: `ℝ^{d−1}`. -/
abbrev Slice (d : ℕ) := EuclideanSpace ℝ (Fin (d - 1))

/-- **NAMED HYPOTHESIS** (`ConformalCharge`). The ball's matter is a conformal sector: in every rest
frame `u` the charge it takes (`deltaK`, the `ζ̂`-charge without the factor `2π/ħ`) is the
`ζ̂`-weighted energy on the ball's slice, `ΔK(u) = ∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) ε_u(x) dx`, for a
continuous energy density `ε_u` whose value at the centre is `T(u, u)`. COMPARISON: for a conformal
field theory in its vacuum the ball's modular Hamiltonian is `2π ∫ ζ̂^a T_ab dΣ^b` (Hislop–Longo
1982; Casini–Huerta–Myers 2011), whose `t = 0` form is this. What is not formalised is that step:
how the patterns' `ζ̂`-charge spreads over the slice as an energy density. The hypothesis says
nothing about `ε_u` away from the centre, and it carries no `X`. -/
structure ConformalCharge (B : SectorArea.SectorBall d A ι) where
  density : (Fin d → ℝ) → Slice d → ℝ
  continuous : ∀ u, Continuous (density u)
  centre : ∀ u, IsRestFrame u → density u 0 = u ⬝ᵥ (B.stress *ᵥ u)
  charge : ∀ u, IsRestFrame u →
    B.deltaK u = ∫ x in Metric.ball (0 : Slice d) B.ℓ, ballWeight B.ℓ x * density u x

namespace ConformalCharge

variable {B : SectorArea.SectorBall d A ι} (C : ConformalCharge B)

/-- The energy density is uniform on the ball in every rest frame. -/
def Uniform : Prop :=
  ∀ u, IsRestFrame u → ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, C.density u x = C.density u 0

/-- **THEOREM** (the charge of a uniform density). `δK(u) = coef · T(u, u)` in every rest frame
where the density is uniform: the coefficient is the ball's `ζ̂`-weighted volume. -/
theorem deltaK_of_uniform (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (hU : ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, C.density u x = C.density u 0) :
    B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u)) := by
  rw [C.charge u hu, ← C.centre u hu,
    setIntegral_congr_fun measurableSet_ball (fun x hx => by rw [hU x hx]), integral_mul_const,
    integral_ballWeight_eq_coef hd B.ℓ_pos]

/-- The energy density has a constant gradient on the ball in every rest frame:
`ε_u x = ε_u 0 + f_u x` for a linear `f_u`. -/
def Affine : Prop :=
  ∀ u, IsRestFrame u → ∃ f : Slice d →L[ℝ] ℝ,
    ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, C.density u x = C.density u 0 + f x

/-- A uniform density has a constant gradient, namely zero. -/
theorem Uniform.affine {C : ConformalCharge B} (hU : C.Uniform) : C.Affine := fun u hu =>
  ⟨0, fun x hx => by rw [hU u hu x hx]; simp⟩

/-- **THEOREM** (the remainder is second order). If `|ε_u x − ε_u 0 − f x| ≤ M‖x‖²` on the ball
for a linear `f` (`M ≥ 0`): `|δK(u) − coef · T(u, u)| ≤ M ℓ² coef`. The gradient of the density
carries no charge (`integral_ballWeight_linear`). -/
theorem modular_energy_bound2 (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) {M : ℝ}
    (hM0 : 0 ≤ M) (f : Slice d →L[ℝ] ℝ)
    (hM : ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ,
      |C.density u x - C.density u 0 - f x| ≤ M * ‖x‖ ^ 2) :
    |B.deltaK u - areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u))| ≤
      M * B.ℓ ^ 2 * areaDeficitCoefficient d B.ℓ := by
  have h := weighted_density_bound2 B.ℓ_pos hM0 (C.continuous u) f hM
  rw [integral_ballWeight_eq_coef hd B.ℓ_pos, ← C.charge u hu, C.centre u hu] at h
  rw [mul_comm (areaDeficitCoefficient d B.ℓ)]
  exact h

/-- **THEOREM** (a density with a constant gradient). If the density is affine on the ball in every
rest frame, the charge is exactly `coef · T(u, u)`: the gradient carries none. -/
theorem ballModularEnergy_of_affine (hd : 2 ≤ d) (hA : C.Affine) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u)) := by
  obtain ⟨f, hf⟩ := hA u hu
  have h := C.modular_energy_bound2 hd hu le_rfl f fun x hx => by
    rw [hf x hx]; simp
  rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h

/-- **THEOREM** (the remainder for a density that varies). If `|ε_u x − ε_u 0| ≤ L‖x‖` on the
ball (`L ≥ 0`): `|δK(u) − coef · T(u, u)| ≤ L ℓ coef`, that is
`L Ω_{d−2} ℓ^{d+1}/(d² − 1)`. -/
theorem modular_energy_bound (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) {Lc : ℝ}
    (hL0 : 0 ≤ Lc)
    (hL : ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, |C.density u x - C.density u 0| ≤ Lc * ‖x‖) :
    |B.deltaK u - areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u))| ≤
      Lc * B.ℓ * areaDeficitCoefficient d B.ℓ := by
  have h := weighted_density_bound B.ℓ_pos hL0 (C.continuous u) hL
  rw [integral_ballWeight_eq_coef hd B.ℓ_pos, ← C.charge u hu, C.centre u hu] at h
  rw [mul_comm (areaDeficitCoefficient d B.ℓ)]
  exact h

/-- **THEOREM** (the same from a gradient bound). If `ε_u` is differentiable on the ball with
`‖∇ε_u‖ ≤ L`: `|δK(u) − coef · T(u, u)| ≤ L ℓ coef`. -/
theorem modular_energy_bound_grad (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) {Lc : ℝ}
    (hL0 : 0 ≤ Lc)
    (hdiff : ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, DifferentiableAt ℝ (C.density u) x)
    (hgrad : ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, ‖fderiv ℝ (C.density u) x‖ ≤ Lc) :
    |B.deltaK u - areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u))| ≤
      Lc * B.ℓ * areaDeficitCoefficient d B.ℓ := by
  refine C.modular_energy_bound hd hu hL0 fun x hx => ?_
  have h0 : (0 : Slice d) ∈ Metric.ball (0 : Slice d) B.ℓ := Metric.mem_ball_self B.ℓ_pos
  have := (convex_ball (0 : Slice d) B.ℓ).norm_image_sub_le_of_norm_fderiv_le hdiff hgrad h0 hx
  simpa [Real.norm_eq_abs] using this

end ConformalCharge

/-- **THEOREM** (`charge` for matter with an energy density). Take cuts whose radius goes to zero,
each with `ConformalCharge` and `X = 0`, and in each frame one bound on how fast the density varies.
Then the whole's `charge` holds, and `T(u,u)` is the density at the point, not a fitted number. -/
theorem charge_of_conformal {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (hd : 2 ≤ d)
    (W : Whole.Cuts d A M) (C : ∀ n, ConformalCharge (W.ball n)) (hX : ∀ n, (W.ball n).X = 0)
    (hℓ : Tendsto (fun n => (W.ball n).ℓ) atTop (𝓝 0))
    (hL : ∀ u, IsRestFrame u → ∃ Lc, 0 ≤ Lc ∧ ∀ n, ∀ x ∈ Metric.ball (0 : Slice d) (W.ball n).ℓ,
      |(C n).density u x - (C n).density u 0| ≤ Lc * ‖x‖) :
    Whole.Cuts.Vanishes W.chargeErr := fun u hu => by
  obtain ⟨Lc, h0, h⟩ := hL u hu
  refine squeeze_zero_norm (a := fun n => Lc * (W.ball n).ℓ) (fun n => ?_)
    (by simpa using hℓ.const_mul Lc)
  have hb := (C n).modular_energy_bound hd hu h0 (h n)
  have hc : 0 < Whole.co (W.ball n) := areaDeficitCoefficient_pos hd (W.ball n).ℓ_pos
  rw [W.T_eq n] at hb
  rw [Real.norm_eq_abs, Whole.Cuts.chargeErr, hX n, add_zero, abs_div, abs_of_pos hc,
    div_le_iff₀ hc]
  exact hb

end Charge

end

end Unification.RegistrationCore.BallModular

#print axioms Unification.RegistrationCore.BallModular.ballModes_modular
#print axioms Unification.RegistrationCore.BallModular.ballModes_boostEig
#print axioms Unification.RegistrationCore.BallModular.ballModes_kms_iff
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.deltaK_of_uniform
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.Uniform.affine
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.modular_energy_bound2
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.ballModularEnergy_of_affine
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.modular_energy_bound
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.modular_energy_bound_grad
