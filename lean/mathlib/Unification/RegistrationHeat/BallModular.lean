import Unification.Geometry.ConformalBall
import Unification.RegistrationHeat.RindlerModes
import Unification.RegistrationHeat.FoldedWhole

/-!
# The small ball's modular energy from the wedge (section AX, steps 3–5)

Section AX of `docs/REGISTRATION_HEAT.md`. Every capstone from section Z to AU takes
`BallModularEnergy` (`δK(u) = coef · (T(u, u) + X)`, `coef = Ω_{d−2} ℓ^d/(d² − 1)`;
Casini–Huerta–Myers 2011, Jacobson 2016 eq. (21)) as a named hypothesis. This file removes it for
conformally continued matter whose energy density has a constant gradient on the ball, bounds the remainder
otherwise, and states exactly what is left: one smaller named hypothesis, the field step.

**What the ball's modular energy is, in the ontology's terms.** A ball's cut has its own flow
(section T: every state is thermal against the flow it defines). For the patterns that continue
through the ball's edge that flow is the image of the wedge's boost under the conformal map
`Geometry.ConformalBall.wedgeMap`: the map carries the boost to the ball's unit flow `ζ̂`
(`wedgeMap_pushforward`, `boost_orbit_integral_curve`), and a pattern of the diamond that turns
at frequency ratio `ν` against `ζ̂` is a wedge pattern of boost frequency `ν`
(`pullback_mode`). AJ's construction then applies unchanged: the cut's state is the Gibbs state of
the `ζ̂`-charge at `β = 2π/ħ` (`ballModes_modular`), its period is one full turn, `2π`, of `ζ̂`'s
own parameter (`ballModes_kms_iff`). What a pattern's `ζ̂`-charge is as energy on the ball's slice
is the step the library has no field theory for: `ConformalCharge` names it. Given it, the weight
`ζ̂` puts on the slice integrates to `coef` exactly (`integral_ballWeight_eq_coef`), and that is
why `BallModularEnergy` has the coefficient it has.

## Contents

* `ballModes`: AJ's `WedgeModes` with `κ = 1`, the modes' boost frequencies the frequency ratios
  `ν_j` against the ball's own flow. `ballModes_modular`, `ballModes_kms_iff` (THEOREMS).
* `ConformalCharge B` (NAMED HYPOTHESIS, the field step; smaller than `BallModularEnergy`): in
  every rest frame `u` the change of the ball's boost charge is the `ζ̂`-weighted integral of a
  continuous energy density `ε_u` on the ball's slice whose centre value is `T(u, u)`.
* `ConformalCharge.Uniform`: `ε_u` is constant on the ball in every rest frame;
  `ConformalCharge.Affine`: `ε_u` has a constant gradient on the ball (`Uniform.affine`).
* `ballModularEnergy_of_uniform`, `ballModularEnergy_of_affine` (THEOREMS): `ConformalCharge`,
  `Uniform` (or `Affine`) and `X = 0` give `BallModularEnergy`. The gradient carries no charge:
  the weight is even under `x ↦ −x` (`integral_ballWeight_linear`).
* `modular_energy_bound2` (THEOREM): with `|ε_u x − ε_u 0 − f x| ≤ M‖x‖²` (`f` linear),
  `|δK(u) − coef · T(u, u)| ≤ M ℓ² coef`: the remainder is second order.
* `modular_energy_bound` (THEOREM): with `|ε_u x − ε_u 0| ≤ L‖x‖`,
  `|δK(u) − coef · T(u, u)| ≤ L ℓ coef = L Ω_{d−2} ℓ^{d+1}/(d² − 1)`;
  `modular_energy_bound_grad` (THEOREM): the same from `‖∇ε_u‖ ≤ L` on the ball.
* `frame_equation_conformal` (THEOREM): one rest frame, Einstein's contracted equation to within
  `τ/coef + 8πG L ℓ`.
* `einstein_within_approx` (THEOREM): if `|δK(u) − coef (T(u, u) + X)| ≤ ε` in every rest frame,
  Einstein's equation holds exactly with the cosmological term within `(τ + 8πG ε)/coef`.
* Discharges (all under `ConformalCharge`, `Affine`, `X = 0`): `einstein_without_registration_conformal`, `einstein_within_links_conformal`
  (section Z), `ModeBall.einstein_eq_conformal`, `ModeBall.einstein_eq_within_conformal`
  (section AJ), `FoldedWhole.ofConformal` (section AS's `energy` field).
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

/-! ## §1. The ball's modes -/

section Modes

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The ball's modes: finitely many patterns of the ball's diamond, mode `j` turning at frequency
ratio `ν_j > 0` against the ball's own flow `ζ̂` (a ratio, no clock: premise 25). By
`ConformalBall.pullback_mode` each is a wedge pattern of boost frequency `ν_j`, so it is AJ's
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

/-! ## §2. The field step, and `BallModularEnergy` from it -/

section Charge

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- The ball's slice in a rest frame: `ℝ^{d−1}`. -/
abbrev Slice (d : ℕ) := EuclideanSpace ℝ (Fin (d - 1))

/-- **NAMED HYPOTHESIS** (`ConformalCharge`, the field step). The ball's matter is a conformal
sector: in every rest frame `u` the first-order change of its boost charge (the `ζ̂`-charge;
`deltaK` is the change of the charge without `2π/ħ`) is the `ζ̂`-weighted energy on the ball's
slice, `δK(u) = ∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) ε_u(x) dx`, for a continuous energy density `ε_u` whose
value at the centre is `T(u, u)`. COMPARISON: for a conformal field theory in its vacuum the
ball's modular Hamiltonian is `2π ∫ ζ̂^a T_ab dΣ^b` (Hislop–Longo 1982; Casini–Huerta–Myers 2011),
whose `t = 0` form is this. What is not formalised is that step: how the patterns' `ζ̂`-charge
spreads over the slice as an energy density. Smaller than `BallModularEnergy`: it says nothing
about `ε_u` away from the centre, and it carries no `X`. -/
structure ConformalCharge (B : ExchangeBall d V L S ι) where
  density : (Fin d → ℝ) → Slice d → ℝ
  continuous : ∀ u, Continuous (density u)
  centre : ∀ u, IsRestFrame u → density u 0 = u ⬝ᵥ (B.stress *ᵥ u)
  charge : ∀ u, IsRestFrame u →
    B.deltaK u = ∫ x in Metric.ball (0 : Slice d) B.ℓ, ballWeight B.ℓ x * density u x

namespace ConformalCharge

variable {B : ExchangeBall d V L S ι} (C : ConformalCharge B)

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

/-- **THEOREM** (`BallModularEnergy` discharged for uniform conformal matter). `ConformalCharge`,
`Uniform` and `X = 0` give `BallModularEnergy`. -/
theorem ballModularEnergy_of_uniform (hd : 2 ≤ d) (hU : C.Uniform) (hX : B.X = 0) :
    B.BallModularEnergy := by
  intro u hu
  rw [C.deltaK_of_uniform hd hu (hU u hu), hX, add_zero]

/-- The energy density has a constant gradient on the ball in every rest frame:
`ε_u x = ε_u 0 + f_u x` for a linear `f_u`. -/
def Affine : Prop :=
  ∀ u, IsRestFrame u → ∃ f : Slice d →L[ℝ] ℝ,
    ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, C.density u x = C.density u 0 + f x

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

/-- **THEOREM** (`BallModularEnergy` discharged for conformal matter with a constant gradient).
`ConformalCharge`, `Affine` and `X = 0` give `BallModularEnergy`. -/
theorem ballModularEnergy_of_affine (hd : 2 ≤ d) (hA : C.Affine) (hX : B.X = 0) :
    B.BallModularEnergy := by
  intro u hu
  obtain ⟨f, hf⟩ := hA u hu
  have h := C.modular_energy_bound2 hd hu le_rfl f fun x hx => by
    rw [hf x hx]; simp
  rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  rw [h, hX, add_zero]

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

end Charge

/-! ## §3. The capstones with `BallModularEnergy` discharged -/

section Capstones

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)

/-- **THEOREM** (section Z's exact capstone, conformal class). Hypotheses: `ExactLinkDeficit`,
`ConformalCharge` with a density of constant gradient (`Affine`; uniform is the case `f = 0`), `X = 0`, `Equilibrium`, and the fields of
`ExchangeBall`. `G_ab + λ g_ab = 8πG T_ab`, `G = a/(4ħE)`. -/
theorem einstein_without_registration_conformal (hd : 2 ≤ d) (hD : B.ExactLinkDeficit)
    (C : ConformalCharge B) (hU : C.Affine) (hX : B.X = 0) (hEq : B.Equilibrium) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress := by
  have h := B.einstein_without_registration hd hD (C.ballModularEnergy_of_affine hd hU hX) hEq
  rwa [hX, mul_zero, add_zero] at h

/-- **THEOREM** (section Z's `einstein_within_links`, conformal class). Hypotheses:
`LinkDeficit τ`, `ConformalCharge` with a density of constant gradient (`Affine`; uniform is the case `f = 0`), `X = 0`, `Equilibrium`. Einstein's
equation holds exactly, the cosmological term within `τ/coef` of `λ`. -/
theorem einstein_within_links_conformal (hd : 2 ≤ d) {τ : ℝ} (hD : B.LinkDeficit τ)
    (C : ConformalCharge B) (hU : C.Affine) (hX : B.X = 0) (hEq : B.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress ∧
      |Λ - B.referenceCurvature| ≤ τ / areaDeficitCoefficient d B.ℓ := by
  obtain ⟨Λ, h1, h2⟩ :=
    B.einstein_within_links hd hD (C.ballModularEnergy_of_affine hd hU hX) hEq
  refine ⟨Λ, h1, ?_⟩
  rwa [hX, mul_zero, add_zero] at h2

theorem alpha_eta (B : ExchangeBall d V L S ι) :
    8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.η = 2 * Real.pi / B.ħ := by
  rw [Unification.Jacobson.newtonG]
  field_simp [B.η_pos.ne', B.ħ_pos.ne']
  ring

/-- Under `Equilibrium` in frame `u`: `δA = −8πG δK`. -/
theorem deltaA_of_equilibrium {u : Fin d → ℝ} (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    B.deltaA u = -(8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.deltaK u) := by
  rw [B.deltaS_area_eq, B.deltaS_matter_eq, ← alpha_eta B] at hEq
  have hη := B.η_pos
  have : B.η * (B.deltaA u + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.deltaK u) =
      0 := by linear_combination hEq
  have := (mul_eq_zero.mp this).resolve_left hη.ne'
  linarith

/-- **THEOREM** (one rest frame, a conformal density that varies). With the deficit to within `τ`
in frame `u`, `ConformalCharge` with `|ε_u x − ε_u 0| ≤ L‖x‖`, and `Equilibrium` in that frame:
`|(G + λ g)(u, u) − 8πG T(u, u)| ≤ τ/coef + 8πG L ℓ`. -/
theorem frame_equation_conformal (hd : 2 ≤ d) (C : ConformalCharge B) {u : Fin d → ℝ}
    (hu : IsRestFrame u) {τ Lc : ℝ} (hL0 : 0 ≤ Lc)
    (hD : |B.deltaA u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ)
    (hL : ∀ x ∈ Metric.ball (0 : Slice d) B.ℓ, |C.density u x - C.density u 0| ≤ Lc * ‖x‖)
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * (u ⬝ᵥ (B.stress *ᵥ u))| ≤
      τ / areaDeficitCoefficient d B.ℓ +
        8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * Lc * B.ℓ := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η with hαdef
  set coef := areaDeficitCoefficient d B.ℓ with hcoefdef
  have hcoef : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hα : 0 ≤ α := by
    rw [hαdef, Unification.Jacobson.newtonG]
    have := B.ħ_pos; have := B.η_pos; positivity
  have hK := C.modular_energy_bound hd hu hL0 hL
  have hA := deltaA_of_equilibrium B hEq
  set Tq := u ⬝ᵥ (B.stress *ᵥ u)
  have e : (B.curvQuad u - α * Tq) * coef =
      (B.deltaA u + coef * B.curvQuad u) + α * (B.deltaK u - coef * Tq) := by
    rw [hA]; ring
  have hb : |(B.curvQuad u - α * Tq) * coef| ≤ τ + α * (Lc * B.ℓ * coef) := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add hD ?_)
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left hK hα
  rw [abs_mul, abs_of_pos hcoef] at hb
  rw [div_add' _ _ _ hcoef.ne', le_div_iff₀ hcoef]
  linarith

/-- **THEOREM** (Einstein's equation from an approximate modular energy). With `LinkDeficit τ`,
`|δK(u) − coef (T(u, u) + X)| ≤ ε` in every rest frame, and `Equilibrium`: Einstein's equation
holds exactly, `G_ab + Λ g_ab = 8πG T_ab`, with `|Λ − (λ + 8πG X)| ≤ (τ + 8πG ε)/coef`. The bound
`ε` must hold uniformly over all rest frames. -/
theorem einstein_within_approx (hd : 2 ≤ d) {τ ε : ℝ} (hD : B.LinkDeficit τ)
    (hK : ∀ u, IsRestFrame u →
      |B.deltaK u - areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤ ε)
    (hEq : B.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress ∧
      |Λ - (B.referenceCurvature + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X)| ≤
        (τ + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * ε) /
          areaDeficitCoefficient d B.ℓ := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η with hαdef
  set coef := areaDeficitCoefficient d B.ℓ with hcoefdef
  have hcoef : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hα : 0 ≤ α := by
    rw [hαdef, Unification.Jacobson.newtonG]
    have := B.ħ_pos; have := B.η_pos; positivity
  set N := B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress with hN
  have hNs : N.IsSymm := by
    rw [hN, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, B.curvQuad_symm.eq,
      B.stress_symm.eq]
  have hNq : ∀ u, u ⬝ᵥ (N *ᵥ u) = B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) := by
    intro u
    rw [hN, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hfr : ∀ u, IsRestFrame u → |u ⬝ᵥ (N *ᵥ u) - α * B.X| ≤ (τ + α * ε) / coef := by
    intro u hu
    have hA := deltaA_of_equilibrium B (hEq u hu)
    set Tq := u ⬝ᵥ (B.stress *ᵥ u)
    have e : (u ⬝ᵥ (N *ᵥ u) - α * B.X) * coef =
        (B.deltaA u + coef * B.curvQuad u) + α * (B.deltaK u - coef * (Tq + B.X)) := by
      rw [hNq, hA]; ring
    have hb : |(u ⬝ᵥ (N *ᵥ u) - α * B.X) * coef| ≤ τ + α * ε := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (hD u hu) ?_)
      rw [abs_mul, abs_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (hK u hu) hα
    rw [abs_mul, abs_of_pos hcoef] at hb
    rw [le_div_iff₀ hcoef]
    exact hb
  have hNb := symm_eq_smul_of_restFrame_bounded hd N hNs ((τ + α * ε) / coef + |α * B.X|)
    fun u hu => by
      have h := hfr u hu
      calc |u ⬝ᵥ (N *ᵥ u)| = |(u ⬝ᵥ (N *ᵥ u) - α * B.X) + α * B.X| := by ring_nf
        _ ≤ |u ⬝ᵥ (N *ᵥ u) - α * B.X| + |α * B.X| := abs_add_le _ _
        _ ≤ (τ + α * ε) / coef + |α * B.X| := by linarith
  set c := N ⟨0, by omega⟩ ⟨0, by omega⟩
  refine ⟨B.referenceCurvature + c, ?_, ?_⟩
  · have h1 : B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress =
        (-c) • minkowskiMatrix d := hNb
    rw [add_smul, ← add_assoc]
    rw [sub_eq_iff_eq_add] at h1
    rw [h1, neg_smul]
    abel
  · have h := hfr _ (isRestFrame_time hd)
    rw [Unification.Jacobson.basisVec_dotProduct_mulVec] at h
    have e : B.referenceCurvature + c - (B.referenceCurvature + α * B.X) =
        N ⟨0, by omega⟩ ⟨0, by omega⟩ - α * B.X := by ring
    rw [e]
    exact h

end Capstones

/-! ## §4. Section AJ's ball and section AS's whole -/

section ModeBallSection

open Unification.EntanglementSharedStructure (IsPureState)

variable {d : ℕ} {V L S J : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype J] [DecidableEq J] {N : ℕ}

/-- **THEOREM** (AJ's `ModeBall.einstein_eq`, conformal class). `ModularIsBoost` constructed (AJ)
and `BallModularEnergy` discharged: remaining hypotheses `ExactLinkDeficit`, `ConformalCharge`
with a density of constant gradient (`Affine`; uniform is the case `f = 0`), `X = 0`, `Equilibrium`. -/
theorem ModeBall.einstein_eq_conformal (B : ModeBall d V L S J N) (hd : 2 ≤ d)
    (hD : B.toExchangeBall.ExactLinkDeficit) (C : ConformalCharge B.toExchangeBall)
    (hU : C.Affine) (hX : B.X = 0) (hEq : B.toExchangeBall.Equilibrium) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.modes.ħ B.toExchangeBall.η) • B.stress :=
  einstein_without_registration_conformal B.toExchangeBall hd hD C hU hX hEq

/-- **THEOREM** (AJ's `ModeBall.einstein_eq_within`, conformal class). Remaining hypotheses
`LinkDeficit τ`, `ConformalCharge` with a density of constant gradient (`Affine`; uniform is the case `f = 0`), `X = 0`, `Equilibrium`. -/
theorem ModeBall.einstein_eq_within_conformal (B : ModeBall d V L S J N) (hd : 2 ≤ d) {τ : ℝ}
    (hD : B.toExchangeBall.LinkDeficit τ) (C : ConformalCharge B.toExchangeBall)
    (hU : C.Affine) (hX : B.X = 0) (hEq : B.toExchangeBall.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.modes.ħ B.toExchangeBall.η) • B.stress ∧
      |Λ - B.referenceCurvature| ≤ τ / areaDeficitCoefficient d B.ℓ :=
  einstein_within_links_conformal B.toExchangeBall hd hD C hU hX hEq

end ModeBallSection

section Whole

open Unification.RegistrationCore.FoldCommitment

variable {d : ℕ} {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)]

/-- **THEOREM** (section AS's `FoldedWhole` with its `energy` field discharged). A folded whole
whose every cut carries conformal matter (`ConformalCharge`) with a density of constant gradient (`Affine`; uniform is the case `f = 0`) and `X = 0`;
the remaining fields are AS's `counted` and `locks`. -/
def FoldedWhole.ofConformal (hd : 2 ≤ d) (cut : ∀ n, ExchangeBall d (V n) (L n) (S n) (ι n))
    (G T : Matrix (Fin d) (Fin d) ℝ) (ħ η : ℝ)
    (G_eq : ∀ n, (cut n).einstein = G) (T_eq : ∀ n, (cut n).stress = T)
    (ħ_eq : ∀ n, (cut n).ħ = ħ) (η_eq : ∀ n, (cut n).η = η)
    (counted : ∀ u, IsRestFrame u →
      Tendsto (fun n => misfit (cut n) u / coef (cut n)) atTop (𝓝 0))
    (locks : ∀ u, IsRestFrame u →
      Tendsto (fun n => defect (cut n) u / coef (cut n)) atTop (𝓝 0))
    (C : ∀ n, ConformalCharge (cut n)) (hU : ∀ n, (C n).Affine) (hX : ∀ n, (cut n).X = 0) :
    FoldedWhole d V L S ι where
  cut := cut
  G := G
  T := T
  ħ := ħ
  η := η
  G_eq := G_eq
  T_eq := T_eq
  ħ_eq := ħ_eq
  η_eq := η_eq
  counted := counted
  locks := locks
  energy := fun n => (C n).ballModularEnergy_of_affine hd (hU n) (hX n)

end Whole

end

end Unification.RegistrationCore.BallModular

#print axioms Unification.RegistrationCore.BallModular.ballModes_modular
#print axioms Unification.RegistrationCore.BallModular.ballModes_boostEig
#print axioms Unification.RegistrationCore.BallModular.ballModes_kms_iff
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.deltaK_of_uniform
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.ballModularEnergy_of_uniform
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.Uniform.affine
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.modular_energy_bound2
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.ballModularEnergy_of_affine
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.modular_energy_bound
#print axioms Unification.RegistrationCore.BallModular.ConformalCharge.modular_energy_bound_grad
#print axioms Unification.RegistrationCore.BallModular.einstein_without_registration_conformal
#print axioms Unification.RegistrationCore.BallModular.einstein_within_links_conformal
#print axioms Unification.RegistrationCore.BallModular.alpha_eta
#print axioms Unification.RegistrationCore.BallModular.deltaA_of_equilibrium
#print axioms Unification.RegistrationCore.BallModular.frame_equation_conformal
#print axioms Unification.RegistrationCore.BallModular.einstein_within_approx
#print axioms Unification.RegistrationCore.BallModular.ModeBall.einstein_eq_conformal
#print axioms Unification.RegistrationCore.BallModular.ModeBall.einstein_eq_within_conformal
