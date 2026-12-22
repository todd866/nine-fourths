import Unification.Geometry.ConformalBall
import Unification.RegistrationHeat.RindlerModes
import Unification.RegistrationHeat.Whole

/-!
# The small ball's own flow, and what the heat reads from an energy density

**Given.** Matter in a small ball. A pattern that turns at the frequency ratio `ν` against the ball's own unit flow is
a wedge pattern of boost frequency `ν`, carried over by the conformal map from the wedge to the ball
(`Geometry.ConformalBall.pullback_mode`).

**Proved.** `ballModes_modular`: the state of finitely many such patterns is thermal against the ball's flow.
`ballModes_kms_iff`: its period is one full turn, `2π`, of that flow. `charge_of_conformal`: for cuts that shrink to a
point, the heat reads the matter's energy density (`Whole.Reads`), if the matter has one as `ConformalCharge` says and that
density varies at a bounded rate. The field equation does not need this. It says what the tensor that the heat reads is made
of, for matter of that kind.

**Assumed**, by name: `ConformalCharge`, the field step. The heat of each frame, over `2π/ħ`, is the energy density on
the ball's slice weighted by the flow. For a conformal field in its vacuum this is a known result (Hislop and Longo
1982; Casini, Huerta and Myers 2011). It is not formalised here.

**Not shown.** `ConformalCharge` for any matter. Matter that is not conformal, such as dust, is not covered.
-/

namespace Unification.RegistrationCore.BallModular

open Matrix Filter Topology MeasureTheory
open Unification.Geometry.ConformalBall
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.RindlerModes
open Unification.RegistrationCore.FoldThermo (ham partition)
open Unification.EntanglementEquilibrium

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

/-! ## §2. The field step, and what the heat reads -/

section Charge

variable {d : ℕ}

/-- The ball's slice in a rest frame: `ℝ^{d−1}`. -/
abbrev Slice (d : ℕ) := EuclideanSpace ℝ (Fin (d - 1))

/-- **NAMED HYPOTHESIS** (the field step). The ball's matter has an energy density in each frame, equal to `T(u,u)` at
the centre, and the heat it takes, over `2π/ħ`, is that density weighted by the ball's own flow:
`∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) ε_u(x) dx`. -/
structure ConformalCharge {A M : Type*} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] (B : Ball d A M)
    (ħ : ℝ) (T : Matrix (Fin d) (Fin d) ℝ) where
  density : (Fin d → ℝ) → Slice d → ℝ
  continuous : ∀ u, Continuous (density u)
  centre : ∀ u, IsRestFrame u → density u 0 = u ⬝ᵥ (T *ᵥ u)
  charge : ∀ u, IsRestFrame u →
    ħ / (2 * Real.pi) * B.heat u = ∫ x in Metric.ball (0 : Slice d) B.ℓ, ballWeight B.ℓ x * density u x

/-- **The heat of matter with an energy density.** Cuts shrinking to a point, each with `ConformalCharge`, and in each frame
one bound on how fast the density varies. Then the heat reads the tensor `T` that gives the density at the point: the weights
of the flow add up to the ball's weight `w n`. -/
theorem charge_of_conformal {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
    [∀ n, DecidableEq (M n)] (hd : 2 ≤ d) (W : Whole d A M) {ħ : ℝ} {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.IsSymm)
    (C : ∀ n, ConformalCharge (W n) ħ T) (hℓ : Tendsto (fun n => (W n).ℓ) atTop (𝓝 0))
    (hL : ∀ u, IsRestFrame u → ∃ L, 0 ≤ L ∧ ∀ n, ∀ x ∈ Metric.ball (0 : Slice d) (W n).ℓ,
      |(C n).density u x - (C n).density u 0| ≤ L * ‖x‖) : W.Reads ħ T := ⟨hT, fun u hu => by
  obtain ⟨L, h0, h⟩ := hL u hu
  refine squeeze_zero_norm (a := fun n => L * (W n).ℓ) (fun n => ?_) (by simpa using hℓ.const_mul L)
  have hb := weighted_density_bound (W n).ℓ_pos h0 ((C n).continuous u) (h n)
  rw [integral_ballWeight_eq_coef hd (W n).ℓ_pos, ← (C n).charge u hu, (C n).centre u hu] at hb
  have hw := W.w_pos hd n
  rw [Real.norm_eq_abs, Whole.heatErr, div_sub' hw.ne', abs_div, abs_of_pos hw, div_le_iff₀ hw, mul_comm (W.w n)]
  exact hb⟩

end Charge

end

end Unification.RegistrationCore.BallModular

#print axioms Unification.RegistrationCore.BallModular.charge_of_conformal
