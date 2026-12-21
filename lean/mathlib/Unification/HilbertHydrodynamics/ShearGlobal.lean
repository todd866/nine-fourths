import Unification.HilbertHydrodynamics.ShearBilateral
import Unification.HilbertHydrodynamics.ShearBalance
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A global reciprocal oscillator on a bilateral shear band

The shear amplitude is fixed. The two shifts are bounded on the full
square-summable band, and the oscillator acts back on one coordinate.
The band energy counts a conjugate pair for each real amplitude, so its
contribution is the full squared norm. This explains the factor two in
the oscillator drive.
-/

noncomputable section
namespace HilbertSpine.ShearSector

def BandSolves (b g ω γ : ℝ) (x : ℝ → Band) (q p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x
      (b • (bandShift (-1) (x t) - bandShift 1 (x t)) - (g * p t) • tooth) t ∧
    HasDerivAt q (p t) t ∧
    HasDerivAt p (2 * g * (x t 1) - ω^2 * q t - γ * p t) t

def bandGenerator (b g ω γ : ℝ) : (Band × ℝ × ℝ) →L[ℝ] Band × ℝ × ℝ :=
  let X := ContinuousLinearMap.fst ℝ Band (ℝ × ℝ)
  let Y := ContinuousLinearMap.snd ℝ Band (ℝ × ℝ)
  let Q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y
  let P := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y
  let flow := b • ((bandShift (-1) - bandShift 1).comp X) - (g • P).smulRight tooth
  let accel := (2*g) • ((bandRead 1).comp X) - ω^2 • Q - γ • P
  flow.prod (P.prod accel)

theorem bandGenerator_apply (b g ω γ : ℝ) (x : Band) (q p : ℝ) :
    bandGenerator b g ω γ (x, q, p) =
      (b • (bandShift (-1) x - bandShift 1 x) - (g * p) • tooth,
        p, 2 * g * (x 1) - ω^2 * q - γ * p) := by
  rw [← bandRead_apply]
  rfl

/-- The exponential of one bounded operator supplies trajectories in both
time directions for arbitrary square-summable initial data. -/
theorem band_exists (b g ω γ : ℝ) (x0 : Band) (q0 p0 : ℝ) :
    ∃ x q p, x 0 = x0 ∧ q 0 = q0 ∧ p 0 = p0 ∧ BandSolves b g ω γ x q p := by
  let E := Band × ℝ × ℝ
  let A := bandGenerator b g ω γ
  let w0 : E := (x0, q0, p0)
  let w : ℝ → E := fun t => NormedSpace.exp (t • A) w0
  have hw : w 0 = w0 := by simp [w, NormedSpace.exp_zero]
  have hd (t : ℝ) : HasDerivAt w (A (w t)) t :=
    (ContinuousLinearMap.apply ℝ E w0).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t)
  let X := ContinuousLinearMap.fst ℝ Band (ℝ × ℝ)
  let Y := ContinuousLinearMap.snd ℝ Band (ℝ × ℝ)
  let Q := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Y
  let P := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp Y
  refine ⟨fun t => X (w t), fun t => Q (w t), fun t => P (w t),
    congrArg X hw, congrArg Q hw, congrArg P hw, ?_⟩
  intro t
  have h := hd t
  have ha : A (w t) = (b • (bandShift (-1) (X (w t)) - bandShift 1 (X (w t))) -
      (g * P (w t)) • tooth, P (w t), 2 * g * (X (w t) 1) - ω^2 * Q (w t) - γ * P (w t)) :=
    bandGenerator_apply b g ω γ (X (w t)) (Q (w t)) (P (w t))
  rw [ha] at h
  exact ⟨X.hasFDerivAt.comp_hasDerivAt t h, Q.hasFDerivAt.comp_hasDerivAt t h,
    P.hasFDerivAt.comp_hasDerivAt t h⟩

variable {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}

theorem band_hasDerivAt (h : BandSolves b g ω γ x q p) (t : ℝ) :
    HasDerivAt (fun s => (x s, q s, p s)) (bandGenerator b g ω γ (x t, q t, p t)) t := by
  rw [bandGenerator_apply]
  obtain ⟨hx, hq, hp⟩ := h t
  exact hx.prodMk (hq.prodMk hp)

/-- Agreement of the full state at any one time fixes the entire trajectory.
This holds for all damping coefficients, including nonzero damping. -/
theorem band_unique {y : ℝ → Band} {r s : ℝ → ℝ} {t : ℝ}
    (hx : BandSolves b g ω γ x q p) (hy : BandSolves b g ω γ y r s)
    (hx0 : x t = y t) (hq0 : q t = r t) (hp0 : p t = s t) :
    x = y ∧ q = r ∧ p = s := by
  have h : (fun a => (x a, q a, p a)) = (fun a => (y a, r a, s a)) :=
    ODE_solution_unique_univ (t₀ := t) (v := fun _ => ⇑(bandGenerator b g ω γ))
      (s := fun _ => Set.univ) (fun _ => (bandGenerator b g ω γ).lipschitzWith.lipschitzOnWith)
      (fun a => ⟨band_hasDerivAt hx a, Set.mem_univ _⟩)
      (fun a => ⟨band_hasDerivAt hy a, Set.mem_univ _⟩)
      (by simp only [hx0, hq0, hp0])
  exact ⟨funext fun a => congrArg Prod.fst (congrFun h a),
    funext fun a => congrArg (fun w => w.2.1) (congrFun h a),
    funext fun a => congrArg (fun w => w.2.2) (congrFun h a)⟩

/-- Internal power cancels at every time. Sensor damping is the only loss. -/
theorem band_power (h : BandSolves b g ω γ x q p) (t : ℝ) :
    HasDerivAt (fun s => ‖x s‖^2 + sensorEnergy ω (q s) (p s)) (-γ * (p t)^2) t := by
  obtain ⟨hx, hq, hp⟩ := h t
  have he := hx.norm_sq.fun_add (sensor_power ω γ (2 * g * (x t 1)) hq hp)
  rw [inner_sub_right, real_inner_smul_right, band_skew, real_inner_smul_right,
    inner_tooth] at he
  convert he using 1
  ring

theorem band_conserved (h : BandSolves b g ω 0 x q p) (s t : ℝ) :
    ‖x s‖^2 + sensorEnergy ω (q s) (p s) = ‖x t‖^2 + sensorEnergy ω (q t) (p t) :=
  is_const_of_deriv_eq_zero (fun r => (band_power h r).differentiableAt)
    (fun r => by rw [(band_power h r).deriv, neg_zero, zero_mul]) s t

theorem band_nonincrease (h : BandSolves b g ω γ x q p) (hγ : 0 ≤ γ) :
    Antitone (fun t => ‖x t‖^2 + sensorEnergy ω (q t) (p t)) := by
  refine antitone_of_deriv_nonpos (fun r => (band_power h r).differentiableAt) ?_
  intro r
  rw [(band_power h r).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sq_nonneg _)

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.bandGenerator_apply
#print axioms HilbertSpine.ShearSector.band_exists
#print axioms HilbertSpine.ShearSector.band_hasDerivAt
#print axioms HilbertSpine.ShearSector.band_unique
#print axioms HilbertSpine.ShearSector.band_power
#print axioms HilbertSpine.ShearSector.band_conserved
#print axioms HilbertSpine.ShearSector.band_nonincrease
