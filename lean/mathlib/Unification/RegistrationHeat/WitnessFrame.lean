import Unification.RegistrationHeat.WitnessMetric
import Unification.Geometry.ConformallyFlat

/-!
# The registration capstones over any metric with a frame field, with `δA` from its light rays

`WitnessCongruence` states the capstones for the one metric `e^{2x⁰} η`. Here they are stated for
**every metric on `ℝᵈ` with an orthonormal frame field** (area change read from first-order
equilibrium congruences, `Geometry.JetCongruence`) and for **every conformally flat metric**
`e^{2φ} η` (area change read from its exact light rays, `Geometry.ConformallyFlat`).

**The region.** `Geometry.FrameRegion.einsteinGeom`: `R̂` the metric's Ricci tensor in the frame,
Bianchi from the metric, matter `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)` with `α = 2π/(ħσ ln 2)` (read off from
the field equation; conservation derived). The local horizon at each point is
`Geometry.jetHorizon` for the given congruences: `δA(k) = −c dθ/dλ` along the congruence of `k`.

**NAMED HYPOTHESIS** (`StrictNullConvergence`): `k·R̂(x) k > 0` for every null `k` at every point. It
is what makes every null generator carry positive bits (`WitnessPoint.deltaA_pos`); for
`e^{2x⁰} η` it is a theorem (`ConformalFRW.quad_Rhat_pos`, transported in
`strictNullConvergence_x0`).

**THEOREMS.**
* `frameRegion`, `framePoint`: the `FieldHorizonField` and a `WitnessPoint` at every point.
* `capstone_frame`, `capstone_frame_covariant`: for every metric with a frame field, every choice of
  first-order equilibrium congruences, and strict null convergence: whole-emitter counts
  (`capstone_frame`) or covariant weighted counts (`capstone_frame_covariant`), cross-sections with one `σ > 0` and horizon cuts satisfying every hypothesis of
  `field_einstein_of_horizonSaturated_mergeFree` (weighted), positive bits on every null generator,
  `δA = −c dθ/dλ` along the congruences, `θ = 0` at every point, `R̂` the metric's Ricci tensor and
  `tr R̂` its scalar curvature, and Einstein's equation with coupling `2π/(ħσ ln 2)`.
* `capstone_conformal`: the same for every conformally flat metric with strict null convergence,
  with `δA` read from the exact light-ray congruences `ConformallyFlat.cong φ x k`.
* `metric_x0_eq`, `strictNullConvergence_x0`, `capstone_conformal_x0`: for `φ = x⁰` the metric is
  that of `ConformalFRW` and the hypothesis holds, so `capstone_conformal` is not vacuous.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Matrix Unification.Geometry Unification.Geometry.FrameRegion

noncomputable section

variable {d : ℕ}

/-- **NAMED HYPOTHESIS** (strict null convergence of the metric). `k·R̂(x) k > 0` for every null `k`
at every point. -/
def StrictNullConvergence {m : Metric d} [NeZero d] (F : FrameField m) : Prop :=
  ∀ x k, IsNull k → 0 < k ⬝ᵥ (Rhat F x *ᵥ k)

namespace MetricData

variable [NeZero d] (M : MetricData d) {m : Metric d} (F : FrameField m)
  (gen : ∀ x, JetCongruences m x (F.at x))

/-- **The region of a metric with a frame field**, with `δA` read from the congruences `gen`. -/
def frameRegion : FieldHorizonField (Vec d) d :=
  jetField' (einsteinGeom F M.α_pos.ne') (fun _ => m) (fun x => x) F.at gen
    (fun x => at_ricci F x) (einsteinT_symm F M.α) (M.σ * Real.log 2) M.ħ M.κ M.c
    (densityEta_pos M.σ_pos) M.ħ_pos M.κ_pos M.c_pos

theorem frameRegion_deltaA (x : Vec d) (k : Vec d) (hk : IsNull k) :
    ((M.frameRegion F gen).horizon x).deltaA k =
      -M.c * ev x (along (gen x k hk).k (expansion m (gen x k hk).k)) := by
  change jetDeltaA (gen x) M.c k = _
  simp [jetDeltaA, hk]

theorem frameRegion_deltaA_eq (x : Vec d) (k : Vec d) (hk : IsNull k) :
    ((M.frameRegion F gen).horizon x).deltaA k = M.c * (k ⬝ᵥ (Rhat F x *ᵥ k)) := by
  change jetDeltaA (gen x) M.c k = _
  rw [jetDeltaA_eq _ _ _ hk, at_ricci]

/-- **CONSTRUCTION**. Under strict null convergence every point carries a `WitnessPoint`. -/
def framePoint (hNC : StrictNullConvergence F) (x : Vec d) :
    WitnessPoint ((M.frameRegion F gen).horizon x) where
  σ := M.σ
  σ_pos := M.σ_pos
  A₀ := M.A₀
  A₀_nonneg := M.A₀_nonneg
  deltaA_nonneg k := by
    by_cases hk : IsNull k
    · rw [M.frameRegion_deltaA_eq F gen x k hk]
      exact mul_nonneg M.c_pos.le (hNC x k hk).le
    · change jetDeltaA (gen x) M.c k ≥ 0
      simp [jetDeltaA, hk]
  deltaA_pos k hk := by
    rw [M.frameRegion_deltaA_eq F gen x k hk]
    exact mul_pos M.c_pos (hNC x k hk)
  flux_eq k hk := by
    rw [M.frameRegion_deltaA_eq F gen x k hk]
    change (M.κ * M.c) * (k ⬝ᵥ (einsteinT F M.α x *ᵥ k)) =
      M.ħ * M.κ / (2 * Real.pi) * (Real.log 2 * (M.σ * (M.c * (k ⬝ᵥ (Rhat F x *ᵥ k)))))
    rw [quad_einsteinT F M.α_pos.ne' x hk]
    have := M.ħ_pos.ne'; have := M.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold α couplingConstant
    field_simp

end MetricData

/-- **THEOREM** (the capstone over any metric with a frame field). For every metric `m` on `ℝᵈ`,
`d ≥ 3`, with an orthonormal frame field `F`, every choice `gen` of first-order equilibrium null
congruences at every point, and strict null convergence: the region of `m` with the horizon at
each point read from `gen` satisfies every hypothesis of
`field_einstein_of_horizonSaturated_mergeFree` with whole emitters, and Einstein's equation holds. The matter is `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`, defined from `R̂`, so the field equation holds by
construction; what is shown is that all the registration hypotheses are inhabited together with it. -/
theorem capstone_frame [NeZero d] (M : MetricData d) {m : Metric d} (F : FrameField m)
    (gen : ∀ x, JetCongruences m x (F.at x)) (hNC : StrictNullConvergence F) :
    ∃ (H : FieldHorizonField (Vec d) d)
      (L : ∀ x, LostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat F x) ∧
      (∀ x k (hk : IsNull k), (H.horizon x).deltaA k =
        -H.c * ev x (along (gen x k hk).k (expansion m (gen x k hk).k))) ∧
      (∀ x k (hk : IsNull k), ev x (expansion m (gen x k hk).k) = 0) ∧
      (∀ x, minkowskiTrace (H.R x) = ev x (scalarCurvature m)) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant H.ħ (σ * Real.log 2) • H.T x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    field_region_capstone_whole M.three_le (M.frameRegion F gen) (M.framePoint F gen hNC) M.σ_pos
      (fun _ => rfl)
  exact ⟨M.frameRegion F gen, fun x => (M.framePoint F gen hNC x).wholeLost,
    fun x => (M.framePoint F gen hNC x).crossSection, fun x => (M.framePoint F gen hNC x).wholeCut,
    M.σ, fun _ => rfl, M.frameRegion_deltaA F gen, fun x k hk => expansion_zero_jet (gen x k hk),
    trace_Rhat F, M.σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, h6⟩

/-- **THEOREM** (the covariant capstone over any metric with a frame field). As `capstone_frame`,
with covariant weighted counts satisfying every hypothesis of
`field_weighted_einstein_of_horizonSaturated_mergeFree`. The matter is `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`, defined from `R̂`, so the field equation holds by
construction; what is shown is that all the registration hypotheses are inhabited together with it. -/
theorem capstone_frame_covariant [NeZero d] (M : MetricData d) {m : Metric d} (F : FrameField m)
    (gen : ∀ x, JetCongruences m x (F.at x)) (hNC : StrictNullConvergence F) :
    ∃ (H : FieldHorizonField (Vec d) d)
      (L : ∀ x, WeightedLostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat F x) ∧
      (∀ x k (hk : IsNull k), (H.horizon x).deltaA k =
        -H.c * ev x (along (gen x k hk).k (expansion m (gen x k hk).k))) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, WeightedBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      (∀ x, (L x).CovariantClocks (covTicks (H.horizon x))) ∧ (∀ x, (L x).AtHorizonTick) ∧
      (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
        ((L x).family (t • k)).totalWeight = |t| * ((L x).family k).totalWeight) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant H.ħ (σ * Real.log 2) • H.T x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    field_region_capstone_covariant M.three_le (M.frameRegion F gen) (M.framePoint F gen hNC)
      M.σ_pos (fun _ => rfl)
  exact ⟨M.frameRegion F gen, fun x => (M.framePoint F gen hNC x).covLost,
    fun x => (M.framePoint F gen hNC x).crossSection, fun x => (M.framePoint F gen hNC x).covCut,
    M.σ, fun _ => rfl, M.frameRegion_deltaA F gen, M.σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, h6,
    h7, h8, h9⟩

open Unification.Geometry.ConformallyFlat in
/-- **THEOREM** (the capstone over every conformally flat metric, `δA` from its exact light rays).
For every smooth `φ` on `ℝᵈ`, `d ≥ 3`, with strict null convergence of `e^{2φ} η`: the capstone
conclusions, with `δA(k) = −c dθ/dλ` along the exact equilibrium null congruence `cong φ x k`
(null and affinely geodesic on a neighbourhood of `x`). The matter is `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`, defined from `R̂`, so the field equation holds by
construction; what is shown is that all the registration hypotheses are inhabited together with it. -/
theorem capstone_conformal [NeZero d] (M : MetricData d) (φ : Scalar d)
    (hNC : StrictNullConvergence (frameField φ)) :
    ∃ (H : FieldHorizonField (Vec d) d)
      (L : ∀ x, LostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat (frameField φ) x) ∧
      (∀ x k (_ : IsNull k), (H.horizon x).deltaA k =
        -H.c * ev x (along (cong φ x k) (expansion (metric φ) (cong φ x k)))) ∧
      (∀ x k (_ : IsNull k), ev x (expansion (metric φ) (cong φ x k)) = 0) ∧
      (∀ x, minkowskiTrace (H.R x) = ev x (scalarCurvature (metric φ))) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant H.ħ (σ * Real.log 2) • H.T x :=
  capstone_frame M (frameField φ) (fun x => (congruences φ x).toJet) hNC

/-! ## The hypothesis holds for `φ = x⁰` -/

open Unification.Geometry.ConformalCongruence (coord) in
/-- **THEOREM**. For `φ = x⁰` the conformally flat metric is the metric of `ConformalFRW`. -/
theorem metric_x0_eq [NeZero d] :
    ConformallyFlat.metric (coord (0 : Fin d)) = ConformalFRW.metric d := rfl

open Unification.Geometry.ConformalCongruence (coord) in
theorem Rhat_x0 [NeZero d] (x : Vec d) :
    Rhat (ConformallyFlat.frameField (coord (0 : Fin d))) x = ConformalFRW.Rhat x := by
  rw [← at_ricci, ← ConformalCongruence.frame_ricci]
  unfold PointFrame.ricci
  have hE : ((ConformallyFlat.frameField (coord (0 : Fin d))).at x).E = (ConformalCongruence.frame x).E := by
    ext a b
    simp only [FrameField.at, ConformallyFlat.frameField, ConformalCongruence.frame, atPoint,
      map_mul, ConformallyFlat.ev_eφ, ConformalFRW.ev_C, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ConformalCongruence.ev_coord]
    unfold ConformalFRW.δ; ring_nf
  rw [hE]; rfl

open Unification.Geometry.ConformalCongruence (coord) in
/-- **THEOREM**. Strict null convergence holds for `φ = x⁰` in every `d ≥ 3`. -/
theorem strictNullConvergence_x0 [NeZero d] (hd : 3 ≤ d) :
    StrictNullConvergence (ConformallyFlat.frameField (coord (0 : Fin d))) := fun x _ hk => by
  rw [Rhat_x0]; exact ConformalFRW.quad_Rhat_pos hd x hk

open Unification.Geometry.ConformalCongruence (coord) in
/-- **THEOREM** (`capstone_conformal` is inhabited). Its hypotheses hold for `φ = x⁰`. -/
theorem capstone_conformal_x0 [NeZero d] (M : MetricData d) :
    ∃ (H : FieldHorizonField (Vec d) d)
      (L : ∀ x, LostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat (ConformallyFlat.frameField (coord (0 : Fin d))) x) ∧
      0 < σ ∧ (∀ x, (L x).Reversible) ∧ (∀ x, (Hc x).HorizonSaturated) ∧
      (∀ x, (Hc x).HorizonMergeFree) ∧ (∀ x, RegistrationBalance (L x) (C x)) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant H.ħ (σ * Real.log 2) • H.T x := by
  obtain ⟨H, L, C, Hc, σ, h1, -, -, -, h5, -, h7, h8, h9, h10, h11, h12⟩ :=
    capstone_conformal M (coord 0) (strictNullConvergence_x0 M.three_le)
  exact ⟨H, L, C, Hc, σ, h1, h5, h7, h8, h9, h10, h11, h12⟩

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.StrictNullConvergence
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.frameRegion
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.frameRegion_deltaA
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.frameRegion_deltaA_eq
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.framePoint
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_frame
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_frame_covariant
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_conformal
#print axioms Unification.RegistrationCore.HorizonPencil.metric_x0_eq
#print axioms Unification.RegistrationCore.HorizonPencil.Rhat_x0
#print axioms Unification.RegistrationCore.HorizonPencil.strictNullConvergence_x0
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_conformal_x0
