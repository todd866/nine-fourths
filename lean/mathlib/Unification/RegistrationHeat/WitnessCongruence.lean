import Unification.RegistrationHeat.WitnessMetric
import Unification.Geometry.ConformalCongruence

/-!
# The metric witness with the area change read from the metric's light rays

In `WitnessMetric.horizonAt` the area change is the definition `δA(k) = c k·R̂ k`, and the field
`raychaudhuri_area` holds by `rfl`. Here the local horizon at each point is
`Geometry.congruenceHorizon` for the equilibrium null congruences of `g = e^{2x⁰} η` constructed in
`Geometry.ConformalCongruence`: `δA(k) = −c dθ/dλ (x)` along the congruence of `k` through `x`,
and `raychaudhuri_area` is the theorem `Geometry.deltaA_from_congruence` (Raychaudhuri focusing
in the metric's own chart, `Geometry.raychaudhuri_focusing_chart`). The curvature, its Bianchi
identity and the matter are those of `WitnessMetric`.

**THEOREMS.**
* `horizonRays`, `regionRays`: the local horizons and the `FieldHorizonField`; `regionRays` is the
  general `Geometry.congruenceField` instantiated with the constructed congruences, `R = R̂` by
  `frame_ricci`, `δA` read from the congruences.
* `regionRays_deltaA`: `δA(k) = −c dθ/dλ (x)` on every null `k` at every `x`.
* `pointRays`: every point carries a `WitnessPoint`; `δA > 0` on the null cone now follows from
  focusing (`deltaA_from_congruence` and `quad_Rhat_pos`).
* `capstone_inhabited_metric_congruence` (and `_covariant`): the statements of
  `capstone_inhabited_metric` (and `_covariant`), with the equilibrium congruences exhibited, `θ = 0`
  at every point and the area change equal to their focusing.

**NOT SHOWN.** As in `ConformalCongruence`: the area beyond the first-order expansion; `c` is a
constant of the construction. As in `WitnessMetric`: the matter is read off from the field
equation, and the pointwise data (`σ`, the window, `A₀`) are chosen.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Matrix Unification.Geometry Unification.Geometry.ConformalFRW
open Unification.Geometry.ConformalCongruence

noncomputable section

variable {d : ℕ}

namespace MetricData

variable [NeZero d] (M : MetricData d)

/-- The local horizon at `x` from the light rays: `congruenceHorizon` for `congruence x`. -/
def horizonRays (x : Vec d) : HorizonGeometry d :=
  congruenceHorizon (congruence x) (fluidT M.α x) (fluidT_symm M.α x) (M.σ * Real.log 2) M.ħ
    M.κ M.c (densityEta_pos M.σ_pos) M.ħ_pos M.κ_pos M.c_pos

/-- **The metric region with `δA` from the light rays**: the general `Geometry.congruenceField`
for the chart of `e^{2x⁰} η` at every point, its frames and its constructed congruences. -/
def regionRays : FieldHorizonField (Vec d) d :=
  congruenceField (geom M.α M.α_pos.ne') (fun _ => metric d) (fun x => x) frame congruence
    (fun x => frame_ricci x) (fluidT_symm M.α) (M.σ * Real.log 2) M.ħ M.κ M.c
    (densityEta_pos M.σ_pos) M.ħ_pos M.κ_pos M.c_pos

theorem regionRays_horizon (x : Vec d) : M.regionRays.horizon x = M.horizonRays x := rfl

/-- **THEOREM**. On every null `k` at every `x`, `δA(k) = −c dθ/dλ (x)` along the metric's
equilibrium congruence of `k` through `x`. -/
theorem regionRays_deltaA (x : Vec d) (k : Vec d) (hk : IsNull k) :
    (M.regionRays.horizon x).deltaA k =
      -M.c * ev x (along (congruence x k hk).k (expansion (metric d) (congruence x k hk).k)) :=
  congruenceHorizon_deltaA _ _ _ _ _ _ _ _ _ _ _ k hk

theorem regionRays_deltaA_eq (x : Vec d) (k : Vec d) (hk : IsNull k) :
    (M.regionRays.horizon x).deltaA k = M.c * (k ⬝ᵥ (Rhat x *ᵥ k)) :=
  ConformalCongruence.deltaA_from_congruence x M.c k hk

/-- **CONSTRUCTION**. Every point of the region carries a `WitnessPoint`. -/
def pointRays (x : Vec d) : WitnessPoint (M.regionRays.horizon x) where
  σ := M.σ
  σ_pos := M.σ_pos
  A₀ := M.A₀
  A₀_nonneg := M.A₀_nonneg
  deltaA_nonneg k := by
    by_cases hk : IsNull k
    · rw [M.regionRays_deltaA_eq x k hk]
      exact mul_nonneg M.c_pos.le (quad_Rhat_nonneg M.three_le x k)
    · change congruenceDeltaA (congruence x) M.c k ≥ 0
      simp [congruenceDeltaA, hk]
  deltaA_pos k hk := by
    rw [M.regionRays_deltaA_eq x k hk]
    exact mul_pos M.c_pos (quad_Rhat_pos M.three_le x hk)
  flux_eq k hk := by
    rw [M.regionRays_deltaA_eq x k hk]
    change (M.κ * M.c) * (k ⬝ᵥ (fluidT M.α x *ᵥ k)) =
      M.ħ * M.κ / (2 * Real.pi) * (Real.log 2 * (M.σ * (M.c * (k ⬝ᵥ (Rhat x *ᵥ k)))))
    rw [quad_Rhat_null M.α M.α_pos.ne' x hk]
    have := M.ħ_pos.ne'; have := M.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold α couplingConstant
    field_simp

include M in
/-- **THEOREM** (the capstone with `δA` from the light rays, any constants). -/
theorem capstoneRays :
    ∃ (F : FieldHorizonField (Vec d) d)
      (gen : ∀ x, EquilibriumCongruences (metric d) x (frame x))
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, F.R x = Rhat x) ∧
      (∀ x k (hk : IsNull k), (F.horizon x).deltaA k =
        -F.c * ev x (along (gen x k hk).k (expansion (metric d) (gen x k hk).k))) ∧
      (∀ x k (hk : IsNull k), ev x (expansion (metric d) (gen x k hk).k) = 0) ∧
      (∀ x a b, F.R x a b = ev x (expS (-2) * ricci (metric d) a b)) ∧
      (∀ x, minkowskiTrace (F.R x) = ev x (scalarCurvature (metric d))) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      F.T 0 ≠ F.T (Pi.single 0 1) ∧ F.R 0 ≠ F.R (Pi.single 0 1) ∧
      F.div ⟨F.R, F.R_mem⟩ ≠ 0 ∧ F.extDeriv ⟨_, F.trace_mem F.R F.R_mem⟩ ≠ 0 ∧
      ∃ Λ : ℝ, ∀ x,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    field_region_capstone_whole M.three_le M.regionRays M.pointRays M.σ_pos (fun _ => rfl)
  exact ⟨M.regionRays, congruence, fun x => (M.pointRays x).wholeLost,
    fun x => (M.pointRays x).crossSection, fun x => (M.pointRays x).wholeCut, M.σ, fun _ => rfl,
    M.regionRays_deltaA, fun x k hk => expansion_at x k hk, fun _ _ _ => rfl, trace_Rhat,
    M.σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, fluidT_ne_time M.α M.three_le M.α_pos,
    Rhat_ne_time M.three_le, div_Rhat_ne_zero M.three_le, extDeriv_trace_ne_zero M.three_le, h6⟩

end MetricData

/-- **THEOREM** (`capstone_inhabited_metric_congruence`). In every dimension `d ≥ 3`: the region of
`capstone_inhabited_metric` (`R` the Ricci tensor of `e^{2x⁰} η` in the frame, its Bianchi
identity from the metric, the perfect fluid, conservation derived), with the local horizon at every
point built from the metric's light rays. There are equilibrium null congruences of the metric
through every point in every null direction (`θ = 0` there), the horizon's area change on every
null `k` is `−c dθ/dλ` along the congruence of `k`, and `raychaudhuri_area` is a theorem. With it:
whole-emitter counts, cross-sections with one `σ > 0` and horizon cuts satisfying every hypothesis
of `field_einstein_of_horizonSaturated_mergeFree`, positive bits on every null generator, and
Einstein's equation with coupling `2π/(ħσ ln 2)`. -/
theorem capstone_inhabited_metric_congruence {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (Vec d) d)
      (gen : ∀ x, EquilibriumCongruences (metric d) x (frame x))
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, F.R x = Rhat x) ∧
      (∀ x k (hk : IsNull k), (F.horizon x).deltaA k =
        -F.c * ev x (along (gen x k hk).k (expansion (metric d) (gen x k hk).k))) ∧
      (∀ x k (hk : IsNull k), ev x (expansion (metric d) (gen x k hk).k) = 0) ∧
      (∀ x a b, F.R x a b = ev x (expS (-2) * ricci (metric d) a b)) ∧
      (∀ x, minkowskiTrace (F.R x) = ev x (scalarCurvature (metric d))) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      F.T 0 ≠ F.T (Pi.single 0 1) ∧ F.R 0 ≠ F.R (Pi.single 0 1) ∧
      F.div ⟨F.R, F.R_mem⟩ ≠ 0 ∧ F.extDeriv ⟨_, F.trace_mem F.R F.R_mem⟩ ≠ 0 ∧
      ∃ Λ : ℝ, ∀ x,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have : NeZero d := ⟨by omega⟩
  exact ⟨this, (unitMetric d hd).capstoneRays⟩

/-- **THEOREM** (`capstone_inhabited_metric_congruence_covariant`). The same region, with `δA`
from the light rays, and covariant weighted counts satisfying every hypothesis of
`field_weighted_einstein_of_horizonSaturated_mergeFree`. -/
theorem capstone_inhabited_metric_congruence_covariant {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (Vec d) d)
      (gen : ∀ x, EquilibriumCongruences (metric d) x (frame x))
      (L : ∀ x, WeightedLostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x k (hk : IsNull k), (F.horizon x).deltaA k =
        -F.c * ev x (along (gen x k hk).k (expansion (metric d) (gen x k hk).k))) ∧
      (∀ x a b, F.R x a b = ev x (expS (-2) * ricci (metric d) a b)) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, WeightedBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      (∀ x, (L x).CovariantClocks (covTicks (F.horizon x))) ∧ (∀ x, (L x).AtHorizonTick) ∧
      (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
        ((L x).family (t • k)).totalWeight = |t| * ((L x).family k).totalWeight) ∧
      ∃ Λ : ℝ, ∀ x,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    field_region_capstone_covariant hd (unitMetric d hd).regionRays (unitMetric d hd).pointRays
      (unitMetric d hd).σ_pos (fun _ => rfl)
  exact ⟨this, (unitMetric d hd).regionRays, congruence,
    fun x => ((unitMetric d hd).pointRays x).covLost,
    fun x => ((unitMetric d hd).pointRays x).crossSection,
    fun x => ((unitMetric d hd).pointRays x).covCut, (unitMetric d hd).σ,
    (unitMetric d hd).regionRays_deltaA, fun _ _ _ => rfl,
    (unitMetric d hd).σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.horizonRays
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.regionRays
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.regionRays_horizon
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.regionRays_deltaA
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.regionRays_deltaA_eq
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.pointRays
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.capstoneRays
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_metric_congruence
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_metric_congruence_covariant
