import Unification.RegistrationHeat.FieldCapstone
import Unification.Geometry.ConformalFRW

/-!
# A witness whose curvature is the Ricci tensor of a metric

`capstone_inhabited_extended` and `capstone_inhabited_continuum` take `R` to be the trace-reversed
`T`. Here `R` is computed: it is the Ricci tensor of the metric `g = e^{2x⁰} η` on `ℝᵈ`
(`Geometry/ConformalFRW.lean`), in the orthonormal frame `ê_a = e^{−x⁰} ∂_a`. The contracted
Bianchi identity is the metric's (`Geometry.contracted_bianchi_chart`), metric compatibility is
`Geometry.div_scalar_metric`, connectedness is the mean-value theorem on `ℝᵈ`, and conservation
of the matter is derived from the field equation and the Bianchi identity.

**The matter.** A perfect fluid at rest in the frame, `T̂ = (ρ + p) ê₀ê₀ + p η`, with
`ρ = (d − 1)(d − 2) e^{−2x⁰}/(2α)` and `p = −(d − 2)(d − 3) e^{−2x⁰}/(2α)`, `α = 2π/(ħσ ln 2)`.
These are the values for which the field equation holds for this metric (`einstein_eq`, with
`Λ = 0`): the metric is chosen, the curvature is computed, and the fluid is the matter that solves
the equation. COMPARISON (textbook FRW): in `d = 4` this is the spatially flat universe with
`w = p/ρ = −1/3`, scale factor linear in the comoving observers' clock count. `ρ > 0` and `ρ + p > 0`, so the null
energy condition holds strictly.

**The order.** The field equation holds exactly, at every point and to all orders: no expansion
about a point is used. The horizon construction uses `R̂` at each point (its null–null component
`k·R̂ k = c⁻¹ δA`) and the field-level step uses first derivatives (`div`, `extDeriv`).

**THEOREMS.**
* `horizonAt`, `region`: the local horizon at every point, `δA(k) = c k·R̂ k`; the
  `FieldHorizonField` over the metric region.
* `point`: every point carries a `WitnessPoint` (`δA ≥ 0` for every `k` and `> 0` on the null
  cone from the computed Ricci tensor; `flux_eq` from the field equation).
* `capstone_inhabited_metric`: in every `d ≥ 3`, with `R` the Ricci tensor of a metric and
  Bianchi from the metric, non-constant `T̂` and `R̂`, `div R̂ ≠ 0`, `extDeriv (tr R̂) ≠ 0`,
  whole-emitter counts, cross-sections and cuts satisfy every hypothesis of
  `field_einstein_of_horizonSaturated_mergeFree`, with positive bits and Einstein's equation.
  `capstone_inhabited_metric_covariant`: the same with covariant weighted counts.

**NOT SHOWN.** That `δA(k) = c k·R̂ k` is derived here from the metric's null congruences: it is
the definition of `δA` in `horizonAt`, as in every witness. The repository proves Raychaudhuri
focusing for a null congruence at an equilibrium cross section (`Geometry.Equilibrium`,
`Geometry.raychaudhuri_focusing`: `dθ/dλ = −k·Ric k`); constructing such a congruence of
`e^{2x⁰} η` through every point and every null `k`, and tying its `dθ/dλ` to this `δA`, is not
done. That the fluid is the matter of any
model upstream of the field equation: it is fixed by the equation.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Matrix Unification.Geometry Unification.Geometry.ConformalFRW

noncomputable section

variable {d : ℕ}

/-- The constants of the metric witness. -/
structure MetricData (d : ℕ) where
  three_le : 3 ≤ d
  σ : ℝ
  ħ : ℝ
  κ : ℝ
  c : ℝ
  A₀ : ℝ
  σ_pos : 0 < σ
  ħ_pos : 0 < ħ
  κ_pos : 0 < κ
  c_pos : 0 < c
  A₀_nonneg : 0 ≤ A₀

namespace MetricData

variable [NeZero d] (M : MetricData d)

/-- The coupling `2π / (ħ σ ln 2)`. -/
def α : ℝ := couplingConstant M.ħ (M.σ * Real.log 2)

omit [NeZero d] in
theorem α_pos : 0 < M.α := by
  have := M.ħ_pos; have := M.σ_pos; have := Real.log_pos one_lt_two; have := Real.pi_pos
  unfold α couplingConstant; positivity

/-- The Unruh temperature `ħ κ / 2π`. -/
def TU : ℝ := M.ħ * M.κ / (2 * Real.pi)

/-- The local horizon at `x`, in the orthonormal frame: `T̂` the fluid, `R̂` the metric's Ricci
tensor, `δA(k) = c k·R̂ k`. -/
def horizonAt (x : Vec d) : HorizonGeometry d where
  T := fluidT M.α x
  R := Rhat x
  T_symm := fluidT_symm M.α x
  R_symm := Rhat_symm x
  η := M.σ * Real.log 2
  η_pos := densityEta_pos M.σ_pos
  ħ := M.ħ
  ħ_pos := M.ħ_pos
  κ := M.κ
  κ_pos := M.κ_pos
  c := M.c
  c_pos := M.c_pos
  deltaQ k := (M.κ * M.c) * (k ⬝ᵥ (fluidT M.α x *ᵥ k))
  deltaA k := M.c * (k ⬝ᵥ (Rhat x *ᵥ k))
  TU := M.TU
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area _ _ := rfl

/-- **The metric region**: `ℝᵈ` with the frame operators of `g = e^{2x⁰} η`, the fluid and the
metric's Ricci tensor, and the local horizon at every point. -/
def region : FieldHorizonField (Vec d) d where
  toFieldDiffGeom := geom M.α M.α_pos.ne'
  η := M.σ * Real.log 2
  η_pos := densityEta_pos M.σ_pos
  ħ := M.ħ
  ħ_pos := M.ħ_pos
  c := M.c
  c_pos := M.c_pos
  horizon x := M.horizonAt x
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **CONSTRUCTION**. Every point of the metric region carries a `WitnessPoint`. -/
def point (x : Vec d) : WitnessPoint (M.region.horizon x) where
  σ := M.σ
  σ_pos := M.σ_pos
  A₀ := M.A₀
  A₀_nonneg := M.A₀_nonneg
  deltaA_nonneg k := mul_nonneg M.c_pos.le (quad_Rhat_nonneg M.three_le x k)
  deltaA_pos k hk := mul_pos M.c_pos (quad_Rhat_pos M.three_le x hk)
  flux_eq k hk := by
    change (M.κ * M.c) * (k ⬝ᵥ (fluidT M.α x *ᵥ k)) =
      M.TU * (Real.log 2 * (M.σ * (M.c * (k ⬝ᵥ (Rhat x *ᵥ k)))))
    rw [quad_Rhat_null M.α M.α_pos.ne' x hk]
    have := M.ħ_pos.ne'; have := M.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold TU α couplingConstant
    field_simp

theorem region_T (x : Vec d) : M.region.T x = fluidT M.α x := rfl

theorem region_R (x : Vec d) : M.region.R x = Rhat x := rfl

include M in
/-- **THEOREM** (the metric capstone for any constants). -/
theorem capstone :
    ∃ (F : FieldHorizonField (Vec d) d)
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, F.R x = Rhat x) ∧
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
    field_region_capstone_whole M.three_le M.region M.point M.σ_pos (fun _ => rfl)
  exact ⟨M.region, fun x => (M.point x).wholeLost, fun x => (M.point x).crossSection,
    fun x => (M.point x).wholeCut, M.σ, fun _ => rfl, fun _ _ _ => rfl, trace_Rhat, M.σ_pos,
    fun _ => rfl, h1, h2, h3, h4, h5, fluidT_ne_time M.α M.three_le M.α_pos,
    Rhat_ne_time M.three_le, div_Rhat_ne_zero M.three_le, extDeriv_trace_ne_zero M.three_le, h6⟩

end MetricData

/-- The constants `1`, `A₀ = 0`. -/
def unitMetric (d : ℕ) (hd : 3 ≤ d) : MetricData d :=
  ⟨hd, 1, 1, 1, 1, 0, one_pos, one_pos, one_pos, one_pos, le_rfl⟩

/-- **THEOREM** (`capstone_inhabited_metric`). In every dimension `d ≥ 3` there is a region of
admissible fields on `ℝᵈ` whose `R` is, at every point, the Ricci tensor of the metric
`e^{2x⁰} η` in the orthonormal frame (computed from `Geometry.ricci`), whose trace is the metric's
scalar curvature, and whose contracted Bianchi identity, metric compatibility and connectedness are
proved from the metric and real derivatives; `T` is a perfect fluid and conservation is derived.
`T` and `R` are not constant, `div R ≠ 0` and `extDeriv (tr R) ≠ 0`. At every point whole-emitter
matter counts, cross-sections with one `σ > 0` and horizon cuts satisfy every hypothesis of
`field_einstein_of_horizonSaturated_mergeFree`, with positive bits on every null generator, and
Einstein's equation holds with coupling `2π/(ħσ ln 2)`. -/
theorem capstone_inhabited_metric {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (Vec d) d)
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, F.R x = Rhat x) ∧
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
  exact ⟨this, (unitMetric d hd).capstone⟩

/-- **THEOREM** (`capstone_inhabited_metric_covariant`). The same metric region with covariant
weighted counts at the horizon's `ħ` (total weight scaling as `|t|`) and every hypothesis of
`field_weighted_einstein_of_horizonSaturated_mergeFree`. -/
theorem capstone_inhabited_metric_covariant {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (Vec d) d)
      (L : ∀ x, WeightedLostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (σ : ℝ),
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
    field_region_capstone_covariant hd (unitMetric d hd).region (unitMetric d hd).point
      (unitMetric d hd).σ_pos (fun _ => rfl)
  exact ⟨this, (unitMetric d hd).region, fun x => ((unitMetric d hd).point x).covLost,
    fun x => ((unitMetric d hd).point x).crossSection,
    fun x => ((unitMetric d hd).point x).covCut, (unitMetric d hd).σ, fun _ _ _ => rfl,
    (unitMetric d hd).σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.α_pos
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.region_T
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.region_R
#print axioms Unification.RegistrationCore.HorizonPencil.MetricData.capstone
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_metric
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_metric_covariant
