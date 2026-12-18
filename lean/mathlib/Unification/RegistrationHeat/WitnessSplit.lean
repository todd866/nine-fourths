import Unification.RegistrationHeat.WitnessFrame
import Unification.Geometry.StaticRicci

/-!
# The registration capstones for every metric in `TimeSplit`, with no frame supplied

`WitnessFrame.capstone_frame` takes an orthonormal frame field as data. Here the frame is
`Geometry.FrameGramSchmidt.frameField`, chosen from the existence proved by Gram–Schmidt for every
metric on `ℝ^{n+1}` with `g₀₀ < 0` and positive definite Schur complement (`TimeSplit`), and strict
null convergence is stated on the metric itself, with no frame.

**NAMED HYPOTHESIS** (`NullConvergence`): `Ric(x)(v, v) > 0` for every nonzero `g(x)`-null
coordinate vector `v` at every point.

**THEOREMS.**
* `strictNullConvergence_iff`: for any frame field `F`, `StrictNullConvergence F ↔ NullConvergence`.
  The frame-dependent hypothesis of `capstone_frame` is a property of the metric alone.
* `capstone_split`: for every metric in `TimeSplit` with `NullConvergence`, the conclusions of
  `capstone_frame` (whole-emitter counts, saturated merge-free cuts, balance, positive bits,
  Einstein's equation with coupling `2π/(ħσ ln 2)`) over the region of the constructed frame, with
  `δA = −c dθ/dλ` along the first-order equilibrium congruences `jetCongruences`.
* `capstone_static`: for the metric `−e^{|x|²} (dx⁰)² + |dx|²` of `FrameGramSchmidt.staticMetric`,
  the registration conclusions of `capstone_split` (reversibility, saturation, merge-freeness,
  balance, positive bits, Einstein's equation), under `NullConvergence`.
* `nullConvergence_x0`: `e^{2x⁰} η` satisfies `NullConvergence` (from `strictNullConvergence_x0`).
* `nullConvergence_static`, `capstone_static_holds`: for `d = n + 1 ≥ 3` that metric satisfies
  `NullConvergence` (`StaticRicci.static_null_pos`), so `capstone_static` holds with no hypothesis
  left: a metric in `TimeSplit` that is not of the form `e^{2φ} η` in the chart.

The matter in the capstones is `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`, defined from `R̂`, so the field
equation holds by construction there; what the capstones show is that the registration hypotheses
are inhabited together with it.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Matrix Unification.Geometry Unification.Geometry.FrameRegion
open Unification.Geometry.FrameGramSchmidt

noncomputable section

variable {d : ℕ}

/-- **NAMED HYPOTHESIS** (strict null convergence, on the metric). `Ric(x)(v, v) > 0` for every
nonzero `v` with `g(x)(v, v) = 0`, at every point. -/
def NullConvergence (m : Metric d) : Prop :=
  ∀ x v, v ≠ 0 → metricForm m x v v = 0 → 0 < v ⬝ᵥ (atPoint x (ricci m) *ᵥ v)

/-- **THEOREM**. For any orthonormal frame field, strict null convergence in the frame is strict
null convergence of the metric. -/
theorem strictNullConvergence_iff [NeZero d] {m : Metric d} (F : FrameField m) :
    StrictNullConvergence F ↔ NullConvergence m := by
  have hq : ∀ x k, k ⬝ᵥ (Rhat F x *ᵥ k) =
      ((F.at x).E *ᵥ k) ⬝ᵥ (atPoint x (ricci m) *ᵥ ((F.at x).E *ᵥ k)) := fun x k => by
    rw [← at_ricci, PointFrame.ricci, quad_frame]
  constructor
  · intro h x v hv hn
    obtain ⟨k, rfl⟩ : ∃ k, (F.at x).E *ᵥ k = v :=
      ⟨atPoint x F.co *ᵥ v, by
        change atPoint x F.E *ᵥ (atPoint x F.co *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, at_E_co, Matrix.one_mulVec]⟩
    have hk : IsNull k := ⟨by rw [← (F.at x).metricForm_frame]; exact hn,
      fun h0 => hv (by rw [h0, Matrix.mulVec_zero])⟩
    rw [← hq]; exact h x k hk
  · intro h x k hk
    rw [hq]
    exact h x _ ((F.at x).mulVec_ne_zero hk.2) (by rw [(F.at x).metricForm_frame]; exact hk.1)

/-- **THEOREM** (the capstone for every metric in `TimeSplit`, no frame supplied). For every
metric `m` on `ℝ^{n+1}`, `n + 1 ≥ 3`, with `g₀₀ < 0`, positive definite Schur complement and strict
null convergence: the region of `m` over the frame field `frameField hm`, with the horizon at each point read
from the first-order equilibrium congruences `jetCongruences`, satisfies every hypothesis of
`field_einstein_of_horizonSaturated_mergeFree` with whole emitters, and Einstein's equation holds.
The matter is `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`, defined from `R̂`, so the field equation holds by
construction; what is shown is that all the registration hypotheses are inhabited together with it. -/
theorem capstone_split {n : ℕ} (M : MetricData (n + 1)) {m : Metric (n + 1)} (hm : TimeSplit m)
    (hNC : NullConvergence m) :
    ∃ (H : FieldHorizonField (Vec (n + 1)) (n + 1))
      (L : ∀ x, LostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat (frameField hm) x) ∧
      (∀ x k (hk : IsNull k), (H.horizon x).deltaA k =
        -H.c * ev x (along (jetCongruences ((frameField hm).at x) k hk).k
          (expansion m (jetCongruences ((frameField hm).at x) k hk).k))) ∧
      (∀ x k (hk : IsNull k),
        ev x (expansion m (jetCongruences ((frameField hm).at x) k hk).k) = 0) ∧
      (∀ x, minkowskiTrace (H.R x) = ev x (scalarCurvature m)) ∧
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix (n + 1) +
          Λ • minkowskiMatrix (n + 1) = couplingConstant H.ħ (σ * Real.log 2) • H.T x :=
  capstone_frame M (frameField hm) (fun x => jetCongruences ((frameField hm).at x))
    ((strictNullConvergence_iff (frameField hm)).mpr hNC)

/-- **THEOREM** (the capstone for the `x⁰`-independent metric `−e^{|x|²} (dx⁰)² + |dx|²`). `TimeSplit` is
proved (`static_timeSplit`); strict null convergence is the remaining hypothesis. -/
theorem capstone_static {n : ℕ} (M : MetricData (n + 1))
    (hNC : NullConvergence (staticMetric (n := n))) :
    ∃ (H : FieldHorizonField (Vec (n + 1)) (n + 1))
      (L : ∀ x, LostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat (frameField static_timeSplit) x) ∧
      0 < σ ∧ (∀ x, (L x).Reversible) ∧ (∀ x, (Hc x).HorizonSaturated) ∧
      (∀ x, (Hc x).HorizonMergeFree) ∧ (∀ x, RegistrationBalance (L x) (C x)) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix (n + 1) +
          Λ • minkowskiMatrix (n + 1) = couplingConstant H.ħ (σ * Real.log 2) • H.T x := by
  obtain ⟨H, L, C, Hc, σ, h1, -, -, -, h5, -, h7, h8, h9, h10, h11, h12⟩ :=
    capstone_split M static_timeSplit hNC
  exact ⟨H, L, C, Hc, σ, h1, h5, h7, h8, h9, h10, h11, h12⟩

open Unification.Geometry.ConformalCongruence (coord) in
/-- **THEOREM**. `e^{2x⁰} η` satisfies `NullConvergence` in every `d ≥ 3`. -/
theorem nullConvergence_x0 [NeZero d] (hd : 3 ≤ d) :
    NullConvergence (ConformallyFlat.metric (coord (0 : Fin d))) :=
  (strictNullConvergence_iff _).mp (strictNullConvergence_x0 hd)

/-- **THEOREM**. For `n ≥ 2` the metric `−e^{|x|²} (dx⁰)² + |dx|²` has strict null
convergence. -/
theorem nullConvergence_static {n : ℕ} (hn : 2 ≤ n) : NullConvergence (staticMetric (n := n)) :=
  fun x v hv h0 => StaticRicci.static_null_pos hn x v hv h0

/-- **THEOREM** (`capstone_static` holds). For every `MetricData` on `ℝ^{n+1}` (so `n + 1 ≥ 3`),
the registration conclusions of `capstone_static` hold over the metric `−e^{|x|²} (dx⁰)² + |dx|²`,
which is in `TimeSplit` (`static_timeSplit`) and not of the form `e^{2φ} η` in the chart
(`static_not_conformal`), with no hypothesis left. -/
theorem capstone_static_holds {n : ℕ} (M : MetricData (n + 1)) :
    ∃ (H : FieldHorizonField (Vec (n + 1)) (n + 1))
      (L : ∀ x, LostRegistrars (H.horizon x) Unit) (C : ∀ x, CrossSection (H.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      (∀ x, H.R x = Rhat (frameField static_timeSplit) x) ∧
      0 < σ ∧ (∀ x, (L x).Reversible) ∧ (∀ x, (Hc x).HorizonSaturated) ∧
      (∀ x, (Hc x).HorizonMergeFree) ∧ (∀ x, RegistrationBalance (L x) (C x)) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x,
        H.R x - ((1 / 2 : ℝ) * minkowskiTrace (H.R x)) • minkowskiMatrix (n + 1) +
          Λ • minkowskiMatrix (n + 1) = couplingConstant H.ħ (σ * Real.log 2) • H.T x :=
  capstone_static M (nullConvergence_static (by have := M.three_le; omega))

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.NullConvergence
#print axioms Unification.RegistrationCore.HorizonPencil.strictNullConvergence_iff
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_split
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_static
#print axioms Unification.RegistrationCore.HorizonPencil.nullConvergence_static
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_static_holds
#print axioms Unification.RegistrationCore.HorizonPencil.nullConvergence_x0
