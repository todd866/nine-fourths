import Unification.EntanglementEquilibrium
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The ball's own flow: the conformal image of the wedge's boost (section AX, steps 1–2)

Section AX of `docs/archive/REGISTRATION_HEAT_LOG.md`. Section AJ built the cut of finitely many
patterns that continue through a planar horizon (a Rindler wedge's edge) and proved that the cut's
own flow is the boost. A small ball's cut has its own flow too; this file computes what that flow is
and what weight it puts on the ball's slice.

Points are `(t, x)` with `t : ℝ` and `x` in a finite-dimensional real inner product space `E` of
dimension `n` (the slice; spacetime dimension `d = n + 1`); the Minkowski square is
`q(t, x) = −t² + ‖x‖²` and the Minkowski product `mink (t, x) (s, y) = −t s + ⟪x, y⟫`.

## §1. The weight and its integral (step 2)

* `ballWeight ℓ x = (ℓ² − ‖x‖²)/(2ℓ)`: the time component of the ball's unit flow `ζ̂` on the
  ball's slice (`zetaHat_slice`).
* `integral_ballWeight` (THEOREM): `∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) dx = Ω_{n−1} ℓ^{n+1}/(n(n + 2))`,
  Lebesgue measure on `E`, `Ω_{n−1} = unitSphereArea n` the area of the unit sphere.
* `integral_ballWeight_eq_coef` (THEOREM): on `EuclideanSpace ℝ (Fin (d − 1))`, `d ≥ 2`, the
  integral is `areaDeficitCoefficient d ℓ = Ω_{d−2} ℓ^d/(d² − 1)`. This is why the coefficient of
  Jacobson's modular energy (2016, eq. (21)) is what it is: it is the volume of the ball weighted
  by the ball's own flow.
* `weighted_density_bound` (THEOREM): for a continuous density `e` on the ball with
  `|e x − e 0| ≤ L‖x‖`, `|∫ w e − e(0) ∫ w| ≤ L ℓ ∫ w`.

## §2. The ball's flow is conformal (step 1)

* `zetaHat ℓ (t, x) = ((ℓ² − t² − ‖x‖²)/(2ℓ), −(t/ℓ) x)` (DEFINITION). The
  field `ζ = (π/ℓ)[(ℓ² − t² − r²)∂_t − 2tr ∂_r]` is `2π ζ̂`.
* `hasFDerivAt_zetaHat` (THEOREM): its derivative is `dζ̂ (s, v) = (−(t s + ⟪x, v⟫)/ℓ,
  −(s x + t v)/ℓ)`.
* `zetaHat_conformal_killing` (THEOREM): `mink (dζ̂ v) w + mink v (dζ̂ w) = −(2t/ℓ) mink v w`;
  `trace_dZetaHat` (THEOREM): the divergence is `−(n + 1)t/ℓ`, so the factor is
  `(2/d) ∂·ζ̂` with `d = n + 1`: `ζ̂` is a conformal Killing vector of Minkowski space.
* `zetaHat_edge`, `dZetaHat_edge`, `dZetaHat_edge_sq` (THEOREMS): `ζ̂` vanishes on the ball's edge
  `t = 0, ‖x‖ = ℓ`; there `dζ̂` is the unit boost of the plane spanned by `∂_t` and the normal
  `x/ℓ` (it squares to the identity on that plane) and kills the directions tangent to the edge.
  So `ζ̂` has surface gravity `1` at the edge, the normalisation of AJ's boost angle, and
  `ζ = 2π ζ̂` has surface gravity `2π`.

## §3. The map from the wedge to the ball's diamond (step 1)

* `wedgeMap ℓ e (T, Y) = (T/N, (Y − q C)/N + 2ℓ² C)`, `C = −e/(2ℓ)`, `N = 1 − 2⟪Y, C⟫ + q‖C‖²`
  (DEFINITION; a special conformal transformation followed by a translation; COMPARISON:
  Casini–Huerta–Myers 2011, §2).
* `wedgeMap_edge` (THEOREM): the wedge's edge `T = 0, ⟪Y, e⟫ = 0` goes to the sphere `t = 0,
  ‖x‖ = ℓ`; `wedgeMap_slice` (THEOREM): `ℓ² − ‖x‖² = 2ℓ⟪Y, e⟫/N` on `T = 0`, so the wedge's
  slice `⟪Y, e⟫ > 0` goes into the open ball; `wedgeMap_weight` (THEOREM): in general
  `ℓ² − t² − ‖x‖² = 2ℓ⟪Y, e⟫/N`.
* `wedgeMap_pushforward` (THEOREM): the differential of the map carries the wedge's unit boost
  `ξ(T, Y) = (⟪Y, e⟫, T e)` to `ζ̂`: along the line `X + s ξ(X)` the map's derivative at `s = 0` is
  `ζ̂(wedgeMap X)`, wherever `N(X) ≠ 0`.
* `boost_orbit_integral_curve` (THEOREM): for a point of the wedge, the image of its boost orbit
  `s ↦ wedgeMap (Λ_s X)` is an integral curve of `ζ̂`: the map carries the wedge's flow to the flow
  of `ζ̂`.
* `pullback_mode` (THEOREM): a pattern on the diamond that turns at rate `ν` along the flow of `ζ̂`
  pulls back to a pattern of the wedge that turns at rate `ν` along the boost.
-/

namespace Unification.Geometry.ConformalBall

open MeasureTheory _root_.Metric Set
open Unification.EntanglementEquilibrium (unitSphereArea areaDeficitCoefficient)

noncomputable section

/-! ## §1. The weight and its integral -/

section Weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The ball's weight: the time component `(ℓ² − ‖x‖²)/(2ℓ)` of the ball's unit flow on its slice
`t = 0`. -/
def ballWeight (ℓ : ℝ) (x : E) : ℝ := (ℓ ^ 2 - ‖x‖ ^ 2) / (2 * ℓ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ballWeight_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) {x : E} (hx : x ∈ ball (0 : E) ℓ) :
    0 ≤ ballWeight ℓ x := by
  rw [mem_ball_zero_iff] at hx
  unfold ballWeight
  have : ‖x‖ ^ 2 ≤ ℓ ^ 2 := by
    have := norm_nonneg x
    nlinarith
  apply div_nonneg <;> linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_ballWeight (ℓ : ℝ) : Continuous (ballWeight (E := E) ℓ) := by
  unfold ballWeight; fun_prop

/-- `n · |B₁| = Ω_{n−1}`: the dimension times the volume of the unit ball is the area of the unit
sphere (`unitSphereArea n = 2 π^{n/2}/Γ(n/2)`). -/
theorem finrank_mul_volume_ball [Nontrivial E] :
    (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) =
      unitSphereArea (Module.finrank ℝ E) := by
  set n := Module.finrank ℝ E with hn
  have hn0 : 0 < n := Module.finrank_pos
  rw [Measure.real, InnerProductSpace.volume_ball, ← hn, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  unfold unitSphereArea
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) = (n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hGpos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsq : √Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [hG, hsq]
  field_simp

/-- `∫₀^ℓ y^k (ℓ² − y²) dy = ℓ^{k+3} (1/(k + 1) − 1/(k + 3))`. -/
theorem integral_pow_mul_sub (k : ℕ) (ℓ : ℝ) :
    ∫ y in (0 : ℝ)..ℓ, y ^ k * (ℓ ^ 2 - y ^ 2) =
      ℓ ^ (k + 3) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 3)) := by
  have e : (fun y : ℝ => y ^ k * (ℓ ^ 2 - y ^ 2)) = fun y => ℓ ^ 2 * y ^ k - y ^ (k + 2) := by
    ext y; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  · push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 2 + 1 ≠ 0 := by positivity
    have h3' : (k : ℝ) + 3 ≠ 0 := by positivity
    rw [zero_pow (by omega), zero_pow (by omega)]
    field_simp
    ring
  · exact (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _
  · exact (continuous_pow _).intervalIntegrable _ _

/-- **THEOREM** (the weighted volume of the ball). On a slice of dimension `n ≥ 1`:
`∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) dx = Ω_{n−1} ℓ^{n+1}/(n(n + 2))`. -/
theorem integral_ballWeight [Nontrivial E] {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x in ball (0 : E) ℓ, ballWeight ℓ x =
      unitSphereArea (Module.finrank ℝ E) * ℓ ^ (Module.finrank ℝ E + 1) /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2)) := by
  set n := Module.finrank ℝ E with hn
  have hn0 : 0 < n := Module.finrank_pos
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set g : ℝ → ℝ := fun y => if y < ℓ then (ℓ ^ 2 - y ^ 2) / (2 * ℓ) else 0 with hg
  have h1 : ∫ x in ball (0 : E) ℓ, ballWeight ℓ x = ∫ x : E, g ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; ext x
    by_cases h : ‖x‖ < ℓ <;>
      simp [hg, ballWeight, Set.indicator_of_mem, Set.indicator_of_notMem, h]
  have key := integral_fun_norm_addHaar (volume : Measure E) g
  rw [h1, key, ← hn]
  have h2 : ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) • g y =
      ∫ y in Set.Ioi (0 : ℝ), (Set.Iio ℓ).indicator
        (fun y => (1 / (2 * ℓ)) * (y ^ k * (ℓ ^ 2 - y ^ 2))) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [hg, Set.indicator_apply, Set.mem_Iio, smul_eq_mul, hk, Nat.add_sub_cancel]
    split_ifs <;> ring
  rw [h2, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hℓ.le,
    intervalIntegral.integral_const_mul, integral_pow_mul_sub, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, finrank_mul_volume_ball, ← hn, hk]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- **THEOREM** (the coefficient is the weighted volume). On the slice `ℝ^{d−1}` of a
`d`-dimensional spacetime, `d ≥ 2`: `∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) dx = Ω_{d−2} ℓ^d/(d² − 1)`,
`areaDeficitCoefficient d ℓ`. -/
theorem integral_ballWeight_eq_coef {d : ℕ} (hd : 2 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (d - 1))) ℓ, ballWeight ℓ x =
      areaDeficitCoefficient d ℓ := by
  have : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  rw [integral_ballWeight hℓ, finrank_euclideanSpace, Fintype.card_fin]
  unfold areaDeficitCoefficient
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1]
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hc]
  congr 1
  ring

/-- **THEOREM** (a density close to its centre value). For a continuous `e` with
`|e x − e 0| ≤ L ‖x‖` on the ball (`L ≥ 0`), `|∫ w e − e(0) ∫ w| ≤ L ℓ ∫ w`, `w = ballWeight ℓ`. -/
theorem weighted_density_bound {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL0 : 0 ≤ L) {e : E → ℝ}
    (he : Continuous e)
    (hL : ∀ x ∈ ball (0 : E) ℓ, |e x - e 0| ≤ L * ‖x‖) :
    |(∫ x in ball (0 : E) ℓ, ballWeight ℓ x * e x) -
        e 0 * ∫ x in ball (0 : E) ℓ, ballWeight ℓ x| ≤
      L * ℓ * ∫ x in ball (0 : E) ℓ, ballWeight ℓ x := by
  have hint : ∀ f : E → ℝ, Continuous f → IntegrableOn f (ball (0 : E) ℓ) := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 ℓ)).mono_set
      ball_subset_closedBall
  have hw := continuous_ballWeight (E := E) ℓ
  have e1 : (∫ x in ball (0 : E) ℓ, ballWeight ℓ x * e x) -
      e 0 * ∫ x in ball (0 : E) ℓ, ballWeight ℓ x =
      ∫ x in ball (0 : E) ℓ, ballWeight ℓ x * (e x - e 0) := by
    rw [← integral_const_mul]
    have := integral_sub (μ := volume.restrict (ball (0 : E) ℓ))
      (f := fun x => ballWeight ℓ x * e x) (g := fun x => e 0 * ballWeight ℓ x)
      (hint _ (hw.mul he)) (hint _ (continuous_const.mul hw))
    rw [← this]
    congr 1; ext x; ring
  rw [e1, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on (hint _ (hw.mul (he.sub continuous_const)).abs)
    (hint _ (continuous_const.mul hw)) measurableSet_ball fun x hx => ?_
  have hw0 := ballWeight_nonneg hℓ hx
  have hxl : ‖x‖ ≤ ℓ := (mem_ball_zero_iff.mp hx).le
  rw [abs_mul, abs_of_nonneg hw0]
  calc ballWeight ℓ x * |e x - e 0| ≤ ballWeight ℓ x * (L * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hL x hx) hw0
    _ ≤ ballWeight ℓ x * (L * ℓ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxl hL0) hw0
    _ = L * ℓ * ballWeight ℓ x := by ring

/-- A linear isometry preserves integrals over a centred ball. -/
theorem ball_comp_isometry (Li : E ≃ₗᵢ[ℝ] E) (f : E → ℝ) (r : ℝ) :
    ∫ x in ball (0 : E) r, f (Li x) = ∫ x in ball (0 : E) r, f x := by
  have hpre : Li ⁻¹' (ball 0 r) = ball 0 r := by
    ext x; simp
  have := Li.measurePreserving.setIntegral_preimage_emb Li.toHomeomorph.measurableEmbedding f
    (ball 0 r)
  rw [hpre] at this
  exact this

/-- **THEOREM** (a linear density carries no charge). For every linear `f`,
`∫_{‖x‖<ℓ} w(x) f(x) dx = 0`: the weight is even under `x ↦ −x`. -/
theorem integral_ballWeight_linear (ℓ : ℝ) (f : E →L[ℝ] ℝ) :
    ∫ x in ball (0 : E) ℓ, ballWeight ℓ x * f x = 0 := by
  have h := ball_comp_isometry (LinearIsometryEquiv.neg ℝ (E := E))
    (fun x => ballWeight ℓ x * f x) ℓ
  simp only [LinearIsometryEquiv.coe_neg, map_neg, ballWeight, norm_neg,
    mul_neg] at h
  rw [integral_neg] at h
  simp only [ballWeight]
  linarith

/-- **THEOREM** (the remainder is second order). For a continuous `e` and a linear `f` with
`|e x − e 0 − f x| ≤ M ‖x‖²` on the ball (`M ≥ 0`): `|∫ w e − e(0) ∫ w| ≤ M ℓ² ∫ w`. A density
with a constant gradient (`M = 0`) gives exactly `e(0) ∫ w`. -/
theorem weighted_density_bound2 {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM0 : 0 ≤ M) {e : E → ℝ}
    (he : Continuous e) (f : E →L[ℝ] ℝ)
    (hM : ∀ x ∈ ball (0 : E) ℓ, |e x - e 0 - f x| ≤ M * ‖x‖ ^ 2) :
    |(∫ x in ball (0 : E) ℓ, ballWeight ℓ x * e x) -
        e 0 * ∫ x in ball (0 : E) ℓ, ballWeight ℓ x| ≤
      M * ℓ ^ 2 * ∫ x in ball (0 : E) ℓ, ballWeight ℓ x := by
  have hint : ∀ g : E → ℝ, Continuous g → IntegrableOn g (ball (0 : E) ℓ) := fun g hg =>
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 ℓ)).mono_set
      ball_subset_closedBall
  have hw := continuous_ballWeight (E := E) ℓ
  have hf : Continuous f := f.continuous
  have e1 : (∫ x in ball (0 : E) ℓ, ballWeight ℓ x * e x) -
      e 0 * ∫ x in ball (0 : E) ℓ, ballWeight ℓ x =
      ∫ x in ball (0 : E) ℓ, ballWeight ℓ x * (e x - e 0 - f x) := by
    have hlin := integral_ballWeight_linear ℓ f
    rw [← integral_const_mul]
    have h1 := integral_sub (μ := volume.restrict (ball (0 : E) ℓ))
      (f := fun x => ballWeight ℓ x * e x) (g := fun x => e 0 * ballWeight ℓ x)
      (hint _ (hw.mul he)) (hint _ (continuous_const.mul hw))
    have h2 := integral_sub (μ := volume.restrict (ball (0 : E) ℓ))
      (f := fun x => ballWeight ℓ x * e x - e 0 * ballWeight ℓ x)
      (g := fun x => ballWeight ℓ x * f x)
      (hint _ ((hw.mul he).sub (continuous_const.mul hw))) (hint _ (hw.mul hf))
    rw [← h1, ← sub_zero (∫ x in ball (0 : E) ℓ, (ballWeight ℓ x * e x - e 0 * ballWeight ℓ x)),
      ← hlin, ← h2]
    congr 1; ext x; ring
  rw [e1, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine setIntegral_mono_on (hint _ (hw.mul ((he.sub continuous_const).sub hf)).abs)
    (hint _ (continuous_const.mul hw)) measurableSet_ball fun x hx => ?_
  have hw0 := ballWeight_nonneg hℓ hx
  have hxl : ‖x‖ ≤ ℓ := (mem_ball_zero_iff.mp hx).le
  rw [abs_mul, abs_of_nonneg hw0]
  have hx2 : ‖x‖ ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxl 2
  calc ballWeight ℓ x * |e x - e 0 - f x| ≤ ballWeight ℓ x * (M * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hM x hx) hw0
    _ ≤ ballWeight ℓ x * (M * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 hM0) hw0
    _ = M * ℓ ^ 2 * ballWeight ℓ x := by ring

end Weight

/-! ## §2. The ball's flow is conformal -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski product on `ℝ × E`: `mink (t, x) (s, y) = −t s + ⟪x, y⟫`. -/
def mink (v w : ℝ × E) : ℝ := -(v.1 * w.1) + inner ℝ v.2 w.2

/-- The ball's unit flow `ζ̂ (t, x) = ((ℓ² − t² − ‖x‖²)/(2ℓ), −(t/ℓ) x)`. The task's
`ζ = (π/ℓ)[(ℓ² − t² − r²)∂_t − 2tr ∂_r]` is `2π ζ̂`. -/
def zetaHat (ℓ : ℝ) (X : ℝ × E) : ℝ × E :=
  ((ℓ ^ 2 - X.1 ^ 2 - ‖X.2‖ ^ 2) / (2 * ℓ), (-(X.1 / ℓ)) • X.2)

/-- **THEOREM**. On the ball's slice `t = 0` the flow is `ballWeight ℓ x` times `∂_t`. -/
theorem zetaHat_slice (ℓ : ℝ) (x : E) : zetaHat ℓ (0, x) = (ballWeight ℓ x, 0) := by
  simp [zetaHat, ballWeight]

/-- The derivative of `ζ̂` at `X = (t, x)`: `(s, v) ↦ (−(t s + ⟪x, v⟫)/ℓ, −(s x + t v)/ℓ)`. -/
def dZetaHat (ℓ : ℝ) (X : ℝ × E) : ℝ × E →L[ℝ] ℝ × E :=
  ((-(X.1 / ℓ)) • ContinuousLinearMap.fst ℝ ℝ E -
      (1 / ℓ) • (innerSL ℝ X.2).comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
    ((-(1 / ℓ)) • (ContinuousLinearMap.fst ℝ ℝ E).smulRight X.2 -
      (X.1 / ℓ) • ContinuousLinearMap.snd ℝ ℝ E)

theorem dZetaHat_apply (ℓ : ℝ) (X v : ℝ × E) :
    dZetaHat ℓ X v =
      (-(X.1 * v.1 + inner ℝ X.2 v.2) / ℓ, (-(1 / ℓ)) • (v.1 • X.2 + X.1 • v.2)) := by
  refine Prod.ext ?_ ?_
  · simp [dZetaHat]; ring
  · simp [dZetaHat]; module

/-- **THEOREM**. `dZetaHat ℓ X` is the derivative of `ζ̂` at `X`. -/
theorem hasFDerivAt_zetaHat (ℓ : ℝ) (X : ℝ × E) :
    HasFDerivAt (zetaHat ℓ) (dZetaHat ℓ X) X := by
  have hf : HasFDerivAt (fun X : ℝ × E => X.1) (ContinuousLinearMap.fst ℝ ℝ E) X :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun X : ℝ × E => X.2) (ContinuousLinearMap.snd ℝ ℝ E) X :=
    hasFDerivAt_snd
  have hA0 : HasFDerivAt (fun X : ℝ × E => ℓ ^ 2 - X.1 ^ 2 - ‖X.2‖ ^ 2) _ X :=
    HasFDerivAt.sub (HasFDerivAt.sub (hasFDerivAt_const (ℓ ^ 2) X) (hf.pow 2))
      (HasFDerivAt.norm_sq hs)
  have hA := HasFDerivAt.mul_const hA0 ((2 * ℓ)⁻¹)
  have hB0 : HasFDerivAt (fun X : ℝ × E => -(X.1 * ℓ⁻¹)) _ X := (HasFDerivAt.mul_const hf ℓ⁻¹).neg
  have hB := HasFDerivAt.smul hB0 hs
  have hfun : zetaHat ℓ = fun X : ℝ × E =>
      ((ℓ ^ 2 - X.1 ^ 2 - ‖X.2‖ ^ 2) * (2 * ℓ)⁻¹, (-(X.1 * ℓ⁻¹)) • X.2) := by
    funext X; simp [zetaHat, div_eq_mul_inv]
  rw [hfun]
  refine (hA.prodMk hB).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [dZetaHat_apply]
  refine Prod.ext ?_ ?_
  · simp
    field_simp
    ring
  · simp
    module

/-- **THEOREM** (`ζ̂` is a conformal Killing vector of Minkowski space). For all `v, w`:
`mink (dζ̂ v) w + mink v (dζ̂ w) = −(2t/ℓ) mink v w`. With `trace_dZetaHat` the factor is
`(2/d) ∂·ζ̂`, `d = n + 1`: `L_ζ̂ η = (2/d)(∂·ζ̂) η`. -/
theorem zetaHat_conformal_killing (ℓ : ℝ) (X v w : ℝ × E) :
    mink (dZetaHat ℓ X v) w + mink v (dZetaHat ℓ X w) = -(2 * X.1 / ℓ) * mink v w := by
  simp only [dZetaHat_apply, mink, inner_smul_left, inner_add_left, inner_smul_right,
    inner_add_right, real_inner_comm X.2 v.2, RCLike.conj_to_real]
  ring

/-- The off-diagonal part of `dζ̂`. -/
def offDiag (ℓ : ℝ) (X : ℝ × E) : ℝ × E →ₗ[ℝ] ℝ × E :=
  LinearMap.inl ℝ ℝ E ∘ₗ ((-(1 / ℓ)) • ((innerSL ℝ X.2 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∘ₗ
      LinearMap.snd ℝ ℝ E) +
    LinearMap.inr ℝ ℝ E ∘ₗ ((-(1 / ℓ)) • ((LinearMap.fst ℝ ℝ E).smulRight X.2))

theorem dZetaHat_decomp (ℓ : ℝ) (X : ℝ × E) :
    ((dZetaHat ℓ X : ℝ × E →L[ℝ] ℝ × E) : ℝ × E →ₗ[ℝ] ℝ × E) =
      (-(X.1 / ℓ)) • LinearMap.id + offDiag ℓ X := by
  refine LinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.coe_coe, dZetaHat_apply]
  simp only [offDiag, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.snd_apply,
    LinearMap.smulRight_apply, LinearMap.fst_apply, ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp; ring
  · simp; module

/-- **THEOREM** (the divergence). `∂·ζ̂ = tr dζ̂ = −(n + 1) t/ℓ`, `n = dim E`. -/
theorem trace_dZetaHat [FiniteDimensional ℝ E] (ℓ : ℝ) (X : ℝ × E) :
    LinearMap.trace ℝ (ℝ × E) ((dZetaHat ℓ X : ℝ × E →L[ℝ] ℝ × E) : ℝ × E →ₗ[ℝ] ℝ × E) =
      -(((Module.finrank ℝ E : ℝ) + 1) * X.1 / ℓ) := by
  rw [dZetaHat_decomp, map_add, map_smul, LinearMap.trace_id, Module.finrank_prod,
    Module.finrank_self, offDiag, map_add,
    LinearMap.trace_comp_comm' ((-(1 / ℓ)) • ((innerSL ℝ X.2 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∘ₗ
      LinearMap.snd ℝ ℝ E) (LinearMap.inl ℝ ℝ E),
    LinearMap.trace_comp_comm' ((-(1 / ℓ)) • ((LinearMap.fst ℝ ℝ E).smulRight X.2))
      (LinearMap.inr ℝ ℝ E)]
  have h1 : (((-(1 / ℓ)) • ((innerSL ℝ X.2 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∘ₗ
      LinearMap.snd ℝ ℝ E) ∘ₗ LinearMap.inl ℝ ℝ E) = 0 := by
    refine LinearMap.ext fun r => ?_; simp
  have h2 : ((-(1 / ℓ)) • ((LinearMap.fst ℝ ℝ E).smulRight X.2)) ∘ₗ LinearMap.inr ℝ ℝ E = 0 := by
    refine LinearMap.ext fun r => ?_; simp
  rw [h1, h2, map_zero, map_zero, smul_eq_mul]
  push_cast
  ring

/-- **THEOREM**. The conformal Killing equation with the factor written as `(2/d) ∂·ζ̂`,
`d = n + 1`. -/
theorem zetaHat_conformal_killing_trace [FiniteDimensional ℝ E] (ℓ : ℝ) (X v w : ℝ × E) :
    mink (dZetaHat ℓ X v) w + mink v (dZetaHat ℓ X w) =
      2 / ((Module.finrank ℝ E : ℝ) + 1) *
        LinearMap.trace ℝ (ℝ × E) ((dZetaHat ℓ X : ℝ × E →L[ℝ] ℝ × E) : ℝ × E →ₗ[ℝ] ℝ × E) *
          mink v w := by
  rw [zetaHat_conformal_killing, trace_dZetaHat]
  have : (Module.finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **THEOREM**. `ζ̂` vanishes on the ball's edge `t = 0`, `‖x‖ = ℓ`. -/
theorem zetaHat_edge {ℓ : ℝ} {x : E} (hx : ‖x‖ = ℓ) : zetaHat ℓ (0, x) = 0 := by
  simp [zetaHat, hx]

/-- **THEOREM**. On the edge `dζ̂ (s, v) = (−⟪x/ℓ, v⟫, −s · x/ℓ)`: the generator of the unit boost
of the plane spanned by `∂_t` and the unit normal `x/ℓ`. -/
theorem dZetaHat_edge (ℓ : ℝ) (x : E) (v : ℝ × E) :
    dZetaHat ℓ (0, x) v = (-inner ℝ ((1 / ℓ) • x) v.2, (-v.1) • ((1 / ℓ) • x)) := by
  rw [dZetaHat_apply]
  refine Prod.ext ?_ ?_
  · simp only [inner_smul_left, RCLike.conj_to_real]; ring
  · simp only; module

/-- **THEOREM** (surface gravity `1`). On the edge, `dζ̂ ∘ dζ̂ (s, v) = (s, (⟪x, v⟫/ℓ²) x)`: the
identity on the normal plane (`(s, c x)`) and zero on directions tangent to the edge. So `ζ̂` has
surface gravity `1`, the normalisation of AJ's boost angle, and `ζ = 2π ζ̂` has `2π`. -/
theorem dZetaHat_edge_sq {ℓ : ℝ} (hℓ : ℓ ≠ 0) {x : E} (hx : ‖x‖ = ℓ) (v : ℝ × E) :
    dZetaHat ℓ (0, x) (dZetaHat ℓ (0, x) v) = (v.1, (inner ℝ x v.2 / ℓ ^ 2) • x) := by
  rw [dZetaHat_edge, dZetaHat_edge]
  refine Prod.ext ?_ ?_
  · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hx]
    field_simp
  · simp only [inner_smul_left, RCLike.conj_to_real]
    module

/-- **THEOREM**. On the edge, `dζ̂` kills the directions tangent to the edge. -/
theorem dZetaHat_edge_tangent (ℓ : ℝ) (x : E) {v : E} (hv : inner ℝ x v = 0) :
    dZetaHat ℓ (0, x) (0, v) = 0 := by
  rw [dZetaHat_edge]
  simp [inner_smul_left, hv]

/-- The wedge's unit boost in the direction `e`: `ξ (T, Y) = (⟪Y, e⟫, T e)`. -/
def boostField (e : E) (X : ℝ × E) : ℝ × E := (inner ℝ X.2 e, X.1 • e)

/-- **THEOREM** (the wedge's boost has surface gravity `1` in the same sense). `ξ` is linear and
`ξ ∘ ξ (s, v) = (s, ⟪v, e⟫ e)` for a unit `e`: the identity on the plane of `∂_t` and `e`, zero on
the directions orthogonal to both. -/
theorem boostField_sq {e : E} (he : ‖e‖ = 1) (v : ℝ × E) :
    boostField e (boostField e v) = (v.1, inner ℝ v.2 e • e) := by
  simp [boostField, inner_smul_left, he]

end Flow

/-! ## §3. The map from the wedge to the ball's diamond -/

section Map

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski square `q(T, Y) = −T² + ‖Y‖²`. -/
def msq (X : ℝ × E) : ℝ := -X.1 ^ 2 + ‖X.2‖ ^ 2

/-- The map's denominator `N = 1 + ⟪Y, e⟫/ℓ + q/(4ℓ²)`, which is `1 − 2⟪Y, C⟫ + q‖C‖²` for
`C = −e/(2ℓ)` (`denom_eq`). -/
def denom (ℓ : ℝ) (e : E) (X : ℝ × E) : ℝ := 1 + inner ℝ X.2 e / ℓ + msq X / (4 * ℓ ^ 2)

/-- The map from the wedge `⟪Y, e⟫ > |T|` to the causal diamond of the ball of radius `ℓ`:
`(T, Y) ↦ (T/N, N⁻¹ (Y + (q/(2ℓ)) e) − ℓ e)`. With `C = −e/(2ℓ)` it is
`X ↦ (X − q C)/N + 2ℓ² C` (`wedgeMap_eq`): a special conformal transformation followed by a
translation (COMPARISON: Casini–Huerta–Myers 2011, §2). -/
def wedgeMap (ℓ : ℝ) (e : E) (X : ℝ × E) : ℝ × E :=
  (X.1 / denom ℓ e X, (denom ℓ e X)⁻¹ • (X.2 + (msq X / (2 * ℓ)) • e) - ℓ • e)

theorem denom_eq {ℓ : ℝ} (hℓ : ℓ ≠ 0) {e : E} (he : ‖e‖ = 1) (X : ℝ × E) :
    denom ℓ e X = 1 - 2 * inner ℝ X.2 ((-(1 / (2 * ℓ))) • e) +
      msq X * ‖(-(1 / (2 * ℓ))) • e‖ ^ 2 := by
  simp only [denom, inner_smul_right, norm_smul, norm_neg, he, Real.norm_eq_abs, abs_div,
    abs_one, mul_one, div_pow, one_pow, sq_abs]
  field_simp
  ring

set_option linter.unusedTactic false in
theorem wedgeMap_eq {ℓ : ℝ} (hℓ : ℓ ≠ 0) (e : E) (X : ℝ × E) :
    wedgeMap ℓ e X =
      (denom ℓ e X)⁻¹ • (X - msq X • ((0 : ℝ), (-(1 / (2 * ℓ))) • e)) +
        (2 * ℓ ^ 2) • ((0 : ℝ), (-(1 / (2 * ℓ))) • e) := by
  refine Prod.ext ?_ ?_
  · simp [wedgeMap, div_eq_inv_mul]
  · simp only [wedgeMap, Prod.smul_mk, Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
    match_scalars <;> (field_simp; try ring)

theorem inner_self_le_norm_sq {e : E} (he : ‖e‖ = 1) (Y : E) : inner ℝ Y e ^ 2 ≤ ‖Y‖ ^ 2 := by
  have h := abs_real_inner_le_norm Y e
  rw [he, mul_one] at h
  have h0 := abs_nonneg (inner ℝ Y e)
  calc inner ℝ Y e ^ 2 = |inner ℝ Y e| ^ 2 := (sq_abs _).symm
    _ ≤ ‖Y‖ ^ 2 := pow_le_pow_left₀ h0 h 2

/-- `‖a • Y + b • e‖`-type expansion used below: `‖N⁻¹ (Y + g e) − ℓ e‖²`. -/
theorem norm_image_sq {e : E} (he : ‖e‖ = 1) (Y : E) (N g ℓ : ℝ) :
    ‖N⁻¹ • (Y + g • e) - ℓ • e‖ ^ 2 =
      N⁻¹ ^ 2 * (‖Y‖ ^ 2 + 2 * g * inner ℝ Y e + g ^ 2) -
        2 * ℓ * N⁻¹ * (inner ℝ Y e + g) + ℓ ^ 2 := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq Y]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, hee, real_inner_comm e Y]
  ring

/-- `‖Y‖² = 4ℓ²N − 4ℓ² − 4ℓ⟪Y, e⟫ + T²`: the denominator determines `‖Y‖²`. -/
theorem normSq_of_denom {ℓ : ℝ} (hℓ : ℓ ≠ 0) (e : E) (X : ℝ × E) :
    ‖X.2‖ ^ 2 = 4 * ℓ ^ 2 * denom ℓ e X - 4 * ℓ ^ 2 - 4 * ℓ * inner ℝ X.2 e + X.1 ^ 2 := by
  simp only [denom, msq]
  field_simp
  ring

/-- **THEOREM** (the weight through the map). Where `N ≠ 0`:
`ℓ² − t² − ‖x‖² = 2ℓ⟪Y, e⟫/N − 2T²/N²` for `(t, x) = wedgeMap (T, Y)`. -/
theorem wedgeMap_weight {ℓ : ℝ} (hℓ : ℓ ≠ 0) {e : E} (he : ‖e‖ = 1) (X : ℝ × E)
    (hN : denom ℓ e X ≠ 0) :
    ℓ ^ 2 - (wedgeMap ℓ e X).1 ^ 2 - ‖(wedgeMap ℓ e X).2‖ ^ 2 =
      2 * ℓ * inner ℝ X.2 e / denom ℓ e X - 2 * X.1 ^ 2 / denom ℓ e X ^ 2 := by
  simp only [wedgeMap]
  rw [norm_image_sq he, msq, normSq_of_denom hℓ e X]
  generalize denom ℓ e X = N at *
  field_simp
  ring

/-- **THEOREM** (the slice goes to the ball's slice). For `T = 0`, `N > 0`: the image has `t = 0`
and `ℓ² − ‖x‖² = 2ℓ⟪Y, e⟫/N`; so where also `⟪Y, e⟫ > 0` (the wedge's slice) the image lies in
the open ball, `‖x‖ < ℓ`. -/
theorem wedgeMap_slice {ℓ : ℝ} (hℓ : 0 < ℓ) {e : E} (he : ‖e‖ = 1) (Y : E)
    (hN : 0 < denom ℓ e (0, Y)) :
    (wedgeMap ℓ e (0, Y)).1 = 0 ∧
      ℓ ^ 2 - ‖(wedgeMap ℓ e (0, Y)).2‖ ^ 2 = 2 * ℓ * inner ℝ Y e / denom ℓ e (0, Y) ∧
      (0 < inner ℝ Y e → ‖(wedgeMap ℓ e (0, Y)).2‖ < ℓ) := by
  have hw := wedgeMap_weight hℓ.ne' he (0, Y) hN.ne'
  have h1 : (wedgeMap ℓ e (0, Y)).1 = 0 := by simp [wedgeMap]
  rw [h1] at hw
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
    zero_div] at hw
  refine ⟨h1, hw, fun hp => ?_⟩
  have : 0 < ℓ ^ 2 - ‖(wedgeMap ℓ e (0, Y)).2‖ ^ 2 := by rw [hw]; positivity
  have h2 : ‖(wedgeMap ℓ e (0, Y)).2‖ ^ 2 < ℓ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hℓ.le h2

/-- **THEOREM** (the edge goes to the sphere). The wedge's edge `T = 0`, `⟪Y, e⟫ = 0` goes to
`t = 0`, `‖x‖ = ℓ`. -/
theorem wedgeMap_edge {ℓ : ℝ} (hℓ : 0 < ℓ) {e : E} (he : ‖e‖ = 1) {Y : E}
    (hY : inner ℝ Y e = 0) :
    (wedgeMap ℓ e (0, Y)).1 = 0 ∧ ‖(wedgeMap ℓ e (0, Y)).2‖ = ℓ := by
  have hN : 0 < denom ℓ e (0, Y) := by
    simp only [denom, msq, hY]; positivity
  obtain ⟨h1, h2, -⟩ := wedgeMap_slice hℓ he Y hN
  refine ⟨h1, ?_⟩
  rw [hY, mul_zero, zero_div] at h2
  have : ‖(wedgeMap ℓ e (0, Y)).2‖ ^ 2 = ℓ ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) hℓ.le two_ne_zero).mp this

theorem hasDerivAt_quad (α β γ : ℝ) : HasDerivAt (fun s : ℝ => α + s * β + s ^ 2 * γ) β 0 := by
  have h1 : HasDerivAt (fun s : ℝ => α + s * β) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const β).const_add α
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * γ) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const γ
  have h := h1.add h2
  rw [add_zero] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => rfl)

/-- The line through `X` along the boost, in coordinates: `denom` is quadratic in `s`. -/
theorem denom_line {ℓ : ℝ} (hℓ : ℓ ≠ 0) {e : E} (he : ‖e‖ = 1) (X : ℝ × E) (s : ℝ) :
    denom ℓ e (X + s • boostField e X) =
      denom ℓ e X + s * (X.1 / ℓ) + s ^ 2 * ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (4 * ℓ ^ 2)) := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [denom, msq, boostField, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    hee, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he]
  field_simp
  ring

theorem msq_line {e : E} (he : ‖e‖ = 1) (X : ℝ × E) (s : ℝ) :
    msq (X + s • boostField e X) = msq X + s ^ 2 * (X.1 ^ 2 - inner ℝ X.2 e ^ 2) := by
  simp only [msq, boostField, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he]
  ring

set_option linter.unusedTactic false in
/-- **THEOREM** (the map carries the wedge's boost to `ζ̂`). Wherever `N(X) ≠ 0`, the derivative
of the map along the boost `ξ(X)` is `ζ̂` at the image: `d/ds wedgeMap (X + s ξ(X))|₀ =
ζ̂(wedgeMap X)`. -/
theorem wedgeMap_pushforward {ℓ : ℝ} (hℓ : ℓ ≠ 0) {e : E} (he : ‖e‖ = 1) (X : ℝ × E)
    (hN : denom ℓ e X ≠ 0) :
    HasDerivAt (fun s : ℝ => wedgeMap ℓ e (X + s • boostField e X))
      (zetaHat ℓ (wedgeMap ℓ e X)) 0 := by
  -- along the line everything is quadratic in `s`: `T + s p`, `N + s a + s² b`, `g + s T + s² c`
  have hline : (fun s : ℝ => wedgeMap ℓ e (X + s • boostField e X)) = fun s =>
      ((X.1 + s * inner ℝ X.2 e + s ^ 2 * 0) /
          (denom ℓ e X + s * (X.1 / ℓ) + s ^ 2 * ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (4 * ℓ ^ 2))),
        (denom ℓ e X + s * (X.1 / ℓ) + s ^ 2 * ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (4 * ℓ ^ 2)))⁻¹ •
          (X.2 + (msq X / (2 * ℓ) + s * X.1 + s ^ 2 * ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (2 * ℓ))) • e) -
          ℓ • e) := by
    funext s
    have hden := denom_line hℓ he X s
    refine Prod.ext ?_ ?_
    · show (X + s • boostField e X).1 / denom ℓ e (X + s • boostField e X) = _
      rw [hden]
      simp only [boostField, Prod.smul_mk, Prod.fst_add, smul_eq_mul]
      ring_nf
    · show (denom ℓ e (X + s • boostField e X))⁻¹ • ((X + s • boostField e X).2 +
          (msq (X + s • boostField e X) / (2 * ℓ)) • e) - ℓ • e = _
      rw [hden, msq_line he]
      simp only [boostField, Prod.smul_mk, Prod.snd_add]
      congr 2
      match_scalars <;> (field_simp; try ring)
  rw [hline]
  have hD := hasDerivAt_quad (denom ℓ e X) (X.1 / ℓ) ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (4 * ℓ ^ 2))
  have hT' := hasDerivAt_quad X.1 (inner ℝ X.2 e) 0
  have hG := hasDerivAt_quad (msq X / (2 * ℓ)) X.1 ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (2 * ℓ))
  have hD0 : denom ℓ e X + 0 * (X.1 / ℓ) +
      0 ^ 2 * ((X.1 ^ 2 - inner ℝ X.2 e ^ 2) / (4 * ℓ ^ 2)) ≠ 0 := by simpa using hN
  have h1 := hT'.div hD hD0
  have h2 := ((hD.inv hD0).smul ((hG.smul_const e).const_add X.2)).sub_const (ℓ • e)
  convert h1.prodMk h2 using 1
  have hmap : wedgeMap ℓ e X =
      (X.1 / denom ℓ e X, (denom ℓ e X)⁻¹ • (X.2 + (msq X / (2 * ℓ)) • e) - ℓ • e) := rfl
  rw [hmap]
  refine Prod.ext ?_ ?_
  · simp only [zetaHat]
    rw [norm_image_sq he]
    simp only [zero_pow two_ne_zero, zero_mul, add_zero, mul_zero]
    rw [msq, normSq_of_denom hℓ e X]
    generalize denom ℓ e X = N at *
    field_simp
    ring
  · simp only [zetaHat, Pi.inv_apply, zero_pow two_ne_zero, zero_mul, add_zero]
    match_scalars <;> (field_simp; try ring)

/-- The wedge's boost by rapidity `s` in the direction `e`:
`(T, Y) ↦ (T cosh s + p sinh s, Y + (T sinh s + p cosh s − p) e)`, `p = ⟪Y, e⟫`. -/
def boost (e : E) (s : ℝ) (X : ℝ × E) : ℝ × E :=
  (X.1 * Real.cosh s + inner ℝ X.2 e * Real.sinh s,
    X.2 + (X.1 * Real.sinh s + inner ℝ X.2 e * Real.cosh s - inner ℝ X.2 e) • e)

theorem boost_zero (e : E) (X : ℝ × E) : boost e 0 X = X := by
  simp [boost]

theorem inner_boost {e : E} (he : ‖e‖ = 1) (s : ℝ) (X : ℝ × E) :
    inner ℝ (boost e s X).2 e = X.1 * Real.sinh s + inner ℝ X.2 e * Real.cosh s := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [boost, inner_add_left, inner_smul_left, RCLike.conj_to_real, hee]
  ring

/-- **THEOREM**. The boost preserves the Minkowski square. -/
theorem msq_boost {e : E} (he : ‖e‖ = 1) (s : ℝ) (X : ℝ × E) : msq (boost e s X) = msq X := by
  have h := Real.cosh_sq_sub_sinh_sq s
  simp only [msq, boost, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, he]
  linear_combination (inner ℝ X.2 e ^ 2 - X.1 ^ 2) * h

/-- **THEOREM**. `s ↦ boost e s X` is the flow of the boost field `ξ`. -/
theorem hasDerivAt_boost {e : E} (he : ‖e‖ = 1) (X : ℝ × E) (s : ℝ) :
    HasDerivAt (fun s => boost e s X) (boostField e (boost e s X)) s := by
  have h1 : HasDerivAt (fun s => X.1 * Real.cosh s + inner ℝ X.2 e * Real.sinh s)
      (X.1 * Real.sinh s + inner ℝ X.2 e * Real.cosh s) s :=
    ((Real.hasDerivAt_cosh s).const_mul X.1).add ((Real.hasDerivAt_sinh s).const_mul _)
  have h2 : HasDerivAt
      (fun s => X.1 * Real.sinh s + inner ℝ X.2 e * Real.cosh s - inner ℝ X.2 e)
      (X.1 * Real.cosh s + inner ℝ X.2 e * Real.sinh s) s :=
    (((Real.hasDerivAt_sinh s).const_mul X.1).add
      ((Real.hasDerivAt_cosh s).const_mul _)).sub_const _
  have h3 := (h2.smul_const e).const_add X.2
  refine (h1.prodMk h3).congr_deriv ?_
  rw [boostField, inner_boost he]
  rfl

theorem abs_sinh_le_cosh (s : ℝ) : |Real.sinh s| ≤ Real.cosh s := by
  have h := Real.cosh_sq_sub_sinh_sq s
  have hc := Real.cosh_pos s
  apply abs_le_of_sq_le_sq' _ hc.le |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  nlinarith

/-- **THEOREM**. On the wedge `|T| < ⟪Y, e⟫` every boost keeps `N > 0` (for `ℓ > 0`). -/
theorem denom_boost_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {e : E} (he : ‖e‖ = 1) {X : ℝ × E}
    (hX : |X.1| < inner ℝ X.2 e) (s : ℝ) : 0 < denom ℓ e (boost e s X) := by
  have hP : 0 < inner ℝ (boost e s X).2 e := by
    rw [inner_boost he]
    have h1 := abs_sinh_le_cosh s
    have hc := Real.cosh_pos s
    have h2 : |X.1 * Real.sinh s| ≤ |X.1| * Real.cosh s := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 := neg_abs_le (X.1 * Real.sinh s)
    nlinarith
  have hq : 0 < msq (boost e s X) := by
    rw [msq_boost he, msq]
    have := inner_self_le_norm_sq he X.2
    have h0 := abs_nonneg X.1
    have : X.1 ^ 2 < inner ℝ X.2 e ^ 2 := by
      rw [← sq_abs X.1]; exact pow_lt_pow_left₀ hX h0 two_ne_zero
    linarith
  unfold denom
  positivity

theorem differentiableAt_wedgeMap {ℓ : ℝ} (e : E) {Z : ℝ × E} (hN : denom ℓ e Z ≠ 0) :
    DifferentiableAt ℝ (wedgeMap ℓ e) Z := by
  have hs : DifferentiableAt ℝ (fun X : ℝ × E => X.2) Z := differentiableAt_snd
  have hf : DifferentiableAt ℝ (fun X : ℝ × E => X.1) Z := differentiableAt_fst
  have hi : DifferentiableAt ℝ (fun X : ℝ × E => inner ℝ X.2 e) Z :=
    hs.inner ℝ (differentiableAt_const e)
  have hq : DifferentiableAt ℝ (fun X : ℝ × E => msq X) Z := (hf.pow 2).neg.add (hs.norm_sq ℝ)
  have hd : DifferentiableAt ℝ (fun X : ℝ × E => denom ℓ e X) Z :=
    ((differentiableAt_const 1).add (hi.mul_const ℓ⁻¹)).add (hq.mul_const (4 * ℓ ^ 2)⁻¹) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X => by simp [denom, div_eq_mul_inv])
  have hdi : DifferentiableAt ℝ (fun X : ℝ × E => (denom ℓ e X)⁻¹) Z := hd.inv hN
  have h1 : DifferentiableAt ℝ (fun X : ℝ × E => X.1 / denom ℓ e X) Z :=
    (hf.mul hdi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun X => by simp [div_eq_mul_inv])
  have h2 : DifferentiableAt ℝ
      (fun X : ℝ × E => (denom ℓ e X)⁻¹ • (X.2 + (msq X / (2 * ℓ)) • e) - ℓ • e) Z :=
    (hdi.smul (hs.add ((hq.mul_const (2 * ℓ)⁻¹).smul_const e))).sub_const (ℓ • e) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun X => by simp [div_eq_mul_inv])
  exact h1.prodMk h2

/-- **THEOREM** (the map carries the wedge's flow to the flow of `ζ̂`). For a point of the wedge,
`|T| < ⟪Y, e⟫`, the image of its boost orbit, `s ↦ wedgeMap (boost e s X)`, is an integral curve
of `ζ̂`. -/
theorem boost_orbit_integral_curve {ℓ : ℝ} (hℓ : 0 < ℓ) {e : E} (he : ‖e‖ = 1) {X : ℝ × E}
    (hX : |X.1| < inner ℝ X.2 e) (s : ℝ) :
    HasDerivAt (fun s => wedgeMap ℓ e (boost e s X))
      (zetaHat ℓ (wedgeMap ℓ e (boost e s X))) s := by
  set Z := boost e s X with hZ
  have hN := (denom_boost_pos hℓ he hX s).ne'
  have hφ := (differentiableAt_wedgeMap e hN).hasFDerivAt
  have hc := hφ.comp_hasDerivAt s (hasDerivAt_boost he X s)
  have hline : HasDerivAt (fun h : ℝ => Z + h • boostField e Z) (boostField e Z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (boostField e Z)).const_add Z
  have hl := hφ.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp [hZ])
  have hu := hl.unique (wedgeMap_pushforward hℓ.ne' he Z hN)
  rw [← hZ] at hc
  simp only [Function.comp_def] at hc hu
  rw [hu] at hc
  exact hc

/-- **THEOREM** (a pattern of the ball is a pattern of the wedge). Let `f` be a pattern on the
diamond that turns at rate `ν` along the ball's own flow: wherever it is evaluated on the image of
a boost orbit, `df(ζ̂) = −iν f`. Then its pull-back along the map turns at rate `ν` along the
wedge's boost: `f(wedgeMap (boost e s X)) = e^{−iνs} f(wedgeMap X)`. A ball's pattern with
frequency ratio `ν` to the ball's flow is a wedge pattern with boost frequency `ν`. -/
theorem pullback_mode {ℓ : ℝ} (hℓ : 0 < ℓ) {e : E} (he : ‖e‖ = 1) {X : ℝ × E}
    (hX : |X.1| < inner ℝ X.2 e) {f : ℝ × E → ℂ} {f' : ℝ × E → (ℝ × E →L[ℝ] ℂ)} {ν : ℝ}
    (hf : ∀ s, HasFDerivAt f (f' (wedgeMap ℓ e (boost e s X))) (wedgeMap ℓ e (boost e s X)))
    (hν : ∀ s, f' (wedgeMap ℓ e (boost e s X)) (zetaHat ℓ (wedgeMap ℓ e (boost e s X))) =
      -((ν : ℂ) * Complex.I) * f (wedgeMap ℓ e (boost e s X))) (s : ℝ) :
    f (wedgeMap ℓ e (boost e s X)) =
      Complex.exp (-((ν : ℂ) * s * Complex.I)) * f (wedgeMap ℓ e X) := by
  set g : ℝ → ℂ := fun s => f (wedgeMap ℓ e (boost e s X)) with hgdef
  have hg : ∀ s, HasDerivAt g (-((ν : ℂ) * Complex.I) * g s) s := by
    intro s
    have := (hf s).comp_hasDerivAt s (boost_orbit_integral_curve hℓ he hX s)
    rw [hν s] at this
    exact this
  set h : ℝ → ℂ := fun s => Complex.exp ((ν : ℂ) * s * Complex.I) * g s with hhdef
  have hE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((ν : ℂ) * s * Complex.I))
      (Complex.exp ((ν : ℂ) * s * Complex.I) * ((ν : ℂ) * Complex.I)) s := by
    intro s
    have h0 : HasDerivAt (fun s : ℝ => (ν : ℂ) * (s : ℂ) * Complex.I) ((ν : ℂ) * Complex.I) s := by
      have := ((hasDerivAt_id s).ofReal_comp.const_mul (ν : ℂ)).mul_const Complex.I
      simpa using this
    exact h0.cexp
  have hh : ∀ s, HasDerivAt h 0 s := by
    intro s
    have := (hE s).mul (hg s)
    convert this using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt)
    (fun s => (hh s).deriv) s 0
  simp only [hhdef, hgdef, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    boost_zero] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add]
  simp

end Map

end

end Unification.Geometry.ConformalBall

#print axioms Unification.Geometry.ConformalBall.ballWeight_nonneg
#print axioms Unification.Geometry.ConformalBall.continuous_ballWeight
#print axioms Unification.Geometry.ConformalBall.finrank_mul_volume_ball
#print axioms Unification.Geometry.ConformalBall.integral_pow_mul_sub
#print axioms Unification.Geometry.ConformalBall.integral_ballWeight
#print axioms Unification.Geometry.ConformalBall.integral_ballWeight_eq_coef
#print axioms Unification.Geometry.ConformalBall.weighted_density_bound
#print axioms Unification.Geometry.ConformalBall.ball_comp_isometry
#print axioms Unification.Geometry.ConformalBall.integral_ballWeight_linear
#print axioms Unification.Geometry.ConformalBall.weighted_density_bound2
#print axioms Unification.Geometry.ConformalBall.zetaHat_slice
#print axioms Unification.Geometry.ConformalBall.dZetaHat_apply
#print axioms Unification.Geometry.ConformalBall.hasFDerivAt_zetaHat
#print axioms Unification.Geometry.ConformalBall.zetaHat_conformal_killing
#print axioms Unification.Geometry.ConformalBall.dZetaHat_decomp
#print axioms Unification.Geometry.ConformalBall.trace_dZetaHat
#print axioms Unification.Geometry.ConformalBall.zetaHat_conformal_killing_trace
#print axioms Unification.Geometry.ConformalBall.zetaHat_edge
#print axioms Unification.Geometry.ConformalBall.dZetaHat_edge
#print axioms Unification.Geometry.ConformalBall.dZetaHat_edge_sq
#print axioms Unification.Geometry.ConformalBall.dZetaHat_edge_tangent
#print axioms Unification.Geometry.ConformalBall.boostField_sq
#print axioms Unification.Geometry.ConformalBall.denom_eq
#print axioms Unification.Geometry.ConformalBall.wedgeMap_eq
#print axioms Unification.Geometry.ConformalBall.inner_self_le_norm_sq
#print axioms Unification.Geometry.ConformalBall.norm_image_sq
#print axioms Unification.Geometry.ConformalBall.normSq_of_denom
#print axioms Unification.Geometry.ConformalBall.wedgeMap_weight
#print axioms Unification.Geometry.ConformalBall.wedgeMap_slice
#print axioms Unification.Geometry.ConformalBall.wedgeMap_edge
#print axioms Unification.Geometry.ConformalBall.hasDerivAt_quad
#print axioms Unification.Geometry.ConformalBall.denom_line
#print axioms Unification.Geometry.ConformalBall.msq_line
#print axioms Unification.Geometry.ConformalBall.wedgeMap_pushforward
#print axioms Unification.Geometry.ConformalBall.boost_zero
#print axioms Unification.Geometry.ConformalBall.inner_boost
#print axioms Unification.Geometry.ConformalBall.msq_boost
#print axioms Unification.Geometry.ConformalBall.hasDerivAt_boost
#print axioms Unification.Geometry.ConformalBall.abs_sinh_le_cosh
#print axioms Unification.Geometry.ConformalBall.denom_boost_pos
#print axioms Unification.Geometry.ConformalBall.differentiableAt_wedgeMap
#print axioms Unification.Geometry.ConformalBall.boost_orbit_integral_curve
#print axioms Unification.Geometry.ConformalBall.pullback_mode
