import Mathlib
import Unification.RegistrationHeat.AreaMetric
import Unification.RegistrationHeat.LinkCrofton
import Unification.RegistrationHeat.BlindIsotropy

/-!
# The link count of a Gaussian exchange: a metric with no isotropy assumed

Premise 18: space is exchange that leaves no record, and a horizon measures it as an area.
`LinkCrofton.linkCount` counts the links through a flat parallelogram with bivector `x` as
`N(x) = ∫ |n · x| dμ(n)`; by `AreaMetric.areas_exist_iff` a metric with these areas exists exactly
when `N²` is a positive-definite quadratic form in `x`. This module decides that for a Gaussian
exchange. READING: the exchange runs on `m` independent modes `ξ`, degrees of freedom of the
exchange, and the `3 × m` coupling `A` reads them as the three components of the link direction, `n = A ξ`.
INPUT: the Gaussian law of the modes (`modeLinks A`), or of the link direction (covariance `S`).
NOT SHOWN: that law derived from the dynamics of the modes (a central limit theorem for many
weakly coupled oscillators, or the Gibbs law of a harmonic array).

* `integral_abs_gaussianReal`, `map_dotProduct_pi_gaussianReal` (THEOREMS): `E|X| = √(2v/π)` for
  `X ~ N(0, v)`, and `ξ · y ~ N(0, y · y)` for independent standard modes `ξ`.
* `linkCount_modeLinks`, `modeLinks_quadratic` (THEOREMS): `N(x) = √(2/π) √(xᵀ A Aᵀ x)` for every
  coupling `A`, isotropic or not; so `N²` is the form `(2/π) A Aᵀ`.
* `gaussMetric_posDef`, `gram_gaussMetric` (THEOREMS): for positive-definite `S`,
  `gaussMetric S = √(2/π) adj(S)/√det S` is positive definite with squared areas `(2/π) S`.
* `modeLinks_metric`, `modeLinks_metric_unique`, `modeLinks_metric_iff`, `modeLinks_blind`
  (THEOREMS): a metric whose areas are the link counts exists exactly when `A Aᵀ` is positive
  definite; it is then `gaussMetric (A Aᵀ)` and no other, and the exchange is `DirectionBlind`
  (READING: it records no direction).
* `linkCount_multivariateGaussian`, `gaussLinks_metric` (THEOREMS): a centred Gaussian link
  direction with positive-semidefinite covariance `S` has `N(x) = √(2/π) √(xᵀ S x)`; for
  positive-definite `S` its metric is `gaussMetric S` and no other.
-/

namespace Unification.RegistrationCore.LinkGaussian

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Real
open Unification.RegistrationCore.AreaMetric (gram metric_of_areas_unique gram_eq_adjugate
  adjugate_posDef areas_exist_iff)
open Unification.RegistrationCore.LinkCrofton (linkCount cross_surj)

/-- **THEOREM** (the mean absolute value). `E|X| = √(2v/π)` for `X ~ N(0, v)`. -/
theorem integral_abs_gaussianReal (v : ℝ≥0) : ∫ t, |t| ∂gaussianReal 0 v = √(2 * v / π) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have G := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) two_pos (by norm_num)
    (div_pos one_pos (mul_pos two_pos hv0))
  rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num, show ((1 + 1) / 2 : ℝ) = 1 by norm_num,
    Real.rpow_neg_one, Real.Gamma_one] at G
  simp only [Real.rpow_one, Real.rpow_two] at G
  have e (t : ℝ) : gaussianPDFReal 0 v t • |t| =
      (√(2 * π * v))⁻¹ * (|t| * Real.exp (-(1 / (2 * v)) * |t| ^ 2)) := by
    rw [gaussianPDFReal, smul_eq_mul, sq_abs, sub_zero]; ring_nf
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [e]
  rw [integral_comp_abs (f := fun s => (√(2 * π * v))⁻¹ * (s * Real.exp (-(1 / (2 * v)) * s ^ 2))),
    integral_const_mul, G, inv_div, div_one, show (2 : ℝ) * v / π = (2 * v) ^ 2 / (2 * π * v) by
      rw [div_eq_div_iff Real.pi_pos.ne' (mul_pos (mul_pos two_pos Real.pi_pos) hv0).ne']; ring,
    Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * π * v),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * v)]
  ring

/-- **THEOREM**. For independent standard Gaussian modes `ξ`, `ξ · y ~ N(0, y · y)`. -/
theorem map_dotProduct_pi_gaussianReal {m : ℕ} (y : Fin m → ℝ) :
    (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (fun ξ => ξ ⬝ᵥ y) =
      gaussianReal 0 (y ⬝ᵥ y).toNNReal := by
  have hf : (fun ξ : Fin m → ℝ => ξ ⬝ᵥ y) = ⇑(innerSL ℝ (WithLp.toLp 2 y)) ∘ WithLp.toLp 2 := by
    funext ξ
    rw [Function.comp_apply, innerSL_apply_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [hf, ← Measure.map_map (innerSL ℝ (WithLp.toLp 2 y)).continuous.measurable
      (WithLp.measurable_toLp 2 _), map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]

/-- The law of the link direction `n = A ξ` for independent standard Gaussian modes `ξ`. -/
noncomputable def modeLinks {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ) : Measure (Fin 3 → ℝ) :=
  (Measure.pi fun _ : Fin m => gaussianReal 0 1).map (A *ᵥ ·)

private theorem abs_count {q : ℝ} (hq : 0 ≤ q) :
    ∫ t, |t| ∂gaussianReal 0 q.toNNReal = √(2 / π) * √q := by
  rw [integral_abs_gaussianReal, Real.coe_toNNReal _ hq,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / π), div_mul_eq_mul_div]

private theorem qAA {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ) (x : Fin 3 → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A * Aᵀ) *ᵥ x := by
  rw [← mulVec_mulVec, dotProduct_mulVec x A, ← mulVec_transpose]

/-- **THEOREM** (the Gaussian link count). `N(x) = √(2/π) √(xᵀ A Aᵀ x)`, for every `A`. -/
theorem linkCount_modeLinks {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ) (x : Fin 3 → ℝ) :
    linkCount (modeLinks A) x = √(2 / π) * √(x ⬝ᵥ (A * Aᵀ) *ᵥ x) := by
  have hd : Continuous fun ξ : Fin m → ℝ => ξ ⬝ᵥ (Aᵀ *ᵥ x) := by fun_prop
  have hy : 0 ≤ (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have e (ξ : Fin m → ℝ) : (A *ᵥ ξ) ⬝ᵥ x = ξ ⬝ᵥ (Aᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  unfold linkCount modeLinks
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [← integral_map hd.measurable.aemeasurable continuous_abs.aestronglyMeasurable,
    map_dotProduct_pi_gaussianReal, abs_count hy, qAA]

private theorem psdAA {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ) : (A * Aᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact posSemidef_self_mul_conjTranspose A

private theorem sq_of_count {N : (Fin 3 → ℝ) → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosSemidef) (hN : ∀ x, N x = √(2 / π) * √(x ⬝ᵥ S *ᵥ x)) (x : Fin 3 → ℝ) :
    N x ^ 2 = x ⬝ᵥ ((2 / π) • S) *ᵥ x := by
  rw [hN, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / π),
    Real.sq_sqrt (by simpa using hS.dotProduct_mulVec_nonneg x : 0 ≤ x ⬝ᵥ S *ᵥ x), smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- **THEOREM**. The squared Gaussian count is the quadratic form `(2/π) A Aᵀ` in the bivector. -/
theorem modeLinks_quadratic {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ) (x : Fin 3 → ℝ) :
    linkCount (modeLinks A) x ^ 2 = x ⬝ᵥ ((2 / π) • (A * Aᵀ)) *ᵥ x :=
  sq_of_count (psdAA A) (linkCount_modeLinks A) x

/-- The metric read from a Gaussian exchange with positive-definite covariance `S`:
`√(2/π) adj(S) / √det S` (the zero matrix if `det S ≤ 0`). -/
noncomputable def gaussMetric (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (√(2 / π) / √S.det) • adjugate S

/-- **THEOREM**. For positive-definite `S`, the Gaussian metric is positive definite. -/
theorem gaussMetric_posDef {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (gaussMetric S).PosDef :=
  (adjugate_posDef hS).smul (div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hS.det_pos))

/-- **THEOREM** (its areas). For positive-definite `S`, the squared areas of `gaussMetric S`
are the form `(2/π) S`. -/
theorem gram_gaussMetric {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) (u v : Fin 3 → ℝ) :
    gram (gaussMetric S) u v = (u ⨯₃ v) ⬝ᵥ ((2 / π) • S) *ᵥ (u ⨯₃ v) := by
  have d := hS.det_pos
  have hs : (gaussMetric S).IsSymm := by
    simpa [IsSymm, IsHermitian] using (gaussMetric_posDef hS).1
  rw [gram_eq_adjugate hs, gaussMetric, adjugate_smul, adjugate_adjugate S (by simp), smul_smul,
    Fintype.card_fin, show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl, pow_one,
    div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / π), Real.sq_sqrt d.le,
    div_mul_cancel₀ _ d.ne']

private theorem metric_of_sq {N : (Fin 3 → ℝ) → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.PosDef) (hN : ∀ x, N x ^ 2 = x ⬝ᵥ ((2 / π) • S) *ᵥ x) :
    (∀ u v, gram (gaussMetric S) u v = N (u ⨯₃ v) ^ 2) ∧ ∀ g : Matrix (Fin 3) (Fin 3) ℝ,
      g.PosDef → (∀ u v, gram g u v = N (u ⨯₃ v) ^ 2) → g = gaussMetric S := by
  have h u v : gram (gaussMetric S) u v = N (u ⨯₃ v) ^ 2 := by rw [gram_gaussMetric hS, hN]
  exact ⟨h, fun g hg H => metric_of_areas_unique hg (gaussMetric_posDef hS) fun u v => by
    rw [H, h]⟩

/-- **THEOREM** (the metric of a Gaussian mode exchange). If `A Aᵀ` is positive definite,
`gaussMetric (A Aᵀ)` has the squared link counts as its squared areas. -/
theorem modeLinks_metric {m : ℕ} {A : Matrix (Fin 3) (Fin m) ℝ} (hA : (A * Aᵀ).PosDef)
    (u v : Fin 3 → ℝ) : gram (gaussMetric (A * Aᵀ)) u v = linkCount (modeLinks A) (u ⨯₃ v) ^ 2 :=
  (metric_of_sq hA (modeLinks_quadratic A)).1 u v

/-- **THEOREM** (and no other). Any positive-definite metric with these areas is this one. -/
theorem modeLinks_metric_unique {m : ℕ} {A : Matrix (Fin 3) (Fin m) ℝ} (hA : (A * Aᵀ).PosDef)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.PosDef)
    (H : ∀ u v, gram g u v = linkCount (modeLinks A) (u ⨯₃ v) ^ 2) : g = gaussMetric (A * Aᵀ) :=
  (metric_of_sq hA (modeLinks_quadratic A)).2 g hg H

/-- **THEOREM** (exactly when). A positive-definite metric whose areas are the link counts exists
exactly when `A Aᵀ` is positive definite. -/
theorem modeLinks_metric_iff {m : ℕ} (A : Matrix (Fin 3) (Fin m) ℝ) :
    (∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef ∧
      ∀ u v, gram g u v = linkCount (modeLinks A) (u ⨯₃ v) ^ 2) ↔ (A * Aᵀ).PosDef := by
  refine ⟨fun ⟨g, hg, H⟩ => ?_, fun hA => ⟨_, gaussMetric_posDef hA, modeLinks_metric hA⟩⟩
  obtain ⟨h, hh, hq⟩ := (areas_exist_iff fun u v => linkCount (modeLinks A) (u ⨯₃ v) ^ 2).1
    ⟨g, hg, fun u v => (H u v).symm⟩
  refine PosDef.of_dotProduct_mulVec_pos (psdAA A).1 fun x hx => ?_
  obtain ⟨u, v, rfl⟩ := cross_surj x
  have h1 : linkCount (modeLinks A) (u ⨯₃ v) ^ 2 = (u ⨯₃ v) ⬝ᵥ h *ᵥ (u ⨯₃ v) := hq u v
  rw [modeLinks_quadratic, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  have h2 := hh.dotProduct_mulVec_pos hx
  rw [star_trivial, ← h1] at h2
  rw [star_trivial]; exact pos_of_mul_pos_right h2 (by positivity)

/-- **THEOREM**. If `A Aᵀ` is positive definite, `modeLinks A` is `DirectionBlind`
(READING: the exchange records no direction). -/
theorem modeLinks_blind {m : ℕ} {A : Matrix (Fin 3) (Fin m) ℝ} (hA : (A * Aᵀ).PosDef) :
    BlindIsotropy.DirectionBlind (modeLinks A) :=
  BlindIsotropy.metric_links_blind ⟨_, gaussMetric_posDef hA, modeLinks_metric hA⟩

/-- **THEOREM** (every covariance). For a centred Gaussian link direction `Z` with covariance
`S`, `N(x) = E|Z · x| = √(2/π) √(xᵀ S x)`. -/
theorem linkCount_multivariateGaussian {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef)
    (x : Fin 3 → ℝ) :
    linkCount ((multivariateGaussian 0 S).map WithLp.ofLp) x = √(2 / π) * √(x ⬝ᵥ S *ᵥ x) := by
  have hL (z : EuclideanSpace ℝ (Fin 3)) : WithLp.ofLp z ⬝ᵥ x = innerSL ℝ (WithLp.toLp 2 x) z := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
      star_trivial]
  have hq : 0 ≤ x ⬝ᵥ S *ᵥ x := by simpa using hS.dotProduct_mulVec_nonneg x
  unfold linkCount
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [hL]
  rw [← integral_map (innerSL ℝ (WithLp.toLp 2 x)).continuous.measurable.aemeasurable
      continuous_abs.aestronglyMeasurable, IsGaussian.map_eq_gaussianReal,
    IsGaussian.integral_dual, integral_id_multivariateGaussian, map_zero, coe_innerSL_apply,
    ← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
    WithLp.ofLp_toLp, abs_count hq]

/-- **THEOREM** (the metric of a Gaussian link direction). For positive-definite `S`, the squared
areas of `gaussMetric S` are the squared link counts, and of no other positive-definite metric. -/
theorem gaussLinks_metric {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef) :
    (∀ u v, gram (gaussMetric S) u v =
        linkCount ((multivariateGaussian 0 S).map WithLp.ofLp) (u ⨯₃ v) ^ 2) ∧
      ∀ g : Matrix (Fin 3) (Fin 3) ℝ, g.PosDef →
        (∀ u v, gram g u v = linkCount ((multivariateGaussian 0 S).map WithLp.ofLp) (u ⨯₃ v) ^ 2) →
          g = gaussMetric S :=
  metric_of_sq hS (sq_of_count hS.posSemidef (linkCount_multivariateGaussian hS.posSemidef))

end Unification.RegistrationCore.LinkGaussian

#print axioms Unification.RegistrationCore.LinkGaussian.integral_abs_gaussianReal
#print axioms Unification.RegistrationCore.LinkGaussian.map_dotProduct_pi_gaussianReal
#print axioms Unification.RegistrationCore.LinkGaussian.linkCount_modeLinks
#print axioms Unification.RegistrationCore.LinkGaussian.modeLinks_quadratic
#print axioms Unification.RegistrationCore.LinkGaussian.gaussMetric_posDef
#print axioms Unification.RegistrationCore.LinkGaussian.gram_gaussMetric
#print axioms Unification.RegistrationCore.LinkGaussian.modeLinks_metric
#print axioms Unification.RegistrationCore.LinkGaussian.modeLinks_metric_unique
#print axioms Unification.RegistrationCore.LinkGaussian.modeLinks_metric_iff
#print axioms Unification.RegistrationCore.LinkGaussian.modeLinks_blind
#print axioms Unification.RegistrationCore.LinkGaussian.linkCount_multivariateGaussian
#print axioms Unification.RegistrationCore.LinkGaussian.gaussLinks_metric
