/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.Anthro.Price

/-!
# Weighted Two-Predictor Least-Squares Regression

General finite-sample weighted least-squares regression of a response `f : ι → ℝ` on two
predictors `x₁, x₂ : ι → ℝ` with an intercept, over a finite set `s : Finset ι` with weights
`q : ι → ℝ`. Built directly on `wMean`, `wCov`, and `wVar` from `Unification.Anthro.Price`.

## Main results

* `isLeastSquares_iff_normalEquations`: minimizing the weighted sum of squared residuals over
  all coefficient triples `(a, β₁, β₂)` is equivalent to the three normal equations (for
  nonnegative weights).
* `wCov_regression_decomp`: if the residual of `(a, β₁, β₂)` is uncorrelated with `g`, then
  `Cov(f, g) = β₁ Cov(x₁, g) + β₂ Cov(x₂, g)`.
* `wCov_residual_left_eq_zero`, `wCov_residual_right_eq_zero`: the residual of any
  least-squares fit is uncorrelated with each predictor.
* `normalEquations_cramer`, `isLeastSquares_cramer`: when the predictor covariance determinant
  `Var(x₁) · Var(x₂) - Cov(x₁, x₂)²` is nonzero, the Cramer coefficients satisfy the normal
  equations and minimize the weighted squared residuals.
* `wCov_eq_wVar_mul_linear_comb`, `linear_comb_independent_of_fit`: with `regressionSlope`
  `r = Cov(x₂, x₁) / Var(x₁)`, any least-squares fit satisfies
  `Cov(f, x₁) = Var(x₁) · (r · β₂ + β₁)`, and `r · β₂ + β₁` is independent of the choice of fit.
* `isLeastSquares_of_exact`: an exact linear relation on `s` has zero residual and is a
  least-squares fit.
-/

namespace Unification.Anthro.Regression

open Finset Unification.Anthro.Price

noncomputable section

variable {ι : Type*}

/-- Residual of the linear fit `f ≈ a + β₁ x₁ + β₂ x₂`. -/
def residual (f x₁ x₂ : ι → ℝ) (a β₁ β₂ : ℝ) : ι → ℝ :=
  fun i => f i - (a + β₁ * x₁ i + β₂ * x₂ i)

/-- Weighted mean squared residual of `(a, β₁, β₂)`. -/
def sse (s : Finset ι) (q f x₁ x₂ : ι → ℝ) (a β₁ β₂ : ℝ) : ℝ :=
  wMean s q (fun i => residual f x₁ x₂ a β₁ β₂ i ^ 2)

/-- `(a, β₁, β₂)` is a weighted least-squares fit of `f` on `x₁, x₂` (with intercept):
it minimizes `sse` over all coefficient triples. -/
def IsLeastSquares (s : Finset ι) (q f x₁ x₂ : ι → ℝ) (a β₁ β₂ : ℝ) : Prop :=
  ∀ a' β₁' β₂' : ℝ, sse s q f x₁ x₂ a β₁ β₂ ≤ sse s q f x₁ x₂ a' β₁' β₂'

/-- The three normal equations of the two-predictor weighted least-squares fit. -/
def NormalEquations (s : Finset ι) (q f x₁ x₂ : ι → ℝ) (a β₁ β₂ : ℝ) : Prop :=
  wMean s q (residual f x₁ x₂ a β₁ β₂) = 0 ∧
  wMean s q (fun i => residual f x₁ x₂ a β₁ β₂ i * x₁ i) = 0 ∧
  wMean s q (fun i => residual f x₁ x₂ a β₁ β₂ i * x₂ i) = 0

/-- Simple weighted regression slope of `y` on `x`: `Cov(y, x) / Var(x)`. -/
def regressionSlope (s : Finset ι) (q x y : ι → ℝ) : ℝ :=
  wCov s q y x / wVar s q x

lemma wMean_sq_sub (s : Finset ι) (q e d : ι → ℝ) (t : ℝ) :
    wMean s q (fun i => (e i - t * d i) ^ 2) =
      wMean s q (fun i => e i ^ 2) - 2 * t * wMean s q (fun i => e i * d i) +
        t ^ 2 * wMean s q (fun i => d i ^ 2) := by
  unfold wMean
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- If a quadratic `-2 t m + t² v` with `v ≥ 0` is nonnegative for all `t : ℝ`, then `m = 0`. -/
lemma eq_zero_of_quadratic_nonneg {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, 0 ≤ -2 * t * m + t ^ 2 * v) : m = 0 := by
  have ht := h (m / (v + 1))
  have hv1 : 0 < v + 1 := by linarith
  have key : 0 ≤ -(m ^ 2 * (v + 2)) := by
    have e : -2 * (m / (v + 1)) * m + (m / (v + 1)) ^ 2 * v =
        -(m ^ 2 * (v + 2)) / (v + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at ht
    exact (div_nonneg_iff.mp ht).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (by positivity)))
  have : m ^ 2 * (v + 2) ≤ 0 := by linarith
  have hm2 : m ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < m ^ 2 * (v + 2) := mul_pos hc (by linarith)
    linarith
  exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hm2 (sq_nonneg m))

lemma wMean_sq_nonneg {s : Finset ι} {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (d : ι → ℝ) :
    0 ≤ wMean s q (fun i => d i ^ 2) :=
  wMean_nonneg hq0 fun _ _ => sq_nonneg _

/-- Weighted least squares is equivalent to the normal equations for nonnegative weights. -/
theorem isLeastSquares_iff_normalEquations {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (f x₁ x₂ : ι → ℝ) (a β₁ β₂ : ℝ) :
    IsLeastSquares s q f x₁ x₂ a β₁ β₂ ↔ NormalEquations s q f x₁ x₂ a β₁ β₂ := by
  set e := residual f x₁ x₂ a β₁ β₂ with he
  have shift : ∀ (δ₀ δ₁ δ₂ t : ℝ),
      sse s q f x₁ x₂ (a + t * δ₀) (β₁ + t * δ₁) (β₂ + t * δ₂) =
        sse s q f x₁ x₂ a β₁ β₂
          - 2 * t * wMean s q (fun i => e i * (δ₀ + δ₁ * x₁ i + δ₂ * x₂ i))
          + t ^ 2 * wMean s q (fun i => (δ₀ + δ₁ * x₁ i + δ₂ * x₂ i) ^ 2) := by
    intro δ₀ δ₁ δ₂ t
    have : (fun i => residual f x₁ x₂ (a + t * δ₀) (β₁ + t * δ₁) (β₂ + t * δ₂) i ^ 2) =
        (fun i => (e i - t * (δ₀ + δ₁ * x₁ i + δ₂ * x₂ i)) ^ 2) := by
      funext _; simp only [he, residual]; ring
    unfold sse
    rw [this, wMean_sq_sub]
  constructor
  · intro hLS
    have slope : ∀ δ₀ δ₁ δ₂ : ℝ,
        wMean s q (fun i => e i * (δ₀ + δ₁ * x₁ i + δ₂ * x₂ i)) = 0 := by
      intro δ₀ δ₁ δ₂
      refine eq_zero_of_quadratic_nonneg
        (wMean_sq_nonneg hq0 (fun i => δ₀ + δ₁ * x₁ i + δ₂ * x₂ i)) fun t => ?_
      have := hLS (a + t * δ₀) (β₁ + t * δ₁) (β₂ + t * δ₂)
      rw [shift] at this
      linarith
    refine ⟨?_, ?_, ?_⟩
    · simpa using slope 1 0 0
    · simpa using slope 0 1 0
    · simpa using slope 0 0 1
  · rintro ⟨h0, h1, h2⟩ a' β₁' β₂'
    rw [← he] at h0 h1 h2
    have hlin : wMean s q (fun i => e i * ((a' - a) + (β₁' - β₁) * x₁ i + (β₂' - β₂) * x₂ i))
        = 0 := by
      have : (fun i => e i * ((a' - a) + (β₁' - β₁) * x₁ i + (β₂' - β₂) * x₂ i)) =
          (fun i => (a' - a) * e i + ((β₁' - β₁) * (e i * x₁ i) + (β₂' - β₂) * (e i * x₂ i))) := by
        funext i; ring
      rw [this, wMean_add, wMean_add, wMean_const_mul, wMean_const_mul, wMean_const_mul,
        h0, h1, h2]
      ring
    have := shift (a' - a) (β₁' - β₁) (β₂' - β₂) 1
    simp only [one_mul, add_sub_cancel] at this
    rw [this, hlin, one_pow, one_mul]
    linarith [wMean_sq_nonneg hq0 (fun i => (a' - a) + (β₁' - β₁) * x₁ i + (β₂' - β₂) * x₂ i)]

/-- Covariance of the residual with any function `g`, expanded linearly. -/
theorem wCov_residual {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f x₁ x₂ g : ι → ℝ) (a β₁ β₂ : ℝ) :
    wCov s q (residual f x₁ x₂ a β₁ β₂) g =
      wCov s q f g - β₁ * wCov s q x₁ g - β₂ * wCov s q x₂ g := by
  unfold residual
  rw [wCov_sub_left hq f (fun i => a + β₁ * x₁ i + β₂ * x₂ i) g,
    wCov_add_left hq (fun i => a + β₁ * x₁ i) (fun i => β₂ * x₂ i) g,
    wCov_add_left hq (fun _ => a) (fun i => β₁ * x₁ i) g,
    wCov_const_left hq, wCov_const_mul_left hq, wCov_const_mul_left hq]
  ring

/-- Regression decomposition of a covariance: if the residual of `(a, β₁, β₂)` is uncorrelated
with `g`, then `Cov(f, g) = β₁ Cov(x₁, g) + β₂ Cov(x₂, g)`. -/
theorem wCov_regression_decomp {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {f x₁ x₂ g : ι → ℝ} {a β₁ β₂ : ℝ}
    (hres : wCov s q (residual f x₁ x₂ a β₁ β₂) g = 0) :
    wCov s q f g = β₁ * wCov s q x₁ g + β₂ * wCov s q x₂ g := by
  rw [wCov_residual hq] at hres
  linarith

/-- The residual of a least-squares fit is uncorrelated with the first predictor `x₁`. -/
theorem wCov_residual_left_eq_zero {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) {f x₁ x₂ : ι → ℝ} {a β₁ β₂ : ℝ}
    (hLS : IsLeastSquares s q f x₁ x₂ a β₁ β₂) :
    wCov s q (residual f x₁ x₂ a β₁ β₂) x₁ = 0 := by
  obtain ⟨h0, h1, -⟩ := (isLeastSquares_iff_normalEquations hq0 f x₁ x₂ a β₁ β₂).mp hLS
  rw [wCov_eq_mean_mul_sub hq, h0, h1]
  ring

/-- The residual of a least-squares fit is uncorrelated with the second predictor `x₂`. -/
theorem wCov_residual_right_eq_zero {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) {f x₁ x₂ : ι → ℝ} {a β₁ β₂ : ℝ}
    (hLS : IsLeastSquares s q f x₁ x₂ a β₁ β₂) :
    wCov s q (residual f x₁ x₂ a β₁ β₂) x₂ = 0 := by
  obtain ⟨h0, -, h2⟩ := (isLeastSquares_iff_normalEquations hq0 f x₁ x₂ a β₁ β₂).mp hLS
  rw [wCov_eq_mean_mul_sub hq, h0, h2]
  ring

/-- Cramer's rule solution of the normal equations when the predictors are not collinear
(`Var(x₁) · Var(x₂) - Cov(x₁, x₂)² ≠ 0`). -/
theorem normalEquations_cramer {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (f x₁ x₂ : ι → ℝ)
    (hD : wVar s q x₁ * wVar s q x₂ - wCov s q x₁ x₂ ^ 2 ≠ 0) :
    let D := wVar s q x₁ * wVar s q x₂ - wCov s q x₁ x₂ ^ 2
    let β₁ := (wCov s q f x₁ * wVar s q x₂ - wCov s q f x₂ * wCov s q x₁ x₂) / D
    let β₂ := (wCov s q f x₂ * wVar s q x₁ - wCov s q f x₁ * wCov s q x₁ x₂) / D
    let a := wMean s q f - β₁ * wMean s q x₁ - β₂ * wMean s q x₂
    NormalEquations s q f x₁ x₂ a β₁ β₂ := by
  intro D β₁ β₂ a
  have hmean : wMean s q (residual f x₁ x₂ a β₁ β₂) = 0 := by
    unfold residual
    rw [wMean_sub, wMean_add, wMean_add, wMean_const hq, wMean_const_mul, wMean_const_mul]
    simp only [a]
    ring
  have h1 : β₁ * D = wCov s q f x₁ * wVar s q x₂ - wCov s q f x₂ * wCov s q x₁ x₂ :=
    div_mul_cancel₀ _ hD
  have h2 : β₂ * D = wCov s q f x₂ * wVar s q x₁ - wCov s q f x₁ * wCov s q x₁ x₂ :=
    div_mul_cancel₀ _ hD
  have hDdef : D = wVar s q x₁ * wVar s q x₂ - wCov s q x₁ x₂ ^ 2 := rfl
  have hD' : D ≠ 0 := hD
  clear_value a β₁ β₂ D
  unfold wVar at h1 h2 hDdef
  have hcx : wCov s q (residual f x₁ x₂ a β₁ β₂) x₁ = 0 := by
    rw [wCov_residual hq, wCov_comm s q x₂ x₁]
    apply mul_right_cancel₀ hD'
    rw [zero_mul]
    linear_combination (-(wCov s q x₁ x₁)) * h1 + (-(wCov s q x₁ x₂)) * h2
      + wCov s q f x₁ * hDdef
  have hcy : wCov s q (residual f x₁ x₂ a β₁ β₂) x₂ = 0 := by
    rw [wCov_residual hq]
    apply mul_right_cancel₀ hD'
    rw [zero_mul]
    linear_combination (-(wCov s q x₁ x₂)) * h1 + (-(wCov s q x₂ x₂)) * h2
      + wCov s q f x₂ * hDdef
  refine ⟨hmean, ?_, ?_⟩
  · have := wCov_eq_mean_mul_sub hq (residual f x₁ x₂ a β₁ β₂) x₁
    rw [hcx, hmean] at this
    linarith
  · have := wCov_eq_mean_mul_sub hq (residual f x₁ x₂ a β₁ β₂) x₂
    rw [hcy, hmean] at this
    linarith

/-- Existence of a weighted least-squares fit whenever the predictors are not collinear. -/
theorem isLeastSquares_cramer {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (f x₁ x₂ : ι → ℝ)
    (hD : wVar s q x₁ * wVar s q x₂ - wCov s q x₁ x₂ ^ 2 ≠ 0) :
    ∃ a β₁ β₂ : ℝ, IsLeastSquares s q f x₁ x₂ a β₁ β₂ :=
  ⟨_, _, _, (isLeastSquares_iff_normalEquations hq0 f x₁ x₂ _ _ _).mpr
    (normalEquations_cramer hq f x₁ x₂ hD)⟩

/-- For any least-squares fit of `f` on `x₁, x₂` with `Var(x₁) ≠ 0`,
`Cov(f, x₁) = Var(x₁) · (regressionSlope s q x₁ x₂ · β₂ + β₁)`. -/
theorem wCov_eq_wVar_mul_linear_comb {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {f x₁ x₂ : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q f x₁ x₂ a β₁ β₂)
    (hvar : wVar s q x₁ ≠ 0) :
    wCov s q f x₁ = wVar s q x₁ * (regressionSlope s q x₁ x₂ * β₂ + β₁) := by
  rw [wCov_regression_decomp hq (wCov_residual_left_eq_zero hq hq0 hLS)]
  unfold regressionSlope
  unfold wVar at hvar ⊢
  field_simp
  ring

/-- The effective slope `regressionSlope s q x₁ x₂ · β₂ + β₁` is invariant across all
least-squares fits of `f` on `x₁, x₂`. -/
theorem linear_comb_independent_of_fit {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {f x₁ x₂ : ι → ℝ} {a β₁ β₂ a' β₁' β₂' : ℝ}
    (hLS : IsLeastSquares s q f x₁ x₂ a β₁ β₂)
    (hLS' : IsLeastSquares s q f x₁ x₂ a' β₁' β₂')
    (hvar : wVar s q x₁ ≠ 0) :
    regressionSlope s q x₁ x₂ * β₂ + β₁ = regressionSlope s q x₁ x₂ * β₂' + β₁' := by
  have e1 := wCov_eq_wVar_mul_linear_comb hq hq0 hLS hvar
  have e2 := wCov_eq_wVar_mul_linear_comb hq hq0 hLS' hvar
  exact mul_left_cancel₀ hvar (e1.symm.trans e2)

/-- An exact linear relation `f i = a + β₁ x₁ i + β₂ x₂ i` on `s` has zero residual and is
a weighted least-squares fit (for nonnegative weights). -/
theorem isLeastSquares_of_exact {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) {f x₁ x₂ : ι → ℝ} {a β₁ β₂ : ℝ}
    (hexact : ∀ i ∈ s, f i = a + β₁ * x₁ i + β₂ * x₂ i) :
    IsLeastSquares s q f x₁ x₂ a β₁ β₂ := by
  intro a' β₁' β₂'
  have h0 : sse s q f x₁ x₂ a β₁ β₂ = 0 := by
    unfold sse residual wMean
    refine sum_eq_zero fun i hi => ?_
    simp only
    rw [hexact i hi]
    ring
  rw [h0]
  exact wMean_sq_nonneg hq0 _

end

end Unification.Anthro.Regression

#print axioms Unification.Anthro.Regression.isLeastSquares_iff_normalEquations
#print axioms Unification.Anthro.Regression.wCov_residual
#print axioms Unification.Anthro.Regression.wCov_regression_decomp
#print axioms Unification.Anthro.Regression.wCov_residual_left_eq_zero
#print axioms Unification.Anthro.Regression.wCov_residual_right_eq_zero
#print axioms Unification.Anthro.Regression.normalEquations_cramer
#print axioms Unification.Anthro.Regression.isLeastSquares_cramer
#print axioms Unification.Anthro.Regression.wCov_eq_wVar_mul_linear_comb
#print axioms Unification.Anthro.Regression.linear_comb_independent_of_fit
#print axioms Unification.Anthro.Regression.isLeastSquares_of_exact
