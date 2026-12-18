import Unification.StatAudit.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Product-moment correlation versus independence (linear-fit blind spot)

Zero linear (product-moment) correlation does not imply statistical independence. In
general, whenever a finite real random variable `X` is symmetric about zero, the pair
`(X, X^2)` has zero covariance. On `X` uniform over `{-1, 0, 1}`, the deterministic
parabolic law `Y = X^2` and the independent product law with the same marginals both have
strictly positive marginal variances and zero product-moment correlation, while only the
product law is independent.
-/

noncomputable section
namespace Unification.StatAudit

open Finset

/-! ### General symmetry lemma: symmetric `X` has zero covariance with `X^2` -/

/-- If a finite distribution on `x : A → ℝ` is invariant under a sign-flipping bijection `σ`,
then `E[X] = 0`, `E[X^3] = 0`, and `Cov(X, X^2) = 0`. -/
theorem symmetric_square_cov_zero {A : Type*} [Fintype A]
    (p x : A → ℝ) (σ : A ≃ A)
    (hp : ∀ a, p (σ a) = p a) (hx : ∀ a, x (σ a) = -x a) :
    (∑ a : A, p a * x a = 0) ∧
    (∑ a : A, p a * (x a) ^ 3 = 0) ∧
    (∑ a : A, p a * (x a - ∑ b : A, p b * x b) *
      ((x a) ^ 2 - ∑ b : A, p b * (x b) ^ 2) = 0) := by
  have h1 : ∑ a : A, p a * x a = 0 := by
    have hcomp : ∑ a : A, p a * x a = ∑ a : A, p (σ a) * x (σ a) :=
      (Equiv.sum_comp σ (fun a => p a * x a)).symm
    have hneg : ∑ a : A, p (σ a) * x (σ a) = -(∑ a : A, p a * x a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hp a, hx a]
      ring
    linarith
  have h3 : ∑ a : A, p a * (x a) ^ 3 = 0 := by
    have hcomp : ∑ a : A, p a * (x a) ^ 3 = ∑ a : A, p (σ a) * (x (σ a)) ^ 3 :=
      (Equiv.sum_comp σ (fun a => p a * (x a) ^ 3)).symm
    have hneg : ∑ a : A, p (σ a) * (x (σ a)) ^ 3 = -(∑ a : A, p a * (x a) ^ 3) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hp a, hx a]
      ring
    linarith
  refine ⟨h1, h3, ?_⟩
  rw [h1]
  set μY : ℝ := ∑ b : A, p b * (x b) ^ 2
  have hexpand :
      ∑ a : A, p a * (x a - 0) * ((x a) ^ 2 - μY) =
      (∑ a : A, p a * (x a) ^ 3) - μY * (∑ a : A, p a * x a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexpand, h3, h1]
  ring

/-! ### Bivariate finite discrete laws and product-moment correlation -/

/-- A finite joint probability distribution for two real-valued variables `(X, Y)`. -/
structure BivariateLaw (A B : Type*) [Fintype A] [Fintype B] where
  /-- Real values of the first coordinate. -/
  xVal : A → ℝ
  /-- Real values of the second coordinate. -/
  yVal : B → ℝ
  /-- Joint probability mass function on `A × B`. -/
  pmf : A × B → ℝ
  /-- Every joint probability mass is nonnegative. -/
  nonneg : ∀ p, 0 ≤ pmf p
  /-- Total probability mass equals one. -/
  sum_one : ∑ p : A × B, pmf p = 1

/-- Marginal probability mass of the first coordinate. -/
def margX {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) (a : A) : ℝ :=
  ∑ b : B, L.pmf (a, b)

/-- Marginal probability mass of the second coordinate. -/
def margY {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) (b : B) : ℝ :=
  ∑ a : A, L.pmf (a, b)

/-- Property: the two coordinates are statistically independent. -/
def IsBivariateIndependent {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : Prop :=
  ∀ a b, L.pmf (a, b) = margX L a * margY L b

/-- Mean of `X` under `L`. -/
def meanX {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : ℝ :=
  ∑ p : A × B, L.pmf p * L.xVal p.1

/-- Mean of `Y` under `L`. -/
def meanY {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : ℝ :=
  ∑ p : A × B, L.pmf p * L.yVal p.2

/-- Covariance `Cov(X, Y)` under `L`. -/
def covXY {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : ℝ :=
  ∑ p : A × B, L.pmf p * (L.xVal p.1 - meanX L) * (L.yVal p.2 - meanY L)

/-- Variance `Var(X)` under `L`. -/
def varX {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : ℝ :=
  ∑ p : A × B, L.pmf p * (L.xVal p.1 - meanX L) ^ 2

/-- Variance `Var(Y)` under `L`. -/
def varY {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : ℝ :=
  ∑ p : A × B, L.pmf p * (L.yVal p.2 - meanY L) ^ 2

/-- Product-moment correlation `Cov(X, Y) / sqrt(Var(X) * Var(Y))`. -/
def productMomentCorr {A B : Type*} [Fintype A] [Fintype B] (L : BivariateLaw A B) : ℝ :=
  covXY L / Real.sqrt (varX L * varY L)

/-! ### Explicit finite uniform witness on `{-1, 0, 1}` -/

/-- Support values `{-1, 0, 1}` for `X`. -/
def threePointX : Fin 3 → ℝ :=
  fun i => if i = 0 then -1 else if i = 1 then 0 else 1

/-- Support values `{0, 1}` for `Y`. -/
def twoPointY : Fin 2 → ℝ :=
  fun j => if j = 0 then 0 else 1

/-- Witness A: independent `(X, Y)` with `X` uniform on `{-1, 0, 1}` and `P(Y = 0) = 1/3`,
`P(Y = 1) = 2/3`. -/
def indepBivariateLaw : BivariateLaw (Fin 3) (Fin 2) where
  xVal := threePointX
  yVal := twoPointY
  pmf p := if p.2 = 0 then 1 / 9 else 2 / 9
  nonneg p := by split_ifs <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- Witness B: `X` uniform on `{-1, 0, 1}` and deterministic parabolic relation `Y = X^2`. -/
def parabolicBivariateLaw : BivariateLaw (Fin 3) (Fin 2) where
  xVal := threePointX
  yVal := twoPointY
  pmf p := if (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 ≠ 1 ∧ p.2 = 1) then 1 / 3 else 0
  nonneg p := by split_ifs <;> norm_num
  sum_one := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- Every point in the support of `parabolicBivariateLaw` satisfies `Y = X^2`. -/
theorem parabolic_support_eq_square (p : Fin 3 × Fin 2)
    (hp : 0 < parabolicBivariateLaw.pmf p) :
    parabolicBivariateLaw.yVal p.2 = (parabolicBivariateLaw.xVal p.1) ^ 2 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    first
    | (norm_num [parabolicBivariateLaw] at hp; done)
    | norm_num [parabolicBivariateLaw, threePointX, twoPointY]

theorem indepBivariateLaw_meanX : meanX indepBivariateLaw = 0 := by
  unfold meanX
  rw [Fintype.sum_prod_type]
  norm_num [indepBivariateLaw, threePointX, Fin.sum_univ_three, Fin.sum_univ_two]

theorem indepBivariateLaw_meanY : meanY indepBivariateLaw = 2 / 3 := by
  unfold meanY
  rw [Fintype.sum_prod_type]
  norm_num [indepBivariateLaw, twoPointY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem indepBivariateLaw_varX : varX indepBivariateLaw = 2 / 3 := by
  unfold varX
  rw [indepBivariateLaw_meanX, Fintype.sum_prod_type]
  norm_num [indepBivariateLaw, threePointX, Fin.sum_univ_three, Fin.sum_univ_two]

theorem indepBivariateLaw_varY : varY indepBivariateLaw = 2 / 9 := by
  unfold varY
  rw [indepBivariateLaw_meanY, Fintype.sum_prod_type]
  norm_num [indepBivariateLaw, twoPointY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem indepBivariateLaw_covXY : covXY indepBivariateLaw = 0 := by
  unfold covXY
  rw [indepBivariateLaw_meanX, indepBivariateLaw_meanY, Fintype.sum_prod_type]
  norm_num [indepBivariateLaw, threePointX, twoPointY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem indepBivariateLaw_corr : productMomentCorr indepBivariateLaw = 0 := by
  unfold productMomentCorr
  rw [indepBivariateLaw_covXY, zero_div]

theorem indepBivariateLaw_independent : IsBivariateIndependent indepBivariateLaw := by
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [indepBivariateLaw, margX, margY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem parabolicBivariateLaw_meanX : meanX parabolicBivariateLaw = 0 := by
  unfold meanX
  rw [Fintype.sum_prod_type]
  norm_num [parabolicBivariateLaw, threePointX, Fin.sum_univ_three, Fin.sum_univ_two]

theorem parabolicBivariateLaw_meanY : meanY parabolicBivariateLaw = 2 / 3 := by
  unfold meanY
  rw [Fintype.sum_prod_type]
  norm_num [parabolicBivariateLaw, twoPointY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem parabolicBivariateLaw_varX : varX parabolicBivariateLaw = 2 / 3 := by
  unfold varX
  rw [parabolicBivariateLaw_meanX, Fintype.sum_prod_type]
  norm_num [parabolicBivariateLaw, threePointX, Fin.sum_univ_three, Fin.sum_univ_two]

theorem parabolicBivariateLaw_varY : varY parabolicBivariateLaw = 2 / 9 := by
  unfold varY
  rw [parabolicBivariateLaw_meanY, Fintype.sum_prod_type]
  norm_num [parabolicBivariateLaw, twoPointY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem parabolicBivariateLaw_covXY : covXY parabolicBivariateLaw = 0 := by
  unfold covXY
  rw [parabolicBivariateLaw_meanX, parabolicBivariateLaw_meanY, Fintype.sum_prod_type]
  norm_num [parabolicBivariateLaw, threePointX, twoPointY, Fin.sum_univ_three, Fin.sum_univ_two]

theorem parabolicBivariateLaw_corr : productMomentCorr parabolicBivariateLaw = 0 := by
  unfold productMomentCorr
  rw [parabolicBivariateLaw_covXY, zero_div]

theorem parabolicBivariateLaw_not_independent : ¬ IsBivariateIndependent parabolicBivariateLaw := by
  intro hind
  have h11 := hind 1 1
  norm_num [parabolicBivariateLaw, margX, margY, Fin.sum_univ_three, Fin.sum_univ_two] at h11

/-- Blind spot: product-moment correlation cannot decide whether two real variables are
independent, even when both variables have strictly positive variance and identical marginals. -/
theorem linearFit_blindSpot :
    BlindSpot (productMomentCorr (A := Fin 3) (B := Fin 2)) IsBivariateIndependent :=
  BlindSpot.ofPair
    indepBivariateLaw
    parabolicBivariateLaw
    (by rw [indepBivariateLaw_corr, parabolicBivariateLaw_corr])
    indepBivariateLaw_independent
    parabolicBivariateLaw_not_independent

/-- Corollary: no predicate on product-moment correlation decides statistical independence. -/
theorem linearFit_not_decidable :
    ¬ ∃ g : ℝ → Prop, ∀ L : BivariateLaw (Fin 3) (Fin 2),
      g (productMomentCorr L) ↔ IsBivariateIndependent L :=
  linearFit_blindSpot.not_decidable_by_stat

end Unification.StatAudit
end
