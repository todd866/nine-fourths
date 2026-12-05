import Unification.ComplexityEngine
import Unification.WriteResetCycle
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities

/-!
# The complexity engine on a Gaussian system

`Unification.ComplexityEngine` and `Unification.WriteResetCycle` state the laws of one
EXPAND, WRITE, RESET cycle on the binary cube. This module puts the same laws on a continuous
system: a finite-dimensional Gaussian vector with coordinates indexed by a finite type `ι` and
covariance matrix `Cov : Matrix ι ι ℝ`. No random variable appears in the file. The objects are
covariance matrices, and the quantities are closed forms in their determinants.

## Gaussian closed forms

The two quantities are defined by their classical closed forms:

* `gaussH Cov = (1/2) log ((2 π e) ^ |ι| · det Cov)`, the differential entropy of a Gaussian
  vector with covariance `Cov`;
* `gaussI A Cov ν = (1/2) log det (1 + ν⁻¹ • (A Cov Aᵀ))`, the information that the noisy linear
  record `Y = A X + ε` carries about the state, for a state `X` with covariance `Cov` and a noise
  `ε` independent of `X` with covariance `ν • 1`.

Cover and Thomas, *Elements of Information Theory*, give these formulas for the entropy of a
multivariate Gaussian and the mutual information of a Gaussian channel with additive white
noise. The closed-form results below establish algebraic identities and inequalities for the
determinant expressions.

## Laws

1. `gaussian_expansion`: adding `|κ|` independent unit-variance coordinates (covariance
   `fromBlocks Cov 0 0 1`, block diagonal, so uncorrelated with the old ones, which for jointly
   Gaussian coordinates is independence) raises the entropy by exactly `(|κ| / 2) log (2 π e)`,
   leaves the information of every linear record that does not read the new coordinates exactly
   unchanged, and so raises the unread entropy `h - I` by the same amount. This is
   `ComplexityEngine.expansion_preserves_record_info` with `log 2` replaced by
   `(1/2) log (2 π e)`.
2. `gaussian_capacity`: a record of `|ρ|` orthonormal linear functionals of an isotropic state of
   variance `s²`, read with noise variance `ν`, carries exactly `(|ρ| / 2) log (1 + s² / ν)`, so
   its share of what a record of every coordinate carries is exactly `|ρ| / |ι|`: the rank
   `|ρ| / |ι|` law, attained.
3. `gaussian_capacity_le`: the bound that makes the attained value a law. Among records of rank
   `r` whose total squared gain is `r` (`tr (A Aᵀ) = r`), none carries more than
   `(r / 2) log (1 + s² / ν)`. Orthonormal records (`A Aᵀ = 1`) attain the bound.
4. `gaussian_reset_cost`: the reset of the record without access to the state pays at least
   `k_B T` times the entropy drop of the record's QUANTISED distribution, exactly as
   `WriteResetCycle.reset_costs`. The quantised information `I` is only a lower bound on that
   drop. `gaussian_reset_resolution_floor` adds the size of the gap: the floor is at least
   `k_B T · r · log (√(2 π ν) / δ)` for a record read at resolution `δ`, on one hypothesis (a
   density bound) that this file does not prove.

## Gain normalization and reset cost

* Information depends on the gains at a fixed rank. Doubling an orthonormal record matrix
  replaces `s²` by `4 s²` at the same rank (`gaussI_double_strict`). Unit-gain records attain
  the maximum among rank-`r` records with total squared gain `r` (`gaussian_capacity_le`).
* The reset theorem uses the entropy drop of the quantised record. For the corresponding
  Gaussian closed forms, `h(record) = I + h(noise)` (`gaussH_record_eq_info_add_noise`).
-/

namespace Unification.GaussianEngine

open Landauer FeedbackBound Collapse ComplexityEngine WriteResetCycle

open scoped BigOperators

/-- Transpose, in the notation of the library. -/
local postfix:1024 "ᵀ" => Matrix.transpose

noncomputable section

section ClosedForm

variable {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]

/-- The Gaussian normalising constant `2 π e` is positive. -/
theorem two_pi_e_pos : 0 < 2 * Real.pi * Real.exp 1 :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.exp_pos 1)

/-- **Differential entropy of a Gaussian vector**, by its closed form: a vector with coordinates
indexed by `ι` and covariance matrix `Cov` has `h = (1/2) log ((2 π e) ^ |ι| det Cov)`. This is a
definition from determinants; see the module header for what that means. -/
def gaussH {ι : Type*} [Fintype ι] [DecidableEq ι] (Cov : Matrix ι ι ℝ) : ℝ :=
  (1 / 2) * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * Cov.det)

/-- **Information of a noisy linear record**, by its closed form: for a state with covariance
`Cov`, a record `Y = A X + ε` with noise of variance `ν` in each of its `ρ` coordinates carries
`I (X ; Y) = (1/2) log det (1 + ν⁻¹ • (A Cov Aᵀ))`. This is a definition from determinants; see
the module header for what that means. -/
def gaussI {ρ ι : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (A : Matrix ρ ι ℝ)
    (Cov : Matrix ι ι ℝ) (ν : ℝ) : ℝ :=
  (1 / 2) * Real.log (Matrix.det (1 + ν⁻¹ • (A * Cov * Aᵀ)))

/-- Entropy is additive over independent blocks. -/
theorem gaussH_fromBlocks [DecidableEq ι] [DecidableEq κ] {Cov : Matrix ι ι ℝ}
    {D : Matrix κ κ ℝ} (hCov : 0 < Cov.det) (hD : 0 < D.det) :
    gaussH (Matrix.fromBlocks Cov 0 0 D) = gaussH Cov + gaussH D := by
  unfold gaussH
  rw [Matrix.det_fromBlocks_zero₂₁, Fintype.card_sum,
    Real.log_mul (pow_ne_zero _ two_pi_e_pos.ne') (mul_ne_zero hCov.ne' hD.ne'),
    Real.log_mul hCov.ne' hD.ne',
    Real.log_mul (pow_ne_zero _ two_pi_e_pos.ne') hCov.ne',
    Real.log_mul (pow_ne_zero _ two_pi_e_pos.ne') hD.ne']
  simp only [Real.log_pow]
  push_cast
  ring

/-- Entropy of `|κ|` independent unit-variance coordinates. -/
theorem gaussH_one [DecidableEq κ] :
    gaussH (1 : Matrix κ κ ℝ) =
      ((Fintype.card κ : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) := by
  unfold gaussH
  rw [Matrix.det_one, mul_one, Real.log_pow]
  ring

/-! ### Expansion -/

/-- The record matrix `A`, read on the expanded state: the new coordinates `κ` are not read. -/
def extendByZero (A : Matrix ρ ι ℝ) : Matrix ρ (ι ⊕ κ) ℝ :=
  Matrix.of fun i j => Sum.elim (A i) 0 j

omit [Fintype ρ] in
/-- Reading the expanded state through `A` is reading the old coordinates. -/
theorem extendByZero_mul_fromBlocks (A : Matrix ρ ι ℝ) (Cov : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) :
    extendByZero A * Matrix.fromBlocks Cov 0 0 D = extendByZero (A * Cov) := by
  ext i j
  cases j with
  | inl j' =>
      simp only [Matrix.mul_apply, extendByZero, Matrix.of_apply, Sum.elim_inl]
      rw [Fintype.sum_sum_type]
      simp [Matrix.fromBlocks]
  | inr j' =>
      simp only [Matrix.mul_apply, extendByZero, Matrix.of_apply, Sum.elim_inr]
      rw [Fintype.sum_sum_type]
      simp [Matrix.fromBlocks]

set_option linter.unusedSectionVars false in
theorem extendByZero_mul_transpose (B A : Matrix ρ ι ℝ) :
    extendByZero B * (extendByZero (κ := κ) A)ᵀ = B * Aᵀ := by
  ext i j
  simp only [Matrix.mul_apply, extendByZero, Matrix.of_apply, Matrix.transpose_apply]
  rw [Fintype.sum_sum_type]
  simp

/-- The covariance of the record is unchanged by an expansion the record does not read. -/
theorem covariance_record_extendByZero (A : Matrix ρ ι ℝ) (Cov : Matrix ι ι ℝ)
    (D : Matrix κ κ ℝ) :
    extendByZero A * Matrix.fromBlocks Cov 0 0 D * (extendByZero (κ := κ) A)ᵀ = A * Cov * Aᵀ := by
  rw [extendByZero_mul_fromBlocks, extendByZero_mul_transpose]

/-- **Expansion on a Gaussian system.** Let the state have covariance `Cov` (`det Cov > 0`) on the
coordinates `ι`, and add `|κ|` independent unit-variance coordinates: the covariance becomes
`fromBlocks Cov 0 0 1`. Then for every linear record matrix `A` that reads only the original
coordinates, and every noise variance `ν`:

* the entropy rises by exactly `(|κ| / 2) log (2 π e)`;
* the information the record carries about the state is exactly unchanged;
* so the unread entropy `h - I` rises by exactly `(|κ| / 2) log (2 π e)`. -/
theorem gaussian_expansion [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] {Cov : Matrix ι ι ℝ}
    (hCov : 0 < Cov.det) (A : Matrix ρ ι ℝ) (ν : ℝ) :
    gaussH (Matrix.fromBlocks Cov 0 0 (1 : Matrix κ κ ℝ)) =
        gaussH Cov + ((Fintype.card κ : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) ∧
      gaussI (extendByZero (κ := κ) A) (Matrix.fromBlocks Cov 0 0 (1 : Matrix κ κ ℝ)) ν =
        gaussI A Cov ν ∧
      (gaussH (Matrix.fromBlocks Cov 0 0 (1 : Matrix κ κ ℝ)) -
          gaussI (extendByZero (κ := κ) A) (Matrix.fromBlocks Cov 0 0 (1 : Matrix κ κ ℝ)) ν) =
        gaussH Cov - gaussI A Cov ν +
          ((Fintype.card κ : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) := by
  have hH : gaussH (Matrix.fromBlocks Cov 0 0 (1 : Matrix κ κ ℝ)) =
      gaussH Cov + ((Fintype.card κ : ℝ) / 2) * Real.log (2 * Real.pi * Real.exp 1) := by
    rw [gaussH_fromBlocks hCov (by rw [Matrix.det_one]; exact zero_lt_one), gaussH_one]
  have hI : gaussI (extendByZero (κ := κ) A) (Matrix.fromBlocks Cov 0 0 (1 : Matrix κ κ ℝ)) ν =
      gaussI A Cov ν := by
    unfold gaussI
    rw [covariance_record_extendByZero]
  refine ⟨hH, hI, ?_⟩
  rw [hH, hI]
  ring

/-! ### Capacity of an isotropic state: the attained value -/

/-- **Information of an orthonormal record of an isotropic state.** A state of variance `s²` in
every coordinate, read through `|ρ|` orthonormal linear functionals (`A Aᵀ = 1`) with noise of
variance `ν > 0` in each record coordinate, gives a record carrying exactly
`(|ρ| / 2) log (1 + s² / ν)`. -/
theorem gaussI_isotropic_of_orthonormal [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ)
    (hA : A * Aᵀ = 1) (s ν : ℝ) :
    gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν =
      ((Fintype.card ρ : ℝ) / 2) * Real.log (1 + s ^ 2 / ν) := by
  have hiso : 1 + ν⁻¹ • (A * (s ^ 2 • (1 : Matrix ι ι ℝ)) * Aᵀ) =
      (1 + s ^ 2 / ν) • (1 : Matrix ρ ρ ℝ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hA, add_smul, one_smul, smul_smul]
    congr 1
    ring
  rw [gaussI, hiso, Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow]
  ring

/-- A record of `|ρ|` orthonormal functionals has rank `|ρ|`. -/
theorem rank_of_orthonormal [DecidableEq ρ] (A : Matrix ρ ι ℝ) (hA : A * Aᵀ = 1) :
    A.rank = Fintype.card ρ :=
  calc A.rank = (A * Aᵀ).rank := (Matrix.rank_self_mul_transpose A).symm
    _ = (1 : Matrix ρ ρ ℝ).rank := by rw [hA]
    _ = Fintype.card ρ := Matrix.rank_one

/-- The share of a record of `r` orthonormal functionals in what a record of `n` orthonormal
functionals carries, when both see the same `L`: the fraction `r / n` exactly. -/
theorem share_half_log_cancel {r n L : ℝ} (hn : n ≠ 0) (hL : L ≠ 0) :
    (r / 2 * L) / (n / 2 * L) = r / n := by
  field_simp

/-- **Capacity of an isotropic state: the rank law, attained.** Read an isotropic state of
variance `s² ≠ 0` (`|ι| ≠ 0`) through a record of `|ρ|` orthonormal linear functionals, with
noise of variance `ν > 0`. The record has rank `|ρ|` and carries exactly
`(|ρ| / 2) log (1 + s² / ν)`. A record of every coordinate (`A = 1`) carries
`(|ι| / 2) log (1 + s² / ν)`, so the share of what the whole state can tell a record that this
record is told is EXACTLY `|ρ| / |ι|`: the analogue of `ComplexityEngine.carnot_efficiency`, with
equality instead of a bound. -/
theorem gaussian_capacity [DecidableEq ρ] [DecidableEq ι] [Nonempty ι] (A : Matrix ρ ι ℝ)
    (hA : A * Aᵀ = 1) {s ν : ℝ} (hs : s ≠ 0) (hν : 0 < ν) :
    A.rank = Fintype.card ρ ∧
      gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν =
        ((Fintype.card ρ : ℝ) / 2) * Real.log (1 + s ^ 2 / ν) ∧
      gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν /
          gaussI (1 : Matrix ι ι ℝ) (s ^ 2 • (1 : Matrix ι ι ℝ)) ν =
        (Fintype.card ρ : ℝ) / Fintype.card ι := by
  refine ⟨rank_of_orthonormal A hA, gaussI_isotropic_of_orthonormal A hA s ν, ?_⟩
  rw [gaussI_isotropic_of_orthonormal A hA s ν,
    gaussI_isotropic_of_orthonormal 1 (by simp) s ν]
  have hL : 0 < Real.log (1 + s ^ 2 / ν) :=
    Real.log_pos (by linarith [div_pos (sq_pos_of_ne_zero hs) hν])
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact share_half_log_cancel hn hL.ne'

/-! ### Capacity of an isotropic state: the bound -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugating by a matrix with a one-sided inverse leaves the determinant alone. -/
theorem det_mul_left_inv (M N X : Matrix n n ℝ) (hMN : M * N = 1) : (M * X * N).det = X.det := by
  have hd : M.det * N.det = 1 := by rw [← Matrix.det_mul, hMN, Matrix.det_one]
  rw [Matrix.mul_assoc, Matrix.det_mul, Matrix.det_mul, mul_left_comm, hd, mul_one]

/-- Determinant of a diagonalisation: the change of basis has unit determinant. -/
theorem det_conjStarAlgAut {S : Matrix n n ℝ} (hS : S.IsHermitian) (X : Matrix n n ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary X).det = X.det := by
  rw [Unitary.conjStarAlgAut_apply]
  exact det_mul_left_inv _ _ _ (Unitary.coe_mul_star_self hS.eigenvectorUnitary)

/-- For a symmetric matrix `S` with eigenvalues `λ`, `det (1 + t • S) = ∏ (1 + t λ)`: the
spectral theorem for symmetric matrices. -/
theorem det_one_add_smul_of_isHermitian {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℝ) :
    (1 + t • S).det = ∏ i, (1 + t * hS.eigenvalues i) := by
  have hd : (Matrix.diagonal (fun i => (1 + t * hS.eigenvalues i : ℝ))) =
      1 + t • Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hstep : 1 + t • (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues))) =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hS.eigenvectorUnitary
        (1 + t • Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues)) := by
    rw [map_add, map_one, map_smul]
  conv_lhs => rw [hS.spectral_theorem]
  rw [hstep, det_conjStarAlgAut, ← hd, Matrix.det_diagonal]

/-- Only the nonzero eigenvalues of `S` enter `det (1 + t • S)`. -/
theorem det_one_add_smul_prod_nonzero_eigs {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℝ) :
    (1 + t • S).det = ∏ j : {i // hS.eigenvalues i ≠ 0}, (1 + t * hS.eigenvalues j.1) := by
  rw [det_one_add_smul_of_isHermitian hS t]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => hS.eigenvalues i ≠ 0),
      (1 + t * hS.eigenvalues i) = ∏ j : {i // hS.eigenvalues i ≠ 0},
        (1 + t * hS.eigenvalues j.1) :=
    Finset.prod_subtype (F := inferInstance) _ (fun x => by simp) _
  rw [← h1, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [of_not_not h]
    ring

/-- The nonzero eigenvalues of a symmetric `S` already sum to its trace. -/
theorem sum_nonzero_eigs {S : Matrix n n ℝ} (hS : S.IsHermitian) :
    ∑ j : {i // hS.eigenvalues i ≠ 0}, hS.eigenvalues j.1 = S.trace := by
  rw [← Finset.sum_subtype (F := inferInstance)
    (Finset.univ.filter fun i => hS.eigenvalues i ≠ 0)
    (p := fun i => hS.eigenvalues i ≠ 0) (fun x => by simp) hS.eigenvalues]
  rw [Finset.sum_filter, hS.trace_eq_sum_eigenvalues]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : hS.eigenvalues i ≠ 0
  · simp [h, RCLike.ofReal_real_eq_id]
  · rw [of_not_not h]
    simp

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

omit [Fintype ρ] in
/-- `A Aᵀ` is positive semidefinite. -/
theorem posSemidef_self_mul_transpose (A : Matrix ρ ι ℝ) : (A * Aᵀ).PosSemidef := by
  simpa using Matrix.posSemidef_self_mul_conjTranspose A

/-- The eigenvalues of `A Aᵀ`: the squared gains of the record's linear functionals. -/
def gains [DecidableEq ρ] (A : Matrix ρ ι ℝ) : ρ → ℝ :=
  (posSemidef_self_mul_transpose A).isHermitian.eigenvalues

/-- The squared gains are nonnegative. -/
theorem gains_nonneg [DecidableEq ρ] (A : Matrix ρ ι ℝ) (i : ρ) : 0 ≤ gains A i :=
  (posSemidef_self_mul_transpose A).eigenvalues_nonneg i

/-- The number of nonzero gains is the rank of the record matrix. -/
theorem card_nonzero_gains [DecidableEq ρ] (A : Matrix ρ ι ℝ) :
    Fintype.card {i // gains A i ≠ 0} = A.rank :=
  ((posSemidef_self_mul_transpose A).isHermitian.rank_eq_card_non_zero_eigs).symm.trans
    (Matrix.rank_self_mul_transpose A)

/-- **Spectral form of the record.** `det (1 + t • A Aᵀ)` is the product of `1 + t λ` over the
nonzero gains `λ` of `A`: only the `rank A` directions the record actually reads enter. -/
theorem det_one_add_smul_prod_gains [DecidableEq ρ] (A : Matrix ρ ι ℝ) (t : ℝ) :
    (1 + t • (A * Aᵀ)).det = ∏ j : {i // gains A i ≠ 0}, (1 + t * gains A j.1) := by
  unfold gains
  exact det_one_add_smul_prod_nonzero_eigs (posSemidef_self_mul_transpose A).isHermitian t

/-- The sum of the gains is `tr (A Aᵀ)`: the total squared gain of the record. -/
theorem sum_gains [DecidableEq ρ] (A : Matrix ρ ι ℝ) :
    ∑ j : {i // gains A i ≠ 0}, gains A j.1 = (A * Aᵀ).trace := by
  unfold gains
  exact sum_nonzero_eigs (posSemidef_self_mul_transpose A).isHermitian

end Spectral

/-- The determinant of the isotropic record in its spectral form, as used twice below. -/
theorem det_isotropic_prod_gains [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ) (s ν : ℝ) :
    (1 + ν⁻¹ • (A * (s ^ 2 • (1 : Matrix ι ι ℝ)) * Aᵀ)).det =
      ∏ j : {i // gains A i ≠ 0}, (1 + (s ^ 2 / ν) * gains A j.1) := by
  have hiso : 1 + ν⁻¹ • (A * (s ^ 2 • (1 : Matrix ι ι ℝ)) * Aᵀ) =
      1 + (s ^ 2 / ν) • (A * Aᵀ) := by
    have hsc : ν⁻¹ * s ^ 2 = s ^ 2 / ν := by ring
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, hsc]
  rw [hiso, det_one_add_smul_prod_gains]

/-- **Arithmetic–geometric mean, in the form the capacity bound needs.** For `|κ| = r` gains
`g j ≥ 0` that sum to `r`, the information `(1 / 2) log ∏ (1 + t g j)` is at most
`(r / 2) log (1 + t)` for `t ≥ 0`. Gains all equal to `1` attain the bound. Both sides are
`0` when `r = 0` or `t = 0`. -/
theorem amgm_half_log {κ : Type*} [Fintype κ] (g : κ → ℝ) (t : ℝ) (r : ℕ)
    (hcard : Fintype.card κ = r) (hg : ∀ j, 0 ≤ g j) (ht : 0 ≤ t) (hsum : ∑ j, g j = r) :
    (1 / 2) * Real.log (∏ j, (1 + t * g j)) ≤ ((r : ℝ) / 2) * Real.log (1 + t) := by
  classical
  by_cases hr : 0 < r
  · have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hcard' : ((Fintype.card κ : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hcard
    have hT : 0 < ∑ _j : κ, (1 : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, hcard']
      exact hr'
    have hz : ∀ j : κ, 0 ≤ 1 + t * g j := fun j =>
      by nlinarith [mul_nonneg ht (hg j)]
    have hgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset κ)
      (fun _ => (1 : ℝ)) (fun j => 1 + t * g j) (fun _ _ => zero_le_one) hT (fun j _ => hz j)
    have hrhs : ((∑ i ∈ (Finset.univ : Finset κ), (1 : ℝ) * (1 + t * g i)) /
        ∑ i ∈ (Finset.univ : Finset κ), (1 : ℝ)) = 1 + t := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, hsum, Finset.card_univ, hcard', one_mul]
      field_simp
    rw [hrhs] at hgm
    simp only [Real.rpow_one, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, hcard']
      at hgm
    have hG : 0 < ∏ j, (1 + t * g j) := by
      refine lt_of_lt_of_le zero_lt_one (Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x)
        (fun a b ha hb => ?_) ?_ fun j _ => ?_)
      · nlinarith [mul_le_mul ha hb (by linarith) (by linarith)]
      · norm_num
      · nlinarith [mul_nonneg ht (hg j)]
    have hmt : 0 < 1 + t := by linarith
    have hlog : Real.log (∏ j, (1 + t * g j)) ≤ (r : ℝ) * Real.log (1 + t) := by
      have h1 := (Real.log_le_log_iff (Real.rpow_pos_of_pos hG _) hmt).mpr hgm
      rw [Real.log_rpow hG _] at h1
      have h2 : (r : ℝ) * ((r : ℝ)⁻¹ * Real.log (∏ j, (1 + t * g j))) ≤
          (r : ℝ) * Real.log (1 + t) :=
        mul_le_mul_of_nonneg_left h1 hr'.le
      simp only [← mul_assoc, mul_inv_cancel₀ hr'.ne', one_mul] at h2
      exact h2
    calc (1 / 2) * Real.log (∏ j, (1 + t * g j))
        ≤ (1 / 2) * ((r : ℝ) * Real.log (1 + t)) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = ((r : ℝ) / 2) * Real.log (1 + t) := by ring
  · have h0 : r = 0 := by omega
    have hempty : IsEmpty κ := Fintype.card_eq_zero_iff.mp (hcard.trans h0)
    have hprod : (∏ j, (1 + t * g j)) = 1 := by
      rw [@Finset.univ_eq_empty _ inferInstance hempty]
      exact Finset.prod_empty
    rw [hprod, Real.log_one, mul_zero, h0]
    simp

/-- The arithmetic–geometric mean bound for the gains of a record matrix `A`, with total squared
gain `rank A`. -/
theorem half_log_prod_gains_le [DecidableEq ρ] (A : Matrix ρ ι ℝ) (t : ℝ)
    (hE : (A * Aᵀ).trace = A.rank) (ht : 0 ≤ t) :
    (1 / 2) * Real.log (∏ j : {i // gains A i ≠ 0}, (1 + t * gains A j.1)) ≤
      ((A.rank : ℝ) / 2) * Real.log (1 + t) := by
  have hsum : ∑ j : {i // gains A i ≠ 0}, gains A j.1 = A.rank := by
    rw [sum_gains, hE]
  exact amgm_half_log (fun j : {i // gains A i ≠ 0} => gains A j.1) t A.rank
    (card_nonzero_gains A) (fun j : {i // gains A i ≠ 0} => gains_nonneg A j.1) ht hsum

/-- **Capacity of an isotropic state: the bound.** Let `A` be any record matrix of rank `r` whose
total squared gain is `r` (`tr (A Aᵀ) = r`: mean squared gain one over its `r` directions). Read
through `A` with noise variance `ν > 0`, an isotropic state of variance `s²` yields a record
carrying at most `(r / 2) log (1 + s² / ν)`. The bound follows from the arithmetic–geometric
mean inequality on the `r` nonzero gains. Orthonormal records attain it
(`gaussian_capacity_attained`). At fixed rank, doubling an orthonormal record matrix strictly
increases information for nonzero signal variance and a nonempty record (`gaussI_double_strict`). -/
theorem gaussian_capacity_le [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ) {s ν : ℝ}
    (hν : 0 < ν) (hE : (A * Aᵀ).trace = A.rank) :
    gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν ≤ ((A.rank : ℝ) / 2) * Real.log (1 + s ^ 2 / ν) := by
  rw [gaussI, det_isotropic_prod_gains]
  exact half_log_prod_gains_le A (s ^ 2 / ν) hE (div_nonneg (sq_nonneg s) hν.le)

/-- The record's information is nonnegative, as an information must be. -/
theorem gaussI_isotropic_nonneg [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ) {s ν : ℝ}
    (hν : 0 < ν) : 0 ≤ gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν := by
  classical
  have ht : 0 ≤ s ^ 2 / ν := div_nonneg (sq_nonneg s) hν.le
  have hone : 1 ≤ ∏ j : {i // gains A i ≠ 0}, (1 + (s ^ 2 / ν) * gains A j) := by
    refine Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x) (fun a b ha hb => ?_) ?_ fun j _ => ?_
    · nlinarith [mul_le_mul ha hb (by linarith) (by linarith)]
    · norm_num
    · nlinarith [mul_nonneg ht (gains_nonneg A j.1)]
  rw [gaussI, det_isotropic_prod_gains]
  exact mul_nonneg (by norm_num) ((Real.log_nonneg_iff
    (lt_of_lt_of_le zero_lt_one hone)).mpr hone)

/-- **The bound is attained by the orthonormal record.** An orthonormal record has total squared
gain `|ρ| = rank`, so it is admissible in `gaussian_capacity_le`, and it carries exactly the
bound. -/
theorem gaussian_capacity_attained [DecidableEq ρ] [DecidableEq ι] (A : Matrix ρ ι ℝ)
    (hA : A * Aᵀ = 1) (s ν : ℝ) :
    (A * Aᵀ).trace = A.rank ∧
      gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν =
        ((A.rank : ℝ) / 2) * Real.log (1 + s ^ 2 / ν) := by
  refine ⟨by rw [hA, Matrix.trace_one]; exact_mod_cast (rank_of_orthonormal A hA).symm, ?_⟩
  rw [rank_of_orthonormal A hA]
  exact gaussI_isotropic_of_orthonormal A hA s ν

/-- **Share form of the bound.** Under the hypotheses of `gaussian_capacity_le`, with `s ≠ 0` and
`|ι| ≠ 0`, the record carries at most the share `r / |ι|` of what a record of every coordinate
carries: `ComplexityEngine.carnot_efficiency` on the Gaussian system. -/
theorem gaussian_capacity_share_le [DecidableEq ρ] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ρ ι ℝ) {s ν : ℝ} (hs : s ≠ 0) (hν : 0 < ν)
    (hE : (A * Aᵀ).trace = A.rank) :
    gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν /
        gaussI (1 : Matrix ι ι ℝ) (s ^ 2 • (1 : Matrix ι ι ℝ)) ν ≤
      (A.rank : ℝ) / Fintype.card ι := by
  have hL : 0 < Real.log (1 + s ^ 2 / ν) :=
    Real.log_pos (by linarith [div_pos (sq_pos_of_ne_zero hs) hν])
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [gaussI_isotropic_of_orthonormal 1 (by simp) s ν, div_le_div_iff₀ (by positivity) hn]
  calc gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν * (Fintype.card ι : ℝ)
      ≤ ((A.rank : ℝ) / 2) * Real.log (1 + s ^ 2 / ν) * (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_right (gaussian_capacity_le A hν hE) (by positivity)
    _ = (A.rank : ℝ) * ((Fintype.card ι : ℝ) / 2 * Real.log (1 + s ^ 2 / ν)) := by ring

/-- Scaling the record matrix by `c` is the same as scaling the state's variance by `c²`. -/
theorem gaussI_smul [DecidableEq ρ] (c : ℝ) (A : Matrix ρ ι ℝ) (Cov : Matrix ι ι ℝ) (ν : ℝ) :
    gaussI (c • A) Cov ν = gaussI A (c ^ 2 • Cov) ν := by
  unfold gaussI
  have hM : (c • A) * Cov * (c • A)ᵀ = c ^ 2 • (A * Cov * Aᵀ) := by
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
    congr 1
    ring
  have hM' : A * (c ^ 2 • Cov) * Aᵀ = c ^ 2 • (A * Cov * Aᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hM, hM', smul_smul]

/-- **Doubling the record's gains strictly raises its information at the same rank.** For an
orthonormal record of an isotropic state with `s ≠ 0`, the record `2 • A` has the same rank as
`A` but carries `(|ρ| / 2) log (1 + 4 s² / ν)`, strictly more than
`(|ρ| / 2) log (1 + s² / ν)`. So "a rank-`r` record carries `(r / 2) log (1 + s² / σ²)`" is
false for general rank-`r` records: it holds for unit-gain records only. -/
theorem gaussI_double_strict [DecidableEq ρ] [DecidableEq ι] [Nonempty ρ] (A : Matrix ρ ι ℝ)
    (hA : A * Aᵀ = 1) {s ν : ℝ} (hs : s ≠ 0) (hν : 0 < ν) :
    ((2 : ℝ) • A).rank = A.rank ∧
      gaussI A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν < gaussI ((2 : ℝ) • A) (s ^ 2 • (1 : Matrix ι ι ℝ)) ν := by
  have hrank : ((2 : ℝ) • A).rank = A.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  refine ⟨hrank, ?_⟩
  have hscale : ((2 : ℝ) ^ 2) • (s ^ 2 • (1 : Matrix ι ι ℝ)) =
      (2 * s) ^ 2 • (1 : Matrix ι ι ℝ) := by
    have h4 : (2 * s) ^ 2 = ((2 : ℝ) ^ 2) * s ^ 2 := by ring
    rw [h4, smul_smul]
  rw [gaussI_smul 2 A (s ^ 2 • (1 : Matrix ι ι ℝ)) ν, hscale,
    gaussI_isotropic_of_orthonormal A hA (2 * s) ν, gaussI_isotropic_of_orthonormal A hA s ν]
  have h1 : 1 + s ^ 2 / ν < 1 + (2 * s) ^ 2 / ν := by
    have hx : 0 < s ^ 2 / ν := div_pos (sq_pos_of_ne_zero hs) hν
    have h4 : (2 * s) ^ 2 / ν = 4 * (s ^ 2 / ν) := by ring
    rw [h4]
    linarith
  have hm1 : 0 < 1 + s ^ 2 / ν := by positivity
  have hm2 : 0 < 1 + (2 * s) ^ 2 / ν := by positivity
  have h2 : Real.log (1 + s ^ 2 / ν) < Real.log (1 + (2 * s) ^ 2 / ν) :=
    (Real.log_lt_log_iff hm1 hm2).mpr h1
  exact mul_lt_mul_of_pos_left h2 (by positivity)

/-- **The record carries its information and its noise.** The differential entropy of the record
`Y = A X + ε` (covariance `A Cov Aᵀ + ν • 1`) is the information `I (X ; Y)` plus the
differential entropy `(|ρ| / 2) log (2 π e ν)` of the noise alone. This is the chain rule
`h (Y) = I + h (Y | X)` for a Gaussian channel, as an identity of the closed forms. -/
theorem gaussH_record_eq_info_add_noise [DecidableEq ρ] (A : Matrix ρ ι ℝ) (Cov : Matrix ι ι ℝ)
    {ν : ℝ} (hν : 0 < ν) (hdet : 0 < (1 + ν⁻¹ • (A * Cov * Aᵀ)).det) :
    gaussH (A * Cov * Aᵀ + ν • (1 : Matrix ρ ρ ℝ)) =
      gaussI A Cov ν + gaussH (ν • (1 : Matrix ρ ρ ℝ)) := by
  have hdet' : (A * Cov * Aᵀ + ν • (1 : Matrix ρ ρ ℝ)).det =
      ν ^ Fintype.card ρ * (1 + ν⁻¹ • (A * Cov * Aᵀ)).det := by
    have hsplit : A * Cov * Aᵀ + ν • (1 : Matrix ρ ρ ℝ) = ν • (1 + ν⁻¹ • (A * Cov * Aᵀ)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hν.ne', one_smul, add_comm]
    rw [hsplit, Matrix.det_smul]
  unfold gaussH gaussI
  rw [hdet', Matrix.det_smul, Matrix.det_one, mul_one,
    Real.log_mul (pow_ne_zero _ two_pi_e_pos.ne')
      (mul_ne_zero (pow_ne_zero _ hν.ne') hdet.ne'),
    Real.log_mul (pow_ne_zero _ hν.ne') hdet.ne',
    Real.log_mul (pow_ne_zero _ two_pi_e_pos.ne') (pow_ne_zero _ hν.ne')]
  simp only [Real.log_pow]
  ring

end ClosedForm

/-! ### Reset: the stroke that pays -/

section Reset

/-- **Entropy floor from a probability cap.** A finite distribution that gives no value more
probability than `c` has entropy at least `log (1 / c)`: each term `-p log p` is at least
`p log (1 / c)`, and the probabilities sum to one. -/
theorem shannonEntropy_ge_of_prob_le {R : Type*} [Fintype R] {p : ProbDist R} {c : ℝ}
    (hcap : ∀ j, p.prob j ≤ c) : Real.log (c ⁻¹) ≤ shannonEntropy p := by
  have hterm : ∀ ω : R, p.prob ω * Real.log (c ⁻¹) ≤ Real.negMulLog (p.prob ω) := by
    intro ω
    have h1 : p.prob ω * Real.log (p.prob ω) ≤ p.prob ω * Real.log c := by
      rcases eq_or_lt_of_le (p.nonneg ω) with h0 | hpos
      · rw [← h0]
        simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hcap ω)) hpos.le
    simp only [Real.negMulLog_def, Real.log_inv, mul_neg, neg_mul, neg_le_neg_iff]
    exact h1
  calc Real.log (c ⁻¹) = Real.log (c ⁻¹) * ∑ ω, p.prob ω := by rw [p.sum_eq_one, mul_one]
    _ = ∑ ω, p.prob ω * Real.log (c ⁻¹) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ ω, Real.negMulLog (p.prob ω) := Finset.sum_le_sum fun ω _ => hterm ω
    _ = shannonEntropy p := rfl

/-- **The reset of a quantised record pays.** Let `S` be the finite set of values of the
quantised state and `R` the finite set of values of the quantised record, with joint distribution
`q` (for a Gaussian channel this is the distribution of the quantised pair `(X, A X + ε)`, which
this file does not construct). Let `reset` be a process on the record ALONE, with no access to
the state, that takes the record's marginal to the blank value. Then:

* the entropy drop of the record is exactly its quantised entropy `H (record)`;
* Clausius forces `k_B T · H (record) ≤ Q`;
* since the quantised information `I (state ; record)` is at most `H (record)`,
  `k_B T · I ≤ Q`: the information is a LOWER bound on the floor, not the floor;
* `0 ≤ Q`, every process doing the same job pays the same floor, and one pays exactly
  `k_B T · H (record)`, so the floor is exact.

This is `WriteResetCycle.reset_costs` on the quantised record; it contains no Gaussian
information, and every Gaussian statement this file makes about the record enters through the
joint `q`. What the Gaussian closed forms say about the gap `H (record) - I` is that it is the
noise (`gaussH_record_eq_info_add_noise`), and `gaussian_reset_resolution_floor` bounds it from
below. -/
theorem gaussian_reset_cost {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]
    {bath : ThermalBath} {q : ProbDist (S × R)} (reset : ThermodynamicProcess (Ω := R) bath)
    (blank : R) (hinit : reset.initial = sndMarginal q)
    (hfinal : reset.final = ProbDist.pointMass blank) :
    bath.kT * (shannonEntropy reset.initial - shannonEntropy reset.final) ≤ reset.heat ∧
      bath.kT * shannonEntropy (sndMarginal q) ≤ reset.heat ∧
      mutualInfo q ≤ shannonEntropy (sndMarginal q) ∧
      bath.kT * mutualInfo q ≤ reset.heat ∧
      0 ≤ reset.heat ∧
      (∀ proc : ThermodynamicProcess (Ω := R) bath,
        proc.initial = sndMarginal q → proc.final = ProbDist.pointMass blank →
          bath.kT * shannonEntropy (sndMarginal q) ≤ proc.heat) ∧
      (∃ proc : ThermodynamicProcess (Ω := R) bath,
        proc.initial = sndMarginal q ∧ proc.final = ProbDist.pointMass blank ∧
          proc.heat = bath.kT * shannonEntropy (sndMarginal q)) := by
  obtain ⟨-, hQ, hH, h0⟩ := reset_costs reset blank hinit hfinal
  obtain ⟨proc, hp1, hp2, hp3⟩ := reset_cost_is_exact bath q blank
  exact ⟨hQ, hH, mutualInfo_le_shannonEntropy_snd q,
    (mul_le_mul_of_nonneg_left (mutualInfo_le_shannonEntropy_snd q) bath.kT_pos.le).trans hH,
    h0, fun proc' hp1' hp2' => (reset_costs proc' blank hp1' hp2').2.2.1,
    ⟨proc, hp1, hp2, hp3⟩⟩

/-- **The floor grows without bound as the record is read more finely.** Erasing a Gaussian
record at resolution `δ` costs at least `k_B T · r · log (√(2 π ν) / δ)`, where `r` is the number
of record coordinates and `ν` the noise variance in each.

The hypothesis `hcap` is the one input of this file that is neither a definition nor proved
here: no quantised value of the record is more probable than a cube of side `δ` filled to the
peak density of the noise, `(δ / √(2 π ν)) ^ r`. That is true for a record `Y = A X + ε`: the
density of `Y` is the convolution of the density of `A X` with the noise density, so it is
nowhere above the noise density's peak `(2 π ν) ^ (-(r / 2))`, and a cube of side `δ` has
volume `δ ^ r`. Proving it needs the Gaussian measure, which is exactly what this module does
not construct.

Consequence, for `r ≥ 1`, as `δ → 0`: the quantised entropy of the record, and with it the heat
floor of the reset, diverges. No finite floor can be stated in terms of the information `I`
alone: the noise the record carries must be erased too. -/
theorem gaussian_reset_resolution_floor {R : Type*} [Fintype R] [DecidableEq R]
    {bath : ThermalBath} {r : ℕ} {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (reset : ThermodynamicProcess (Ω := R) bath) (blank : R)
    (hfinal : reset.final = ProbDist.pointMass blank)
    (hcap : ∀ j, reset.initial.prob j ≤ (δ / Real.sqrt (2 * Real.pi * ν)) ^ r) :
    bath.kT * ((r : ℝ) * Real.log (Real.sqrt (2 * Real.pi * ν) / δ)) ≤ reset.heat := by
  have hsqrt : Real.sqrt (2 * Real.pi * ν) ≠ 0 := by positivity
  have hH : (r : ℝ) * Real.log (Real.sqrt (2 * Real.pi * ν) / δ) ≤
      shannonEntropy reset.initial := by
    have h := shannonEntropy_ge_of_prob_le (p := reset.initial) hcap
    rw [Real.log_inv, Real.log_pow, Real.log_div hδ.ne' hsqrt] at h
    rw [Real.log_div hsqrt hδ.ne']
    nlinarith [h]
  have hQ := heat_ge_of_second_law reset
  rw [hfinal, shannonEntropy_pointMass, sub_zero] at hQ
  exact (mul_le_mul_of_nonneg_left hH bath.kT_pos.le).trans hQ

end Reset

end

end Unification.GaussianEngine

#print axioms Unification.GaussianEngine.two_pi_e_pos
#print axioms Unification.GaussianEngine.gaussH_fromBlocks
#print axioms Unification.GaussianEngine.gaussH_one
#print axioms Unification.GaussianEngine.extendByZero_mul_fromBlocks
#print axioms Unification.GaussianEngine.extendByZero_mul_transpose
#print axioms Unification.GaussianEngine.covariance_record_extendByZero
#print axioms Unification.GaussianEngine.gaussian_expansion
#print axioms Unification.GaussianEngine.gaussI_isotropic_of_orthonormal
#print axioms Unification.GaussianEngine.rank_of_orthonormal
#print axioms Unification.GaussianEngine.gaussian_capacity
#print axioms Unification.GaussianEngine.det_mul_left_inv
#print axioms Unification.GaussianEngine.det_conjStarAlgAut
#print axioms Unification.GaussianEngine.det_one_add_smul_of_isHermitian
#print axioms Unification.GaussianEngine.det_one_add_smul_prod_nonzero_eigs
#print axioms Unification.GaussianEngine.sum_nonzero_eigs
#print axioms Unification.GaussianEngine.posSemidef_self_mul_transpose
#print axioms Unification.GaussianEngine.gains_nonneg
#print axioms Unification.GaussianEngine.card_nonzero_gains
#print axioms Unification.GaussianEngine.det_one_add_smul_prod_gains
#print axioms Unification.GaussianEngine.sum_gains
#print axioms Unification.GaussianEngine.det_isotropic_prod_gains
#print axioms Unification.GaussianEngine.amgm_half_log
#print axioms Unification.GaussianEngine.half_log_prod_gains_le
#print axioms Unification.GaussianEngine.gaussian_capacity_le
#print axioms Unification.GaussianEngine.gaussI_isotropic_nonneg
#print axioms Unification.GaussianEngine.gaussian_capacity_attained
#print axioms Unification.GaussianEngine.gaussian_capacity_share_le
#print axioms Unification.GaussianEngine.gaussI_smul
#print axioms Unification.GaussianEngine.gaussI_double_strict
#print axioms Unification.GaussianEngine.gaussH_record_eq_info_add_noise
#print axioms Unification.GaussianEngine.shannonEntropy_ge_of_prob_le
#print axioms Unification.GaussianEngine.gaussian_reset_cost
#print axioms Unification.GaussianEngine.gaussian_reset_resolution_floor
