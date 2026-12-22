/-
Portions adapted from Google DeepMind PaperLib (`google-deepmind/formal-papers`):
  - `PaperLib/LinearAlgebra/Matrix/BilinearTensor/Strassen.lean`
  - `PaperLib/Algebra/Tropical/MaslovDequantization.lean`
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.NNReal.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-!
# Real log-sum-exp limits and conditional packing bounds

For nonempty inner dimension, real log-sum-exp matrix products converge entrywise to
max-plus products as `T → 0+`.

## Contents

1. **Log-sum-exp at temperature `T` (`lse`, `lseMatMul`)**:
   For `a : Fin n → ℝ`, `n ≥ 1`, `T > 0`, proves
   `max_i a_i ≤ lse T a ≤ max_i a_i + T * Real.log n`, hence
   `lse T a → max_i a_i` as `T → 0+` (`nhdsWithin 0 (Set.Ioi 0)`).
   In matrix form, `(lseMatMul T A B) i j = lse T (fun k ↦ A i k + B k j)` converges entrywise
   to the max-plus (tropical) matrix product `maxPlusMatMul`, uniformly with error `≤ T * log n`.
2. **Exponential conjugacy.** For inner dimension `n ≥ 1` and `T > 0`,
   `expDivMat T (lseMatMul T A B) = expDivMat T A * expDivMat T B`.
   The entrywise exponential thus converts log-sum-exp multiplication into ordinary
   multiplication of positive matrices. For `T > 0`, `(ℝ, lseAdd T, +)` satisfies
   associativity, commutativity and distributivity via the bijection `x ↦ exp(x / T)`.
   Adjoining `⊥` gives the semiring isomorphism `ℝ≥0 ≃+* BoltzmannSemiring T hT`.
3. **Zero-sum-freeness.** In `ℝ≥0`, `MaxTropical (WithBot ℝ)` and `BoltzmannSemiring T hT`,
   `a + b = 0` forces both summands to vanish. These carriers have no nonzero additive
   inverses. Every nontrivial ring fails this test. The formula `strassenMul` uses
   subtraction and gives ordinary `2 × 2` multiplication over any commutative ring.
4. **Conditional packing bounds.** Here `T` denotes time. Assume positive `n, T, b, c, k`
   and nonnegative volume `V`. The cubic work requirement
   `n³ ≤ T V b` and the light-cone bound `V ≤ c T³` imply `T ≥ (c b)^(−1/4) n^(3/4)`.
   Given the work bound and `T ≤ k n^(3/4)`, one has `V ≥ (k b)⁻¹ n^(9/4)`.
   All three inequalities are independent computational assumptions in
   `dequantised_layout_bounds`. Zero-sum-freeness supplies none of them.
   The powers `T = n^(3/4)` and `V = n^(9/4)` saturate the normalized real packing
   equations. A separate communication assumption `n² ≤ c T³` gives a time lower
   bound of `c^(−1/3) n^(2/3)`. The comparison of powers constructs no mesh or algorithm.
5. **Complex phases.** For `ħ ≠ 0`, the unit-modulus weights for actions `S` and `S + π ħ`
   sum to zero. The only tropical limit here concerns real positive temperatures.
6. **Countermodels.** At fixed `T > 0` the strict gaps are proved for a tied pair,
   constant vectors of length `n ≥ 2` and constant `2 × 2` matrix factors. For complex
   matrices the countermodel checks `strassenMul A B = A * B` and separately `7 < 8`.

## Physics Identifications (CONJECTURE)

- **CONJECTURE**: *The record of the whole forms its answers only by adding its registrations,
  so it computes over a zero-sum-free semiring, whereas the reversible unregistered whole
  carries complex phases (interference = cancellation) and computes over a ring.* This is the
  ontology's "the record cannot cancel", taken as a premise; Landauer's floor does not supply
  it. The heat ledger of registrations is zero-sum-free
  (`CancellationMeet.zeroSumFree_recordUnion_of_registrar`), but that does not make the carrier
  of an answer zero-sum-free. A clocked computer pays irreversible heat for every write and
  can still form its answers in a ring by subtracting (Strassen 1969; the October 2026 algorithms
  for counting 3-SAT solutions, 3SUM and all-pairs shortest paths).
- **CONJECTURE**. A physical model of dequantised computation might satisfy the cubic
  work and light-cone hypotheses and attain the normalized packing powers.

## Prior Art

- V. P. Maslov, *Méthodes opératorielles*, Mir, Moscow (1987); G. L. Litvinov,
  J. Math. Sci. 140 (2007), 426–444, `arXiv:math/0507014`
  (idempotent analysis and Maslov dequantisation).
- O. Ya. Viro, *Dequantization of real algebraic geometry on logarithmic paper*,
  European Congress of Mathematics, Prog. Math. 201, Birkhäuser (2001), 135–146 (patchworking).
- G. Mikhalkin, *Tropical geometry and its applications*, ICM 2006, Vol. II, 827–852;
  I. Itenberg, G. Mikhalkin, E. Shustin, *Tropical Algebraic Geometry*, Birkhäuser (2009).
- Q. F. Stout, *Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems*,
  arXiv:2412.14441 (2024) (polymorphic associative-add / arbitrary-mul 3D mesh `n^3 ≤ T * V * b`,
  `T = Θ(n^(3/4))`, `V = Θ(n^(9/4))`, and ring contrast `T = Θ(n^(2/3))`, `V = Θ(n^2)`).
- W. M. Gentleman, *Some complexity results for matrix computations on parallel processors*,
  J. ACM 25(1) (1978), 112–115 (3D communication lower bound `Ω(n^(2/3))`).
- V. Strassen, *Gaussian elimination is not optimal*, Numer. Math. 13 (1969), 354–356.
-/

namespace Unification.Dequantization

open Finset Filter Set Topology Matrix
open scoped BigOperators NNReal

noncomputable section

/-! ## Section 1: Log-Sum-Exp at Temperature `T` and Tropical Matrix Limit -/

section LogSumExp

/-- Maximum of a nonempty finite family `a : Fin n → ℝ` (for `1 ≤ n`). -/
def finMax {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a

/-- Every coordinate is bounded above by `finMax`. -/
theorem le_finMax {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (i : Fin n) :
    a i ≤ finMax hn a :=
  Finset.le_sup' a (Finset.mem_univ i)

/-- The finite maximum `finMax` is attained at some index `i : Fin n`. -/
theorem exists_eq_finMax {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    ∃ i : Fin n, a i = finMax hn a := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) a
  exact ⟨i, hi.symm⟩

/-- Log-sum-exp at temperature `T`: `lse T a = T * log (∑ i, exp (a i / T))`. -/
def lse {n : ℕ} (T : ℝ) (a : Fin n → ℝ) : ℝ :=
  T * Real.log (∑ i : Fin n, Real.exp (a i / T))

/-- For `n ≥ 1` and `T > 0`, the Boltzmann partition sum `∑ i, exp (a i / T)` is strictly
positive. -/
theorem sum_exp_div_pos {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (a : Fin n → ℝ) :
    0 < ∑ i : Fin n, Real.exp (a i / T) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (a i / T))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

/-- Lower bound: `max_i a_i ≤ lse_T(a)` for `n ≥ 1` and `T > 0`. -/
theorem finMax_le_lse {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (a : Fin n → ℝ) :
    finMax hn a ≤ lse T a := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_finMax hn a
  have hsingle : Real.exp (finMax hn a / T) ≤ ∑ i : Fin n, Real.exp (a i / T) := by
    rw [← hi₀]
    exact Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (a i / T)).le) (Finset.mem_univ i₀)
  have hlog : finMax hn a / T ≤ Real.log (∑ i : Fin n, Real.exp (a i / T)) := by
    calc
      finMax hn a / T = Real.log (Real.exp (finMax hn a / T)) := (Real.log_exp _).symm
      _ ≤ Real.log (∑ i : Fin n, Real.exp (a i / T)) :=
        Real.log_le_log (Real.exp_pos _) hsingle
  have hmul := mul_le_mul_of_nonneg_left hlog hT.le
  rw [mul_div_cancel₀ _ hT.ne'] at hmul
  exact hmul

/-- Upper bound: `lse_T(a) ≤ max_i a_i + T * log n` for `n ≥ 1` and `T > 0`. -/
theorem lse_le_finMax_add_mul_log {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (a : Fin n → ℝ) :
    lse T a ≤ finMax hn a + T * Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hsum_le : ∑ i : Fin n, Real.exp (a i / T) ≤ (n : ℝ) * Real.exp (finMax hn a / T) := by
    calc
      ∑ i : Fin n, Real.exp (a i / T)
          ≤ ∑ _i : Fin n, Real.exp (finMax hn a / T) := by
            refine Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr ?_
            exact div_le_div_of_nonneg_right (le_finMax hn a i) hT.le
      _ = (n : ℝ) * Real.exp (finMax hn a / T) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hlog :
      Real.log (∑ i : Fin n, Real.exp (a i / T)) ≤ Real.log n + finMax hn a / T := by
    calc
      Real.log (∑ i : Fin n, Real.exp (a i / T))
          ≤ Real.log ((n : ℝ) * Real.exp (finMax hn a / T)) :=
            Real.log_le_log (sum_exp_div_pos hn a) hsum_le
      _ = Real.log n + Real.log (Real.exp (finMax hn a / T)) :=
            Real.log_mul hn_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log n + finMax hn a / T := by rw [Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog hT.le
  calc
    lse T a = T * Real.log (∑ i : Fin n, Real.exp (a i / T)) := rfl
    _ ≤ T * (Real.log n + finMax hn a / T) := hmul
    _ = T * Real.log n + T * (finMax hn a / T) := mul_add _ _ _
    _ = finMax hn a + T * Real.log n := by
      rw [mul_div_cancel₀ _ hT.ne', add_comm]

/-- Two-sided log-sum-exp sandwich: `max_i a_i ≤ lse_T(a) ≤ max_i a_i + T * log n`. -/
theorem lse_bounds {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (a : Fin n → ℝ) :
    finMax hn a ≤ lse T a ∧ lse T a ≤ finMax hn a + T * Real.log n :=
  ⟨finMax_le_lse hn hT a, lse_le_finMax_add_mul_log hn hT a⟩

/-- Uniform absolute error bound: `|lse_T(a) - max_i a_i| ≤ T * log n`. -/
theorem abs_lse_sub_finMax_le {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (a : Fin n → ℝ) :
    |lse T a - finMax hn a| ≤ T * Real.log n := by
  have hlo := finMax_le_lse hn hT a
  have hhi := lse_le_finMax_add_mul_log hn hT a
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- Maslov dequantisation limit: `lse_T(a) → max_i a_i` as `T → 0+`. -/
theorem tendsto_lse_finMax {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    Tendsto (fun T : ℝ ↦ lse T a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (finMax hn a)) := by
  have hupper :
      Tendsto (fun T : ℝ ↦ finMax hn a + T * Real.log n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (finMax hn a)) := by
    have hcont : Continuous (fun T : ℝ ↦ finMax hn a + T * Real.log n) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact finMax_le_lse hn hT a
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact lse_le_finMax_add_mul_log hn hT a

/-- Temperature-`T` log-sum-exp matrix product:
`(lseMatMul T A B) i j = lse T (fun k ↦ A i k + B k j)`. -/
def lseMatMul {m n p : ℕ} (T : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ lse T (fun k ↦ A i k + B k j)

/-- Max-plus (tropical) matrix product on real matrices (for `1 ≤ n`):
`(maxPlusMatMul hn A B) i j = max_k (A i k + B k j)`. -/
def maxPlusMatMul {m n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j ↦ finMax hn (fun k ↦ A i k + B k j)

/-- Entrywise two-sided sandwich for `lseMatMul` against `maxPlusMatMul`. -/
theorem lseMatMul_bounds {m n p : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    maxPlusMatMul hn A B i j ≤ lseMatMul T A B i j ∧
      lseMatMul T A B i j ≤ maxPlusMatMul hn A B i j + T * Real.log n :=
  lse_bounds hn hT (fun k ↦ A i k + B k j)

/-- Uniform error bound across all entries `(i, j)` (and uniformly in `A, B`):
`|lseMatMul T A B i j - maxPlusMatMul hn A B i j| ≤ T * log n`. -/
theorem lseMatMul_uniform_error {m n p : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    |lseMatMul T A B i j - maxPlusMatMul hn A B i j| ≤ T * Real.log n :=
  abs_lse_sub_finMax_le hn hT (fun k ↦ A i k + B k j)

/-- Entrywise convergence of `lseMatMul T A B` to the max-plus product `maxPlusMatMul hn A B`
as `T → 0+`. -/
theorem tendsto_lseMatMul_entrywise {m n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    Tendsto (fun T : ℝ ↦ lseMatMul T A B i j) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (maxPlusMatMul hn A B i j)) :=
  tendsto_lse_finMax hn (fun k ↦ A i k + B k j)

end LogSumExp

/-! ## Section 2: Exponential Conjugacy and the Boltzmann Semiring -/

section Conjugacy

/-- Entrywise Boltzmann exponential matrix `exp(A / T)`. -/
def expDivMat {m n : ℕ} (T : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (A i j / T)

/-- Conjugacy theorem: `exp((A *_T B) / T) = exp(A / T) * exp(B / T)` (ordinary matrix product
of entrywise positive Boltzmann weights) for `n ≥ 1` and `T > 0`. -/
theorem expDivMat_lseMatMul {m n p : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    expDivMat T (lseMatMul T A B) = expDivMat T A * expDivMat T B := by
  ext i j
  simp only [expDivMat, lseMatMul, lse, Matrix.of_apply, Matrix.mul_apply]
  rw [mul_div_cancel_left₀ _ hT.ne', Real.exp_log (sum_exp_div_pos hn (fun k ↦ A i k + B k j))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_div, Real.exp_add]

/-- Binary log-sum-exp addition at temperature `T`: `x ⊕_T y = T * log(exp(x/T) + exp(y/T))`. -/
def lseAdd (T x y : ℝ) : ℝ :=
  T * Real.log (Real.exp (x / T) + Real.exp (y / T))

/-- Binary `lseAdd` agrees with `lse` on a 2-element vector `![x, y]`. -/
theorem lse_two_eq_lseAdd (T x y : ℝ) : lse T ![x, y] = lseAdd T x y := by
  simp [lse, lseAdd, Fin.sum_univ_two]

/-- Exponential conjugacy for binary `lseAdd`: `exp((x ⊕_T y) / T) = exp(x / T) + exp(y / T)`. -/
theorem exp_lseAdd_div {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    Real.exp (lseAdd T x y / T) = Real.exp (x / T) + Real.exp (y / T) := by
  simp only [lseAdd]
  rw [mul_div_cancel_left₀ _ hT.ne',
    Real.exp_log (add_pos (Real.exp_pos (x / T)) (Real.exp_pos (y / T)))]

/-- Exponential conjugacy for ordinary addition: `exp((x + y) / T) = exp(x / T) * exp(y / T)`. -/
theorem exp_add_div (T x y : ℝ) :
    Real.exp ((x + y) / T) = Real.exp (x / T) * Real.exp (y / T) := by
  rw [add_div, Real.exp_add]

/-- Bijection `x ↦ exp(x / T)` between `(ℝ, lseAdd T, +)` and `(ℝ_{>0}, +, *)` for `T > 0`. -/
def boltzmannPosEquiv (T : ℝ) (hT : 0 < T) : ℝ ≃ { r : ℝ // 0 < r } where
  toFun x := ⟨Real.exp (x / T), Real.exp_pos (x / T)⟩
  invFun y := T * Real.log y.1
  left_inv x := by
    dsimp
    rw [Real.log_exp, mul_div_cancel₀ _ hT.ne']
  right_inv y := by
    apply Subtype.ext
    dsimp
    rw [mul_div_cancel_left₀ _ hT.ne', Real.exp_log y.2]

/-- `boltzmannPosEquiv` transports `lseAdd T` to ordinary addition on `ℝ_{>0}`. -/
theorem boltzmannPosEquiv_lseAdd {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    (boltzmannPosEquiv T hT (lseAdd T x y)).1 =
      (boltzmannPosEquiv T hT x).1 + (boltzmannPosEquiv T hT y).1 :=
  exp_lseAdd_div hT x y

/-- `boltzmannPosEquiv` transports `+` to ordinary multiplication on `ℝ_{>0}`. -/
theorem boltzmannPosEquiv_add {T : ℝ} (hT : 0 < T) (x y : ℝ) :
    (boltzmannPosEquiv T hT (x + y)).1 =
      (boltzmannPosEquiv T hT x).1 * (boltzmannPosEquiv T hT y).1 :=
  exp_add_div T x y

/-- Commutativity of `lseAdd T`. -/
theorem lseAdd_comm (T x y : ℝ) : lseAdd T x y = lseAdd T y x := by
  simp only [lseAdd, add_comm]

/-- Associativity of `lseAdd T` for `T > 0`. -/
theorem lseAdd_assoc {T : ℝ} (hT : 0 < T) (x y z : ℝ) :
    lseAdd T (lseAdd T x y) z = lseAdd T x (lseAdd T y z) := by
  apply (boltzmannPosEquiv T hT).injective
  apply Subtype.ext
  change Real.exp (lseAdd T (lseAdd T x y) z / T) =
    Real.exp (lseAdd T x (lseAdd T y z) / T)
  rw [exp_lseAdd_div hT, exp_lseAdd_div hT, exp_lseAdd_div hT, exp_lseAdd_div hT, add_assoc]

/-- Left distributivity of `+` over `lseAdd T` for `T > 0`. -/
theorem add_lseAdd_left {T : ℝ} (hT : 0 < T) (x y z : ℝ) :
    x + lseAdd T y z = lseAdd T (x + y) (x + z) := by
  apply (boltzmannPosEquiv T hT).injective
  apply Subtype.ext
  change Real.exp ((x + lseAdd T y z) / T) = Real.exp (lseAdd T (x + y) (x + z) / T)
  rw [exp_add_div, exp_lseAdd_div hT, exp_lseAdd_div hT, exp_add_div, exp_add_div, mul_add]

/-- Right distributivity of `+` over `lseAdd T` for `T > 0`. -/
theorem add_lseAdd_right {T : ℝ} (hT : 0 < T) (x y z : ℝ) :
    lseAdd T x y + z = lseAdd T (x + z) (y + z) := by
  rw [add_comm, add_lseAdd_left hT, add_comm z x, add_comm z y]

/-! ### Commutative semiring on `WithBot ℝ` (isomorphic to `ℝ≥0`)

Adapted from `PaperLib.Tropical.MaslovSemiring` (`MaslovDequantization.lean`), parametrized by
temperature `T > 0` (exponential base `e^(1/T)`) instead of base `h > 1`. -/

/-- Temperature-`T` Boltzmann exponential from `WithBot ℝ` to `ℝ`, sending `⊥` to `0` and
`(a : ℝ)` to `exp(a / T)`. -/
def boltzmannExp (T : ℝ) : WithBot ℝ → ℝ
  | ⊥ => 0
  | (a : ℝ) => Real.exp (a / T)

@[simp] theorem boltzmannExp_bot (T : ℝ) : boltzmannExp T ⊥ = 0 := rfl
@[simp] theorem boltzmannExp_coe (T a : ℝ) : boltzmannExp T (a : WithBot ℝ) = Real.exp (a / T) := rfl

theorem boltzmannExp_nonneg (T : ℝ) (a : WithBot ℝ) : 0 ≤ boltzmannExp T a := by
  cases a with
  | bot => exact le_rfl
  | coe r => exact (Real.exp_pos (r / T)).le

/-- Temperature-`T` Boltzmann logarithm from `ℝ` to `WithBot ℝ`, sending `y ≤ 0` to `⊥` and
`y > 0` to `↑(T * log y)`. -/
def boltzmannLog (T y : ℝ) : WithBot ℝ :=
  if y ≤ 0 then ⊥ else ((T * Real.log y : ℝ) : WithBot ℝ)

theorem boltzmannLog_of_nonpos {T y : ℝ} (hy : y ≤ 0) : boltzmannLog T y = ⊥ := by
  simp [boltzmannLog, hy]

theorem boltzmannLog_of_pos {T y : ℝ} (hy : 0 < y) :
    boltzmannLog T y = ((T * Real.log y : ℝ) : WithBot ℝ) := by
  simp [boltzmannLog, not_le.mpr hy]

/-- Temperature-`T` Maslov/Boltzmann addition on `WithBot ℝ`. -/
def boltzmannAdd (T : ℝ) (a b : WithBot ℝ) : WithBot ℝ :=
  boltzmannLog T (boltzmannExp T a + boltzmannExp T b)

theorem boltzmannAdd_coe_coe (T a b : ℝ) :
    boltzmannAdd T (a : WithBot ℝ) (b : WithBot ℝ) = (lseAdd T a b : WithBot ℝ) := by
  have hpos : 0 < Real.exp (a / T) + Real.exp (b / T) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  simp [boltzmannAdd, boltzmannLog_of_pos hpos, lseAdd]

/-- Carrier of the temperature-`T` positive Boltzmann semiring `(ℝ ∪ {-∞}, ⊕_T, +)` for `T > 0`. -/
@[ext]
structure BoltzmannSemiring (T : ℝ) (hT : 0 < T) where
  /-- Underlying element of `WithBot ℝ = ℝ ∪ {-∞}`. -/
  toWithBot : WithBot ℝ

/-- Quantization map `BoltzmannSemiring T hT → ℝ≥0`, `⊥ ↦ 0`, `a ↦ exp(a / T)`. -/
def boltzmannToNNReal (T : ℝ) (hT : 0 < T) (x : BoltzmannSemiring T hT) : ℝ≥0 :=
  ⟨boltzmannExp T x.toWithBot, boltzmannExp_nonneg T x.toWithBot⟩

/-- Dequantization map `ℝ≥0 → BoltzmannSemiring T hT`, `0 ↦ ⊥`, `y > 0 ↦ T * log y`. -/
def boltzmannOfNNReal (T : ℝ) (hT : 0 < T) (y : ℝ≥0) : BoltzmannSemiring T hT :=
  ⟨boltzmannLog T (y : ℝ)⟩

theorem boltzmannToNNReal_ofNNReal {T : ℝ} (hT : 0 < T) (y : ℝ≥0) :
    boltzmannToNNReal T hT (boltzmannOfNNReal T hT y) = y := by
  apply Subtype.ext
  change boltzmannExp T (boltzmannLog T (y : ℝ)) = (y : ℝ)
  by_cases hy : (y : ℝ) ≤ 0
  · have hy0 : (y : ℝ) = 0 := le_antisymm hy y.2
    rw [boltzmannLog_of_nonpos hy, boltzmannExp_bot, hy0]
  · push Not at hy
    rw [boltzmannLog_of_pos hy, boltzmannExp_coe, mul_div_cancel_left₀ _ hT.ne', Real.exp_log hy]

theorem boltzmannOfNNReal_toNNReal {T : ℝ} (hT : 0 < T) (x : BoltzmannSemiring T hT) :
    boltzmannOfNNReal T hT (boltzmannToNNReal T hT x) = x := by
  ext
  change boltzmannLog T (boltzmannExp T x.toWithBot) = x.toWithBot
  cases hx : x.toWithBot with
  | bot => rw [boltzmannExp_bot, boltzmannLog_of_nonpos le_rfl]
  | coe r =>
    rw [boltzmannExp_coe, boltzmannLog_of_pos (Real.exp_pos (r / T)),
      Real.log_exp, mul_div_cancel₀ _ hT.ne']

/-- Equivalence `BoltzmannSemiring T hT ≃ ℝ≥0`. -/
def boltzmannEquiv (T : ℝ) (hT : 0 < T) : BoltzmannSemiring T hT ≃ ℝ≥0 where
  toFun := boltzmannToNNReal T hT
  invFun := boltzmannOfNNReal T hT
  left_inv := boltzmannOfNNReal_toNNReal hT
  right_inv := boltzmannToNNReal_ofNNReal hT

instance instZeroBoltzmannSemiring (T : ℝ) (hT : 0 < T) : Zero (BoltzmannSemiring T hT) :=
  ⟨⟨⊥⟩⟩

instance instOneBoltzmannSemiring (T : ℝ) (hT : 0 < T) : One (BoltzmannSemiring T hT) :=
  ⟨⟨(0 : ℝ)⟩⟩

instance instAddBoltzmannSemiring (T : ℝ) (hT : 0 < T) : Add (BoltzmannSemiring T hT) :=
  ⟨fun a b ↦ ⟨boltzmannAdd T a.toWithBot b.toWithBot⟩⟩

instance instMulBoltzmannSemiring (T : ℝ) (hT : 0 < T) : Mul (BoltzmannSemiring T hT) :=
  ⟨fun a b ↦ ⟨a.toWithBot + b.toWithBot⟩⟩

private lemma boltzmannToNNReal_zero {T : ℝ} (hT : 0 < T) :
    boltzmannToNNReal T hT 0 = 0 := by
  apply Subtype.ext
  rfl

private lemma boltzmannToNNReal_one {T : ℝ} (hT : 0 < T) :
    boltzmannToNNReal T hT 1 = 1 := by
  apply Subtype.ext
  change Real.exp (0 / T) = 1
  simp

private lemma boltzmannToNNReal_add {T : ℝ} (hT : 0 < T) (a b : BoltzmannSemiring T hT) :
    boltzmannToNNReal T hT (a + b) = boltzmannToNNReal T hT a + boltzmannToNNReal T hT b := by
  have h1 : boltzmannOfNNReal T hT (boltzmannToNNReal T hT a + boltzmannToNNReal T hT b) = a + b := by
    ext; rfl
  rw [← h1, boltzmannToNNReal_ofNNReal]

private lemma boltzmannToNNReal_mul {T : ℝ} (hT : 0 < T) (a b : BoltzmannSemiring T hT) :
    boltzmannToNNReal T hT (a * b) = boltzmannToNNReal T hT a * boltzmannToNNReal T hT b := by
  apply Subtype.ext
  change boltzmannExp T (a.toWithBot + b.toWithBot) =
    boltzmannExp T a.toWithBot * boltzmannExp T b.toWithBot
  cases ha : a.toWithBot with
  | bot => simp
  | coe r =>
    cases hb : b.toWithBot with
    | bot => simp
    | coe s =>
      rw [← WithBot.coe_add, boltzmannExp_coe, boltzmannExp_coe, boltzmannExp_coe,
        add_div, Real.exp_add]

/-- `BoltzmannSemiring T hT` is a commutative semiring for every `T > 0`. -/
instance instCommSemiringBoltzmannSemiring (T : ℝ) (hT : 0 < T) :
    CommSemiring (BoltzmannSemiring T hT) where
  add_assoc a b c := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a + b + c) = boltzmannToNNReal T hT (a + (b + c))
    simp only [boltzmannToNNReal_add, add_assoc]
  zero_add a := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (0 + a) = boltzmannToNNReal T hT a
    simp only [boltzmannToNNReal_add, boltzmannToNNReal_zero, zero_add]
  add_zero a := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a + 0) = boltzmannToNNReal T hT a
    simp only [boltzmannToNNReal_add, boltzmannToNNReal_zero, add_zero]
  nsmul := nsmulRec
  add_comm a b := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a + b) = boltzmannToNNReal T hT (b + a)
    simp only [boltzmannToNNReal_add, add_comm]
  mul_assoc a b c := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a * b * c) = boltzmannToNNReal T hT (a * (b * c))
    simp only [boltzmannToNNReal_mul, mul_assoc]
  one_mul a := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (1 * a) = boltzmannToNNReal T hT a
    simp only [boltzmannToNNReal_mul, boltzmannToNNReal_one, one_mul]
  mul_one a := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a * 1) = boltzmannToNNReal T hT a
    simp only [boltzmannToNNReal_mul, boltzmannToNNReal_one, mul_one]
  npow := npowRec
  zero_mul a := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (0 * a) = boltzmannToNNReal T hT 0
    simp only [boltzmannToNNReal_mul, boltzmannToNNReal_zero, zero_mul]
  mul_zero a := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a * 0) = boltzmannToNNReal T hT 0
    simp only [boltzmannToNNReal_mul, boltzmannToNNReal_zero, mul_zero]
  left_distrib a b c := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a * (b + c)) = boltzmannToNNReal T hT (a * b + a * c)
    simp only [boltzmannToNNReal_mul, boltzmannToNNReal_add, mul_add]
  right_distrib a b c := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT ((a + b) * c) = boltzmannToNNReal T hT (a * c + b * c)
    simp only [boltzmannToNNReal_mul, boltzmannToNNReal_add, add_mul]
  mul_comm a b := (boltzmannEquiv T hT).injective <| by
    change boltzmannToNNReal T hT (a * b) = boltzmannToNNReal T hT (b * a)
    simp only [boltzmannToNNReal_mul, mul_comm]

/-- Semiring isomorphism `ℝ≥0 ≃+* BoltzmannSemiring T hT` sending `y ↦ T * log y` (with `0 ↦ ⊥`),
whose inverse is Boltzmann exponentiation `x ↦ exp(x / T)`. -/
def boltzmannRingEquiv (T : ℝ) (hT : 0 < T) : ℝ≥0 ≃+* BoltzmannSemiring T hT :=
  RingEquiv.symm
    { boltzmannEquiv T hT with
      map_mul' := boltzmannToNNReal_mul hT
      map_add' := boltzmannToNNReal_add hT }

end Conjugacy

/-! ## Section 3. Zero-sum-freeness, subtraction and packing bounds -/

section NoCancellation

/-- An additive monoid `M` is *zero-sum-free* if `a + b = 0` forces `a = b = 0`.
This excludes nonzero additive inverses. Ordinary additive cancellation
(`a + b = a + c → b = c`) can still hold, as in `ℝ≥0`.

**CONJECTURE (physics reading)**: the record of the whole forms its answers only by adding
its registrations, so the carrier of its answers is zero-sum-free
(`CancellationMeet.RecordCarrierIsZeroSumFree`). A zero-sum-free heat ledger does not supply
this: a clocked computer pays irreversible heat for every write and can still subtract. -/
def ZeroSumFree (M : Type*) [AddMonoid M] : Prop :=
  ∀ a b : M, a + b = 0 → a = 0 ∧ b = 0

/-- In any zero-sum-free additive monoid, no nonzero element admits an additive inverse. -/
theorem no_add_inverse_of_zeroSumFree {M : Type*} [AddMonoid M]
    (hM : ZeroSumFree M) {a : M} (ha : a ≠ 0) :
    ¬ ∃ b : M, a + b = 0 := by
  rintro ⟨b, hab⟩
  exact ha (hM a b hab).1

/-- Zero-sum-freeness is preserved by additive equivalences. -/
theorem zeroSumFree_of_addEquiv {M N : Type*} [AddMonoid M] [AddMonoid N]
    (e : M ≃+ N) (hM : ZeroSumFree M) : ZeroSumFree N := by
  intro a b hab
  have hpre : e.symm a + e.symm b = 0 := by
    rw [← map_add, hab, map_zero]
  obtain ⟨ha, hb⟩ := hM (e.symm a) (e.symm b) hpre
  exact ⟨by simpa using congrArg e ha, by simpa using congrArg e hb⟩

/-- `(ℝ≥0, +)` is zero-sum-free. -/
theorem zeroSumFree_nnreal : ZeroSumFree ℝ≥0 := by
  intro a b hab
  exact add_eq_zero.mp hab

/-- `MaxTropical (WithBot R)` is zero-sum-free for every linearly ordered type `R`. -/
theorem zeroSumFree_maxTropical {R : Type*} [LinearOrder R] :
    ZeroSumFree (MaxTropical (WithBot R)) := by
  intro a b hab
  exact MaxTropical.add_eq_zero_iff.mp hab

/-- `MaxTropical (WithBot R)` is additively idempotent: `a + a = a`. -/
theorem maxTropical_add_self {R : Type*} [LinearOrder R] (a : MaxTropical (WithBot R)) :
    a + a = a :=
  MaxTropical.add_self a

/-- The temperature-`T` positive Boltzmann semiring `BoltzmannSemiring T hT` is zero-sum-free. -/
theorem zeroSumFree_boltzmannSemiring {T : ℝ} (hT : 0 < T) :
    ZeroSumFree (BoltzmannSemiring T hT) :=
  zeroSumFree_of_addEquiv (boltzmannRingEquiv T hT).toAddEquiv zeroSumFree_nnreal

/-- Every nontrivial ring fails to be zero-sum-free, witnessed by `a + (-a) = 0`. -/
theorem not_zeroSumFree_of_nontrivial_ring {R : Type*} [Ring R] [Nontrivial R] :
    ¬ ZeroSumFree R := by
  intro hZ
  have h10 : (1 : R) ≠ 0 := one_ne_zero
  exact h10 (hZ 1 (-1) (add_neg_cancel 1)).1

/-- Any nonzero element `a` in a ring witnesses the failure of `ZeroSumFree`. -/
theorem not_zeroSumFree_of_ring_ne_zero {R : Type*} [Ring R] {a : R} (ha : a ≠ 0) :
    ¬ ZeroSumFree R := by
  intro hZ
  exact ha (hZ a (-a) (add_neg_cancel a)).1

/-- `ℂ` is not zero-sum-free. -/
theorem not_zeroSumFree_complex : ¬ ZeroSumFree ℂ :=
  not_zeroSumFree_of_nontrivial_ring

/-- `ℝ` is not zero-sum-free. -/
theorem not_zeroSumFree_real : ¬ ZeroSumFree ℝ :=
  not_zeroSumFree_of_nontrivial_ring

/-- `MaxTropical (WithBot R)` forms a commutative semiring with tropical addition `max`
(zero `⊥`) and tropical multiplication `+` (unit `0`).
Adapted from `PaperLib.Tropical.instCommSemiringMaxTropicalWithBot`. -/
instance instCommSemiringMaxTropicalWithBot {R : Type*}
    [LinearOrder R] [AddCommMonoid R] [AddLeftMono R] [AddRightMono R] :
    CommSemiring (MaxTropical (WithBot R)) where
  zero_mul _ := MaxTropical.untrop_injective (by simp)
  mul_zero _ := MaxTropical.untrop_injective (by simp)

/-- In `MaxTropical (WithBot ℝ)`, the multiplicative identity `1 = trop (0 : WithBot ℝ)` is
nonzero (`0 ≠ ⊥`). -/
theorem maxTropical_one_ne_zero :
    (1 : MaxTropical (WithBot ℝ)) ≠ 0 := by
  intro h
  have h' := congrArg MaxTropical.untrop h
  simp at h'

/-- Explicit exhibition: in `MaxTropical (WithBot ℝ)`, there is no `x` with `1 + x = 0`. -/
theorem maxTropical_no_neg_one :
    ¬ ∃ x : MaxTropical (WithBot ℝ), (1 : MaxTropical (WithBot ℝ)) + x = 0 :=
  no_add_inverse_of_zeroSumFree zeroSumFree_maxTropical maxTropical_one_ne_zero

/-- More generally, no nonzero element of `MaxTropical (WithBot R)` has an additive inverse.
Adapted from `PaperLib.Tropical.not_exists_add_eq_zero_maxTropical`. -/
theorem not_exists_add_eq_zero_maxTropical {R : Type*} [LinearOrder R]
    {x : MaxTropical (WithBot R)} (hx : x ≠ 0) :
    ¬ ∃ y : MaxTropical (WithBot R), x + y = 0 :=
  no_add_inverse_of_zeroSumFree zeroSumFree_maxTropical hx

/-- The real max-plus matrix product `maxPlusMatMul` agrees entrywise with standard `Matrix`
multiplication over the commutative semiring `MaxTropical (WithBot ℝ)`. -/
theorem maxPlusMatMul_eq_maxTropical_mul {m n p : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    MaxTropical.trop ((maxPlusMatMul hn A B i j : ℝ) : WithBot ℝ) =
      ((Matrix.of fun r s ↦ MaxTropical.trop ((A r s : ℝ) : WithBot ℝ)) *
       (Matrix.of fun r s ↦ MaxTropical.trop ((B r s : ℝ) : WithBot ℝ))) i j := by
  simp only [maxPlusMatMul, finMax, Matrix.of_apply, Matrix.mul_apply]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∀ (s : Finset (Fin n)) (hs : s.Nonempty) (f : Fin n → ℝ),
      MaxTropical.trop ((s.sup' hs f : ℝ) : WithBot ℝ) =
        ∑ k ∈ s, MaxTropical.trop ((f k : ℝ) : WithBot ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _ f
      by_cases hs : s.Nonempty
      · rw [Finset.sup'_insert hs, Finset.sum_insert ha, ← ih hs f]
        apply MaxTropical.untrop_injective
        simp
      · rcases Finset.not_nonempty_iff_eq_empty.mp hs with rfl
        simp
  rw [hsum Finset.univ hne (fun k ↦ A i k + B k j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply MaxTropical.untrop_injective
  simp [WithBot.coe_add]

/-! ### A `2 × 2` ring identity and its use of subtraction -/

/-- Strassen's 7-product algorithm for multiplying two `2 × 2` matrices over a commutative ring `R`.
Ported from `PaperLib.Matrix.strassenMul`
(`PaperLib/LinearAlgebra/Matrix/BilinearTensor/Strassen.lean`). -/
def strassenMul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  let f1 := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
  let f2 := (A 1 0 + A 1 1) * B 0 0
  let f3 := A 0 0 * (B 0 1 - B 1 1)
  let f4 := A 1 1 * (B 1 0 - B 0 0)
  let f5 := (A 0 0 + A 0 1) * B 1 1
  let f6 := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
  let f7 := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => f1 + f4 - f5 + f7
    | ⟨0, _⟩, ⟨1, _⟩ => f3 + f5
    | ⟨1, _⟩, ⟨0, _⟩ => f2 + f4
    | ⟨1, _⟩, ⟨1, _⟩ => f1 - f2 + f3 + f6

/-- Strassen's 7-product `2 × 2` multiplication equals standard matrix multiplication `A * B`.
Ported from `PaperLib.Matrix.strassenMul_eq_mul`
(`PaperLib/LinearAlgebra/Matrix/BilinearTensor/Strassen.lean`). -/
theorem strassenMul_eq_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    strassenMul A B = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [strassenMul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- No nontrivial zero-sum-free semiring admits an operation `neg : S → S` satisfying
`∀ a, a + neg a = 0`. This prevents interpreting the subtractions in `strassenMul`
as addition of inverses in such a semiring. -/
theorem no_add_inverse_op_of_zeroSumFree {S : Type*} [Semiring S] [Nontrivial S]
    (hZ : ZeroSumFree S) :
    ¬ ∃ neg : S → S, ∀ a : S, a + neg a = 0 := by
  rintro ⟨neg, hneg⟩
  exact no_add_inverse_of_zeroSumFree hZ (one_ne_zero : (1 : S) ≠ 0) ⟨neg 1, hneg 1⟩

/-- Specialization to the tropical limit carrier `MaxTropical (WithBot ℝ)`: no additive-inverse
operation exists, so Strassen's formulas are unavailable. -/
theorem maxTropical_no_add_inverse_op :
    ¬ ∃ neg : MaxTropical (WithBot ℝ) → MaxTropical (WithBot ℝ), ∀ a, a + neg a = 0 := by
  rintro ⟨neg, hneg⟩
  exact maxTropical_no_neg_one ⟨neg 1, hneg 1⟩

/-! ### Conditional work and communication bounds -/

/-- The operation signature consists of associative addition and arbitrary multiplication.
Even a ring supplies such operations. The structure imposes no restriction on additive
inverses, algorithms or the amount of work performed. -/
structure StoutNoCancellationCarrier (α : Type*) where
  /-- Associative addition operation. -/
  opAdd : α → α → α
  /-- Arbitrary multiplication operation. -/
  opMul : α → α → α
  /-- The only required law is associativity of `opAdd`. -/
  opAdd_assoc : ∀ a b c : α, opAdd (opAdd a b) c = opAdd a (opAdd b c)

/-- The tropical operations supply the required signature. -/
def maxTropicalStoutCarrier : StoutNoCancellationCarrier (MaxTropical (WithBot ℝ)) where
  opAdd := (· + ·)
  opMul := (· * ·)
  opAdd_assoc := add_assoc

/-- On real numbers take `max` as addition and `+` as multiplication. -/
def realMaxPlusStoutCarrier : StoutNoCancellationCarrier ℝ where
  opAdd := max
  opMul := (· + ·)
  opAdd_assoc := max_assoc

/-- The operations of `BoltzmannSemiring T hT` supply the required signature. -/
def boltzmannStoutCarrier (T : ℝ) (hT : 0 < T) :
    StoutNoCancellationCarrier (BoltzmannSemiring T hT) where
  opAdd := (· + ·)
  opMul := (· * ·)
  opAdd_assoc := add_assoc

/-- The usual operations on `ℝ≥0` supply the required signature. -/
def nnrealStoutCarrier : StoutNoCancellationCarrier ℝ≥0 where
  opAdd := (· + ·)
  opMul := (· * ·)
  opAdd_assoc := add_assoc

/-- Assuming cubic work `n³ ≤ T V b` and a 3D light-cone bound `V ≤ c T³`,
the time satisfies `T ≥ (c b)^(−1/4) n^(3/4)`. -/
theorem stout_time_lower_bound_three_fourths
    {n T V b c : ℝ} (hn : 0 < n) (hT : 0 < T) (hb : 0 < b) (hc : 0 < c)
    (hWork : n ^ (3 : ℝ) ≤ T * V * b) (hCone : V ≤ c * T ^ (3 : ℝ)) :
    (c * b) ^ (-(1 / 4 : ℝ)) * n ^ (3 / 4 : ℝ) ≤ T := by
  have hcb : 0 < c * b := mul_pos hc hb
  have hT4 : n ^ (3 : ℝ) ≤ (c * b) * T ^ (4 : ℝ) := by
    calc
      n ^ (3 : ℝ) ≤ T * V * b := hWork
      _ ≤ T * (c * T ^ (3 : ℝ)) * b := by
        gcongr
      _ = (c * b) * (T ^ (1 : ℝ) * T ^ (3 : ℝ)) := by
        rw [Real.rpow_one]; ring
      _ = (c * b) * T ^ (4 : ℝ) := by
        rw [← Real.rpow_add hT]; norm_num
  have hdiv : n ^ (3 : ℝ) / (c * b) ≤ T ^ (4 : ℝ) :=
    (div_le_iff₀ hcb).mpr (by simpa [mul_comm] using hT4)
  have hrpow := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hn.le _) hcb.le) hdiv
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_mul hT.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  have hlhs :
      (n ^ (3 : ℝ) / (c * b)) ^ (1 / 4 : ℝ) =
        (c * b) ^ (-(1 / 4 : ℝ)) * n ^ (3 / 4 : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hn.le _) (inv_nonneg.mpr hcb.le),
      ← Real.rpow_mul hn.le, Real.inv_rpow hcb.le, ← Real.rpow_neg hcb.le, mul_comm]
    norm_num
  linarith

/-- Assuming `n³ ≤ T V b` and a time cap `T ≤ k n^(3/4)`, the volume satisfies
`V ≥ (k b)⁻¹ n^(9/4)`. -/
theorem stout_volume_lower_bound_nine_fourths
    {n T V b k : ℝ} (hn : 0 < n) (hV : 0 ≤ V) (hb : 0 < b) (hk : 0 < k)
    (hWork : n ^ (3 : ℝ) ≤ T * V * b) (hTime : T ≤ k * n ^ (3 / 4 : ℝ)) :
    (k * b)⁻¹ * n ^ (9 / 4 : ℝ) ≤ V := by
  have hkb : 0 < k * b := mul_pos hk hb
  have hVbound : n ^ (3 : ℝ) ≤ (k * b) * n ^ (3 / 4 : ℝ) * V := by
    calc
      n ^ (3 : ℝ) ≤ T * V * b := hWork
      _ ≤ (k * n ^ (3 / 4 : ℝ)) * V * b := by
        gcongr
      _ = (k * b) * n ^ (3 / 4 : ℝ) * V := by ring
  have hsplit : n ^ (3 : ℝ) = n ^ (3 / 4 : ℝ) * n ^ (9 / 4 : ℝ) := by
    rw [← Real.rpow_add hn]; norm_num
  rw [hsplit] at hVbound
  have hn34 : 0 < n ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hn _
  have hcancel : n ^ (9 / 4 : ℝ) ≤ (k * b) * V := by
    nlinarith [hVbound, hn34]
  calc
    (k * b)⁻¹ * n ^ (9 / 4 : ℝ) ≤ (k * b)⁻¹ * ((k * b) * V) :=
      mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hkb.le)
    _ = V := by field_simp [hkb.ne']

/-- For positive real `n` the powers `T = n^(3/4)` and `V = n^(9/4)` saturate
the normalized packing equations `V T = n³` and `V = T³`. -/
theorem normalized_light_cone_packing_equalities {n : ℝ} (hn : 0 < n) :
    let T := n ^ (3 / 4 : ℝ)
    let V := n ^ (9 / 4 : ℝ)
    V * T = n ^ (3 : ℝ) ∧ V = T ^ (3 : ℝ) := by
  dsimp only
  constructor
  · rw [← Real.rpow_add hn]; norm_num
  · rw [← Real.rpow_mul hn.le]; norm_num

@[deprecated normalized_light_cone_packing_equalities (since := "2026-12-12")]
alias stout_light_cone_optimum := normalized_light_cone_packing_equalities

/-- General `d`-dimensional light-cone packing for cubic no-cancellation work (`d > 0`):
`n^3 ≤ T * V * b` and `V ≤ c * T^d` force `T ≥ (c * b)^(-1/(d+1)) * n^(3/(d+1))`, and any
layout achieving `T ≤ k * n^(3/(d+1))` requires spatial volume
`V ≥ (k * b)⁻¹ * n^(3*d/(d+1))`. At `d = 3`, this recovers `3/4` and `9/4`. -/
theorem stout_general_dim_packing
    {d n T V b c k : ℝ} (hd : 0 < d) (hn : 0 < n) (hT : 0 < T) (hV : 0 ≤ V)
    (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (hWork : n ^ (3 : ℝ) ≤ T * V * b) (hCone : V ≤ c * T ^ d)
    (hTime : T ≤ k * n ^ (3 / (d + 1) : ℝ)) :
    (c * b) ^ (-(1 / (d + 1) : ℝ)) * n ^ (3 / (d + 1) : ℝ) ≤ T ∧
      (k * b)⁻¹ * n ^ (3 * d / (d + 1) : ℝ) ≤ V := by
  have hd1 : 0 < d + 1 := by linarith
  have hcb : 0 < c * b := mul_pos hc hb
  have hkb : 0 < k * b := mul_pos hk hb
  constructor
  · have hTd1 : n ^ (3 : ℝ) ≤ (c * b) * T ^ (d + 1) := by
      calc
        n ^ (3 : ℝ) ≤ T * V * b := hWork
        _ ≤ T * (c * T ^ d) * b := by gcongr
        _ = (c * b) * (T ^ d * T ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (c * b) * T ^ (d + 1) := by rw [← Real.rpow_add hT]
    have hdiv : n ^ (3 : ℝ) / (c * b) ≤ T ^ (d + 1) :=
      (div_le_iff₀ hcb).mpr (by simpa [mul_comm] using hTd1)
    have hrpow := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hn.le _) hcb.le) hdiv
      (by positivity : (0 : ℝ) ≤ 1 / (d + 1))
    rw [← Real.rpow_mul hT.le, mul_one_div_cancel hd1.ne', Real.rpow_one] at hrpow
    have hlhs :
        (n ^ (3 : ℝ) / (c * b)) ^ (1 / (d + 1) : ℝ) =
          (c * b) ^ (-(1 / (d + 1) : ℝ)) * n ^ (3 / (d + 1) : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hn.le _) (inv_nonneg.mpr hcb.le),
        ← Real.rpow_mul hn.le, Real.inv_rpow hcb.le, ← Real.rpow_neg hcb.le, mul_comm,
        mul_one_div]
    linarith
  · have hVbound : n ^ (3 : ℝ) ≤ (k * b) * n ^ (3 / (d + 1) : ℝ) * V := by
      calc
        n ^ (3 : ℝ) ≤ T * V * b := hWork
        _ ≤ (k * n ^ (3 / (d + 1) : ℝ)) * V * b := by gcongr
        _ = (k * b) * n ^ (3 / (d + 1) : ℝ) * V := by ring
    have hexp : (3 : ℝ) = 3 / (d + 1) + 3 * d / (d + 1) := by
      field_simp [hd1.ne']
      ring
    have hsplit : n ^ (3 : ℝ) = n ^ (3 / (d + 1) : ℝ) * n ^ (3 * d / (d + 1) : ℝ) := by
      rw [← Real.rpow_add hn, ← hexp]
    rw [hsplit] at hVbound
    have hpos : 0 < n ^ (3 / (d + 1) : ℝ) := Real.rpow_pos_of_pos hn _
    have hcancel : n ^ (3 * d / (d + 1) : ℝ) ≤ (k * b) * V := by
      nlinarith [hVbound, hpos]
    calc
      (k * b)⁻¹ * n ^ (3 * d / (d + 1) : ℝ) ≤ (k * b)⁻¹ * ((k * b) * V) :=
        mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hkb.le)
      _ = V := by field_simp [hkb.ne']

/-- The communication assumption `n² ≤ c T³` gives the lower bound
`T ≥ c^(−1/3) n^(2/3)`. Attainment is a separate question. -/
theorem gentleman_communication_lower_bound
    {n T c : ℝ} (hn : 0 < n) (hT : 0 < T) (hc : 0 < c)
    (hComm : n ^ (2 : ℝ) ≤ c * T ^ (3 : ℝ)) :
    c ^ (-(1 / 3 : ℝ)) * n ^ (2 / 3 : ℝ) ≤ T := by
  have hdiv : n ^ (2 : ℝ) / c ≤ T ^ (3 : ℝ) :=
    (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hComm)
  have hrpow := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hn.le _) hc.le) hdiv
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul hT.le, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  have hlhs : (n ^ (2 : ℝ) / c) ^ (1 / 3 : ℝ) = c ^ (-(1 / 3 : ℝ)) * n ^ (2 / 3 : ℝ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg hn.le _) (inv_nonneg.mpr hc.le),
      ← Real.rpow_mul hn.le, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, mul_comm]
    norm_num
  linarith

/-- For `n > 1` compare the powers of `n` in the communication and cubic-work bounds.
This comparison is independent of any implementation. -/
theorem gentleman_strictly_below_stout {n : ℝ} (hn : 1 < n) :
    (2 : ℝ) / 3 < 3 / 4 ∧
      n ^ (2 / 3 : ℝ) < n ^ (3 / 4 : ℝ) ∧
      n ^ (2 : ℝ) < n ^ (9 / 4 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)

/-- The tropical carrier is zero-sum-free and additively idempotent, and `1` has no
additive inverse. Separately, the time lower bound follows from `hWork` and `hCone`,
and the volume lower bound follows from `hWork` and `hTime`. These three packing
assumptions are supplied independently of the algebraic properties. -/
theorem dequantised_layout_bounds
    {n T V b c k : ℝ} (hn : 0 < n) (hT : 0 < T) (hV : 0 ≤ V)
    (hb : 0 < b) (hc : 0 < c) (hk : 0 < k)
    (hWork : n ^ (3 : ℝ) ≤ T * V * b) (hCone : V ≤ c * T ^ (3 : ℝ))
    (hTime : T ≤ k * n ^ (3 / 4 : ℝ)) :
    ZeroSumFree (MaxTropical (WithBot ℝ)) ∧
      (∀ a : MaxTropical (WithBot ℝ), a + a = a) ∧
      (¬ ∃ x : MaxTropical (WithBot ℝ), (1 : MaxTropical (WithBot ℝ)) + x = 0) ∧
      (c * b) ^ (-(1 / 4 : ℝ)) * n ^ (3 / 4 : ℝ) ≤ T ∧
      (k * b)⁻¹ * n ^ (9 / 4 : ℝ) ≤ V :=
  ⟨zeroSumFree_maxTropical,
   maxTropical_add_self,
   maxTropical_no_neg_one,
   stout_time_lower_bound_three_fourths hn hT hb hc hWork hCone,
   stout_volume_lower_bound_nine_fourths hn hV hb hk hWork hTime⟩

end NoCancellation

/-! ## Section 4. Complex phase cancellation

For `ħ ≠ 0`, shifting the action by `π ħ` produces a pair of nonzero weights with sum
zero. This finite identity proves failure of `ZeroSumFree ℂ`. No stationary-phase
limit as `ħ → 0` is established here. -/

section QuantumPhases

/-- Complex Feynman path weight `exp(i * S / ħ)` with real action `S` and Planck constant `ħ`. -/
def phaseWeight (S hbar : ℝ) : ℂ :=
  Complex.exp (((S / hbar : ℝ) : ℂ) * Complex.I)

/-- Every complex path weight `exp(i S / ħ)` has unit modulus `‖phaseWeight S hbar‖ = 1`. -/
theorem norm_phaseWeight (S hbar : ℝ) : ‖phaseWeight S hbar‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (S / hbar)

/-- Every complex path weight is nonzero. -/
theorem phaseWeight_ne_zero (S hbar : ℝ) : phaseWeight S hbar ≠ 0 := by
  intro h
  have h1 := norm_phaseWeight S hbar
  rw [h, norm_zero] at h1
  norm_num at h1

/-- For `ħ ≠ 0`, shifting the action by `π ħ` flips the sign of the path weight,
`exp(i (S + π ħ) / ħ) = -exp(i S / ħ)`. -/
theorem phaseWeight_opposite_phase (S : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    phaseWeight (S + Real.pi * hbar) hbar = -phaseWeight S hbar := by
  simp only [phaseWeight]
  have hdiv : (S + Real.pi * hbar) / hbar = S / hbar + Real.pi := by
    field_simp [hhbar]
  rw [hdiv, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Explicit phase-cancellation witness: for any action `S` and `ħ ≠ 0`, the two paths
`phaseWeight S hbar` and `phaseWeight (S + π ħ) hbar` have equal nonzero modulus (`= 1`) and
sum to `0`. -/
theorem phase_cancellation_exhibit (S : ℝ) {hbar : ℝ} (hhbar : hbar ≠ 0) :
    ‖phaseWeight S hbar‖ = ‖phaseWeight (S + Real.pi * hbar) hbar‖ ∧
      phaseWeight S hbar ≠ 0 ∧
      phaseWeight (S + Real.pi * hbar) hbar ≠ 0 ∧
      phaseWeight S hbar + phaseWeight (S + Real.pi * hbar) hbar = 0 := by
  refine ⟨by rw [norm_phaseWeight, norm_phaseWeight],
    phaseWeight_ne_zero S hbar,
    phaseWeight_ne_zero (S + Real.pi * hbar) hbar, ?_⟩
  rw [phaseWeight_opposite_phase S hhbar, add_neg_cancel]

/-- Arbitrary-amplitude phase cancellation: for any `r > 0` and phase `θ : ℝ`, the two complex
amplitudes `r * exp(i θ)` and `r * exp(i (θ + π))` both have modulus `r > 0` and sum to `0`. -/
theorem scaled_phase_cancellation_exhibit {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let w₁ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let w₂ : ℂ := (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)
    ‖w₁‖ = r ∧ ‖w₂‖ = r ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₁ + w₂ = 0 := by
  dsimp only
  have h1 : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : ‖(r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hne1 : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hne2 : (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith
  have hsum :
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (r : ℂ) * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  exact ⟨h1, h2, hne1, hne2, hsum⟩

/-- Phase cancellation directly refutes `ZeroSumFree ℂ`: the complex amplitude carrier is a ring
with genuine destructive interference. -/
theorem not_zeroSumFree_complex_from_phases : ¬ ZeroSumFree ℂ := by
  intro hZ
  obtain ⟨_, hne1, _, hsum⟩ := phase_cancellation_exhibit 0 (one_ne_zero : (1 : ℝ) ≠ 0)
  exact hne1 (hZ _ _ hsum).1

end QuantumPhases

/-! ## Section 5: Countermodels -/

section Countermodels

/-- Countermodel 1a (fixed `T > 0` does not equal `max` when two entries tie):
`lse T ![a, a] = a + T * log 2`, which strictly exceeds `max(a, a) = a`. -/
theorem countermodel_fixed_temp_strict_gap_pair (a : ℝ) {T : ℝ} (hT : 0 < T) :
    lse T ![a, a] = a + T * Real.log 2 ∧
      finMax (by norm_num : 1 ≤ 2) ![a, a] < lse T ![a, a] := by
  have heq : lse T ![a, a] = a + T * Real.log 2 := by
    rw [lse_two_eq_lseAdd, lseAdd]
    have hsum : Real.exp (a / T) + Real.exp (a / T) = 2 * Real.exp (a / T) := by ring
    rw [hsum, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, mul_add,
      mul_div_cancel₀ _ hT.ne', add_comm]
  have hmax : finMax (by norm_num : 1 ≤ 2) ![a, a] = a := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp
    · exact le_finMax (by norm_num : 1 ≤ 2) ![a, a] 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨heq, by rw [heq, hmax]; nlinarith⟩

/-- Countermodel 1b (general `n ≥ 2` tie): on a constant vector `fun _ : Fin n ↦ a`,
`lse T` hits the upper envelope `a + T * log n` with strict gap `T * log n > 0` above `max`. -/
theorem countermodel_fixed_temp_strict_gap_const {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {T : ℝ}
    (hT : 0 < T) :
    lse T (fun _ : Fin n ↦ a) = a + T * Real.log n ∧
      finMax (le_trans (by norm_num : 1 ≤ 2) hn) (fun _ : Fin n ↦ a) <
        lse T (fun _ : Fin n ↦ a) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ 2) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hn)
  have heq : lse T (fun _ : Fin n ↦ a) = a + T * Real.log n := by
    simp only [lse, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
      mul_div_cancel₀ _ hT.ne', add_comm]
  have hmax : finMax hn1 (fun _ : Fin n ↦ a) = a := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
    · exact le_finMax hn1 (fun _ : Fin n ↦ a) ⟨0, hn1⟩
  have hlogn : 0 < Real.log n := Real.log_pos hn_gt1
  exact ⟨heq, by rw [heq, hmax]; nlinarith⟩

/-- Countermodel 1c (matrix strict gap at fixed `T > 0`): for constant `2 × 2` matrices,
`lseMatMul T A B` strictly exceeds `maxPlusMatMul` at every entry by `T * log 2`. -/
theorem countermodel_fixed_temp_matmul_strict_gap (a b : ℝ) {T : ℝ} (hT : 0 < T)
    (i j : Fin 2) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ a
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ b
    lseMatMul T A B i j = (a + b) + T * Real.log 2 ∧
      maxPlusMatMul (by norm_num : 1 ≤ 2) A B i j < lseMatMul T A B i j := by
  dsimp only [lseMatMul, maxPlusMatMul, Matrix.of_apply]
  have hfun : (fun _ : Fin 2 ↦ a + b) = ![a + b, a + b] := by
    ext k; fin_cases k <;> rfl
  rw [hfun]
  exact countermodel_fixed_temp_strict_gap_pair (a + b) hT

/-- Over `ℂ` the ring formula gives the matrix product. Its seven products are visible
as `f1` through `f7` in `strassenMul`. The independent arithmetic check `7 < 8` does
not count operations. The other conjuncts compare additive inverses in `ℂ` and max-plus. -/
theorem countermodel_ring_identity_and_zeroSumFree (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    strassenMul A B = A * B ∧
      (7 : ℕ) < 8 ∧
      ¬ ZeroSumFree ℂ ∧
      ZeroSumFree (MaxTropical (WithBot ℝ)) ∧
      ¬ ∃ x : MaxTropical (WithBot ℝ), (1 : MaxTropical (WithBot ℝ)) + x = 0 :=
  ⟨strassenMul_eq_mul A B, by norm_num, not_zeroSumFree_complex,
    zeroSumFree_maxTropical, maxTropical_no_neg_one⟩

@[deprecated countermodel_ring_identity_and_zeroSumFree (since := "2026-12-12")]
alias countermodel_ring_strassen_seven_muls := countermodel_ring_identity_and_zeroSumFree

end Countermodels

end

end Unification.Dequantization

-- Axiom audit for every theorem in Unification.Dequantization
#print axioms Unification.Dequantization.le_finMax
#print axioms Unification.Dequantization.exists_eq_finMax
#print axioms Unification.Dequantization.sum_exp_div_pos
#print axioms Unification.Dequantization.finMax_le_lse
#print axioms Unification.Dequantization.lse_le_finMax_add_mul_log
#print axioms Unification.Dequantization.lse_bounds
#print axioms Unification.Dequantization.abs_lse_sub_finMax_le
#print axioms Unification.Dequantization.tendsto_lse_finMax
#print axioms Unification.Dequantization.lseMatMul_bounds
#print axioms Unification.Dequantization.lseMatMul_uniform_error
#print axioms Unification.Dequantization.tendsto_lseMatMul_entrywise
#print axioms Unification.Dequantization.expDivMat_lseMatMul
#print axioms Unification.Dequantization.lse_two_eq_lseAdd
#print axioms Unification.Dequantization.exp_lseAdd_div
#print axioms Unification.Dequantization.exp_add_div
#print axioms Unification.Dequantization.boltzmannPosEquiv_lseAdd
#print axioms Unification.Dequantization.boltzmannPosEquiv_add
#print axioms Unification.Dequantization.lseAdd_comm
#print axioms Unification.Dequantization.lseAdd_assoc
#print axioms Unification.Dequantization.add_lseAdd_left
#print axioms Unification.Dequantization.add_lseAdd_right
#print axioms Unification.Dequantization.boltzmannExp_bot
#print axioms Unification.Dequantization.boltzmannExp_coe
#print axioms Unification.Dequantization.boltzmannExp_nonneg
#print axioms Unification.Dequantization.boltzmannLog_of_nonpos
#print axioms Unification.Dequantization.boltzmannLog_of_pos
#print axioms Unification.Dequantization.boltzmannAdd_coe_coe
#print axioms Unification.Dequantization.boltzmannToNNReal_ofNNReal
#print axioms Unification.Dequantization.boltzmannOfNNReal_toNNReal
#print axioms Unification.Dequantization.no_add_inverse_of_zeroSumFree
#print axioms Unification.Dequantization.zeroSumFree_of_addEquiv
#print axioms Unification.Dequantization.zeroSumFree_nnreal
#print axioms Unification.Dequantization.zeroSumFree_maxTropical
#print axioms Unification.Dequantization.maxTropical_add_self
#print axioms Unification.Dequantization.zeroSumFree_boltzmannSemiring
#print axioms Unification.Dequantization.not_zeroSumFree_of_nontrivial_ring
#print axioms Unification.Dequantization.not_zeroSumFree_of_ring_ne_zero
#print axioms Unification.Dequantization.not_zeroSumFree_complex
#print axioms Unification.Dequantization.not_zeroSumFree_real
#print axioms Unification.Dequantization.maxTropical_one_ne_zero
#print axioms Unification.Dequantization.maxTropical_no_neg_one
#print axioms Unification.Dequantization.not_exists_add_eq_zero_maxTropical
#print axioms Unification.Dequantization.maxPlusMatMul_eq_maxTropical_mul
#print axioms Unification.Dequantization.strassenMul_eq_mul
#print axioms Unification.Dequantization.no_add_inverse_op_of_zeroSumFree
#print axioms Unification.Dequantization.maxTropical_no_add_inverse_op
#print axioms Unification.Dequantization.stout_time_lower_bound_three_fourths
#print axioms Unification.Dequantization.stout_volume_lower_bound_nine_fourths
#print axioms Unification.Dequantization.normalized_light_cone_packing_equalities
#print axioms Unification.Dequantization.stout_general_dim_packing
#print axioms Unification.Dequantization.gentleman_communication_lower_bound
#print axioms Unification.Dequantization.gentleman_strictly_below_stout
#print axioms Unification.Dequantization.dequantised_layout_bounds
#print axioms Unification.Dequantization.norm_phaseWeight
#print axioms Unification.Dequantization.phaseWeight_ne_zero
#print axioms Unification.Dequantization.phaseWeight_opposite_phase
#print axioms Unification.Dequantization.phase_cancellation_exhibit
#print axioms Unification.Dequantization.scaled_phase_cancellation_exhibit
#print axioms Unification.Dequantization.not_zeroSumFree_complex_from_phases
#print axioms Unification.Dequantization.countermodel_fixed_temp_strict_gap_pair
#print axioms Unification.Dequantization.countermodel_fixed_temp_strict_gap_const
#print axioms Unification.Dequantization.countermodel_fixed_temp_matmul_strict_gap
#print axioms Unification.Dequantization.countermodel_ring_identity_and_zeroSumFree
