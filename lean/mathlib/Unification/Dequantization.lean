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
# Maslov Dequantisation, Zero-Sum-Freeness, and the No-Cancellation `9/4` Exponent

This module formalises the algebraic transition from finite-temperature Boltzmann weights
(and complex quantum amplitudes) to the max-plus tropical semiring via Maslov dequantisation,
and separates zero-sum-free carriers (where cancellation is impossible and Stout's no-cancellation
3-space `9/4` / `3/4` matrix-multiplication geometry applies) from ring carriers (where additive
inverses enable Strassen-type subtraction schemes and 3-space time drops to Gentleman's `n^(2/3)`
communication bound).

## Contents

1. **Log-sum-exp at temperature `T` (`lse`, `lseMatMul`)**:
   For `a : Fin n → ℝ`, `n ≥ 1`, `T > 0`, proves
   `max_i a_i ≤ lse T a ≤ max_i a_i + T * Real.log n`, hence
   `lse T a → max_i a_i` as `T → 0+` (`nhdsWithin 0 (Set.Ioi 0)`).
   In matrix form, `(lseMatMul T A B) i j = lse T (fun k ↦ A i k + B k j)` converges entrywise
   to the max-plus (tropical) matrix product `maxPlusMatMul`, uniformly with error `≤ T * log n`.
2. **Exponential conjugacy & Maslov dequantisation (`expDivMat`, `lseAdd`, `BoltzmannSemiring`)**:
   Proves `expDivMat T (lseMatMul T A B) = expDivMat T A * expDivMat T B`: at `T > 0`, log-sum-exp
   matrix multiplication is conjugate to ordinary matrix multiplication on positive Boltzmann
   weights, and `T → 0+` is Maslov dequantisation. Proves `(ℝ, lseAdd T, +)` satisfies
   associativity, commutativity, and distributivity via the bijection `x ↦ exp(x / T)` onto
   `(ℝ_{>0}, +, *)`, and extends this on `WithBot ℝ` to a commutative semiring isomorphism
   `boltzmannRingEquiv : ℝ≥0 ≃+* BoltzmannSemiring T hT`.
3. **No cancellation (`ZeroSumFree`), Strassen obstruction, and Stout's `9/4` layout**:
   Defines `ZeroSumFree M` (`a + b = 0 → a = 0 ∧ b = 0`) and proves:
   - `ℝ≥0`, `MaxTropical (WithBot R)` (which is also idempotent: `a + a = a`), and
     `BoltzmannSemiring T hT` are `ZeroSumFree`;
   - `ℂ`, `ℝ`, and every nontrivial ring are **not** `ZeroSumFree`.
   Ports Strassen's 7-multiplication `2 × 2` matrix identity (`strassenMul_eq_mul`) for any
   `[CommRing R]` and proves that additive inverses — and hence Strassen's subtraction formulas —
   are unavailable in any nontrivial `ZeroSumFree` semiring (explicitly, in `MaxTropical (WithBot ℝ)`,
   there is no `x` with `1 + x = 0`).
   Derives Stout's no-cancellation 3-space packing law (`n^3 ≤ T * V * b` with light-cone bound
   `V ≤ c * T^3` forces `T = Ω(n^(3/4))` and at optimal time `V = Ω(n^(9/4))`, with exact optimum
   `T = n^(3/4)`, `V = n^(9/4)`), generalizes to `d` space dimensions (`3/(d+1)` and `3d/(d+1)`),
   and contrasts with Gentleman's communication bound `T = Ω(n^(2/3))` for ring carriers.
   *(Composes directly with `Unification.MeshBridge`.)*
4. **Phases restore cancellation (`phaseWeight`, `phase_cancellation_exhibit`)**:
   With complex path weights `exp(i S / ħ)`, two paths of equal modulus `‖·‖ = 1` and opposite
   phase (`S` and `S + π ħ`) sum to `0`, directly witnessing `¬ ZeroSumFree ℂ`.
   Both the classical stationary-phase limit `ħ → 0` and the zero-temperature limit `T → 0+`
   eliminate destructive phase cancellation and land in the zero-sum-free tropical semiring.
5. **Countermodels**:
   - Fixed `T > 0` strictly exceeds `max` whenever two entries tie:
     `lse T ![a, a] = a + T * log 2 > a` (and `a + T * log n` for `n ≥ 2` equal entries, and
     likewise for `lseMatMul`).
   - A ring carrier (`ℂ`, `ℝ`) admits Strassen's 7-multiplication `2 × 2` scheme (`7 < 8`),
     which relies on additive inverses (`-1`).

## Physics Identifications (CONJECTURE)

- **CONJECTURE**: *Registered records are zero-sum-free: a crossing cannot be un-written by a
  later subtraction.* Accordingly, the 4D record computes over a zero-sum-free semiring, whereas
  the reversible unregistered whole carries complex phases (interference = cancellation) and
  computes over a ring.
- **CONJECTURE**: *`9/4` is the exponent of dequantised computation in 3+1 dimensions* (optimal
  spatial volume `V = n^(9/4)` and time `T = n^(3/4)` for cubic no-cancellation matrix
  multiplication under a 3D causal light cone, matching Kolmogorov's `Re^(9/4)` cells and
  `Re^(3/4)` crossing ticks; algebraic ring `ω` bounds remain a separate ring-level question).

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

/-! ### Complete positive Boltzmann semiring on `WithBot ℝ` (isomorphic to `ℝ≥0`)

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

/-! ## Section 3: Zero-Sum-Freeness, No Cancellation, Strassen Obstruction, and Stout's `9/4` -/

section NoCancellation

/-- An additive monoid `M` is *zero-sum-free* (no additive cancellation) if `a + b = 0` implies
both `a = 0` and `b = 0`.

**CONJECTURE (physics reading)**: Registered records are zero-sum-free: a crossing cannot be
un-written by a later subtraction. -/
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

/-! ### Ported Strassen `2 × 2` Identity and Unavailability in Zero-Sum-Free Carriers -/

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

/-- No nontrivial zero-sum-free semiring admits an additive-inverse operation `neg : S → S` with
`∀ a, a + neg a = 0`. Consequently, subtraction-based bilinear schemes such as Strassen's
`strassenMul` (which require `B 0 1 - B 1 1`, `B 1 0 - B 0 0`, `A 1 0 - A 0 0`, `A 0 1 - A 1 1`,
and `-f5`, `-f2`) cannot be defined over any nontrivial zero-sum-free carrier. -/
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

/-! ### Stout's No-Cancellation Model and the `9/4` vs Gentleman `2/3` Packing Laws -/

/-- A carrier inside Stout's polymorphic no-cancellation matrix-multiplication model
(Q. F. Stout, arXiv:2412.14441, `AlgebraicMesh3D`): any carrier equipped with an associative
addition `opAdd` and an arbitrary multiplication `opMul`, with no subtraction. -/
structure StoutNoCancellationCarrier (α : Type*) where
  /-- Associative addition operation. -/
  opAdd : α → α → α
  /-- Arbitrary multiplication operation. -/
  opMul : α → α → α
  /-- Associativity of `opAdd` (the only algebraic law used by Stout's Theorem 1). -/
  opAdd_assoc : ∀ a b c : α, opAdd (opAdd a b) c = opAdd a (opAdd b c)

/-- The tropical limit carrier `MaxTropical (WithBot ℝ)` lies in Stout's no-cancellation model. -/
def maxTropicalStoutCarrier : StoutNoCancellationCarrier (MaxTropical (WithBot ℝ)) where
  opAdd := (· + ·)
  opMul := (· * ·)
  opAdd_assoc := add_assoc

/-- The real max-plus algebra `(ℝ, max, +)` lies in Stout's no-cancellation model. -/
def realMaxPlusStoutCarrier : StoutNoCancellationCarrier ℝ where
  opAdd := max
  opMul := (· + ·)
  opAdd_assoc := max_assoc

/-- The finite-temperature Boltzmann semiring `BoltzmannSemiring T hT` lies in Stout's
no-cancellation model. -/
def boltzmannStoutCarrier (T : ℝ) (hT : 0 < T) :
    StoutNoCancellationCarrier (BoltzmannSemiring T hT) where
  opAdd := (· + ·)
  opMul := (· * ·)
  opAdd_assoc := add_assoc

/-- `(ℝ≥0, +, *)` lies in Stout's no-cancellation model. -/
def nnrealStoutCarrier : StoutNoCancellationCarrier ℝ≥0 where
  opAdd := (· + ·)
  opMul := (· * ·)
  opAdd_assoc := add_assoc

/-- Stout's 3-space light-cone time lower bound (cf. Stout arXiv:2412.14441, Theorem 1 /
`generalMatMul_linear_speedup_lower_bound_3D` & `generalMatMul_universal_lower_bound_3D`):
from cubic no-cancellation work `n^3 ≤ T * V * b` and 3D light-cone volume `V ≤ c * T^3`,
time satisfies `T ≥ (c * b)^(-1/4) * n^(3/4)`. -/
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

/-- Stout's 3-space volume lower bound at optimal time:
from `n^3 ≤ T * V * b` and optimal wall-clock time `T ≤ k * n^(3/4)`, spatial volume satisfies
`V ≥ (k * b)⁻¹ * n^(9/4)`.

**CONJECTURE (physics reading)**: `9/4` is the exponent of dequantised computation in 3+1
dimensions. -/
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

/-- Exact 3-space light-cone optimum: `T = n^(3/4)` and `V = n^(9/4)` saturate both `V * T = n^3`
and `V = T^3`. -/
theorem stout_light_cone_optimum {n : ℝ} (hn : 0 < n) :
    let T := n ^ (3 / 4 : ℝ)
    let V := n ^ (9 / 4 : ℝ)
    V * T = n ^ (3 : ℝ) ∧ V = T ^ (3 : ℝ) := by
  dsimp only
  constructor
  · rw [← Real.rpow_add hn]; norm_num
  · rw [← Real.rpow_mul hn.le]; norm_num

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

/-- Gentleman's 3-space communication lower bound (Gentleman 1978; Stout arXiv:2412.14441
`gentleman_lower_bound_3D`): for any carrier (including rings with fast subtraction schemes),
packing `n^2` single-copy inputs into a 3D light-cone ball `V ≤ c * T^3` forces
`T ≥ c^(-1/3) * n^(2/3)`. -/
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

/-- Strict separation between Gentleman's ring communication exponent (`2/3` time, `2` volume)
and Stout's no-cancellation exponent (`3/4` time, `9/4` volume) for every `n > 1`. -/
theorem gentleman_strictly_below_stout {n : ℝ} (hn : 1 < n) :
    (2 : ℝ) / 3 < 3 / 4 ∧
      n ^ (2 / 3 : ℝ) < n ^ (3 / 4 : ℝ) ∧
      n ^ (2 : ℝ) < n ^ (9 / 4 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)
  · exact Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num)

/-- Dequantised layout theorem: the `T → 0+` limit carrier `MaxTropical (WithBot ℝ)` is
zero-sum-free, idempotent, lacks additive inverses, and lies in Stout's no-cancellation model,
so every 3D light-cone-limited no-cancellation layout obeys `T ≥ (c * b)^(-1/4) * n^(3/4)` and
(at optimal time `T ≤ k * n^(3/4)`) `V ≥ (k * b)⁻¹ * n^(9/4)`. -/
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

/-! ## Section 4: Phases Restore Cancellation (`ℂ` as the Quantum Carrier)

In the reversible unregistered whole, path weights carry complex phases `exp(i S / ħ)` rather
than positive real Boltzmann weights `exp(a / T)`. Two paths of identical modulus and opposite
phase cancel identically to `0`, making `ℂ` a ring (not zero-sum-free).

Both classical limits — the stationary-phase limit `ħ → 0` (where oscillating phases cancel away
from stationary action) and the zero-temperature limit `T → 0+` (`tendsto_lse_finMax`) — remove
destructive cancellation and land in the zero-sum-free tropical semiring. -/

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

/-- Shifting the action by `π * ħ` flips the sign of the path weight:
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

/-- Countermodel 2 (ring carrier admits Strassen's 7-multiplication `2 × 2` scheme using
subtraction, whereas zero-sum-free carriers exclude additive inverses):
for `ℂ`, `strassenMul A B = A * B` with `7 < 8` multiplications and `¬ ZeroSumFree ℂ`,
contrasting with `ZeroSumFree (MaxTropical (WithBot ℝ))` and `maxTropical_no_neg_one`. -/
theorem countermodel_ring_strassen_seven_muls (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    strassenMul A B = A * B ∧
      (7 : ℕ) < 8 ∧
      ¬ ZeroSumFree ℂ ∧
      ZeroSumFree (MaxTropical (WithBot ℝ)) ∧
      ¬ ∃ x : MaxTropical (WithBot ℝ), (1 : MaxTropical (WithBot ℝ)) + x = 0 :=
  ⟨strassenMul_eq_mul A B, by norm_num, not_zeroSumFree_complex,
    zeroSumFree_maxTropical, maxTropical_no_neg_one⟩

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
#print axioms Unification.Dequantization.stout_light_cone_optimum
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
#print axioms Unification.Dequantization.countermodel_ring_strassen_seven_muls
