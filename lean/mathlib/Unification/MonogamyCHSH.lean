import Unification.Quantum.States
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# CHSH monogamy

The quadratic bound of Toner and Verstraete (arXiv:quant-ph/0611001, Theorem 1)
holds for six local Hermitian involutions and a single shared state. The
proof pairs each of Alice's sum and difference observables with observables
on different sites. Each cross-pair anticommutes, and the two squared sums
can be bounded using the same normalization identity.

Mathlib's `tsirelson_inequality` bounds one CHSH operator. The bound here
controls the sum of two squared expectations with Alice's settings and
the state held fixed. In particular both expectations cannot have
magnitude `2 * √2` simultaneously.
-/

namespace Unification.MonogamyCHSH

open Matrix
open scoped ComplexOrder Kronecker InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An exact two-outcome observable on a finite complex record factor. -/
structure Observable (ι : Type*) [Fintype ι] [DecidableEq ι] where
  matrix : Matrix ι ι ℂ
  hermitian : matrix.IsHermitian
  involution : matrix * matrix = 1

private def expect (ω : Quantum.RecordFunctional ι) (M : Matrix ι ι ℂ) : ℝ :=
  (ω.expectation M).re

private theorem expect_add (ω : Quantum.RecordFunctional ι) (M N : Matrix ι ι ℂ) :
    expect ω (M + N) = expect ω M + expect ω N := by
  simp [expect]

private theorem expect_smul (ω : Quantum.RecordFunctional ι) (x : ℝ) (M : Matrix ι ι ℂ) :
    expect ω (x • M) = x * expect ω M := by
  simp [expect, ← Complex.coe_smul, Complex.mul_re]

private theorem expect_one (ω : Quantum.RecordFunctional ι) :
    expect ω (1 : Matrix ι ι ℂ) = 1 := by
  simp [expect, ω.normalized]

private theorem expect_sq_le (ω : Quantum.RecordFunctional ι) (M : Matrix ι ι ℂ)
    (hM : M.IsHermitian) : expect ω M ^ 2 ≤ expect ω (M * M) := by
  let x := expect ω M
  let N := M - x • (1 : Matrix ι ι ℂ)
  have hN : N.IsHermitian := by
    exact hM.sub (isHermitian_one.smul (show IsSelfAdjoint x from rfl))
  have hn := (Complex.nonneg_iff.mp (ω.positive N)).1
  change 0 ≤ expect ω (Nᴴ * N) at hn
  rw [hN.eq] at hn
  have hsq : N * N = M * M + ((-(2 * x)) • M + (x * x) • 1) := by
    dsimp only [N]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul, mul_one,
      one_mul, two_mul, add_smul, neg_smul]
    abel
  rw [hsq, expect_add, expect_add, expect_smul, expect_smul, expect_one] at hn
  dsimp only [x] at hn
  nlinarith

private theorem sq_weighted_pair (X Y : Matrix ι ι ℂ) (hXY : X * Y + Y * X = 0)
    (x y : ℝ) :
    (x • X + y • Y) * (x • X + y • Y) = (x * x) • (X * X) + (y * y) • (Y * Y) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_comm y x]
  rw [add_assoc, ← add_assoc ((x * y) • (Y * X)), ← smul_add, add_comm (Y * X), hXY,
    smul_zero, zero_add]

private theorem weighted_pair_bound (ω : Quantum.RecordFunctional ι)
    (X Y : Matrix ι ι ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXY : X * Y + Y * X = 0) (x y : ℝ) :
    (x * expect ω X + y * expect ω Y) ^ 2 ≤
      x * x * expect ω (X * X) + y * y * expect ω (Y * Y) := by
  have h := expect_sq_le ω (x • X + y • Y)
    ((hX.smul (show IsSelfAdjoint x from rfl)).add (hY.smul (show IsSelfAdjoint y from rfl)))
  rwa [sq_weighted_pair X Y hXY, expect_add, expect_smul, expect_smul,
    expect_add, expect_smul, expect_smul] at h

private theorem quadratic_bound (ω : Quantum.RecordFunctional ι)
    (X₀ X₁ Y₀ Y₁ : Matrix ι ι ℂ)
    (hX₀ : X₀.IsHermitian) (hX₁ : X₁.IsHermitian) (hY₀ : Y₀.IsHermitian) (hY₁ : Y₁.IsHermitian)
    (h₀₁ : X₀ * Y₁ + Y₁ * X₀ = 0) (h₁₀ : X₁ * Y₀ + Y₀ * X₁ = 0)
    (h₀ : Y₀ * Y₀ = X₀ * X₀) (h₁ : Y₁ * Y₁ = X₁ * X₁)
    (htotal : X₀ * X₀ + X₁ * X₁ = (4 : ℝ) • 1) :
    expect ω (X₀ + X₁) ^ 2 + expect ω (Y₀ + Y₁) ^ 2 ≤ 8 := by
  rw [expect_add, expect_add]
  let a := expect ω X₀ + expect ω X₁
  let b := expect ω Y₀ + expect ω Y₁
  have hweighted (x y : ℝ) : (x * a + y * b) ^ 2 ≤ 8 * (x * x + y * y) := by
    have hleft := weighted_pair_bound ω X₀ Y₁ hX₀ hY₁ h₀₁ x y
    have hright := weighted_pair_bound ω X₁ Y₀ hX₁ hY₀ h₁₀ x y
    rw [h₁] at hleft
    rw [h₀] at hright
    have hs : expect ω (X₀ * X₀) + expect ω (X₁ * X₁) = 4 := by
      rw [← expect_add, htotal, expect_smul, expect_one, mul_one]
    calc
      (x * a + y * b) ^ 2 ≤ 2 * ((x * expect ω X₀ + y * expect ω Y₁) ^ 2 +
          (x * expect ω X₁ + y * expect ω Y₀) ^ 2) := by
        dsimp only [a, b]
        nlinarith [sq_nonneg ((x * expect ω X₀ + y * expect ω Y₁) -
          (x * expect ω X₁ + y * expect ω Y₀))]
      _ ≤ 2 * ((x * x + y * y) * (expect ω (X₀ * X₀) + expect ω (X₁ * X₁))) := by
        linarith only [hleft, hright]
      _ = _ := by rw [hs]; ring
  change a ^ 2 + b ^ 2 ≤ 8
  let s := a ^ 2 + b ^ 2
  have hs : s * s ≤ 8 * s := by
    dsimp only [s]
    convert hweighted a b using 1 <;> ring
  by_contra! h
  have hpos : 0 < s := lt_trans (by norm_num) h
  exact (not_lt_of_ge hs) (mul_lt_mul_of_pos_right h hpos)

variable {A B C : Type*}

/-- Tensor product of three local matrices in the order Alice, Bob, Charlie. -/
def tensor3 (P : Matrix A A ℂ) (Q : Matrix B B ℂ) (R : Matrix C C ℂ) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  P ⊗ₖ (Q ⊗ₖ R)

private theorem tensor3_mul [Fintype A] [Fintype B] [Fintype C]
    (P P' : Matrix A A ℂ) (Q Q' : Matrix B B ℂ)
    (R R' : Matrix C C ℂ) :
    tensor3 P Q R * tensor3 P' Q' R' = tensor3 (P * P') (Q * Q') (R * R') := by
  simp only [tensor3, ← mul_kronecker_mul]

private theorem tensor3_hermitian {P : Matrix A A ℂ} {Q : Matrix B B ℂ} {R : Matrix C C ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian) :
    (tensor3 P Q R).IsHermitian := by
  simp only [IsHermitian, tensor3, conjTranspose_kronecker, hP.eq, hQ.eq, hR.eq]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The Alice–Bob CHSH operator on the shared system, with identity on Charlie. -/
def chshAB (a₀ a₁ : Observable A) (b₀ b₁ : Observable B) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  tensor3 (a₀.matrix + a₁.matrix) b₀.matrix 1 + tensor3 (a₀.matrix - a₁.matrix) b₁.matrix 1

/-- The Alice–Charlie CHSH operator on the shared system, with identity on Bob. -/
def chshAC (a₀ a₁ : Observable A) (c₀ c₁ : Observable C) :
    Matrix (A × (B × C)) (A × (B × C)) ℂ :=
  tensor3 (a₀.matrix + a₁.matrix) 1 c₀.matrix + tensor3 (a₀.matrix - a₁.matrix) 1 c₁.matrix

/-- Quadratic CHSH monogamy for any normalized positive matrix expectation.
Taking the real part gives the real expectation of each Hermitian CHSH operator.
The index types can be any finite types, including three local qubits. -/
theorem record_chsh_monogamy (ω : Quantum.RecordFunctional (A × (B × C)))
    (a₀ a₁ : Observable A) (b₀ b₁ : Observable B) (c₀ c₁ : Observable C) :
    (ω.expectation (chshAB a₀ a₁ b₀ b₁)).re ^ 2 +
      (ω.expectation (chshAC a₀ a₁ c₀ c₁)).re ^ 2 ≤ 8 := by
  let P := a₀.matrix + a₁.matrix
  let Q := a₀.matrix - a₁.matrix
  let X₀ := tensor3 P b₀.matrix (1 : Matrix C C ℂ)
  let X₁ := tensor3 Q b₁.matrix (1 : Matrix C C ℂ)
  let Y₀ := tensor3 P (1 : Matrix B B ℂ) c₀.matrix
  let Y₁ := tensor3 Q (1 : Matrix B B ℂ) c₁.matrix
  have hP : P.IsHermitian := a₀.hermitian.add a₁.hermitian
  have hQ : Q.IsHermitian := a₀.hermitian.sub a₁.hermitian
  have hPQ : P * Q + Q * P = 0 := by
    dsimp only [P, Q]
    simp only [add_mul, mul_add, sub_mul, mul_sub, a₀.involution, a₁.involution]
    abel
  have hquad : P * P + Q * Q = (4 : ℝ) • (1 : Matrix A A ℂ) := by
    dsimp only [P, Q]
    simp only [add_mul, mul_add, sub_mul, mul_sub, a₀.involution, a₁.involution]
    rw [show (4 : ℝ) = 4 • (1 : ℝ) by norm_num, smul_assoc, one_smul]
    abel
  change expect ω (X₀ + X₁) ^ 2 + expect ω (Y₀ + Y₁) ^ 2 ≤ 8
  refine quadratic_bound ω X₀ X₁ Y₀ Y₁
    (tensor3_hermitian hP b₀.hermitian isHermitian_one)
    (tensor3_hermitian hQ b₁.hermitian isHermitian_one)
    (tensor3_hermitian hP isHermitian_one c₀.hermitian)
    (tensor3_hermitian hQ isHermitian_one c₁.hermitian) ?_ ?_ ?_ ?_ ?_
  · dsimp only [X₀, Y₁]
    simp only [tensor3_mul, mul_one, one_mul]
    simp only [tensor3, ← add_kronecker, hPQ, zero_kronecker]
  · dsimp only [X₁, Y₀]
    simp only [tensor3_mul, mul_one, one_mul]
    simp only [tensor3, ← add_kronecker, add_comm (Q * P), hPQ, zero_kronecker]
  · dsimp only [Y₀, X₀]
    simp only [tensor3_mul, mul_one, b₀.involution, c₀.involution]
  · dsimp only [Y₁, X₁]
    simp only [tensor3_mul, mul_one, b₁.involution, c₁.involution]
  · dsimp only [X₀, X₁]
    simp only [tensor3_mul, mul_one, b₀.involution, b₁.involution]
    simp only [tensor3, ← add_kronecker, hquad, one_kronecker_one, smul_kronecker]

/-- The real expectation of a matrix in a coordinate Hilbert-space vector. -/
def expectation (ψ : EuclideanSpace ℂ ι) (M : Matrix ι ι ℂ) : ℝ :=
  (⟪ψ, M.toEuclideanLin ψ⟫_ℂ).re

/-- For a unit state on the shared system, the squared Alice–Bob and Alice–Charlie
CHSH expectations sum to at most eight. Taking each local index type to be
`Fin 2` gives the three-qubit bound. -/
theorem chsh_monogamy (a₀ a₁ : Observable A) (b₀ b₁ : Observable B) (c₀ c₁ : Observable C)
    (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1) :
    expectation ψ (chshAB a₀ a₁ b₀ b₁) ^ 2 +
      expectation ψ (chshAC a₀ a₁ c₀ c₁) ^ 2 ≤ 8 := by
  have hρ := Quantum.pure_projector ψ hψ
  obtain ⟨ω, hω⟩ := Quantum.density_defines_record hρ.1 hρ.2.1
  have h_expect (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
      (ω.expectation M).re = expectation ψ M := by
    rw [hω, trace_mul_comm, mul_vecMulVec, trace_vecMulVec]
    rfl
  simpa only [h_expect] using record_chsh_monogamy ω a₀ a₁ b₀ b₁ c₀ c₁

end

end Unification.MonogamyCHSH

#print axioms Unification.MonogamyCHSH.record_chsh_monogamy
#print axioms Unification.MonogamyCHSH.chsh_monogamy
