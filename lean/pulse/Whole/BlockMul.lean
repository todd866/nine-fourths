import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-! The two-block restriction of the matrix field on independent inputs. -/

namespace Whole

open Matrix
open scoped Matrix ComplexConjugate

variable {m : Type*} {R : Type*} [CommRing R]

theorem block_commutator [Fintype m] (A B : Matrix m m R) :
    fromBlocks 0 A 0 0 * fromBlocks 0 0 B 0 - fromBlocks 0 0 B 0 * fromBlocks 0 A 0 0 =
      fromBlocks (A * B) 0 0 (-(B * A)) := by
  simp [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem recover_twice [Fintype m] (A B : Matrix m m R) :
    (A * B - (A * B)ᵀ) + (A * B + (A * B)ᵀ) = (2 : ℕ) • (A * B) := by
  abel

abbrev complexify (A : Matrix m m ℝ) : Matrix m m ℂ := A.map Complex.ofRealHom

noncomputable def physicalP (A : Matrix m m ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  fromBlocks 0 (complexify A) (-(complexify A)ᵀ) 0

noncomputable def physicalZ (B : Matrix m m ℝ) : Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  fromBlocks 0 (-((1 - Complex.I) • (complexify B)ᵀ)) ((1 + Complex.I) • complexify B) 0

theorem physicalP_skew (A : Matrix m m ℝ) : (physicalP A)ᴴ = -physicalP A := by
  ext i j
  cases i <;> cases j <;> simp [physicalP, conjTranspose_apply, complexify, fromBlocks]

theorem physicalZ_skew (B : Matrix m m ℝ) : (physicalZ B)ᴴ = -physicalZ B := by
  ext i j
  cases i <;> cases j <;>
    simp [physicalZ, conjTranspose_apply, complexify, fromBlocks]
  exact Or.inl rfl

theorem physical_block [Fintype m] (A B : Matrix m m ℝ) :
    (physicalP A * physicalZ B - physicalZ B * physicalP A).toBlocks₁₁ =
      (1 + Complex.I) • complexify (A * B) - (1 - Complex.I) • (complexify (A * B))ᵀ := by
  simp only [physicalP, physicalZ, fromBlocks_multiply]
  change 0 * 0 + complexify A * ((1 + Complex.I) • complexify B) -
      (0 * 0 + (-((1 - Complex.I) • (complexify B)ᵀ)) * (-(complexify A)ᵀ)) = _
  simp [complexify, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul]

theorem physical_recovery [Fintype m] (A B : Matrix m m ℝ) (i j : m) :
    let C := (physicalP A * physicalZ B - physicalZ B * physicalP A).toBlocks₁₁ i j
    (C.re + C.im) / 2 = (A * B) i j := by
  rw [physical_block]
  simp [-Matrix.map_mul, -transpose_mul, complexify, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

/-- Once the four products are known, only subtraction remains in either component. -/
theorem field_four_products [Fintype m] (P W Z : Matrix m m R) :
    (P * W - W * P, P * Z - Z * P) =
      (fun (pw wp pz zp : Matrix m m R) => (pw - wp, pz - zp))
        (P * W) (W * P) (P * Z) (Z * P) := rfl

section Gauge

variable [Fintype m] [DecidableEq m]

theorem triangle_conjugation (D E X Y Z : Matrix m m R) (hinv : E * D = 1) :
    trace ((D * X * E) * (D * Y * E) * (D * Z * E)) = trace (X * Y * Z) := by
  have cancel (N : Matrix m m R) : E * (D * N) = N := by rw [← mul_assoc, hinv, one_mul]
  calc
    _ = trace (D * (X * Y * Z) * E) := by simp [mul_assoc, cancel]
    _ = _ := by rw [trace_mul_cycle, hinv, one_mul]

theorem triangle_diagonal (d : m → Rˣ) (X Y Z : Matrix m m R) :
    let D := diagonal (fun i => (d i : R))
    let E := diagonal (fun i => (↑(d i)⁻¹ : R))
    trace ((D * X * E) * (D * Y * E) * (D * Z * E)) = trace (X * Y * Z) := by
  apply triangle_conjugation
  simp [diagonal_mul_diagonal]

theorem triangle_permutation (σ : Equiv.Perm m) (X Y Z : Matrix m m R) :
    let D := σ.permMatrix R
    let E := σ⁻¹.permMatrix R
    trace ((D * X * E) * (D * Y * E) * (D * Z * E)) = trace (X * Y * Z) := by
  apply triangle_conjugation
  rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

end Gauge
end Whole
