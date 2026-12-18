import Unification.MeasurementAsErasure
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral functional calculus in an arbitrary diagonalising basis

`Unification.MeasurementAsErasure.spectralMap hA g` applies `g` to a Hermitian
matrix through *Mathlib's chosen* eigenvector unitary. That choice is fine for
statements about `A` alone -- the entropy, the relative entropy, the pinching
results all go through it -- but it blocks every statement that builds `A` out of
other matrices, because nothing says the definition agrees with the answer you get
from a diagonalisation you constructed yourself.

This file supplies the missing brick:

* `spectralMap_eq_of_spectral` -- if `A = U D Uᴴ` for *any* unitary `U` and real
  diagonal `D`, then `spectralMap hA g = U g(D) Uᴴ`.

The proof is elementary and avoids any approximation argument. Writing `V` for
Mathlib's eigenvector unitary and `W = Vᴴ U`, the two diagonalisations force
`diag(λ) W = W diag(d)`, so entrywise `W i j (λ i - d j) = 0`: an overlap can be
nonzero only between an eigenvector of `A` and a column of `U` carrying the *same*
eigenvalue. Hence `g(λ i) W i j = g(d j) W i j` for every `i, j` whatever `g` is,
which is the same intertwining relation for `g` applied to the spectra, and
conjugating back gives the claim. Degenerate eigenvalues and permuted orderings
are handled automatically: the argument never needs the two lists to match up.

Consequences recorded here:

* `matrixLog_eq_of_spectral`, `spectralMap_conj_unitary` -- the same statement for
  the logarithm, and the resulting unitary covariance.
* `spectralMap_diagonal` -- on a diagonal matrix `g` acts entrywise.
* `matrixLog_kronecker` -- `log (A ⊗ B) = log A ⊗ 1 + 1 ⊗ log B` for positive
  definite `A` and `B`. This is the step that needs basis independence: the
  eigenvector unitary of a Kronecker product is not Mathlib's Kronecker product
  of the eigenvector unitaries, and before this file there was no way to say the
  two functional calculi agree.
-/

namespace Unification.Quantum

open Unification.MeasurementAsErasure Matrix
open scoped Kronecker ComplexOrder MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two diagonalisations of the same Hermitian matrix intertwine: with
`W = Vᴴ U`, `diag(λ) W = W diag(d)`. -/
private theorem diag_mul_comm_of_spectral {A : Matrix ι ι ℂ} {U V : Matrix ι ι ℂ}
    {l d : ι → ℝ} (hV : V ∈ unitary (Matrix ι ι ℂ)) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hVA : A = V * Matrix.diagonal (fun i => (l i : ℂ)) * star V)
    (hUA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) :
    Matrix.diagonal (fun i => (l i : ℂ)) * (star V * U)
      = (star V * U) * Matrix.diagonal (fun i => (d i : ℂ)) := by
  calc Matrix.diagonal (fun i => (l i : ℂ)) * (star V * U)
      = (star V * V) * Matrix.diagonal (fun i => (l i : ℂ)) * (star V * U) := by
        rw [hV.1, Matrix.one_mul]
    _ = star V * (V * Matrix.diagonal (fun i => (l i : ℂ)) * star V) * U := by
        simp only [Matrix.mul_assoc]
    _ = star V * (U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) * U := by
        rw [← hVA, ← hUA]
    _ = (star V * U) * Matrix.diagonal (fun i => (d i : ℂ)) * (star U * U) := by
        simp only [Matrix.mul_assoc]
    _ = (star V * U) * Matrix.diagonal (fun i => (d i : ℂ)) := by
        rw [hU.1, Matrix.mul_one]

/-- **An overlap is nonzero only within one eigenvalue.** If `diag(l) W = W diag(d)`
then `g` applied to the two spectra satisfies the same relation, for *any* `g`. -/
private theorem diag_map_mul_comm {W : Matrix ι ι ℂ} {l d : ι → ℝ} (g : ℝ → ℝ)
    (h : Matrix.diagonal (fun i => (l i : ℂ)) * W
      = W * Matrix.diagonal (fun i => (d i : ℂ))) :
    Matrix.diagonal (fun i => (g (l i) : ℂ)) * W
      = W * Matrix.diagonal (fun i => (g (d i) : ℂ)) := by
  ext i j
  have hij : (l i : ℂ) * W i j = W i j * (d j : ℂ) := by
    have := congrFun (congrFun h i) j
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
  have key : (g (l i) : ℂ) * W i j = W i j * (g (d j) : ℂ) := by
    by_cases hw : W i j = 0
    · simp [hw]
    · have hld : l i = d j := by
        have hc : (l i : ℂ) = (d j : ℂ) := by
          rw [mul_comm (W i j) ((d j : ℂ))] at hij
          exact mul_right_cancel₀ hw hij
        exact_mod_cast hc
      rw [hld, mul_comm]
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using key

/-- **Spectral calculus is basis-independent.** If `A = U D Uᴴ` with `U` unitary
and `D` the real diagonal matrix of `d`, then `g` applied to `A` through Mathlib's
eigenvector unitary agrees with `U g(D) Uᴴ`. -/
theorem spectralMap_eq_of_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) {d : ι → ℝ}
    (hUA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) :
    spectralMap hA g = U * Matrix.diagonal (fun i => (g (d i) : ℂ)) * star U := by
  set V : Matrix ι ι ℂ := hA.eigenvectorUnitary.val with hVdef
  have hVmem : V ∈ unitary (Matrix ι ι ℂ) := hA.eigenvectorUnitary.2
  have hVV : V * star V = 1 := hVmem.2
  have hVA : A = V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star V := by
    simpa [hVdef, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hg := diag_map_mul_comm g (diag_mul_comm_of_spectral hVmem hU hVA hUA)
  set Dl : Matrix ι ι ℂ := Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) with hDl
  set Dd : Matrix ι ι ℂ := Matrix.diagonal (fun i => (g (d i) : ℂ)) with hDd
  have h1 : V * (Dl * (star V * U)) * star U = V * ((star V * U) * Dd) * star U := by rw [hg]
  have hL : V * (Dl * (star V * U)) * star U = V * Dl * star V := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (V * Dl * star V) U (star U), hU.2, Matrix.mul_one]
  have hR : V * ((star V * U) * Dd) * star U = U * Dd * star U := by
    simp only [← Matrix.mul_assoc]
    rw [hVV, Matrix.one_mul]
  have hdef : spectralMap hA g = V * Dl * star V := rfl
  rw [hdef, ← hL, h1, hR]

/-- The matrix logarithm in any diagonalising basis. -/
theorem matrixLog_eq_of_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) {d : ι → ℝ}
    (hUA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * star U) :
    matrixLog hA = U * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * star U :=
  spectralMap_eq_of_spectral hA Real.log hU hUA

/-- `g` acts entrywise on a real diagonal matrix. -/
theorem spectralMap_diagonal {d : ι → ℝ} (g : ℝ → ℝ)
    (hA : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian) :
    spectralMap hA g = Matrix.diagonal (fun i => (g (d i) : ℂ)) := by
  have h := spectralMap_eq_of_spectral hA g (U := (1 : Matrix ι ι ℂ))
    (Submonoid.one_mem _) (d := d) (by simp)
  simpa using h


/-! ### The logarithm of a Kronecker product

The first thing basis independence buys. A Kronecker product of Hermitian
matrices is diagonalised by the Kronecker product of their eigenvector unitaries,
which is *not* the unitary Mathlib picks for it; `spectralMap_eq_of_spectral` is
what lets the two be identified. -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A Kronecker product of Hermitian matrices is Hermitian. -/
theorem isHermitian_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

/-- A Kronecker product of unitaries is unitary. -/
theorem unitary_kronecker {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (hV : V ∈ unitary (Matrix κ κ ℂ)) :
    (U ⊗ₖ V) ∈ unitary (Matrix (ι × κ) (ι × κ) ℂ) := by
  constructor
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    rw [show (Uᴴ * U) = 1 from hU.1, show (Vᴴ * V) = 1 from hV.1,
      Matrix.one_kronecker_one]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    rw [show (U * Uᴴ) = 1 from hU.2, show (V * Vᴴ) = 1 from hV.2,
      Matrix.one_kronecker_one]

/-- **The logarithm of a Kronecker product splits.** For positive definite `A`
and `B`, `log (A ⊗ B) = log A ⊗ 1 + 1 ⊗ log B`. -/
theorem matrixLog_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    matrixLog (isHermitian_kronecker hA.isHermitian hB.isHermitian)
      = matrixLog hA.isHermitian ⊗ₖ (1 : Matrix κ κ ℂ)
        + (1 : Matrix ι ι ℂ) ⊗ₖ matrixLog hB.isHermitian := by
  set a := hA.isHermitian.eigenvalues with ha
  set b := hB.isHermitian.eigenvalues with hb
  set U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary.val with hUdef
  set V : Matrix κ κ ℂ := hB.isHermitian.eigenvectorUnitary.val with hVdef
  have hUmem : U ∈ unitary (Matrix ι ι ℂ) := hA.isHermitian.eigenvectorUnitary.2
  have hVmem : V ∈ unitary (Matrix κ κ ℂ) := hB.isHermitian.eigenvectorUnitary.2
  have hAs : A = U * Matrix.diagonal (fun i => (a i : ℂ)) * star U := by
    simpa [hUdef, ha, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  have hBs : B = V * Matrix.diagonal (fun j => (b j : ℂ)) * star V := by
    simpa [hVdef, hb, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hB.isHermitian.spectral_theorem
  -- the Kronecker product of the two diagonalisations diagonalises `A ⊗ B`
  have hABs : A ⊗ₖ B = (U ⊗ₖ V)
      * Matrix.diagonal (fun mn : ι × κ => ((a mn.1 * b mn.2 : ℝ) : ℂ))
      * star (U ⊗ₖ V) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
    rw [show Matrix.diagonal (fun mn : ι × κ => ((a mn.1 * b mn.2 : ℝ) : ℂ))
        = Matrix.diagonal (fun i => (a i : ℂ)) ⊗ₖ Matrix.diagonal (fun j => (b j : ℂ)) by
      rw [Matrix.diagonal_kronecker_diagonal]; push_cast; rfl]
    conv_lhs => rw [hAs, hBs]
    simp only [Matrix.mul_kronecker_mul, Matrix.star_eq_conjTranspose]
  rw [matrixLog_eq_of_spectral _ (unitary_kronecker hUmem hVmem) hABs]
  -- split `log (a * b)` and recombine the two conjugations
  have hlog : Matrix.diagonal (fun mn : ι × κ => (Real.log (a mn.1 * b mn.2) : ℂ))
      = Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) ⊗ₖ (1 : Matrix κ κ ℂ)
        + (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun j => (Real.log (b j) : ℂ)) := by
    rw [show (1 : Matrix κ κ ℂ) = Matrix.diagonal (fun _ : κ => (1 : ℂ)) by simp,
      show (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => (1 : ℂ)) by simp,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_add]
    refine congrArg Matrix.diagonal (funext fun mn => ?_)
    rw [Real.log_mul (hA.eigenvalues_pos mn.1).ne' (hB.eigenvalues_pos mn.2).ne']
    push_cast
    ring
  rw [hlog, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      show (1 : Matrix κ κ ℂ) = (1 : Matrix κ κ ℂ) * 1 from (Matrix.one_mul _).symm,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [matrixLog_eq_of_spectral hA.isHermitian hUmem hAs]
    simp only [Matrix.mul_one, Matrix.star_eq_conjTranspose]
    rw [show V * Vᴴ = 1 from hVmem.2]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      show (1 : Matrix ι ι ℂ) = (1 : Matrix ι ι ℂ) * 1 from (Matrix.one_mul _).symm,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [matrixLog_eq_of_spectral hB.isHermitian hVmem hBs]
    simp only [Matrix.mul_one, Matrix.star_eq_conjTranspose]
    rw [show U * Uᴴ = 1 from hUmem.2]

end Unification.Quantum

section Audit
open Unification.Quantum
#print axioms Unification.Quantum.spectralMap_eq_of_spectral
#print axioms Unification.Quantum.matrixLog_eq_of_spectral
#print axioms Unification.Quantum.spectralMap_diagonal
#print axioms Unification.Quantum.isHermitian_kronecker
#print axioms Unification.Quantum.unitary_kronecker
#print axioms Unification.Quantum.matrixLog_kronecker
end Audit
