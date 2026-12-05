import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# What energy alone can select in a degenerate block

On one finite eigenspace the Hamiltonian and its Gibbs density are scalar.
We assume an energy-only rule for an operator on this same space respects
every unitary change of basis there. A specified preparation or observable
can supply additional data that breaks this symmetry.
-/

namespace Unification.EquilibriumClockSymmetry

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Naturality within a single eigenspace of fixed energy and multiplicity. -/
def BasisInvariant (P : Matrix ι ι ℂ) : Prop :=
  ∀ U : unitary (Matrix ι ι ℂ), (U : Matrix ι ι ℂ) * P * star (U : Matrix ι ι ℂ) = P

/-- Unitaries span the entire matrix algebra, whose center consists of scalars. -/
theorem scalar_of_basisInvariant {P : Matrix ι ι ℂ} (hP : BasisInvariant P) :
    ∃ c : ℂ, Matrix.scalar ι c = P := by
  apply Matrix.mem_range_scalar_of_commute_single
  intro i j _
  obtain ⟨U, c, hsum, _⟩ := CStarAlgebra.exists_sum_four_unitary (Matrix.single i j (1 : ℂ))
  rw [hsum]
  exact Commute.sum_left _ _ _ fun k _ ↦
    ((commute_unitary_iff_star_right_conjugate (U k).property).2 (hP (U k))).smul_left (c k)

/-- Conditioning an invariant density to trace one gives equal weight to each direction. -/
theorem normalized_block {P : Matrix ι ι ℂ} (hP : BasisInvariant P) (htr : P.trace = 1) :
    P = Matrix.scalar ι (Fintype.card ι : ℂ)⁻¹ := by
  obtain ⟨c, rfl⟩ := scalar_of_basisInvariant hP
  have hc : (Fintype.card ι : ℂ) * c = 1 := by simpa [Matrix.scalar_apply] using htr
  congr 1
  exact eq_inv_of_mul_eq_one_right hc

/-- Any invariant idempotent keeps the whole block or discards it. -/
theorem projector_eq_zero_or_one [Nonempty ι] {P : Matrix ι ι ℂ}
    (hP : BasisInvariant P) (hproj : P * P = P) : P = 0 ∨ P = 1 := by
  obtain ⟨c, rfl⟩ := scalar_of_basisInvariant hP
  have hc : c * c = c := (Matrix.scalar_inj (n := ι)).mp (by rwa [map_mul])
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hc with rfl | rfl <;> simp

/-- A block with multiplicity at least two has no energy-only rank-one projector. -/
theorem no_rank_one_projector [Nonempty ι] (hd : 1 < Fintype.card ι)
    {P : Matrix ι ι ℂ} (hP : BasisInvariant P) (hproj : P * P = P) :
    P.rank ≠ 1 := by
  rcases projector_eq_zero_or_one hP hproj with rfl | rfl
  · simp
  · rw [Matrix.rank_one]
    exact hd.ne'

/-- Two resolved equal-energy directions support noncommuting observables. Extending them
by zero outside these directions gives expectation `8/27` when each has weight `1/27`. -/
theorem pauli_commutator_square :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let C := X * Z - Z * X
    star C * C = 4 • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (star C * C).trace / 27 = 8 / 27 := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply, map_ofNat]
  · norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, map_ofNat]

end Unification.EquilibriumClockSymmetry
