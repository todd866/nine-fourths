import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Tactic

/-! Finite complex record algebras. The algebra of records and the operational assumptions
of positivity and normalization are inputs. Trace duality and positivity of the representing
matrix are conclusions. -/

namespace Unification.Quantum

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operational state assumptions for a finite matrix algebra (Busch, 2003). -/
structure RecordFunctional (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The matrix-algebra state formulation of Busch (2003) assumes a complex-linear expectation. -/
  expectation : Matrix ι ι ℂ →ₗ[ℂ] ℂ
  /-- Positivity in the algebraic state definition (Busch, 2003): every square has real,
  nonnegative expectation. -/
  positive : ∀ A, 0 ≤ expectation (Aᴴ * A)
  /-- Normalization in the algebraic state definition (Busch, 2003): the identity is certain. -/
  normalized : expectation 1 = 1

/-- The density matrix entries are expectations of transposed matrix units. -/
noncomputable def recordDensity (ω : Matrix ι ι ℂ →ₗ[ℂ] ℂ) : Matrix ι ι ℂ :=
  of fun i j => ω (single j i 1)

/-- Expansion in matrix units identifies the entire complex dual with the trace pairing. -/
theorem trace_recordDensity (ω : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (A : Matrix ι ι ℂ) :
    ω A = (recordDensity ω * A).trace := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, recordDensity, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_one (A j i), ← smul_eq_mul, ← smul_single, map_smul]
  simp [mul_comm]

/-- Positive normalized expectations have a unique positive semidefinite, trace-one density. -/
theorem record_density_unique (ω : RecordFunctional ι) :
    ∃! ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ A, ω.expectation A = (ρ * A).trace := by
  let ρ := recordDensity ω.expectation
  have hx (x : ι → ℂ) : 0 ≤ star x ⬝ᵥ (ρ *ᵥ x) := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
      (posSemidef_vecMulVec_self_star x).nonneg
    have hp := ω.positive B
    change 0 ≤ ω.expectation (star B * B) at hp
    rw [← hB, trace_recordDensity, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hp
    exact hp
  have hρ : ρ.IsHermitian := by
    apply isSymmetric_toEuclideanLin_iff.mp
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro x
    rw [← inner_conj_symm, starRingEnd_self_apply]
    symm
    apply IsSelfAdjoint.of_nonneg
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hx x
  refine ⟨ρ, ⟨.of_dotProduct_mulVec_nonneg hρ hx, ?_, trace_recordDensity _⟩, ?_⟩
  · simpa [ρ, ← ω.normalized] using (trace_recordDensity ω.expectation 1).symm
  · intro σ hσ
    exact ext_iff_trace_mul_right.mpr fun A => (hσ.2.2 A).symm.trans (trace_recordDensity _ A)

open scoped Kronecker in
/-- Purify a record state on the direct sum of copies of the original Hilbert space.
Vectorizing a Gram factor of its density matrix gives a unit vector. Left multiplication
by the observable becomes the block-diagonal operator with a copy of the observable on
each summand. -/
theorem record_hilbert_realization (ω : RecordFunctional ι) :
    ∃ ψ : EuclideanSpace ℂ (ι × ι), ‖ψ‖ = 1 ∧ ∀ A : Matrix ι ι ℂ,
      ω.expectation A = ⟪ψ, ((1 : Matrix ι ι ℂ) ⊗ₖ A).toEuclideanLin ψ⟫_ℂ := by
  obtain ⟨ρ, ⟨hp, ht, hω⟩, _⟩ := record_density_unique ω
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hp.nonneg
  change ρ = B * Bᴴ at hB
  let ψ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 B.vec
  have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
    change B.vec ⬝ᵥ star B.vec = 1
    rw [dotProduct_comm, star_vec_dotProduct_vec, trace_mul_comm, ← hB, ht]
  refine ⟨ψ, ?_, ?_⟩
  · have hs : ‖ψ‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
      rfl
    nlinarith [norm_nonneg ψ]
  · intro A
    rw [hω A, EuclideanSpace.inner_eq_star_dotProduct]
    change (ρ * A).trace = (((1 : Matrix ι ι ℂ) ⊗ₖ A) *ᵥ B.vec) ⬝ᵥ star B.vec
    rw [← vec_mul_eq_mulVec, dotProduct_comm, star_vec_dotProduct_vec, hB, trace_mul_cycle']
    simp only [Matrix.mul_assoc]

/-- Conversely, each positive semidefinite trace-one matrix defines a record functional.
Positivity follows by cycling the square through the trace. -/
theorem density_defines_record {ρ : Matrix ι ι ℂ} (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ ω : RecordFunctional ι, ∀ A, ω.expectation A = (ρ * A).trace := by
  let L := (traceLinearMap ι ℂ ℂ).comp (Algebra.lmul ℂ (Matrix ι ι ℂ) ρ)
  refine ⟨⟨L, ?_, ?_⟩, fun _ => rfl⟩
  · intro A
    change 0 ≤ (ρ * (Aᴴ * A)).trace
    rw [← Matrix.mul_assoc, trace_mul_cycle]
    exact (hp.mul_mul_conjTranspose_same A).trace_nonneg
  · simpa [L] using ht

omit [DecidableEq ι] in
/-- A normalized Hilbert vector supplies both a density matrix and a projective outcome. -/
theorem pure_projector (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    let P := vecMulVec ψ.ofLp (star ψ.ofLp)
    P.PosSemidef ∧ P.trace = 1 ∧ IsStarProjection P := by
  have hinner : ψ.ofLp ⬝ᵥ star ψ.ofLp = 1 := by
    change ⟪ψ, ψ⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hψ]
  have hp := posSemidef_vecMulVec_self_star ψ.ofLp
  refine ⟨hp, (trace_vecMulVec ..).trans hinner, ⟨?_, hp.isHermitian⟩⟩
  change vecMulVec _ _ * vecMulVec _ _ = _
  rw [vecMulVec_mul_vecMulVec, dotProduct_comm (star ψ.ofLp), hinner, one_smul]

omit [DecidableEq ι] in
/-- For unit vectors these outer products are the pure preparation and the rank-one outcome.
Their overlap gives the squared modulus of the Hilbert inner product. -/
theorem pure_born_probability (ψ e : EuclideanSpace ℂ ι) :
    (vecMulVec ψ.ofLp (star ψ.ofLp) * vecMulVec e.ofLp (star e.ofLp)).trace =
      (Complex.normSq ⟪ψ, e⟫_ℂ : ℂ) := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, Complex.normSq_eq_conj_mul_self]
  simp [dotProduct, mul_comm]

end Unification.Quantum

#print axioms Unification.Quantum.trace_recordDensity
#print axioms Unification.Quantum.record_density_unique
#print axioms Unification.Quantum.record_hilbert_realization
#print axioms Unification.Quantum.density_defines_record
#print axioms Unification.Quantum.pure_projector
#print axioms Unification.Quantum.pure_born_probability
