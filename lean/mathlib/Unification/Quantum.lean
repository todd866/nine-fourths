import Unification.Quantum.Records
import Unification.Quantum.Preparation
import Unification.Quantum.Effects
import Unification.Quantum.Scale
import Unification.Quantum.Entanglement
import Unification.QuantumClassical
import Unification.Triads
import Unification.Consciousness
import Unification.CodeShadow
import Whole.ZeitlinEven
import Whole.ZeitlinSphere

/-!
# Quantum records of a finite whole

Independent phase shifts select the loop polynomials among polynomials in the
entries without conjugates. For arbitrary observables on nonzero pair data, loop
products characterize the full `ℂˣ` gauge orbits (`Clocks.sameOrbit_iff_cycles`).
Phase orbits also retain entry magnitudes (`Clocks.equal_cycles_not_phase_orbit`).
We then choose a finite complex observable algebra with coordinate Hilbert space ℂⁿ.
Positivity and normalization specify the admissible expectations, and Busch
additivity specifies the admissible probabilities on effects. The representation
of these data by density matrices and the Born formula are theorems.

The finite fluid model is the Zeitlin clock and shift on a unit Fourier torus.
Its dimensionless deformation scale and its Poisson coefficient limit follow from
the matrix product. The K41 record side supplies a concrete growing sequence of
such matrices. The continuum interpretation, a dimensionful Planck constant,
and the choice of a physical preparation require additional physical input.
-/

namespace Unification.Quantum

open Matrix Filter MvPolynomial
open scoped Topology MatrixOrder Matrix.Norms.L2Operator ComplexOrder TensorProduct InnerProductSpace Kronecker

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Positivity of an expectation on squares gives positivity on every effect. -/
theorem record_effect_nonneg (ω : RecordFunctional ι) (E : Effect ι) :
    0 ≤ ω.expectation E.val := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp E.2.1
  rw [hB]
  exact ω.positive B

/-- Restrict an algebraic state to physically admissible effects. -/
def RecordFunctional.onEffects (ω : RecordFunctional ι) : EffectProbability ι where
  prob E := ⟨(ω.expectation E.val).re, (Complex.nonneg_iff.mp (record_effect_nonneg ω E)).1⟩
  additive A B _ := by
    apply Subtype.ext
    change (ω.expectation (A.val + B.val)).re = (ω.expectation A.val).re + (ω.expectation B.val).re
    simp
  normalized := by
    apply Subtype.ext
    change (ω.expectation 1).re = 1
    simp [ω.normalized]

theorem record_probability_agrees (ω : RecordFunctional ι) (E : Effect ι) :
    (ω.onEffects.prob E : ℂ) = ω.expectation E.val := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (record_effect_nonneg ω E)).2

/-- The H1 Gram preparation induces a normalized probability on all effects. -/
theorem triangle_born {W : CodeShadow.SliceTriple ι ℂ} (hW : CodeShadow.HasTriangleContent W) :
    ∃ μ : EffectProbability ι, ∀ E : Effect ι, (μ.prob E : ℂ) = (triangleDensity W * E.val).trace := by
  obtain ⟨ω, hω⟩ := triangle_record hW
  exact ⟨ω.onEffects, fun E => (record_probability_agrees ω E).trans (hω E.val)⟩

/-- An effect transported to the initial time by a unitary. -/
def pullbackEffect (U : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (E : Effect ι) : Effect ι :=
  ⟨Uᴴ * E.val * U, star_left_conjugate_nonneg E.2.1 U, by
    have h := star_left_conjugate_le_conjugate E.2.2 U
    rw [mul_one, (Unitary.mem_iff.mp hU).1] at h
    exact h⟩

/-- A single Busch density gives both descriptions of each outcome: evolve the state
forward, or transport the measured effect back to the preparation time. -/
theorem born_unitary_transport (μ : EffectProbability ι) :
    ∃ ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (∀ E : Effect ι, (μ.prob E : ℂ) = (ρ * E.val).trace) ∧
      ∀ (U : Matrix ι ι ℂ) (hU : U ∈ unitary _) (E : Effect ι),
        (μ.prob (pullbackEffect U hU E) : ℂ) = (U * ρ * Uᴴ * E.val).trace := by
  obtain ⟨ρ, hp, ht, hE⟩ := μ.born_rule
  refine ⟨ρ, hp, ht, hE, fun U hU E => ?_⟩
  rw [hE]
  change (ρ * (Uᴴ * E.val * U)).trace = _
  calc _ = ((ρ * Uᴴ * E.val) * U).trace := by simp [Matrix.mul_assoc]
       _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- The five finite-dimensional conclusions. The slice triple supplies the H1
witness. The operational laws quantify over admitted record functionals and
effect probabilities. The dynamics uses the displayed finite matrix model. -/
structure FiniteQuantumLaws (n : ℕ) [NeZero n] (W : Fin 3 → Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- Among polynomials in the entries without conjugates, the phase-invariant records
  consist exactly of linear combinations of closed loop monomials. -/
  loops : ∀ p : MvPolynomial (Entry (Fin 3) (Fin n)) ℂ,
    IsClockRecord p ↔ ∀ d ∈ p.support, ClosedLoops d
  /-- Each ordinary trace word expands in these loop monomials. -/
  traces : ∀ (w : List (Fin 3)) d, d ∈ (wordTrace (V := Fin n) w).support → ClosedLoops d
  /-- Positivity on squares and normalization select exactly one density for each expectation. -/
  states : ∀ ω : RecordFunctional (Fin n), ∃! ρ : Matrix (Fin n) (Fin n) ℂ,
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ A, ω.expectation A = (ρ * A).trace
  /-- The state is a unit-vector expectation in the doubled coordinate Hilbert space. -/
  hilbert : ∀ ω : RecordFunctional (Fin n), ∃ ψ : EuclideanSpace ℂ (Fin n × Fin n), ‖ψ‖ = 1 ∧
    ∀ A : Matrix (Fin n) (Fin n) ℂ,
      ω.expectation A = ⟪ψ, ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ A).toEuclideanLin ψ⟫_ℂ
  /-- A positive additive effect probability has one density valid for all measurement choices. -/
  born : ∀ μ : EffectProbability (Fin n), ∃ ρ : Matrix (Fin n) (Fin n) ℂ,
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ E : Effect (Fin n), (μ.prob E : ℂ) = (ρ * E.val).trace
  /-- The overlap of ray projectors gives the pure-state probability. -/
  rays : ∀ ψ e : EuclideanSpace ℂ (Fin n),
    (vecMulVec ψ.ofLp (star ψ.ofLp) * vecMulVec e.ofLp (star e.ofLp)).trace =
      (Complex.normSq ⟪ψ, e⟫_ℂ : ℂ)
  /-- Finite multiplication determines the rescaled commutator for all lifted modes. -/
  bracket : ∀ m k : ℤ × ℤ,
    (1 / (Complex.I * (hbar n : ℂ))) •
      (weylMode n m * weylMode n k - weylMode n k * weylMode n m) =
      ((2 * Real.sin (Real.pi * cross m k / n) / hbar n : ℝ) : ℂ) • weylMode n (m+k)
  /-- All Lax trajectories conserve their spectrum and every trace power. -/
  casimirs : ∀ (F B : ℝ → Matrix (Fin n) (Fin n) ℂ),
    (∀ t, HasDerivAt F (B t * F t - F t * B t) t) → ∀ s t,
      (F s).charpoly = (F t).charpoly ∧ ∀ k : ℕ, (F s ^ k).trace = (F t ^ k).trace
  /-- Any solution starting at a density follows the unitary orbit and stays a density. -/
  evolution : ∀ (H : Matrix (Fin n) (Fin n) ℂ), H.IsHermitian →
    ∀ (ρ : ℝ → Matrix (Fin n) (Fin n) ℂ), (ρ 0).PosSemidef → (ρ 0).trace = 1 →
      (∀ t, HasDerivAt ρ ((-Complex.I / (hbar n : ℂ)) • (H * ρ t - ρ t * H)) t) →
      ∀ t, let U := propagator H (hbar n) t
           U ∈ unitary _ ∧ ρ t = U * ρ 0 * Uᴴ ∧ (ρ t).PosSemidef ∧ (ρ t).trace = 1
  /-- At fixed modes the rescaled structure constant tends to its Poisson value. -/
  poisson : ∀ d : ℤ, Tendsto (fun N : ℕ => 2 * Real.sin (Real.pi * d / N) / hbar N)
    atTop (𝓝 (d : ℝ))
  /-- The Poisson limit holds along the largest matrix sides admitted by the K41 record. -/
  classicalLimit : ∀ (c : ℝ), 0 < c → ∀ d : ℤ,
    let N := fun R => Whole.maximalRecordSide (Whole.k41Cutoff c R)
    Tendsto (fun R => hbar (N R)) atTop (𝓝 0) ∧
      Tendsto (fun R => 2 * Real.sin (Real.pi * d / N R) / hbar (N R)) atTop (𝓝 (d : ℝ))
  /-- A nonzero bipartite wavefunction factors precisely at Schmidt rank one. -/
  products : ∀ ψ : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ), ψ ≠ 0 → (IsProduct ψ ↔ schmidtRank ψ = 1)
  /-- On normalized amplitudes the reduced density has rank one precisely for a product. -/
  reduction : ∀ ψ : (Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ),
    (∑ i, ∑ j, (Complex.normSq (coefficients ψ i j) : ℂ)) = 1 →
      ((reducedLeft ψ).rank = 1 ↔ IsProduct ψ)
  /-- Every multiplication-tensor cut has rank n². -/
  cutRanks : ∀ k : Fin 3,
    (cuts (tripleCoefficients (Site n) (multiplicationVector n)) k).rank = n*n
  /-- The full tensor needs strictly more product terms for side at least two. -/
  wholeRank : ∀ (t : ℕ) (x y z : Fin t → Site n → ℂ),
    multiplicationVector n = ∑ s, x s ⊗ₜ[ℂ] (y s ⊗ₜ[ℂ] z s) → n*n + 1 ≤ t
  /-- Normalizing the squared obstruction supplies a particular preparation from H1. -/
  preparation : (triangleDensity W).PosSemidef ∧ (triangleDensity W).trace = 1 ∧
    ∃ ω : RecordFunctional (Fin n), ∀ A, ω.expectation A = (triangleDensity W * A).trace
  /-- The same preparation yields probabilities on all effects of the observed slice space. -/
  outcomes : ∃ μ : EffectProbability (Fin n), ∀ E : Effect (Fin n),
    (μ.prob E : ℂ) = (triangleDensity W * E.val).trace
  /-- The supplied slices remain outside the closure of the restricted product channels. -/
  obstruction : W ∉ closure (productChannels (Fin n))

/-- Q1–Q5 for a finite complex whole with a nonzero separating test. The lower
bound for the multiplication tensor needs side at least two. The semiclassical
limit needs only the proved K41 record growth. -/
theorem quantum_from_nine_fourths (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    (W : CodeShadow.SliceTriple (Fin n) ℂ) (hW : CodeShadow.HasTriangleContent W) :
    FiniteQuantumLaws n W where
  loops := clockRecord_iff_closedLoops
  traces := wordTrace_is_loop_sum
  states := record_density_unique
  hilbert := record_hilbert_realization
  born := EffectProbability.born_rule
  rays := pure_born_probability
  bracket := rescaled_weyl_bracket n
  casimirs F B h s t := ⟨lax_isospectral h s t, fun k => lax_trace_powers h k s t⟩
  evolution H hH ρ hp ht h t := by
    have he := von_neumann_solution hH (hbar n) ρ h t
    refine ⟨propagator_unitary hH _ _, he, ?_⟩
    rw [he]
    exact propagator_preserves_density hH hp ht _ _
  poisson := poisson_coefficient_limit
  classicalLimit := record_side_classical_limit
  products _ := product_iff_schmidt_one
  reduction ψ hψ := (reduced_pure_iff_product hψ).2.2
  cutRanks := multiplication_cut_ranks n
  wholeRank _ := multiplication_product_lower_bound hn
  preparation := ⟨(triangle_preparation hW).1, (triangle_preparation hW).2, triangle_record hW⟩
  outcomes := triangle_born hW
  obstruction := separating_excludes_channel_closure W hW

/-- The explicit two-dimensional Navier–Stokes probe prepares the maximally mixed
state by the squared-obstruction prescription: its Gram matrix is 16 times the identity. -/
theorem galerkin_prepared_density (T : Triads.Truncation) (hsub : Triads.witnessK ⊆ T.K) :
    triangleDensity (Triads.nsSlicesC T) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have test : CodeShadow.triangleObstruction (Triads.nsSlicesC T) = !![(0 : ℂ), -4; 4, 0] := by
    unfold CodeShadow.triangleObstruction Whole.separatingTest
    rw [Triads.nsSlicesC_zero T hsub, Triads.nsSlicesC_one T hsub, Triads.nsSlicesC_two T hsub,
      Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have h4 : (starRingEnd ℂ) 4 = 4 := Complex.conj_ofNat 4
  unfold triangleDensity
  rw [test]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply, h4]

/-- The finite Galerkin witness from the library discharges H1 for its observed slices. -/
theorem galerkin_quantum (T : Triads.Truncation) (hsub : Triads.witnessK ⊆ T.K) :
    FiniteQuantumLaws 2 (Triads.nsSlicesC T) :=
  quantum_from_nine_fourths 2 (by decide) _ (Triads.galerkin_separatingTest_complex_ne_zero T hsub)

end

end Unification.Quantum

#print axioms Unification.Quantum.record_effect_nonneg
#print axioms Unification.Quantum.record_probability_agrees
#print axioms Unification.Quantum.triangle_born
#print axioms Unification.Quantum.born_unitary_transport
#print axioms Unification.Quantum.quantum_from_nine_fourths
#print axioms Unification.Quantum.galerkin_prepared_density
#print axioms Unification.Quantum.galerkin_quantum
