import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real

/-! The separating test `M₁ adj(M₀) M₂ - M₂ adj(M₀) M₁`:
vanishes identically on simultaneously diagonalizable triples `Mᵢ = U Dᵢ V`
over any commutative ring, passes to entrywise limits over the reals, and is
nonzero on the 4 × 4 left-multiplication slices `(L I, L E₁₂, L E₂₁)` of
2 × 2 matrix multiplication. On slices of side `c`, nonvanishing certifies
border rank above `c`. This bound certifies excess over the largest flattening
rank when all three legs have dimension `c`. -/

namespace Whole

open Matrix Filter
open scoped Topology

section AlgebraicIdentity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The separating test expression `M₁ * adjugate M₀ * M₂ - M₂ * adjugate M₀ * M₁`.
The Fourier Galerkin witness in `Unification.Hinge.H1` exercises this test at slice
side `c = 2 < 3`. The `n^(9/4)` term in its Reynolds ladder comes from the K41 record
field. The structure-preserving Zeitlin truncation carries a matrix product restriction
(`Unification.OmegaMoves.matrixMul_restricts_commutator`), which supplies the finite-size
product rank gap. -/
def separatingTest (M0 M1 M2 : Matrix ι ι R) : Matrix ι ι R :=
  M1 * adjugate M0 * M2 - M2 * adjugate M0 * M1

/-- Auxiliary factorization of `M₁ * adjugate M₀ * M₂` when `Mᵢ = U * diagonal (d i) * V`. -/
theorem mul_adjugate_mul_of_diagonal (U V : Matrix ι ι R) (d0 d1 d2 : ι → R) :
    (U * diagonal d1 * V) * adjugate (U * diagonal d0 * V) * (U * diagonal d2 * V) =
      (U.det * V.det) •
        (U * (diagonal d1 * adjugate (diagonal d0) * diagonal d2) * V) := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib]
  calc
    (U * diagonal d1 * V) * (adjugate V * (adjugate (diagonal d0) * adjugate U)) *
        (U * diagonal d2 * V)
      = U * diagonal d1 * (V * adjugate V) * adjugate (diagonal d0) *
          (adjugate U * U) * diagonal d2 * V := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal d1 * (V.det • (1 : Matrix ι ι R)) * adjugate (diagonal d0) *
          (U.det • (1 : Matrix ι ι R)) * diagonal d2 * V := by
        rw [mul_adjugate, adjugate_mul]
    _ = (U.det * V.det) •
          (U * (diagonal d1 * adjugate (diagonal d0) * diagonal d2) * V) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul, Matrix.mul_assoc]

/-- Over any commutative ring, if `M i = U * diagonal (d i) * V` for `i = 0, 1, 2`
with arbitrary square matrices `U` and `V`, then the separating test vanishes. -/
theorem separatingTest_simultaneous_diagonal (U V : Matrix ι ι R)
    (d : Fin 3 → ι → R) (M : Fin 3 → Matrix ι ι R)
    (hM : ∀ i, M i = U * diagonal (d i) * V) :
    separatingTest (M 0) (M 1) (M 2) = 0 := by
  unfold separatingTest
  rw [hM 0, hM 1, hM 2,
    mul_adjugate_mul_of_diagonal U V (d 0) (d 1) (d 2),
    mul_adjugate_mul_of_diagonal U V (d 0) (d 2) (d 1)]
  have hcomm : diagonal (d 1) * adjugate (diagonal (d 0)) * diagonal (d 2) =
      diagonal (d 2) * adjugate (diagonal (d 0)) * diagonal (d 1) := by
    rw [adjugate_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  rw [hcomm, sub_self]

end AlgebraicIdentity

section LimitForm

/-- The separating test is continuous in the entries of `(M0, M1, M2)` over any
topological commutative ring. -/
theorem continuous_separatingTest {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (fun p : Matrix ι ι R × Matrix ι ι R × Matrix ι ι R =>
      separatingTest p.1 p.2.1 p.2.2) := by
  unfold separatingTest
  have h0 : Continuous (fun p : Matrix ι ι R × Matrix ι ι R × Matrix ι ι R => p.1) :=
    continuous_fst
  have h1 : Continuous (fun p : Matrix ι ι R × Matrix ι ι R × Matrix ι ι R => p.2.1) :=
    continuous_fst.comp continuous_snd
  have h2 : Continuous (fun p : Matrix ι ι R × Matrix ι ι R × Matrix ι ι R => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hadj : Continuous (fun p : Matrix ι ι R × Matrix ι ι R × Matrix ι ι R => adjugate p.1) :=
    h0.matrix_adjugate
  exact ((h1.mul hadj).mul h2).sub ((h2.mul hadj).mul h1)

/-- Limit form over any Hausdorff topological commutative ring: if sequences of
simultaneously diagonalizable triples converge entrywise to `M`, then the separating
test vanishes on `M`. -/
theorem separatingTest_limit {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    (U V : ℕ → Matrix ι ι R) (d : ℕ → Fin 3 → ι → R)
    (Mseq : ℕ → Fin 3 → Matrix ι ι R) (M : Fin 3 → Matrix ι ι R)
    (hseq : ∀ k i, Mseq k i = U k * diagonal (d k i) * V k)
    (hlim : ∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (M i r c))) :
    separatingTest (M 0) (M 1) (M 2) = 0 := by
  have hmul : ∀ {A B : ℕ → Matrix ι ι R} {A₀ B₀ : Matrix ι ι R},
      (∀ r c, Tendsto (fun k => A k r c) atTop (𝓝 (A₀ r c))) →
      (∀ r c, Tendsto (fun k => B k r c) atTop (𝓝 (B₀ r c))) →
      ∀ r c, Tendsto (fun k => (A k * B k) r c) atTop (𝓝 ((A₀ * B₀) r c)) := by
    intro A B A₀ B₀ hA hB r c
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun j _ => (hA r j).mul (hB j c)
  have hdet : ∀ {A : ℕ → Matrix ι ι R} {A₀ : Matrix ι ι R},
      (∀ r c, Tendsto (fun k => A k r c) atTop (𝓝 (A₀ r c))) →
      Tendsto (fun k => (A k).det) atTop (𝓝 A₀.det) := by
    intro A A₀ hA
    simp only [Matrix.det_apply]
    exact tendsto_finsetSum Finset.univ fun σ _ =>
      (tendsto_finsetProd Finset.univ fun j _ => hA (σ j) j).const_smul (Equiv.Perm.sign σ)
  have hadj : ∀ r c, Tendsto (fun k => adjugate (Mseq k 0) r c) atTop
      (𝓝 (adjugate (M 0) r c)) := by
    intro r c
    simp only [Matrix.adjugate_apply]
    apply hdet
    intro p q
    by_cases hpc : p = c
    · subst hpc
      simp only [Matrix.updateRow_self]
      exact tendsto_const_nhds
    · simp only [Matrix.updateRow_ne hpc]
      exact hlim 0 p q
  have h12 := hmul (hmul (hlim 1) hadj) (hlim 2)
  have h21 := hmul (hmul (hlim 2) hadj) (hlim 1)
  ext r c
  have htend : Tendsto (fun k => separatingTest (Mseq k 0) (Mseq k 1) (Mseq k 2) r c) atTop
      (𝓝 (separatingTest (M 0) (M 1) (M 2) r c)) := by
    simpa only [separatingTest, Matrix.sub_apply] using (h12 r c).sub (h21 r c)
  have hzero : ∀ k, separatingTest (Mseq k 0) (Mseq k 1) (Mseq k 2) r c = 0 := fun k => by
    rw [separatingTest_simultaneous_diagonal (U k) (V k) (d k) (Mseq k) (hseq k),
      Matrix.zero_apply]
  have htend0 : Tendsto (fun k => separatingTest (Mseq k 0) (Mseq k 1) (Mseq k 2) r c) atTop
      (𝓝 (0 : R)) :=
    tendsto_const_nhds.congr fun k => (hzero k).symm
  exact tendsto_nhds_unique htend htend0

/-- Limit form of the separating test over the real numbers. -/
theorem separatingTest_limit_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : ℕ → Matrix ι ι ℝ) (d : ℕ → Fin 3 → ι → ℝ)
    (Mseq : ℕ → Fin 3 → Matrix ι ι ℝ) (M : Fin 3 → Matrix ι ι ℝ)
    (hseq : ∀ k i, Mseq k i = U k * diagonal (d k i) * V k)
    (hlim : ∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (M i r c))) :
    separatingTest (M 0) (M 1) (M 2) = 0 :=
  separatingTest_limit U V d Mseq M hseq hlim

end LimitForm

section Witness

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The matrix of left multiplication `B ↦ X * B` in the standard basis of matrix units. -/
noncomputable def leftMulMatrix (X : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R :=
  LinearMap.toMatrix (Matrix.stdBasis R ι ι) (Matrix.stdBasis R ι ι) (LinearMap.mulLeft R X)

theorem leftMulMatrix_apply (X : Matrix ι ι R) (a b c d : ι) :
    leftMulMatrix X (a, b) (c, d) = if b = d then X a c else 0 := by
  rw [leftMulMatrix, LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  simp [Matrix.stdBasis, Matrix.mul_apply, Matrix.single, ite_and, eq_comm]

theorem leftMulMatrix_one :
    leftMulMatrix (1 : Matrix ι ι R) = 1 := by
  unfold leftMulMatrix
  have h : LinearMap.mulLeft R (1 : Matrix ι ι R) = LinearMap.id := by
    ext B i j
    simp
  rw [h, LinearMap.toMatrix_id]

theorem leftMulMatrix_mul (X Y : Matrix ι ι R) :
    leftMulMatrix (X * Y) = leftMulMatrix X * leftMulMatrix Y := by
  unfold leftMulMatrix
  have h : LinearMap.mulLeft R (X * Y) =
      (LinearMap.mulLeft R X).comp (LinearMap.mulLeft R Y) := by
    ext B i j
    simp
  rw [h, LinearMap.toMatrix_comp (Matrix.stdBasis R ι ι) (Matrix.stdBasis R ι ι)
    (Matrix.stdBasis R ι ι)]

theorem leftMulMatrix_sub (X Y : Matrix ι ι R) :
    leftMulMatrix (X - Y) = leftMulMatrix X - leftMulMatrix Y := by
  unfold leftMulMatrix
  have h : LinearMap.mulLeft R (X - Y) =
      LinearMap.mulLeft R X - LinearMap.mulLeft R Y := by
    ext B i j
    simp [sub_mul]
  rw [h, map_sub]

/-- On the 4 × 4 left-multiplication slices `(L I, L E₁₂, L E₂₁)` of 2 × 2 matrix
multiplication over any commutative ring, the separating test equals `L (E₁₁ - E₂₂)`. -/
theorem separatingTest_witness_eq :
    separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) R))
      (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : R)))
      (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : R))) =
    leftMulMatrix (Matrix.single (0 : Fin 2) 0 (1 : R) - Matrix.single (1 : Fin 2) 1 (1 : R)) := by
  unfold separatingTest
  rw [leftMulMatrix_one, Matrix.adjugate_one, mul_one, mul_one,
    ← leftMulMatrix_mul, ← leftMulMatrix_mul, ← leftMulMatrix_sub]
  simp [Matrix.single_mul_single_same]

/-- The `(E₁₁, E₁₁)` entry of the witness separating test equals `1`. -/
theorem separatingTest_witness_entry :
    separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) R))
      (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : R)))
      (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : R))) (0, 0) (0, 0) = 1 := by
  rw [separatingTest_witness_eq, leftMulMatrix_apply]
  simp [Matrix.single]

/-- Over any nontrivial commutative ring (such as `ℤ`, `ℚ`, or `ℝ`), the witness
separating test is nonzero. -/
theorem separatingTest_witness_ne_zero [Nontrivial R] :
    separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) R))
      (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : R)))
      (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : R))) ≠ 0 := by
  intro h
  have h1 := separatingTest_witness_entry (R := R)
  rw [h, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- Concrete integer witness: the separating test on `(L I, L E₁₂, L E₂₁)` over `ℤ` is nonzero. -/
theorem separatingTest_witness_int_ne_zero :
    separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) ℤ))
      (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℤ)))
      (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℤ))) ≠ 0 :=
  separatingTest_witness_ne_zero

/-- Concrete rational witness: the separating test on `(L I, L E₁₂, L E₂₁)` over `ℚ` is nonzero. -/
theorem separatingTest_witness_rat_ne_zero :
    separatingTest (leftMulMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ))
      (leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℚ)))
      (leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℚ))) ≠ 0 :=
  separatingTest_witness_ne_zero

/-- Consequence over `ℝ`: the 2 × 2 matrix multiplication slice triple `(L I, L E₁₂, L E₂₁)`
cannot be realized even as an entrywise limit of simultaneously diagonalizable triples
`Uₖ Dₖ⁽ⁱ⁾ Vₖ`. -/
theorem witness_not_limit_of_simultaneous_diagonal :
    ¬ ∃ (U V : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (d : ℕ → Fin 3 → (Fin 2 × Fin 2) → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * diagonal (d k i) * V k) ∧
        let M : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
          ![leftMulMatrix 1,
            leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
            leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
        ∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (M i r c)) := by
  rintro ⟨U, V, d, Mseq, hseq, hlim⟩
  let M : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    ![leftMulMatrix 1,
      leftMulMatrix (Matrix.single (0 : Fin 2) 1 (1 : ℝ)),
      leftMulMatrix (Matrix.single (1 : Fin 2) 0 (1 : ℝ))]
  have h0 : separatingTest (M 0) (M 1) (M 2) = 0 :=
    separatingTest_limit_real U V d Mseq M hseq hlim
  exact separatingTest_witness_ne_zero (R := ℝ) h0

end Witness

end Whole
