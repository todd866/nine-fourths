import Whole.CutsVsWhole
import Whole.SeparatingTest
import Unification.Quantum.PartialTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace

/-!
# Entanglement across cuts

A bipartite vector has a coefficient matrix in the product basis. Its left reduced
density matrix is the Gram matrix of the coefficient rows. For three factors the
three matrix ranks measure separate cuts. The multiplication tensor demonstrates
why they do not determine the number of product vectors needed for the whole.

These are finite-dimensional algebraic statements. The application of the
separating test to a physical whole assumes a nonzero test on its observed slices.
-/

namespace Unification.Quantum

open Matrix
open scoped TensorProduct ComplexOrder

noncomputable section

section MatrixBipartite

/-- Pure bipartite density matrix `|ψ⟩⟨ψ|` on `A × B` associated with a coefficient matrix
`M : Matrix A B ℂ`. -/
def pureDensityOfMatrix {A B : Type*} (M : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  vecMulVec (fun p => M p.1 p.2) (star fun p => M p.1 p.2)

@[simp]
theorem pureDensityOfMatrix_apply {A B : Type*} (M : Matrix A B ℂ) (p q : A × B) :
    pureDensityOfMatrix M p q = M p.1 p.2 * star (M q.1 q.2) := rfl

/-- `pureDensityOfMatrix M` is positive semidefinite for every coefficient matrix `M`. -/
theorem pureDensityOfMatrix_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) : (pureDensityOfMatrix M).PosSemidef :=
  posSemidef_vecMulVec_self_star (fun p : A × B => M p.1 p.2)

/-- Reduced density matrix `M * Mᴴ` on the left factor `A` for a bipartite coefficient matrix. -/
def reducedLeftOfMatrix {A B : Type*} [Fintype B] (M : Matrix A B ℂ) : Matrix A A ℂ :=
  M * Mᴴ

/-- Reduced density matrix `Mᵀ * (Mᵀ)ᴴ` on the right factor `B` for a bipartite coefficient
matrix (exact partial trace over `A`). -/
def reducedRightOfMatrix {A B : Type*} [Fintype A] (M : Matrix A B ℂ) : Matrix B B ℂ :=
  Mᵀ * (Mᵀ)ᴴ

/-- `reducedLeftOfMatrix M` is positive semidefinite. -/
theorem reducedLeftOfMatrix_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) : (reducedLeftOfMatrix M).PosSemidef :=
  posSemidef_self_mul_conjTranspose M

/-- `reducedRightOfMatrix M` is positive semidefinite. -/
theorem reducedRightOfMatrix_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) : (reducedRightOfMatrix M).PosSemidef :=
  posSemidef_self_mul_conjTranspose Mᵀ

/-- `reducedRightOfMatrix M = Mᵀ * (Mᵀ)ᴴ` equals the transpose of the column Gram matrix
`Mᴴ * M`. -/
theorem reducedRightOfMatrix_eq_conjTranspose_mul_self_transpose {A B : Type*} [Fintype A]
    (M : Matrix A B ℂ) : reducedRightOfMatrix M = (Mᴴ * M)ᵀ := by
  ext j₁ j₂
  simp only [reducedRightOfMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Trace of `pureDensityOfMatrix M` equals `Tr(M * Mᴴ)`. -/
theorem pureDensityOfMatrix_trace {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) : (pureDensityOfMatrix M).trace = (reducedLeftOfMatrix M).trace := by
  simp only [Matrix.trace, Matrix.diag, pureDensityOfMatrix_apply, reducedLeftOfMatrix,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

/-- Left and right reduced matrices of `M` have equal trace. -/
theorem reducedRightOfMatrix_trace {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) : (reducedRightOfMatrix M).trace = (reducedLeftOfMatrix M).trace := by
  rw [reducedRightOfMatrix_eq_conjTranspose_mul_self_transpose, Matrix.trace_transpose,
    Matrix.trace_mul_comm, reducedLeftOfMatrix]

/-- Partial trace over the right factor `B` of `pureDensityOfMatrix M` is `M * Mᴴ`. -/
theorem partialTraceRight_pureDensityOfMatrix {A B : Type*} [Fintype B]
    (M : Matrix A B ℂ) : partialTraceRight (pureDensityOfMatrix M) = reducedLeftOfMatrix M := by
  ext i₁ i₂
  simp [partialTraceRight, pureDensityOfMatrix, reducedLeftOfMatrix, vecMulVec_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Partial trace over the left factor `A` of `pureDensityOfMatrix M` is `Mᵀ * (Mᵀ)ᴴ`. -/
theorem partialTraceLeft_pureDensityOfMatrix {A B : Type*} [Fintype A]
    (M : Matrix A B ℂ) : partialTraceLeft (pureDensityOfMatrix M) = reducedRightOfMatrix M := by
  ext j₁ j₂
  simp [partialTraceLeft, pureDensityOfMatrix, reducedRightOfMatrix, vecMulVec_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- A bipartite coefficient matrix `M` represents a product state iff it is an outer product
`vecMulVec u v`. -/
def IsProductMatrix {A B : Type*} (M : Matrix A B ℂ) : Prop :=
  ∃ (u : A → ℂ) (v : B → ℂ), M = vecMulVec u v

/-- A nonzero bipartite coefficient matrix is a product matrix iff its rank is one. -/
theorem isProductMatrix_iff_rank_eq_one {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] {M : Matrix A B ℂ} (hM : M ≠ 0) :
    IsProductMatrix M ↔ M.rank = 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hM (Matrix.ext h)
  let S := Submodule.span ℂ (Set.range M.col)
  have mem (k : B) : M.col k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  have nonzero : M.col j ≠ 0 := fun h => hij (congrFun h i)
  constructor
  · rintro ⟨u, v, rfl⟩
    have bound : (vecMulVec u v).rank ≤ 1 := rank_vecMulVec_le u v
    have pos : 0 < (vecMulVec u v).rank := by
      rw [rank_eq_finrank_span_cols]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_, mem j⟩, fun h => nonzero (congrArg Subtype.val h)⟩
    omega
  · intro hr
    have hs : Module.finrank ℂ S = 1 := M.rank_eq_finrank_span_cols.symm.trans hr
    have span := eq_span_singleton_of_mem_of_finrank_eq_one hs (mem j) nonzero
    have multiple (k : B) : ∃ c : ℂ, c • M.col j = M.col k := by
      apply Submodule.mem_span_singleton.mp
      rw [← span]
      exact mem k
    choose v hv using multiple
    refine ⟨M.col j, v, ?_⟩
    ext i' k
    simpa [vecMulVec, mul_comm] using (congrFun (hv k) i').symm

end MatrixBipartite

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Coordinates of a tensor in the two standard bases. -/
def coefficients :
    ((a → ℂ) ⊗[ℂ] (b → ℂ)) ≃ₗ[ℂ] Matrix a b ℂ :=
  TensorProduct.comm .. ≪≫ₗ TensorProduct.piScalarRight ℂ ℂ (b → ℂ) a ≪≫ₗ
    Matrix.ofLinearEquiv ℂ

omit [Fintype b] [DecidableEq b] in
theorem coefficients_tmul (u : a → ℂ) (v : b → ℂ) :
    coefficients (u ⊗ₜ[ℂ] v) = vecMulVec u v := by
  ext i j
  simp [coefficients, vecMulVec]

/-- The Schmidt rank counts the dimension of the column space of the amplitudes. -/
def schmidtRank (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : ℕ := (coefficients ψ).rank

/-- A product state is a simple tensor. The state theorems exclude the zero vector. -/
def IsProduct (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : Prop :=
  ∃ u v, ψ = u ⊗ₜ[ℂ] v

omit [DecidableEq b] in
/-- A nonzero wavefunction is a product precisely when its Schmidt rank is one. -/
theorem product_iff_schmidt_one {ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)} (hψ : ψ ≠ 0) :
    IsProduct ψ ↔ schmidtRank ψ = 1 := by
  let C := coefficients ψ
  have nz : C ≠ 0 := fun h => hψ (coefficients.map_eq_zero_iff.mp h)
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  let S := Submodule.span ℂ (Set.range C.col)
  have mem (k : b) : C.col k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  have nonzero : C.col j ≠ 0 := fun h => hij (congrFun h i)
  change IsProduct ψ ↔ C.rank = 1
  constructor
  · rintro ⟨u, v, h⟩
    have bound : C.rank ≤ 1 := by
      change (coefficients ψ).rank ≤ 1
      rw [h, coefficients_tmul]
      exact rank_vecMulVec_le _ _
    have pos : 0 < C.rank := by
      rw [rank_eq_finrank_span_cols]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_, mem j⟩, fun h => nonzero (congrArg Subtype.val h)⟩
    omega
  · intro hr
    have hs : Module.finrank ℂ S = 1 := C.rank_eq_finrank_span_cols.symm.trans hr
    have span := eq_span_singleton_of_mem_of_finrank_eq_one hs (mem j) nonzero
    have multiple (k : b) : ∃ c : ℂ, c • C.col j = C.col k := by
      apply Submodule.mem_span_singleton.mp
      rw [← span]
      exact mem k
    choose v hv using multiple
    refine ⟨C.col j, v, coefficients.injective ?_⟩
    rw [coefficients_tmul]
    ext i k
    simpa [C, vecMulVec, mul_comm] using (congrFun (hv k) i).symm

/-- Partial trace of the vector projector over the second standard basis. -/
def reducedLeft (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : Matrix a a ℂ :=
  coefficients ψ * (coefficients ψ)ᴴ

/-- Joint pure-state density matrix `|ψ⟩⟨ψ|` on `a × b` associated with a bipartite tensor `ψ`. -/
def pureDensity (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : Matrix (a × b) (a × b) ℂ :=
  pureDensityOfMatrix (coefficients ψ)

/-- Partial trace of the vector projector over the first standard basis:
`ρ_B = Tr_A(|ψ⟩⟨ψ|) = Cᵀ (Cᵀ)ᴴ = (Cᴴ C)ᵀ`. -/
def reducedRight (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : Matrix b b ℂ :=
  reducedRightOfMatrix (coefficients ψ)

omit [DecidableEq b] in
/-- A bipartite tensor is a product state iff its coefficient matrix is a product matrix. -/
theorem isProduct_iff_isProductMatrix (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    IsProduct ψ ↔ IsProductMatrix (coefficients ψ) := by
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, coefficients_tmul u v⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u, v, coefficients.injective (h.trans (coefficients_tmul u v).symm)⟩

/-- `reducedRight ψ` equals the transpose of `(coefficients ψ)ᴴ * coefficients ψ`. -/
theorem reducedRight_eq_conjTranspose_mul_self_transpose (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    reducedRight ψ = ((coefficients ψ)ᴴ * coefficients ψ)ᵀ :=
  reducedRightOfMatrix_eq_conjTranspose_mul_self_transpose (coefficients ψ)

/-- Tracing out `b` from `pureDensity ψ` recovers `reducedLeft ψ`. -/
theorem partialTraceRight_pureDensity (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    partialTraceRight (pureDensity ψ) = reducedLeft ψ :=
  partialTraceRight_pureDensityOfMatrix (coefficients ψ)

/-- Tracing out `a` from `pureDensity ψ` recovers `reducedRight ψ`. -/
theorem partialTraceLeft_pureDensity (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    partialTraceLeft (pureDensity ψ) = reducedRight ψ :=
  partialTraceLeft_pureDensityOfMatrix (coefficients ψ)

/-- `reducedRight ψ` is positive semidefinite for every bipartite vector `ψ`. -/
theorem reducedRight_posSemidef (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedRight ψ).PosSemidef :=
  reducedRightOfMatrix_posSemidef (coefficients ψ)

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq b] in
/-- The trace of the reduction is the squared norm in the tensor product basis. -/
theorem reduced_trace (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedLeft ψ).trace = ∑ i, ∑ j, (Complex.normSq (coefficients ψ i j) : ℂ) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply]
  rw (config := { transparency := .default }) [reducedLeft, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]

/-- The trace of `reducedRight ψ` equals the squared norm of `ψ` in the product basis. -/
theorem reducedRight_trace (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedRight ψ).trace = ∑ i, ∑ j, (Complex.normSq (coefficients ψ i j) : ℂ) :=
  (reducedRightOfMatrix_trace (coefficients ψ)).trans (reduced_trace ψ)

/-- The matrix rank of `reducedRight ψ` equals `schmidtRank ψ`. -/
theorem reducedRight_rank_eq_schmidtRank (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedRight ψ).rank = schmidtRank ψ := by
  rw [reducedRight, reducedRightOfMatrix, Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_transpose, schmidtRank]

/-- Left and right reduced density matrices have identical support rank (`rank ρ_A = rank ρ_B`). -/
theorem reducedLeft_rank_eq_reducedRight_rank (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedLeft ψ).rank = (reducedRight ψ).rank := by
  rw [reducedLeft, Matrix.rank_self_mul_conjTranspose, reducedRight_rank_eq_schmidtRank,
    schmidtRank]

omit [DecidableEq b] in
/-- A normalized wavefunction reduces to a positive, trace-one state. Its support
is one-dimensional (the density-matrix purity criterion) iff the vector is a product. -/
theorem reduced_pure_iff_product {ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)}
    (unit : (∑ i, ∑ j, (Complex.normSq (coefficients ψ i j) : ℂ)) = 1) :
    (reducedLeft ψ).PosSemidef ∧ (reducedLeft ψ).trace = 1 ∧
    ((reducedLeft ψ).rank = 1 ↔ IsProduct ψ) := by
  have nz : ψ ≠ 0 := by rintro rfl; simp at unit
  exact ⟨posSemidef_self_mul_conjTranspose _, (reduced_trace ψ).trans unit,
    (rank_self_mul_conjTranspose _).congr_left.trans (product_iff_schmidt_one nz).symm⟩

omit [DecidableEq b] in
/-- For a normalized reduction the rank-one criterion also says exactly that the
density matrix is a projection. This identifies purity directly from its operator. -/
theorem reduced_projector_iff_product {ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)}
    (unit : (∑ i, ∑ j, (Complex.normSq (coefficients ψ i j) : ℂ)) = 1) :
    IsIdempotentElem (reducedLeft ψ) ↔ IsProduct ψ := by
  let ρ := reducedLeft ψ
  obtain ⟨_, tr, rank_iff⟩ := reduced_pure_iff_product unit
  constructor
  · intro h
    have e : IsIdempotentElem ρ.toLin' := by
      change ρ.toLin'.comp ρ.toLin' = ρ.toLin'
      rw [← Matrix.toLin'_mul, h.eq]
    have he := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr e).trace
    rw [Matrix.trace_toLin'_eq, show ρ.trace = 1 from tr] at he
    apply rank_iff.mp
    change Module.finrank ℂ (LinearMap.range ρ.toLin') = 1
    exact_mod_cast he.symm
  · intro h
    have rankOne := rank_iff.mpr h
    let w := (coefficients (a := a) (b := a)).symm ρ
    have hw : w ≠ 0 := by
      intro hz
      have zero : ρ = 0 := by simpa [w] using congrArg coefficients hz
      change ρ.trace = 1 at tr
      simp [zero] at tr
    have rankW : schmidtRank w = 1 := by simpa [schmidtRank, w, ρ] using rankOne
    obtain ⟨u, v, hp⟩ := (product_iff_schmidt_one hw).mpr rankW
    have form : ρ = vecMulVec u v := by simpa [w, coefficients_tmul] using congrArg coefficients hp
    change ρ * ρ = ρ
    change ρ.trace = 1 at tr
    rw [form, trace_vecMulVec, dotProduct_comm] at tr
    rw [form, vecMulVec_mul_vecMulVec, tr, one_smul]

/-- Standard-basis coordinates of a tripartite tensor, with the first leg exposed. -/
def tripleCoefficients (ι : Type) [Fintype ι] [DecidableEq ι] :
    ((ι → ℂ) ⊗[ℂ] ((ι → ℂ) ⊗[ℂ] (ι → ℂ))) ≃ₗ[ℂ] (ι → Matrix ι ι ℂ) :=
  TensorProduct.comm .. ≪≫ₗ TensorProduct.piScalarRight ℂ ℂ _ ι ≪≫ₗ
    LinearEquiv.piCongrRight fun _ => coefficients

theorem tripleCoefficients_tmul {ι : Type} [Fintype ι] [DecidableEq ι]
    (x y z : ι → ℂ) (p q r : ι) :
    tripleCoefficients ι (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) p q r = x p * y q * z r := by
  simp [tripleCoefficients, coefficients_tmul, vecMulVec, mul_assoc]

abbrev Site (n : ℕ) := Fin n × Fin n
abbrev SquareAmplitude (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Amplitudes of multiplication in the matrix-unit basis, with output indices
in their standard order. -/
def mulAmplitude {n : ℕ} (p q r : Site n) : ℂ :=
  if p.2 = q.1 ∧ p.1 = r.1 ∧ q.2 = r.2 then 1 else 0

/-- The unnormalized matrix-multiplication tensor as a three-factor vector. -/
def multiplicationVector (n : ℕ) :=
  (tripleCoefficients (Site n)).symm (fun p => Matrix.of (mulAmplitude p))

/-- Flatten the coefficient array along each of its three legs. -/
def cuts {ι : Type} (A : ι → Matrix ι ι ℂ) : Fin 3 → Matrix ι (ι × ι) ℂ :=
  ![Matrix.of (fun i jk => A i jk.1 jk.2),
    Matrix.of (fun j ik => A ik.1 j ik.2),
    Matrix.of (fun k ij => A ij.1 ij.2 k)]

set_option backward.isDefEq.respectTransparency false in
/-- Every bipartite cut of the multiplication vector has Schmidt rank n².
Each flattening contains a coordinate identity minor of that size. -/
theorem multiplication_cut_ranks (n : ℕ) (k : Fin 3) :
    ((cuts (tripleCoefficients (Site n) (multiplicationVector n))) k).rank = n * n := by
  rw [multiplicationVector, LinearEquiv.apply_symm_apply]
  let A := cuts (fun p : Site n => Matrix.of (mulAmplitude p)) k
  change A.rank = n * n
  apply le_antisymm
  · simpa [Site] using A.rank_le_card_height
  · cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have enoughMinor (f : Site (n+1) → Site (n+1) × Site (n+1))
          (hf : A.submatrix id f = 1) : (n+1) * (n+1) ≤ A.rank := by
        have h := A.rank_submatrix_le id f
        simpa [hf, Site] using h
      fin_cases k
      · apply enoughMinor (fun j => ((j.2, 0), (j.1, 0)))
        ext ⟨a,b⟩ ⟨c,d⟩
        rw (config := { transparency := .default }) [Matrix.one_apply]
        simp [A, cuts, submatrix, mulAmplitude, Prod.ext_iff, and_comm]
      · apply enoughMinor (fun j => ((0, j.1), (0, j.2)))
        ext ⟨a,b⟩ ⟨c,d⟩
        rw (config := { transparency := .default }) [Matrix.one_apply]
        simp [A, cuts, submatrix, mulAmplitude, Prod.ext_iff, eq_comm]
      · apply enoughMinor (fun j => ((j.1, 0), (0, j.2)))
        ext ⟨a,b⟩ ⟨c,d⟩
        rw (config := { transparency := .default }) [Matrix.one_apply]
        simp [A, cuts, submatrix, mulAmplitude, Prod.ext_iff, eq_comm]

/-- Matrix units contract the first two tensor legs to the corresponding
coefficient of ordinary matrix multiplication. -/
theorem mulAmplitude_basis {n : ℕ} (p q r : Site n) :
    ((stdBasis ℂ (Fin n) (Fin n) p) * (stdBasis ℂ (Fin n) (Fin n) q)) r.1 r.2 =
    mulAmplitude p q r := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases r with ⟨e,f⟩
  rw [stdBasis_eq_single, stdBasis_eq_single]
  by_cases h : b = c
  · subst c
    rw [single_mul_single_same]
    simp [mulAmplitude, single]
  · simp [single_mul_single_of_ne (c := (1 : ℂ)) a b c h, mulAmplitude, h]

/-- Every sum of product vectors representing the multiplication tensor uses
at least n²+1 terms when n≥2. Padding a shorter decomposition would give a
forbidden pointwise factorization of the bilinear multiplication law. -/
theorem multiplication_product_lower_bound {n t : ℕ} (hn : 2 ≤ n)
    (x y z : Fin t → Site n → ℂ)
    (h : multiplicationVector n = ∑ s, x s ⊗ₜ[ℂ] (y s ⊗ₜ[ℂ] z s)) :
    n * n + 1 ≤ t := by
  by_contra! small
  have ht : t ≤ n*n := by omega
  let D := stdBasis ℂ (Fin n) (Fin n)
  let read (v : Fin t → Site n → ℂ) : SquareAmplitude n →ₗ[ℂ] (Fin (n*n) → ℂ) :=
    D.constr ℂ (fun p j => if hj : j.val < t then v ⟨j.val,hj⟩ p else 0)
  let output (s : Fin t) : SquareAmplitude n := of (fun i j => z s (i,j))
  let write : (Fin (n*n) → ℂ) →ₗ[ℂ] SquareAmplitude n :=
    ∑ s : Fin t, (LinearMap.proj (Fin.castLE ht s)).smulRight (output s)
  let law := LinearMap.mul ℂ (Fin (n*n) → ℂ)
  let factored : SquareAmplitude n →ₗ[ℂ] SquareAmplitude n →ₗ[ℂ] SquareAmplitude n :=
    (law.compl₁₂ (read x) (read y)).compr₂ write
  have eqLaw : LinearMap.mul ℂ (SquareAmplitude n) = factored := by
    apply D.ext
    intro p
    apply D.ext
    intro q
    ext i j
    have coeffEq := congrArg (fun w => tripleCoefficients (Site n) w p q (i,j)) h
    simp only [multiplicationVector, LinearEquiv.apply_symm_apply, of_apply,
      map_sum, Finset.sum_apply, Matrix.sum_apply, tripleCoefficients_tmul] at coeffEq
    change (D p * D q) i j = (write ((read x (D p)) * (read y (D q)))) i j
    rw [mulAmplitude_basis p q (i,j)]
    simpa [write, read, output, LinearMap.sum_apply, Matrix.sum_apply, Fin.castLE,
      Module.Basis.constr_basis, LinearMap.smulRight_apply] using coeffEq
  exact Whole.cuts_do_not_fix_whole (K := ℂ) hn ⟨read x, read y, write,
    fun A B => DFunLike.congr_fun (DFunLike.congr_fun eqLaw A) B⟩

/-- Matrix slices with common left and right channel factors.
The diagonal entries supply at most one independent product channel per index. -/
def productChannels (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type := Fin 3) :
    Set (κ → Matrix ι ι ℂ) :=
  {M | ∃ (U V : Matrix ι ι ℂ) (d : κ → ι → ℂ), ∀ k, M k = U * diagonal (d k) * V}

/-- A nonzero separating test (the H1 input) excludes even entrywise limits of
the restricted product-channel model. -/
theorem separating_excludes_channel_closure {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin 3 → Matrix ι ι ℂ) (hW : Whole.separatingTest (M 0) (M 1) (M 2) ≠ 0) :
    M ∉ closure (productChannels ι) := by
  let pack (X : Fin 3 → Matrix ι ι ℂ) := (X 0, X 1, X 2)
  let test (p : Matrix ι ι ℂ × Matrix ι ι ℂ × Matrix ι ι ℂ) :=
    Whole.separatingTest p.1 p.2.1 p.2.2
  let f := test ∘ pack
  have ev (k : Fin 3) : Continuous (fun X : Fin 3 → Matrix ι ι ℂ => X k) := continuous_apply k
  have hp : Continuous pack := (ev 0).prodMk ((ev 1).prodMk (ev 2))
  have ht : Continuous test := Whole.continuous_separatingTest
  have hc : Continuous f := ht.comp hp
  have hsub : productChannels ι ⊆ f ⁻¹' {0} := by
    rintro X ⟨U, V, d, h⟩
    exact Whole.separatingTest_simultaneous_diagonal U V d X h
  intro hm
  have closed : IsClosed (f ⁻¹' {(0 : Matrix ι ι ℂ)}) := isClosed_singleton.preimage hc
  have incl : closure (productChannels ι) ⊆ f ⁻¹' {0} := closure_minimal hsub closed
  exact hW (incl hm)

/-- For a tripartite amplitude array of any first-leg dimension, a nonzero
test on any three selected slices excludes the entire array from the closure. -/
theorem tensor_excluded_by_slices {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (W : κ → Matrix ι ι ℂ) (s : Fin 3 → κ)
    (hW : Whole.separatingTest (W (s 0)) (W (s 1)) (W (s 2)) ≠ 0) :
    W ∉ closure (productChannels ι κ) := by
  let select (X : κ → Matrix ι ι ℂ) := X ∘ s
  have cont : Continuous select := continuous_pi fun k => continuous_apply (s k)
  have maps : Set.MapsTo select (productChannels ι κ) (productChannels ι) := by
    rintro X ⟨U,V,d,h⟩
    exact ⟨U,V,d ∘ s, fun k => h (s k)⟩
  exact fun h => separating_excludes_channel_closure (select W) hW (maps.closure cont h)

end

end Unification.Quantum

#print axioms Unification.Quantum.pureDensityOfMatrix_apply
#print axioms Unification.Quantum.pureDensityOfMatrix_posSemidef
#print axioms Unification.Quantum.reducedLeftOfMatrix_posSemidef
#print axioms Unification.Quantum.reducedRightOfMatrix_posSemidef
#print axioms Unification.Quantum.reducedRightOfMatrix_eq_conjTranspose_mul_self_transpose
#print axioms Unification.Quantum.pureDensityOfMatrix_trace
#print axioms Unification.Quantum.reducedRightOfMatrix_trace
#print axioms Unification.Quantum.partialTraceRight_pureDensityOfMatrix
#print axioms Unification.Quantum.partialTraceLeft_pureDensityOfMatrix
#print axioms Unification.Quantum.isProductMatrix_iff_rank_eq_one
#print axioms Unification.Quantum.coefficients_tmul
#print axioms Unification.Quantum.product_iff_schmidt_one
#print axioms Unification.Quantum.isProduct_iff_isProductMatrix
#print axioms Unification.Quantum.reducedRight_eq_conjTranspose_mul_self_transpose
#print axioms Unification.Quantum.partialTraceRight_pureDensity
#print axioms Unification.Quantum.partialTraceLeft_pureDensity
#print axioms Unification.Quantum.reducedRight_posSemidef
#print axioms Unification.Quantum.reduced_trace
#print axioms Unification.Quantum.reducedRight_trace
#print axioms Unification.Quantum.reducedRight_rank_eq_schmidtRank
#print axioms Unification.Quantum.reducedLeft_rank_eq_reducedRight_rank
#print axioms Unification.Quantum.reduced_pure_iff_product
#print axioms Unification.Quantum.reduced_projector_iff_product
#print axioms Unification.Quantum.tripleCoefficients_tmul
#print axioms Unification.Quantum.multiplication_cut_ranks
#print axioms Unification.Quantum.mulAmplitude_basis
#print axioms Unification.Quantum.multiplication_product_lower_bound
#print axioms Unification.Quantum.separating_excludes_channel_closure
#print axioms Unification.Quantum.tensor_excluded_by_slices
