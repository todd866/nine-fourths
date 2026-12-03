import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-! Cuts do not fix the whole: matrix multiplication and the diagonal law of
the same dimension share all three flattening ranks (`n * n`), yet every nonzero
slice of matrix multiplication has rank at least `n` while the diagonal law has
rank-one slices, ruling out any bilinear isomorphism between them for `n ≥ 2`. -/

namespace Whole

open Matrix Module LinearMap
open scoped TensorProduct

section MatrixSlices

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Left multiplication by `A` on square matrices. -/
def matLeftMul (A : Matrix ι ι K) : Matrix ι ι K →ₗ[K] Matrix ι ι K :=
  LinearMap.mulLeft K A

/-- Right multiplication by `B` on square matrices. -/
def matRightMul (B : Matrix ι ι K) : Matrix ι ι K →ₗ[K] Matrix ι ι K :=
  LinearMap.mulRight K B

/-- The trilinear trace pairing `(A, B, Z) ↦ trace (A * B * Z)`, sliced by `Z`
as a linear map from matrices to the dual of matrices. -/
def matTraceSlice (Z : Matrix ι ι K) :
    Matrix ι ι K →ₗ[K] Module.Dual K (Matrix ι ι K) where
  toFun A :=
    { toFun := fun B => Matrix.trace (A * B * Z)
      map_add' := fun B₁ B₂ => by simp [mul_add, add_mul, Matrix.trace_add]
      map_smul' := fun c B => by simp }
  map_add' A₁ A₂ := by
    ext B
    simp [add_mul, Matrix.trace_add]
  map_smul' c A := by
    ext B
    simp

/-- The trace pairing `X ↦ (B ↦ trace (B * X))` from matrices to their dual. -/
def matTraceDual : Matrix ι ι K →ₗ[K] Module.Dual K (Matrix ι ι K) where
  toFun X :=
    { toFun := fun B => Matrix.trace (B * X)
      map_add' := fun B₁ B₂ => by simp [add_mul, Matrix.trace_add]
      map_smul' := fun c B => by simp }
  map_add' X₁ X₂ := by
    ext B
    simp [mul_add, Matrix.trace_add]
  map_smul' c X := by
    ext B
    simp

theorem matTraceDual_injective : Function.Injective (matTraceDual (ι := ι) (K := K)) := by
  intro X₁ X₂ h
  ext i j
  have h' := congrFun (congrArg DFunLike.coe h) (Matrix.single j i 1)
  simpa [matTraceDual, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_and] using h'

/-- Left multiplication acts column-by-column, so its range has dimension `|ι| * rank A`. -/
theorem matLeftMul_rank (A : Matrix ι ι K) :
    Module.finrank K (LinearMap.range (matLeftMul A)) = Fintype.card ι * A.rank := by
  let e : LinearMap.range (matLeftMul A) ≃ₗ[K] (ι → LinearMap.range A.mulVecLin) :=
    { toFun := fun ⟨C, hC⟩ j =>
        ⟨fun i => C i j, by
          rcases hC with ⟨B, rfl⟩
          refine ⟨fun k => B k j, ?_⟩
          ext i
          simp [matLeftMul, Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩
      invFun := fun f =>
        ⟨Matrix.of fun i j => (f j).val i, by
          refine ⟨Matrix.of fun k j => Classical.choose (f j).property k, ?_⟩
          ext i j
          have h := congrFun (Classical.choose_spec (f j).property) i
          simpa [matLeftMul, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h⟩
      left_inv := fun ⟨C, _⟩ => by ext i j; rfl
      right_inv := fun f => by ext j i; rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext j i; rfl
      map_smul' := fun c ⟨_, _⟩ => by ext j i; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl

theorem matRank_pos_of_ne_zero {A : Matrix ι ι K} (hA : A ≠ 0) : 1 ≤ A.rank := by
  have ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  have hne : A.mulVecLin (Pi.single j 1) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply] at this
    exact hij this
  have hpos : 0 < Module.finrank K (LinearMap.range A.mulVecLin) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨A.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩, by
        intro h0
        exact hne (congrArg Subtype.val h0)⟩
  exact hpos

theorem matLeftMul_rank_ge {A : Matrix ι ι K} (hA : A ≠ 0) :
    Fintype.card ι ≤ Module.finrank K (LinearMap.range (matLeftMul A)) := by
  rw [matLeftMul_rank]
  exact Nat.le_mul_of_pos_right _ (matRank_pos_of_ne_zero hA)

/-- Right multiplication by `B` is conjugate via transpose to left multiplication by `Bᵀ`. -/
theorem matRightMul_rank (B : Matrix ι ι K) :
    Module.finrank K (LinearMap.range (matRightMul B)) = Fintype.card ι * B.rank := by
  let e : LinearMap.range (matRightMul B) ≃ₗ[K] LinearMap.range (matLeftMul Bᵀ) :=
    { toFun := fun ⟨C, hC⟩ =>
        ⟨Cᵀ, by
          rcases hC with ⟨A, rfl⟩
          exact ⟨Aᵀ, by simp [matLeftMul, matRightMul, Matrix.transpose_mul]⟩⟩
      invFun := fun ⟨C, hC⟩ =>
        ⟨Cᵀ, by
          rcases hC with ⟨A, rfl⟩
          exact ⟨Aᵀ, by simp [matLeftMul, matRightMul, Matrix.transpose_mul]⟩⟩
      left_inv := fun ⟨C, _⟩ => by ext i j; rfl
      right_inv := fun ⟨C, _⟩ => by ext i j; rfl
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext i j; rfl
      map_smul' := fun c ⟨_, _⟩ => by ext i j; rfl }
  rw [e.finrank_eq, matLeftMul_rank, Matrix.rank_transpose]

theorem matRightMul_rank_ge {B : Matrix ι ι K} (hB : B ≠ 0) :
    Fintype.card ι ≤ Module.finrank K (LinearMap.range (matRightMul B)) := by
  rw [matRightMul_rank]
  exact Nat.le_mul_of_pos_right _ (matRank_pos_of_ne_zero hB)

/-- The trace slice `A ↦ (B ↦ trace (A * B * Z))` factors as `matTraceDual ∘ matLeftMul Z`. -/
theorem matTraceSlice_eq_comp (Z : Matrix ι ι K) :
    matTraceSlice Z = (matTraceDual (ι := ι) (K := K)).comp (matLeftMul Z) := by
  ext A B
  simp only [matTraceSlice, matTraceDual, matLeftMul, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply]
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_assoc]

theorem matTraceSlice_rank (Z : Matrix ι ι K) :
    Module.finrank K (LinearMap.range (matTraceSlice Z)) = Fintype.card ι * Z.rank := by
  rw [matTraceSlice_eq_comp, LinearMap.range_comp]
  have hmap : Module.finrank K (Submodule.map (matTraceDual (ι := ι) (K := K))
      (LinearMap.range (matLeftMul Z))) =
      Module.finrank K (LinearMap.range (matLeftMul Z)) := by
    let e : LinearMap.range (matLeftMul Z) ≃ₗ[K]
        Submodule.map (matTraceDual (ι := ι) (K := K)) (LinearMap.range (matLeftMul Z)) :=
      LinearEquiv.ofBijective
        ((matTraceDual (ι := ι) (K := K)).restrict
          (p := LinearMap.range (matLeftMul Z))
          (q := Submodule.map (matTraceDual (ι := ι) (K := K)) (LinearMap.range (matLeftMul Z)))
          (fun _ hx => Submodule.mem_map_of_mem hx))
        ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy => Subtype.ext (matTraceDual_injective (congrArg Subtype.val hxy)),
         fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    exact e.finrank_eq.symm
  rw [hmap, matLeftMul_rank]

theorem matTraceSlice_rank_ge {Z : Matrix ι ι K} (hZ : Z ≠ 0) :
    Fintype.card ι ≤ Module.finrank K (LinearMap.range (matTraceSlice Z)) := by
  rw [matTraceSlice_rank]
  exact Nat.le_mul_of_pos_right _ (matRank_pos_of_ne_zero hZ)

end MatrixSlices

section DiagonalLaw

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- Pointwise multiplication on `ι → K` as a bilinear map. -/
def diagLaw (ι K : Type*) [Field K] : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.mul K (ι → K)

theorem diagLaw_single_ne_zero (i : ι) : diagLaw ι K (Pi.single i 1) ≠ 0 := by
  intro h
  have h1 : diagLaw ι K (Pi.single i 1) (Pi.single i 1) i = 0 := by
    simp [h]
  simp [diagLaw] at h1

theorem diagLaw_single_range (i : ι) :
    LinearMap.range (diagLaw ι K (Pi.single i 1)) = Submodule.span K {Pi.single i (1 : K)} := by
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    have hmul : diagLaw ι K (Pi.single i 1) b = b i • Pi.single i (1 : K) := by
      ext j
      by_cases hj : j = i <;> simp [diagLaw, hj]
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    by_cases hj : j = i <;> simp [diagLaw, hj]

theorem diagLaw_single_rank (i : ι) :
    Module.finrank K (LinearMap.range (diagLaw ι K (Pi.single i 1))) = 1 := by
  rw [diagLaw_single_range]
  have hne : (Pi.single i (1 : K) : ι → K) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp at this
  exact finrank_span_singleton hne

end DiagonalLaw

section CutsVsWhole

/-- Cuts do not fix the whole: for `n ≥ 2`, `n × n` matrix multiplication is not
bilinearly equivalent to pointwise multiplication on `Fin (n * n) → K`. -/
theorem cuts_do_not_fix_whole {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ (P Q : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin (n * n) → K))
        (R : (Fin (n * n) → K) →ₗ[K] Matrix (Fin n) (Fin n) K),
        ∀ A B, A * B = R (P A * Q B) := by
  rintro ⟨P, Q, R, h⟩
  have hP_inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro A hA
    have h1 := h A 1
    rw [mul_one, LinearMap.mem_ker.mp hA, zero_mul, map_zero] at h1
    exact h1
  have hdim : Module.finrank K (Matrix (Fin n) (Fin n) K) =
      Module.finrank K (Fin (n * n) → K) := by
    rw [Module.finrank_matrix, Module.finrank_pi, Module.finrank_self, mul_one,
      Fintype.card_fin, Fintype.card_fin]
  have hP_surj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hP_inj
  let i₀ : Fin (n * n) := ⟨0, by nlinarith⟩
  obtain ⟨A, hPA⟩ := hP_surj (Pi.single i₀ 1)
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hPA
    have := congrFun hPA i₀
    simp at this
  have hfactor : matLeftMul A = R.comp ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q) := by
    ext B i j
    have hB := h A B
    rw [hPA] at hB
    exact congrFun (congrFun hB i) j
  have hle1 : Module.finrank K (LinearMap.range (matLeftMul A)) ≤ 1 := by
    rw [hfactor, LinearMap.range_comp]
    have h1 : Module.finrank K (Submodule.map R
        (LinearMap.range ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q))) ≤
        Module.finrank K (LinearMap.range ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q)) :=
      Submodule.finrank_map_le _ _
    have h2 : Module.finrank K (LinearMap.range ((diagLaw (Fin (n * n)) K (Pi.single i₀ 1)).comp Q)) ≤
        Module.finrank K (LinearMap.range (diagLaw (Fin (n * n)) K (Pi.single i₀ 1))) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    rw [diagLaw_single_rank] at h2
    exact h1.trans h2
  have hge : n ≤ Module.finrank K (LinearMap.range (matLeftMul A)) := by
    simpa [Fintype.card_fin] using matLeftMul_rank_ge hA_ne
  omega

end CutsVsWhole

section Flattenings

variable {K U V W : Type*} [Field K]
variable [AddCommGroup U] [Module K U]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- First-mode flattening `U → Hom(V, W)` of a bilinear map `μ : U → V → W`. -/
def flattening₁ (μ : U →ₗ[K] V →ₗ[K] W) : U →ₗ[K] (V →ₗ[K] W) := μ

/-- Second-mode flattening `V → Hom(U, W)` of a bilinear map `μ : U → V → W`. -/
def flattening₂ (μ : U →ₗ[K] V →ₗ[K] W) : V →ₗ[K] (U →ₗ[K] W) := μ.flip

/-- Third-mode (dual) flattening `W* → Hom(U, V*)` of a bilinear map `μ : U → V → W`,
sending `φ ↦ (u ↦ (v ↦ φ (μ u v)))`. -/
def flattening₃ (μ : U →ₗ[K] V →ₗ[K] W) :
    Module.Dual K W →ₗ[K] (U →ₗ[K] Module.Dual K V) where
  toFun φ :=
    { toFun := fun u => φ.comp (μ u)
      map_add' := fun u₁ u₂ => by ext v; simp
      map_smul' := fun c u => by ext v; simp }
  map_add' φ₁ φ₂ := by ext u v; simp
  map_smul' c φ := by ext u v; simp

/-- Third-mode (primal) flattening `U ⊗ V → W` of a bilinear map `μ : U → V → W`. -/
noncomputable def flattening₃Primal (μ : U →ₗ[K] V →ₗ[K] W) : (U ⊗[K] V) →ₗ[K] W :=
  TensorProduct.lift μ

/-- Every finite-dimensional unital bilinear law has all three flattening ranks equal
to its dimension (injective in modes 1, 2 and dual mode 3; surjective in primal mode 3). -/
theorem unital_flattening_ranks {A : Type*} [AddCommGroup A] [Module K A] [Module.Finite K A]
    (μ : A →ₗ[K] A →ₗ[K] A) (e : A) (hl : ∀ a, μ e a = a) (hr : ∀ a, μ a e = a) :
    Module.finrank K (LinearMap.range (flattening₁ μ)) = Module.finrank K A ∧
    Module.finrank K (LinearMap.range (flattening₂ μ)) = Module.finrank K A ∧
    Module.finrank K (LinearMap.range (flattening₃ μ)) = Module.finrank K A ∧
    Module.finrank K (LinearMap.range (flattening₃Primal μ)) = Module.finrank K A := by
  have h1 : Function.Injective (flattening₁ μ) := by
    intro a₁ a₂ h
    have := congrArg (fun f : A →ₗ[K] A => f e) h
    simpa [flattening₁, hr] using this
  have h2 : Function.Injective (flattening₂ μ) := by
    intro b₁ b₂ h
    have := congrArg (fun f : A →ₗ[K] A => f e) h
    simpa [flattening₂, hl] using this
  have h3 : Function.Injective (flattening₃ μ) := by
    intro φ₁ φ₂ h
    ext x
    have := congrArg (fun F : A →ₗ[K] Module.Dual K A => F e x) h
    simpa [flattening₃, hl] using this
  have h3p : LinearMap.range (flattening₃Primal μ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨e ⊗ₜ[K] x, ?_⟩
    simp [flattening₃Primal, hl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact LinearMap.finrank_range_of_inj h1
  · exact LinearMap.finrank_range_of_inj h2
  · rw [LinearMap.finrank_range_of_inj h3, Subspace.dual_finrank_eq]
  · rw [h3p, finrank_top]

/-- Matrix multiplication on `n × n` matrices has all three flattening ranks equal to `n * n`. -/
theorem matrix_mul_flattening_ranks (K : Type*) [Field K] (n : ℕ) :
    let μ := LinearMap.mul K (Matrix (Fin n) (Fin n) K)
    Module.finrank K (LinearMap.range (flattening₁ μ)) = n * n ∧
    Module.finrank K (LinearMap.range (flattening₂ μ)) = n * n ∧
    Module.finrank K (LinearMap.range (flattening₃ μ)) = n * n ∧
    Module.finrank K (LinearMap.range (flattening₃Primal μ)) = n * n := by
  have h := unital_flattening_ranks (LinearMap.mul K (Matrix (Fin n) (Fin n) K)) 1
    (fun A => one_mul A) (fun A => mul_one A)
  simpa [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] using h

/-- Pointwise multiplication on `Fin (n * n) → K` has all three flattening ranks equal to `n * n`. -/
theorem diag_law_flattening_ranks (K : Type*) [Field K] (n : ℕ) :
    let δ := diagLaw (Fin (n * n)) K
    Module.finrank K (LinearMap.range (flattening₁ δ)) = n * n ∧
    Module.finrank K (LinearMap.range (flattening₂ δ)) = n * n ∧
    Module.finrank K (LinearMap.range (flattening₃ δ)) = n * n ∧
    Module.finrank K (LinearMap.range (flattening₃Primal δ)) = n * n := by
  have h := unital_flattening_ranks (diagLaw (Fin (n * n)) K) 1
    (fun a => one_mul a) (fun a => mul_one a)
  simpa [Module.finrank_pi, Fintype.card_fin] using h

end Flattenings

end Whole
