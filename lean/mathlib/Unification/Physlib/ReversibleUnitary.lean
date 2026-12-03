/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Tom Ole Diem, Alex Meiburg
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Unification.Correspondence
import Unification.Physlib.Channels

/-!
# Reversible CPTP Channels Are Unitary (`SCOUT` #8)

Every finite-dimensional quantum channel `Φ : CPTPMap ι ι` admitting a two-sided `CPTPMap`
inverse `Ψ` is a unitary conjugation channel (`Φ.IsUnitary`, i.e., `∃ U, Φ = CPTPMap.ofUnitary U`),
furnishing the exact converse of `CPTPMap.ofUnitary` and ruling out CPTP recovery inverses for
strictly purity-reducing viscous evolutions in `Unification.Correspondence`.

## Provenance (ported and adapted to finite matrix channels)
* `Physlib/Mathematics/CStarAlgebra/CompletelyPositiveMap.lean` —
  `CompletelyPositiveMap.star_apply_mul_apply_le` (Kadison–Schwarz via `2 × 2` amplification) and
  `PositiveLinearMap.apply_mul_of_apply_star_mul_self` (multiplicativity from equality on `Aᴴ A`);
* `Physlib/ProbabilisticTheory/CStarAlgebra/Reversible.lean` —
  `Channel.extend_star_mul_self_of_inverse` and `Channel.starAlgEquivOfInverse`;
* `Physlib/QuantumMechanics/HilbertSpaces/Reversible.lean` —
  `QuantumMechanics.conjStarAlgAut_surjective` and `QuantumMechanics.reversibleQuantumChannelEquiv`;
* `QuantumInfo/Channels/CPTP.lean` — `CPTPMap.ofUnitary` and `CPTPMap.IsUnitary`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Apache-2.0.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7` using the bilinear trace-pairing dual
`MatrixMap.dual` to pass between Schrödinger state channels (`CPTPMap`) and unital Heisenberg
observable maps on `Matrix ι ι ℂ`.
-/

namespace Unification.Physlib

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator InnerProductSpace

section TraceDual

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem single_eq_smul_one (i j : ι) (c : ℂ) :
    Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
  ext p q
  simp [Matrix.single_apply]

/-- Heisenberg / trace-pairing dual of a matrix map, characterized by
`Tr(X * dual Λ Y) = Tr(Λ X * Y)`. -/
noncomputable def MatrixMap.dual (Λ : MatrixMap ι ι ℂ) : MatrixMap ι ι ℂ where
  toFun Y := Matrix.of fun i j => (Λ (Matrix.single j i 1) * Y).trace
  map_add' Y₁ Y₂ := by
    ext i j
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c Y := by
    ext i j
    simp [Matrix.trace_smul]

/-- Defining adjunction `Tr(X * dual Λ Y) = Tr(Λ X * Y)` for the trace pairing. -/
theorem MatrixMap.trace_mul_dual (Λ : MatrixMap ι ι ℂ) (X Y : Matrix ι ι ℂ) :
    (X * MatrixMap.dual Λ Y).trace = (Λ X * Y).trace := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Finset.sum_mul, Matrix.trace_sum]
  calc
    (X * MatrixMap.dual Λ Y).trace
      = ∑ i : ι, ∑ j : ι, X i j * (Λ (Matrix.single i j 1) * Y).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MatrixMap.dual,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    _ = ∑ i : ι, ∑ j : ι, (Λ (Matrix.single i j (X i j)) * Y).trace := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [single_eq_smul_one i j (X i j), LinearMap.map_smul, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul]

/-- The trace dual of a trace-preserving map is unital (`dual Λ 1 = 1`). -/
theorem MatrixMap.dual_one {Λ : MatrixMap ι ι ℂ} (hTP : Λ.IsTracePreserving) :
    MatrixMap.dual Λ 1 = 1 := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  rw [MatrixMap.trace_mul_dual, Matrix.mul_one, Matrix.mul_one]
  exact hTP X

/-- Contravariant cancellation: if `Ψ ∘ Φ = id`, then `(dual Φ) ∘ (dual Ψ) = id`. -/
theorem MatrixMap.dual_cancel {Φ Ψ : MatrixMap ι ι ℂ}
    (h : ∀ X, Ψ (Φ X) = X) (Y : Matrix ι ι ℂ) :
    MatrixMap.dual Φ (MatrixMap.dual Ψ Y) = Y := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro X
  rw [MatrixMap.trace_mul_dual, MatrixMap.trace_mul_dual, h]

omit [DecidableEq ι] in
/-- Trace of an outer product against a matrix: `Tr((u vᴴ) M) = vᴴ (M u)`. -/
private theorem trace_vecMulVec_mul (u v : ι → ℂ) (M : Matrix ι ι ℂ) :
    (Matrix.vecMulVec u (star v) * M).trace = star v ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- The trace dual of a positive map is positive. -/
theorem MatrixMap.dual_isPositive {Λ : MatrixMap ι ι ℂ} (hPos : Λ.IsPositive) :
    (MatrixMap.dual Λ).IsPositive := by
  intro Y hY
  have hx : ∀ x : ι → ℂ, 0 ≤ star x ⬝ᵥ (MatrixMap.dual Λ Y *ᵥ x) := by
    intro x
    rw [← trace_vecMulVec_mul x x (MatrixMap.dual Λ Y), MatrixMap.trace_mul_dual]
    have hP : (Matrix.vecMulVec x (star x)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    have hLP : (Λ (Matrix.vecMulVec x (star x))).PosSemidef := hPos hP
    obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
    change Y = Cᴴ * C at hC
    rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    exact (hLP.mul_mul_conjTranspose_same C).trace_nonneg
  have hHerm : (MatrixMap.dual Λ Y).IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro x
    rw [← inner_conj_symm, starRingEnd_self_apply]
    symm
    apply IsSelfAdjoint.of_nonneg
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hx x
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm hx

/-- Every positive matrix map has a star-preserving trace dual (`dual Λ (Aᴴ) = (dual Λ A)ᴴ`). -/
theorem MatrixMap.dual_conjTranspose {Λ : MatrixMap ι ι ℂ} (hPos : Λ.IsPositive)
    (A : Matrix ι ι ℂ) :
    MatrixMap.dual Λ Aᴴ = (MatrixMap.dual Λ A)ᴴ := by
  let f := MatrixMap.dual Λ
  let P₁ : Matrix ι ι ℂ := (1 + A)ᴴ * (1 + A)
  let P₂ : Matrix ι ι ℂ := (1 - A)ᴴ * (1 - A)
  let P₃ : Matrix ι ι ℂ := (1 - Complex.I • A)ᴴ * (1 - Complex.I • A)
  let P₄ : Matrix ι ι ℂ := (1 + Complex.I • A)ᴴ * (1 + Complex.I • A)
  have hP₁ : (f P₁)ᴴ = f P₁ :=
    (MatrixMap.dual_isPositive hPos (Matrix.posSemidef_conjTranspose_mul_self _)).isHermitian.eq
  have hP₂ : (f P₂)ᴴ = f P₂ :=
    (MatrixMap.dual_isPositive hPos (Matrix.posSemidef_conjTranspose_mul_self _)).isHermitian.eq
  have hP₃ : (f P₃)ᴴ = f P₃ :=
    (MatrixMap.dual_isPositive hPos (Matrix.posSemidef_conjTranspose_mul_self _)).isHermitian.eq
  have hP₄ : (f P₄)ᴴ = f P₄ :=
    (MatrixMap.dual_isPositive hPos (Matrix.posSemidef_conjTranspose_mul_self _)).isHermitian.eq
  have h12 : P₁ - P₂ = (2 : ℂ) • A + (2 : ℂ) • Aᴴ := by
    dsimp only [P₁, P₂]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_one,
      add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h34 : P₃ - P₄ = (-(2 * Complex.I)) • A + (2 * Complex.I) • Aᴴ := by
    dsimp only [P₃, P₄]
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, add_mul, mul_add,
      mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, neg_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring_nf
  have hdecompA : (4 : ℂ) • A = (P₁ - P₂) + Complex.I • (P₃ - P₄) := by
    rw [h12, h34]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdecompAdj : (4 : ℂ) • Aᴴ = (P₁ - P₂) - Complex.I • (P₃ - P₄) := by
    rw [h12, h34]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  apply smul_right_injective (Matrix ι ι ℂ) (by norm_num : (4 : ℂ) ≠ 0)
  change (4 : ℂ) • f Aᴴ = (4 : ℂ) • (f A)ᴴ
  have hfA : (4 : ℂ) • f A = (f P₁ - f P₂) + Complex.I • (f P₃ - f P₄) := by
    rw [← map_smul, hdecompA, map_add, map_sub, map_smul, map_sub]
  have hfAdj : (4 : ℂ) • f Aᴴ = (f P₁ - f P₂) - Complex.I • (f P₃ - f P₄) := by
    rw [← map_smul, hdecompAdj, map_sub, map_sub, map_smul, map_sub]
  have hconj : ((4 : ℂ) • f A)ᴴ = (4 : ℂ) • (f A)ᴴ := by
    rw [conjTranspose_smul]
    simp
  rw [hfAdj, ← hconj, hfA, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_sub, hP₁, hP₂, hP₃, hP₄, Complex.star_def, Complex.conj_I, neg_smul,
    sub_eq_add_neg]

/-- Blockwise evaluation of `kron Λ id` on `Matrix (ι × Fin 2) (ι × Fin 2) ℂ`. -/
private theorem kron_id_block (Λ : MatrixMap ι ι ℂ)
    (M : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) (d₁ d₂ : Fin 2) :
    (Matrix.of fun b₁ b₂ =>
      MatrixMap.kron Λ (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ) M (b₁, d₁) (b₂, d₂)) =
    Λ (Matrix.of fun a₁ a₂ => M (a₁, d₁) (a₂, d₂)) := by
  ext b₁ b₂
  rw [Matrix.of_apply, MatrixMap.kron_def]
  simp only [LinearMap.id_apply, Matrix.single_apply, ite_and]
  conv_rhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun a₁ a₂ => M (a₁, d₁) (a₂, d₂))]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  have hsumc :
      (∑ c₁ : Fin 2, ∑ c₂ : Fin 2,
          Λ (Matrix.single a₁ a₂ 1) b₁ b₂ *
            (if c₁ = d₁ then if c₂ = d₂ then (1 : ℂ) else 0 else 0) *
            M (a₁, c₁) (a₂, c₂)) =
        Λ (Matrix.single a₁ a₂ 1) b₁ b₂ * M (a₁, d₁) (a₂, d₂) := by
    fin_cases d₁ <;> fin_cases d₂ <;> simp
  rw [hsumc, Matrix.of_apply, single_eq_smul_one a₁ a₂ (M (a₁, d₁) (a₂, d₂)),
    LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- **Kadison–Schwarz inequality for the Heisenberg dual of a CPTP channel**
(adapted from `CompletelyPositiveMap.star_apply_mul_apply_le` in
`Physlib/Mathematics/CStarAlgebra/CompletelyPositiveMap.lean`, Apache-2.0):
`(dual Λ.map A)ᴴ * dual Λ.map A ≤ dual Λ.map (Aᴴ * A)` in Loewner order. -/
theorem CPTPMap.kadison_schwarz_dual (Λ : CPTPMap ι ι) (A : Matrix ι ι ℂ) :
    (MatrixMap.dual Λ.map (Aᴴ * A) -
      (MatrixMap.dual Λ.map A)ᴴ * MatrixMap.dual Λ.map A).PosSemidef := by
  let f := MatrixMap.dual Λ.map
  have hfStar : ∀ X, f Xᴴ = (f X)ᴴ := MatrixMap.dual_conjTranspose Λ.isPositive
  have hD_herm : (f (Aᴴ * A) - (f A)ᴴ * f A).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      ← hfStar (Aᴴ * A), conjTranspose_mul, conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD_herm fun x => ?_
  let y : ι → ℂ := f A *ᵥ x
  let w : ι × Fin 2 → ℂ := fun p => if p.2 = 0 then -y p.1 else x p.1
  let W : Matrix (ι × Fin 2) (ι × Fin 2) ℂ := Matrix.vecMulVec w (star w)
  let Z : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
    MatrixMap.kron Λ.map (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ) W
  have hZ : Z.PosSemidef := Λ.cp 2 (Matrix.posSemidef_vecMulVec_self_star w)
  let K : Matrix ι (ι × Fin 2) ℂ :=
    Matrix.of fun i p => if p.2 = 0 then (1 : Matrix ι ι ℂ) i p.1 else A i p.1
  have hKZ_nonneg : 0 ≤ (K * Z * Kᴴ).trace := (hZ.mul_mul_conjTranspose_same K).trace_nonneg
  let Z00 : Matrix ι ι ℂ := Matrix.of fun b₁ b₂ => Z (b₁, 0) (b₂, 0)
  let Z01 : Matrix ι ι ℂ := Matrix.of fun b₁ b₂ => Z (b₁, 0) (b₂, 1)
  let Z10 : Matrix ι ι ℂ := Matrix.of fun b₁ b₂ => Z (b₁, 1) (b₂, 0)
  let Z11 : Matrix ι ι ℂ := Matrix.of fun b₁ b₂ => Z (b₁, 1) (b₂, 1)
  have hKZK : K * Z * Kᴴ = Z00 + Z01 * Aᴴ + A * Z10 + A * Z11 * Aᴴ := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, K, Matrix.of_apply, ↓reduceIte, one_ne_zero,
      Matrix.add_apply, Z00, Z01, Z10, Z11, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, apply_ite star, star_one, star_zero]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      add_mul, Finset.sum_mul, mul_assoc]
    abel
  have hZ00 : Z00 = Λ.map (Matrix.vecMulVec y (star y)) := by
    rw [show Z00 = _ from kron_id_block Λ.map W 0 0]
    congr 1
    ext a₁ a₂
    simp [W, w, Matrix.vecMulVec_apply]
  have hZ01 : Z01 = - Λ.map (Matrix.vecMulVec y (star x)) := by
    rw [show Z01 = _ from kron_id_block Λ.map W 0 1, ← map_neg]
    congr 1
    ext a₁ a₂
    simp [W, w, Matrix.vecMulVec_apply]
  have hZ10 : Z10 = - Λ.map (Matrix.vecMulVec x (star y)) := by
    rw [show Z10 = _ from kron_id_block Λ.map W 1 0, ← map_neg]
    congr 1
    ext a₁ a₂
    simp [W, w, Matrix.vecMulVec_apply]
  have hZ11 : Z11 = Λ.map (Matrix.vecMulVec x (star x)) := by
    exact kron_id_block Λ.map W 1 1
  have htr00 : Z00.trace = star y ⬝ᵥ y := by
    rw [hZ00, Λ.TP, Matrix.trace_vecMulVec, dotProduct_comm]
  have htr01 : (Z01 * Aᴴ).trace = -(star y ⬝ᵥ y) := by
    rw [hZ01, Matrix.neg_mul, Matrix.trace_neg, ← MatrixMap.trace_mul_dual,
      trace_vecMulVec_mul, show MatrixMap.dual Λ.map Aᴴ = (f A)ᴴ from hfStar A,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have htr10 : (A * Z10).trace = -(star y ⬝ᵥ y) := by
    rw [Matrix.trace_mul_comm, hZ10, Matrix.neg_mul, Matrix.trace_neg,
      ← MatrixMap.trace_mul_dual, trace_vecMulVec_mul]
  have htr11 : (A * Z11 * Aᴴ).trace = star x ⬝ᵥ (f (Aᴴ * A) *ᵥ x) := by
    rw [Matrix.trace_mul_cycle, hZ11,
      Matrix.trace_mul_comm (Aᴴ * A) (Λ.map (Matrix.vecMulVec x (star x))),
      ← MatrixMap.trace_mul_dual, trace_vecMulVec_mul]
  have hquad_y : star x ⬝ᵥ (((f A)ᴴ * f A) *ᵥ x) = star y ⬝ᵥ y := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have htrace_eq : (K * Z * Kᴴ).trace =
      star x ⬝ᵥ ((f (Aᴴ * A) - (f A)ᴴ * f A) *ᵥ x) := by
    rw [hKZK, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      htr00, htr01, htr10, htr11, Matrix.sub_mulVec, dotProduct_sub, hquad_y]
    ring
  rwa [← htrace_eq]

/-- A star-preserving linear map satisfying `f (Aᴴ * A) = (f A)ᴴ * f A` for every `A` is
multiplicative (adapted from `PositiveLinearMap.apply_mul_of_apply_star_mul_self` in
`Physlib/Mathematics/CStarAlgebra/CompletelyPositiveMap.lean`, Apache-2.0). -/
private theorem apply_mul_of_apply_conjTranspose_mul_self (f : MatrixMap ι ι ℂ)
    (hfStar : ∀ X, f Xᴴ = (f X)ᴴ)
    (hsq : ∀ A, f (Aᴴ * A) = (f A)ᴴ * f A) (A B : Matrix ι ι ℂ) :
    f (A * B) = f A * f B := by
  have hab := hsq (Aᴴ + B)
  have hia := hsq (Aᴴ + Complex.I • B)
  have ha : f (A * Aᴴ) = f A * (f A)ᴴ := by
    simpa [hfStar] using hsq Aᴴ
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_I, neg_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    neg_mul, map_add, map_neg, map_smul, hfStar, hsq, ha] at hab hia
  apply smul_right_injective (Matrix ι ι ℂ) (by norm_num : (2 : ℂ) ≠ 0)
  ext i j
  have hab_ij := congrFun (congrFun hab i) j
  have hia_ij := congrFun (congrFun hia i) j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hab_ij hia_ij ⊢
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
    hab_ij - Complex.I * hia_ij

omit [Fintype ι] [DecidableEq ι] in
/-- Loewner antisymmetry: `Q - P ≥ 0` and `P - Q ≥ 0` imply `P = Q`. -/
private theorem eq_of_sub_posSemidef {P Q : Matrix ι ι ℂ}
    (hPQ : (Q - P).PosSemidef) (hQP : (P - Q).PosSemidef) : P = Q :=
  le_antisymm (Matrix.le_iff.mpr hPQ) (Matrix.le_iff.mpr hQP)

/-- Every `⋆`-automorphism of `Matrix ι ι ℂ` is conjugation by a unitary matrix
(adapted from `QuantumMechanics.conjStarAlgAut_surjective` in
`Physlib/QuantumMechanics/HilbertSpaces/Reversible.lean`, Apache-2.0). -/
theorem exists_unitary_conj_of_starAlgEquiv (E : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ) :
    ∃ V ∈ Matrix.unitaryGroup ι ℂ, ∀ Y : Matrix ι ι ℂ, E Y = V * Y * Vᴴ := by
  let eCLM : Matrix ι ι ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    Matrix.toEuclideanCLM
  let F : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    eCLM.symm.trans (E.trans eCLM)
  have hF_cont : Continuous F :=
    (NonUnitalStarAlgHom.isometry F.toNonUnitalStarAlgHom F.injective).continuous
  obtain ⟨U_iso, hU_iso⟩ := F.eq_linearIsometryEquivConjStarAlgEquiv hF_cont
  let u : unitary (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    Unitary.linearIsometryEquiv.symm U_iso
  have hF_conj :
      F = Unitary.conjStarAlgAut ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) u := by
    rw [Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv]
    exact hU_iso
  let φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →⋆ₐ[ℂ] Matrix ι ι ℂ :=
    eCLM.symm.toStarAlgHom
  let V : Matrix ι ι ℂ := φ (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  have hV_mem : V ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change φ (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) *
      star (φ (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) = 1
    rw [← map_star φ, ← map_mul φ, (Unitary.mem_iff.mp u.property).2, map_one φ]
  refine ⟨V, hV_mem, fun Y => ?_⟩
  have hFY :
      F (eCLM Y) =
        (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) * eCLM Y *
          star (u : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
    change F (eCLM Y) =
      Unitary.conjStarAlgAut ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) u (eCLM Y)
    rw [hF_conj]
  have heY : E Y = φ (F (eCLM Y)) := by
    simp [φ, F]
  rw [heY, hFY, map_mul φ, map_mul φ, map_star φ]
  have hsymm : φ (eCLM Y) = Y := eCLM.symm_apply_apply Y
  rw [hsymm, Matrix.star_eq_conjTranspose]

/-- **Main theorem (`SCOUT` #8): every reversible CPTP channel is unitary.**
If `Φ Ψ : CPTPMap ι ι` are two-sided inverses on `Matrix ι ι ℂ`, then `Φ.IsUnitary`
(there exists `U : Matrix.unitaryGroup ι ℂ` with `Φ = CPTPMap.ofUnitary U`). -/
theorem isUnitary_of_reversible_cptp (Φ Ψ : CPTPMap ι ι)
    (hL : ∀ X, Ψ.map (Φ.map X) = X) (hR : ∀ Y, Φ.map (Ψ.map Y) = Y) :
    Φ.IsUnitary := by
  let f := MatrixMap.dual Φ.map
  let g := MatrixMap.dual Ψ.map
  have hfg : ∀ Y, f (g Y) = Y := MatrixMap.dual_cancel hL
  have hgf : ∀ X, g (f X) = X := MatrixMap.dual_cancel hR
  have hfStar : ∀ X, f Xᴴ = (f X)ᴴ := MatrixMap.dual_conjTranspose Φ.isPositive
  have hgPos : g.IsPositive := MatrixMap.dual_isPositive Ψ.isPositive
  have hsq : ∀ A, f (Aᴴ * A) = (f A)ᴴ * f A := by
    intro A
    have hKS_f : (f (Aᴴ * A) - (f A)ᴴ * f A).PosSemidef := Φ.kadison_schwarz_dual A
    have hg_mono : (Aᴴ * A - g ((f A)ᴴ * f A)).PosSemidef := by
      have h := hgPos hKS_f
      rwa [map_sub, hgf (Aᴴ * A)] at h
    have hKS_g : (g ((f A)ᴴ * f A) - Aᴴ * A).PosSemidef := by
      have h := Ψ.kadison_schwarz_dual (f A)
      rwa [hgf A] at h
    have hg_eq : g ((f A)ᴴ * f A) = Aᴴ * A := eq_of_sub_posSemidef hg_mono hKS_g
    calc
      f (Aᴴ * A) = f (g ((f A)ᴴ * f A)) := by rw [hg_eq]
      _ = (f A)ᴴ * f A := hfg _
  have hfMul : ∀ A B, f (A * B) = f A * f B :=
    apply_mul_of_apply_conjTranspose_mul_self f hfStar hsq
  let E : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_mul' := hfMul
      map_add' := f.map_add
      map_smul' := f.map_smul
      map_star' := fun X => by simpa [Matrix.star_eq_conjTranspose] using hfStar X }
  obtain ⟨V, hV_mem, hf_conj⟩ := exists_unitary_conj_of_starAlgEquiv E
  have hVh_mem : Vᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hV_mem
  let W : Matrix.unitaryGroup ι ℂ := ⟨Vᴴ, hVh_mem⟩
  refine ⟨W, ?_⟩
  have hmap : Φ.toLinearMap = (CPTPMap.ofUnitary W).toLinearMap := by
    apply LinearMap.ext
    intro X
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Y
    rw [← MatrixMap.trace_mul_dual]
    have hfY : MatrixMap.dual Φ.map Y = V * Y * Vᴴ := hf_conj Y
    rw [hfY]
    dsimp only [CPTPMap.ofUnitary, MatrixMap.conj_apply, W]
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc X (V * Y) Vᴴ,
      Matrix.trace_mul_cycle X (V * Y) Vᴴ]
    simp only [Matrix.mul_assoc]
  cases Φ with
  | mk m TP cp =>
      dsimp only [CPTPMap.ofUnitary] at hmap ⊢
      subst hmap
      rfl

/-- Explicit matrix-conjugation corollary of `isUnitary_of_reversible_cptp`:
if `Φ` has a two-sided `CPTPMap` inverse, then `Φ.map = MatrixMap.conj U` for some unitary `U`. -/
theorem exists_unitary_conj_of_reversible_cptp (Φ Ψ : CPTPMap ι ι)
    (hL : ∀ X, Ψ.map (Φ.map X) = X) (hR : ∀ Y, Φ.map (Ψ.map Y) = Y) :
    ∃ U : Matrix.unitaryGroup ι ℂ, Φ.map = MatrixMap.conj (U : Matrix ι ι ℂ) := by
  rcases isUnitary_of_reversible_cptp Φ Ψ hL hR with ⟨U, rfl⟩
  exact ⟨U, rfl⟩

/-- Two-sided CPTP invertibility is equivalent to `CPTPMap.IsUnitary`. -/
theorem isUnitary_iff_reversible_cptp (Φ : CPTPMap ι ι) :
    Φ.IsUnitary ↔
      ∃ Ψ : CPTPMap ι ι, (∀ X, Ψ.map (Φ.map X) = X) ∧ (∀ Y, Φ.map (Ψ.map Y) = Y) := by
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨CPTPMap.ofUnitary (star U), fun X => ?_, fun Y => ?_⟩
    · change (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ) *
          ((U : Matrix ι ι ℂ)ᴴ)ᴴ = X
      have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.property
      rw [conjTranspose_conjTranspose]
      calc
        (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ)ᴴ) * (U : Matrix ι ι ℂ)
          = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * X *
              ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    · change (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * Y * ((U : Matrix ι ι ℂ)ᴴ)ᴴ) *
          (U : Matrix ι ι ℂ)ᴴ = Y
      have hU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp U.property
      rw [conjTranspose_conjTranspose]
      calc
        (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * Y * (U : Matrix ι ι ℂ)) * (U : Matrix ι ι ℂ)ᴴ
          = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * Y *
              ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = Y := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨Ψ, hL, hR⟩
    exact isUnitary_of_reversible_cptp Φ Ψ hL hR

/-! ### Connection to `Unification.Correspondence` (viscous decoherence has no CPTP inverse) -/

/-- Every unitary channel preserves `Correspondence.ViscousZeitlinFluid.purity`. -/
theorem CPTPMap.IsUnitary.purity_eq {Φ : CPTPMap ι ι} (hΦ : Φ.IsUnitary) (ρ : Matrix ι ι ℂ) :
    Correspondence.ViscousZeitlinFluid.purity (Φ.map ρ) =
      Correspondence.ViscousZeitlinFluid.purity ρ := by
  rcases hΦ with ⟨U, rfl⟩
  unfold Correspondence.ViscousZeitlinFluid.purity
  change ((U.val * ρ * U.valᴴ) * (U.val * ρ * U.valᴴ)).trace.re = (ρ * ρ).trace.re
  have hU1 : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hsq : (U.val * ρ * U.valᴴ) * (U.val * ρ * U.valᴴ) = U.val * (ρ * ρ) * U.valᴴ := by
    calc
      (U.val * ρ * U.valᴴ) * (U.val * ρ * U.valᴴ)
        = U.val * (ρ * (U.valᴴ * U.val) * ρ) * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * (ρ * ρ) * U.valᴴ := by rw [hU1, Matrix.mul_one]
  rw [hsq, Correspondence.trace_conj hU1]

/-- Any CPTP channel that strictly reduces purity on some state admits **no** two-sided
CPTP recovery inverse. -/
theorem no_reversible_cptp_of_purity_lt (Φ : CPTPMap ι ι) {ρ : Matrix ι ι ℂ}
    (hpur : Correspondence.ViscousZeitlinFluid.purity (Φ.map ρ) <
      Correspondence.ViscousZeitlinFluid.purity ρ) :
    ¬ ∃ Ψ : CPTPMap ι ι, (∀ X, Ψ.map (Φ.map X) = X) ∧ (∀ Y, Φ.map (Ψ.map Y) = Y) := by
  intro hrev
  have hU : Φ.IsUnitary := (isUnitary_iff_reversible_cptp Φ).mpr hrev
  rw [hU.purity_eq ρ] at hpur
  exact lt_irrefl _ hpur

/-- **Viscous decoherence precludes CPTP reversibility (`SCOUT` #8 + `Correspondence`).**
Across any active dissipative instant `t₀ ∈ (a, b)` where `F.L (F.W t₀) ≠ 0`, the strict
purity loss of `F.affineState ε` (`ViscousZeitlinFluid.viscosity_decoheres`) ensures that
no CPTP channel carrying `F.affineState ε a` to `F.affineState ε b` admits a CPTP recovery
inverse. -/
theorem no_reversible_cptp_viscous_evolution (F : Correspondence.ViscousZeitlinFluid ι)
    {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hL : F.L (F.W t₀) ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) (hc : (1 + (ε : ℂ) • F.hamiltonian 0).trace ≠ 0)
    (Φ : CPTPMap ι ι) (hΦ : Φ.map (F.affineState ε a) = F.affineState ε b) :
    ¬ ∃ Ψ : CPTPMap ι ι, (∀ X, Ψ.map (Φ.map X) = X) ∧ (∀ Y, Φ.map (Ψ.map Y) = Y) := by
  have hdec := (F.viscosity_decoheres ha hb hL hε hc).2.2.2.2
  rw [← hΦ] at hdec
  exact no_reversible_cptp_of_purity_lt Φ hdec

end TraceDual

end Unification.Physlib

#print axioms Unification.Physlib.single_eq_smul_one
#print axioms Unification.Physlib.MatrixMap.trace_mul_dual
#print axioms Unification.Physlib.MatrixMap.dual_one
#print axioms Unification.Physlib.MatrixMap.dual_cancel
#print axioms Unification.Physlib.trace_vecMulVec_mul
#print axioms Unification.Physlib.MatrixMap.dual_isPositive
#print axioms Unification.Physlib.MatrixMap.dual_conjTranspose
#print axioms Unification.Physlib.kron_id_block
#print axioms Unification.Physlib.CPTPMap.kadison_schwarz_dual
#print axioms Unification.Physlib.apply_mul_of_apply_conjTranspose_mul_self
#print axioms Unification.Physlib.eq_of_sub_posSemidef
#print axioms Unification.Physlib.exists_unitary_conj_of_starAlgEquiv
#print axioms Unification.Physlib.isUnitary_of_reversible_cptp
#print axioms Unification.Physlib.exists_unitary_conj_of_reversible_cptp
#print axioms Unification.Physlib.isUnitary_iff_reversible_cptp
#print axioms Unification.Physlib.CPTPMap.IsUnitary.purity_eq
#print axioms Unification.Physlib.no_reversible_cptp_of_purity_lt
#print axioms Unification.Physlib.no_reversible_cptp_viscous_evolution
