/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Alex Meiburg
-/
import Unification.Physlib.QuantumInfo
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Port of QuantumInfo's matrix maps and CPTP channels

Provenance (ported, minimal):
* `QuantumInfo/Channels/MatrixMap.lean` — `MatrixMap`, `MatrixMap.kron`, `MatrixMap.kron_def`;
* `QuantumInfo/Channels/Unbundled.lean` — `MatrixMap.IsTracePreserving`, `MatrixMap.IsPositive`,
  `MatrixMap.IsCompletelyPositive`, `MatrixMap.conj`, `MatrixMap.conj_isPositive`,
  `MatrixMap.conj_isCompletelyPositive`;
* `QuantumInfo/Channels/Bundled.lean` — `CPTPMap`;
* `QuantumInfo/Channels/CPTP.lean` — `CPTPMap.ofUnitary`, `CPTPMap.IsUnitary`;
* `QuantumInfo/ForMathlib/HermitianMat/Unitary.lean` — the notation `𝐔[n]` for
  `Matrix.unitaryGroup n ℂ` (here spelled out).

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* upstream `CPTPMap` is built by `extends` from `HPMap`, `PMap`, `TPMap`, `PTPMap` and `CPMap`, whose
  extra fields (`HP`, `pos`) all have defaults derived from `cp`. A channel is therefore exactly a
  linear map with the fields `TP` and `cp`; the port is that flat structure, specialised to `ℂ`;
* the action of a channel on `MState`s is upstream's `CPTPMap` `FunLike` instance; here it is the
  function `CPTPMap.apply`, with the same underlying matrix;
* `kron_def` and `conj_isCompletelyPositive` have proofs rewritten for this Mathlib.
-/

namespace Unification.Physlib

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Kronecker

/-- Linear maps between square matrices. Upstream: `MatrixMap`. -/
abbrev MatrixMap (A B R : Type*) [Semiring R] := Matrix A A R →ₗ[R] Matrix B B R

namespace MatrixMap

variable {A B C D R : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Upstream: `MatrixMap.IsTracePreserving`. -/
def IsTracePreserving [Semiring R] (M : MatrixMap A B R) : Prop :=
  ∀ x : Matrix A A R, (M x).trace = x.trace

/-- Upstream: `MatrixMap.IsPositive` (at `R = ℂ`). -/
def IsPositive (M : MatrixMap A B ℂ) : Prop :=
  ∀ ⦃x⦄, x.PosSemidef → (M x).PosSemidef

variable [DecidableEq A] [DecidableEq C]

/-- The Kronecker product of matrix maps. Upstream: `MatrixMap.kron` (verbatim). -/
noncomputable def kron [CommSemiring R] (M₁ : MatrixMap A B R) (M₂ : MatrixMap C D R) :
    MatrixMap (A × C) (B × D) R :=
  let h₁ := (LinearMap.toMatrix (Module.Basis.tensorProduct (Matrix.stdBasis R A A)
      (Matrix.stdBasis R C C))
      (Module.Basis.tensorProduct (Matrix.stdBasis R B B) (Matrix.stdBasis R D D)))
    (TensorProduct.map M₁ M₂)
  let r₁ := Equiv.prodProdProdComm B B D D
  let r₂ := Equiv.prodProdProdComm A A C C
  let h₂ := Matrix.reindex r₁ r₂ h₁
  Matrix.toLin (Matrix.stdBasis R (A × C) (A × C)) (Matrix.stdBasis R (B × D) (B × D)) h₂

/-- Coordinates in the standard matrix basis are the entries (helper for `kron_def`). -/
lemma stdBasis_repr {R m n : Type*} [Fintype m] [Fintype n] [CommSemiring R] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n R) (i : m) (j : n) :
    (Matrix.stdBasis R m n).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis, Module.Basis.map_repr, Module.Basis.repr_reindex]

set_option maxHeartbeats 800000 in
/-- The entrywise form of `kron`. Upstream: `MatrixMap.kron_def`. -/
theorem kron_def [CommSemiring R] (M₁ : MatrixMap A B R) (M₂ : MatrixMap C D R)
    (M : Matrix (A × C) (A × C) R) (b₁ b₂ : B) (d₁ d₂ : D) :
    (kron M₁ M₂) M (b₁, d₁) (b₂, d₂) = ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂,
      (M₁ (Matrix.single a₁ a₂ 1) b₁ b₂) * (M₂ (Matrix.single c₁ c₂ 1) d₁ d₂) *
        (M (a₁, c₁) (a₂, c₂)) := by
  classical
  have hM : M = ∑ a₁ : A, ∑ a₂ : A, ∑ c₁ : C, ∑ c₂ : C,
      M (a₁, c₁) (a₂, c₂) • Matrix.single (a₁, c₁) (a₂, c₂) (1 : R) := by
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single a₁ (by intro b _ hb; simp [hb]) (by simp),
      Finset.sum_eq_single a₂ (by intro b _ hb; simp [hb]) (by simp),
      Finset.sum_eq_single c₁ (by intro b _ hb; simp [hb]) (by simp),
      Finset.sum_eq_single c₂ (by intro b _ hb; simp [hb]) (by simp)]
    simp
  conv_lhs => rw [hM]
  simp only [map_sum, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
  rw [mul_comm]
  congr 1
  simp only [kron, Matrix.reindex_apply, Equiv.prodProdProdComm_symm]
  rw [← Matrix.stdBasis_eq_single, Matrix.toLin_self]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((b₁, d₁), (b₂, d₂))]
  · rw [Matrix.stdBasis_eq_single]
    simp only [Matrix.single_apply_same, mul_one, Matrix.submatrix_apply,
      Equiv.prodProdProdComm_apply, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply,
      TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
      stdBasis_repr, Matrix.stdBasis_eq_single]
    ring
  · rintro ⟨x, y⟩ _ hx
    rw [Matrix.stdBasis_eq_single, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hx
    · simp
  · simp

/-- Upstream: `MatrixMap.IsCompletelyPositive` (at `R = ℂ`). -/
def IsCompletelyPositive (M : MatrixMap A B ℂ) : Prop :=
  ∀ n : ℕ, (kron M (LinearMap.id : MatrixMap (Fin n) (Fin n) ℂ)).IsPositive

end MatrixMap

/-- Conjugation `x ↦ y x yᴴ`. Upstream: `MatrixMap.conj`. -/
def MatrixMap.conj {A B R : Type*} [Fintype A] [CommSemiring R] [StarRing R]
    (y : Matrix B A R) : MatrixMap A B R where
  toFun x := y * x * y.conjTranspose
  map_add' x z := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r x := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

namespace MatrixMap

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]

omit [Fintype B] [DecidableEq A] in
@[simp] lemma conj_apply (y : Matrix B A ℂ) (x : Matrix A A ℂ) :
    conj y x = y * x * y.conjTranspose := rfl

omit [Fintype B] in
/-- Conjugating a matrix unit (helper for `conj_isCompletelyPositive`). -/
lemma conj_single_apply (y : Matrix B A ℂ) (a₁ a₂ : A) (b₁ b₂ : B) :
    (y * Matrix.single a₁ a₂ (1 : ℂ) * yᴴ) b₁ b₂ = y b₁ a₁ * star (y b₂ a₂) := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

omit [Fintype B] in
/-- The entrywise sum of `kron_def` for `conj y ⊗ id` is conjugation by `y ⊗ₖ 1`. -/
lemma conj_kron_one_apply {n : ℕ} (y : Matrix B A ℂ)
    (m : Matrix (A × Fin n) (A × Fin n) ℂ) (b₁ b₂ : B) (d₁ d₂ : Fin n) :
    ∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂, (y * Matrix.single a₁ a₂ (1 : ℂ) * yᴴ) b₁ b₂ *
      (Matrix.single c₁ c₂ (1 : ℂ)) d₁ d₂ * m (a₁, c₁) (a₂, c₂) =
    ((y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * m * (y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ)
      (b₁, d₁) (b₂, d₂) := by
  simp only [conj_single_apply, Matrix.single_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  simp only [ite_and]
  rw [Finset.sum_eq_single d₁ (by intro b _ hb; simp [hb]) (by simp)]
  simp
  ring

omit [DecidableEq A] in
/-- Upstream: `MatrixMap.conj_isPositive`. -/
lemma conj_isPositive (y : Matrix B A ℂ) : (conj y).IsPositive :=
  fun _ hX => hX.mul_mul_conjTranspose_same y

/-- Conjugation by any matrix is completely positive. Upstream:
`MatrixMap.conj_isCompletelyPositive` (proof rewritten: `kron (conj y) id` is conjugation by
`y ⊗ₖ 1`). -/
theorem conj_isCompletelyPositive (y : Matrix B A ℂ) : (conj y).IsCompletelyPositive := by
  intro n m hm
  classical
  have key : kron (conj y) (LinearMap.id : MatrixMap (Fin n) (Fin n) ℂ) m =
      (y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * m * (y ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
    ext ⟨b₁, d₁⟩ ⟨b₂, d₂⟩
    rw [kron_def]
    simp only [conj_apply, LinearMap.id_apply]
    exact conj_kron_one_apply y m b₁ b₂ d₁ d₂
  rw [key]
  exact hm.mul_mul_conjTranspose_same _

end MatrixMap

/-- Completely positive trace-preserving maps (quantum channels). Upstream: `CPTPMap`
(flattened; see the module docstring). -/
structure CPTPMap (dIn dOut : Type*) [Fintype dIn] [Fintype dOut] [DecidableEq dIn] where
  toLinearMap : MatrixMap dIn dOut ℂ
  TP : MatrixMap.IsTracePreserving toLinearMap
  cp : MatrixMap.IsCompletelyPositive toLinearMap

namespace CPTPMap

variable {dIn dOut : Type*} [Fintype dIn] [Fintype dOut] [DecidableEq dIn] [DecidableEq dOut]

/-- The underlying matrix map. Upstream: `CPTPMap.map` (from `HPMap.map`). -/
abbrev map (Λ : CPTPMap dIn dOut) : MatrixMap dIn dOut ℂ := Λ.toLinearMap

omit [DecidableEq dOut] in
/-- A completely positive map is positive. Upstream: `MatrixMap.IsCompletelyPositive.IsPositive`
(here proved from the `n = 1` case through `kron_def`). -/
theorem isPositive (Λ : CPTPMap dIn dOut) : MatrixMap.IsPositive Λ.map := by
  intro x hx
  classical
  have h := Λ.cp 1 (x := x ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (hx.kronecker Matrix.PosSemidef.one)
  have heq : Λ.map x = (Matrix.reindex (Equiv.prodUnique dOut (Fin 1))
      (Equiv.prodUnique dOut (Fin 1)))
      (MatrixMap.kron Λ.map (LinearMap.id : MatrixMap (Fin 1) (Fin 1) ℂ)
        (x ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
    ext b₁ b₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodUnique_symm_apply]
    rw [MatrixMap.kron_def]
    simp only [LinearMap.id_apply, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Fin.isValue, Matrix.one_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, and_self, ite_true, mul_one]
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp only [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [← mul_one (x a₁ a₂), ← smul_eq_mul, ← Matrix.smul_single, LinearMap.map_smul]
    simp [mul_comm]
  rw [heq]
  exact h.submatrix _

/-- A channel sends mixed states to mixed states. Upstream: the `FunLike` instance of `CPTPMap`
on `MState`s. -/
noncomputable def apply (Λ : CPTPMap dIn dOut) (ρ : MState dIn) : MState dOut where
  M := ⟨Λ.map ρ.m, (Λ.isPositive ρ.psd).isHermitian⟩
  nonneg := HermitianMat.zero_le_iff.mpr (Λ.isPositive ρ.psd)
  tr := by
    change (Λ.map ρ.m).trace.re = 1
    rw [Λ.TP, ρ.tr']
    simp

@[simp] lemma apply_m (Λ : CPTPMap dIn dOut) (ρ : MState dIn) : (Λ.apply ρ).m = Λ.map ρ.m := rfl

/-- Conjugation by a unitary, as a channel. Upstream: `CPTPMap.ofUnitary`. -/
noncomputable def ofUnitary (U : Matrix.unitaryGroup dIn ℂ) : CPTPMap dIn dIn where
  toLinearMap := MatrixMap.conj U.val
  TP := by
    intro x
    change (U.val * x * U.valᴴ).trace = x.trace
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
      Matrix.UnitaryGroup.star_mul_self, Matrix.one_mul]
  cp := MatrixMap.conj_isCompletelyPositive U.val

/-- A channel is unitary iff it is `ofUnitary U`. Upstream: `CPTPMap.IsUnitary`. -/
def IsUnitary (Λ : CPTPMap dIn dIn) : Prop := ∃ U, Λ = ofUnitary U

end CPTPMap

end Unification.Physlib

#print axioms Unification.Physlib.MatrixMap.stdBasis_repr
#print axioms Unification.Physlib.MatrixMap.kron_def
#print axioms Unification.Physlib.MatrixMap.conj_apply
#print axioms Unification.Physlib.MatrixMap.conj_single_apply
#print axioms Unification.Physlib.MatrixMap.conj_kron_one_apply
#print axioms Unification.Physlib.MatrixMap.conj_isPositive
#print axioms Unification.Physlib.MatrixMap.conj_isCompletelyPositive
#print axioms Unification.Physlib.CPTPMap.isPositive
#print axioms Unification.Physlib.CPTPMap.apply_m
