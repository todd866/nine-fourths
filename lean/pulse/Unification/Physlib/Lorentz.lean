/-
Copyright (c) 2024 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Port of Physlib's Minkowski matrix, Lorentz group and coordinate boosts

Provenance (ported, minimal):
* `Physlib/Relativity/MinkowskiMatrix.lean` — `minkowskiMatrix`, `minkowskiMatrix.as_diagonal`,
  `minkowskiMatrix.sq`, `minkowskiMatrix.eq_transpose`, `minkowskiMatrix.dual`;
* `Physlib/Relativity/LorentzGroup/Basic.lean` — `LorentzGroup`, `mem_iff_self_mul_dual`,
  `mem_iff_dual_mul_self`, `mem_iff_transpose_mul_minkowskiMatrix_mul_self`;
* `Physlib/Relativity/LorentzGroup/Boosts/Basic.lean` — `LorentzGroup.γ`, `LorentzGroup.boost`;
* `Physlib/Relativity/Tensors/RealTensor/Vector/MinkowskiProduct.lean` — the coordinate formula of
  `Lorentz.Vector.minkowskiProductMap` (upstream lemma `minkowskiProductMap_toCoord`).

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Built on Lean `v4.36.0` and Mathlib tag `v4.36.0`.

Adaptations:
* every declaration lives under `Unification.Physlib` so that the real Physlib can be imported
  beside this file without a clash;
* upstream `LorentzGroup.boost` is bundled as an element of the subtype `LorentzGroup d`; here the
  matrix `boostMatrix` is ported verbatim and its membership is the separate theorem `boost_mem`,
  proved by the same entrywise argument as upstream `boost.h`;
* upstream defines the Minkowski product through its tensor-contraction machinery
  (`{η' d | μ ν ⊗ p | μ ⊗ q | ν}ᵀ.toScalar`). That machinery is not ported. `minkowskiProduct`
  below is the coordinate formula upstream proves equal to it (`minkowskiProductMap_toCoord`),
  written as `p ⬝ᵥ (η *ᵥ q)`; `minkowskiProduct_toCoord` re-proves the coordinate formula.
-/

namespace Unification.Physlib

open Matrix

/-! ## A. The Minkowski matrix (upstream `Physlib/Relativity/MinkowskiMatrix.lean`) -/

/-- The `d.succ`-dimensional real matrix of the form `diag(1, -1, -1, -1, ...)`.
Upstream: `minkowskiMatrix`. -/
def minkowskiMatrix {d : ℕ} : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 1) (Fin d) ℝ

namespace minkowskiMatrix

variable {d : ℕ}

/-- Upstream: `minkowskiMatrix.as_diagonal`. -/
lemma as_diagonal : @minkowskiMatrix d = diagonal (Sum.elim 1 (-1)) := by
  simp [minkowskiMatrix, LieAlgebra.Orthogonal.indefiniteDiagonal]

@[simp] lemma inl_inl (i j : Fin 1) :
    @minkowskiMatrix d (Sum.inl i) (Sum.inl j) = if i = j then 1 else 0 := by
  simp [as_diagonal, diagonal_apply]

@[simp] lemma inr_inr (i j : Fin d) :
    @minkowskiMatrix d (Sum.inr i) (Sum.inr j) = if i = j then -1 else 0 := by
  simp [as_diagonal, diagonal_apply]

@[simp] lemma inl_inr (i : Fin 1) (j : Fin d) :
    @minkowskiMatrix d (Sum.inl i) (Sum.inr j) = 0 := by
  simp [as_diagonal]

@[simp] lemma inr_inl (i : Fin d) (j : Fin 1) :
    @minkowskiMatrix d (Sum.inr i) (Sum.inl j) = 0 := by
  simp [as_diagonal]

/-- The Minkowski matrix is self-inverting. Upstream: `minkowskiMatrix.sq`. -/
@[simp]
lemma sq : @minkowskiMatrix d * minkowskiMatrix = 1 := by
  rw [as_diagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  cases i <;> simp

/-- The Minkowski matrix is symmetric. Upstream: `minkowskiMatrix.eq_transpose`. -/
@[simp]
lemma eq_transpose : minkowskiMatrixᵀ = @minkowskiMatrix d := by
  simp [as_diagonal]

/-- The dual of a matrix with respect to the Minkowski metric, `η * Λᵀ * η`.
Upstream: `minkowskiMatrix.dual`. -/
def dual (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  minkowskiMatrix * Λᵀ * minkowskiMatrix

end minkowskiMatrix

/-! ## B. The Lorentz group (upstream `Physlib/Relativity/LorentzGroup/Basic.lean`) -/

open minkowskiMatrix in
/-- The Lorentz group is the subset of matrices for which `Λ * dual Λ = 1`.
Upstream: `LorentzGroup`. -/
def LorentzGroup (d : ℕ) : Set (Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :=
  {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ | Λ * dual Λ = 1}

namespace LorentzGroup

open minkowskiMatrix

variable {d : ℕ} {Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ}

/-- Upstream: `LorentzGroup.mem_iff_self_mul_dual`. -/
lemma mem_iff_self_mul_dual : Λ ∈ LorentzGroup d ↔ Λ * dual Λ = 1 := Iff.rfl

/-- Upstream: `LorentzGroup.mem_iff_dual_mul_self`. -/
lemma mem_iff_dual_mul_self : Λ ∈ LorentzGroup d ↔ dual Λ * Λ = 1 := by
  rw [mem_iff_self_mul_dual]
  exact _root_.mul_eq_one_comm

/-- A matrix `Λ` is in the Lorentz group iff `Λᵀ * η * Λ = η`.
Upstream: `LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self`. -/
lemma mem_iff_transpose_mul_minkowskiMatrix_mul_self :
    Λ ∈ LorentzGroup d ↔ Λᵀ * minkowskiMatrix * Λ = minkowskiMatrix := by
  rw [mem_iff_dual_mul_self, dual]
  constructor
  · intro h
    calc Λᵀ * minkowskiMatrix * Λ
        = minkowskiMatrix * (minkowskiMatrix * Λᵀ * minkowskiMatrix * Λ) := by
          simp only [← Matrix.mul_assoc, minkowskiMatrix.sq, Matrix.one_mul]
      _ = minkowskiMatrix := by rw [h, Matrix.mul_one]
  · intro h
    calc minkowskiMatrix * Λᵀ * minkowskiMatrix * Λ
        = minkowskiMatrix * (Λᵀ * minkowskiMatrix * Λ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, minkowskiMatrix.sq]

/-! ## C. Boosts (upstream `Physlib/Relativity/LorentzGroup/Boosts/Basic.lean`) -/

/-- The Lorentz factor. Upstream: `LorentzGroup.γ`. -/
noncomputable def γ (β : ℝ) : ℝ := 1 / Real.sqrt (1 - β ^ 2)

/-- Upstream: `LorentzGroup.γ_sq`. -/
lemma γ_sq (β : ℝ) (hβ : |β| < 1) : (γ β) ^ 2 = 1 / (1 - β ^ 2) := by
  have h : 0 ≤ 1 - β ^ 2 := by
    have := abs_lt.mp hβ
    nlinarith
  rw [γ, div_pow, one_pow, Real.sq_sqrt h]

/-- The matrix of the Lorentz boost in the space direction `i` with speed `β`.
Upstream: the underlying matrix of `LorentzGroup.boost i β hβ` (entries copied verbatim). -/
noncomputable def boostMatrix (i : Fin d) (β : ℝ) : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  fun j k =>
    if k = Sum.inl 0 ∧ j = Sum.inl 0 then γ β
    else if k = Sum.inl 0 ∧ j = Sum.inr i then - γ β * β
    else if k = Sum.inr i ∧ j = Sum.inl 0 then - γ β * β
    else if k = Sum.inr i ∧ j = Sum.inr i then γ β else
    if j = k then 1 else 0

set_option backward.isDefEq.respectTransparency false in
/-- Upstream `LorentzGroup.boost` lands in the Lorentz group (upstream field `boost.h`). -/
theorem boost_mem (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    boostMatrix i β ∈ LorentzGroup d := by
  have dual_apply (Λ : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) (μ ν : Fin 1 ⊕ Fin d) :
      dual Λ μ ν = minkowskiMatrix μ μ * Λ ν μ * minkowskiMatrix ν ν := by
    simp [dual, as_diagonal]
  have inl0 : @minkowskiMatrix d (Sum.inl 0) (Sum.inl 0) = 1 := by
    simp
  have inri (b : Fin d) : minkowskiMatrix (Sum.inr b) (Sum.inr b) = -1 := by
    simp
  have hγ : (γ β) ^ 2 - (γ β) ^ 2 * β ^ 2 = 1 := by
    have hne : 1 - β ^ 2 ≠ 0 := by
      have := abs_lt.mp hβ
      nlinarith
    rw [show (γ β) ^ 2 - (γ β) ^ 2 * β ^ 2 = (γ β) ^ 2 * (1 - β ^ 2) by ring, γ_sq β hβ]
    exact div_mul_cancel₀ 1 hne
  rw [mem_iff_dual_mul_self]
  ext j k
  rw (config := { transparency := .default }) [Matrix.mul_apply]
  conv_lhs =>
    enter [2, x]
    rw [dual_apply]
  simp only [boostMatrix, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton]
  rw [inl0]
  simp only [Fin.isValue, and_true, reduceCtorEq, and_false, ↓reduceIte, neg_mul, mul_ite,
    mul_neg, mul_one, mul_zero, ite_mul, zero_mul, Sum.inr.injEq]
  conv_lhs =>
    enter [2, 2, x]
    rw [inri]
  simp only [Fin.isValue, mul_neg, mul_one, neg_mul, neg_neg]
  by_cases hj : j = Sum.inl 0
  · subst hj
    simp only [Fin.isValue, ↓reduceIte, inl0, one_mul, true_and, reduceCtorEq, false_and]
    rw [Finset.sum_eq_single i]
    · simp only [Fin.isValue, and_true, ↓reduceIte]
      by_cases hk : k = Sum.inl 0
      · subst hk
        simp only [Fin.isValue, ↓reduceIte, one_apply_eq]
        linear_combination hγ
      · simp only [Fin.isValue, hk, ↓reduceIte]
        by_cases hk' : k = Sum.inr i
        · simp only [hk', ↓reduceIte, Fin.isValue, ne_eq, reduceCtorEq, not_false_eq_true,
            one_apply_ne]
          ring
        · simp only [hk', ↓reduceIte, Fin.isValue]
          rw [one_apply_ne fun a => hk (id (Eq.symm a))]
          rw [ite_eq_right (by exact fun a => hk (id (Eq.symm a)))]
          rw [ite_eq_right (by exact fun a => hk' (id (Eq.symm a)))]
          simp
    · intro b _ hb
      simp [hb]
    · simp
  · match j with
    | Sum.inl 0 => simp at hj
    | Sum.inr j =>
    rw [inri, Finset.sum_eq_single j]
    · by_cases hj' : j = i
      · subst hj'
        match k with
        | Sum.inl 0 =>
          simp only [Fin.isValue, ↓reduceIte, reduceCtorEq, neg_mul, one_mul, neg_neg, and_self,
            and_true, ne_eq, not_false_eq_true, one_apply_ne]
          ring
        | Sum.inr k =>
        by_cases hk : k = j
        · subst hk
          simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, neg_mul, one_mul, neg_neg, and_true,
            and_self, one_apply_eq]
          linear_combination hγ
        · rw (config := { transparency := .default }) [Matrix.one_apply]
          simp only [Fin.isValue, reduceCtorEq, ↓reduceIte, Sum.inr.injEq, hk, and_true, and_self,
            neg_mul, one_mul, neg_neg, zero_add]
          rw [ite_eq_right (fun a => hk (id (Eq.symm a))),
            ite_eq_right (fun a => hk (id (Eq.symm a)))]
      · rw (config := { transparency := .default }) [Matrix.one_apply]
        simp [hj']
    · intro b _ hb
      simp only [Fin.isValue, reduceCtorEq, false_and, ↓reduceIte, Sum.inr.injEq, neg_mul,
        one_mul, hb]
      match k with
      | Sum.inl 0 =>
        simp only [Fin.isValue, true_and, neg_neg, reduceCtorEq, false_and, ↓reduceIte,
          ite_eq_right_iff, neg_eq_zero, mul_eq_zero, or_self_left, and_imp]
        intro h1 h2
        subst h1 h2
        simp at hb
      | Sum.inr k =>
      simp only [Fin.isValue, reduceCtorEq, false_and, ↓reduceIte, Sum.inr.injEq, neg_neg]
      by_cases hb' : b = i
      · simp only [hb', and_true]
        subst hb'
        simp [Ne.symm hb]
      · simp [hb']
    · simp

end LorentzGroup

/-! ## D. The Minkowski product (coordinate form of upstream `minkowskiProductMap`) -/

/-- The Minkowski product of two vectors in the `+---` convention, `p ⬝ η q`. Upstream
`Lorentz.Vector.minkowskiProductMap` is defined by tensor contraction and proved equal to this
coordinate formula (`minkowskiProductMap_toCoord`). -/
def minkowskiProduct {d : ℕ} (p q : Fin 1 ⊕ Fin d → ℝ) : ℝ :=
  p ⬝ᵥ (minkowskiMatrix *ᵥ q)

/-- Upstream: `Lorentz.Vector.minkowskiProductMap_toCoord`. -/
lemma minkowskiProduct_toCoord {d : ℕ} (p q : Fin 1 ⊕ Fin d → ℝ) :
    minkowskiProduct p q = p (Sum.inl 0) * q (Sum.inl 0) - ∑ i, p (Sum.inr i) * q (Sum.inr i) := by
  simp [minkowskiProduct, minkowskiMatrix.as_diagonal, mulVec_diagonal, dotProduct,
    Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]

end Unification.Physlib

#print axioms Unification.Physlib.minkowskiMatrix.as_diagonal
#print axioms Unification.Physlib.minkowskiMatrix.inl_inl
#print axioms Unification.Physlib.minkowskiMatrix.inr_inr
#print axioms Unification.Physlib.minkowskiMatrix.inl_inr
#print axioms Unification.Physlib.minkowskiMatrix.inr_inl
#print axioms Unification.Physlib.minkowskiMatrix.sq
#print axioms Unification.Physlib.minkowskiMatrix.eq_transpose
#print axioms Unification.Physlib.LorentzGroup.mem_iff_self_mul_dual
#print axioms Unification.Physlib.LorentzGroup.mem_iff_dual_mul_self
#print axioms Unification.Physlib.LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self
#print axioms Unification.Physlib.LorentzGroup.γ_sq
#print axioms Unification.Physlib.LorentzGroup.boost_mem
#print axioms Unification.Physlib.minkowskiProduct_toCoord
