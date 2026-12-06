/-
Copyright (c) 2026 Google LLC / The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Google DeepMind `formal-papers` (`PaperLib`): `PaperLib/LinearAlgebra/PiTensorProduct/CoordinateTriTensor.lean`.
Modifications: stripped `module`/`public` syntax and prefixed namespace under `Vendor.PaperLib`.
-/

import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Coordinate 3-Tensors, Tensor Rank, and Strassen Restriction

This module develops coordinate 3-tensors `X × Y × Z → R` over finite index types and commutative
semirings together with Strassen's restriction preorder under standard Lean axioms:

1. Coordinate bridge (`PaperLib.PiTensorProduct.triMode`, `PaperLib.PiTensorProduct.triPack`,
   `PaperLib.PiTensorProduct.triToPiFun`, `PaperLib.PiTensorProduct.triToPiFunEquiv`,
   `PaperLib.PiTensorProduct.piFunEquiv`) linking coordinate arrays `X × Y × Z → R` to
   `⨂[R] i : Fin 3, (triMode X Y Z i → R)`.
2. Algebraic 3-tensor operations: binary and indexed direct sums (`triDirectSum`,
   `triSigmaDirectSum`, `triCopySum`), zeroing-out and coordinate subtensor restriction
   (`triZeroOut`, `triRestrictSub`), cyclic rotation (`triRotate`), Kronecker product and powers
   (`triKron`, `triTensorPow`), and relabeling isomorphism (`TriIso`).
3. Coordinate tensor rank (`HasTriRankAtMost`, `triRank`), correspondence with sums of pure tensors
   in `PiTensorProduct`, subadditivity, submultiplicativity, rotation and isomorphism invariance,
   flattening lower bounds over fields, and Strassen's restriction preorder (`TriRestrictsTo`).

## Main definitions

* `PaperLib.PiTensorProduct.triMode`, `PaperLib.PiTensorProduct.triPack`,
  `PaperLib.PiTensorProduct.triToPiFun`, `PaperLib.PiTensorProduct.triToPiFunEquiv`,
  `PaperLib.PiTensorProduct.piFunEquiv`: coordinate 3-mode identification with indexed tensor
  products.
* `PaperLib.PiTensorProduct.triDirectSum`, `PaperLib.PiTensorProduct.triSigmaDirectSum`,
  `PaperLib.PiTensorProduct.triCopySum`, `PaperLib.PiTensorProduct.triZeroOut`,
  `PaperLib.PiTensorProduct.triRestrictSub`, `PaperLib.PiTensorProduct.triRotate`,
  `PaperLib.PiTensorProduct.triKron`, `PaperLib.PiTensorProduct.triTensorPow`,
  `PaperLib.PiTensorProduct.TriIso`: operations and isomorphism on coordinate 3-tensors.
* `PaperLib.PiTensorProduct.HasTriRankAtMost`, `PaperLib.PiTensorProduct.triRank`,
  `PaperLib.PiTensorProduct.TriRestrictsTo`: coordinate tensor rank and Strassen restriction
  preorder.

## Main results

* `PaperLib.PiTensorProduct.hasTriRankAtMost_iff_exists_sum_tprod`: `HasTriRankAtMost` corresponds
  across `piFunEquiv` and `triToPiFun` to sums of `r` pure tensors `PiTensorProduct.tprod`.
* `PaperLib.PiTensorProduct.triRestrictsTo_iff_exists_map`: `TriRestrictsTo` corresponds across
  `piFunEquiv` and `triToPiFun` to factorwise linear maps `PiTensorProduct.map`.
* `PaperLib.PiTensorProduct.triRank_add_le`, `PaperLib.PiTensorProduct.triRank_triDirectSum_le`,
  `PaperLib.PiTensorProduct.triRank_triSigmaDirectSum_le`,
  `PaperLib.PiTensorProduct.triRank_triCopySum_le`, `PaperLib.PiTensorProduct.triRank_triRotate`,
  `PaperLib.PiTensorProduct.triRank_triKron_le`, `PaperLib.PiTensorProduct.TriIso.triRank_eq`,
  `PaperLib.PiTensorProduct.triRank_le_of_triRestrictsTo`: algebraic and restriction properties of
  coordinate tensor rank.
* `PaperLib.PiTensorProduct.le_triRank_of_diag_submatrix`,
  `PaperLib.PiTensorProduct.hasTriRankAtMost_iff_triRestrictsTo_unit`,
  `PaperLib.PiTensorProduct.triRank_triCopySum_unit`: flattening lower bound, unit-copy
  characterization, and exact rank of unit copy sums over fields.

## References

* P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften, vol. 315, Springer, 1997, Ch. 14–15 (ISBN 978-3-540-60582-9).
* V. Strassen, *Relative bilinear complexity and matrix multiplication*, J. Reine Angew. Math.
  **375/376** (1987), 406–443 (`doi:10.1515/crll.1987.375-376.406`).
-/


namespace Vendor.PaperLib.PiTensorProduct

open scoped TensorProduct

/-! ### 3-mode coordinate bridge -/

section TriModeBridge

universe u

/-- Canonical `Fin 3`-indexed mode type family sending `0, 1, 2` to `X, Y, Z`. -/
@[expose] def triMode (X Y Z : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y
  | ⟨2, _⟩ => Z

@[simp] theorem triMode_zero (X Y Z : Type u) : triMode X Y Z 0 = X := rfl

@[simp] theorem triMode_one (X Y Z : Type u) : triMode X Y Z 1 = Y := rfl

@[simp] theorem triMode_two (X Y Z : Type u) : triMode X Y Z 2 = Z := rfl

/-- Finiteness of each mode in `PaperLib.PiTensorProduct.triMode X Y Z` when `X, Y, Z` are
finite. -/
instance instFiniteTriMode {X Y Z : Type u} [Finite X] [Finite Y] [Finite Z] (i : Fin 3) :
    Finite (triMode X Y Z i) :=
  match i with
  | ⟨0, _⟩ => ‹Finite X›
  | ⟨1, _⟩ => ‹Finite Y›
  | ⟨2, _⟩ => ‹Finite Z›

/-- `Fintype` instance on each mode of `PaperLib.PiTensorProduct.triMode X Y Z`. -/
instance instFintypeTriMode {X Y Z : Type u} [Fintype X] [Fintype Y] [Fintype Z] (i : Fin 3) :
    Fintype (triMode X Y Z i) :=
  match i with
  | ⟨0, _⟩ => ‹Fintype X›
  | ⟨1, _⟩ => ‹Fintype Y›
  | ⟨2, _⟩ => ‹Fintype Z›

/-- Packs a triple `(x, y, z) : X × Y × Z` as a dependent tuple `∀ i : Fin 3, triMode X Y Z i`. -/
@[expose] def triPack {X Y Z : Type u} (x : X) (y : Y) (z : Z) :
    ∀ i : Fin 3, triMode X Y Z i
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

@[simp] theorem triPack_zero {X Y Z : Type u} (x : X) (y : Y) (z : Z) :
    triPack x y z 0 = x := rfl

@[simp] theorem triPack_one {X Y Z : Type u} (x : X) (y : Y) (z : Z) :
    triPack x y z 1 = y := rfl

@[simp] theorem triPack_two {X Y Z : Type u} (x : X) (y : Y) (z : Z) :
    triPack x y z 2 = z := rfl

private lemma triPack_eta {X Y Z : Type u} (p : ∀ i : Fin 3, triMode X Y Z i) :
    triPack (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

/-- Conversion from coordinate 3-tensors `X × Y × Z → R` to `Fin 3`-indexed coordinate
tensors `(∀ i : Fin 3, triMode X Y Z i) → R`. -/
def triToPiFun {R : Type*} {X Y Z : Type u} (T : X × Y × Z → R) :
    (∀ i : Fin 3, triMode X Y Z i) → R :=
  fun p ↦ T (p 0, p 1, p 2)

@[simp, grind =]
theorem triToPiFun_apply {R : Type*} {X Y Z : Type u} (T : X × Y × Z → R)
    (p : ∀ i : Fin 3, triMode X Y Z i) :
    triToPiFun T p = T (p 0, p 1, p 2) := by rfl

/-- Canonical `R`-linear equivalence between `X × Y × Z → R` and
`(∀ i : Fin 3, triMode X Y Z i) → R`. -/
def triToPiFunEquiv (R : Type*) [Semiring R] (X Y Z : Type u) :
    (X × Y × Z → R) ≃ₗ[R] ((∀ i : Fin 3, triMode X Y Z i) → R) where
  toFun := triToPiFun
  invFun g xyz := g (triPack xyz.1 xyz.2.1 xyz.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun ⟨_, _, _⟩ ↦ rfl
  right_inv g := funext fun p ↦ congrArg g (triPack_eta p)

@[simp]
theorem triToPiFunEquiv_apply (R : Type*) [Semiring R] (X Y Z : Type u) (T : X × Y × Z → R)
    (p : ∀ i : Fin 3, triMode X Y Z i) :
    triToPiFunEquiv R X Y Z T p = T (p 0, p 1, p 2) := by rfl

@[simp]
theorem triToPiFunEquiv_symm_apply (R : Type*) [Semiring R] (X Y Z : Type u)
    (g : (∀ i : Fin 3, triMode X Y Z i) → R) (x : X) (y : Y) (z : Z) :
    (triToPiFunEquiv R X Y Z).symm g (x, y, z) = g (triPack x y z) := by rfl

/-- Canonical `R`-linear equivalence between `⨂[R] i, (M i → R)` and `((∀ i, M i) → R)` for a
finite family of finite coordinate types `M`. -/
noncomputable def piFunEquiv (R : Type*) [CommSemiring R] {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, Finite (M i)] :
    (⨂[R] i, (M i → R)) ≃ₗ[R] ((∀ i, M i) → R) :=
  (_root_.Basis.piTensorProduct fun i ↦ Pi.basisFun R (M i)).equivFun

/-- Evaluating `piFunEquiv` on a pure tensor multiplies the factor evaluations pointwise. -/
@[simp]
theorem piFunEquiv_tprod_apply (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, Finite (M i)] (f : ∀ i, M i → R) (p : ∀ i, M i) :
    piFunEquiv R M (_root_.PiTensorProduct.tprod R f) p = ∏ i, f i (p i) := by
  simp [piFunEquiv, Module.Basis.equivFun_apply]

/-- Expanding `(piFunEquiv R M).symm g` in standard basis pure tensors. -/
theorem piFunEquiv_symm_apply (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] (g : (∀ i, M i) → R) :
    (piFunEquiv R M).symm g =
      ∑ p : ∀ i, M i,
        g p • _root_.PiTensorProduct.tprod R (fun i ↦ Pi.single (M :=
          fun _ ↦ R) (p i) (1 : R)) := by
  rw [piFunEquiv, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [_root_.Basis.piTensorProduct_apply, Pi.basisFun_apply]

end TriModeBridge

/-! ### Operations and isomorphism on coordinate 3-tensors -/

section TriOperations

/-- Direct sum `T₁ ⊕ T₂` of two coordinate 3-tensors on disjoint union variable sets. -/
def triDirectSum {R : Type*} [Zero R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    (X₁ ⊕ X₂) × (Y₁ ⊕ Y₂) × (Z₁ ⊕ Z₂) → R
  | (Sum.inl x, Sum.inl y, Sum.inl z) => T₁ (x, y, z)
  | (Sum.inr x, Sum.inr y, Sum.inr z) => T₂ (x, y, z)
  | _ => 0

@[simp]
theorem triDirectSum_inl {R : Type*} [Zero R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (x : X₁) (y : Y₁) (z : Z₁) :
    triDirectSum T₁ T₂ (Sum.inl x, Sum.inl y, Sum.inl z) = T₁ (x, y, z) := by rfl

@[simp]
theorem triDirectSum_inr {R : Type*} [Zero R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (x : X₂) (y : Y₂) (z : Z₂) :
    triDirectSum T₁ T₂ (Sum.inr x, Sum.inr y, Sum.inr z) = T₂ (x, y, z) := by rfl

/-- Mixed-summand entries of `triDirectSum` vanish. -/
theorem triDirectSum_of_not_same {R : Type*} [Zero R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R)
    (x : X₁ ⊕ X₂) (y : Y₁ ⊕ Y₂) (z : Z₁ ⊕ Z₂)
    (h : ¬ ((x.isLeft ∧ y.isLeft ∧ z.isLeft) ∨ (x.isRight ∧ y.isRight ∧ z.isRight))) :
    triDirectSum T₁ T₂ (x, y, z) = 0 := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp_all [triDirectSum]

/-- Indexed direct sum `⨁ i : ι, T i` on sigma types `(Σ i, X i) × (Σ i, Y i) × (Σ i, Z i)`. -/
def triSigmaDirectSum {R ι : Type*} [Zero R] [DecidableEq ι]
    {X Y Z : ι → Type*} (T : ∀ i, X i × Y i × Z i → R) :
    (Σ i, X i) × (Σ i, Y i) × (Σ i, Z i) → R
  | (⟨i, x⟩, ⟨j, y⟩, ⟨k, z⟩) =>
    if h : i = j ∧ i = k then T i (x, h.1 ▸ y, h.2 ▸ z) else 0

@[simp]
theorem triSigmaDirectSum_same {R ι : Type*} [Zero R] [DecidableEq ι]
    {X Y Z : ι → Type*} (T : ∀ i, X i × Y i × Z i → R)
    (i : ι) (x : X i) (y : Y i) (z : Z i) :
    triSigmaDirectSum T (⟨i, x⟩, ⟨i, y⟩, ⟨i, z⟩) = T i (x, y, z) := by
  simp [triSigmaDirectSum]

/-- Off-diagonal entries of `triSigmaDirectSum` vanish. -/
theorem triSigmaDirectSum_of_ne {R ι : Type*} [Zero R] [DecidableEq ι]
    {X Y Z : ι → Type*} (T : ∀ i, X i × Y i × Z i → R)
    {i j k : ι} (x : X i) (y : Y j) (z : Z k) (h : ¬ (i = j ∧ i = k)) :
    triSigmaDirectSum T (⟨i, x⟩, ⟨j, y⟩, ⟨k, z⟩) = 0 := by
  exact dite_eq_right h

/-- Uniform `M`-fold direct sum `M ⊙ T` on `(Fin M × X) × (Fin M × Y) × (Fin M × Z)`. -/
def triCopySum {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R) (M : ℕ) :
    (Fin M × X) × (Fin M × Y) × (Fin M × Z) → R
  | ((a, x), (b, y), (c, z)) => if a = b ∧ b = c then T (x, y, z) else 0

@[simp]
theorem triCopySum_apply {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R) (M : ℕ)
    (a b c : Fin M) (x : X) (y : Y) (z : Z) :
    triCopySum T M ((a, x), (b, y), (c, z)) = if a = b ∧ b = c then T (x, y, z) else 0 := by rfl

/-- Zeroing out all variables of `T` outside `SX ⊆ X`, `SY ⊆ Y`, `SZ ⊆ Z`. -/
noncomputable def triZeroOut {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R)
    (SX : Set X) (SY : Set Y) (SZ : Set Z) : X × Y × Z → R :=
  fun p ↦ by
    classical
    exact if p.1 ∈ SX ∧ p.2.1 ∈ SY ∧ p.2.2 ∈ SZ then T p else 0

/-- Evaluation of `triZeroOut` inside `SX × SY × SZ`. -/
theorem triZeroOut_apply_of_mem {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R)
    {SX : Set X} {SY : Set Y} {SZ : Set Z} {x : X} {y : Y} {z : Z}
    (hx : x ∈ SX) (hy : y ∈ SY) (hz : z ∈ SZ) :
    triZeroOut T SX SY SZ (x, y, z) = T (x, y, z) := by
  classical simp [triZeroOut, hx, hy, hz]

/-- Evaluation of `triZeroOut` outside `SX × SY × SZ`. -/
theorem triZeroOut_apply_of_not_mem {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R)
    {SX : Set X} {SY : Set Y} {SZ : Set Z} {x : X} {y : Y} {z : Z}
    (h : ¬ (x ∈ SX ∧ y ∈ SY ∧ z ∈ SZ)) :
    triZeroOut T SX SY SZ (x, y, z) = 0 := by
  classical simp [triZeroOut, h]

/-- Coordinate subtensor restriction `T|_{SX, SY, SZ}` on the subtype domains. -/
def triRestrictSub {R X Y Z : Type*} (T : X × Y × Z → R)
    (SX : Set X) (SY : Set Y) (SZ : Set Z) :
    {x : X // x ∈ SX} × {y : Y // y ∈ SY} × {z : Z // z ∈ SZ} → R :=
  fun p ↦ T (p.1.1, p.2.1.1, p.2.2.1)

@[simp]
theorem triRestrictSub_apply {R X Y Z : Type*} (T : X × Y × Z → R)
    (SX : Set X) (SY : Set Y) (SZ : Set Z)
    (x : {x : X // x ∈ SX}) (y : {y : Y // y ∈ SY}) (z : {z : Z // z ∈ SZ}) :
    triRestrictSub T SX SY SZ (x, y, z) = T (x.1, y.1, z.1) := by rfl

/-- Cyclic rotation `T^r` sending `(y, z, x)` to `T (x, y, z)`. -/
def triRotate {R X Y Z : Type*} (T : X × Y × Z → R) : Y × Z × X → R :=
  fun p ↦ T (p.2.2, p.1, p.2.1)

@[simp]
theorem triRotate_apply {R X Y Z : Type*} (T : X × Y × Z → R) (y : Y) (z : Z) (x : X) :
    triRotate T (y, z, x) = T (x, y, z) := by rfl

@[simp]
theorem triRotate_triRotate_triRotate {R X Y Z : Type*} (T : X × Y × Z → R) :
    triRotate (triRotate (triRotate T)) = T := by rfl

/-- Kronecker product `T₁ ⊗ T₂` of two coordinate 3-tensors. -/
def triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Mul R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    (X₁ × X₂) × (Y₁ × Y₂) × (Z₁ × Z₂) → R :=
  fun p ↦ T₁ (p.1.1, p.2.1.1, p.2.2.1) * T₂ (p.1.2, p.2.1.2, p.2.2.2)

@[simp]
theorem triKron_apply {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Mul R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) (z₁ : Z₁) (z₂ : Z₂) :
    triKron T₁ T₂ ((x₁, x₂), (y₁, y₂), (z₁, z₂)) = T₁ (x₁, y₁, z₁) * T₂ (x₂, y₂, z₂) := by rfl

/-- The `n`-th Kronecker power `T^{\otimes n}` over `(Fin n → X) × (Fin n → Y) × (Fin n → Z)`. -/
def triTensorPow {R X Y Z : Type*} [CommMonoid R] (T : X × Y × Z → R) (n : ℕ) :
    (Fin n → X) × (Fin n → Y) × (Fin n → Z) → R :=
  fun p ↦ ∏ l : Fin n, T (p.1 l, p.2.1 l, p.2.2 l)

@[simp]
theorem triTensorPow_apply {R X Y Z : Type*} [CommMonoid R] (T : X × Y × Z → R) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :
    triTensorPow T n (x, y, z) = ∏ l : Fin n, T (x l, y l, z l) := by rfl

/-- Evaluation of `triTensorPow` at exponent `0`. -/
theorem triTensorPow_zero_apply {R X Y Z : Type*} [CommMonoid R] (T : X × Y × Z → R)
    (x : Fin 0 → X) (y : Fin 0 → Y) (z : Fin 0 → Z) :
    triTensorPow T 0 (x, y, z) = 1 := by simp

/-- Isomorphism `T₁ ≡ T₂` via mode-by-mode variable bijections. -/
def TriIso {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) : Prop :=
  ∃ (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eZ : Z₁ ≃ Z₂),
    ∀ x y z, T₁ (x, y, z) = T₂ (eX x, eY y, eZ z)

/-- Logical characterization of `PaperLib.PiTensorProduct.TriIso`. -/
theorem triIso_iff {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} :
    TriIso T₁ T₂ ↔ ∃ (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂) (eZ : Z₁ ≃ Z₂),
      ∀ x y z, T₁ (x, y, z) = T₂ (eX x, eY y, eZ z) := by rfl

/-- Reflexivity of `PaperLib.PiTensorProduct.TriIso`. -/
theorem TriIso.refl {R X Y Z : Type*} (T : X × Y × Z → R) : TriIso T T :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ ↦ rfl⟩

/-- Symmetry of `PaperLib.PiTensorProduct.TriIso`. -/
theorem TriIso.symm {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) :
    TriIso T₂ T₁ := by
  rcases h with ⟨eX, eY, eZ, heq⟩
  refine ⟨eX.symm, eY.symm, eZ.symm, fun x y z ↦ ?_⟩
  simpa using (heq (eX.symm x) (eY.symm y) (eZ.symm z)).symm

/-- Transitivity of `PaperLib.PiTensorProduct.TriIso`. -/
theorem TriIso.trans {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : Type*}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} {T₃ : X₃ × Y₃ × Z₃ → R}
    (h₁₂ : TriIso T₁ T₂) (h₂₃ : TriIso T₂ T₃) : TriIso T₁ T₃ := by
  rcases h₁₂ with ⟨eX₁, eY₁, eZ₁, h₁⟩
  rcases h₂₃ with ⟨eX₂, eY₂, eZ₂, h₂⟩
  exact ⟨eX₁.trans eX₂, eY₁.trans eY₂, eZ₁.trans eZ₂,
    fun x y z ↦ (h₁ x y z).trans (h₂ _ _ _)⟩

/-- `TriIso` respects cyclic rotation `triRotate`. -/
theorem TriIso.triRotate {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) :
    TriIso (triRotate T₁) (triRotate T₂) := by
  rcases h with ⟨eX, eY, eZ, heq⟩
  exact ⟨eY, eZ, eX, fun y z x ↦ heq x y z⟩

/-- `TriIso` respects Kronecker products `triKron`. -/
theorem TriIso.triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ : Type*} [Mul R]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R}
    {T₃ : X₃ × Y₃ × Z₃ → R} {T₄ : X₄ × Y₄ × Z₄ → R}
    (h₁₃ : TriIso T₁ T₃) (h₂₄ : TriIso T₂ T₄) :
    TriIso (triKron T₁ T₂) (triKron T₃ T₄) := by
  rcases h₁₃ with ⟨eX₁, eY₁, eZ₁, h₁⟩
  rcases h₂₄ with ⟨eX₂, eY₂, eZ₂, h₂⟩
  refine ⟨eX₁.prodCongr eX₂, eY₁.prodCongr eY₂, eZ₁.prodCongr eZ₂,
    fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ ↦ ?_⟩
  simp only [triKron_apply, Equiv.prodCongr_apply, Prod.map_apply, h₁ x₁ y₁ z₁, h₂ x₂ y₂ z₂]

/-- `TriIso` respects Kronecker powers `triTensorPow`. -/
theorem TriIso.triTensorPow {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [CommMonoid R]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R}
    (h : TriIso T₁ T₂) (n : ℕ) :
    TriIso (triTensorPow T₁ n) (triTensorPow T₂ n) := by
  rcases h with ⟨eX, eY, eZ, heq⟩
  refine ⟨Equiv.piCongrRight fun _ ↦ eX, Equiv.piCongrRight fun _ ↦ eY,
    Equiv.piCongrRight fun _ ↦ eZ, fun x y z ↦ ?_⟩
  simp only [triTensorPow_apply, Equiv.piCongrRight_apply]
  exact Finset.prod_congr rfl fun l _ ↦ heq (x l) (y l) (z l)

/-- `T^{\otimes 1} ≡ T`. -/
theorem triIso_triTensorPow_one {R X Y Z : Type*} [CommMonoid R] (T : X × Y × Z → R) :
    TriIso (triTensorPow T 1) T :=
  ⟨Equiv.funUnique (Fin 1) X, Equiv.funUnique (Fin 1) Y, Equiv.funUnique (Fin 1) Z,
    fun x y z ↦ by simp⟩

private def powAddEquiv (U : Type*) (m n : ℕ) :
    (Fin (m + n) → U) ≃ (Fin m → U) × (Fin n → U) where
  toFun f := (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j))
  invFun p := Fin.addCases p.1 p.2
  left_inv f := funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

/-- `T^{\otimes (m + n)} ≡ T^{\otimes m} ⊗ T^{\otimes n}`. -/
theorem triIso_triTensorPow_add {R X Y Z : Type*} [CommMonoid R]
    (T : X × Y × Z → R) (m n : ℕ) :
    TriIso (triTensorPow T (m + n)) (triKron (triTensorPow T m) (triTensorPow T n)) := by
  refine ⟨powAddEquiv X m n, powAddEquiv Y m n, powAddEquiv Z m n, fun x y z ↦ ?_⟩
  simp only [triTensorPow_apply, triKron_apply, powAddEquiv, Equiv.coe_fn_mk]
  exact Fin.prod_univ_add (fun k ↦ T (x k, y k, z k))

private def powMulEquiv (U : Type*) (m n : ℕ) :
    (Fin (m * n) → U) ≃ (Fin n → Fin m → U) :=
  (Equiv.piCongrLeft' (fun _ ↦ U)
    (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin m) (Fin n)))).trans
    (Equiv.curry (Fin n) (Fin m) U)

/-- `T^{\otimes (m * n)} ≡ (T^{\otimes m})^{\otimes n}`. -/
theorem triIso_triTensorPow_mul {R X Y Z : Type*} [CommMonoid R]
    (T : X × Y × Z → R) (m n : ℕ) :
    TriIso (triTensorPow T (m * n)) (triTensorPow (triTensorPow T m) n) := by
  refine ⟨powMulEquiv X m n, powMulEquiv Y m n, powMulEquiv Z m n, fun x y z ↦ ?_⟩
  let eFin : Fin (m * n) ≃ Fin n × Fin m :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin m) (Fin n))
  simp only [triTensorPow_apply, powMulEquiv, Equiv.trans_apply, Equiv.curry_apply]
  rw [← Fintype.prod_prod_type', ← eFin.symm.prod_comp]
  exact Finset.prod_congr rfl fun k _ ↦ by simp [eFin]

/-- `(T₁ ⊗ T₂)^{\otimes n} ≡ T₁^{\otimes n} ⊗ T₂^{\otimes n}`. -/
theorem triIso_triTensorPow_triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [CommMonoid R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (n : ℕ) :
    TriIso (triTensorPow (triKron T₁ T₂) n)
      (triKron (triTensorPow T₁ n) (triTensorPow T₂ n)) :=
  ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ X₁) (fun _ ↦ X₂),
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Y₁) (fun _ ↦ Y₂),
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Z₁) (fun _ ↦ Z₂),
    fun x y z ↦ by
      simp only [triTensorPow_apply, Equiv.arrowProdEquivProdArrow_apply, triKron_apply,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rcases x l with ⟨_, _⟩; rcases y l with ⟨_, _⟩; rcases z l with ⟨_, _⟩; simp⟩

/-- `(T^r)^{\otimes n} ≡ (T^{\otimes n})^r`. -/
theorem triIso_triTensorPow_triRotate {R X Y Z : Type*} [CommMonoid R]
    (T : X × Y × Z → R) (n : ℕ) :
    TriIso (triTensorPow (triRotate T) n) (triRotate (triTensorPow T n)) :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ ↦ rfl⟩

/-- `(T₁ ⊗ T₂)^r ≡ T₁^r ⊗ T₂^r`. -/
theorem triIso_triKron_triRotate {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Mul R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    TriIso (triRotate (triKron T₁ T₂)) (triKron (triRotate T₁) (triRotate T₂)) :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ _ _ ↦ rfl⟩

/-- `1 ⊙ T ≡ T`. -/
theorem triIso_triCopySum_one {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R) :
    TriIso (triCopySum T 1) T :=
  ⟨Equiv.uniqueProd X (Fin 1), Equiv.uniqueProd Y (Fin 1), Equiv.uniqueProd Z (Fin 1),
    fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ by simp [Subsingleton.elim a b, Subsingleton.elim b c]⟩

private def copyKronLeftEquiv (U₁ U₂ : Type*) (M : ℕ) :
    (Fin M × U₁) × U₂ ≃ Fin M × (U₁ × U₂) :=
  Equiv.prodAssoc (Fin M) U₁ U₂

private def copyKronRightEquiv (U₁ U₂ : Type*) (M : ℕ) :
    U₁ × (Fin M × U₂) ≃ Fin M × (U₁ × U₂) :=
  (Equiv.prodComm U₁ (Fin M × U₂)).trans
    ((Equiv.prodAssoc (Fin M) U₂ U₁).trans
      (Equiv.prodCongr (Equiv.refl (Fin M)) (Equiv.prodComm U₂ U₁)))

private def copyKronBothEquiv (U₁ U₂ : Type*) (M₁ M₂ : ℕ) :
    (Fin M₁ × U₁) × (Fin M₂ × U₂) ≃ Fin (M₁ * M₂) × (U₁ × U₂) :=
  (Equiv.prodProdProdComm (Fin M₁) U₁ (Fin M₂) U₂).trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (U₁ × U₂)))

/-- `(M ⊙ T₁) ⊗ T₂ ≡ M ⊙ (T₁ ⊗ T₂)`. -/
theorem triIso_triCopySum_triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Semiring R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (M : ℕ) :
    TriIso (triKron (triCopySum T₁ M) T₂) (triCopySum (triKron T₁ T₂) M) :=
  ⟨copyKronLeftEquiv X₁ X₂ M, copyKronLeftEquiv Y₁ Y₂ M, copyKronLeftEquiv Z₁ Z₂ M,
    fun ⟨⟨a, x₁⟩, x₂⟩ ⟨⟨b, y₁⟩, y₂⟩ ⟨⟨c, z₁⟩, z₂⟩ ↦ by
      simp only [triKron_apply, triCopySum_apply, copyKronLeftEquiv, Equiv.prodAssoc_apply]
      split_ifs <;> simp⟩

/-- `T₁ ⊗ (M ⊙ T₂) ≡ M ⊙ (T₁ ⊗ T₂)`. -/
theorem triIso_triKron_triCopySum {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Semiring R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (M : ℕ) :
    TriIso (triKron T₁ (triCopySum T₂ M)) (triCopySum (triKron T₁ T₂) M) :=
  ⟨copyKronRightEquiv X₁ X₂ M, copyKronRightEquiv Y₁ Y₂ M, copyKronRightEquiv Z₁ Z₂ M,
    fun ⟨x₁, a, x₂⟩ ⟨y₁, b, y₂⟩ ⟨z₁, c, z₂⟩ ↦ by
      simp only [triKron_apply, triCopySum_apply, copyKronRightEquiv, Equiv.trans_apply,
        Equiv.prodComm_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, Prod.swap_prod_mk]
      split_ifs <;> simp⟩

/-- `(M₁ ⊙ T₁) ⊗ (M₂ ⊙ T₂) ≡ (M₁ * M₂) ⊙ (T₁ ⊗ T₂)`. -/
theorem triIso_triCopySum_triCopySum_triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} [Semiring R]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) (M₁ M₂ : ℕ) :
    TriIso (triKron (triCopySum T₁ M₁) (triCopySum T₂ M₂))
      (triCopySum (triKron T₁ T₂) (M₁ * M₂)) :=
  ⟨copyKronBothEquiv X₁ X₂ M₁ M₂, copyKronBothEquiv Y₁ Y₂ M₁ M₂, copyKronBothEquiv Z₁ Z₂ M₁ M₂,
    fun ⟨⟨a₁, x₁⟩, ⟨a₂, x₂⟩⟩ ⟨⟨b₁, y₁⟩, ⟨b₂, y₂⟩⟩ ⟨⟨c₁, z₁⟩, ⟨c₂, z₂⟩⟩ ↦ by
      simp only [triKron_apply, triCopySum_apply, copyKronBothEquiv, Equiv.trans_apply,
        Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
      by_cases h₁ : a₁ = b₁ ∧ b₁ = c₁
      · by_cases h₂ : a₂ = b₂ ∧ b₂ = c₂
        · simp [h₁, h₂]
        · simp only [h₁, h₂, and_self, ↓reduceIte, mul_zero]
          refine (ite_eq_right_iff.mpr fun h₃ ↦ ?_).symm
          have h1 := Prod.mk.inj (finProdFinEquiv.injective h₃.1)
          have h2 := Prod.mk.inj (finProdFinEquiv.injective h₃.2)
          exact False.elim (h₂ ⟨h1.2, h2.2⟩)
      · simp only [h₁, ↓reduceIte, zero_mul]
        refine (ite_eq_right_iff.mpr fun h₃ ↦ ?_).symm
        have h1 := Prod.mk.inj (finProdFinEquiv.injective h₃.1)
        have h2 := Prod.mk.inj (finProdFinEquiv.injective h₃.2)
        exact False.elim (h₁ ⟨h1.1, h2.1⟩)⟩

private noncomputable def copyPowIdx (M n : ℕ) : (Fin n → Fin M) ≃ Fin (M ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])

private noncomputable def copyPowEquiv (U : Type*) (M n : ℕ) :
    (Fin n → Fin M × U) ≃ Fin (M ^ n) × (Fin n → U) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Fin M) (fun _ ↦ U)).trans
    (Equiv.prodCongr (copyPowIdx M n) (Equiv.refl (Fin n → U)))

/-- `(M ⊙ T)^{\otimes n} ≡ M^n ⊙ T^{\otimes n}`. -/
theorem triIso_triCopySum_triTensorPow {R X Y Z : Type*} [CommSemiring R]
    (T : X × Y × Z → R) (M n : ℕ) :
    TriIso (triTensorPow (triCopySum T M) n) (triCopySum (triTensorPow T n) (M ^ n)) := by
  classical
  refine ⟨copyPowEquiv X M n, copyPowEquiv Y M n, copyPowEquiv Z M n, fun x y z ↦ ?_⟩
  simp only [triTensorPow_apply, copyPowEquiv, Equiv.trans_apply,
    Equiv.arrowProdEquivProdArrow_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [triCopySum_apply]
  by_cases hall : ∀ l : Fin n, (x l).1 = (y l).1 ∧ (y l).1 = (z l).1
  · have hxy : copyPowIdx M n (fun l ↦ (x l).1) = copyPowIdx M n (fun l ↦ (y l).1) :=
      congrArg (copyPowIdx M n) (funext fun l ↦ (hall l).1)
    have hyz : copyPowIdx M n (fun l ↦ (y l).1) = copyPowIdx M n (fun l ↦ (z l).1) :=
      congrArg (copyPowIdx M n) (funext fun l ↦ (hall l).2)
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hxy, hyz⟩ hnot, triTensorPow_apply]
    exact Finset.prod_congr rfl fun l _ ↦ by
      rw [show (x l, y l, z l) = (((x l).1, (x l).2), ((y l).1, (y l).2), ((z l).1, (z l).2))
        from rfl, triCopySum_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd (hall l) hnot]
  · have hnot : ¬ (copyPowIdx M n (fun l ↦ (x l).1) = copyPowIdx M n (fun l ↦ (y l).1) ∧
        copyPowIdx M n (fun l ↦ (y l).1) = copyPowIdx M n (fun l ↦ (z l).1)) := by
      rintro ⟨hxy, hyz⟩
      exact hall fun l ↦ ⟨congrFun ((copyPowIdx M n).injective hxy) l,
        congrFun ((copyPowIdx M n).injective hyz) l⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    push Not at hall
    obtain ⟨l₀, hl₀⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
    rw [show (x l₀, y l₀, z l₀) = (((x l₀).1, (x l₀).2), ((y l₀).1, (y l₀).2),
      ((z l₀).1, (z l₀).2)) from rfl, triCopySum_apply]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hl₀ h.1 h.2)

/-- `(M ⊙ T)^r ≡ M ⊙ T^r`. -/
theorem triIso_triCopySum_triRotate {R X Y Z : Type*} [Zero R] (T : X × Y × Z → R) (M : ℕ) :
    TriIso (triRotate (triCopySum T M)) (triCopySum (triRotate T) M) :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun ⟨b, y⟩ ⟨c, z⟩ ⟨a, x⟩ ↦ by
    simp only [triRotate_apply, triCopySum_apply, Equiv.refl_apply]
    split_ifs with h₁ h₂ h₃ <;> try rfl
    · exact absurd ⟨h₁.2, (h₁.1.trans h₁.2).symm⟩ h₂
    · exact absurd ⟨(h₃.1.trans h₃.2).symm, h₃.1⟩ h₁⟩

end TriOperations

/-! ### Coordinate tensor rank and restriction preorder -/

section TriRankAndRestriction

universe u

/-- Predicate asserting that `T` can be written as a sum of `r` rank-1 coordinate 3-tensors. -/
def HasTriRankAtMost (R : Type*) [Semiring R] {X Y Z : Type*} (r : ℕ)
    (T : X × Y × Z → R) : Prop :=
  ∃ (u : Fin r → X → R) (v : Fin r → Y → R) (w : Fin r → Z → R),
    ∀ x y z, T (x, y, z) = ∑ a : Fin r, u a x * v a y * w a z

/-- Logical characterization of `PaperLib.PiTensorProduct.HasTriRankAtMost`. -/
theorem hasTriRankAtMost_iff (R : Type*) [Semiring R] {X Y Z : Type*} {r : ℕ}
    {T : X × Y × Z → R} :
    HasTriRankAtMost R r T ↔
      ∃ (u : Fin r → X → R) (v : Fin r → Y → R) (w : Fin r → Z → R),
        ∀ x y z, T (x, y, z) = ∑ a : Fin r, u a x * v a y * w a z := by rfl

/-- Minimum number of rank-1 coordinate 3-tensors summing to `T`. -/
noncomputable def triRank (R : Type*) [Semiring R] {X Y Z : Type*}
    (T : X × Y × Z → R) : ℕ :=
  sInf {r : ℕ | HasTriRankAtMost R r T}

@[simp]
theorem hasTriRankAtMost_zero_iff (R : Type*) [Semiring R] {X Y Z : Type*}
    {T : X × Y × Z → R} :
    HasTriRankAtMost R 0 T ↔ T = 0 := by
  constructor
  · rintro ⟨_, _, _, h⟩; ext ⟨x, y, z⟩; simpa using h x y z
  · rintro rfl; exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ _ ↦ by simp⟩

/-- Monotonicity of `HasTriRankAtMost` in the rank bound `r`. -/
theorem HasTriRankAtMost.mono {R : Type*} [Semiring R] {X Y Z : Type*}
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : X × Y × Z → R} (hT : HasTriRankAtMost R r₁ T) :
    HasTriRankAtMost R r₂ T := by
  rcases hT with ⟨u, v, w, h⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  refine ⟨fun a x ↦ if ha : a.1 < r₁ then u ⟨a.1, ha⟩ x else 0,
    fun a y ↦ if ha : a.1 < r₁ then v ⟨a.1, ha⟩ y else 0,
    fun a z ↦ if ha : a.1 < r₁ then w ⟨a.1, ha⟩ z else 0, fun x y z ↦ ?_⟩
  rw [h x y z, Fin.sum_univ_add]
  have h1 : (∑ a : Fin r₁,
      (if ha : (Fin.castAdd k a).1 < r₁ then u ⟨(Fin.castAdd k a).1, ha⟩ x else 0) *
      (if ha : (Fin.castAdd k a).1 < r₁ then v ⟨(Fin.castAdd k a).1, ha⟩ y else 0) *
      (if ha : (Fin.castAdd k a).1 < r₁ then w ⟨(Fin.castAdd k a).1, ha⟩ z else 0)) =
      ∑ a : Fin r₁, u a x * v a y * w a z :=
    Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
  have h2 : (∑ b : Fin k,
      (if ha : (Fin.natAdd r₁ b).1 < r₁ then u ⟨(Fin.natAdd r₁ b).1, ha⟩ x else 0) *
      (if ha : (Fin.natAdd r₁ b).1 < r₁ then v ⟨(Fin.natAdd r₁ b).1, ha⟩ y else 0) *
      (if ha : (Fin.natAdd r₁ b).1 < r₁ then w ⟨(Fin.natAdd r₁ b).1, ha⟩ z else 0)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by simp [Fin.natAdd]
  rw [h1, h2, add_zero]

/-- Every coordinate 3-tensor over finite domains has finite rank. -/
theorem exists_hasTriRankAtMost (R : Type*) [Semiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    ∃ r : ℕ, HasTriRankAtMost R r T := by
  classical
  cases nonempty_fintype X; cases nonempty_fintype Y; cases nonempty_fintype Z
  let e : X × Y × Z ≃ Fin (Fintype.card (X × Y × Z)) := Fintype.equivFin (X × Y × Z)
  refine ⟨Fintype.card (X × Y × Z),
    fun a x ↦ if (e.symm a).1 = x then T (e.symm a) else 0,
    fun a y ↦ if (e.symm a).2.1 = y then 1 else 0,
    fun a z ↦ if (e.symm a).2.2 = z then 1 else 0, fun x y z ↦ ?_⟩
  dsimp only
  have hsum : (∑ a : Fin (Fintype.card (X × Y × Z)),
      (if (e.symm a).1 = x then T (e.symm a) else 0) *
      (if (e.symm a).2.1 = y then 1 else 0) *
      (if (e.symm a).2.2 = z then 1 else 0)) =
      ∑ p : X × Y × Z, (if p.1 = x then T p else 0) *
        (if p.2.1 = y then 1 else 0) * (if p.2.2 = z then 1 else 0) :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  rw [hsum, Finset.sum_eq_single (x, y, z)]
  · simp
  · intro p _ hp
    by_cases hx : p.1 = x <;> by_cases hy : p.2.1 = y <;> by_cases hz : p.2.2 = z
    · exact absurd (Prod.ext hx (Prod.ext hy hz)) hp
    all_goals simp [hx, hy, hz]
  · intro h; exact absurd (Finset.mem_univ (x, y, z)) h

/-- `triRank R T ≤ r ↔ HasTriRankAtMost R r T` on finite domains. -/
theorem triRank_le_iff (R : Type*) [Semiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : X × Y × Z → R} {r : ℕ} :
    triRank R T ≤ r ↔ HasTriRankAtMost R r T :=
  ⟨fun h ↦ HasTriRankAtMost.mono h
      (Nat.sInf_mem (s := {k : ℕ | HasTriRankAtMost R k T}) (exists_hasTriRankAtMost R T)),
    fun h ↦ Nat.sInf_le h⟩

/-- Realizability of `triRank R T` as a rank decomposition on finite domains. -/
theorem hasTriRankAtMost_triRank (R : Type*) [Semiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    HasTriRankAtMost R (triRank R T) T :=
  (triRank_le_iff R).mp le_rfl

@[simp]
theorem triRank_zero (R : Type*) [Semiring R] {X Y Z : Type*} :
    triRank R (0 : X × Y × Z → R) = 0 :=
  Nat.le_zero.mp (Nat.sInf_le ((hasTriRankAtMost_zero_iff R).mpr rfl))

@[simp]
theorem triRank_eq_zero_iff (R : Type*) [Semiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : X × Y × Z → R} :
    triRank R T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, triRank_le_iff, hasTriRankAtMost_zero_iff]

/-- Equivalence between `HasTriRankAtMost R r T` and decomposing the corresponding element of
`⨂[R] i : Fin 3, (triMode X Y Z i → R)` into a sum of `r` pure tensors `PiTensorProduct.tprod`. -/
theorem hasTriRankAtMost_iff_exists_sum_tprod (R : Type*) [CommSemiring R]
    {X Y Z : Type u} [Finite X] [Finite Y] [Finite Z] (r : ℕ) (T : X × Y × Z → R) :
    HasTriRankAtMost R r T ↔
      ∃ f : Fin r → ∀ i : Fin 3, triMode X Y Z i → R,
        (piFunEquiv R (triMode X Y Z)).symm (triToPiFun T) =
          ∑ a : Fin r, _root_.PiTensorProduct.tprod R (f a) := by
  constructor
  · rintro ⟨u, v, w, h⟩
    refine ⟨fun a i ↦ match i with | ⟨0, _⟩ => u a | ⟨1, _⟩ => v a | ⟨2, _⟩ => w a, ?_⟩
    apply (piFunEquiv R (triMode X Y Z)).injective
    rw [map_sum, LinearEquiv.apply_symm_apply]
    ext p
    simp only [Finset.sum_apply, piFunEquiv_tprod_apply, Fin.prod_univ_three,
      triToPiFun_apply, h (p 0) (p 1) (p 2), mul_assoc]
  · rintro ⟨f, hf⟩
    refine ⟨fun a ↦ f a 0, fun a ↦ f a 1, fun a ↦ f a 2, fun x y z ↦ ?_⟩
    have hmap := congrFun (congrArg (piFunEquiv R (triMode X Y Z)) hf) (triPack x y z)
    rw [map_sum, LinearEquiv.apply_symm_apply, triToPiFun_apply, triPack_zero, triPack_one,
      triPack_two] at hmap
    exact hmap.trans (by simp [Fin.prod_univ_three, mul_assoc])

/-- Subadditivity of `HasTriRankAtMost` under coordinatewise sum. -/
theorem HasTriRankAtMost.add {R : Type*} [Semiring R] {X Y Z : Type*}
    {r₁ r₂ : ℕ} {T₁ T₂ : X × Y × Z → R}
    (h₁ : HasTriRankAtMost R r₁ T₁) (h₂ : HasTriRankAtMost R r₂ T₂) :
    HasTriRankAtMost R (r₁ + r₂) (T₁ + T₂) := by
  rcases h₁ with ⟨u₁, v₁, w₁, hT₁⟩
  rcases h₂ with ⟨u₂, v₂, w₂, hT₂⟩
  refine ⟨Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, Fin.addCases w₁ w₂, fun x y z ↦ ?_⟩
  simp [Pi.add_apply, hT₁ x y z, hT₂ x y z, Fin.sum_univ_add]

/-- Subadditivity of `triRank` under coordinatewise addition. -/
theorem triRank_add_le {R : Type*} [Semiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T₁ T₂ : X × Y × Z → R) :
    triRank R (T₁ + T₂) ≤ triRank R T₁ + triRank R T₂ :=
  (triRank_le_iff R).mpr ((hasTriRankAtMost_triRank R T₁).add (hasTriRankAtMost_triRank R T₂))

/-- Scalar multiplication preserves `HasTriRankAtMost`. -/
theorem HasTriRankAtMost.smul {R : Type*} [Semiring R] {X Y Z : Type*}
    {r : ℕ} (c : R) {T : X × Y × Z → R} (hT : HasTriRankAtMost R r T) :
    HasTriRankAtMost R r (c • T) := by
  rcases hT with ⟨u, v, w, h⟩
  refine ⟨fun a x ↦ c * u a x, v, w, fun x y z ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, h x y z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [mul_assoc]

/-- Scalar multiplication does not increase `triRank`. -/
theorem triRank_smul_le {R : Type*} [Semiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (c : R) (T : X × Y × Z → R) :
    triRank R (c • T) ≤ triRank R T :=
  (triRank_le_iff R).mpr ((hasTriRankAtMost_triRank R T).smul c)

/-- Subadditivity of `HasTriRankAtMost` under binary direct sums. -/
theorem HasTriRankAtMost.triDirectSum {R : Type*} [Semiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} {r₁ r₂ : ℕ}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R}
    (h₁ : HasTriRankAtMost R r₁ T₁) (h₂ : HasTriRankAtMost R r₂ T₂) :
    HasTriRankAtMost R (r₁ + r₂) (triDirectSum T₁ T₂) := by
  rcases h₁ with ⟨u₁, v₁, w₁, hT₁⟩
  rcases h₂ with ⟨u₂, v₂, w₂, hT₂⟩
  refine ⟨Fin.addCases (fun a x ↦ Sum.elim (u₁ a) (fun _ ↦ 0) x)
      (fun b x ↦ Sum.elim (fun _ ↦ 0) (u₂ b) x),
    Fin.addCases (fun a y ↦ Sum.elim (v₁ a) (fun _ ↦ 0) y)
      (fun b y ↦ Sum.elim (fun _ ↦ 0) (v₂ b) y),
    Fin.addCases (fun a z ↦ Sum.elim (w₁ a) (fun _ ↦ 0) z)
      (fun b z ↦ Sum.elim (fun _ ↦ 0) (w₂ b) z), fun x y z ↦ ?_⟩
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z
  · simp [Fin.sum_univ_add, hT₁]
  · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]; simp [Fin.sum_univ_add]
  · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]; simp [Fin.sum_univ_add]
  · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]; simp [Fin.sum_univ_add]
  · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]; simp [Fin.sum_univ_add]
  · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]; simp [Fin.sum_univ_add]
  · rw [triDirectSum_of_not_same _ _ _ _ _ (by simp)]; simp [Fin.sum_univ_add]
  · simp [Fin.sum_univ_add, hT₂]

/-- Subadditivity of `triRank` under binary direct sums. -/
theorem triRank_triDirectSum_le {R : Type*} [Semiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    triRank R (triDirectSum T₁ T₂) ≤ triRank R T₁ + triRank R T₂ :=
  (triRank_le_iff R).mpr
    ((hasTriRankAtMost_triRank R T₁).triDirectSum (hasTriRankAtMost_triRank R T₂))

/-- Subadditivity of `HasTriRankAtMost` under indexed sigma direct sums. -/
theorem HasTriRankAtMost.triSigmaDirectSum {R ι : Type*} [Semiring R]
    [Fintype ι] [DecidableEq ι] {X Y Z : ι → Type*} {r : ι → ℕ}
    {T : ∀ i, X i × Y i × Z i → R} (hT : ∀ i, HasTriRankAtMost R (r i) (T i)) :
    HasTriRankAtMost R (∑ i, r i) (triSigmaDirectSum T) := by
  classical
  choose u v w h using hT
  let idx : (Σ i, Fin (r i)) ≃ Fin (∑ i, r i) :=
    (Fintype.equivFin (Σ i, Fin (r i))).trans
      (Equiv.cast (by simp [Fintype.card_sigma, Fintype.card_fin]))
  refine ⟨fun t ⟨j, x⟩ ↦
      if hji : (idx.symm t).1 = j then u (idx.symm t).1 (idx.symm t).2 (hji ▸ x) else 0,
    fun t ⟨j, y⟩ ↦
      if hji : (idx.symm t).1 = j then v (idx.symm t).1 (idx.symm t).2 (hji ▸ y) else 0,
    fun t ⟨j, z⟩ ↦
      if hji : (idx.symm t).1 = j then w (idx.symm t).1 (idx.symm t).2 (hji ▸ z) else 0,
    fun ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ↦ ?_⟩
  dsimp only
  have hsum : (∑ a : Fin (∑ l, r l),
      (if hji : (idx.symm a).1 = i then u (idx.symm a).1 (idx.symm a).2 (hji ▸ x) else 0) *
      (if hjj : (idx.symm a).1 = j then v (idx.symm a).1 (idx.symm a).2 (hjj ▸ y) else 0) *
      (if hjk : (idx.symm a).1 = k then w (idx.symm a).1 (idx.symm a).2 (hjk ▸ z) else 0)) =
      ∑ p : Σ l, Fin (r l),
        (if hpi : p.1 = i then u p.1 p.2 (hpi ▸ x) else 0) *
        (if hpj : p.1 = j then v p.1 p.2 (hpj ▸ y) else 0) *
        (if hpk : p.1 = k then w p.1 p.2 (hpk ▸ z) else 0) :=
    Fintype.sum_equiv idx.symm _ _ fun _ ↦ rfl
  rw [hsum, Fintype.sum_sigma]
  by_cases hijk : i = j ∧ i = k
  · rcases hijk with ⟨rfl, rfl⟩
    rw [triSigmaDirectSum_same, Finset.sum_eq_single i]
    · simp [h i x y z]
    · intro l _ hli; simp [hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [triSigmaDirectSum_of_ne T x y z hijk]
    refine (Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_).symm
    by_cases hli : l = i
    · by_cases hlj : l = j
      · have hlk : l ≠ k := fun hlk ↦ hijk ⟨hli.symm.trans hlj, hli.symm.trans hlk⟩
        simp [hlk]
      · simp [hlj]
    · simp [hli]

/-- Subadditivity of `triRank` under indexed sigma direct sums. -/
theorem triRank_triSigmaDirectSum_le {R ι : Type*} [Semiring R]
    [Fintype ι] [DecidableEq ι] {X Y Z : ι → Type*}
    [∀ i, Finite (X i)] [∀ i, Finite (Y i)] [∀ i, Finite (Z i)]
    (T : ∀ i, X i × Y i × Z i → R) :
    triRank R (triSigmaDirectSum T) ≤ ∑ i, triRank R (T i) :=
  (triRank_le_iff R).mpr
    (HasTriRankAtMost.triSigmaDirectSum fun i ↦ hasTriRankAtMost_triRank R (T i))

private def copySigmaEquiv (U : Type*) (M : ℕ) : Fin M × U ≃ Σ _ : Fin M, U :=
  (Equiv.sigmaEquivProd (Fin M) U).symm

/-- Subadditivity of `HasTriRankAtMost` under uniform direct sums `M ⊙ T`. -/
theorem HasTriRankAtMost.triCopySum {R X Y Z : Type*} [Semiring R]
    {T : X × Y × Z → R} {r : ℕ} (hT : HasTriRankAtMost R r T) (M : ℕ) :
    HasTriRankAtMost R (M * r) (triCopySum T M) := by
  have hsig := HasTriRankAtMost.triSigmaDirectSum (fun _ : Fin M ↦ hT)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsig
  rcases hsig with ⟨u, v, w, hsig_eq⟩
  refine ⟨fun t x ↦ u t (copySigmaEquiv X M x), fun t y ↦ v t (copySigmaEquiv Y M y),
    fun t z ↦ w t (copySigmaEquiv Z M z), fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_⟩
  dsimp only
  rw [← hsig_eq (copySigmaEquiv X M (a, x)) (copySigmaEquiv Y M (b, y))
    (copySigmaEquiv Z M (c, z))]
  simp only [triCopySum_apply, copySigmaEquiv, Equiv.sigmaEquivProd_symm_apply]
  by_cases h₁ : a = b ∧ b = c
  · rcases h₁ with ⟨rfl, rfl⟩; simp
  · have h₂ : ¬ (a = b ∧ a = c) := fun h₂ ↦ h₁ ⟨h₂.1, h₂.1.symm.trans h₂.2⟩
    rw [ite_eq_right h₁, triSigmaDirectSum_of_ne _ _ _ _ h₂]

/-- Rank of `M ⊙ T` is at most `M * triRank R T`. -/
theorem triRank_triCopySum_le {R X Y Z : Type*} [Semiring R]
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) (M : ℕ) :
    triRank R (triCopySum T M) ≤ M * triRank R T :=
  (triRank_le_iff R).mpr ((hasTriRankAtMost_triRank R T).triCopySum M)

/-- Cyclic rotation preserves `HasTriRankAtMost` over commutative semirings. -/
theorem HasTriRankAtMost.triRotate {R : Type*} [CommSemiring R] {X Y Z : Type*}
    {r : ℕ} {T : X × Y × Z → R} (hT : HasTriRankAtMost R r T) :
    HasTriRankAtMost R r (triRotate T) := by
  rcases hT with ⟨u, v, w, h⟩
  refine ⟨v, w, u, fun y z x ↦ ?_⟩
  rw [triRotate_apply, h x y z]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem triRank_triRotate {R : Type*} [CommSemiring R] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] (T : X × Y × Z → R) :
    triRank R (triRotate T) = triRank R T := by
  refine le_antisymm ((triRank_le_iff R).mpr (hasTriRankAtMost_triRank R T).triRotate) ?_
  have h1 := (triRank_le_iff R).mpr (hasTriRankAtMost_triRank R (triRotate T)).triRotate.triRotate
  rwa [triRotate_triRotate_triRotate] at h1

/-- Submultiplicativity of `HasTriRankAtMost` under Kronecker products. -/
theorem HasTriRankAtMost.triKron {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} {r₁ r₂ : ℕ}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R}
    (h₁ : HasTriRankAtMost R r₁ T₁) (h₂ : HasTriRankAtMost R r₂ T₂) :
    HasTriRankAtMost R (r₁ * r₂) (triKron T₁ T₂) := by
  rcases h₁ with ⟨u₁, v₁, w₁, hT₁⟩
  rcases h₂ with ⟨u₂, v₂, w₂, hT₂⟩
  let e : Fin r₁ × Fin r₂ ≃ Fin (r₁ * r₂) := finProdFinEquiv
  refine ⟨fun t x ↦ u₁ (e.symm t).1 x.1 * u₂ (e.symm t).2 x.2,
    fun t y ↦ v₁ (e.symm t).1 y.1 * v₂ (e.symm t).2 y.2,
    fun t z ↦ w₁ (e.symm t).1 z.1 * w₂ (e.symm t).2 z.2, fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨z₁, z₂⟩ ↦ ?_⟩
  dsimp only
  rw [triKron_apply, hT₁, hT₂, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ by ring).symm

/-- Submultiplicativity of `triRank` under Kronecker products. -/
theorem triRank_triKron_le {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite Z₁] [Finite X₂] [Finite Y₂] [Finite Z₂]
    (T₁ : X₁ × Y₁ × Z₁ → R) (T₂ : X₂ × Y₂ × Z₂ → R) :
    triRank R (triKron T₁ T₂) ≤ triRank R T₁ * triRank R T₂ :=
  (triRank_le_iff R).mpr
    ((hasTriRankAtMost_triRank R T₁).triKron (hasTriRankAtMost_triRank R T₂))

/-- Coordinate tensor isomorphism preserves `HasTriRankAtMost`. -/
theorem TriIso.hasTriRankAtMost {R : Type*} [Semiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*} {r : ℕ}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R}
    (h : TriIso T₁ T₂) (hr : HasTriRankAtMost R r T₂) :
    HasTriRankAtMost R r T₁ := by
  rcases h with ⟨eX, eY, eZ, heq⟩
  rcases hr with ⟨u, v, w, hT⟩
  exact ⟨fun a x ↦ u a (eX x), fun a y ↦ v a (eY y), fun a z ↦ w a (eZ z),
    fun x y z ↦ (heq x y z).trans (hT _ _ _)⟩

/-- Isomorphic coordinate 3-tensors have equal `triRank`. -/
theorem TriIso.triRank_eq {R : Type*} [Semiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) :
    triRank R T₁ = triRank R T₂ := by
  simp only [triRank]
  congr 1; ext r
  exact ⟨fun hr ↦ h.symm.hasTriRankAtMost hr, fun hr ↦ h.hasTriRankAtMost hr⟩

/-- Flattening lower bound over any field: a `k × k` identity submatrix of the first-mode
flattening forces `k ≤ triRank F T`. -/
theorem le_triRank_of_diag_submatrix {F : Type*} [Field F] {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : X × Y × Z → F} {k : ℕ}
    (f : Fin k → X) (g : Fin k → Y × Z)
    (hg : ∀ a b : Fin k, T (f a, (g b).1, (g b).2) = if a = b then 1 else 0) :
    k ≤ triRank F T := by
  rcases hasTriRankAtMost_triRank F T with ⟨u, v, w, hT⟩
  let r := triRank F T
  let A : Matrix (Fin k) (Fin r) F := Matrix.of fun a t ↦ u t (f a)
  let B : Matrix (Fin r) (Fin k) F := Matrix.of fun t b ↦ v t (g b).1 * w t (g b).2
  have hAB : A * B = (1 : Matrix (Fin k) (Fin k) F) := by
    ext a b
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply]
    rw [← hg a b, hT (f a) (g b).1 (g b).2]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrank : k = (A * B).rank := by rw [hAB, Matrix.rank_one, Fintype.card_fin]
  have hle : (A * B).rank ≤ r :=
    (Matrix.rank_mul_le_left A B).trans
      ((Matrix.rank_le_card_width A).trans_eq (Fintype.card_fin r))
  exact hrank ▸ hle

/-- Strassen restriction preorder `T' ≤ T`: `T'` is obtained from `T` by three mode-wise
`R`-linear maps. -/
def TriRestrictsTo (R : Type*) [CommSemiring R] {X Y Z X' Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T' : X' × Y' × Z' → R) (T : X × Y × Z → R) : Prop :=
  ∃ (A : X → X' → R) (B : Y → Y' → R) (C : Z → Z' → R),
    ∀ x' y' z', T' (x', y', z') =
      ∑ x : X, ∑ y : Y, ∑ z : Z, T (x, y, z) * A x x' * B y y' * C z z'

/-- Logical characterization of `PaperLib.PiTensorProduct.TriRestrictsTo`. -/
theorem triRestrictsTo_iff (R : Type*) [CommSemiring R] {X Y Z X' Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R} :
    TriRestrictsTo R T' T ↔ ∃ (A : X → X' → R) (B : Y → Y' → R) (C : Z → Z' → R),
      ∀ x' y' z', T' (x', y', z') =
        ∑ x : X, ∑ y : Y, ∑ z : Z, T (x, y, z) * A x x' * B y y' * C z z' := by rfl

private lemma sum3_mul_ite {R X Y Z : Type*} [CommSemiring R] [Fintype X] [Fintype Y] [Fintype Z]
    (T : X × Y × Z → R) (p : X → Prop) (q : Y → Prop) (r : Z → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (a : X) (b : Y) (c : Z)
    (hp : ∀ x, p x ↔ x = a) (hq : ∀ y, q y ↔ y = b) (hr : ∀ z, r z ↔ z = c) :
    (∑ x : X, ∑ y : Y, ∑ z : Z, T (x, y, z) *
      (if p x then (1 : R) else 0) * (if q y then 1 else 0) * (if r z then 1 else 0)) =
      T (a, b, c) := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · simp [(hp a).mpr rfl, (hq b).mpr rfl, (hr c).mpr rfl]
      · intro z _ hz; simp [(hr z).not.mpr hz]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro y _ hy; exact Finset.sum_eq_zero fun z _ ↦ by simp [(hq y).not.mpr hy]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro x _ hx
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ by simp [(hp x).not.mpr hx]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sum3_mul_ite_zero {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X × Y × Z → R) (p : X → Prop) (q : Y → Prop) (r : Z → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : (∀ x, ¬ p x) ∨ (∀ y, ¬ q y) ∨ (∀ z, ¬ r z)) :
    (∑ x : X, ∑ y : Y, ∑ z : Z, T (x, y, z) *
      (if p x then (1 : R) else 0) * (if q y then 1 else 0) * (if r z then 1 else 0)) = 0 := by
  rcases h with h | h | h <;> simp [h]

/-- Reflexivity of `PaperLib.PiTensorProduct.TriRestrictsTo`. -/
theorem TriRestrictsTo.refl (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : X × Y × Z → R) :
    TriRestrictsTo R T T := by
  classical
  refine ⟨fun x x' ↦ if x = x' then 1 else 0,
    fun y y' ↦ if y = y' then 1 else 0,
    fun z z' ↦ if z = z' then 1 else 0, fun x' y' z' ↦ ?_⟩
  exact (sum3_mul_ite T _ _ _ x' y' z' (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)).symm

private lemma mul_sum3_eq {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z] (c : R) (f : X → R) (g : Y → R) (h : Z → R) :
    (∑ x : X, ∑ y : Y, ∑ z : Z, c * f x * g y * h z) =
      c * (∑ x : X, f x) * (∑ y : Y, g y) * (∑ z : Z, h z) := by
  have h1 : (∑ x : X, ∑ y : Y, ∑ z : Z, c * f x * g y * h z) =
      ∑ x : X, ∑ y : Y, (c * f x * g y) * ∑ z : Z, h z :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
  have h2 : (∑ x : X, ∑ y : Y, (c * f x * g y) * ∑ z : Z, h z) =
      ∑ x : X, (c * f x * ∑ y : Y, g y) * ∑ z : Z, h z :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, h2, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Transitivity of `PaperLib.PiTensorProduct.TriRestrictsTo`. -/
theorem TriRestrictsTo.trans {R : Type*} [CommSemiring R]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : Type*}
    [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype X₃] [Fintype Y₃] [Fintype Z₃]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} {T₃ : X₃ × Y₃ × Z₃ → R}
    (h₁₂ : TriRestrictsTo R T₁ T₂) (h₂₃ : TriRestrictsTo R T₂ T₃) :
    TriRestrictsTo R T₁ T₃ := by
  rcases h₁₂ with ⟨A₁, B₁, C₁, h1⟩
  rcases h₂₃ with ⟨A₂, B₂, C₂, h2⟩
  refine ⟨fun x₃ x₁ ↦ ∑ x₂ : X₂, A₂ x₃ x₂ * A₁ x₂ x₁,
    fun y₃ y₁ ↦ ∑ y₂ : Y₂, B₂ y₃ y₂ * B₁ y₂ y₁,
    fun z₃ z₁ ↦ ∑ z₂ : Z₂, C₂ z₃ z₂ * C₁ z₂ z₁, fun x₁ y₁ z₁ ↦ ?_⟩
  rw [h1 x₁ y₁ z₁]
  simp_rw [h2, Finset.sum_mul]
  calc
    (∑ x₂ : X₂, ∑ y₂ : Y₂, ∑ z₂ : Z₂, ∑ x₃ : X₃, ∑ y₃ : Y₃, ∑ z₃ : Z₃,
        T₃ (x₃, y₃, z₃) * A₂ x₃ x₂ * B₂ y₃ y₂ * C₂ z₃ z₂ * A₁ x₂ x₁ * B₁ y₂ y₁ * C₁ z₂ z₁)
      = ∑ p : X₂ × Y₂ × Z₂, ∑ q : X₃ × Y₃ × Z₃,
          T₃ (q.1, q.2.1, q.2.2) * A₂ q.1 p.1 * B₂ q.2.1 p.2.1 * C₂ q.2.2 p.2.2 *
            A₁ p.1 x₁ * B₁ p.2.1 y₁ * C₁ p.2.2 z₁ := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : X₃ × Y₃ × Z₃, ∑ p : X₂ × Y₂ × Z₂,
          T₃ (q.1, q.2.1, q.2.2) * A₂ q.1 p.1 * B₂ q.2.1 p.2.1 * C₂ q.2.2 p.2.2 *
            A₁ p.1 x₁ * B₁ p.2.1 y₁ * C₁ p.2.2 z₁ := Finset.sum_comm
    _ = ∑ x₃ : X₃, ∑ y₃ : Y₃, ∑ z₃ : Z₃,
          T₃ (x₃, y₃, z₃) * (∑ x₂ : X₂, A₂ x₃ x₂ * A₁ x₂ x₁) *
            (∑ y₂ : Y₂, B₂ y₃ y₂ * B₁ y₂ y₁) * (∑ z₂ : Z₂, C₂ z₃ z₂ * C₁ z₂ z₁) := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun y₃ _ ↦
          Finset.sum_congr rfl fun z₃ _ ↦ ?_
        rw [← mul_sum3_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every coordinate tensor isomorphism gives a restriction. -/
theorem TriIso.triRestrictsTo {R : Type*} [CommSemiring R] {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    {T₁ : X₁ × Y₁ × Z₁ → R} {T₂ : X₂ × Y₂ × Z₂ → R} (h : TriIso T₁ T₂) :
    TriRestrictsTo R T₁ T₂ := by
  classical
  rcases h with ⟨eX, eY, eZ, heq⟩
  refine ⟨fun x₂ x₁ ↦ if x₂ = eX x₁ then 1 else 0,
    fun y₂ y₁ ↦ if y₂ = eY y₁ then 1 else 0,
    fun z₂ z₁ ↦ if z₂ = eZ z₁ then 1 else 0, fun x₁ y₁ z₁ ↦ ?_⟩
  rw [heq x₁ y₁ z₁]
  exact (sum3_mul_ite T₂ _ _ _ (eX x₁) (eY y₁) (eZ z₁)
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)).symm

private def triToPiEquiv (X Y Z : Type u) :
    X × Y × Z ≃ ∀ i : Fin 3, triMode X Y Z i where
  toFun xyz := triPack xyz.1 xyz.2.1 xyz.2.2
  invFun q := (q 0, q 1, q 2)
  left_inv _ := rfl
  right_inv q := triPack_eta q

private lemma triToPiEquiv_apply (X Y Z : Type u) (xyz : X × Y × Z) :
    triToPiEquiv X Y Z xyz = triPack xyz.1 xyz.2.1 xyz.2.2 := rfl

private def coordLinMap {R : Type*} [CommSemiring R] {U U' : Type u} [Fintype U]
    (M : U → U' → R) : (U → R) →ₗ[R] (U' → R) where
  toFun f u' := ∑ u, f u * M u u'
  map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.mul_sum, smul_eq_mul, mul_assoc]

private lemma coordLinMap_single {R : Type*} [CommSemiring R] {U U' : Type u} [Fintype U]
    [DecidableEq U] (M : U → U' → R) (u : U) (u' : U') :
    coordLinMap M (Pi.single u (1 : R)) u' = M u u' := by
  simp [coordLinMap, Pi.single_apply]

/-- Equivalence between `TriRestrictsTo R T' T` and obtaining the corresponding tensor in
`⨂[R] i : Fin 3, (triMode X' Y' Z' i → R)` via a factorwise linear map `PiTensorProduct.map`. -/
theorem triRestrictsTo_iff_exists_map (R : Type*) [CommSemiring R]
    {X Y Z X' Y' Z' : Type u} [Fintype X] [Fintype Y] [Fintype Z]
    [Finite X'] [Finite Y'] [Finite Z']
    (T' : X' × Y' × Z' → R) (T : X × Y × Z → R) :
    TriRestrictsTo R T' T ↔
      ∃ φ : ∀ i : Fin 3, (triMode X Y Z i → R) →ₗ[R] (triMode X' Y' Z' i → R),
        (piFunEquiv R (triMode X' Y' Z')).symm (triToPiFun T') =
          _root_.PiTensorProduct.map φ ((piFunEquiv R (triMode X Y Z)).symm (triToPiFun T)) := by
  classical
  let e := triToPiEquiv X Y Z
  constructor
  · rintro ⟨A, B, C, h⟩
    let φ : ∀ i : Fin 3, (triMode X Y Z i → R) →ₗ[R] (triMode X' Y' Z' i → R)
      | ⟨0, _⟩ => coordLinMap A | ⟨1, _⟩ => coordLinMap B | ⟨2, _⟩ => coordLinMap C
    refine ⟨φ, ?_⟩
    apply (piFunEquiv R (triMode X' Y' Z')).injective
    rw [LinearEquiv.apply_symm_apply]
    ext p
    rw [piFunEquiv_symm_apply R (triMode X Y Z) (triToPiFun T), map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, _root_.PiTensorProduct.map_tprod, Pi.smul_apply,
      smul_eq_mul, piFunEquiv_tprod_apply, triToPiFun_apply, h (p 0) (p 1) (p 2)]
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [e, triToPiEquiv_apply, triPack_zero, triPack_one, triPack_two,
      Fin.prod_univ_three]
    have hX : φ 0 (Pi.single x (1 : R)) (p 0) = A x (p 0) := by
      dsimp [φ]; exact coordLinMap_single A x (p 0)
    have hY : φ 1 (Pi.single y (1 : R)) (p 1) = B y (p 1) := by
      dsimp [φ]; exact coordLinMap_single B y (p 1)
    have hZ : φ 2 (Pi.single z (1 : R)) (p 2) = C z (p 2) := by
      dsimp [φ]; exact coordLinMap_single C z (p 2)
    rw [hX, hY, hZ]; ring
  · rintro ⟨φ, hφ⟩
    refine ⟨fun x x' ↦ φ 0 (Pi.single (M := fun _ : triMode X Y Z 0 ↦ R) x 1) x',
      fun y y' ↦ φ 1 (Pi.single (M := fun _ : triMode X Y Z 1 ↦ R) y 1) y',
      fun z z' ↦ φ 2 (Pi.single (M := fun _ : triMode X Y Z 2 ↦ R) z 1) z', fun x' y' z' ↦ ?_⟩
    have hev := congrFun (congrArg (piFunEquiv R (triMode X' Y' Z')) hφ)
      (triPack x' y' z')
    rw [LinearEquiv.apply_symm_apply, triToPiFun_apply, triPack_zero, triPack_one,
      triPack_two] at hev
    refine hev.trans ?_
    rw [piFunEquiv_symm_apply R (triMode X Y Z) (triToPiFun T), map_sum, map_sum]
    simp only [Finset.sum_apply, map_smul, _root_.PiTensorProduct.map_tprod, Pi.smul_apply,
      smul_eq_mul, piFunEquiv_tprod_apply, triToPiFun_apply]
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [e, triToPiEquiv_apply, triPack_zero, triPack_one, triPack_two,
      Fin.prod_univ_three]
    ring

/-- Zeroing out variables restricts from `T`. -/
theorem triRestrictsTo_triZeroOut (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X × Y × Z → R) (SX : Set X) (SY : Set Y) (SZ : Set Z) :
    TriRestrictsTo R (triZeroOut T SX SY SZ) T := by
  classical
  refine ⟨fun x x' ↦ if x ∈ SX ∧ x = x' then 1 else 0,
    fun y y' ↦ if y ∈ SY ∧ y = y' then 1 else 0,
    fun z z' ↦ if z ∈ SZ ∧ z = z' then 1 else 0, fun x' y' z' ↦ ?_⟩
  by_cases h : x' ∈ SX ∧ y' ∈ SY ∧ z' ∈ SZ
  · rw [triZeroOut_apply_of_mem T h.1 h.2.1 h.2.2]
    exact (sum3_mul_ite T _ _ _ x' y' z'
      (fun x ↦ ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1 ▸ h.1, h1⟩⟩)
      (fun y ↦ ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1 ▸ h.2.1, h1⟩⟩)
      (fun z ↦ ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1 ▸ h.2.2, h1⟩⟩)).symm
  · rw [triZeroOut_apply_of_not_mem T h]
    symm; refine sum3_mul_ite_zero T _ _ _ ?_
    by_cases hx : x' ∈ SX
    · by_cases hy : y' ∈ SY
      · exact Or.inr (Or.inr fun z ⟨hz, he⟩ ↦ h ⟨hx, hy, he ▸ hz⟩)
      · exact Or.inr (Or.inl fun y ⟨hy1, he⟩ ↦ hy (he ▸ hy1))
    · exact Or.inl fun x ⟨hx1, he⟩ ↦ hx (he ▸ hx1)

/-- Subtensor `triRestrictSub` restricts from `T`. -/
theorem triRestrictsTo_triRestrictSub (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X × Y × Z → R) (SX : Set X) (SY : Set Y) (SZ : Set Z) :
    TriRestrictsTo R (triRestrictSub T SX SY SZ) T := by
  classical
  refine ⟨fun x x' ↦ if x = x'.1 then 1 else 0,
    fun y y' ↦ if y = y'.1 then 1 else 0,
    fun z z' ↦ if z = z'.1 then 1 else 0, fun x' y' z' ↦ ?_⟩
  rw [triRestrictSub_apply]
  exact (sum3_mul_ite T _ _ _ x'.1 y'.1 z'.1
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)).symm

/-- Zeroing out outside `SX, SY, SZ` restricts from `triRestrictSub T SX SY SZ`. -/
theorem triZeroOut_triRestrictsTo_triRestrictSub (R : Type*) [CommSemiring R] {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X × Y × Z → R) (SX : Set X) (SY : Set Y) (SZ : Set Z)
    [DecidablePred (· ∈ SX)] [DecidablePred (· ∈ SY)] [DecidablePred (· ∈ SZ)] :
    TriRestrictsTo R (triZeroOut T SX SY SZ) (triRestrictSub T SX SY SZ) := by
  classical
  refine ⟨fun x x' ↦ if x.1 = x' then 1 else 0,
    fun y y' ↦ if y.1 = y' then 1 else 0,
    fun z z' ↦ if z.1 = z' then 1 else 0, fun x' y' z' ↦ ?_⟩
  by_cases h : x' ∈ SX ∧ y' ∈ SY ∧ z' ∈ SZ
  · rw [triZeroOut_apply_of_mem T h.1 h.2.1 h.2.2]
    exact (sum3_mul_ite (triRestrictSub T SX SY SZ) _ _ _ ⟨x', h.1⟩ ⟨y', h.2.1⟩ ⟨z', h.2.2⟩
      (fun _ ↦ Subtype.ext_iff.symm) (fun _ ↦ Subtype.ext_iff.symm)
      (fun _ ↦ Subtype.ext_iff.symm)).symm
  · rw [triZeroOut_apply_of_not_mem T h]
    symm; refine sum3_mul_ite_zero (triRestrictSub T SX SY SZ) _ _ _ ?_
    by_cases hx : x' ∈ SX
    · by_cases hy : y' ∈ SY
      · exact Or.inr (Or.inr fun z hz ↦ h ⟨hx, hy, hz ▸ z.2⟩)
      · exact Or.inr (Or.inl fun y hy1 ↦ hy (hy1 ▸ y.2))
    · exact Or.inl fun x hx1 ↦ hx (hx1 ▸ x.2)

/-- Each summand `T i₀` restricts from `triSigmaDirectSum T`. -/
theorem triRestrictsTo_triSigmaDirectSum_component {R ι : Type*} [CommSemiring R]
    [DecidableEq ι] [Fintype ι] {X Y Z : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    (T : ∀ i, X i × Y i × Z i → R) (i₀ : ι) :
    TriRestrictsTo R (T i₀) (triSigmaDirectSum T) := by
  classical
  refine ⟨fun p x' ↦ if p = ⟨i₀, x'⟩ then 1 else 0,
    fun p y' ↦ if p = ⟨i₀, y'⟩ then 1 else 0,
    fun p z' ↦ if p = ⟨i₀, z'⟩ then 1 else 0, fun x' y' z' ↦ ?_⟩
  rw [sum3_mul_ite (triSigmaDirectSum T) _ _ _ ⟨i₀, x'⟩ ⟨i₀, y'⟩ ⟨i₀, z'⟩
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl), triSigmaDirectSum_same]

/-- `T` restricts from `triCopySum T M` whenever `Fin M` is inhabited by `a₀`. -/
theorem triRestrictsTo_triCopySum_component {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X × Y × Z → R) {M : ℕ} (a₀ : Fin M) :
    TriRestrictsTo R T (triCopySum T M) := by
  classical
  refine ⟨fun p x' ↦ if p = (a₀, x') then 1 else 0,
    fun p y' ↦ if p = (a₀, y') then 1 else 0,
    fun p z' ↦ if p = (a₀, z') then 1 else 0, fun x' y' z' ↦ ?_⟩
  rw [sum3_mul_ite (triCopySum T M) _ _ _ (a₀, x') (a₀, y') (a₀, z')
    (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl), triCopySum_apply]
  simp

/-- Monotonicity of `triCopySum` in the copy count `M`. -/
theorem triRestrictsTo_triCopySum_mono {R X Y Z : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X × Y × Z → R) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    TriRestrictsTo R (triCopySum T M₁) (triCopySum T M₂) := by
  classical
  refine ⟨fun p₂ p₁ ↦ if p₂ = (Fin.castLE hM p₁.1, p₁.2) then 1 else 0,
    fun p₂ p₁ ↦ if p₂ = (Fin.castLE hM p₁.1, p₁.2) then 1 else 0,
    fun p₂ p₁ ↦ if p₂ = (Fin.castLE hM p₁.1, p₁.2) then 1 else 0,
    fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_⟩
  rw [sum3_mul_ite (triCopySum T M₂) _ _ _ (Fin.castLE hM a, x) (Fin.castLE hM b, y)
    (Fin.castLE hM c, z) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)]
  simp [Fin.ext_iff]

/-- Cyclic rotation preserves `TriRestrictsTo`. -/
theorem TriRestrictsTo.triRotate {R X Y Z X' Y' Z' : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R} (h : TriRestrictsTo R T' T) :
    TriRestrictsTo R (triRotate T') (triRotate T) := by
  rcases h with ⟨A, B, C, heq⟩
  refine ⟨B, C, A, fun y' z' x' ↦ ?_⟩
  rw [triRotate_apply, heq x' y' z', Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [triRotate_apply]; ring

private lemma sum_pair_comm {R α β γ : Type*} [AddCommMonoid R]
    [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → R) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    (∑ a, ∑ b, ∑ c, f a b c)
      = ∑ p : α × β, ∑ c, f p.1 p.2 c := by simp only [Fintype.sum_prod_type]
    _ = ∑ c, ∑ p : α × β, f p.1 p.2 c := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := by simp only [Fintype.sum_prod_type]

/-- Kronecker product preserves `TriRestrictsTo`. -/
theorem TriRestrictsTo.triKron {R X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₁' Y₁' Z₁' X₂' Y₂' Z₂' : Type*}
    [CommSemiring R]
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    {T₁' : X₁' × Y₁' × Z₁' → R} {T₁ : X₁ × Y₁ × Z₁ → R}
    {T₂' : X₂' × Y₂' × Z₂' → R} {T₂ : X₂ × Y₂ × Z₂ → R}
    (h₁ : TriRestrictsTo R T₁' T₁) (h₂ : TriRestrictsTo R T₂' T₂) :
    TriRestrictsTo R (triKron T₁' T₂') (triKron T₁ T₂) := by
  rcases h₁ with ⟨A₁, B₁, C₁, heq₁⟩
  rcases h₂ with ⟨A₂, B₂, C₂, heq₂⟩
  refine ⟨fun x x' ↦ A₁ x.1 x'.1 * A₂ x.2 x'.2,
    fun y y' ↦ B₁ y.1 y'.1 * B₂ y.2 y'.2,
    fun z z' ↦ C₁ z.1 z'.1 * C₂ z.2 z'.2, fun ⟨x₁', x₂'⟩ ⟨y₁', y₂'⟩ ⟨z₁', z₂'⟩ ↦ ?_⟩
  rw [triKron_apply, heq₁ x₁' y₁' z₁', heq₂ x₂' y₂' z₂']
  simp_rw [Fintype.sum_prod_type, triKron_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [sum_pair_comm (fun y₁ z₁ x₂ ↦ ∑ y₂ : Y₂, ∑ z₂ : Z₂,
    (T₁ (x₁, y₁, z₁) * A₁ x₁ x₁' * B₁ y₁ y₁' * C₁ z₁ z₁') *
      (T₂ (x₂, y₂, z₂) * A₂ x₂ x₂' * B₂ y₂ y₂' * C₂ z₂ z₂'))]
  refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
    Finset.sum_congr rfl fun z₂ _ ↦ by ring

/-- Kronecker powers preserve `TriRestrictsTo`. -/
theorem TriRestrictsTo.triTensorPow {R X Y Z X' Y' Z' : Type*} [CommSemiring R]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R}
    (h : TriRestrictsTo R T' T) (n : ℕ) :
    TriRestrictsTo R (triTensorPow T' n) (triTensorPow T n) := by
  rcases h with ⟨A, B, C, heq⟩
  refine ⟨fun x x' ↦ ∏ l : Fin n, A (x l) (x' l),
    fun y y' ↦ ∏ l : Fin n, B (y l) (y' l),
    fun z z' ↦ ∏ l : Fin n, C (z l) (z' l), fun x' y' z' ↦ ?_⟩
  simp only [triTensorPow_apply]
  have hprod : (∑ x : Fin n → X, ∑ y : Fin n → Y, ∑ z : Fin n → Z,
      (∏ l : Fin n, T (x l, y l, z l)) * (∏ l : Fin n, A (x l) (x' l)) *
        (∏ l : Fin n, B (y l) (y' l)) * (∏ l : Fin n, C (z l) (z' l))) =
      ∏ l : Fin n, ∑ xl : X, ∑ yl : Y, ∑ zl : Z,
        T (xl, yl, zl) * A xl (x' l) * B yl (y' l) * C zl (z' l) := by
    simp_rw [← Finset.prod_mul_distrib, Fintype.prod_sum (fun l xl ↦
      ∑ yl : Y, ∑ zl : Z, T (xl, yl, zl) * A xl (x' l) * B yl (y' l) * C zl (z' l))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [Fintype.prod_sum (fun l yl ↦
      ∑ zl : Z, T (x l, yl, zl) * A (x l) (x' l) * B yl (y' l) * C zl (z' l))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [Fintype.prod_sum (fun l zl ↦
      T (x l, y l, zl) * A (x l) (x' l) * B (y l) (y' l) * C zl (z' l))]
  rw [hprod]
  exact Finset.prod_congr rfl fun l _ ↦ heq (x' l) (y' l) (z' l)

private lemma sum3_sigma_dite {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {X Y Z X' Y' Z' : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    (i' j' k' : ι) (x' : X' i') (y' : Y' j') (z' : Z' k')
    (A : ∀ i, X i → X' i → R) (B : ∀ j, Y j → Y' j → R) (C : ∀ k, Z k → Z' k → R)
    (T : (Σ i, X i) × (Σ j, Y j) × (Σ k, Z k) → R) :
    (∑ p : Σ i, X i, ∑ q : Σ j, Y j, ∑ r : Σ k, Z k,
      T (p, q, r) *
        (if h : p.1 = i' then A p.1 p.2 (h ▸ x') else 0) *
        (if h : q.1 = j' then B q.1 q.2 (h ▸ y') else 0) *
        (if h : r.1 = k' then C r.1 r.2 (h ▸ z') else 0)) =
      ∑ x : X i', ∑ y : Y j', ∑ z : Z k',
        T (⟨i', x⟩, ⟨j', y⟩, ⟨k', z⟩) * A i' x x' * B j' y y' * C k' z z' := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i']
  · simp only [↓reduceDIte]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single j']
    · simp only [↓reduceDIte]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Fintype.sum_sigma, Finset.sum_eq_single k']
      · simp
      · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hk]
      · intro hk; exact absurd (Finset.mem_univ k') hk
    · intro j _ hj
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj]
    · intro hj; exact absurd (Finset.mem_univ j') hj
  · intro i _ hi
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
  · intro hi; exact absurd (Finset.mem_univ i') hi

/-- Indexed sigma direct sums preserve `TriRestrictsTo`. -/
theorem TriRestrictsTo.triSigmaDirectSum {R ι : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] {X Y Z X' Y' Z' : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    {T' : ∀ i, X' i × Y' i × Z' i → R} {T : ∀ i, X i × Y i × Z i → R}
    (h : ∀ i, TriRestrictsTo R (T' i) (T i)) :
    TriRestrictsTo R (triSigmaDirectSum T') (triSigmaDirectSum T) := by
  classical
  choose A B C heq using h
  refine ⟨fun p p' ↦ if h : p.1 = p'.1 then A p.1 p.2 (h ▸ p'.2) else 0,
    fun q q' ↦ if h : q.1 = q'.1 then B q.1 q.2 (h ▸ q'.2) else 0,
    fun r r' ↦ if h : r.1 = r'.1 then C r.1 r.2 (h ▸ r'.2) else 0,
    fun ⟨i', x'⟩ ⟨j', y'⟩ ⟨k', z'⟩ ↦ ?_⟩
  dsimp only
  rw [sum3_sigma_dite]
  by_cases hijk : i' = j' ∧ i' = k'
  · rcases hijk with ⟨rfl, rfl⟩
    simp [triSigmaDirectSum_same, heq i' x' y' z']
  · rw [triSigmaDirectSum_of_ne T' x' y' z' hijk]
    exact (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun z _ ↦ by rw [triSigmaDirectSum_of_ne T x y z hijk]; simp).symm

private lemma sum3_sum_comm {R X Y Z W : Type*} [AddCommMonoid R]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] (f : X → Y → Z → W → R) :
    (∑ x : X, ∑ y : Y, ∑ z : Z, ∑ w : W, f x y z w) =
      ∑ w : W, ∑ x : X, ∑ y : Y, ∑ z : Z, f x y z w := by
  calc
    (∑ x, ∑ y, ∑ z, ∑ w, f x y z w)
      = ∑ p : X × Y × Z, ∑ w, f p.1 p.2.1 p.2.2 w := by simp only [Fintype.sum_prod_type]
    _ = ∑ w, ∑ p : X × Y × Z, f p.1 p.2.1 p.2.2 w := Finset.sum_comm
    _ = ∑ w, ∑ x, ∑ y, ∑ z, f x y z w := by simp only [Fintype.sum_prod_type]

/-- Tensor restriction does not increase `triRank`. -/
theorem triRank_le_of_triRestrictsTo {R : Type*} [CommSemiring R]
    {X Y Z X' Y' Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Finite X'] [Finite Y'] [Finite Z']
    {T' : X' × Y' × Z' → R} {T : X × Y × Z → R} (h : TriRestrictsTo R T' T) :
    triRank R T' ≤ triRank R T := by
  rcases h with ⟨A, B, C, heq⟩
  rcases hasTriRankAtMost_triRank R T with ⟨u, v, w, hT⟩
  refine (triRank_le_iff R).mpr ⟨fun a x' ↦ ∑ x : X, u a x * A x x',
    fun a y' ↦ ∑ y : Y, v a y * B y y',
    fun a z' ↦ ∑ z : Z, w a z * C z z', fun x' y' z' ↦ ?_⟩
  dsimp only
  rw [heq x' y' z']
  calc
    (∑ x : X, ∑ y : Y, ∑ z : Z, T (x, y, z) * A x x' * B y y' * C z z')
      = ∑ x : X, ∑ y : Y, ∑ z : Z, ∑ a : Fin (triRank R T),
          (u a x * A x x') * (v a y * B y y') * (w a z * C z z') := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hT x y z]
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ a : Fin (triRank R T), ∑ x : X, ∑ y : Y, ∑ z : Z,
          (u a x * A x x') * (v a y * B y y') * (w a z * C z z') := sum3_sum_comm _
    _ = ∑ a : Fin (triRank R T),
          (∑ x : X, u a x * A x x') * (∑ y : Y, v a y * B y y') * (∑ z : Z, w a z * C z z') := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simpa [one_mul] using mul_sum3_eq (1 : R)
          (fun x ↦ u a x * A x x') (fun y ↦ v a y * B y y') (fun z ↦ w a z * C z z')

/-- A rank-`r` coordinate tensor `T` over finite domains is equivalently a restriction of
`r ⊙ ⟨1,1,1⟩`. -/
theorem hasTriRankAtMost_iff_triRestrictsTo_unit (R : Type*) [CommSemiring R]
    {X Y Z : Type*} (r : ℕ) (T : X × Y × Z → R) :
    HasTriRankAtMost R r T ↔
      TriRestrictsTo R T (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : R)) r) := by
  constructor
  · rintro ⟨u, v, w, hT⟩
    refine ⟨fun a x ↦ u a.1 x, fun a y ↦ v a.1 y, fun a z ↦ w a.1 z, fun x y z ↦ ?_⟩
    rw [hT x y z]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, triCopySum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp [mul_assoc]
    · intro c _ hca; simp [hca.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro b _ hba; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rintro ⟨A, B, C, hT⟩
    refine ⟨fun a x ↦ A (a, ()) x, fun a y ↦ B (a, ()) y, fun a z ↦ C (a, ()) z, fun x y z ↦ ?_⟩
    rw [hT x y z]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, triCopySum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
    · simp [mul_assoc]
    · intro c _ hca; simp [hca.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro b _ hba; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Exact rank of the `M`-fold diagonal unit tensor `M ⊙ ⟨1,1,1⟩` over any field. -/
theorem triRank_triCopySum_unit (F : Type*) [Field F] (M : ℕ) :
    triRank F (triCopySum (fun _ : Unit × Unit × Unit ↦ (1 : F)) M) = M := by
  refine le_antisymm ?_ ?_
  · have h1 : HasTriRankAtMost F 1 (fun _ : Unit × Unit × Unit ↦ (1 : F)) :=
      ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ by simp⟩
    have hM := HasTriRankAtMost.triCopySum h1 M
    rw [mul_one] at hM
    exact (triRank_le_iff F).mpr hM
  · exact le_triRank_of_diag_submatrix (fun a ↦ (a, ())) (fun b ↦ ((b, ()), (b, ())))
      fun a b ↦ by simp [triCopySum_apply]

end TriRankAndRestriction

end Vendor.PaperLib.PiTensorProduct
