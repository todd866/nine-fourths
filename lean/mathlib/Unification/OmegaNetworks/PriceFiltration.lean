-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PricePermutations
import Unification.OmegaNetworks.PricePhases
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

open Unification.OmegaNetworks.Circuit

noncomputable section

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

variable {X Y Z : Type*}

/-- The part of a tensor with total diagonal weight zero. -/
def weightedLimit (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) : Tensor Coeff X Y Z :=
  fun x y z => if wx x + wy y + wz z = 0 then T x y z else 0

/-- The polynomial coefficient family. Negative total weights
occur only at zero coefficients in the degeneration theorem. -/
def weightedFamily (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (t : Coeff) : Tensor Coeff X Y Z :=
  fun x y z => t ^ (wx x + wy y + wz z).toNat * T x y z

theorem weightedFamily_zero (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z) :
    weightedFamily T wx wy wz 0 = weightedLimit T wx wy wz := by
  funext x y z
  by_cases hT : T x y z = 0
  · simp [weightedFamily, weightedLimit, hT]
  · have hnonneg := h x y z hT
    by_cases hw : wx x + wy y + wz z = 0
    · simp [weightedFamily, weightedLimit, hw]
    · have hnatne : (wx x + wy y + wz z).toNat ≠ 0 := by
        intro he
        have hc := Int.toNat_of_nonneg hnonneg
        rw [he] at hc
        exact hw hc.symm
      simp [weightedFamily, weightedLimit, hw, zero_pow hnatne]

/-- Diagonal local coefficient matrices multiply the three corresponding
coefficient factors, with all off-diagonal contributions vanishing. -/
theorem restrict_diagonal [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor Coeff X Y Z) (a : X → Coeff) (b : Y → Coeff) (c : Z → Coeff) :
    Tensor.restrict (fun x' x => if x = x' then a x else 0)
      (fun y' y => if y = y' then b y else 0)
      (fun z' z => if z = z' then c z else 0) T =
      fun x y z => a x * b y * c z * T x y z := by
  classical
  funext x y z
  simp [Tensor.restrict, ite_mul, mul_ite]

/-- At every nonzero parameter, the family is witnessed by actual
local substitutions: the diagonal entries are the respective integer powers. -/
theorem weightedFamily_mem_restrictionOrbit
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z)
    {t : Coeff} (ht : t ≠ 0) :
    weightedFamily T wx wy wz t ∈ LocalTensor.orbit T := by
  classical
  refine ⟨(fun x' x => if x = x' then t ^ wx x else 0),
    (fun y' y => if y = y' then t ^ wy y else 0),
    (fun z' z => if z = z' then t ^ wz z else 0), ?_⟩
  rw [restrict_diagonal]
  funext x y z
  by_cases hT : T x y z = 0
  · simp [weightedFamily, hT]
  · have hnonneg := h x y z hT
    dsimp [weightedFamily]
    rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg,
      zpow_add₀ ht, zpow_add₀ ht]

end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit

/-!
# The explicit determinant filtration

We use positive dimensions `a+1` and `b+2`.  The two old copies are the
coefficients of `s` and `w`.  The new coordinates are quotient lifts `Q` and
kernel elements `K = W_j - S_(j+1)`.  The first input is unchanged throughout.
All statements below are coefficient identities over the coefficient field.
-/

noncomputable section
open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

private def delta {ι : Type*} [DecidableEq ι] (i j : ι) : Coeff :=
  if j = i then 1 else 0

/-- Two copies of convolution with their first input genuinely shared. -/
def doubledPolynomialTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 2) ⊕ Fin (b + 2))
      (Fin (a + b + 2) ⊕ Fin (a + b + 2))
  | i, Sum.inl j, Sum.inl k => if i.val + j.val = k.val then 1 else 0
  | _, Sum.inl _, Sum.inr _ => 0
  | _, Sum.inr _, Sum.inl _ => 0
  | i, Sum.inr j, Sum.inr k => if i.val + j.val = k.val then 1 else 0

/-- The two-dimensional dot pairing with a singleton first leg. -/
def binaryDotTensor : Tensor Coeff Unit Bool Bool :=
  fun _ y z => if y = z then 1 else 0

def doubleIndexEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ (Fin n × Bool) where
  toFun
    | Sum.inl j => (j, false)
    | Sum.inr j => (j, true)
  invFun
    | (j, false) => Sum.inl j
    | (j, true) => Sum.inr j
  left_inv := by intro j; cases j <;> rfl
  right_inv := by rintro ⟨j, b⟩; cases b <;> rfl

def doubleOutputEquiv (a b : ℕ) :
    (Fin (a + b + 2) ⊕ Fin (a + b + 2)) ≃
      (Fin (a + 1 + (b + 2) - 1) × Bool) :=
  (doubleIndexEquiv (a + b + 2)).trans
    (Equiv.prodCongr (finCongr (by omega)) (Equiv.refl Bool))

/-- The doubled coefficient tensor really is convolution tensored with the
two-dimensional dot pairing, after only coordinate equivalences. -/
theorem doubledPolynomialTensor_product (a b : ℕ) :
    Tensor.pullback (fun i => (i, ())) (doubleIndexEquiv (b + 2))
      (doubleOutputEquiv a b)
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) =
      doubledPolynomialTensor a b := by
  funext i y z
  cases y <;> cases z <;>
    simp [Tensor.pullback, Tensor.product, polynomialTensor, binaryDotTensor,
      doubleIndexEquiv, doubleOutputEquiv, doubledPolynomialTensor]

/-- The quotient lifts are `S_0,...,S_(b+1),W_(b+1)`. The remaining
new vectors are `W_j-S_(j+1)` for `j=0,...,b`. -/
def determinantInputMap (b : ℕ) :
    (Fin (b + 3) ⊕ Fin (b + 1)) →
      (Fin (b + 2) ⊕ Fin (b + 2)) → Coeff
  | Sum.inl j, v =>
      if h : j.val < b + 2 then
        delta (Sum.inl ⟨j.val, h⟩) v
      else delta (Sum.inr ⟨b + 1, by omega⟩) v
  | Sum.inr j, v =>
      delta (Sum.inr ⟨j.val, by omega⟩) v -
        delta (Sum.inl ⟨j.val + 1, by omega⟩) v

/-- Coordinates of old output basis vectors in the new basis.  These are the
dual local substitutions required on the tensor's third leg. -/
def determinantOutputMap (a b : ℕ) :
    (Fin (a + b + 3) ⊕ Fin (a + b + 1)) →
      (Fin (a + b + 2) ⊕ Fin (a + b + 2)) → Coeff
  | Sum.inl k, Sum.inl j => if j.val = k.val then 1 else 0
  | Sum.inl k, Sum.inr j => if j.val + 1 = k.val then 1 else 0
  | Sum.inr _, Sum.inl _ => 0
  | Sum.inr k, Sum.inr j => if j.val = k.val then 1 else 0

/-- The whole transformed tensor, including the cross block. -/
def determinantAdaptedTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1))
  | i, Sum.inl j, Sum.inl k => if i.val + j.val = k.val then 1 else 0
  | i, Sum.inl j, Sum.inr k =>
      if j.val = b + 2 ∧ i.val + b + 1 = k.val then 1 else 0
  | _, Sum.inr _, Sum.inl _ => 0
  | i, Sum.inr j, Sum.inr k => if i.val + j.val = k.val then 1 else 0

private theorem doubled_left (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 2)) :
    doubledPolynomialTensor a b i (Sum.inl j) =
      delta (Sum.inl (⟨i.val + j.val, by omega⟩ : Fin (a + b + 2))) := by
  funext z
  cases z with
  | inl k => simp [doubledPolynomialTensor, delta, Fin.ext_iff, eq_comm]
  | inr k => simp [doubledPolynomialTensor, delta]

private theorem doubled_right (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 2)) :
    doubledPolynomialTensor a b i (Sum.inr j) =
      delta (Sum.inr (⟨i.val + j.val, by omega⟩ : Fin (a + b + 2))) := by
  funext z
  cases z with
  | inl k => simp [doubledPolynomialTensor, delta]
  | inr k => simp [doubledPolynomialTensor, delta, Fin.ext_iff, eq_comm]

private theorem restrict_single_second {X Y Z Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor Coeff X Y Z) (B : Y' → Y → Coeff) (C : Z' → Z → Coeff)
    (x : X) (y : Y') (z : Z') (v : Y)
    (hB : B y = delta v) :
    Tensor.restrict delta B C T x y z = ∑ w, C z w * T x v w := by
  simp [Tensor.restrict, hB, delta, ite_mul, mul_ite]

private theorem restrict_difference_second {X Y Z Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : Tensor Coeff X Y Z) (B : Y' → Y → Coeff) (C : Z' → Z → Coeff)
    (x : X) (y : Y') (z : Z') (v w : Y)
    (hB : B y = fun u => delta v u - delta w u) :
    Tensor.restrict delta B C T x y z =
      (∑ u, C z u * T x v u) - ∑ u, C z u * T x w u := by
  simp [Tensor.restrict, hB, delta, ite_mul,
    sub_mul, Finset.sum_sub_distrib]

/-- The simultaneous basis change is an actual three-leg restriction.  In
particular no branch-specific first-input substitution is used. -/
theorem determinant_basis_change (a b : ℕ) :
    Tensor.restrict delta (determinantInputMap b) (determinantOutputMap a b)
      (doubledPolynomialTensor a b) = determinantAdaptedTensor a b := by
  funext i y z
  cases y with
  | inl j =>
      by_cases hj : j.val < b + 2
      · rw [restrict_single_second (doubledPolynomialTensor a b)
          (determinantInputMap b) (determinantOutputMap a b) i (Sum.inl j) z
          (Sum.inl ⟨j.val, hj⟩) (by funext v; simp [determinantInputMap, hj])]
        rw [doubled_left]
        simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        cases z with
        | inl k => rfl
        | inr k => simp [determinantOutputMap, determinantAdaptedTensor,
            show j.val ≠ b + 2 by omega]
      · have hlast : j.val = b + 2 := by omega
        rw [restrict_single_second (doubledPolynomialTensor a b)
          (determinantInputMap b) (determinantOutputMap a b) i (Sum.inl j) z
          (Sum.inr ⟨b + 1, by omega⟩) (by funext v; simp [determinantInputMap, hj])]
        rw [doubled_right]
        simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        cases z with
        | inl k =>
            simp [determinantOutputMap, determinantAdaptedTensor, hlast,
              Nat.add_assoc]
        | inr k => simp [determinantOutputMap, determinantAdaptedTensor, hlast,
            Nat.add_assoc]
  | inr j =>
      rw [restrict_difference_second _ _ _ i (Sum.inr j) z
        (Sum.inr ⟨j.val, by omega⟩) (Sum.inl ⟨j.val + 1, by omega⟩) rfl]
      rw [doubled_right, doubled_left]
      simp only [delta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      cases z with
      | inl k => simp [determinantOutputMap, determinantAdaptedTensor, Nat.add_assoc]
      | inr k => simp [determinantOutputMap, determinantAdaptedTensor]

/-- The two retained diagonal branches, still sharing the same first leg. -/
def determinantGradedTensor (a b : ℕ) :
    Tensor Coeff (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1))
  | i, Sum.inl j, Sum.inl k => if i.val + j.val = k.val then 1 else 0
  | _, Sum.inl _, Sum.inr _ => 0
  | _, Sum.inr _, Sum.inl _ => 0
  | i, Sum.inr j, Sum.inr k => if i.val + j.val = k.val then 1 else 0

def determinantInputWeight (b : ℕ) : (Fin (b + 3) ⊕ Fin (b + 1)) → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => -1

def determinantOutputWeight (a b : ℕ) :
    (Fin (a + b + 3) ⊕ Fin (a + b + 1)) → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

theorem determinant_supported_weight (a b : ℕ)
    (i : Fin (a + 1)) (y : Fin (b + 3) ⊕ Fin (b + 1))
    (z : Fin (a + b + 3) ⊕ Fin (a + b + 1))
    (h : determinantAdaptedTensor a b i y z ≠ 0) :
    0 ≤ (0 : ℤ) + determinantInputWeight b y + determinantOutputWeight a b z := by
  cases y <;> cases z <;>
    simp_all [determinantAdaptedTensor, determinantInputWeight, determinantOutputWeight]

theorem determinant_weightedLimit (a b : ℕ) :
    weightedLimit (determinantAdaptedTensor a b) (fun _ => 0)
      (determinantInputWeight b) (determinantOutputWeight a b) =
      determinantGradedTensor a b := by
  funext i y z
  cases y <;> cases z <;>
    simp [weightedLimit, determinantAdaptedTensor, determinantGradedTensor,
      determinantInputWeight, determinantOutputWeight]

end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Explicit polynomial families for diagonal weight degenerations

The diagonal degeneration has a polynomial coefficient family, not merely a
topological limit. Its constant coefficient is the retained tensor. Its degree
is controlled by the supported total weights. At every nonzero parameter its
evaluation is an exact restriction of the source tensor. These are the inputs
needed to extract tensor powers by finite interpolation.
-/

open Unification.OmegaNetworks.Triples

noncomputable section

namespace Unification.OmegaNetworks.Circuit.Upper

variable {X Y Z : Type*}

/-- The monomial family associated to three integer coordinate weights. -/
def weightedPolynomial (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) :
    Tensor (Polynomial Coeff) X Y Z :=
  fun x y z => Polynomial.monomial (wx x + wy y + wz z).toNat (T x y z)

/-- Polynomial evaluation agrees with the continuous coefficient family used
in the degeneration proof, including at the parameter zero. -/
theorem weightedPolynomial_eval (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) (t : Coeff) :
    (fun x y z => (weightedPolynomial T wx wy wz x y z).eval t) =
      weightedFamily T wx wy wz t := by
  funext x y z
  simp [weightedPolynomial, weightedFamily, Polynomial.eval_monomial, mul_comm]

/-- The constant coefficient keeps precisely the supported weight-zero terms. -/
theorem weightedPolynomial_coeff_zero (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).coeff 0 =
      weightedLimit T wx wy wz x y z := by
  have heq := (weightedPolynomial_eval T wx wy wz 0).trans
    (weightedFamily_zero T wx wy wz h)
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using
    congrFun (congrFun (congrFun heq x) y) z

/-- A degree bound is needed only on supported coefficients. Unsupported
coordinates are the zero polynomial, regardless of their assigned weights. -/
theorem weightedPolynomial_natDegree_le (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) {D : ℕ}
    (hD : ∀ x y z, T x y z ≠ 0 → (wx x + wy y + wz z).toNat ≤ D)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).natDegree ≤ D := by
  by_cases hT : T x y z = 0
  · simp [weightedPolynomial, hT]
  · exact (Polynomial.natDegree_monomial_le (T x y z)).trans (hD x y z hT)

/-- The same degree bound in the form used by polynomial interpolation. -/
theorem weightedPolynomial_degree_le (T : Tensor Coeff X Y Z)
    (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ) {D : ℕ}
    (hD : ∀ x y z, T x y z ≠ 0 → (wx x + wy y + wz z).toNat ≤ D)
    (x : X) (y : Y) (z : Z) :
    (weightedPolynomial T wx wy wz x y z).degree ≤ D :=
  Polynomial.degree_le_of_natDegree_le
    (weightedPolynomial_natDegree_le T wx wy wz hD x y z)

/-- Every nonzero evaluation has actual diagonal local restriction witnesses;
the polynomial family does not assume a character or a continuity principle. -/
theorem weightedPolynomial_eval_mem_restrictionOrbit
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) (wx : X → ℤ) (wy : Y → ℤ) (wz : Z → ℤ)
    (h : ∀ x y z, T x y z ≠ 0 → 0 ≤ wx x + wy y + wz z)
    {t : Coeff} (ht : t ≠ 0) :
    (fun x y z => (weightedPolynomial T wx wy wz x y z).eval t) ∈
      LocalTensor.orbit T := by
  rw [weightedPolynomial_eval]
  exact weightedFamily_mem_restrictionOrbit T wx wy wz h ht

/-- Actual local restriction witnesses compose without a limiting argument. -/
theorem restrictionOrbit_trans
    {X' Y' Z' X'' Y'' Z'' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Tensor Coeff X Y Z} {U : Tensor Coeff X' Y' Z'} {V : Tensor Coeff X'' Y'' Z''}
    (hTU : U ∈ LocalTensor.orbit T)
    (hUV : V ∈ LocalTensor.orbit U) :
    V ∈ LocalTensor.orbit T := by
  rcases hTU with ⟨A, B, C, rfl⟩
  rcases hUV with ⟨D, E, F, rfl⟩
  exact ⟨Tensor.composeRestrictionMatrix D A, Tensor.composeRestrictionMatrix E B,
    Tensor.composeRestrictionMatrix F C, Tensor.restrict_restrict A B C D E F T⟩

end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# The finite-degree determinant family

The constant coefficient is the two-branch graded tensor.  Every nonzero
evaluation is an actual restriction of the original convolution tensor times
the two-dimensional pairing.  These explicit data, rather than continuity of
an arbitrary tensor character, are the inputs to finite interpolation.
-/

noncomputable section
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

theorem determinantAdapted_mem_restrictionOrbit (a b : ℕ) :
    determinantAdaptedTensor a b ∈ LocalTensor.orbit
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
  have hd : doubledPolynomialTensor a b ∈ LocalTensor.orbit
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
    rw [← doubledPolynomialTensor_product, Tensor.pullback_eq_restrict]
    exact ⟨_, _, _, rfl⟩
  have h := LocalTensor.restrict_mem hd
    (fun i' i : Fin (a + 1) => if i = i' then (1 : Coeff) else 0)
    (determinantInputMap b) (determinantOutputMap a b)
  have he : Tensor.restrict
      (fun i' i : Fin (a + 1) => if i = i' then (1 : Coeff) else 0)
      (determinantInputMap b) (determinantOutputMap a b)
      (doubledPolynomialTensor a b) = determinantAdaptedTensor a b :=
    determinant_basis_change a b
  rwa [he] at h

/-- Coefficients are constant or linear in the degeneration parameter. -/
def determinantPolynomialFamily (a b : ℕ) :
    Tensor (Polynomial Coeff) (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1)) :=
  weightedPolynomial (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)

theorem determinantPolynomialFamily_coeff_zero (a b : ℕ) :
    (fun i y z => (determinantPolynomialFamily a b i y z).coeff 0) =
      determinantGradedTensor a b := by
  funext i y z
  rw [determinantPolynomialFamily, weightedPolynomial_coeff_zero
    (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)
    (determinant_supported_weight a b)]
  exact congrFun (congrFun (congrFun (determinant_weightedLimit a b) i) y) z

theorem determinantPolynomialFamily_degree_le (a b : ℕ)
    (i : Fin (a + 1)) (y : Fin (b + 3) ⊕ Fin (b + 1))
    (z : Fin (a + b + 3) ⊕ Fin (a + b + 1)) :
    (determinantPolynomialFamily a b i y z).degree ≤ (1 : ℕ) := by
  apply weightedPolynomial_degree_le
  intro i' y' z' hc
  cases y' <;> cases z' <;>
    simp_all [determinantAdaptedTensor, determinantInputWeight, determinantOutputWeight]

theorem determinantPolynomialFamily_eval_mem_restrictionOrbit (a b : ℕ)
    {t : Coeff} (ht : t ≠ 0) :
    (fun i y z => (determinantPolynomialFamily a b i y z).eval t) ∈
      LocalTensor.orbit
        (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
  have h := weightedPolynomial_eval_mem_restrictionOrbit
    (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)
    (determinant_supported_weight a b) ht
  exact restrictionOrbit_trans (determinantAdapted_mem_restrictionOrbit a b) h

end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit

/-!
# The three-sector polynomial degeneration

The first input has
weight zero throughout the degeneration.  Only when identifying the individual
middle branch do we reverse its first index. Its other two indices are swapped.
-/

noncomputable section

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

/-- The second input length in the tripling construction. -/
def triplingWidth (a h : ℕ) : ℕ := 3 * h + a - 1

/-- The middle interval of the second input has weight one. -/
def triplingYWeight (a h y : ℕ) : ℤ :=
  if h ≤ y ∧ y < 2 * h + a - 1 then 1 else 0

/-- The middle output-dual interval has weight minus one. -/
def triplingZWeight (a h z : ℕ) : ℤ :=
  if h + a - 1 ≤ z ∧ z < 2 * h + a - 1 then -1 else 0

/-- The three matched pairs of intervals, expressed with exclusive upper bounds. -/
def triplingMatched (a h y z : ℕ) : Prop :=
  (y < h ∧ z < h + a - 1) ∨
  (h ≤ y ∧ y < 2 * h + a - 1 ∧ h + a - 1 ≤ z ∧ z < 2 * h + a - 1) ∨
  (2 * h + a - 1 ≤ y ∧ 2 * h + a - 1 ≤ z)

instance triplingMatched_decidable (a h y z : ℕ) : Decidable (triplingMatched a h y z) := by
  unfold triplingMatched
  infer_instance

/-- No nonzero convolution coefficient has a negative total weight. -/
theorem tripling_weight_nonneg {a h x y z : ℕ}
    (ha : 1 ≤ a) (hx : x < a) (hs : x + y = z) :
    0 ≤ triplingYWeight a h y + triplingZWeight a h z := by
  unfold triplingYWeight triplingZWeight
  split_ifs <;> omega

/-- Precisely the three matched sectors survive in weight zero. -/
theorem tripling_weight_zero_iff {a h x y z : ℕ}
    (ha : 1 ≤ a) (hx : x < a) (hs : x + y = z) :
    triplingYWeight a h y + triplingZWeight a h z = 0 ↔
      triplingMatched a h y z := by
  unfold triplingYWeight triplingZWeight triplingMatched
  split_ifs <;> omega

/-- The simultaneous weight-zero tensor, with one unchanged shared first leg. -/
def triplingGraded (a h : ℕ) :
    Tensor Coeff (Fin a) (Fin (triplingWidth a h)) (Fin (a + triplingWidth a h - 1)) :=
  weightedLimit (polynomialTensor a (triplingWidth a h)) (fun _ => 0)
    (fun y => triplingYWeight a h y.val) (fun z => triplingZWeight a h z.val)

theorem triplingGraded_of_weights (a h : ℕ)
    (x : Fin a) (y : Fin (triplingWidth a h))
    (z : Fin (a + triplingWidth a h - 1))
    (hw : triplingYWeight a h y.val + triplingZWeight a h z.val = 0) :
    triplingGraded a h x y z = polynomialTensor a (triplingWidth a h) x y z := by
  simp [triplingGraded, weightedLimit, hw]

/-- The full coefficient formula includes all vanishing cross-sector terms. -/
theorem triplingGraded_coefficient (a h : ℕ) (ha : 1 ≤ a)
    (x : Fin a) (y : Fin (triplingWidth a h))
    (z : Fin (a + triplingWidth a h - 1)) :
    triplingGraded a h x y z =
      if x.val + y.val = z.val ∧ triplingMatched a h y.val z.val then 1 else 0 := by
  classical
  by_cases hs : x.val + y.val = z.val
  · have hw := tripling_weight_zero_iff (h := h) ha x.isLt hs
    simp [triplingGraded, weightedLimit, polynomialTensor, hs, hw]
  · simp [triplingGraded, weightedLimit, polynomialTensor, hs]

/-- Translate a coordinate into the left second-input sector. -/
def triplingLeftY (a h : ℕ) (ha : 1 ≤ a) (j : Fin h) : Fin (triplingWidth a h) :=
  ⟨j.val, by have hj := j.isLt; dsimp [triplingWidth]; omega⟩

/-- Translate a coordinate into the left output sector. -/
def triplingLeftZ (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (k : Fin (a + h - 1)) : Fin (a + triplingWidth a h - 1) :=
  ⟨k.val, by have hk := k.isLt; dsimp [triplingWidth]; omega⟩

/-- Translate a coordinate into the middle second-input sector. -/
def triplingMiddleY (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (k : Fin (a + h - 1)) : Fin (triplingWidth a h) :=
  ⟨h + k.val, by have hk := k.isLt; dsimp [triplingWidth]; omega⟩

/-- Translate a coordinate into the middle output sector. -/
def triplingMiddleZ (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (j : Fin h) : Fin (a + triplingWidth a h - 1) :=
  ⟨h + a - 1 + j.val, by have hj := j.isLt; dsimp [triplingWidth]; omega⟩

/-- Translate a coordinate into the right second-input sector. -/
def triplingRightY (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (j : Fin h) : Fin (triplingWidth a h) :=
  ⟨2 * h + a - 1 + j.val, by have hj := j.isLt; dsimp [triplingWidth]; omega⟩

/-- Translate a coordinate into the right output sector. -/
def triplingRightZ (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (k : Fin (a + h - 1)) : Fin (a + triplingWidth a h - 1) :=
  ⟨2 * h + a - 1 + k.val, by have hk := k.isLt; dsimp [triplingWidth]; omega⟩

/-- Reversal used only in the middle branch identification. -/
def triplingReverse {a : ℕ} (u : Fin a) : Fin a :=
  ⟨a - 1 - u.val, by have hu := u.isLt; omega⟩

theorem triplingReverse_involutive {a : ℕ} (u : Fin a) :
    triplingReverse (triplingReverse u) = u := by
  apply Fin.ext
  have hu := u.isLt
  dsimp [triplingReverse]
  omega

theorem tripling_left_weights (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (j : Fin h) (k : Fin (a + h - 1)) :
    triplingYWeight a h (triplingLeftY a h ha j).val +
      triplingZWeight a h (triplingLeftZ a h ha hh k).val = 0 := by
  have hj := j.isLt
  have hk := k.isLt
  dsimp [triplingYWeight, triplingZWeight, triplingLeftY, triplingLeftZ]
  split_ifs <;> omega

theorem tripling_middle_weights (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (k : Fin (a + h - 1)) (j : Fin h) :
    triplingYWeight a h (triplingMiddleY a h ha hh k).val +
      triplingZWeight a h (triplingMiddleZ a h ha hh j).val = 0 := by
  have hj := j.isLt
  have hk := k.isLt
  dsimp [triplingYWeight, triplingZWeight, triplingMiddleY, triplingMiddleZ]
  split_ifs <;> omega

theorem tripling_right_weights (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (j : Fin h) (k : Fin (a + h - 1)) :
    triplingYWeight a h (triplingRightY a h ha hh j).val +
      triplingZWeight a h (triplingRightZ a h ha hh k).val = 0 := by
  dsimp [triplingYWeight, triplingZWeight, triplingRightY, triplingRightZ]
  split_ifs <;> omega

/-- The left branch is exactly polynomial multiplication of lengths `a,h`. -/
theorem tripling_left_coefficient (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (j : Fin h) (k : Fin (a + h - 1)) :
    triplingGraded a h x (triplingLeftY a h ha j) (triplingLeftZ a h ha hh k) =
      polynomialTensor a h x j k := by
  rw [triplingGraded_of_weights a h x _ _ (tripling_left_weights a h ha hh j k)]
  rfl

/-- The right branch is the same tensor after translations on the last two legs. -/
theorem tripling_right_coefficient (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (j : Fin h) (k : Fin (a + h - 1)) :
    triplingGraded a h x (triplingRightY a h ha hh j) (triplingRightZ a h ha hh k) =
      polynomialTensor a h x j k := by
  rw [triplingGraded_of_weights a h x _ _ (tripling_right_weights a h ha hh j k)]
  have hs : x.val + (2 * h + a - 1 + j.val) = 2 * h + a - 1 + k.val ↔
      x.val + j.val = k.val := by omega
  simp only [polynomialTensor, triplingRightY, triplingRightZ, hs]

/-- In the middle branch the second and third tensor legs are exchanged, and
the first basis is reversed.  This identity does not reverse the first basis
of either outer branch or of the whole simultaneous degeneration. -/
theorem tripling_middle_coefficient (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (u : Fin a) (k : Fin (a + h - 1)) (j : Fin h) :
    triplingGraded a h (triplingReverse u)
      (triplingMiddleY a h ha hh k) (triplingMiddleZ a h ha hh j) =
      polynomialTensor a h u j k := by
  rw [triplingGraded_of_weights a h (triplingReverse u) _ _
    (tripling_middle_weights a h ha hh k j)]
  have hu := u.isLt
  have hs : a - 1 - u.val + (h + k.val) = h + a - 1 + j.val ↔
      u.val + j.val = k.val := by omega
  simp only [polynomialTensor, triplingReverse, triplingMiddleY, triplingMiddleZ, hs]

/-- The three complete second-input sectors, before forgetting their labels. -/
abbrev TriplingY (a h : ℕ) := Fin h ⊕ (Fin (a + h - 1) ⊕ Fin h)

/-- The corresponding complete output sectors. -/
abbrev TriplingZ (a h : ℕ) := Fin (a + h - 1) ⊕ (Fin h ⊕ Fin (a + h - 1))

def triplingYMap (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    TriplingY a h → Fin (triplingWidth a h)
  | .inl j => triplingLeftY a h ha j
  | .inr (.inl k) => triplingMiddleY a h ha hh k
  | .inr (.inr j) => triplingRightY a h ha hh j

def triplingZMap (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    TriplingZ a h → Fin (a + triplingWidth a h - 1)
  | .inl k => triplingLeftZ a h ha hh k
  | .inr (.inl j) => triplingMiddleZ a h ha hh j
  | .inr (.inr k) => triplingRightZ a h ha hh k

theorem triplingYMap_injective (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Function.Injective (triplingYMap a h ha hh) := by
  intro u v he
  rcases u with j | (k | j) <;> rcases v with j' | (k' | j')
  all_goals
    have hv := congrArg Fin.val he
    simp only [triplingYMap, triplingLeftY, triplingMiddleY, triplingRightY] at hv
    first
    | (exfalso; omega)
    | (simp only [Sum.inl.injEq, Sum.inr.injEq]; apply Fin.ext; omega)

theorem triplingZMap_injective (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Function.Injective (triplingZMap a h ha hh) := by
  intro u v he
  rcases u with k | (j | k) <;> rcases v with k' | (j' | k')
  all_goals
    have hv := congrArg Fin.val he
    simp only [triplingZMap, triplingLeftZ, triplingMiddleZ, triplingRightZ] at hv
    first
    | (exfalso; omega)
    | (simp only [Sum.inl.injEq, Sum.inr.injEq]; apply Fin.ext; omega)

/-- All second-input coordinates occur in exactly one sector. -/
theorem triplingYMap_surjective (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Function.Surjective (triplingYMap a h ha hh) := by
  intro y
  have hy := y.isLt
  dsimp [triplingWidth] at hy
  by_cases hl : y.val < h
  · refine ⟨.inl ⟨y.val, hl⟩, ?_⟩
    apply Fin.ext
    rfl
  · by_cases hm : y.val < 2 * h + a - 1
    · refine ⟨.inr (.inl ⟨y.val - h, by omega⟩), ?_⟩
      apply Fin.ext
      dsimp [triplingYMap, triplingMiddleY]
      omega
    · refine ⟨.inr (.inr ⟨y.val - (2 * h + a - 1), by omega⟩), ?_⟩
      apply Fin.ext
      dsimp [triplingYMap, triplingRightY]
      omega

/-- All output coordinates occur in exactly one corresponding sector. -/
theorem triplingZMap_surjective (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Function.Surjective (triplingZMap a h ha hh) := by
  intro z
  have hz := z.isLt
  dsimp [triplingWidth] at hz
  by_cases hl : z.val < h + a - 1
  · refine ⟨.inl ⟨z.val, by omega⟩, ?_⟩
    apply Fin.ext
    rfl
  · by_cases hm : z.val < 2 * h + a - 1
    · refine ⟨.inr (.inl ⟨z.val - (h + a - 1), by omega⟩), ?_⟩
      apply Fin.ext
      dsimp [triplingZMap, triplingMiddleZ]
      omega
    · refine ⟨.inr (.inr ⟨z.val - (2 * h + a - 1), by omega⟩), ?_⟩
      apply Fin.ext
      dsimp [triplingZMap, triplingRightZ]
      omega

/-- A single simultaneous second-input basis equivalence. -/
def triplingYEquiv (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    TriplingY a h ≃ Fin (triplingWidth a h) :=
  Equiv.ofBijective (triplingYMap a h ha hh)
    ⟨triplingYMap_injective a h ha hh, triplingYMap_surjective a h ha hh⟩

/-- A single simultaneous output basis equivalence. -/
def triplingZEquiv (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    TriplingZ a h ≃ Fin (a + triplingWidth a h - 1) :=
  Equiv.ofBijective (triplingZMap a h ha hh)
    ⟨triplingZMap_injective a h ha hh, triplingZMap_surjective a h ha hh⟩

/-- The actual common-first-input assembly.  Its middle summand, in the same
first-input coordinates as the outer summands, has reversed first coefficients.
Every cross-sector coefficient is zero. -/
def triplingSectorTensor (a h : ℕ) : Tensor Coeff (Fin a) (TriplingY a h) (TriplingZ a h)
  | x, .inl j, .inl k => polynomialTensor a h x j k
  | x, .inr (.inl k), .inr (.inl j) => polynomialTensor a h (triplingReverse x) j k
  | x, .inr (.inr j), .inr (.inr k) => polynomialTensor a h x j k
  | _, _, _ => 0

/-- Reindexing the last two legs by their single complete sector equivalences
gives the full assembled tensor.  The first input is literally unchanged. -/
theorem triplingGraded_sector_assembly (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    (fun x y z => triplingGraded a h x
      (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)) =
        triplingSectorTensor a h := by
  funext x y z
  change triplingGraded a h x (triplingYMap a h ha hh y)
    (triplingZMap a h ha hh z) = triplingSectorTensor a h x y z
  rcases y with j | (k | j) <;> rcases z with k' | (j' | k')
  · exact tripling_left_coefficient a h ha hh x j k'
  · rw [triplingGraded_coefficient a h ha]
    have hj := j.isLt
    have hx := x.isLt
    have hn : ¬(x.val + (triplingYMap a h ha hh (.inl j)).val =
        (triplingZMap a h ha hh (.inr (.inl j'))).val ∧
      triplingMatched a h (triplingYMap a h ha hh (.inl j)).val
        (triplingZMap a h ha hh (.inr (.inl j'))).val) := by
      dsimp [triplingMatched, triplingYMap, triplingZMap, triplingLeftY,
        triplingMiddleZ]
      omega
    simp only [hn, ite_false, triplingSectorTensor]
  · rw [triplingGraded_coefficient a h ha]
    have hj := j.isLt
    have hx := x.isLt
    have hn : ¬(x.val + (triplingYMap a h ha hh (.inl j)).val =
        (triplingZMap a h ha hh (.inr (.inr k'))).val ∧
      triplingMatched a h (triplingYMap a h ha hh (.inl j)).val
        (triplingZMap a h ha hh (.inr (.inr k'))).val) := by
      dsimp [triplingMatched, triplingYMap, triplingZMap, triplingLeftY,
        triplingRightZ]
      omega
    simp only [hn, ite_false, triplingSectorTensor]
  · rw [triplingGraded_coefficient a h ha]
    have hk := k.isLt
    have hk' := k'.isLt
    have hn : ¬(x.val + (triplingYMap a h ha hh (.inr (.inl k))).val =
        (triplingZMap a h ha hh (.inl k')).val ∧
      triplingMatched a h (triplingYMap a h ha hh (.inr (.inl k))).val
        (triplingZMap a h ha hh (.inl k')).val) := by
      dsimp [triplingMatched, triplingYMap, triplingZMap, triplingMiddleY,
        triplingLeftZ]
      omega
    simp only [hn, ite_false, triplingSectorTensor]
  · simpa only [triplingReverse_involutive, triplingYMap, triplingZMap,
      triplingSectorTensor] using
      tripling_middle_coefficient a h ha hh (triplingReverse x) k j'
  · rw [triplingGraded_coefficient a h ha]
    have hk := k.isLt
    have hn : ¬(x.val + (triplingYMap a h ha hh (.inr (.inl k))).val =
        (triplingZMap a h ha hh (.inr (.inr k'))).val ∧
      triplingMatched a h (triplingYMap a h ha hh (.inr (.inl k))).val
        (triplingZMap a h ha hh (.inr (.inr k'))).val) := by
      dsimp [triplingMatched, triplingYMap, triplingZMap, triplingMiddleY,
        triplingRightZ]
      omega
    simp only [hn, ite_false, triplingSectorTensor]
  · rw [triplingGraded_coefficient a h ha]
    have hk' := k'.isLt
    have hn : ¬(x.val + (triplingYMap a h ha hh (.inr (.inr j))).val =
        (triplingZMap a h ha hh (.inl k')).val ∧
      triplingMatched a h (triplingYMap a h ha hh (.inr (.inr j))).val
        (triplingZMap a h ha hh (.inl k')).val) := by
      dsimp [triplingMatched, triplingYMap, triplingZMap, triplingRightY,
        triplingLeftZ]
      omega
    simp only [hn, ite_false, triplingSectorTensor]
  · rw [triplingGraded_coefficient a h ha]
    have hj' := j'.isLt
    have hn : ¬(x.val + (triplingYMap a h ha hh (.inr (.inr j))).val =
        (triplingZMap a h ha hh (.inr (.inl j'))).val ∧
      triplingMatched a h (triplingYMap a h ha hh (.inr (.inr j))).val
        (triplingZMap a h ha hh (.inr (.inl j'))).val) := by
      dsimp [triplingMatched, triplingYMap, triplingZMap, triplingRightY,
        triplingMiddleZ]
      omega
    simp only [hn, ite_false, triplingSectorTensor]
  · exact tripling_right_coefficient a h ha hh x j k'

end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# The polynomial witness for the three-sector degeneration

Every coefficient has degree at most one.  Its constant coefficient is the
entire shared-first-input sector assembly.  At each nonzero parameter the
evaluated tensor is an actual restriction of the original polynomial tensor.
These explicit facts support interpolation without assuming that an arbitrary
tensor character preserves topological limits.
-/

noncomputable section

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper

/-- The same family as the diagonal degeneration, expressed in the complete
sector bases on the last two legs.  The first input is unchanged. -/
def triplingPolynomialFamily (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Tensor (Polynomial Coeff) (Fin a) (TriplingY a h) (TriplingZ a h) :=
  Tensor.pullback id (triplingYEquiv a h ha hh) (triplingZEquiv a h ha hh)
    (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val))

private theorem tripling_source_weights_nonneg (a h : ℕ) (ha : 1 ≤ a)
    (x : Fin a) (y : Fin (triplingWidth a h))
    (z : Fin (a + triplingWidth a h - 1))
    (hc : polynomialTensor a (triplingWidth a h) x y z ≠ 0) :
    0 ≤ (0 : ℤ) + triplingYWeight a h y.val + triplingZWeight a h z.val := by
  have hs : x.val + y.val = z.val := by
    by_contra hn
    exact hc (by simp [polynomialTensor, hn])
  simpa using tripling_weight_nonneg ha x.isLt hs

private theorem tripling_weights_toNat_le_one (a h y z : ℕ) :
    ((0 : ℤ) + triplingYWeight a h y + triplingZWeight a h z).toNat ≤ 1 := by
  unfold triplingYWeight triplingZWeight
  split_ifs <;> decide

/-- The constant coefficient retains all three branches, including their
vanishing cross-sector coefficients, in one shared first-input basis. -/
theorem triplingPolynomialFamily_coeff_zero (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (y : TriplingY a h) (z : TriplingZ a h) :
    (triplingPolynomialFamily a h ha hh x y z).coeff 0 = triplingSectorTensor a h x y z := by
  change (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val) x
      (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)).coeff 0 = _
  rw [weightedPolynomial_coeff_zero _ _ _ _ (tripling_source_weights_nonneg a h ha)]
  exact congrFun (congrFun (congrFun (triplingGraded_sector_assembly a h ha hh) x) y) z

/-- There is no growing or unspecified approximation degree: every coordinate
of this explicit family has degree at most one. -/
theorem triplingPolynomialFamily_degree_le (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (y : TriplingY a h) (z : TriplingZ a h) :
    (triplingPolynomialFamily a h ha hh x y z).degree ≤ (1 : ℕ) := by
  exact weightedPolynomial_degree_le (polynomialTensor a (triplingWidth a h))
    (fun _ => 0) (fun y => triplingYWeight a h y.val)
    (fun z => triplingZWeight a h z.val) (D := 1)
    (fun _ y z _ => tripling_weights_toNat_le_one a h y.val z.val)
    x (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)

/-- Every nonzero evaluation is an exact restriction of the original source
tensor. The sector reindexing is one fixed pair of local maps, with identity
on the common first input, after the diagonal maps. -/
theorem triplingPolynomialFamily_eval_mem_restrictionOrbit
    (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) {t : Coeff} (ht : t ≠ 0) :
    (fun x y z => (triplingPolynomialFamily a h ha hh x y z).eval t) ∈
      LocalTensor.orbit (polynomialTensor a (triplingWidth a h)) := by
  classical
  let E : Tensor Coeff (Fin a) (Fin (triplingWidth a h))
      (Fin (a + triplingWidth a h - 1)) :=
    fun x y z => (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val) x y z).eval t
  have hE : E ∈ LocalTensor.orbit (polynomialTensor a (triplingWidth a h)) :=
    weightedPolynomial_eval_mem_restrictionOrbit _ _ _ _
      (tripling_source_weights_nonneg a h ha) ht
  have hr := LocalTensor.restrict_mem hE
    (fun (x' x : Fin a) => if x = x' then (1 : Coeff) else 0)
    (fun (y' : TriplingY a h) (y : Fin (triplingWidth a h)) =>
      if y = triplingYEquiv a h ha hh y' then (1 : Coeff) else 0)
    (fun (z' : TriplingZ a h) (z : Fin (a + triplingWidth a h - 1)) =>
      if z = triplingZEquiv a h ha hh z' then (1 : Coeff) else 0)
  have hp : Tensor.pullback (id : Fin a → Fin a)
      (triplingYEquiv a h ha hh) (triplingZEquiv a h ha hh) E =
      (fun x y z => (triplingPolynomialFamily a h ha hh x y z).eval t) := rfl
  rw [Tensor.pullback_eq_restrict] at hp
  simp only [id_eq] at hp
  rw [hp] at hr
  exact hr

end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# Character bounds from the two explicit polynomial families

Both inequalities use the actual finite-degree restriction witnesses.  In
the determinant case the two-dimensional pairing is explicitly charged.
-/

noncomputable section

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

theorem binaryDotTensor_class : ofTensor binaryDotTensor = dotX 2 := by
  have heq : Tensor.pullback (Equiv.refl Unit) finTwoEquiv finTwoEquiv
      binaryDotTensor = CoefficientTensor.dotXCoeff 2 := by
    funext x y z
    simp [Tensor.pullback, binaryDotTensor, CoefficientTensor.dotXCoeff]
  change ofTensor binaryDotTensor = ofTensor (CoefficientTensor.dotXCoeff 2)
  rw [← heq]
  exact (ofTensor_pullback_equiv _ _ _ _).symm

theorem Character.determinant_graded_le (f : Character) (a b : ℕ) :
    (f (ofTensor (determinantGradedTensor a b)) : ℝ) ≤
      (2 : ℝ) ^ f.pX * (f (ofTensor (polynomialTensor (a + 1) (b + 2))) : ℝ) := by
  have h := f.polynomial_constant_le
    (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor)
    (determinantGradedTensor a b) (determinantPolynomialFamily a b) 1
    (fun i y z => congrFun (congrFun (congrFun
      (determinantPolynomialFamily_coeff_zero a b) i) y) z)
    (determinantPolynomialFamily_degree_le a b)
    (fun t ht => determinantPolynomialFamily_eval_mem_restrictionOrbit a b ht)
  rw [← ofTensor_mul, Character.map_mul, binaryDotTensor_class] at h
  have hr : (f (ofTensor (determinantGradedTensor a b)) : ℝ) ≤
      (f (ofTensor (polynomialTensor (a + 1) (b + 2))) : ℝ) * f.dotXValue 2 := by
    exact_mod_cast h
  rw [f.dotXValue_eq_rpow 2 (by decide), mul_comm] at hr
  exact hr

theorem Character.tripling_graded_le (f : Character) (a h : ℕ)
    (ha : 1 ≤ a) (hh : 1 ≤ h) :
    (f (ofTensor (triplingSectorTensor a h)) : ℝ) ≤
      (f (ofTensor (polynomialTensor a (3 * h + a - 1))) : ℝ) := by
  have hbound := f.polynomial_constant_le
    (polynomialTensor a (triplingWidth a h)) (triplingSectorTensor a h)
    (triplingPolynomialFamily a h ha hh) 1
    (triplingPolynomialFamily_coeff_zero a h ha hh)
    (triplingPolynomialFamily_degree_le a h ha hh)
    (fun t ht => triplingPolynomialFamily_eval_mem_restrictionOrbit a h ha hh ht)
  exact_mod_cast hbound

end Unification.OmegaNetworks.Circuit.Upper.TensorClass
