-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceClasses
import Unification.OmegaNetworks.PriceSupport
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

/-!
# First-leg coefficient flattening

The invariant is the matrix rank of the actual coefficient array, with the
second and third coordinates paired into its rows. Local tensor restrictions
act by matrix multiplication on both sides. This invariant, unlike ordinary
tensor rank, is additive on full heterogeneous direct sums.
-/

noncomputable section

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper
namespace CoefficientTensor

variable {X Y Z U V W : Type*}

/-- Pair the last two legs. The first leg indexes matrix columns. -/
def firstFlattening (T : Tensor Coeff X Y Z) : Matrix (Y × Z) X Coeff :=
  fun yz x => T x yz.1 yz.2

/-- The finite dimension of the space spanned by the first-leg slices. -/
def flatteningRank [Fintype X] (T : Tensor Coeff X Y Z) : ℕ :=
  (firstFlattening T).rank

theorem firstFlattening_restrict [Fintype X] [Fintype Y] [Fintype Z]
    (a : U → X → Coeff) (b : V → Y → Coeff) (c : W → Z → Coeff)
    (T : Tensor Coeff X Y Z) :
    firstFlattening (Tensor.restrict a b c T) =
      (show Matrix (V × W) (Y × Z) Coeff from
        fun vw yz => b vw.1 yz.1 * c vw.2 yz.2) * firstFlattening T *
        Matrix.transpose a := by
  funext vw u
  change (∑ x, ∑ y, ∑ z, a u x * b vw.1 y * c vw.2 z * T x y z) =
    ∑ x, (∑ yz : Y × Z, (b vw.1 yz.1 * c vw.2 yz.2) * T x yz.1 yz.2) * a u x
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem flatteningRank_mono [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor Coeff X Y Z} {S : Tensor Coeff U V W} (h : Restricts T S) :
    flatteningRank S ≤ flatteningRank T := by
  rcases h with ⟨a, b, c, rfl⟩
  unfold flatteningRank
  rw [firstFlattening_restrict]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem flatteningRank_le_card [Fintype X] (T : Tensor Coeff X Y Z) :
    flatteningRank T ≤ Fintype.card X :=
  Matrix.rank_le_card_width _

/-- An identity minor certifies a lower bound directly from coefficients. -/
theorem card_le_flatteningRank_of_identity [Fintype X]
    {I : Type*} [Fintype I] [DecidableEq I]
    (T : Tensor Coeff X Y Z) (rows : I → Y × Z) (cols : I → X)
    (hidentity : ∀ i j, T (cols j) (rows i).1 (rows i).2 =
      if i = j then 1 else 0) :
    Fintype.card I ≤ flatteningRank T := by
  have heq : (firstFlattening T).submatrix rows cols = (1 : Matrix I I Coeff) := by
    funext i j
    exact hidentity i j
  have h := Matrix.rank_submatrix_le (firstFlattening T) rows cols
  rw [heq, Matrix.rank_one] at h
  exact h

@[simp] theorem flatteningRank_natTensor (n : ℕ) :
    flatteningRank (natTensor n) = n := by
  classical
  apply Nat.le_antisymm
  · simpa only [Fintype.card_fin] using flatteningRank_le_card (natTensor n)
  · have h := card_le_flatteningRank_of_identity (natTensor n)
      (fun i : Fin n => (i, i)) id (by
        intro i j
        simp [natTensor, eq_comm])
    simpa only [Fintype.card_fin] using h

/-- Flattening rank is bounded by every actual rank-one decomposition. -/
theorem flatteningRank_le_of_rankAtMost [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor Coeff X Y Z} {r : ℕ} (h : Tensor.RankAtMost T r) :
    flatteningRank T ≤ r := by
  have h' := flatteningRank_mono ((rankAtMost_iff_natTensor_restricts T r).mp h)
  simpa only [flatteningRank_natTensor] using h'

theorem flatteningRank_le_rank [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor Coeff X Y Z) : flatteningRank T ≤ rank T :=
  flatteningRank_le_of_rankAtMost (rank_spec T)

end CoefficientTensor

namespace TensorRep

def flatteningRank (T : TensorRep) : ℕ := CoefficientTensor.flatteningRank T.coeff

theorem Restricts.flatteningRank_le {A B : TensorRep} (h : Restricts A B) :
    flatteningRank B ≤ flatteningRank A :=
  CoefficientTensor.flatteningRank_mono h

theorem Equivalent.flatteningRank_eq {A B : TensorRep} (h : Equivalent A B) :
    flatteningRank A = flatteningRank B :=
  Nat.le_antisymm h.2.flatteningRank_le h.1.flatteningRank_le

end TensorRep

namespace TensorClass

/-- Actual first-leg matrix rank, invariant under mutual tensor restriction. -/
def flatteningRank : TensorClass → ℕ :=
  Quotient.lift TensorRep.flatteningRank (fun _ _ h => h.flatteningRank_eq)

theorem flatteningRank_mono {A B : TensorClass} (h : A ≤ B) :
    flatteningRank A ≤ flatteningRank B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.flatteningRank_le h

theorem flatteningRank_ofTensor {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor Coeff X Y Z) :
    flatteningRank (ofTensor T) = CoefficientTensor.flatteningRank T := by
  apply Nat.le_antisymm
  · exact CoefficientTensor.flatteningRank_mono (TensorRep.restricts_ofTensor T)
  · exact CoefficientTensor.flatteningRank_mono (TensorRep.ofTensor_restricts T)

theorem flatteningRank_le_rank (T : TensorClass) : flatteningRank T ≤ rank T := by
  induction T using Quotient.inductionOn with | h T =>
    exact CoefficientTensor.flatteningRank_le_rank T.coeff

end TensorClass
end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-! The actual additive flattening invariant on the concrete tensor semiring. -/

open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass

@[simp] theorem flatteningRank_natCast (n : ℕ) : flatteningRank (n : TensorClass) = n := by
  rw [natCast_eq_ofTensor_natTensor, flatteningRank_ofTensor,
    CoefficientTensor.flatteningRank_natTensor]

@[simp] theorem rank_natCast (n : ℕ) : rank (n : TensorClass) = n := by
  apply Nat.le_antisymm
  · rw [natCast_eq_ofTensor_natTensor, rank_ofTensor]
    exact (CoefficientTensor.rank_le_iff _ _).mpr
      (CoefficientTensor.rankAtMost_natTensor n)
  · simpa only [flatteningRank_natCast] using
      flatteningRank_le_rank (n : TensorClass)

end Unification.OmegaNetworks.Circuit.Upper.TensorClass

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# The three auxiliary pairings as actual tensor classes

The singleton leg is named in each pairing. Dimension comparisons select
coordinates, multiplication pairs coordinates, and the product of the three
orientations is the square matrix multiplication tensor.
-/

open scoped BigOperators
open Unification.OmegaNetworks.Triples

namespace Unification.OmegaNetworks.Circuit.Upper
namespace CoefficientTensor

def dotXCoeff (n : ℕ) : Tensor Coeff Unit (Fin n) (Fin n) :=
  fun _ y z => if y = z then 1 else 0

def dotYCoeff (n : ℕ) : Tensor Coeff (Fin n) Unit (Fin n) :=
  fun x _ z => if x = z then 1 else 0

def dotZCoeff (n : ℕ) : Tensor Coeff (Fin n) (Fin n) Unit :=
  fun x y _ => if x = y then 1 else 0

theorem dotX_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotXCoeff n) (dotXCoeff m) := by
  have hp := Restricts.pullback (dotXCoeff n) id (Fin.castLE h) (Fin.castLE h)
  have heq : Tensor.pullback id (Fin.castLE h) (Fin.castLE h) (dotXCoeff n) =
      dotXCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotXCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotY_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotYCoeff n) (dotYCoeff m) := by
  have hp := Restricts.pullback (dotYCoeff n) (Fin.castLE h) id (Fin.castLE h)
  have heq : Tensor.pullback (Fin.castLE h) id (Fin.castLE h) (dotYCoeff n) =
      dotYCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotYCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotZ_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotZCoeff n) (dotZCoeff m) := by
  have hp := Restricts.pullback (dotZCoeff n) (Fin.castLE h) (Fin.castLE h) id
  have heq : Tensor.pullback (Fin.castLE h) (Fin.castLE h) id (dotZCoeff n) =
      dotZCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotZCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotX_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotXCoeff n) n := by
  refine ⟨fun _ _ => 1, fun i y => if i = y then 1 else 0,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  simp [dotXCoeff, Tensor.rankOne, mul_ite, eq_comm]

theorem dotY_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotYCoeff n) n := by
  refine ⟨fun i x => if i = x then 1 else 0, fun _ _ => 1,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  simp [dotYCoeff, Tensor.rankOne, mul_ite, eq_comm]

theorem dotZ_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotZCoeff n) n := by
  refine ⟨fun i x => if i = x then 1 else 0,
    fun i y => if i = y then 1 else 0, fun _ _ => 1, ?_⟩
  funext x y z
  simp [dotZCoeff, Tensor.rankOne, mul_ite, eq_comm]

def dotUnitProduct : (Unit × Unit) ≃ Unit where
  toFun _ := ()
  invFun _ := ((), ())
  left_inv x := by rcases x with ⟨⟨⟩, ⟨⟩⟩; rfl
  right_inv x := by cases x; rfl

theorem dotX_product_pullback (m n : ℕ) :
    Tensor.pullback dotUnitProduct
      (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)) finProdFinEquiv
      (dotXCoeff (m * n)) = Tensor.product (dotXCoeff m) (dotXCoeff n) := by
  funext x y z
  rcases y with ⟨y₁, y₂⟩
  rcases z with ⟨z₁, z₂⟩
  by_cases h₁ : y₁ = z₁ <;> by_cases h₂ : y₂ = z₂ <;>
    simp [Tensor.pullback, dotXCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

theorem dotY_product_pullback (m n : ℕ) :
    Tensor.pullback (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      dotUnitProduct finProdFinEquiv (dotYCoeff (m * n)) =
      Tensor.product (dotYCoeff m) (dotYCoeff n) := by
  funext x y z
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  by_cases h₁ : x₁ = z₁ <;> by_cases h₂ : x₂ = z₂ <;>
    simp [Tensor.pullback, dotYCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

theorem dotZ_product_pullback (m n : ℕ) :
    Tensor.pullback (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      finProdFinEquiv dotUnitProduct (dotZCoeff (m * n)) =
      Tensor.product (dotZCoeff m) (dotZCoeff n) := by
  funext x y z
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;>
    simp [Tensor.pullback, dotZCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

end CoefficientTensor

namespace TensorClass

noncomputable def dotX (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotXCoeff n)
noncomputable def dotY (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotYCoeff n)
noncomputable def dotZ (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotZCoeff n)

theorem dotX_mono {m n : ℕ} (h : m ≤ n) : dotX m ≤ dotX n :=
  ofTensor_le (CoefficientTensor.dotX_restricts_of_le h)

theorem dotY_mono {m n : ℕ} (h : m ≤ n) : dotY m ≤ dotY n :=
  ofTensor_le (CoefficientTensor.dotY_restricts_of_le h)

theorem dotZ_mono {m n : ℕ} (h : m ≤ n) : dotZ m ≤ dotZ n :=
  ofTensor_le (CoefficientTensor.dotZ_restricts_of_le h)

theorem rank_dotX_le (n : ℕ) : rank (dotX n) ≤ n := by
  rw [dotX, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotX_rankAtMost n)

theorem rank_dotY_le (n : ℕ) : rank (dotY n) ≤ n := by
  rw [dotY, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotY_rankAtMost n)

theorem rank_dotZ_le (n : ℕ) : rank (dotZ n) ≤ n := by
  rw [dotZ, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotZ_rankAtMost n)

theorem dotX_mul (m n : ℕ) : dotX m * dotX n = dotX (m * n) := by
  unfold dotX
  rw [ofTensor_mul, ← CoefficientTensor.dotX_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem dotY_mul (m n : ℕ) : dotY m * dotY n = dotY (m * n) := by
  unfold dotY
  rw [ofTensor_mul, ← CoefficientTensor.dotY_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem dotZ_mul (m n : ℕ) : dotZ m * dotZ n = dotZ (m * n) := by
  unfold dotZ
  rw [ofTensor_mul, ← CoefficientTensor.dotZ_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

@[simp] theorem dotX_one : dotX 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback u e e unitTensor = CoefficientTensor.dotXCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotXCoeff, Subsingleton.elim y z]
  change ofTensor (CoefficientTensor.dotXCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ u e e

@[simp] theorem dotY_one : dotY 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback e u e unitTensor = CoefficientTensor.dotYCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotYCoeff, Subsingleton.elim x z]
  change ofTensor (CoefficientTensor.dotYCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e u e

@[simp] theorem dotZ_one : dotZ 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback e e u unitTensor = CoefficientTensor.dotZCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotZCoeff, Subsingleton.elim x y]
  change ofTensor (CoefficientTensor.dotZCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e e u

theorem one_le_dotX {n : ℕ} (hn : 0 < n) : 1 ≤ dotX n := by
  simpa only [dotX_one] using dotX_mono (Nat.succ_le_iff.mpr hn)

theorem one_le_dotY {n : ℕ} (hn : 0 < n) : 1 ≤ dotY n := by
  simpa only [dotY_one] using dotY_mono (Nat.succ_le_iff.mpr hn)

theorem one_le_dotZ {n : ℕ} (hn : 0 < n) : 1 ≤ dotZ n := by
  simpa only [dotZ_one] using dotZ_mono (Nat.succ_le_iff.mpr hn)

namespace Character

theorem dotX_le (f : Character) (n : ℕ) : f (dotX n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotX_le n))

theorem dotY_le (f : Character) (n : ℕ) : f (dotY n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotY_le n))

theorem dotZ_le (f : Character) (n : ℕ) : f (dotZ n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotZ_le n))

theorem one_le_dotX (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotX n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotX hn)

theorem one_le_dotY (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotY n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotY hn)

theorem one_le_dotZ (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotZ n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotZ hn)

noncomputable def dotXValue (f : Character) (n : ℕ) : ℝ := f (dotX n)
noncomputable def dotYValue (f : Character) (n : ℕ) : ℝ := f (dotY n)
noncomputable def dotZValue (f : Character) (n : ℕ) : ℝ := f (dotZ n)

theorem dotXValue_le (f : Character) (n : ℕ) : f.dotXValue n ≤ n := by
  exact_mod_cast f.dotX_le n

theorem dotYValue_le (f : Character) (n : ℕ) : f.dotYValue n ≤ n := by
  exact_mod_cast f.dotY_le n

theorem dotZValue_le (f : Character) (n : ℕ) : f.dotZValue n ≤ n := by
  exact_mod_cast f.dotZ_le n

theorem one_le_dotXValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotXValue n := by
  exact_mod_cast f.one_le_dotX hn

theorem one_le_dotYValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotYValue n := by
  exact_mod_cast f.one_le_dotY hn

theorem one_le_dotZValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotZValue n := by
  exact_mod_cast f.one_le_dotZ hn

theorem dotXValue_mono (f : Character) : Monotone f.dotXValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotX_mono h)

theorem dotYValue_mono (f : Character) : Monotone f.dotYValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotY_mono h)

theorem dotZValue_mono (f : Character) : Monotone f.dotZValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotZ_mono h)

theorem dotXValue_mul (f : Character) (m n : ℕ) :
    f.dotXValue (m * n) = f.dotXValue m * f.dotXValue n := by
  simp only [dotXValue, ← dotX_mul, map_mul, NNReal.coe_mul]

theorem dotYValue_mul (f : Character) (m n : ℕ) :
    f.dotYValue (m * n) = f.dotYValue m * f.dotYValue n := by
  simp only [dotYValue, ← dotY_mul, map_mul, NNReal.coe_mul]

theorem dotZValue_mul (f : Character) (m n : ℕ) :
    f.dotZValue (m * n) = f.dotZValue m * f.dotZValue n := by
  simp only [dotZValue, ← dotZ_mul, map_mul, NNReal.coe_mul]

end Character

end TensorClass
end Unification.OmegaNetworks.Circuit.Upper

open Unification.OmegaNetworks.Circuit Unification.OmegaNetworks.States

noncomputable section

/-!
# Character exponents of the auxiliary pairings

The power laws follow from the actual coordinate restrictions and product
identities. Their exponents are constructed here, rather than supplied as
assumptions about a character.
-/

namespace Unification.OmegaNetworks.Circuit.Upper.TensorClass.Character

theorem exists_dotX_power (f : Character) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → f.dotXValue n = (n : ℝ) ^ p := by
  apply States.exists_power_of_monotone_multiplicative f.dotXValue
  · intro m n hm hn
    exact f.dotXValue_mul m n
  · intro m n hm hmn
    exact f.dotXValue_mono hmn
  · intro n hn
    exact ⟨f.one_le_dotXValue (Nat.lt_of_lt_of_le Nat.zero_lt_one hn),
      f.dotXValue_le n⟩

theorem exists_dotY_power (f : Character) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → f.dotYValue n = (n : ℝ) ^ p := by
  apply States.exists_power_of_monotone_multiplicative f.dotYValue
  · intro m n hm hn
    exact f.dotYValue_mul m n
  · intro m n hm hmn
    exact f.dotYValue_mono hmn
  · intro n hn
    exact ⟨f.one_le_dotYValue (Nat.lt_of_lt_of_le Nat.zero_lt_one hn),
      f.dotYValue_le n⟩

theorem exists_dotZ_power (f : Character) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → f.dotZValue n = (n : ℝ) ^ p := by
  apply States.exists_power_of_monotone_multiplicative f.dotZValue
  · intro m n hm hn
    exact f.dotZValue_mul m n
  · intro m n hm hmn
    exact f.dotZValue_mono hmn
  · intro n hn
    exact ⟨f.one_le_dotZValue (Nat.lt_of_lt_of_le Nat.zero_lt_one hn),
      f.dotZValue_le n⟩

noncomputable def pX (f : Character) : ℝ := Classical.choose f.exists_dotX_power
noncomputable def pY (f : Character) : ℝ := Classical.choose f.exists_dotY_power
noncomputable def pZ (f : Character) : ℝ := Classical.choose f.exists_dotZ_power

theorem pX_nonneg (f : Character) : 0 ≤ f.pX :=
  (Classical.choose_spec f.exists_dotX_power).1

theorem pY_nonneg (f : Character) : 0 ≤ f.pY :=
  (Classical.choose_spec f.exists_dotY_power).1

theorem pZ_nonneg (f : Character) : 0 ≤ f.pZ :=
  (Classical.choose_spec f.exists_dotZ_power).1

theorem pX_le_one (f : Character) : f.pX ≤ 1 :=
  (Classical.choose_spec f.exists_dotX_power).2.1

theorem pY_le_one (f : Character) : f.pY ≤ 1 :=
  (Classical.choose_spec f.exists_dotY_power).2.1

theorem pZ_le_one (f : Character) : f.pZ ≤ 1 :=
  (Classical.choose_spec f.exists_dotZ_power).2.1

theorem dotXValue_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    f.dotXValue n = (n : ℝ) ^ f.pX :=
  (Classical.choose_spec f.exists_dotX_power).2.2 n hn

theorem dotYValue_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    f.dotYValue n = (n : ℝ) ^ f.pY :=
  (Classical.choose_spec f.exists_dotY_power).2.2 n hn

theorem dotZValue_eq_rpow (f : Character) (n : ℕ) (hn : 1 ≤ n) :
    f.dotZValue n = (n : ℝ) ^ f.pZ :=
  (Classical.choose_spec f.exists_dotZ_power).2.2 n hn

end Unification.OmegaNetworks.Circuit.Upper.TensorClass.Character

/-!
# From the character estimate to rectangular algorithms

Each pairing belongs to the two legs other than its named leg. Reading
the first two legs as inputs and the third as output gives a rank bound
on the formal product. Ceiling costs at most a factor of two per pairing.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Upper Upper.TensorClass

private def dots (i j k : ℕ) : TensorClass := dotX j * dotY i * dotZ k

private theorem dots_power (i j k t : ℕ) : dots (i ^ t) (j ^ t) (k ^ t) = (dots i j k) ^ t := by
  induction t with
  | zero => simp [dots]
  | succ t ih =>
    rw [pow_succ, pow_succ, pow_succ, pow_succ, ← ih]
    simp only [dots, ← dotX_mul, ← dotY_mul, ← dotZ_mul]
    exact (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)

open Unification.OmegaNetworks.Triples Upper.CoefficientTensor in
private theorem rank_of_dots {i j k r : ℕ} (h : dots i j k ≤ (r : TensorClass)) :
    RankLE Coeff i j k r := by
  have hr := TensorClass.rank_mono h
  rw [rank_natCast, dots, dotX, dotY, dotZ, ofTensor_mul, ofTensor_mul, rank_ofTensor] at hr
  obtain ⟨a, b, c, he⟩ := (CoefficientTensor.rank_le_iff _ _).mp hr
  refine ⟨fun l x => a l (((), x.1), x.2), fun l y => b l ((y.2, ()), y.1),
    fun l z => c l ((z.2, z.1), ()), ?_⟩
  intro x y z
  have hh := congrFun (congrFun (congrFun he (((), x.1), x.2)) ((y.2, ()), y.1)) ((z.2, z.1), ())
  refine hh.symm.trans ?_
  simp [Tensor.product, dotXCoeff, dotYCoeff, dotZCoeff, ite_and]
  grind

private theorem rounded_dot {n : ℕ} (hn : 0 < n) {a p : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (side n a : ℝ) ^ p ≤ 2 * (n : ℝ) ^ (a * p) := by
  calc
    _ ≤ (2 * (n : ℝ) ^ a) ^ p :=
      Real.rpow_le_rpow (by positivity) (side_le hn ha) hp
    _ = (2 : ℝ) ^ p * (n : ℝ) ^ (a * p) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp'

private theorem price_dots (f : Character) {n : ℕ} (hn : 0 < n) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (f (dots (side n a) (side n b) (side n c)) : ℝ) ≤
      8 * (n : ℝ) ^ (b * f.pX + a * f.pY + c * f.pZ) := by
  simp only [dots, Character.map_mul, NNReal.coe_mul]
  change f.dotXValue _ * f.dotYValue _ * f.dotZValue _ ≤ _
  rw [f.dotXValue_eq_rpow _ (side_pos hn b), f.dotYValue_eq_rpow _ (side_pos hn a),
    f.dotZValue_eq_rpow _ (side_pos hn c)]
  have hn₀ : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ (2 * (n : ℝ) ^ (b * f.pX)) * (2 * (n : ℝ) ^ (a * f.pY)) *
        (2 * (n : ℝ) ^ (c * f.pZ)) := by
      gcongr
      · exact rounded_dot hn hb f.pX_nonneg f.pX_le_one
      · exact rounded_dot hn ha f.pY_nonneg f.pY_le_one
      · exact rounded_dot hn hc f.pZ_nonneg f.pZ_le_one
    _ = _ := by rw [Real.rpow_add hn₀, Real.rpow_add hn₀]; ring

theorem exponent_le_of_characters {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : ∀ f : Character, b * f.pX + a * f.pY + c * f.pZ ≤ s) :
    exponent Coeff a b c ≤ s := by
  by_contra! hlt
  obtain ⟨n, r, hn, hlo, hhi⟩ := price_gap hs hlt
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 < (r : ℝ) := (by positivity : 0 ≤ 8 * (n : ℝ) ^ s).trans_lt hlo
  have hne : (r : TensorClass) ≠ 0 := by
    intro he
    have he' := (rank_eq_zero_iff _).mpr he
    rw [rank_natCast] at he'
    exact hr.ne' (by exact_mod_cast he')
  let M := dots (side n a) (side n b) (side n c)
  have hp (g : TensorClass →+* NNReal) (hg : Monotone g) : g M < g (r : TensorClass) := by
    let f : Character := ⟨g, hg⟩
    rw [map_natCast]
    apply NNReal.coe_lt_coe.mp
    calc
      (g M : ℝ) ≤ 8 * (n : ℝ) ^ (b * f.pX + a * f.pY + c * f.pZ) :=
        price_dots f (by omega) ha hb hc
      _ ≤ 8 * (n : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (h f)) (by norm_num)
      _ < (r : ℝ) := hlo
  obtain ⟨C, hC⟩ := Compression.Spectrum.strictComparison
    (fun _ _ _ h => add_mono h le_rfl) (fun _ _ _ h => mul_mono le_rfl h)
    TensorClass.zero_le (fun _ => one_le_of_ne_zero) (fun A => ⟨rank A, le_rank_natCast A⟩) hne hp
  obtain ⟨p, hp', hsave⟩ := absorb_overhead (D := C) hn hr hhi
  have hR : RankLE Coeff ((side n a) ^ p) ((side n b) ^ p) ((side n c) ^ p) (r ^ p * C) := by
    apply rank_of_dots
    rw [dots_power, Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact hC p
  exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hp'
    (hR.cut (side_pow le_rfl p) (side_pow le_rfl p) (side_pow le_rfl p)) hsave)

theorem coeff_discrete
    (h : ∀ (f : Character) (A B C : ℕ), 0 < A → 0 < B → 0 < C →
      4 * (f.pX * B * C + f.pY * A * C + f.pZ * A * B) ≤ ((A : ℝ) + B + C) ^ 2) :
    DiscreteBound Coeff := by
  intro A B C hA hB hC
  apply exponent_le_of_characters (by positivity) (by positivity) (by positivity) (by positivity)
  intro f
  linarith only [h f B C A hB hC hA]

end Unification.OmegaNetworks.Circuit.Rectangle
