import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Unification.Quantum.PartialTrace

/-!
# A finite tripartite system `A ⊗ B ⊗ C`

The index type is `A × B × C = A × (B × C)`. Operators on `AB` act as `L ⊗ 1_C`
(`liftAB`), operators on `BC` as `1_A ⊗ R` (`liftBC`), operators on `B` as
`1_A ⊗ Y ⊗ 1_C` (`liftB`). The partial traces are those of `Unification.Quantum`:
`partialTraceLeft` traces `A` out of `AB` and `partialTraceRight` traces `C` out of `BC`.

The one identity everything rests on is `trace_liftAB_mul_liftBC`:
`Tr_{ABC}((L ⊗ 1)(1 ⊗ R)) = Tr_B(Tr_A L · Tr_C R)`.
-/

namespace Unification.GlobalMarkov

open Matrix Unification.Quantum
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Reassociation `A × (B × C) → (A × B) × C`. -/
abbrev assocAB : A × B × C ≃ (A × B) × C := (Equiv.prodAssoc A B C).symm

/-- `L ⊗ 1_C` on `A × B × C`. -/
def liftAB (C : Type*) [Fintype C] [DecidableEq C] (L : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  (L ⊗ₖ (1 : Matrix C C ℂ)).submatrix assocAB assocAB

/-- `1_A ⊗ R` on `A × B × C`. -/
def liftBC (A : Type*) [Fintype A] [DecidableEq A] (R : Matrix (B × C) (B × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ R

/-- `1_A ⊗ Y` on `A × B`. -/
def onAB (A : Type*) [Fintype A] [DecidableEq A] (Y : Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ Y

/-- `Y ⊗ 1_C` on `B × C`. -/
def onBC (C : Type*) [Fintype C] [DecidableEq C] (Y : Matrix B B ℂ) : Matrix (B × C) (B × C) ℂ :=
  Y ⊗ₖ (1 : Matrix C C ℂ)

/-- `1_A ⊗ Y ⊗ 1_C` on `A × B × C`. -/
def liftB (A C : Type*) [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (Y : Matrix B B ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  liftBC A (onBC C Y)

@[simp] theorem liftAB_apply (L : Matrix (A × B) (A × B) ℂ) (x y : A × B × C) :
    liftAB C L x y = if x.2.2 = y.2.2 then L (x.1, x.2.1) (y.1, y.2.1) else 0 := by
  show L (x.1, x.2.1) (y.1, y.2.1) * (1 : Matrix C C ℂ) x.2.2 y.2.2 = _
  rw [Matrix.one_apply]; split_ifs <;> simp

@[simp] theorem liftBC_apply (R : Matrix (B × C) (B × C) ℂ) (x y : A × B × C) :
    liftBC A R x y = if x.1 = y.1 then R x.2 y.2 else 0 := by
  show (1 : Matrix A A ℂ) x.1 y.1 * R x.2 y.2 = _
  rw [Matrix.one_apply]; split_ifs <;> simp

@[simp] theorem onAB_apply (Y : Matrix B B ℂ) (x y : A × B) :
    onAB A Y x y = if x.1 = y.1 then Y x.2 y.2 else 0 := by
  show (1 : Matrix A A ℂ) x.1 y.1 * Y x.2 y.2 = _
  rw [Matrix.one_apply]; split_ifs <;> simp

@[simp] theorem onBC_apply (Y : Matrix B B ℂ) (x y : B × C) :
    onBC C Y x y = if x.2 = y.2 then Y x.1 y.1 else 0 := by
  show Y x.1 y.1 * (1 : Matrix C C ℂ) x.2 y.2 = _
  rw [Matrix.one_apply]; split_ifs <;> simp

/-! ### Algebra of the lifts -/

theorem liftAB_mul (L L' : Matrix (A × B) (A × B) ℂ) :
    liftAB C L * liftAB C L' = liftAB C (L * L') := by
  unfold liftAB
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem liftAB_one : liftAB C (1 : Matrix (A × B) (A × B) ℂ) = 1 := by
  unfold liftAB
  rw [one_kronecker_one, submatrix_one_equiv]

theorem liftAB_add (L L' : Matrix (A × B) (A × B) ℂ) :
    liftAB C (L + L') = liftAB C L + liftAB C L' := by
  ext x y; by_cases h : x.2.2 = y.2.2 <;> simp [h]

theorem liftAB_sub (L L' : Matrix (A × B) (A × B) ℂ) :
    liftAB C (L - L') = liftAB C L - liftAB C L' := by
  ext x y; by_cases h : x.2.2 = y.2.2 <;> simp [h]

theorem liftAB_smul (c : ℂ) (L : Matrix (A × B) (A × B) ℂ) :
    liftAB C (c • L) = c • liftAB C L := by
  ext x y; by_cases h : x.2.2 = y.2.2 <;> simp [h]

theorem liftAB_conjTranspose (L : Matrix (A × B) (A × B) ℂ) :
    (liftAB C L)ᴴ = liftAB C Lᴴ := by
  unfold liftAB
  rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

theorem liftBC_mul (R R' : Matrix (B × C) (B × C) ℂ) :
    liftBC A R * liftBC A R' = liftBC A (R * R') := by
  unfold liftBC; rw [← mul_kronecker_mul, Matrix.one_mul]

theorem liftBC_one : liftBC A (1 : Matrix (B × C) (B × C) ℂ) = 1 := by
  unfold liftBC; rw [one_kronecker_one]

theorem liftBC_add (R R' : Matrix (B × C) (B × C) ℂ) :
    liftBC A (R + R') = liftBC A R + liftBC A R' := by
  unfold liftBC; rw [kronecker_add]

theorem liftBC_sub (R R' : Matrix (B × C) (B × C) ℂ) :
    liftBC A (R - R') = liftBC A R - liftBC A R' := by
  ext x y; by_cases h : x.1 = y.1 <;> simp [h]

theorem liftBC_smul (c : ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    liftBC A (c • R) = c • liftBC A R := by
  unfold liftBC; rw [kronecker_smul]

theorem liftBC_conjTranspose (R : Matrix (B × C) (B × C) ℂ) :
    (liftBC A R)ᴴ = liftBC A Rᴴ := by
  unfold liftBC; rw [conjTranspose_kronecker, conjTranspose_one]

theorem onAB_mul (Y Y' : Matrix B B ℂ) : onAB A Y * onAB A Y' = onAB A (Y * Y') := by
  unfold onAB; rw [← mul_kronecker_mul, Matrix.one_mul]

theorem onBC_mul (Y Y' : Matrix B B ℂ) : onBC C Y * onBC C Y' = onBC C (Y * Y') := by
  unfold onBC; rw [← mul_kronecker_mul, Matrix.one_mul]

theorem onAB_conjTranspose (Y : Matrix B B ℂ) : (onAB A Y)ᴴ = onAB A Yᴴ := by
  unfold onAB; rw [conjTranspose_kronecker, conjTranspose_one]

theorem onBC_conjTranspose (Y : Matrix B B ℂ) : (onBC C Y)ᴴ = onBC C Yᴴ := by
  unfold onBC; rw [conjTranspose_kronecker, conjTranspose_one]

theorem onAB_one : onAB A (1 : Matrix B B ℂ) = 1 := by unfold onAB; rw [one_kronecker_one]

theorem onBC_one : onBC C (1 : Matrix B B ℂ) = 1 := by unfold onBC; rw [one_kronecker_one]

/-- `1_A ⊗ Y ⊗ 1_C` seen from either side. -/
theorem liftAB_onAB (Y : Matrix B B ℂ) : liftAB C (onAB A Y) = liftB A C Y := by
  ext x y
  simp only [liftAB_apply, onAB_apply, liftB, liftBC_apply, onBC_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2.2 = y.2.2 <;> simp [h1, h2]

theorem liftB_mul (Y Y' : Matrix B B ℂ) : liftB A C Y * liftB A C Y' = liftB A C (Y * Y') := by
  unfold liftB; rw [liftBC_mul, onBC_mul]

theorem liftB_conjTranspose (Y : Matrix B B ℂ) : (liftB A C Y)ᴴ = liftB A C Yᴴ := by
  unfold liftB; rw [liftBC_conjTranspose, onBC_conjTranspose]

theorem liftB_mul_liftAB (Y : Matrix B B ℂ) (L : Matrix (A × B) (A × B) ℂ) :
    liftB A C Y * liftAB C L = liftAB C (onAB A Y * L) := by
  rw [← liftAB_onAB, liftAB_mul]

theorem liftAB_mul_liftB (L : Matrix (A × B) (A × B) ℂ) (Y : Matrix B B ℂ) :
    liftAB C L * liftB A C Y = liftAB C (L * onAB A Y) := by
  rw [← liftAB_onAB, liftAB_mul]

theorem liftBC_mul_liftB (R : Matrix (B × C) (B × C) ℂ) (Y : Matrix B B ℂ) :
    liftBC A R * liftB A C Y = liftBC A (R * onBC C Y) := by
  unfold liftB; rw [liftBC_mul]

theorem liftB_mul_liftBC (Y : Matrix B B ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    liftB A C Y * liftBC A R = liftBC A (onBC C Y * R) := by
  unfold liftB; rw [liftBC_mul]

/-! ### Partial traces -/

/-- `Tr_A`, tracing `A` out of `A × B`. -/
abbrev ptrA (L : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ := partialTraceLeft L

/-- `Tr_C`, tracing `C` out of `B × C`. -/
abbrev ptrC (R : Matrix (B × C) (B × C) ℂ) : Matrix B B ℂ := partialTraceRight R

theorem ptrA_apply (L : Matrix (A × B) (A × B) ℂ) (b b' : B) :
    ptrA L b b' = ∑ a, L (a, b) (a, b') := rfl

theorem ptrC_apply (R : Matrix (B × C) (B × C) ℂ) (b b' : B) :
    ptrC R b b' = ∑ c, R (b, c) (b', c) := rfl

/-- **Key identity.** `Tr_{ABC}((L ⊗ 1_C)(1_A ⊗ R)) = Tr_B(Tr_A L · Tr_C R)`. -/
theorem trace_liftAB_mul_liftBC (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    (liftAB C L * liftBC A R).trace = (ptrA L * ptrC R).trace := by
  rw [trace, trace]
  simp only [diag_apply, Matrix.mul_apply, liftAB_apply, liftBC_apply, ptrA_apply, ptrC_apply,
    Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (∑ a, ∑ c, ∑ b', L (a, b) (a, b') * R (b', c) (b, c)) =
      ∑ a, ∑ b', ∑ c, L (a, b) (a, b') * R (b', c) (b, c) from
    Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem trace_liftBC_mul_liftAB (R : Matrix (B × C) (B × C) ℂ) (L : Matrix (A × B) (A × B) ℂ) :
    (liftBC A R * liftAB C L).trace = (ptrA L * ptrC R).trace := by
  rw [trace_mul_comm, trace_liftAB_mul_liftBC]

theorem ptrA_onAB_mul (Y : Matrix B B ℂ) (L : Matrix (A × B) (A × B) ℂ) :
    ptrA (onAB A Y * L) = Y * ptrA L := by
  ext b b'
  simp only [ptrA_apply, Matrix.mul_apply, onAB_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ptrA_mul_onAB (L : Matrix (A × B) (A × B) ℂ) (Y : Matrix B B ℂ) :
    ptrA (L * onAB A Y) = ptrA L * Y := by
  ext b b'
  simp only [ptrA_apply, Matrix.mul_apply, onAB_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem ptrC_onBC_mul (Y : Matrix B B ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    ptrC (onBC C Y * R) = Y * ptrC R := by
  ext b b'
  simp only [ptrC_apply, Matrix.mul_apply, onBC_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ptrC_mul_onBC (R : Matrix (B × C) (B × C) ℂ) (Y : Matrix B B ℂ) :
    ptrC (R * onBC C Y) = ptrC R * Y := by
  ext b b'
  simp only [ptrC_apply, Matrix.mul_apply, onBC_apply, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem trace_ptrA (L : Matrix (A × B) (A × B) ℂ) : (ptrA L).trace = L.trace :=
  partialTraceLeft_trace L

theorem trace_ptrC (R : Matrix (B × C) (B × C) ℂ) : (ptrC R).trace = R.trace :=
  partialTraceRight_trace R

theorem trace_onAB_mul (Y : Matrix B B ℂ) (L : Matrix (A × B) (A × B) ℂ) :
    (onAB A Y * L).trace = (Y * ptrA L).trace := by
  rw [← trace_ptrA, ptrA_onAB_mul]

theorem trace_onBC_mul (Y : Matrix B B ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    (onBC C Y * R).trace = (Y * ptrC R).trace := by
  rw [← trace_ptrC, ptrC_onBC_mul]

theorem ptrA_conjTranspose (L : Matrix (A × B) (A × B) ℂ) : ptrA Lᴴ = (ptrA L)ᴴ := by
  ext b b'; simp [ptrA_apply, conjTranspose_apply]

theorem ptrC_conjTranspose (R : Matrix (B × C) (B × C) ℂ) : ptrC Rᴴ = (ptrC R)ᴴ := by
  ext b b'; simp [ptrC_apply, conjTranspose_apply]

theorem quad_ptrA (L : Matrix (A × B) (A × B) ℂ) (x : B → ℂ) :
    star x ⬝ᵥ (ptrA L *ᵥ x) = ∑ a, ∑ b, ∑ b', star (x b) * L (a, b) (a, b') * x b' := by
  simp only [dotProduct, mulVec, ptrA_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  have h : ∀ b, (∑ b', ∑ a, star (x b) * (L (a, b) (a, b') * x b')) =
      ∑ a, ∑ b', star (x b) * L (a, b) (a, b') * x b' := fun b => by
    rw [Finset.sum_comm]; simp only [mul_assoc]
  simp only [h]
  exact Finset.sum_comm

/-- `e_a ⊗ x`. -/
def sliceA (x : B → ℂ) (a : A) : A × B → ℂ := fun p => if p.1 = a then x p.2 else 0

/-- `x ⊗ e_c`. -/
def sliceC (x : B → ℂ) (c : C) : B × C → ℂ := fun p => if p.2 = c then x p.1 else 0

theorem quad_sliceA (L : Matrix (A × B) (A × B) ℂ) (x : B → ℂ) (a : A) :
    star (sliceA x a) ⬝ᵥ (L *ᵥ sliceA x a) =
      ∑ b, ∑ b', star (x b) * L (a, b) (a, b') * x b' := by
  have hv : star (sliceA x a) = fun p => if p.1 = a then star (x p.2) else 0 := by
    funext p; by_cases h : p.1 = a <;> simp [sliceA, h]
  rw [hv]; unfold sliceA
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

theorem quad_ptrC (R : Matrix (B × C) (B × C) ℂ) (x : B → ℂ) :
    star x ⬝ᵥ (ptrC R *ᵥ x) = ∑ c, ∑ b, ∑ b', star (x b) * R (b, c) (b', c) * x b' := by
  simp only [dotProduct, mulVec, ptrC_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  have h : ∀ b, (∑ b', ∑ c, star (x b) * (R (b, c) (b', c) * x b')) =
      ∑ c, ∑ b', star (x b) * R (b, c) (b', c) * x b' := fun b => by
    rw [Finset.sum_comm]; simp only [mul_assoc]
  simp only [h]
  exact Finset.sum_comm

theorem quad_sliceC (R : Matrix (B × C) (B × C) ℂ) (x : B → ℂ) (c : C) :
    star (sliceC x c) ⬝ᵥ (R *ᵥ sliceC x c) =
      ∑ b, ∑ b', star (x b) * R (b, c) (b', c) * x b' := by
  have hv : star (sliceC x c) = fun p => if p.2 = c then star (x p.1) else 0 := by
    funext p; by_cases h : p.2 = c <;> simp [sliceC, h]
  rw [hv]; unfold sliceC
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring

/-- The partial trace of a positive definite matrix is positive definite. -/
theorem ptrA_posDef [Nonempty A] {L : Matrix (A × B) (A × B) ℂ} (hL : L.PosDef) :
    (ptrA L).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, ← ptrA_conjTranspose, hL.isHermitian.eq]
  · obtain ⟨a⟩ := ‹Nonempty A›
    rw [quad_ptrA]
    simp only [← quad_sliceA]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun a' _ => hL.posSemidef.dotProduct_mulVec_nonneg _) (Finset.mem_univ a))
    refine hL.dotProduct_mulVec_pos ?_
    intro h0
    apply hx
    funext b
    simpa [sliceA] using congrFun h0 (a, b)

theorem ptrC_posDef [Nonempty C] {R : Matrix (B × C) (B × C) ℂ} (hR : R.PosDef) :
    (ptrC R).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, ← ptrC_conjTranspose, hR.isHermitian.eq]
  · obtain ⟨c⟩ := ‹Nonempty C›
    rw [quad_ptrC]
    simp only [← quad_sliceC]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun c' _ => hR.posSemidef.dotProduct_mulVec_nonneg _) (Finset.mem_univ c))
    refine hR.dotProduct_mulVec_pos ?_
    intro h0
    apply hx
    funext b
    simpa [sliceC] using congrFun h0 (b, c)

end

end Unification.GlobalMarkov
