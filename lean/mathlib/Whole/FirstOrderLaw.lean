import Whole.NoPointwiseLaw
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace Whole
open Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev JetLaw := Vec3 →ₗ[ℝ] Mat3 →ₗ[ℝ] Vec3
abbrev matrixUnit (i j : Fin 3) : Mat3 := Matrix.single i j 1

def FirstOrderEquivariant (L : JetLaw) : Prop :=
  ∀ (g : SL3) a M, L (g.val *ᵥ a) (g.val * M * (g⁻¹).val) = g.val *ᵥ L a M

/-- Write the first-order symbol as L(a,M) = T(M)a. -/
noncomputable def jetMatrix (L : JetLaw) : Mat3 →ₗ[ℝ] Mat3 :=
  LinearMap.toMatrix'.toLinearMap.comp L.flip

theorem jetMatrix_mulVec (L : JetLaw) (a : Vec3) (M : Mat3) :
    jetMatrix L M *ᵥ a = L a M :=
  LinearMap.toMatrix'_mulVec _ _

theorem jetMatrix_conjugation (L : JetLaw) (h : FirstOrderEquivariant L) (g : SL3) (M : Mat3) :
    jetMatrix L (g.val * M * (g⁻¹).val) = g.val * jetMatrix L M * (g⁻¹).val := by
  have cancel : g.val * (g⁻¹).val = 1 := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one]
  apply Matrix.ext_iff_mulVec.mpr
  intro a
  rw [← mulVec_mulVec, ← mulVec_mulVec, jetMatrix_mulVec, jetMatrix_mulVec]
  simpa only [mulVec_mulVec, cancel, one_mulVec] using h g ((g⁻¹).val *ᵥ a) M

def PreservesUnitBrackets (T : Mat3 →ₗ[ℝ] Mat3) : Prop :=
  ∀ i j, i ≠ j → ∀ M, T (matrixUnit i j * M - M * matrixUnit i j) =
    matrixUnit i j * T M - T M * matrixUnit i j

/-- Subtract conjugation by the two opposite shears. The quadratic terms cancel. -/
theorem jetMatrix_preservesUnitBrackets (L : JetLaw) (h : FirstOrderEquivariant L) :
    PreservesUnitBrackets (jetMatrix L) := by
  intro i j hij M
  have pos := jetMatrix_conjugation L h (SpecialLinearGroup.transvection hij 1) M
  have neg := jetMatrix_conjugation L h (SpecialLinearGroup.transvection hij (-1)) M
  simp only [SpecialLinearGroup.transvection_inv, neg_neg, SpecialLinearGroup.transvection_coe,
    ← Matrix.single_neg, mul_add, add_mul, mul_neg, neg_mul, one_mul, mul_one,
    map_add, map_neg] at pos neg
  ext p q
  have hp := congrArg (fun A : Mat3 => A p q) pos
  have hn := congrArg (fun A : Mat3 => A p q) neg
  simp only [Matrix.add_apply, Matrix.neg_apply] at hp hn
  simp only [map_sub, Matrix.sub_apply, matrixUnit]
  linarith only [hp, hn]

/-- The two shears inside the complementary 2-plane fix E₀₀. Its image is
therefore diagonal and its last two diagonal entries agree. -/
theorem jet_corner_shape (T : Mat3 →ₗ[ℝ] Mat3) (h : PreservesUnitBrackets T) :
    ∃ α β : ℝ, T (matrixUnit 0 0) = α • matrixUnit 0 0 + β • (1 : Mat3) := by
  let X := T (matrixUnit 0 0)
  have stabilizes (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
      Commute (matrixUnit i j) X := by
    apply sub_eq_zero.mp
    rw [← h i j hij]
    simp [matrixUnit, hj, Ne.symm hi]
  have h12 := stabilizes 1 2 (by decide) (by decide) (by decide)
  have h21 := stabilizes 2 1 (by decide) (by decide) (by decide)
  have h01 : X 0 1 = 0 := col_eq_zero_of_commute_single h12 (by decide)
  have h02 : X 0 2 = 0 := col_eq_zero_of_commute_single h21 (by decide)
  have h10 : X 1 0 = 0 := row_eq_zero_of_commute_single h21 (by decide)
  have h12' : X 1 2 = 0 := row_eq_zero_of_commute_single h21 (by decide)
  have h20 : X 2 0 = 0 := row_eq_zero_of_commute_single h12 (by decide)
  have h21' : X 2 1 = 0 := row_eq_zero_of_commute_single h12 (by decide)
  have diag := diag_eq_of_commute_single h12
  refine ⟨X 0 0 - X 1 1, X 1 1, ?_⟩
  change X = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [matrixUnit, Matrix.single, Matrix.one_apply, h01, h02, h10, h12', h20, h21', ← diag]

/-- E₀₀ generates all matrix units by linear combinations and successive
commutators with off-diagonal units. -/
theorem jet_zero_of_corner (T : Mat3 →ₗ[ℝ] Mat3) (h : PreservesUnitBrackets T)
    (corner : T (matrixUnit 0 0) = 0) : T = 0 := by
  have closed (i j : Fin 3) (hij : i ≠ j) {M : Mat3} (hM : T M = 0) :
      T (matrixUnit i j * M - M * matrixUnit i j) = 0 := by rw [h i j hij, hM]; simp
  have row (j : Fin 3) : T (matrixUnit 0 j) = 0 := by
    by_cases hj : j = 0
    · simpa [hj] using corner
    · simpa [matrixUnit, hj] using closed 0 j (Ne.symm hj) corner
  have units (i j : Fin 3) : T (matrixUnit i j) = 0 := by
    by_cases hi : i = 0
    · simpa [hi] using row j
    have hh := closed i 0 hi (row j)
    by_cases hij : j = i
    · subst j
      simpa [matrixUnit, corner] using hh
    · simpa [matrixUnit, hij] using hh
  apply Matrix.ext_linearMap
  intro i j
  apply LinearMap.ext
  intro r
  change T (Matrix.single i j r) = 0
  have he : Matrix.single i j r = r • matrixUnit i j := by simp [matrixUnit, Matrix.smul_single]
  rw [he, map_smul, units, smul_zero]

/-- The two contractions, in matrix form. -/
noncomputable def jetContractions (α β : ℝ) : Mat3 →ₗ[ℝ] Mat3 :=
  α • LinearMap.id + β • (traceLinearMap (Fin 3) ℝ ℝ).smulRight (1 : Mat3)

theorem jetContractions_preservesUnitBrackets (α β : ℝ) :
    PreservesUnitBrackets (jetContractions α β) := by
  intro i j _ M
  simp only [jetContractions, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, traceLinearMap_apply]
  rw [trace_sub, trace_mul_comm (matrixUnit i j) M, sub_self]
  simp [mul_add, add_mul, smul_sub]

theorem first_order_classification (L : JetLaw) (h : FirstOrderEquivariant L) :
    ∃ α β : ℝ, ∀ a M, L a M = α • (M *ᵥ a) + β • (trace M • a) := by
  have hT := jetMatrix_preservesUnitBrackets L h
  obtain ⟨α, β, corner⟩ := jet_corner_shape _ hT
  have hC := jetContractions_preservesUnitBrackets α β
  have hsub : PreservesUnitBrackets (jetMatrix L - jetContractions α β) := by
    intro i j hij M
    simp only [LinearMap.sub_apply, hT i j hij, hC i j hij, mul_sub, sub_mul]
    abel
  have zero := jet_zero_of_corner _ hsub (by
    rw [LinearMap.sub_apply, sub_eq_zero, corner]
    simp [jetContractions, matrixUnit])
  have equal := sub_eq_zero.mp zero
  refine ⟨α, β, fun a M => ?_⟩
  rw [← jetMatrix_mulVec, equal]
  simp [jetContractions, Matrix.add_mulVec, Matrix.smul_mulVec]

theorem first_order_equivariant_iff (L : JetLaw) :
    FirstOrderEquivariant L ↔ ∃ α β : ℝ, ∀ a M,
      L a M = α • (M *ᵥ a) + β • (trace M • a) := by
  refine ⟨first_order_classification L, ?_⟩
  rintro ⟨α, β, law⟩ g a M
  have cancel : (g⁻¹).val * g.val = 1 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
  have ha : (g⁻¹).val *ᵥ (g.val *ᵥ a) = a := by rw [mulVec_mulVec, cancel, one_mulVec]
  rw [law, law, trace_mul_cycle, cancel, one_mul]
  simp only [← mulVec_mulVec, ha, mulVec_add, mulVec_smul]

theorem first_order_trace_free (L : JetLaw) (h : FirstOrderEquivariant L) :
    ∃ α : ℝ, ∀ a M, trace M = 0 → L a M = α • (M *ᵥ a) := by
  obtain ⟨α, β, law⟩ := first_order_classification L h
  exact ⟨α, fun a M hM => by simp [law, hM]⟩

/-- Antisymmetrize the classified term on two divergence-free first jets. -/
theorem first_order_antisymmetrization (L : JetLaw) (h : FirstOrderEquivariant L) :
    ∃ α : ℝ, ∀ a b A B, trace A = 0 → trace B = 0 →
      L a B - L b A = α • (B *ᵥ a - A *ᵥ b) := by
  obtain ⟨α, law⟩ := first_order_trace_free L h
  exact ⟨α, fun a b A B hA hB => by rw [law a B hB, law b A hA, smul_sub]⟩

end Whole
