import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Classical, quantum, and no-signalling CHSH correlations

We use the sign convention E₀₀ + E₀₁ + E₁₀ − E₁₁.

* J. F. Clauser, M. A. Horne, A. Shimony and R. A. Holt, *Proposed Experiment to
  Test Local Hidden-Variable Theories*, Phys. Rev. Lett. **23** (1969), 880–884.
  DOI 10.1103/PhysRevLett.23.880.
* B. S. Cirel'son (Tsirelson), *Quantum generalizations of Bell's inequality*,
  Lett. Math. Phys. **4** (1980), 93–100. DOI 10.1007/BF00417500.
* S. Popescu and D. Rohrlich, the PR-box paper on nonlocality as a principle,
  Found. Phys. **24** (1994), 379–385. DOI 10.1007/BF02058098.

We prove two CHSH bounds and give a no-signalling example attaining `4`.

* `classical_chsh_average_le`: every finite probability mixture of deterministic
  local assignments has CHSH value of absolute value at most `2`.
* `CHSHObservables.norm_operator_le` and `CHSHObservables.norm_expectation_le`:
  in any unital complex C⋆-algebra, two commuting parties of self-adjoint involutions
  have a CHSH operator of norm at most `2√2`, so every contractive linear
  functional gives an expectation of modulus at most `2√2`. `bell_chsh_eq` shows
  the bound is attained by the standard Pauli settings in the Bell vector.
* `box_chsh_eq_four` evaluates the explicit no-signalling PR box.
  `box_not_realizable` excludes its correlations for the observables and
  contractive functionals above.

`Unification.Anchors.BellCHSH` places published loophole-free measurements
against these bounds. That placement is arithmetic on hypotheses. It is not a
test of any ontology, and it fixes no number that standard physics leaves free.
-/

namespace Unification.TsirelsonBridge

open scoped BigOperators ComplexOrder

/-- The CHSH combination, on either scalar correlations or operator products. -/
def chsh {R : Type*} [Add R] [Sub R] (e00 e01 e10 e11 : R) : R :=
  e00 + e01 + e10 - e11

/-- A deterministic local assignment gives one of the two classical endpoints (CHSH, 1969). -/
theorem classical_chsh_eq (a0 a1 b0 b1 : ℝ)
    (ha0 : a0 = -1 ∨ a0 = 1) (ha1 : a1 = -1 ∨ a1 = 1)
    (hb0 : b0 = -1 ∨ b0 = 1) (hb1 : b1 = -1 ∨ b1 = 1) :
    chsh (a0 * b0) (a0 * b1) (a1 * b0) (a1 * b1) = -2 ∨
    chsh (a0 * b0) (a0 * b1) (a1 * b0) (a1 * b1) = 2 := by
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;>
    rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> norm_num [chsh]

/-- A finite probability mixture of deterministic local assignments obeys the classical bound. -/
theorem classical_chsh_average_le {ι : Type*} [Fintype ι]
    (w a0 a1 b0 b1 : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ha0 : ∀ i, a0 i = -1 ∨ a0 i = 1) (ha1 : ∀ i, a1 i = -1 ∨ a1 i = 1)
    (hb0 : ∀ i, b0 i = -1 ∨ b0 i = 1) (hb1 : ∀ i, b1 i = -1 ∨ b1 i = 1) :
    |∑ i, w i * chsh (a0 i * b0 i) (a0 i * b1 i) (a1 i * b0 i) (a1 i * b1 i)| ≤ 2 := by
  calc
    _ ≤ ∑ i, |w i * chsh (a0 i * b0 i) (a0 i * b1 i) (a1 i * b0 i) (a1 i * b1 i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      rcases classical_chsh_eq _ _ _ _ (ha0 i) (ha1 i) (hb0 i) (hb1 i) with h | h <;>
        simp [h]
    _ = 2 := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The commutator ab − ba. -/
def commutator {R : Type*} [Mul R] [Sub R] (a b : R) : R :=
  a * b - b * a

/-- Two self-adjoint involutions per party, with commutation between parties. -/
structure CHSHObservables (A : Type*) [Ring A] [StarRing A] where
  alice : Fin 2 → A
  bob : Fin 2 → A
  alice_selfAdjoint : ∀ x, IsSelfAdjoint (alice x)
  bob_selfAdjoint : ∀ y, IsSelfAdjoint (bob y)
  alice_sq : ∀ x, alice x ^ 2 = 1
  bob_sq : ∀ y, bob y ^ 2 = 1
  commute : ∀ x y, Commute (alice x) (bob y)

namespace CHSHObservables

variable {A : Type*} [Ring A] [StarRing A] (M : CHSHObservables A)

/-- The CHSH operator for the four measurement settings. -/
def operator : A :=
  chsh (M.alice 0 * M.bob 0) (M.alice 0 * M.bob 1)
    (M.alice 1 * M.bob 0) (M.alice 1 * M.bob 1)

theorem operator_selfAdjoint : IsSelfAdjoint M.operator := by
  have h (x y : Fin 2) : IsSelfAdjoint (M.alice x * M.bob y) := by
    change star (M.alice x * M.bob y) = M.alice x * M.bob y
    rw [star_mul, (M.alice_selfAdjoint x).star_eq, (M.bob_selfAdjoint y).star_eq]
    exact (M.commute x y).eq.symm
  exact (((h 0 0).add (h 0 1)).add (h 1 0)).sub (h 1 1)

/-- The CHSH square identity underlying the Tsirelson bound (Cirel'son, 1980). -/
theorem operator_sq :
    M.operator ^ 2 = 4 - commutator (M.alice 0) (M.alice 1) *
      commutator (M.bob 0) (M.bob 1) := by
  let S := M.bob 0 + M.bob 1
  let D := M.bob 0 - M.bob 1
  have hS (x : Fin 2) : Commute S (M.alice x) :=
    ((M.commute x 0).add_right (M.commute x 1)).symm
  have hD (x : Fin 2) : Commute D (M.alice x) :=
    ((M.commute x 0).sub_right (M.commute x 1)).symm
  have hSD : S * D = -commutator (M.bob 0) (M.bob 1) := by
    dsimp [S, D, commutator]
    calc
      _ = M.bob 0 ^ 2 - M.bob 1 ^ 2 -
          (M.bob 0 * M.bob 1 - M.bob 1 * M.bob 0) := by noncomm_ring
      _ = _ := by rw [M.bob_sq, M.bob_sq, sub_self, zero_sub]
  have hDS : D * S = commutator (M.bob 0) (M.bob 1) := by
    dsimp [S, D, commutator]
    calc
      _ = M.bob 0 ^ 2 - M.bob 1 ^ 2 +
          (M.bob 0 * M.bob 1 - M.bob 1 * M.bob 0) := by noncomm_ring
      _ = _ := by rw [M.bob_sq, M.bob_sq, sub_self, zero_add]
  have hdiag : S * S + D * D = 4 := by
    dsimp [S, D]
    calc
      _ = 2 * (M.bob 0 ^ 2 + M.bob 1 ^ 2) := by noncomm_ring
      _ = _ := by rw [M.bob_sq, M.bob_sq]; norm_num
  have hfactor : M.operator = M.alice 0 * S + M.alice 1 * D := by
    dsimp [operator, chsh, S, D]
    noncomm_ring
  rw [hfactor, pow_two, add_mul, mul_add (M.alice 0 * S), mul_add (M.alice 1 * D),
    (hS 0).mul_mul_mul_comm, (hS 1).mul_mul_mul_comm,
    (hD 0).mul_mul_mul_comm, (hD 1).mul_mul_mul_comm,
    ← pow_two (M.alice 0), ← pow_two (M.alice 1)]
  simp only [M.alice_sq, one_mul, hSD, hDS]
  rw [show S * S + (M.alice 0 * M.alice 1 * -commutator (M.bob 0) (M.bob 1)) +
        (M.alice 1 * M.alice 0 * commutator (M.bob 0) (M.bob 1) + D * D) =
      (S * S + D * D) - commutator (M.alice 0) (M.alice 1) *
        commutator (M.bob 0) (M.bob 1) by unfold commutator; noncomm_ring, hdiag]

end CHSHObservables

section CStarAlgebra

variable {A : Type*} [CStarAlgebra A] (M : CHSHObservables A)

private theorem norm_one_le_one : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]
    norm_num
  · exact CStarRing.norm_one.le

private theorem norm_le_one_of_sq_eq_one {a : A} (ha : IsSelfAdjoint a) (hsq : a ^ 2 = 1) :
    ‖a‖ ≤ 1 := by
  have h : ‖a‖ ^ 2 ≤ 1 := by
    rw [← ha.norm_mul_self, ← pow_two, hsq]
    exact norm_one_le_one
  nlinarith [norm_nonneg a]

private theorem norm_commutator_le_two {a b : A} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖commutator a b‖ ≤ 2 := by
  have hab : ‖a‖ * ‖b‖ ≤ 1 := by
    simpa using mul_le_mul ha hb (norm_nonneg b) (by norm_num : (0 : ℝ) ≤ 1)
  have hba : ‖b‖ * ‖a‖ ≤ 1 := by simpa [mul_comm] using hab
  calc
    _ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2 := by linarith

/-- Tsirelson's bound in the C⋆-norm, including the operator norm on complex matrices. -/
theorem CHSHObservables.norm_operator_le : ‖M.operator‖ ≤ 2 * Real.sqrt 2 := by
  have ha (x : Fin 2) : ‖M.alice x‖ ≤ 1 :=
    norm_le_one_of_sq_eq_one (M.alice_selfAdjoint x) (M.alice_sq x)
  have hb (y : Fin 2) : ‖M.bob y‖ ≤ 1 :=
    norm_le_one_of_sq_eq_one (M.bob_selfAdjoint y) (M.bob_sq y)
  have hcomm : ‖commutator (M.alice 0) (M.alice 1) *
      commutator (M.bob 0) (M.bob 1)‖ ≤ 2 * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_commutator_le_two (ha 0) (ha 1))
      (norm_commutator_le_two (hb 0) (hb 1)) (norm_nonneg _) (by norm_num))
  have hfour : ‖(4 : A)‖ ≤ 4 := by
    calc
      _ = ‖algebraMap ℂ A 4‖ := by
        change ‖((4 : ℕ) : A)‖ = ‖algebraMap ℂ A ((4 : ℕ) : ℂ)‖
        rw [map_natCast]
      _ = ‖(4 : ℂ)‖ * ‖(1 : A)‖ := norm_algebraMap A _
      _ ≤ 4 := by
        rw [show ‖(4 : ℂ)‖ = 4 by norm_num]
        linarith [norm_one_le_one (A := A)]
  have hsquare : ‖M.operator‖ ^ 2 ≤ 8 := by
    rw [← M.operator_selfAdjoint.norm_mul_self, ← pow_two, M.operator_sq]
    exact (norm_sub_le _ _).trans (by linarith)
  have htarget : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsquare.trans_eq htarget.symm)

/-- The expectation bound holds for every contractive complex linear functional. -/
theorem CHSHObservables.norm_expectation_le (φ : A →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    ‖φ M.operator‖ ≤ 2 * Real.sqrt 2 := by
  calc
    _ ≤ ‖φ‖ * ‖M.operator‖ := φ.le_opNorm _
    _ ≤ ‖M.operator‖ := by simpa using mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ ≤ _ := M.norm_operator_le

/-- In particular, the bound applies to every positive normalized linear functional. -/
theorem CHSHObservables.abs_state_expectation_le [PartialOrder A] [StarOrderedRing A]
    (φ : A →P[ℂ] ℂ) (hφ : φ 1 = 1) : |(φ M.operator).re| ≤ 2 * Real.sqrt 2 := by
  have hnorm : ‖(φ : A →L[ℂ] ℂ)‖ = 1 :=
    Complex.ofReal_injective (φ.ofReal_opNorm_eq_map_one.trans (by simpa using hφ))
  exact (Complex.abs_re_le_norm _).trans (M.norm_expectation_le _ hnorm.le)

end CStarAlgebra

noncomputable section TwoQubits

open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder InnerProductSpace Kronecker

/-- The two computational-basis labels, one per qubit. -/
abbrev TwoQubitIndex := Fin 2 × Fin 2

/-- The Pauli observable Z. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The Pauli observable X. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private def bellScale : ℂ := (Real.sqrt 2 / 2 : ℝ)

private theorem bellScale_sq : bellScale ^ 2 = (1 / 2 : ℂ) := by
  unfold bellScale
  norm_cast
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private def aliceQubit : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliZ, pauliX]

private def bobQubit : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![bellScale • (pauliZ + pauliX), bellScale • (pauliZ - pauliX)]

private theorem aliceQubit_selfAdjoint (x : Fin 2) : IsSelfAdjoint (aliceQubit x) := by
  change (aliceQubit x)ᴴ = aliceQubit x
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [aliceQubit, pauliZ, pauliX, conjTranspose_apply]

private theorem aliceQubit_sq (x : Fin 2) : aliceQubit x ^ 2 = 1 := by
  ext i j
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [aliceQubit, pauliZ, pauliX, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

private theorem bobQubit_selfAdjoint (y : Fin 2) : IsSelfAdjoint (bobQubit y) := by
  change (bobQubit y)ᴴ = bobQubit y
  ext i j
  fin_cases y <;> fin_cases i <;> fin_cases j <;>
    norm_num [bobQubit, pauliZ, pauliX, conjTranspose_apply, bellScale, smul_eq_mul]

private theorem bobQubit_sq (y : Fin 2) : bobQubit y ^ 2 = 1 := by
  ext i j
  fin_cases y <;> fin_cases i <;> fin_cases j <;>
    norm_num [bobQubit, pauliZ, pauliX, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, smul_eq_mul] <;> linear_combination 2 * bellScale_sq

/-- The standard two-qubit settings that attain the Tsirelson bound.
Alice uses Z and X. Bob uses (Z + X)/√2 and (Z − X)/√2. The settings act on separate factors. -/
def bellObservables : CHSHObservables (Matrix TwoQubitIndex TwoQubitIndex ℂ) where
  alice x := aliceQubit x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  bob y := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobQubit y
  alice_selfAdjoint x := by
    change (aliceQubit x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, ← star_eq_conjTranspose,
      (aliceQubit_selfAdjoint x).star_eq]
  bob_selfAdjoint y := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobQubit y)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, ← star_eq_conjTranspose,
      (bobQubit_selfAdjoint y).star_eq]
  alice_sq x := by
    rw [sq, ← mul_kronecker_mul, ← sq, aliceQubit_sq, one_mul, one_kronecker_one]
  bob_sq y := by
    rw [sq, ← mul_kronecker_mul, one_mul, ← sq, bobQubit_sq, one_kronecker_one]
  commute x y := by
    change (aliceQubit x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobQubit y) = _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]

private def bellCoordinates (i : TwoQubitIndex) : ℂ := if i.1 = i.2 then bellScale else 0

/-- The Bell vector Φ⁺ = (|00⟩ + |11⟩)/√2. -/
def bellVector : EuclideanSpace ℂ TwoQubitIndex := WithLp.toLp 2 bellCoordinates

private theorem bellVector_inner : ⟪bellVector, bellVector⟫_ℂ = 1 := by
  rw [PiLp.inner_apply]
  change (∑ i, bellCoordinates i * star (bellCoordinates i)) = 1
  have hreal : star bellScale = bellScale := by simp [bellScale]
  rw [Fintype.sum_prod_type]
  simp [bellCoordinates]
  change 2 * (bellScale * star bellScale) = 1
  rw [hreal, ← pow_two, bellScale_sq]
  norm_num

theorem bellVector_norm : ‖bellVector‖ = 1 := by
  have h : ((‖bellVector‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) bellVector).symm.trans bellVector_inner
  have hsquare : ‖bellVector‖ ^ 2 = 1 :=
    Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  nlinarith [norm_nonneg bellVector]

private theorem bell_operator_eq :
    bellObservables.operator = (2 * bellScale) • (pauliZ ⊗ₖ pauliZ + pauliX ⊗ₖ pauliX) := by
  have h (x y : Fin 2) :
      bellObservables.alice x * bellObservables.bob y = aliceQubit x ⊗ₖ bobQubit y := by
    change (aliceQubit x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ bobQubit y) = _
    rw [← mul_kronecker_mul, mul_one, one_mul]
  simp only [CHSHObservables.operator, chsh, h, aliceQubit, bobQubit,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [smul_eq_mul]
  ring

private theorem pauliZ_pair_mulVec : (pauliZ ⊗ₖ pauliZ) *ᵥ bellCoordinates = bellCoordinates := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, pauliZ, bellCoordinates]

private theorem pauliX_pair_mulVec : (pauliX ⊗ₖ pauliX) *ᵥ bellCoordinates = bellCoordinates := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, pauliX, bellCoordinates]

private abbrev matrixToOperator : Matrix TwoQubitIndex TwoQubitIndex ℂ ≃⋆ₐ[ℂ]
    (EuclideanSpace ℂ TwoQubitIndex →L[ℂ] EuclideanSpace ℂ TwoQubitIndex) :=
  Matrix.toEuclideanCLM

/-- The Bell vector is a CHSH eigenvector with eigenvalue 2√2. -/
theorem bellVector_eigen :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := TwoQubitIndex) bellObservables.operator bellVector =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) • bellVector := by
  rw [bell_operator_eq]
  simp only [bellVector, Matrix.toEuclideanCLM_toLp, Matrix.smul_mulVec, Matrix.add_mulVec,
    pauliZ_pair_mulVec, pauliX_pair_mulVec]
  change WithLp.toLp 2 _ = WithLp.toLp 2 _
  congr 1
  ext i
  simp [bellScale, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The Bell vector's state functional T ↦ ⟨Φ⁺, TΦ⁺⟩. -/
def bellExpectation : Matrix TwoQubitIndex TwoQubitIndex ℂ →L[ℂ] ℂ :=
  ((innerSL ℂ bellVector).comp (ContinuousLinearMap.apply ℂ _ bellVector)).comp
    ((matrixToOperator.toAlgEquiv.toLinearEquiv.toLinearMap).mkContinuous 1 fun T => by
      rw [one_mul]
      exact le_rfl)

theorem bellExpectation_one : bellExpectation 1 = 1 := by
  change ⟪bellVector, matrixToOperator 1 bellVector⟫_ℂ = 1
  simpa using bellVector_inner

theorem bellExpectation_norm : ‖bellExpectation‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro T
    change ‖⟪bellVector, matrixToOperator T bellVector⟫_ℂ‖ ≤ 1 * ‖T‖
    calc
      _ ≤ ‖bellVector‖ * ‖matrixToOperator T bellVector‖ := norm_inner_le_norm _ _
      _ ≤ ‖bellVector‖ * (‖matrixToOperator T‖ * ‖bellVector‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by simp [bellVector_norm, Matrix.cstar_norm_def, matrixToOperator]
  · simpa [bellExpectation_one] using bellExpectation.le_opNorm 1

theorem bellExpectation_positive : Monotone bellExpectation := by
  rw [ContinuousLinearMap.monotone_iff_opNorm_eq_map_one, bellExpectation_norm, bellExpectation_one]
  norm_num

/-- Exact attainment of the Tsirelson bound by the standard Pauli settings in the Bell state. -/
theorem bell_chsh_eq : bellExpectation bellObservables.operator = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
  change ⟪bellVector, matrixToOperator bellObservables.operator bellVector⟫_ℂ = _
  rw [bellVector_eigen, inner_smul_right, bellVector_inner, mul_one]

end TwoQubits

section NoSignallingBox

/-- The no-signalling box of Popescu and Rohrlich (1994).
Each pair with parity `a XOR b = x AND y` has weight one half. -/
noncomputable def boxProbability (x y : Fin 2) (a b : Bool) : ℝ :=
  if Bool.xor a b = (x == 1 && y == 1) then 1 / 2 else 0

theorem boxProbability_nonneg (x y : Fin 2) (a b : Bool) : 0 ≤ boxProbability x y a b := by
  unfold boxProbability
  split <;> norm_num

theorem box_alice_marginal (x y : Fin 2) (a : Bool) :
    ∑ b, boxProbability x y a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases a <;> cases h : (x == 1 && y == 1) <;> norm_num [boxProbability, h, Bool.xor]

theorem box_bob_marginal (x y : Fin 2) (b : Bool) :
    ∑ a, boxProbability x y a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases b <;> cases h : (x == 1 && y == 1) <;> norm_num [boxProbability, h, Bool.xor]

theorem boxProbability_normalized (x y : Fin 2) : ∑ a, ∑ b, boxProbability x y a b = 1 := by
  simp_rw [box_alice_marginal]
  rw [Fintype.sum_bool]
  norm_num

/-- Each marginal is independent of the other party's input. -/
theorem box_noSignalling (x x' y y' : Fin 2) (a b : Bool) :
    (∑ b', boxProbability x y a b') = (∑ b', boxProbability x y' a b') ∧
    (∑ a', boxProbability x y a' b) = (∑ a', boxProbability x' y a' b) := by
  simp only [box_alice_marginal, box_bob_marginal, and_self]

/-- The expectation of the product of the signs encoded by the two output bits. -/
noncomputable def boxCorrelation (x y : Fin 2) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, (if a = b then 1 else -1) * boxProbability x y a b

theorem boxCorrelation_eq (x y : Fin 2) :
    boxCorrelation x y = if x == 1 && y == 1 then -1 else 1 := by
  unfold boxCorrelation
  simp only [Fintype.sum_bool]
  cases h : (x == 1 && y == 1) <;> norm_num [boxProbability, h, Bool.xor]

theorem box_chsh_eq_four :
    chsh (boxCorrelation 0 0) (boxCorrelation 0 1) (boxCorrelation 1 0) (boxCorrelation 1 1) = 4 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  norm_num [chsh, boxCorrelation_eq, beq_iff_eq, h01]

/-- The no-signalling box cannot be realised by commuting local self-adjoint involutions in
any unital complex C⋆-algebra and a state. Even contractive linear functionals cannot realise it. -/
theorem box_not_realizable {A : Type*} [CStarAlgebra A]
    (M : CHSHObservables A) (φ : A →L[ℂ] ℂ) (hφ : ‖φ‖ ≤ 1) :
    ¬ ∀ x y, (φ (M.alice x * M.bob y)).re = boxCorrelation x y := by
  intro h
  have hexpect : (φ M.operator).re = 4 := by
    simpa only [CHSHObservables.operator, chsh, map_add, map_sub, Complex.add_re, Complex.sub_re,
      h] using box_chsh_eq_four
  have hle := (Complex.re_le_norm (φ M.operator)).trans (M.norm_expectation_le φ hφ)
  rw [hexpect] at hle
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]

end NoSignallingBox

end Unification.TsirelsonBridge
