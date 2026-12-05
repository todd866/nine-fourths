import Unification.Physlib.ChoiKraus
import Mathlib.Analysis.Real.Sqrt

/-!
# Qubit dephasing

Reading: Each stage of record formation modeled by qubit dephasing is a legitimate
physical channel. A record describes the whole within the same universe.
-/

namespace Unification.DephasingChannel

open Matrix Physlib
open scoped BigOperators ComplexOrder

noncomputable section

/-- A matrix on the two basis states of a qubit. -/
abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- `dephase factor` fixes the diagonal and scales the off-diagonal entries by `factor`. -/
def dephase (factor : ℝ) : MatrixMap (Fin 2) (Fin 2) ℂ where
  toFun ρ := Matrix.of fun i j => if i = j then ρ i j else (factor : ℂ) * ρ i j
  map_add' ρ σ := by
    ext i j
    by_cases h : i = j <;> simp [h, mul_add]
  map_smul' c ρ := by
    ext i j
    by_cases h : i = j <;> simp [h, smul_eq_mul, ← mul_assoc, mul_comm (factor : ℂ) c]

@[simp] theorem dephase_apply (factor : ℝ) (ρ : QubitMatrix) (i j : Fin 2) :
    dephase factor ρ i j = if i = j then ρ i j else (factor : ℂ) * ρ i j := rfl

/-- The Pauli phase flip in the dephasing basis. -/
def pauliZ : QubitMatrix := diagonal ![1, -1]

/-- The identity Kraus operator with weight `(1 + factor) / 2`. -/
def kraus₀ (factor : ℝ) : QubitMatrix := (Real.sqrt ((1 + factor) / 2) : ℂ) • (1 : QubitMatrix)

/-- The phase-flip Kraus operator with weight `(1 - factor) / 2`. -/
def kraus₁ (factor : ℝ) : QubitMatrix := (Real.sqrt ((1 - factor) / 2) : ℂ) • pauliZ

private theorem kraus_weights {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1) :
    let a : ℂ := Real.sqrt ((1 + factor) / 2)
    let b : ℂ := Real.sqrt ((1 - factor) / 2)
    a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = (factor : ℂ) := by
  have ha := Real.sq_sqrt (show 0 ≤ (1 + factor) / 2 by linarith [hfactor.1])
  have hb := Real.sq_sqrt (show 0 ≤ (1 - factor) / 2 by linarith [hfactor.2])
  constructor
  · exact_mod_cast (show (Real.sqrt ((1 + factor) / 2)) ^ 2 +
        (Real.sqrt ((1 - factor) / 2)) ^ 2 = 1 by rw [ha, hb]; ring)
  · exact_mod_cast (show (Real.sqrt ((1 + factor) / 2)) ^ 2 -
        (Real.sqrt ((1 - factor) / 2)) ^ 2 = factor by rw [ha, hb]; ring)

/-- Dephasing is the sum of the identity and phase-flip Kraus conjugations. -/
theorem kraus_form {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1) (ρ : QubitMatrix) :
    dephase factor ρ =
      kraus₀ factor * ρ * (kraus₀ factor)ᴴ + kraus₁ factor * ρ * (kraus₁ factor)ᴴ := by
  obtain ⟨hsum, hdiff⟩ := kraus_weights hfactor
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus₀, kraus₁, pauliZ, ← Matrix.diagonal_smul, ← Matrix.diagonal_one',
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      smul_eq_mul, -Real.sqrt_div']
  · linear_combination -(ρ 0 0) * hsum
  · linear_combination -(ρ 0 1) * hdiff
  · linear_combination -(ρ 1 0) * hdiff
  · linear_combination -(ρ 1 1) * hsum

/-- The two Kraus operators satisfy the trace-preservation condition. -/
theorem trace_preserving {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1) :
    (kraus₀ factor)ᴴ * kraus₀ factor + (kraus₁ factor)ᴴ * kraus₁ factor = 1 := by
  have hsum := (kraus_weights hfactor).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus₀, kraus₁, pauliZ, ← Matrix.diagonal_smul, ← Matrix.diagonal_one',
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, smul_eq_mul,
      -Real.sqrt_div'] <;>
    linear_combination hsum

/-- Dephasing preserves positive semidefiniteness by Kraus conjugation and addition. -/
theorem posSemidef_preserved {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1)
    {ρ : QubitMatrix} (hρ : ρ.PosSemidef) : (dephase factor ρ).PosSemidef := by
  rw [kraus_form hfactor]
  exact (hρ.mul_mul_conjTranspose_same _).add (hρ.mul_mul_conjTranspose_same _)

private def krausOperators (factor : ℝ) : Fin 2 → QubitMatrix :=
  ![kraus₀ factor, kraus₁ factor]

private theorem kraus_sum {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1)
    (ρ : QubitMatrix) :
    dephase factor ρ = ∑ i : Fin 2, krausOperators factor i * ρ * (krausOperators factor i)ᴴ := by
  simpa [Fin.sum_univ_two, krausOperators] using kraus_form hfactor ρ

/-- Dephasing preserves positivity with any finite-dimensional ancillary system. -/
theorem completely_positive {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1) :
    (dephase factor).IsCompletelyPositive :=
  hasKrausRep_isCompletelyPositive ⟨krausOperators factor, kraus_sum hfactor⟩

/-- Qubit dephasing as a completely positive trace-preserving channel. -/
def channel {factor : ℝ} (hfactor : factor ∈ Set.Icc (0 : ℝ) 1) : CPTPMap (Fin 2) (Fin 2) where
  toLinearMap := dephase factor
  cp := completely_positive hfactor
  TP := (isTracePreserving_iff_kraus_sum_one (kraus_sum hfactor)).mpr (by
    simpa [Fin.sum_univ_two, krausOperators] using trace_preserving hfactor)

/-- Successive coherence factors multiply. -/
theorem semigroup (factor nextFactor : ℝ) (ρ : QubitMatrix) :
    dephase factor (dephase nextFactor ρ) = dephase (factor * nextFactor) ρ := by
  ext i j
  by_cases h : i = j <;> simp [h, mul_assoc]

/-- A zero coherence factor gives the diagonal part `diagonal (diag ρ)`. -/
theorem zero_is_pinching (ρ : QubitMatrix) : dephase 0 ρ = qubitDephasing ρ := by
  ext i j
  by_cases h : i = j <;> simp [qubitDephasing, h]

#print axioms kraus_form
#print axioms trace_preserving
#print axioms posSemidef_preserved
#print axioms completely_positive
#print axioms channel
#print axioms semigroup
#print axioms zero_is_pinching

end

end Unification.DephasingChannel
