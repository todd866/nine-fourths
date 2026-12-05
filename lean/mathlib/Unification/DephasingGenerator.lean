import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Unification.Physlib.ChoiKraus

/-!
# The qubit dephasing generator

The generator acts on a two-dimensional matrix record. For a nonnegative rate `γ`,
its GKSL jump operator is `√γ Z`, where `Z` is Pauli Z. The exponential flow
preserves the diagonal entries and multiplies each coherence by `exp (-2 * γ * t)`.

Reading. The pointer-diagonal entries describe the whole in the chosen record
basis. They are the parts of the record that this dephasing flow leaves fixed.
-/

namespace Unification.DephasingGenerator

open Matrix

noncomputable section

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Pauli Z in the pointer basis. -/
def pauliZ : QubitMatrix := Matrix.diagonal ![1, -1]

/-- The single-jump dephasing generator `γ (Z ρ Z − ρ)`. -/
def generator (γ : ℝ) (ρ : QubitMatrix) : QubitMatrix :=
  γ • (pauliZ * ρ * pauliZ - ρ)

private theorem pauliZ_hermitian : pauliZ.IsHermitian := by
  rw [pauliZ, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [isSelfAdjoint_iff]

/-- At a nonnegative rate, the generator is the GKSL dissipator with jump operator `√γ Z`. -/
theorem generator_eq_gksl {γ : ℝ} (hγ : 0 ≤ γ) (ρ : QubitMatrix) :
    let J := Real.sqrt γ • pauliZ
    generator γ ρ = J * ρ * Jᴴ - (1 / 2 : ℝ) • (Jᴴ * J * ρ + ρ * (Jᴴ * J)) := by
  have hZZ : pauliZ * pauliZ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [pauliZ, Matrix.one_apply]
  dsimp only
  simp only [Matrix.conjTranspose_smul, star_trivial, pauliZ_hermitian.eq,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Real.mul_self_sqrt hγ,
    hZZ, one_mul, mul_one, generator, smul_sub]
  rw [← add_smul, smul_smul, show (1 / 2 : ℝ) * (γ + γ) = γ by ring]

/-- The generator vanishes on diagonal entries and multiplies coherences by `−2γ`. -/
theorem generator_entries (γ : ℝ) (ρ : QubitMatrix) (i j : Fin 2) :
    generator γ ρ i j = if i = j then 0 else (-2 * (γ : ℂ)) * ρ i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [generator, pauliZ, Complex.real_smul] <;> ring

theorem generator_trace_zero (γ : ℝ) (ρ : QubitMatrix) :
    (generator γ ρ).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, generator_entries]

theorem generator_hermitian (γ : ℝ) {ρ : QubitMatrix} (hρ : ρ.IsHermitian) :
    (generator γ ρ).IsHermitian := by
  have hconj : (pauliZ * ρ * pauliZ).IsHermitian := by
    simpa only [pauliZ_hermitian.eq] using Matrix.isHermitian_mul_mul_conjTranspose pauliZ hρ
  exact (hconj.sub hρ).smul (IsSelfAdjoint.all γ)

/-- The entrywise exponential flow, split into the existing complete dephasing
projection and the complementary off-diagonal entries. -/
def flow (γ : ℝ) (ρ₀ : QubitMatrix) (t : ℝ) : QubitMatrix :=
  let diagonal := Physlib.qubitDephasing ρ₀
  Matrix.of fun i j =>
    diagonal i j + (Real.exp (-2 * γ * t) : ℂ) * (ρ₀ i j - diagonal i j)

theorem flow_entries (γ : ℝ) (ρ₀ : QubitMatrix) (t : ℝ) (i j : Fin 2) :
    flow γ ρ₀ t i j = if i = j then ρ₀ i j else (Real.exp (-2 * γ * t) : ℂ) * ρ₀ i j := by
  by_cases hij : i = j <;> simp [flow, Physlib.qubitDephasing, hij]

@[simp] theorem flow_zero (γ : ℝ) (ρ₀ : QubitMatrix) : flow γ ρ₀ 0 = ρ₀ := by
  ext i j
  simp [flow_entries]

/-- Each entry of the exponential flow satisfies the corresponding Lindblad equation. -/
theorem flow_solves (γ : ℝ) (ρ₀ : QubitMatrix) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => flow γ ρ₀ s i j) (generator γ (flow γ ρ₀ t) i j) t := by
  rw [generator_entries]
  by_cases hij : i = j
  · simpa only [flow_entries, ite_eq_left hij] using hasDerivAt_const t (ρ₀ i j)
  · simp only [flow_entries, ite_eq_right hij]
    have hexp := (hasDerivAt_const_mul (x := t) (-2 * γ)).exp
    convert hexp.smul_const (ρ₀ i j) using 1
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring

/-- At strictly positive rate the kernel consists exactly of pointer-diagonal matrices. -/
theorem generator_kernel {γ : ℝ} (hγ : 0 < γ) (ρ : QubitMatrix) :
    generator γ ρ = 0 ↔ ρ.IsDiag := by
  constructor
  · intro h i j hij
    have hentry := congrArg (fun M : QubitMatrix => M i j) h
    rw [generator_entries, ite_eq_right hij, Matrix.zero_apply] at hentry
    have hrate : -2 * (γ : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hγ.ne')
    exact (mul_eq_zero.mp hentry).resolve_left hrate
  · intro h
    ext i j
    by_cases hij : i = j
    · simp [generator_entries, hij]
    · simp [generator_entries, hij, h hij]

end

end Unification.DephasingGenerator

#print axioms Unification.DephasingGenerator.generator_eq_gksl
#print axioms Unification.DephasingGenerator.generator_entries
#print axioms Unification.DephasingGenerator.generator_trace_zero
#print axioms Unification.DephasingGenerator.generator_hermitian
#print axioms Unification.DephasingGenerator.flow_entries
#print axioms Unification.DephasingGenerator.flow_zero
#print axioms Unification.DephasingGenerator.flow_solves
#print axioms Unification.DephasingGenerator.generator_kernel
