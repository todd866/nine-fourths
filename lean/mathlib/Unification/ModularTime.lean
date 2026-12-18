import Unification.ThermalTime
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Modular time, KMS equilibrium, and the infinite-dimensional trace obstruction

In finite dimension, the Gibbs state `ρ = exp(-β H) / tr(exp(-β H))` is positive definite of
unit trace, its modular flow equals Heisenberg time evolution at `t = -β s` via commuting
exponentials, it satisfies the KMS trace identity, and `Matrix.trace` is a faithful positive
tracial functional so no finite-dimensional matrix algebra is type III.

1. **Modular flow equals thermal time in finite dimension.** For a Hermitian Hamiltonian
   `H : Matrix (Fin n) (Fin n) ℂ` (`n > 0`) and real inverse temperature `β`, the Gibbs state
   `ρ = exp(-β H) / tr(exp(-β H))` is positive definite (`gibbs_pos_def`), has trace `1`
   (`gibbs_trace_one`), and can be written `ρ = exp(-K)` with modular Hamiltonian
   `K = β H + (log Z) · 1` (`gibbsState_eq_exp_neg_modularHamiltonian`). Its modular flow
   `σ_s(A) = ρ^{i s} A ρ^{-i s} = exp(-i s K) A exp(i s K)` agrees with real-time Heisenberg
   evolution `α_t(A) = exp(i t H) A exp(-i t H)` at `t = -β s` (`modular_flow_is_time_evolution`):
   the normalization factor `Z^{± i s}` commutes with every observable and cancels identically.
   The Gibbs state satisfies the finite-dimensional KMS condition
   `tr(ρ A α_{i β}(B)) = tr(ρ B A)` (`kms_condition`), as well as the shifted form
   `tr(ρ A α_{z + i β}(B)) = tr(ρ α_z(B) A)` (`kms_condition_shifted`).

2. **Full matrix algebras are never type III.** On `Matrix (Fin n) (Fin n) ℂ`,
   `Matrix.trace` is a faithful positive tracial linear functional (`finite_dim_has_faithful_trace`),
   and for `n > 0` its normalization `n⁻¹ · trace` is a faithful tracial state
   (`finite_dim_tracial_state`). Because a faithful positive trace pulls back along any
   star-algebra isomorphism (`isFaithfulPositiveTrace_comp_starAlgEquiv`), a traceless type III
   algebra of local quantum field theory cannot be isomorphic to a full matrix algebra
   `Matrix (Fin n) (Fin n) ℂ` (`DetectorClockCrossedProduct.typeIII_not_iso_finite_matrix`).

3. **Explicit physical premises (structures, never global postulates).**
   - `ThermalTimePremise` states the thermal-time hypothesis: on an observable algebra, physical
     time evolution is the modular flow of the state up to inverse-temperature scale `β > 0`.
     The finite-dimensional Gibbs system provides an explicit witness (`gibbsThermalTimePremise`).
   - `DetectorClockCrossedProduct` states the crossed-product mechanism: adjoining a detector
     clock to a traceless type III algebra yields a type II algebra carrying a faithful positive
     trace, making density operators and entropy definable.

**THESIS.** Time is the flow of the infinite-dimensional whole; a finite detector's clock is
what makes entropy defined. The observer proper is high-dimensional: it can resonate with what
it couples to without writing a record, and writes only through a detector.
-/

namespace Unification.ModularTime

open Matrix NormedSpace
open scoped ComplexOrder

noncomputable section

/-! ### 1. Matrix exponential helpers and the finite-dimensional Gibbs state -/

/-- A real scalar multiple of a Hermitian complex matrix is Hermitian. -/
theorem isHermitian_real_smul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (r : ℝ) : ((r : ℂ) • H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]

/-- Any matrix commutes with any complex scalar multiple of the identity matrix. -/
theorem commute_smul_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    Commute A (c • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]

/-- Any two complex scalar multiples of the same matrix commute. -/
theorem commute_smul_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) :
    Commute (a • H) (b • H) := by
  simp [Commute, SemiconjBy, smul_smul, mul_comm]

/-- Adding scalar multiples inside the matrix exponential of a single matrix splits as a product. -/
theorem exp_add_smul_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) :
    NormedSpace.exp ((a + b) • H) = NormedSpace.exp (a • H) * NormedSpace.exp (b • H) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (a • H) (b • H) (commute_smul_self H a b)

/-- Oppositely scaled matrix exponentials of the same matrix are inverses. -/
theorem exp_smul_mul_exp_neg_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    NormedSpace.exp (a • H) * NormedSpace.exp ((-a) • H) = 1 := by
  rw [← exp_add_smul_self H a (-a), add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Oppositely scaled matrix exponentials cancel in the reverse order as well. -/
theorem exp_neg_smul_mul_exp_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    NormedSpace.exp ((-a) • H) * NormedSpace.exp (a • H) = 1 := by
  simpa only [neg_neg] using exp_smul_mul_exp_neg_smul H (-a)

/-- The matrix exponential of a scalar multiple of the identity is the scalar exponential times
the identity. -/
theorem exp_smul_one {n : ℕ} (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (Complex.exp c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ : Fin n => c) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.exp_diagonal, Pi.exp_def]
  ext i j
  by_cases h : i = j <;> simp [h, Complex.exp_eq_exp_ℂ]

/-- The matrix exponential of any Hermitian complex matrix is positive definite. -/
theorem exp_posDef_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosDef := by
  set halfA : Matrix (Fin n) (Fin n) ℂ := ((2⁻¹ : ℝ) : ℂ) • A
  have hhalfH : halfA.IsHermitian := isHermitian_real_smul hA 2⁻¹
  set B : Matrix (Fin n) (Fin n) ℂ := NormedSpace.exp halfA
  have hBH : B.IsHermitian := hhalfH.exp
  have hsum : halfA + halfA = A := by
    rw [← add_smul]
    norm_num
  have hfac : NormedSpace.exp A = Bᴴ * B := by
    rw [hBH.eq, ← hsum]
    exact Matrix.exp_add_of_commute halfA halfA (Commute.refl halfA)
  rw [hfac]
  exact Matrix.PosDef.conjTranspose_mul_self B
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp halfA))

/-- Unnormalized Gibbs operator `exp(-β H)` for a Hamiltonian `H` at inverse temperature `β`. -/
def gibbsUnnormalized {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((-(β : ℂ)) • H)

/-- Partition function `Z(H, β) = tr(exp(-β H))`. -/
def partitionFunction {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) : ℂ :=
  (gibbsUnnormalized H β).trace

/-- Normalized Gibbs density matrix `ρ = exp(-β H) / tr(exp(-β H))`. -/
def gibbsState {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (partitionFunction H β)⁻¹ • gibbsUnnormalized H β

/-- The unnormalized Gibbs operator `exp(-β H)` is positive definite for any Hermitian `H`
and real `β`. -/
theorem gibbsUnnormalized_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (β : ℝ) : (gibbsUnnormalized H β).PosDef := by
  have hneg : ((-(β : ℂ)) • H).IsHermitian := by
    simpa [Complex.ofReal_neg] using isHermitian_real_smul hH (-β)
  exact exp_posDef_of_isHermitian hneg

/-- For `n > 0` and Hermitian `H`, the partition function `tr(exp(-β H))` is strictly positive
in the standard partial order on `ℂ` (real and strictly positive). -/
theorem partitionFunction_pos {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (β : ℝ) : 0 < partitionFunction H β :=
  (gibbsUnnormalized_posDef hH β).trace_pos

/-- For `n > 0` and Hermitian `H`, the partition function is nonzero. -/
theorem partitionFunction_ne_zero {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (β : ℝ) : partitionFunction H β ≠ 0 :=
  (partitionFunction_pos hH β).ne'

/-- For any positive complex number `z` (i.e., real and strictly positive), its inverse `z⁻¹`
is also positive in the standard partial order on `ℂ`. -/
private theorem complex_inv_pos_of_pos {z : ℂ} (hz : 0 < z) : 0 < z⁻¹ := by
  rcases Complex.pos_iff.mp hz with ⟨hre, him⟩
  refine Complex.pos_iff.mpr ⟨?_, ?_⟩
  · rw [Complex.inv_re]
    exact div_pos hre (Complex.normSq_pos.mpr (by intro h0; simp [h0] at hre))
  · rw [Complex.inv_im, ← him, neg_zero, zero_div]

/-- **Gibbs state positivity.** For `n > 0`, any Hermitian Hamiltonian `H`, and any real inverse
temperature `β` (in particular `β > 0`), the normalized Gibbs state
`ρ = exp(-β H) / tr(exp(-β H))` is positive definite. -/
theorem gibbs_pos_def {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (β : ℝ) : (gibbsState H β).PosDef :=
  (gibbsUnnormalized_posDef hH β).smul (complex_inv_pos_of_pos (partitionFunction_pos hH β))

/-- **Gibbs state normalization.** For `n > 0`, any Hermitian Hamiltonian `H`, and any real
inverse temperature `β` (in particular `β > 0`), the Gibbs state has unit trace. -/
theorem gibbs_trace_one {n : ℕ} [NeZero n] {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (β : ℝ) : (gibbsState H β).trace = 1 := by
  unfold gibbsState
  rw [Matrix.trace_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (partitionFunction_ne_zero hH β)

/-! ### 2. Modular Hamiltonian, modular flow, and Heisenberg evolution -/

/-- The modular Hamiltonian `K = β H + (log Z) · 1` of the Gibbs state `ρ = exp(-β H) / Z`,
satisfying `ρ = exp(-K)`. -/
def modularHamiltonian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (β : ℂ) • H + (Complex.log (partitionFunction H β)) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- The Gibbs state is the exponential of minus its modular Hamiltonian: `ρ = exp(-K)`. -/
theorem gibbsState_eq_exp_neg_modularHamiltonian {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsState H β = NormedSpace.exp (-modularHamiltonian H β) := by
  have hcomm : Commute ((-(β : ℂ)) • H)
      ((-Complex.log (partitionFunction H β)) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    commute_smul_one _ _
  have hnegK : -modularHamiltonian H β =
      (-(β : ℂ)) • H +
        (-Complex.log (partitionFunction H β)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [modularHamiltonian, neg_smul, add_comm]
  rw [hnegK, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Complex.exp_neg, Complex.exp_log (partitionFunction_ne_zero hH β)]
  rfl

/-- Complexified modular power `ρ^{i z} = exp(-i z K)` for complex parameter `z`, where
`K = β H + (log Z) · 1` is the modular Hamiltonian. -/
def modularPower {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((-(Complex.I * z)) • modularHamiltonian H β)

/-- Real-parameter modular flow `σ_s(A) = ρ^{i s} A ρ^{-i s}` of the Gibbs state. -/
def modularFlow {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) (s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  modularPower H β (s : ℂ) * A * modularPower H β (-(s : ℂ))

/-- Complex-time Heisenberg evolution `α_z(A) = exp(i z H) A exp(-i z H)`.
Restricting to `z = t ∈ ℝ` gives real-time unitary evolution; evaluating at `z = i β` gives
imaginary-time conjugation `exp(-β H) A exp(β H)`. -/
def heisenbergComplex {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((Complex.I * z) • H) * A * NormedSpace.exp ((-(Complex.I * z)) • H)

/-- Real-time Heisenberg evolution `α_t(A) = exp(i t H) A exp(-i t H)`. -/
def heisenbergEvolution {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  heisenbergComplex H (t : ℂ) A

/-- Factorizing `ρ^{i z} = Z^{-i z} · exp(-i β z H)` via commuting exponentials. -/
theorem modularPower_factor {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) (z : ℂ) :
    modularPower H β z =
      Complex.exp (-(Complex.I * z) * Complex.log (partitionFunction H β)) •
        NormedSpace.exp ((-(Complex.I * z) * (β : ℂ)) • H) := by
  unfold modularPower modularHamiltonian
  rw [smul_add, smul_smul, smul_smul]
  have hcomm : Commute ((-(Complex.I * z) * (β : ℂ)) • H)
      ((-(Complex.I * z) * Complex.log (partitionFunction H β)) •
        (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    commute_smul_one _ _
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, Matrix.mul_smul, Matrix.mul_one]

/-- **Modular flow equals Heisenberg time evolution at `t = -β s`.**
Conjugating by `ρ^{i s} = exp(-i s (β H + (log Z) · 1))` cancels the normalization scalar
`Z^{± i s}` via commuting exponentials, yielding `σ_s(A) = α_{-β s}(A)`. -/
theorem modular_flow_is_time_evolution {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β s : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    modularFlow H β s A = heisenbergEvolution H (-(β * s)) A := by
  unfold modularFlow heisenbergEvolution heisenbergComplex
  rw [modularPower_factor H β (s : ℂ), modularPower_factor H β (-(s : ℂ))]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscalar :
      Complex.exp (-(Complex.I * -(s : ℂ)) * Complex.log (partitionFunction H β)) *
        Complex.exp (-(Complex.I * (s : ℂ)) * Complex.log (partitionFunction H β)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -(Complex.I * -(s : ℂ)) * Complex.log (partitionFunction H β) +
        -(Complex.I * (s : ℂ)) * Complex.log (partitionFunction H β) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  rw [hscalar, one_smul]
  have h1 : -(Complex.I * (s : ℂ)) * (β : ℂ) = Complex.I * ((-(β * s) : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : -(Complex.I * -(s : ℂ)) * (β : ℂ) = -(Complex.I * ((-(β * s) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [h1, h2]

/-- Complex-time Heisenberg evolution at `z = 0` is the identity. -/
theorem heisenbergComplex_zero {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergComplex H 0 A = A := by
  simp [heisenbergComplex]

/-- Complex-time Heisenberg evolution is a one-parameter group homomorphism in `z : ℂ`. -/
theorem heisenbergComplex_add {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergComplex H (z + w) A = heisenbergComplex H z (heisenbergComplex H w A) := by
  unfold heisenbergComplex
  have hL : Complex.I * (z + w) = Complex.I * z + Complex.I * w := by ring
  have hR : -(Complex.I * z + Complex.I * w) = -(Complex.I * w) + -(Complex.I * z) := by ring
  rw [hL, hR, exp_add_smul_self, exp_add_smul_self]
  simp only [Matrix.mul_assoc]

/-- Complex-time Heisenberg evolution is multiplicative on observables. -/
theorem heisenbergComplex_mul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergComplex H z (A * B) = heisenbergComplex H z A * heisenbergComplex H z B := by
  unfold heisenbergComplex
  calc
    NormedSpace.exp ((Complex.I * z) • H) * (A * B) * NormedSpace.exp ((-(Complex.I * z)) • H)
        = NormedSpace.exp ((Complex.I * z) • H) * A *
            (NormedSpace.exp ((-(Complex.I * z)) • H) * NormedSpace.exp ((Complex.I * z) • H)) *
            B * NormedSpace.exp ((-(Complex.I * z)) • H) := by
          rw [exp_neg_smul_mul_exp_smul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp ((Complex.I * z) • H) * A * NormedSpace.exp ((-(Complex.I * z)) • H)) *
          (NormedSpace.exp ((Complex.I * z) • H) * B * NormedSpace.exp ((-(Complex.I * z)) • H)) := by
          simp only [Matrix.mul_assoc]

/-- Real-time Heisenberg evolution at `t = 0` is the identity. -/
theorem heisenbergEvolution_zero {n : ℕ} (H A : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergEvolution H 0 A = A := by
  simpa [heisenbergEvolution] using heisenbergComplex_zero H A

/-- Real-time Heisenberg evolution satisfies the group law `α_{t₁ + t₂} = α_{t₁} ∘ α_{t₂}`. -/
theorem heisenbergEvolution_add {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (t₁ t₂ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergEvolution H (t₁ + t₂) A =
      heisenbergEvolution H t₁ (heisenbergEvolution H t₂ A) := by
  unfold heisenbergEvolution
  rw [Complex.ofReal_add]
  exact heisenbergComplex_add H (t₁ : ℂ) (t₂ : ℂ) A

/-- Modular flow at `s = 0` is the identity. -/
theorem modularFlow_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    modularFlow H β 0 A = A := by
  rw [modular_flow_is_time_evolution]
  simpa using heisenbergEvolution_zero H A

/-- Modular flow satisfies the group law `σ_{s₁ + s₂} = σ_{s₁} ∘ σ_{s₂}`. -/
theorem modularFlow_add {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β s₁ s₂ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    modularFlow H β (s₁ + s₂) A = modularFlow H β s₁ (modularFlow H β s₂ A) := by
  rw [modular_flow_is_time_evolution, modular_flow_is_time_evolution,
    modular_flow_is_time_evolution]
  have h : -(β * (s₁ + s₂)) = -(β * s₁) + -(β * s₂) := by ring
  rw [h]
  exact heisenbergEvolution_add H (-(β * s₁)) (-(β * s₂)) A

/-- Inverting the thermal-time scaling `t = -β s` for `β ≠ 0`: real-time Heisenberg evolution
equals modular flow at modular parameter `s = -t / β`. -/
theorem heisenbergEvolution_eq_modularFlow {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    {β : ℝ} (hβ : β ≠ 0) (t : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergEvolution H t A = modularFlow H β (-(t / β)) A := by
  rw [modular_flow_is_time_evolution]
  have ht : -(β * -(t / β)) = t := by
    field_simp [hβ]
  rw [ht]

/-! ### 3. The KMS condition for the finite-dimensional Gibbs state -/

/-- Imaginary-time Heisenberg evolution at `z = i β` is conjugation by `exp(∓ β H)`:
`α_{i β}(B) = exp(-β H) B exp(β H)`. -/
theorem heisenbergComplex_imag_beta {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    heisenbergComplex H ((β : ℂ) * Complex.I) B =
      NormedSpace.exp ((-(β : ℂ)) • H) * B * NormedSpace.exp ((β : ℂ) • H) := by
  unfold heisenbergComplex
  have h1 : Complex.I * ((β : ℂ) * Complex.I) = -(β : ℂ) := by
    calc
      Complex.I * ((β : ℂ) * Complex.I) = (β : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (β : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = -(β : ℂ) := by ring
  rw [h1, neg_neg]

/-- **KMS condition for the finite-dimensional Gibbs state.**
For every `A, B : Matrix (Fin n) (Fin n) ℂ`,
`tr(ρ A α_{i β}(B)) = tr(ρ B A)`,
where `α_{i β}(B) = exp(-β H) B exp(β H)` is Heisenberg evolution continued to imaginary time
`i β`. The proof uses only `exp(β H) exp(-β H) = 1` and cyclicity of `Matrix.trace`. -/
theorem kms_condition {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (gibbsState H β * A * heisenbergComplex H ((β : ℂ) * Complex.I) B).trace =
      (gibbsState H β * B * A).trace := by
  rw [heisenbergComplex_imag_beta]
  unfold gibbsState gibbsUnnormalized
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  set Eneg : Matrix (Fin n) (Fin n) ℂ := NormedSpace.exp ((-(β : ℂ)) • H)
  set Epos : Matrix (Fin n) (Fin n) ℂ := NormedSpace.exp ((β : ℂ) • H)
  have hcancel : Epos * Eneg = 1 := exp_smul_mul_exp_neg_smul H (β : ℂ)
  calc
    (Eneg * A * (Eneg * B * Epos)).trace
        = ((Eneg * A * Eneg * B) * Epos).trace := by simp only [Matrix.mul_assoc]
    _ = (Epos * (Eneg * A * Eneg * B)).trace := Matrix.trace_mul_comm _ _
    _ = ((Epos * Eneg) * (A * (Eneg * B))).trace := by simp only [Matrix.mul_assoc]
    _ = (A * (Eneg * B)).trace := by rw [hcancel, Matrix.one_mul]
    _ = ((Eneg * B) * A).trace := Matrix.trace_mul_comm _ _
    _ = (Eneg * B * A).trace := by simp only [Matrix.mul_assoc]

/-- Shifted KMS condition at arbitrary complex time `z : ℂ`:
`tr(ρ A α_{z + i β}(B)) = tr(ρ α_z(B) A)`. -/
theorem kms_condition_shifted {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) (z : ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (gibbsState H β * A * heisenbergComplex H (z + (β : ℂ) * Complex.I) B).trace =
      (gibbsState H β * heisenbergComplex H z B * A).trace := by
  rw [add_comm z ((β : ℂ) * Complex.I), heisenbergComplex_add]
  exact kms_condition H β A (heisenbergComplex H z B)

/-- Real-time KMS boundary identity: `tr(ρ A α_{t + i β}(B)) = tr(ρ α_t(B) A)`. -/
theorem kms_condition_real_time {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (β t : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (gibbsState H β * A * heisenbergComplex H ((t : ℂ) + (β : ℂ) * Complex.I) B).trace =
      (gibbsState H β * heisenbergEvolution H t B * A).trace :=
  kms_condition_shifted H β (t : ℂ) A B

/-- The Gibbs expectation value is invariant under complex-time (and hence real-time and
modular) evolution: `tr(ρ α_z(A)) = tr(ρ A)`. -/
theorem gibbs_expectation_heisenbergComplex_invariant {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (β : ℝ) (z : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (gibbsState H β * heisenbergComplex H z A).trace = (gibbsState H β * A).trace := by
  unfold gibbsState gibbsUnnormalized heisenbergComplex
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have hcomm : Commute (NormedSpace.exp ((-(β : ℂ)) • H))
      (NormedSpace.exp ((Complex.I * z) • H)) := by
    simp only [Commute, SemiconjBy]
    rw [← exp_add_smul_self, ← exp_add_smul_self, add_comm]
  calc
    (NormedSpace.exp ((-(β : ℂ)) • H) *
        (NormedSpace.exp ((Complex.I * z) • H) * A *
          NormedSpace.exp ((-(Complex.I * z)) • H))).trace
        = ((NormedSpace.exp ((-(β : ℂ)) • H) *
            NormedSpace.exp ((Complex.I * z) • H) * A) *
            NormedSpace.exp ((-(Complex.I * z)) • H)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp ((-(Complex.I * z)) • H) *
          (NormedSpace.exp ((-(β : ℂ)) • H) *
            NormedSpace.exp ((Complex.I * z) • H) * A)).trace := Matrix.trace_mul_comm _ _
    _ = (NormedSpace.exp ((-(Complex.I * z)) • H) *
          (NormedSpace.exp ((Complex.I * z) • H) *
            NormedSpace.exp ((-(β : ℂ)) • H) * A)).trace := by
          rw [hcomm.eq]
    _ = ((NormedSpace.exp ((-(Complex.I * z)) • H) *
            NormedSpace.exp ((Complex.I * z) • H)) *
          (NormedSpace.exp ((-(β : ℂ)) • H) * A)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp ((-(β : ℂ)) • H) * A).trace := by
          rw [exp_neg_smul_mul_exp_smul, Matrix.one_mul]

/-- The Gibbs expectation value is invariant under the modular flow. -/
theorem gibbs_expectation_modularFlow_invariant {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (β s : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (gibbsState H β * modularFlow H β s A).trace = (gibbsState H β * A).trace := by
  rw [modular_flow_is_time_evolution]
  exact gibbs_expectation_heisenbergComplex_invariant H β ((-(β * s) : ℝ) : ℂ) A

/-! ### 4. Faithful positive trace in finite dimension (no finite-dimensional type III algebra) -/

/-- A faithful, positive, tracial `ℂ`-linear functional on a complex star-ring.
Existence of such a functional rules out type III (traceless) structure. -/
structure IsFaithfulPositiveTrace {Alg : Type*} [Ring Alg] [StarRing Alg] [Module ℂ Alg]
    (τ : Alg → ℂ) : Prop where
  /-- `ℂ`-linearity. -/
  linear : ∀ (a b : ℂ) (x y : Alg), τ (a • x + b • y) = a * τ x + b * τ y
  /-- Traciality: `τ(x y) = τ(y x)`. -/
  tracial : ∀ x y : Alg, τ (x * y) = τ (y * x)
  /-- Positivity: `τ(x* x)` is real and nonnegative in `ℂ`. -/
  pos : ∀ x : Alg, 0 ≤ τ (star x * x)
  /-- Faithfulness: `τ(x* x) = 0` forces `x = 0`. -/
  faithful : ∀ x : Alg, τ (star x * x) = 0 → x = 0

/-- **The matrix algebra `Matrix (Fin n) (Fin n) ℂ` carries a faithful positive trace.**
On `Matrix (Fin n) (Fin n) ℂ`, `Matrix.trace` is `ℂ`-linear, tracial (`tr(A B) = tr(B A)`),
positive (`0 ≤ tr(Aᴴ A)`), and faithful (`tr(Aᴴ A) = 0 → A = 0`).

A full matrix algebra is therefore never type III: a traceless type III algebra cannot be
isomorphic to it. -/
theorem finite_dim_has_faithful_trace (n : ℕ) :
    IsFaithfulPositiveTrace (Matrix.trace : Matrix (Fin n) (Fin n) ℂ → ℂ) where
  linear a b A B := by
    simp [Matrix.trace_add, Matrix.trace_smul]
  tracial A B := Matrix.trace_mul_comm A B
  pos A := by
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
  faithful A h := by
    rw [Matrix.star_eq_conjTranspose] at h
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h

/-- Explicit unpackaged form of `finite_dim_has_faithful_trace`: traciality, positivity,
faithfulness, and finite trace `n` on the identity matrix. -/
theorem finite_dim_trace_properties (n : ℕ) :
    (∀ A B : Matrix (Fin n) (Fin n) ℂ, (A * B).trace = (B * A).trace) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, 0 ≤ (Aᴴ * A).trace) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ, (Aᴴ * A).trace = 0 → A = 0) ∧
    (1 : Matrix (Fin n) (Fin n) ℂ).trace = (n : ℂ) := by
  have hτ := finite_dim_has_faithful_trace n
  refine ⟨hτ.tracial, ?_, ?_, ?_⟩
  · intro A
    simpa [Matrix.star_eq_conjTranspose] using hτ.pos A
  · intro A hA
    exact hτ.faithful A (by simpa [Matrix.star_eq_conjTranspose] using hA)
  · simp [Matrix.trace_one]

/-- For `n > 0`, the normalized trace `A ↦ n⁻¹ · tr(A)` is a faithful positive tracial state
(taking value `1` on the identity). -/
theorem finite_dim_tracial_state (n : ℕ) [NeZero n] :
    IsFaithfulPositiveTrace
        (fun A : Matrix (Fin n) (Fin n) ℂ => ((n : ℂ)⁻¹) * A.trace) ∧
      ((n : ℂ)⁻¹) * (1 : Matrix (Fin n) (Fin n) ℂ).trace = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_cpos : (0 : ℂ) < (n : ℂ) := Complex.pos_iff.mpr ⟨hn_pos, by simp⟩
  have hinv_pos : (0 : ℂ) < (n : ℂ)⁻¹ := complex_inv_pos_of_pos hn_cpos
  have hinv_ne : (n : ℂ)⁻¹ ≠ 0 := hinv_pos.ne'
  have hτ := finite_dim_has_faithful_trace n
  refine ⟨?_, ?_⟩
  · refine
      { linear := fun a b A B => by
          rw [hτ.linear]
          ring
        tracial := fun A B => by
          rw [hτ.tracial]
        pos := fun A => mul_nonneg hinv_pos.le (hτ.pos A)
        faithful := fun A hA => by
          have h0 : (star A * A).trace = 0 := (mul_eq_zero.mp hA).resolve_left hinv_ne
          exact hτ.faithful A h0 }
  · simp [Matrix.trace_one, inv_mul_cancel₀ hn_cpos.ne']

/-- Pulling back a faithful positive trace along a `ℂ`-star-algebra isomorphism yields a
faithful positive trace on the domain. -/
theorem isFaithfulPositiveTrace_comp_starAlgEquiv
    {A B : Type*} [Ring A] [StarRing A] [Module ℂ A] [Ring B] [StarRing B] [Module ℂ B]
    (e : A ≃⋆ₐ[ℂ] B) {τ : B → ℂ} (hτ : IsFaithfulPositiveTrace τ) :
    IsFaithfulPositiveTrace (fun x : A => τ (e x)) where
  linear a b x y := by
    rw [map_add, map_smul, map_smul]
    exact hτ.linear a b (e x) (e y)
  tracial x y := by
    rw [map_mul, map_mul]
    exact hτ.tracial (e x) (e y)
  pos x := by
    rw [map_mul, map_star]
    exact hτ.pos (e x)
  faithful x hx := by
    rw [map_mul, map_star] at hx
    have h0 : e x = 0 := hτ.faithful (e x) hx
    exact e.injective (h0.trans (map_zero e).symm)

/-! ### 5. Named physical premises (structures, not global postulates) -/

/-- **Physical premise (Thermal-Time Hypothesis).**
This structure packages the hypothesis that on an observable algebra `Alg` with a state `ω`
and modular flow `modularFlow`, physical time evolution `timeFlow` coincides with the modular
flow up to a positive inverse-temperature scale `β > 0`:
`σ_s(A) = α_{-β s}(A)`.

This is a **named premise**, not proved here in infinite dimension. In finite dimension it is
witnessed explicitly by the Gibbs state (`gibbsThermalTimePremise`). -/
structure ThermalTimePremise where
  /-- Algebra of observables. -/
  Alg : Type
  /-- Expectation functional of the state. -/
  ω : Alg → ℂ
  /-- Modular automorphism group `s ↦ σ_s` of the state `ω`. -/
  modularFlow : ℝ → Alg → Alg
  /-- Physical time evolution `t ↦ α_t`. -/
  timeFlow : ℝ → Alg → Alg
  /-- Inverse temperature scale relating modular parameter `s` and physical time `t = -β s`. -/
  β : ℝ
  /-- Positivity of the inverse temperature scale. -/
  β_pos : 0 < β
  /-- Modular flow is the identity at `s = 0`. -/
  modularFlow_zero : ∀ A, modularFlow 0 A = A
  /-- Modular flow is a one-parameter group action. -/
  modularFlow_add : ∀ s₁ s₂ A, modularFlow (s₁ + s₂) A = modularFlow s₁ (modularFlow s₂ A)
  /-- The state `ω` is stationary under its own modular flow. -/
  state_modular_invariant : ∀ s A, ω (modularFlow s A) = ω A
  /-- **Thermal-time premise:** modular flow at `s` equals physical time evolution at `t = -β s`. -/
  physical_eq_modular : ∀ s A, modularFlow s A = timeFlow (-(β * s)) A

namespace ThermalTimePremise

/-- **Consequence of `ThermalTimePremise`.** Physical time evolution at `t` equals modular flow
at `s = -t / β`. -/
theorem timeFlow_eq_modularFlow (P : ThermalTimePremise) (t : ℝ) (A : P.Alg) :
    P.timeFlow t A = P.modularFlow (-(t / P.β)) A := by
  rw [P.physical_eq_modular]
  have ht : -(P.β * -(t / P.β)) = t := by
    field_simp [P.β_pos.ne']
  rw [ht]

/-- **Connection to `Unification.ThermalTime`.** Physical time evolution at `t` evaluates the
modular flow at minus the thermal time `Unification.ThermalTime.thermalTime 1 P.β t = t / β`. -/
theorem timeFlow_eq_modularFlow_thermalTime (P : ThermalTimePremise) (t : ℝ) (A : P.Alg) :
    P.timeFlow t A = P.modularFlow (-Unification.ThermalTime.thermalTime 1 P.β t) A :=
  P.timeFlow_eq_modularFlow t A

/-- **Consequence of `ThermalTimePremise`.** Physical time evolution at `t = 0` is the identity. -/
theorem timeFlow_zero (P : ThermalTimePremise) (A : P.Alg) :
    P.timeFlow 0 A = A := by
  rw [P.timeFlow_eq_modularFlow]
  simpa using P.modularFlow_zero A

/-- **Consequence of `ThermalTimePremise`.** Physical time evolution inherits the group law
`α_{t₁ + t₂} = α_{t₁} ∘ α_{t₂}` from the modular flow. -/
theorem timeFlow_add (P : ThermalTimePremise) (t₁ t₂ : ℝ) (A : P.Alg) :
    P.timeFlow (t₁ + t₂) A = P.timeFlow t₁ (P.timeFlow t₂ A) := by
  rw [P.timeFlow_eq_modularFlow, P.timeFlow_eq_modularFlow, P.timeFlow_eq_modularFlow]
  have h : -((t₁ + t₂) / P.β) = -(t₁ / P.β) + -(t₂ / P.β) := by
    field_simp [P.β_pos.ne']
    ring
  rw [h]
  exact P.modularFlow_add (-(t₁ / P.β)) (-(t₂ / P.β)) A

/-- **Consequence of `ThermalTimePremise`.** Because the state `ω` is invariant under its
modular flow, it is stationary under physical time evolution. -/
theorem timeFlow_preserves_state (P : ThermalTimePremise) (t : ℝ) (A : P.Alg) :
    P.ω (P.timeFlow t A) = P.ω A := by
  rw [P.timeFlow_eq_modularFlow]
  exact P.state_modular_invariant (-(t / P.β)) A

end ThermalTimePremise

/-- **Finite-dimensional consistency witness.** Every finite-dimensional Gibbs system
`(Matrix (Fin n) (Fin n) ℂ, H, β > 0)` satisfies `ThermalTimePremise`, proved directly from
`modular_flow_is_time_evolution` and `gibbs_expectation_modularFlow_invariant`. -/
def gibbsThermalTimePremise {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) {β : ℝ} (hβ : 0 < β) :
    ThermalTimePremise where
  Alg := Matrix (Fin n) (Fin n) ℂ
  ω A := (gibbsState H β * A).trace
  modularFlow := modularFlow H β
  timeFlow := heisenbergEvolution H
  β := β
  β_pos := hβ
  modularFlow_zero := modularFlow_zero H β
  modularFlow_add := modularFlow_add H β
  state_modular_invariant := gibbs_expectation_modularFlow_invariant H β
  physical_eq_modular := modular_flow_is_time_evolution H β

/-- **Physical premise (Detector-Clock Crossed Product, Type III → Type II).**
This structure packages the operator-algebraic crossed-product mechanism as an explicit named
premise (never a global postulate):
- The algebra `AlgIII` of local observables in the infinite-dimensional whole is type III: it
  admits no faithful positive tracial linear functional (`no_trace_on_whole`).
- Adjoining a finite detector's clock produces a crossed-product algebra `AlgII` (with star-algebra
  embedding `embed : AlgIII →⋆ₐ[ℂ] AlgII`) that is type II: it admits a faithful positive trace
  `crossedTrace`, with which states acquire unit-trace density operators and a well-defined real
  entropy functional `entropy` (determined up to an overall state-independent additive constant
  from the normalization of the trace). -/
-- Terminology: the finite clock adjoined here is called an "observer" in the operator-algebra
-- literature; in this ontology it is a detector (a finite channel). The observer proper is a
-- high-dimensional system, which can resonate with what it couples to without writing a record.
structure DetectorClockCrossedProduct where
  /-- Observable algebra of the infinite-dimensional whole (type III). -/
  AlgIII : Type
  [ringIII : Ring AlgIII]
  [starRingIII : StarRing AlgIII]
  [algIII : Algebra ℂ AlgIII]
  /-- **Type III premise:** no faithful positive tracial linear functional exists on `AlgIII`. -/
  no_trace_on_whole : ¬ ∃ τ : AlgIII → ℂ, IsFaithfulPositiveTrace τ
  /-- Crossed-product algebra after adjoining an detector clock (type II). -/
  AlgII : Type
  [ringII : Ring AlgII]
  [starRingII : StarRing AlgII]
  [algII : Algebra ℂ AlgII]
  /-- Embedding of the whole's local observables into the detector-clock crossed product. -/
  embed : AlgIII →⋆ₐ[ℂ] AlgII
  /-- Semifinite trace on the type II crossed-product algebra. -/
  crossedTrace : AlgII → ℂ
  /-- **Type II premise:** the crossed-product algebra admits a faithful positive trace. -/
  crossedTrace_faithful : IsFaithfulPositiveTrace crossedTrace
  /-- States on the crossed-product algebra. -/
  State : Type
  /-- Density operator associated to each state with respect to `crossedTrace`. -/
  density : State → AlgII
  /-- Each density operator is normalized to trace `1` under `crossedTrace`. -/
  density_trace_one : ∀ ψ, crossedTrace (density ψ) = 1
  /-- Entropy functional on states made definable by `crossedTrace`. -/
  entropy : State → ℝ

attribute [instance]
  DetectorClockCrossedProduct.ringIII
  DetectorClockCrossedProduct.starRingIII
  DetectorClockCrossedProduct.algIII
  DetectorClockCrossedProduct.ringII
  DetectorClockCrossedProduct.starRingII
  DetectorClockCrossedProduct.algII

namespace DetectorClockCrossedProduct

/-- **Consequence of `DetectorClockCrossedProduct` and `finite_dim_has_faithful_trace`.**
The traceless algebra `AlgIII` cannot be star-algebra isomorphic to `Matrix (Fin n) (Fin n) ℂ`
for any finite dimension `n : ℕ`: a traceless algebra cannot be isomorphic to a full matrix
algebra. -/
theorem typeIII_not_iso_finite_matrix (P : DetectorClockCrossedProduct) (n : ℕ) :
    IsEmpty (P.AlgIII ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun e =>
    P.no_trace_on_whole
      ⟨fun x => (e x).trace,
        isFaithfulPositiveTrace_comp_starAlgEquiv e (finite_dim_has_faithful_trace n)⟩⟩

/-- **Consequence of `DetectorClockCrossedProduct`.**
Adjoining the detector clock strictly changes the algebraic type: `AlgIII` (traceless) cannot
be star-algebra isomorphic to `AlgII` (which carries `crossedTrace`). -/
theorem typeIII_not_iso_crossedProduct (P : DetectorClockCrossedProduct) :
    IsEmpty (P.AlgIII ≃⋆ₐ[ℂ] P.AlgII) :=
  ⟨fun e =>
    P.no_trace_on_whole
      ⟨fun x => P.crossedTrace (e x),
        isFaithfulPositiveTrace_comp_starAlgEquiv e P.crossedTrace_faithful⟩⟩

/-- **Consequence of `DetectorClockCrossedProduct`.**
The crossed-product algebra with the detector clock admits a faithful positive trace. -/
theorem crossedProduct_has_trace (P : DetectorClockCrossedProduct) :
    ∃ τ : P.AlgII → ℂ, IsFaithfulPositiveTrace τ :=
  ⟨P.crossedTrace, P.crossedTrace_faithful⟩

/-- **Consequence of `DetectorClockCrossedProduct`.**
Every state in the clock-adjoined type II algebra has a normalized density operator and a
defined real entropy value. -/
theorem entropy_defined_with_clock (P : DetectorClockCrossedProduct) (ψ : P.State) :
    ∃ (ρ : P.AlgII) (S : ℝ), P.crossedTrace ρ = 1 ∧ S = P.entropy ψ :=
  ⟨P.density ψ, P.entropy ψ, P.density_trace_one ψ, rfl⟩

/-- **An additive constant cancels in entropy differences.**
For any `c : ℝ`, `(S(ψ₁) + c) - (S(ψ₂) + c) = S(ψ₁) - S(ψ₂)`; this is arithmetic. The physical
reading, that rescaling the trace in a type II algebra shifts every state's entropy by the same
constant, is external: `entropy` is an unconstrained field of the premise and is not tied to
`crossedTrace` here. -/
theorem entropyDiff_invariant_under_shift (P : DetectorClockCrossedProduct) (c : ℝ)
    (ψ₁ ψ₂ : P.State) :
    (P.entropy ψ₁ + c) - (P.entropy ψ₂ + c) = P.entropy ψ₁ - P.entropy ψ₂ := by
  ring

end DetectorClockCrossedProduct

end

end Unification.ModularTime
