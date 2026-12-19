import Unification.RegistrationHeat.RelEntConvex
import Unification.ModularTime

/-!
# The record's own time is its modular flow (finite cut)

Section T of `docs/REGISTRATION_HEAT.md`. Rung: a finite cut, density matrices on `ℂ^ι`
(`MeasurementAsErasure.DensityMatrix`). The ontology's modes are infinite-dimensional; what the
infinite case needs is listed in the doc (the modular operator of a cyclic separating vector,
Tomita–Takesaki), and nothing here proves it.

**§1. The flow a state defines.** For a faithful state `ρ` (`Faithful`: positive definite) the
**modular Hamiltonian** is `K = −ln ρ` (`modHam`, built from the library's `matrixLog`), and the
record's flow is `α_τ(A) = ρ^{−iτ} A ρ^{iτ} = e^{iτK} A e^{−iτK}` (`recordFlow`, `recordFlow_eq_exp`),
`τ ∈ ℂ`. No clock enters: the flow is built from `ρ` alone. Proved:

* `recordFlow_add`, `recordFlow_mul`: a one-parameter group of algebra automorphisms;
* `recordFlow_state`, `trace_recordFlow`: `ρ` is invariant and so is every expectation in `ρ`;
* `kms`, `kms_shifted`: the KMS identity at inverse temperature `1` in the flow parameter,
  `tr(ρ A α_i(B)) = tr(ρ B A)`, where `α_i(B) = ρ B ρ^{−1}`;
* `kms_iff`: for a state that is not maximally mixed, the identity holds at imaginary parameter `iθ`
  **only** at `θ = 1`. The period is fixed by the state; it is not a choice.
* `mat_eq_exp_neg_modHam`, `eq_gibbsState`: `ρ = e^{−K}`, and for `ι = Fin n` the state *is*
  `ModularTime.gibbsState K 1` (partition function `1`): every faithful state is the Gibbs state of
  its own modular Hamiltonian at `β = 1`, and `recordFlow` is `ModularTime.heisenbergComplex K`
  (`recordFlow_eq_heisenberg`).

**§2. The weights of a registration in the state's own basis are Boltzmann weights.**
`trace_mul_eigenProj`: the weight of the `i`-th eigenvector is `e^{−k_i}`, `k_i = −ln p_i` the
eigenvalue of `K`; `partition_eq_one`: `Z = Σ e^{−k_i} = 1`; `entropy_eq_mean_modEig`:
`S(ρ) = Σ e^{−k_i} k_i`, the mean modular energy. This is an identity (`p = e^{ln p}`), not a
derivation of the trace rule.

**§3. `ModularIsBoost` (NAMED HYPOTHESIS) and the `2π`.** The hypothesis says the record's modular
Hamiltonian is `2π/ħ` times a boost charge `B` (an action) up to a scalar:
`K = (2π/ħ) B + c`. Then the record's flow at parameter `s` is the boost by angle `η = 2πs`
(`recordFlow_eq_boostFlow`); along a clock whose boost angle is `η = κ t` (`properFlow`), the state
satisfies the KMS identity at imaginary `t = iβ` exactly when `β = 2π/κ` (`kms_proper_iff`), i.e. at
temperature `ħ/β = ħκ/2π` and at no other (`kms_temperature_iff`). With `HorizonGeometry`'s `κ`, `ħ`,
the field `unruh_temp` is then a consequence (`unruh_temp_of_kms`): the `2π` is the KMS period.

COMPARISON (no proof uses it): Bisognano–Wichmann (1975–76) proves for the vacuum of a Wightman
field restricted to a Rindler wedge that the modular group is the boost, `Δ^{it} = U(Λ(−2πt))`;
Connes–Rovelli (1994) propose that the thermal time of a state is its modular flow. The finite
statements of §1 are the standard finite-dimensional modular theory (Tomita–Takesaki for a full
matrix algebra); they are formalisations of known arguments.
-/

namespace Unification.RegistrationCore.ModularFlow

open MeasurementAsErasure Matrix NormedSpace
open scoped ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## §0. Spectral calculus of a state -/

/-- The eigenbasis of `ρ` (columns), a unitary. -/
abbrev eb (ρ : DensityMatrix ι) : Matrix ι ι ℂ := ρ.isHermitian.eigenvectorUnitary.val

/-- The eigenvalues of `ρ`. -/
abbrev ew (ρ : DensityMatrix ι) : ι → ℝ := ρ.isHermitian.eigenvalues

theorem eb_star_mul (ρ : DensityMatrix ι) : star (eb ρ) * eb ρ = 1 :=
  ρ.isHermitian.eigenvectorUnitary.2.1

theorem eb_mul_star (ρ : DensityMatrix ι) : eb ρ * star (eb ρ) = 1 :=
  ρ.isHermitian.eigenvectorUnitary.2.2

/-- `g(ρ) = U diag(g(p)) Uᴴ` for a complex-valued `g`. -/
def spec (ρ : DensityMatrix ι) (g : ℝ → ℂ) : Matrix ι ι ℂ :=
  eb ρ * diagonal (fun i => g (ew ρ i)) * star (eb ρ)

theorem conj_mul_conj (ρ : DensityMatrix ι) (X Y : Matrix ι ι ℂ) :
    eb ρ * X * star (eb ρ) * (eb ρ * Y * star (eb ρ)) = eb ρ * (X * Y) * star (eb ρ) := by
  calc eb ρ * X * star (eb ρ) * (eb ρ * Y * star (eb ρ))
      = eb ρ * X * (star (eb ρ) * eb ρ) * Y * star (eb ρ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [eb_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem trace_conj (ρ : DensityMatrix ι) (X : Matrix ι ι ℂ) :
    (eb ρ * X * star (eb ρ)).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eb_star_mul, Matrix.one_mul]

theorem spec_mul (ρ : DensityMatrix ι) (g h : ℝ → ℂ) :
    spec ρ g * spec ρ h = spec ρ (fun x => g x * h x) := by
  unfold spec; rw [conj_mul_conj, diagonal_mul_diagonal]

theorem spec_one (ρ : DensityMatrix ι) : spec ρ (fun _ => 1) = 1 := by
  unfold spec; rw [diagonal_one, Matrix.mul_one, eb_mul_star]

theorem spec_congr (ρ : DensityMatrix ι) {g h : ℝ → ℂ} (hgh : ∀ i, g (ew ρ i) = h (ew ρ i)) :
    spec ρ g = spec ρ h := by
  unfold spec; rw [show (fun i => g (ew ρ i)) = (fun i => h (ew ρ i)) from funext hgh]

theorem spec_comm (ρ : DensityMatrix ι) (g h : ℝ → ℂ) :
    spec ρ g * spec ρ h = spec ρ h * spec ρ g := by
  rw [spec_mul, spec_mul]; congr 1; funext x; ring

theorem spec_neg (ρ : DensityMatrix ι) (g : ℝ → ℂ) : -spec ρ g = spec ρ (fun x => -g x) := by
  unfold spec
  rw [show diagonal (fun i => -g (ew ρ i)) = -diagonal (fun i => g (ew ρ i)) from
    (diagonal_neg _).symm, Matrix.mul_neg, Matrix.neg_mul]

theorem spec_smul (ρ : DensityMatrix ι) (c : ℂ) (g : ℝ → ℂ) :
    c • spec ρ g = spec ρ (fun x => c * g x) := by
  unfold spec
  rw [show diagonal (fun i => c * g (ew ρ i)) = c • diagonal (fun i => g (ew ρ i)) by
    ext i j; by_cases h : i = j <;> simp [h, diagonal_apply], Matrix.mul_smul, Matrix.smul_mul]

/-- The state is its own spectral decomposition. -/
theorem mat_eq_spec (ρ : DensityMatrix ι) : ρ.mat = spec ρ (fun x => (x : ℂ)) := by
  have h : ρ.mat = eb ρ * diagonal (RCLike.ofReal ∘ ew ρ) * star (eb ρ) := by
    simpa [Unitary.conjStarAlgAut_apply] using ρ.isHermitian.spectral_theorem
  rw [h]; rfl

theorem matrixLog_eq_spec (ρ : DensityMatrix ι) :
    matrixLog ρ.isHermitian = spec ρ (fun x => ((Real.log x : ℝ) : ℂ)) := rfl

/-- The matrix exponential of a spectral function is the spectral function of the exponential. -/
theorem exp_spec (ρ : DensityMatrix ι) (g : ℝ → ℂ) :
    NormedSpace.exp (spec ρ g) = spec ρ (fun x => Complex.exp (g x)) := by
  have hinv : (eb ρ)⁻¹ = star (eb ρ) := Matrix.inv_eq_left_inv (eb_star_mul ρ)
  have hunit : IsUnit (eb ρ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse (eb_star_mul ρ))
  unfold spec
  rw [← hinv, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h, diagonal_apply, Complex.exp_eq_exp_ℂ]

/-! ## §1. Modular Hamiltonian and the record's flow -/

/-- A faithful state of the cut: positive definite (every eigenvalue positive). -/
def Faithful (ρ : DensityMatrix ι) : Prop := ρ.mat.PosDef

theorem Faithful.ew_pos {ρ : DensityMatrix ι} (hf : Faithful ρ) (i : ι) : 0 < ew ρ i :=
  hf.eigenvalues_pos i

/-- The **modular Hamiltonian** `K = −ln ρ`. -/
def modHam (ρ : DensityMatrix ι) : Matrix ι ι ℂ := -matrixLog ρ.isHermitian

theorem modHam_eq_spec (ρ : DensityMatrix ι) :
    modHam ρ = spec ρ (fun x => -((Real.log x : ℝ) : ℂ)) := by
  rw [modHam, matrixLog_eq_spec, spec_neg]

theorem spec_isHermitian (ρ : DensityMatrix ι) (g : ℝ → ℝ) :
    (spec ρ (fun x => ((g x : ℝ) : ℂ))).IsHermitian := by
  have hD : (diagonal fun i => ((g (ew ρ i) : ℝ) : ℂ)).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]; congr 1
  unfold spec
  rw [Matrix.star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose _ hD

theorem modHam_isHermitian (ρ : DensityMatrix ι) : (modHam ρ).IsHermitian := by
  rw [modHam_eq_spec]
  simpa using spec_isHermitian ρ (fun x => -Real.log x)

/-- The eigenvalues `k_i = −ln p_i` of the modular Hamiltonian (the modular energies). -/
def modEig (ρ : DensityMatrix ι) (i : ι) : ℝ := -Real.log (ew ρ i)

/-- `ρ^z = e^{z ln ρ}` for `z ∈ ℂ` (on the support; `ln 0 = 0` by convention elsewhere). -/
def modPow (ρ : DensityMatrix ι) (z : ℂ) : Matrix ι ι ℂ :=
  spec ρ (fun x => Complex.exp (z * ((Real.log x : ℝ) : ℂ)))

theorem modPow_add (ρ : DensityMatrix ι) (z w : ℂ) :
    modPow ρ (z + w) = modPow ρ z * modPow ρ w := by
  unfold modPow; rw [spec_mul]; congr 1; funext x; rw [← Complex.exp_add]; ring_nf

theorem modPow_zero (ρ : DensityMatrix ι) : modPow ρ 0 = 1 := by
  unfold modPow; simp only [zero_mul, Complex.exp_zero]; exact spec_one ρ

theorem modPow_comm (ρ : DensityMatrix ι) (z w : ℂ) :
    modPow ρ z * modPow ρ w = modPow ρ w * modPow ρ z := spec_comm ρ _ _

theorem modPow_one {ρ : DensityMatrix ι} (hf : Faithful ρ) : modPow ρ 1 = ρ.mat := by
  rw [mat_eq_spec]
  unfold modPow
  refine spec_congr ρ fun i => ?_
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (hf.ew_pos i)]

theorem modPow_neg_one_mul {ρ : DensityMatrix ι} (hf : Faithful ρ) : modPow ρ (-1) * ρ.mat = 1 := by
  rw [← modPow_one hf, ← modPow_add, neg_add_cancel, modPow_zero]

theorem mul_modPow_neg_one {ρ : DensityMatrix ι} (hf : Faithful ρ) : ρ.mat * modPow ρ (-1) = 1 := by
  rw [← modPow_one hf, ← modPow_add, add_neg_cancel, modPow_zero]

/-- `ρ^z = e^{−z K}`. -/
theorem modPow_eq_exp (ρ : DensityMatrix ι) (z : ℂ) :
    modPow ρ z = NormedSpace.exp ((-z) • modHam ρ) := by
  rw [modHam_eq_spec, spec_smul, exp_spec]
  unfold modPow
  congr 1; funext x; congr 1; ring

/-- **THEOREM**. `ρ = e^{−K}`. -/
theorem mat_eq_exp_neg_modHam {ρ : DensityMatrix ι} (hf : Faithful ρ) :
    ρ.mat = NormedSpace.exp (-modHam ρ) := by
  rw [← modPow_one hf, modPow_eq_exp, neg_one_smul]

/-- The record's flow `α_τ(A) = ρ^{−iτ} A ρ^{iτ}`, `τ ∈ ℂ`. Built from the state alone. -/
def recordFlow (ρ : DensityMatrix ι) (τ : ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  modPow ρ (-(Complex.I * τ)) * A * modPow ρ (Complex.I * τ)

/-- **THEOREM**. `α_τ(A) = e^{iτK} A e^{−iτK}`: the Heisenberg flow generated by `K`. -/
theorem recordFlow_eq_exp (ρ : DensityMatrix ι) (τ : ℂ) (A : Matrix ι ι ℂ) :
    recordFlow ρ τ A = NormedSpace.exp ((Complex.I * τ) • modHam ρ) * A *
      NormedSpace.exp ((-(Complex.I * τ)) • modHam ρ) := by
  rw [recordFlow, modPow_eq_exp, modPow_eq_exp, neg_neg]

theorem modPow_inv_left (ρ : DensityMatrix ι) (z : ℂ) : modPow ρ (-z) * modPow ρ z = 1 := by
  rw [← modPow_add, neg_add_cancel, modPow_zero]

theorem modPow_inv_right (ρ : DensityMatrix ι) (z : ℂ) : modPow ρ z * modPow ρ (-z) = 1 := by
  rw [← modPow_add, add_neg_cancel, modPow_zero]

theorem recordFlow_zero (ρ : DensityMatrix ι) (A : Matrix ι ι ℂ) : recordFlow ρ 0 A = A := by
  simp [recordFlow, modPow_zero]

/-- **THEOREM**. The flow is a one-parameter group. -/
theorem recordFlow_add (ρ : DensityMatrix ι) (τ σ : ℂ) (A : Matrix ι ι ℂ) :
    recordFlow ρ (τ + σ) A = recordFlow ρ τ (recordFlow ρ σ A) := by
  unfold recordFlow
  rw [show -(Complex.I * (τ + σ)) = -(Complex.I * τ) + -(Complex.I * σ) by ring,
    show Complex.I * (τ + σ) = Complex.I * σ + Complex.I * τ by ring, modPow_add, modPow_add]
  simp only [Matrix.mul_assoc]

/-- **THEOREM**. Each `α_τ` is multiplicative. -/
theorem recordFlow_mul (ρ : DensityMatrix ι) (τ : ℂ) (A B : Matrix ι ι ℂ) :
    recordFlow ρ τ (A * B) = recordFlow ρ τ A * recordFlow ρ τ B := by
  unfold recordFlow
  have h := modPow_inv_left ρ (Complex.I * τ)
  calc modPow ρ (-(Complex.I * τ)) * (A * B) * modPow ρ (Complex.I * τ)
      = modPow ρ (-(Complex.I * τ)) * A * (modPow ρ (Complex.I * τ) * modPow ρ (-(Complex.I * τ)))
          * B * modPow ρ (Complex.I * τ) := by
        rw [modPow_inv_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **THEOREM** (the state is invariant under its own flow). -/
theorem recordFlow_state {ρ : DensityMatrix ι} (hf : Faithful ρ) (τ : ℂ) :
    recordFlow ρ τ ρ.mat = ρ.mat := by
  unfold recordFlow
  rw [← modPow_one hf, Matrix.mul_assoc, ← modPow_add, ← modPow_add]
  congr 1; ring

/-- **THEOREM** (every expectation in `ρ` is invariant under the flow). -/
theorem trace_recordFlow {ρ : DensityMatrix ι} (hf : Faithful ρ) (τ : ℂ) (A : Matrix ι ι ℂ) :
    (ρ.mat * recordFlow ρ τ A).trace = (ρ.mat * A).trace := by
  unfold recordFlow
  rw [← modPow_one hf]
  set P := modPow ρ (-(Complex.I * τ))
  set Q := modPow ρ (Complex.I * τ)
  have hQP : Q * P = 1 := modPow_inv_right ρ _
  have hcomm : Q * modPow ρ 1 = modPow ρ 1 * Q := modPow_comm ρ _ _
  calc (modPow ρ 1 * (P * A * Q)).trace = (Q * (modPow ρ 1 * P * A)).trace := by
        rw [Matrix.trace_mul_comm Q]; simp only [Matrix.mul_assoc]
    _ = (modPow ρ 1 * (Q * P) * A).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm]; simp only [Matrix.mul_assoc]
    _ = (modPow ρ 1 * A).trace := by rw [hQP, Matrix.mul_one]

/-- `α_i(B) = ρ B ρ^{−1}`. -/
theorem recordFlow_I {ρ : DensityMatrix ι} (hf : Faithful ρ) (B : Matrix ι ι ℂ) :
    recordFlow ρ Complex.I B = ρ.mat * B * modPow ρ (-1) := by
  unfold recordFlow
  rw [show -(Complex.I * Complex.I) = 1 by rw [Complex.I_mul_I]; ring,
    show Complex.I * Complex.I = -1 by rw [Complex.I_mul_I], modPow_one hf]

/-- **THEOREM** (KMS at inverse temperature `1` in the flow parameter).
`tr(ρ A α_i(B)) = tr(ρ B A)`, i.e. `tr(ρ A ρ B ρ^{−1}) = tr(ρ B A)`. -/
theorem kms {ρ : DensityMatrix ι} (hf : Faithful ρ) (A B : Matrix ι ι ℂ) :
    (ρ.mat * A * recordFlow ρ Complex.I B).trace = (ρ.mat * B * A).trace := by
  rw [recordFlow_I hf]
  calc (ρ.mat * A * (ρ.mat * B * modPow ρ (-1))).trace
      = (modPow ρ (-1) * (ρ.mat * A * (ρ.mat * B))).trace := by
        rw [Matrix.trace_mul_comm (modPow ρ (-1))]; simp only [Matrix.mul_assoc]
    _ = (A * (ρ.mat * B)).trace := by
        rw [show modPow ρ (-1) * (ρ.mat * A * (ρ.mat * B)) = (modPow ρ (-1) * ρ.mat) * (A * (ρ.mat * B))
          by simp only [Matrix.mul_assoc], modPow_neg_one_mul hf, Matrix.one_mul]
    _ = (ρ.mat * B * A).trace := Matrix.trace_mul_comm _ _

/-- **THEOREM** (KMS, shifted). `tr(ρ A α_{τ+i}(B)) = tr(ρ α_τ(B) A)` for every `τ ∈ ℂ`. -/
theorem kms_shifted {ρ : DensityMatrix ι} (hf : Faithful ρ) (τ : ℂ) (A B : Matrix ι ι ℂ) :
    (ρ.mat * A * recordFlow ρ (τ + Complex.I) B).trace =
      (ρ.mat * recordFlow ρ τ B * A).trace := by
  rw [add_comm, recordFlow_add]; exact kms hf A (recordFlow ρ τ B)

end

end Unification.RegistrationCore.ModularFlow
