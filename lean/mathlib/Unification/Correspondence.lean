import Unification.Quantum.Dynamics
import Unification.Quantum.PartialTrace
import Unification.Quantum.Records
import Unification.Quantum.States
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum

/-!
# One correspondence: the ideal matrix fluid is a quantum system; viscosity decoheres it

Referee point (a): "The next theorem should connect the evolving physical state to ρ,
interventions and records to effects, and the actual evolution to the evolution of ρ; ideally
the same correspondence handles all three."

## What is defined
* `ZeitlinFluid`: a trajectory `W : ℝ → Mat_n(ℂ)` of anti-Hermitian vorticity matrices obeying the
  Zeitlin (1991) matrix Euler equation `dW/dt = [P(W), W]` for an arbitrary stream-function map
  `P` sending anti-Hermitian matrices to anti-Hermitian matrices (e.g. the inverse matrix
  Laplacian).
* `Propagator`: a solution `U` of the linear transport equation `dU/dt = P(W(t)) U`, `U(0) = 1`.
* `hamiltonian t = i W(t)` (Hermitian), `effHamiltonian ħ t = i ħ P(W(t))` (Hermitian).
* `ConjEquivariant f`: a matrix function commuting with unitary conjugation. Every polynomial
  (`aeval`), the Gibbs exponential `A ↦ exp(β A)`, and every real scalar function evaluated
  on the finite Hermitian spectrum are proved to be such functions.
* `fluidState f t = f(H(t)) / tr f(H(t))`, `transport U E t = U(t) E U(t)ᴴ`.

## What is assumed
* a differentiable solution in `u(n)` on an interval containing zero;
* a solution `U` of the linear transport equation on the same interval. Everything about `U`
  (unitarity, uniqueness, the conjugation formula) is proved.

## What is derived (`fluid_is_quantum`)
The single map `Ad_{U(t)} : X ↦ U(t) X U(t)ᴴ` carries
* the physical state: `W(t) = Ad_{U(t)} W(0)`, hence `ρ(t) = Ad_{U(t)} ρ(0)`, a density matrix for
  all `t`, obeying the von Neumann equation `dρ/dt = −(i/ħ_N)[H_eff, ρ]`, `ħ_N = 2π/N`;
* the records: the Casimirs `tr W(t)^k` are constant clock-invariant loops, and each density
  matrix defines a normalized positive record functional;
* the interventions: the unitary acts as a star-algebra automorphism and gives a bijection
  of the chosen matrix effects, preserving their Born probabilities. The matrix model
  specifies the available effects. The Lax equation alone supplies their transport.

## Viscosity is decoherence (`viscosity_decoheres`)
For `dW/dt = [P(W), W] + ν L(W)` with `ν > 0` and `L` dissipative in the Hilbert–Schmidt inner
product, with equality only in its kernel (proved for `Σ_a [X_a,[X_a,·]]`), the enstrophy
record `tr(Wᴴ W)` is non-increasing, strictly decreasing across any instant where `L(W) ≠ 0`;
so no unitary conjugation connects the endpoints and the spectrum of `H = iW` changes.
For general `f` no change of `ρ` can be claimed: the scale-invariant state `f(x) = x²` is
unchanged by pure decay `W ↦ sW` (`squareState_scale_invariant`). For the specific affine
(high-temperature) state `ρ_ε = (1 + εH)/tr(1 + εH)` the purity `tr ρ_ε²` strictly decreases, and
`ρ_ε` is a density matrix for `t ≥ 0` when `ε² tr(W(0)ᴴW(0)) ≤ 1` and its normalization
is nonzero. Purity decreases for nonzero `ε` across a strict enstrophy loss.
-/

namespace Unification.Correspondence

open Matrix Filter Set
open scoped Matrix ComplexOrder Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-! ## Section 1: calculus helpers -/

/-- The conjugate transpose as a continuous real-linear map. -/
def conjTransposeCLM : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Aᴴ
      map_add' := fun A B => conjTranspose_add A B
      map_smul' := fun r A => by simp [conjTranspose_smul] }

/-- The trace as a continuous real-linear map. -/
def traceCLM : M →L[ℝ] ℂ := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap

theorem hasDerivAt_conjTranspose {X : ℝ → M} {X' : M} {t : ℝ} (h : HasDerivAt X X' t) :
    HasDerivAt (fun s => (X s)ᴴ) X'ᴴ t :=
  (conjTransposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_trace {X : ℝ → M} {X' : M} {t : ℝ} (h : HasDerivAt X X' t) :
    HasDerivAt (fun s => (X s).trace) X'.trace t :=
  (traceCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t h

/-- A function with zero derivative everywhere is constant. -/
theorem const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) s t

/-- Matrix-valued version of `const_of_hasDerivAt_zero` (matrices carry no global norm). -/
theorem matrix_const_of_hasDerivWithinAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → M}
    (h : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  have h' : ∀ r ∈ I, HasFDerivWithinAt f 0 I r := fun r hr => by
    simpa using (h r hr).hasFDerivWithinAt
  have hnorm := hI.norm_image_sub_le_of_norm_hasFDerivWithin_le h'
    (fun r hr => show ‖(0 : ℝ →L[ℝ] M)‖ ≤ (0 : ℝ) by rw [norm_zero]) ht hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using hnorm) (norm_nonneg _)))

/-! ## Section 2: transport by a skew generator -/

/-- **Two-sided transport identity.** If `U₁, U₂` both solve `dU/dt = B(t) U` with `B(t)`
anti-Hermitian and `X` solves the Lax equation `dX/dt = [B(t), X]`, then
`U₁(t)ᴴ X(t) U₂(t)` is constant in time. -/
theorem lax_sandwich_const {I : Set ℝ} (hI : Convex ℝ I) {B U₁ U₂ X : ℝ → M}
    (hB : ∀ t ∈ I, (B t)ᴴ = -B t)
    (hU₁ : ∀ t ∈ I, HasDerivWithinAt U₁ (B t * U₁ t) I t)
    (hU₂ : ∀ t ∈ I, HasDerivWithinAt U₂ (B t * U₂ t) I t)
    (hX : ∀ t ∈ I, HasDerivWithinAt X (B t * X t - X t * B t) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (U₁ s)ᴴ * X s * U₂ s = (U₁ t)ᴴ * X t * U₂ t := by
  refine matrix_const_of_hasDerivWithinAt_zero hI (f := fun r => (U₁ r)ᴴ * X r * U₂ r)
    (fun r hr => ?_) hs ht
  have hadj : HasDerivWithinAt (fun q => (U₁ q)ᴴ) (B r * U₁ r)ᴴ I r :=
    (conjTransposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt r (hU₁ r hr)
  have h := (hadj.mul (hX r hr)).mul (hU₂ r hr)
  convert h using 1
  simp only [Pi.mul_apply]
  rw [conjTranspose_mul, hB _ hr]
  noncomm_ring

/-- The constant path `1` solves every Lax equation. -/
theorem lax_one (B : ℝ → M) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (1 : M)) (B t * 1 - 1 * B t) t := by
  simpa using hasDerivAt_const t (1 : M)

/-- A solution of `dU/dt = B U`, `U(0) = 1`, with `B` anti-Hermitian is unitary at all times. -/
theorem transport_unitary {I : Set ℝ} (hI : Convex ℝ I) {B U : ℝ → M}
    (hB : ∀ t ∈ I, (B t)ᴴ = -B t) (hU : ∀ t ∈ I, HasDerivWithinAt U (B t * U t) I t)
    (h0 : U 0 = 1) (h0I : 0 ∈ I) {t : ℝ} (ht : t ∈ I) :
    (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 := by
  have h := lax_sandwich_const hI hB hU hU (fun r _ => (lax_one B r).hasDerivWithinAt) ht h0I
  simp only [mul_one, h0, conjTranspose_one] at h
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- Such a solution is unique. -/
theorem transport_unique {I : Set ℝ} (hI : Convex ℝ I) {B U₁ U₂ : ℝ → M}
    (hB : ∀ t ∈ I, (B t)ᴴ = -B t)
    (hU₁ : ∀ t ∈ I, HasDerivWithinAt U₁ (B t * U₁ t) I t)
    (hU₂ : ∀ t ∈ I, HasDerivWithinAt U₂ (B t * U₂ t) I t)
    (h₁ : U₁ 0 = 1) (h₂ : U₂ 0 = 1) (h0I : 0 ∈ I) {t : ℝ} (ht : t ∈ I) : U₁ t = U₂ t := by
  have h := lax_sandwich_const hI hB hU₁ hU₂ (fun r _ => (lax_one B r).hasDerivWithinAt) ht h0I
  simp only [mul_one, h₁, h₂, conjTranspose_one] at h
  have hu := (transport_unitary hI hB hU₁ h₁ h0I ht).2
  calc U₁ t = U₁ t * ((U₁ t)ᴴ * U₂ t) := by rw [h, mul_one]
    _ = (U₁ t * (U₁ t)ᴴ) * U₂ t := by rw [mul_assoc]
    _ = U₂ t := by rw [hu, one_mul]

/-- **Lax transport.** Every solution of `dX/dt = [B, X]` is the conjugation of its initial
value by the transport `U`: `X(t) = U(t) X(0) U(t)ᴴ`. -/
theorem lax_transport {I : Set ℝ} (hI : Convex ℝ I) {B U X : ℝ → M}
    (hB : ∀ t ∈ I, (B t)ᴴ = -B t)
    (hU : ∀ t ∈ I, HasDerivWithinAt U (B t * U t) I t) (h0 : U 0 = 1)
    (hX : ∀ t ∈ I, HasDerivWithinAt X (B t * X t - X t * B t) I t)
    (h0I : 0 ∈ I) {t : ℝ} (ht : t ∈ I) :
    X t = U t * X 0 * (U t)ᴴ := by
  have h := lax_sandwich_const hI hB hU hU hX ht h0I
  simp only [h0, conjTranspose_one, one_mul, mul_one] at h
  have hu := (transport_unitary hI hB hU h0 h0I ht).2
  calc X t = (U t * (U t)ᴴ) * X t * (U t * (U t)ᴴ) := by rw [hu, one_mul, mul_one]
    _ = U t * ((U t)ᴴ * X t * U t) * (U t)ᴴ := by simp only [mul_assoc]
    _ = U t * X 0 * (U t)ᴴ := by rw [h]

/-- Derivative of a conjugation orbit `U(t) X₀ U(t)ᴴ` along a skew transport. -/
theorem conj_orbit_hasDerivWithinAt {I : Set ℝ} {B U : ℝ → M} {t : ℝ}
    (hB : (B t)ᴴ = -B t) (hU : HasDerivWithinAt U (B t * U t) I t) (X₀ : M) :
    HasDerivWithinAt (fun s => U s * X₀ * (U s)ᴴ)
      (B t * (U t * X₀ * (U t)ᴴ) - (U t * X₀ * (U t)ᴴ) * B t) I t := by
  have hadj : HasDerivWithinAt (fun r => (U r)ᴴ) (B t * U t)ᴴ I t :=
    (conjTransposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt t hU
  have h := (hU.mul_const X₀).mul hadj
  convert h using 1
  rw [conjTranspose_mul, hB]
  noncomm_ring

/-- Trace is invariant under conjugation by a matrix with `Uᴴ U = 1`. -/
theorem trace_conj {U : M} (hU : Uᴴ * U = 1) (X : M) : (U * X * Uᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hU, one_mul]

/-! ## Section 3: the ideal matrix fluid -/

/-- An ideal matrix fluid in Zeitlin form on an interval containing zero. -/
structure ZeitlinFluid (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Times on which the fluid is defined. -/
  times : Set ℝ
  /-- The time domain is an interval. -/
  convex_times : Convex ℝ times
  /-- The interval includes the initial time. -/
  zero_mem : 0 ∈ times
  /-- Vorticity matrix at time `t`. -/
  W : ℝ → Matrix ι ι ℂ
  /-- Stream-function map (e.g. the inverse matrix Laplacian). -/
  P : Matrix ι ι ℂ → Matrix ι ι ℂ
  /-- Phase space `u(n)` (Zeitlin 1991, Physica D 49:353): the vorticity matrix is
  anti-Hermitian at every time. -/
  skew : ∀ t ∈ times, (W t)ᴴ = -W t
  /-- The stream function of an anti-Hermitian vorticity is anti-Hermitian (Zeitlin 1991; true
  for the inverse matrix Laplacian, which commutes with `ᴴ`). -/
  P_skew : ∀ A : Matrix ι ι ℂ, Aᴴ = -A → (P A)ᴴ = -P A
  /-- Matrix Euler equation (Zeitlin 1991), in derivative form on the time interval. -/
  lax : ∀ t ∈ times, HasDerivWithinAt W (P (W t) * W t - W t * P (W t)) times t

namespace ZeitlinFluid

variable (F : ZeitlinFluid ι)

/-- Time-dependent generator `B(t) = P(W(t))`. -/
def generator (t : ℝ) : M := F.P (F.W t)

theorem generator_skew (t : ℝ) (ht : t ∈ F.times) : (F.generator t)ᴴ = -F.generator t :=
  F.P_skew _ (F.skew t ht)

/-- The Hermitian matrix `H(t) = i W(t)` of the vorticity. -/
def hamiltonian (t : ℝ) : M := Complex.I • F.W t

theorem hamiltonian_hermitian (t : ℝ) (ht : t ∈ F.times) : (F.hamiltonian t).IsHermitian := by
  unfold hamiltonian
  rw [IsHermitian, conjTranspose_smul, F.skew t ht]
  simp

/-- The effective Hamiltonian `H_eff(t) = i ħ P(W(t))`. -/
def effHamiltonian (ħ : ℝ) (t : ℝ) : M := (Complex.I * ħ) • F.generator t

theorem effHamiltonian_hermitian (ħ t : ℝ) (ht : t ∈ F.times) : (F.effHamiltonian ħ t).IsHermitian := by
  unfold effHamiltonian
  rw [IsHermitian, conjTranspose_smul, F.generator_skew t ht]
  simp [smul_neg, neg_smul]

end ZeitlinFluid

/-- A transport for the fluid: `dU/dt = P(W(t)) U`, `U(0) = 1`. A solution on the fluid interval is supplied;
unitarity and uniqueness are proved (`Propagator.isUnitary`, `Propagator.unique`). -/
structure Propagator (F : ZeitlinFluid ι) where
  /-- The transport matrix. -/
  U : ℝ → Matrix ι ι ℂ
  /-- Initial condition. -/
  init : U 0 = 1
  /-- The transport equation. -/
  deriv : ∀ t ∈ F.times, HasDerivWithinAt U (F.generator t * U t) F.times t

namespace Propagator

variable {F : ZeitlinFluid ι} (G : Propagator F)

theorem isUnitary (t : ℝ) (ht : t ∈ F.times) : (G.U t)ᴴ * G.U t = 1 ∧ G.U t * (G.U t)ᴴ = 1 :=
  transport_unitary F.convex_times F.generator_skew G.deriv G.init F.zero_mem ht

theorem mem_unitary (t : ℝ) (ht : t ∈ F.times) : G.U t ∈ _root_.unitary M := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  exact G.isUnitary t ht

theorem unique (G' : Propagator F) : Set.EqOn G.U G'.U F.times :=
  fun _ ht => transport_unique F.convex_times F.generator_skew G.deriv G'.deriv
    G.init G'.init F.zero_mem ht

/-- (O1 i) The vorticity is the unitary conjugation of its initial value. -/
theorem vorticity_conj (t : ℝ) (ht : t ∈ F.times) : F.W t = G.U t * F.W 0 * (G.U t)ᴴ :=
  lax_transport F.convex_times F.generator_skew G.deriv G.init F.lax F.zero_mem ht

theorem hamiltonian_conj (t : ℝ) (ht : t ∈ F.times) :
    F.hamiltonian t = G.U t * F.hamiltonian 0 * (G.U t)ᴴ := by
  simp only [ZeitlinFluid.hamiltonian, G.vorticity_conj t ht, smul_mul_assoc, mul_smul_comm]

end Propagator

/-! ## Section 4: equivariant functional calculus and states -/

/-- A matrix function commuting with unitary conjugation. -/
structure ConjEquivariant (f : M → M) : Prop where
  /-- `f (V A Vᴴ) = V f(A) Vᴴ` for every unitary `V`. -/
  conj : ∀ V : M, Vᴴ * V = 1 → ∀ A, f (V * A * Vᴴ) = V * f A * Vᴴ

/-- Every polynomial is conjugation-equivariant. -/
theorem polynomial_equivariant (p : Polynomial ℂ) :
    ConjEquivariant (fun A : M => Polynomial.aeval A p) := by
  refine ⟨fun V hV A => ?_⟩
  have hV' : V ∈ unitary M := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact ⟨hV, mul_eq_one_comm.mp hV⟩
  have := Polynomial.aeval_algHom_apply (Unitary.conjStarAlgAut ℂ M ⟨V, hV'⟩) A p
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using this

/-- Every real scalar function gives an equivariant matrix function via Hermitian functional
calculus. Only continuity on each finite spectrum is needed, which holds for every function. -/
theorem spectral_equivariant [Nonempty ι] (f : ℝ → ℝ) :
    ConjEquivariant (fun A : M => cfc f A) := by
  refine ⟨fun V hV A => ?_⟩
  have hu : V ∈ unitary M := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    exact ⟨hV, mul_eq_one_comm.mp hV⟩
  let C := Unitary.conjStarAlgAut ℂ M ⟨V, hu⟩
  have hstar : IsSelfAdjoint (C A) ↔ IsSelfAdjoint A := by
    change star (C A) = C A ↔ star A = A
    rw [← map_star]
    exact C.injective.eq_iff
  change cfc f (C A) = C (cfc f A)
  by_cases hA : IsSelfAdjoint A
  · have hcont : Continuous (C : M → M) := by
      change Continuous fun X : M => V * X * Vᴴ
      fun_prop
    exact (C.toStarAlgHom.map_cfc f A (A.finite_real_spectrum.continuousOn f) hcont
      hA (hstar.mpr hA)).symm
  · rw [cfc_apply_of_not_predicate _ (mt hstar.mp hA), cfc_apply_of_not_predicate _ hA, map_zero]

/-- A strictly positive scalar function on the spectrum yields a matrix that can be
normalized to a density matrix. -/
theorem spectral_positive [Nonempty ι] (f : ℝ → ℝ) {A : M} (hA : A.IsHermitian)
    (hf : ∀ x ∈ spectrum ℝ A, 0 < f x) : (cfc f A).PosSemidef ∧ (cfc f A).trace ≠ 0 := by
  have hd : (cfc f A).PosDef := by
    rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Unitary.isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (hf _ (hA.eigenvalues_mem_spectrum_real i))
  exact ⟨hd.posSemidef, hd.trace_pos.ne'⟩

/-- The Gibbs function `A ↦ exp(β A)`. -/
def gibbsFn (β : ℝ) (A : M) : M := NormedSpace.exp ((β : ℂ) • A)

/-- The Gibbs exponential is conjugation-equivariant. -/
theorem gibbs_equivariant (β : ℝ) : ConjEquivariant (gibbsFn (ι := ι) β) := by
  refine ⟨fun V hV A => ?_⟩
  have hinv : V⁻¹ = Vᴴ := Matrix.inv_eq_left_inv hV
  have hunit : IsUnit V := ⟨⟨V, Vᴴ, mul_eq_one_comm.mp hV, hV⟩, rfl⟩
  unfold gibbsFn
  have h := Matrix.exp_conj V ((β : ℂ) • A) hunit
  rw [hinv] at h
  rw [show (β : ℂ) • (V * A * Vᴴ) = V * ((β : ℂ) • A) * Vᴴ by
    simp only [smul_mul_assoc, mul_smul_comm], h]

/-- Gibbs matrices of Hermitian matrices are positive semidefinite. -/
theorem gibbs_posSemidef (β : ℝ) {H : M} (hH : H.IsHermitian) : (gibbsFn β H).PosSemidef := by
  set X : M := NormedSpace.exp (((β / 2 : ℝ) : ℂ) • H)
  have hXh : Xᴴ = X := by
    have : (((β / 2 : ℝ) : ℂ) • H).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, hH.eq]; simp
    exact this.exp
  have hsplit : gibbsFn β H = Xᴴ * X := by
    rw [hXh, gibbsFn, ← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    rw [← add_smul]; congr 1; push_cast; ring
  rw [hsplit]
  exact posSemidef_conjTranspose_mul_self X

/-- Gibbs matrices have nonzero trace. -/
theorem gibbs_trace_ne_zero [Nonempty ι] (β : ℝ) {H : M} (hH : H.IsHermitian) :
    (gibbsFn β H).trace ≠ 0 := by
  intro h0
  have hz := ((gibbs_posSemidef β hH).trace_eq_zero_iff).mp h0
  have hu : IsUnit (gibbsFn β H) := Matrix.isUnit_exp _
  rw [hz] at hu
  exact not_isUnit_zero hu

/-- Normalised state of a matrix function: `f(A) / tr f(A)`. -/
def stateOf (f : M → M) (A : M) : M := (f A).trace⁻¹ • f A

theorem complex_inv_nonneg {z : ℂ} (hz : 0 ≤ z) : 0 ≤ z⁻¹ := by
  rw [Complex.nonneg_iff] at hz ⊢
  rw [Complex.inv_re, Complex.inv_im, ← hz.2]
  exact ⟨div_nonneg hz.1 (Complex.normSq_nonneg z), by simp⟩

/-- A normalised positive semidefinite matrix with nonzero trace is a density matrix. -/
theorem stateOf_density (f : M → M) (A : M) (hpos : (f A).PosSemidef) (htr : (f A).trace ≠ 0) :
    (stateOf f A).PosSemidef ∧ (stateOf f A).trace = 1 := by
  refine ⟨hpos.smul (complex_inv_nonneg hpos.trace_nonneg), ?_⟩
  rw [stateOf, trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]

theorem stateOf_conj {f : M → M} (hf : ConjEquivariant f) {U : M} (hU : Uᴴ * U = 1) (A : M) :
    stateOf f (U * A * Uᴴ) = U * stateOf f A * Uᴴ := by
  simp only [stateOf, hf.conj U hU A, trace_conj hU, smul_mul_assoc, mul_smul_comm]

/-- The state of the fluid at time `t` built from the matrix function `f`. -/
def fluidState (F : ZeitlinFluid ι) (f : M → M) (t : ℝ) : M := stateOf f (F.hamiltonian t)

/-- Interventions transported by the flow. -/
def transport {F : ZeitlinFluid ι} (G : Propagator F) (E : M) (t : ℝ) : M :=
  G.U t * E * (G.U t)ᴴ

namespace Propagator

variable {F : ZeitlinFluid ι} (G : Propagator F)
include G

/-- The same unitary transports the whole matrix observable algebra, preserving
complex linear combinations, products, the identity and adjoints. -/
def observableTransport (t : ℝ) (ht : t ∈ F.times) : M ≃⋆ₐ[ℂ] M :=
  Unitary.conjStarAlgAut ℂ M ⟨G.U t, G.mem_unitary t ht⟩

/-- (O1 ii) The fluid state is carried by the same conjugation. -/
theorem state_conj {f : M → M} (hf : ConjEquivariant f) (t : ℝ) (ht : t ∈ F.times) :
    fluidState F f t = G.U t * fluidState F f 0 * (G.U t)ᴴ := by
  rw [fluidState, G.hamiltonian_conj t ht, stateOf_conj hf (G.isUnitary t ht).1]
  rfl

/-- (O1 ii) The fluid state is a density matrix at all times if it is one at time zero. -/
theorem state_density {f : M → M} (hf : ConjEquivariant f)
    (hpos : (f (F.hamiltonian 0)).PosSemidef) (htr : (f (F.hamiltonian 0)).trace ≠ 0) (t : ℝ) (ht : t ∈ F.times) :
    (fluidState F f t).PosSemidef ∧ (fluidState F f t).trace = 1 := by
  obtain ⟨h1, h2⟩ := stateOf_density f _ hpos htr
  rw [G.state_conj hf t ht]
  exact ⟨h1.mul_mul_conjTranspose_same _, by rw [trace_conj (G.isUnitary t ht).1]; exact h2⟩

/-- (O1 ii) The commutator form of the evolution of the state. -/
theorem state_hasDerivWithinAt {f : M → M} (hf : ConjEquivariant f) (t : ℝ) (ht : t ∈ F.times) :
    HasDerivWithinAt (fluidState F f)
      (F.generator t * fluidState F f t - fluidState F f t * F.generator t) F.times t := by
  have h := (conj_orbit_hasDerivWithinAt (F.generator_skew t ht) (G.deriv t ht)
    (fluidState F f 0)).congr_of_mem (fun s hs => G.state_conj hf s hs) ht
  simpa only [← G.state_conj hf t ht] using h

/-- (O1 ii) The von Neumann equation `dρ/dt = −(i/ħ)[H_eff, ρ]` with `H_eff = iħ P(W)`. -/
theorem state_vonNeumann {f : M → M} (hf : ConjEquivariant f) {ħ : ℝ} (hħ : ħ ≠ 0) (t : ℝ) (ht : t ∈ F.times) :
    HasDerivWithinAt (fluidState F f)
      ((-Complex.I / (ħ : ℂ)) • (F.effHamiltonian ħ t * fluidState F f t -
        fluidState F f t * F.effHamiltonian ħ t)) F.times t := by
  convert G.state_hasDerivWithinAt hf t ht using 1
  have hc : (-Complex.I / (ħ : ℂ)) * (Complex.I * ħ) = 1 := by
    have : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    field_simp
    rw [Complex.I_sq]; ring
  simp only [ZeitlinFluid.effHamiltonian, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul,
    hc, one_smul]

/-- (O1 iii) Transport and its inverse preserve the effect interval. -/
theorem transport_effect_iff (E : M) (t : ℝ) (ht : t ∈ F.times) :
    ((transport G E t).PosSemidef ∧ (1 - transport G E t).PosSemidef) ↔
      (E.PosSemidef ∧ (1 - E).PosSemidef) := by
  let C := G.observableTransport t ht
  change ((C E).PosSemidef ∧ (1 - C E).PosSemidef) ↔ _
  rw [show 1 - C E = C (1 - E) by rw [map_sub, map_one]]
  have hunit := Unitary.isUnit_coe (U := ⟨G.U t, G.mem_unitary t ht⟩)
  have hpsd (A : M) : (C A).PosSemidef ↔ A.PosSemidef :=
    hunit.posSemidef_star_right_conjugate_iff
  rw [hpsd, hpsd]

/-- (O1 iii) The transport is onto the effects at each time, with a unique preimage. -/
theorem transport_effect_bijective (E : M) (hE : E.PosSemidef ∧ (1 - E).PosSemidef)
    (t : ℝ) (ht : t ∈ F.times) :
    ∃! A : M, (A.PosSemidef ∧ (1 - A).PosSemidef) ∧ transport G A t = E := by
  let C := G.observableTransport t ht
  have h : transport G (C.symm E) t = E := C.apply_symm_apply E
  refine ⟨C.symm E, ⟨(G.transport_effect_iff (C.symm E) t ht).mp ?_, h⟩, ?_⟩
  · rw [h]
    exact hE
  · intro A hA
    apply C.injective
    change transport G A t = transport G (C.symm E) t
    exact hA.2.trans h.symm

/-- (O1 iii) Born probabilities of transported effects are constant. -/
theorem born_constant {f : M → M} (hf : ConjEquivariant f) (E : M) (t : ℝ) (ht : t ∈ F.times) :
    (fluidState F f t * transport G E t).trace = (fluidState F f 0 * E).trace := by
  rw [G.state_conj hf t ht, transport]
  have hu := (G.isUnitary t ht).1
  calc (G.U t * fluidState F f 0 * (G.U t)ᴴ * (G.U t * E * (G.U t)ᴴ)).trace
      = (G.U t * (fluidState F f 0 * ((G.U t)ᴴ * G.U t) * E) * (G.U t)ᴴ).trace := by
        simp only [mul_assoc]
    _ = (fluidState F f 0 * E).trace := by rw [hu, mul_one, trace_conj hu]

/-- (O1 iii) The Casimir records `tr W(t)^k` are conserved. -/
theorem casimir_conserved (k : ℕ) {s t : ℝ}
    (hs : s ∈ F.times) (ht : t ∈ F.times) : (F.W s ^ k).trace = (F.W t ^ k).trace := by
  have at_zero (r : ℝ) (hr : r ∈ F.times) : (F.W r ^ k).trace = (F.W 0 ^ k).trace := by
    let C := G.observableTransport r hr
    rw [show F.W r = C (F.W 0) from G.vorticity_conj r hr, ← map_pow]
    exact trace_conj (G.isUnitary r hr).1 _
  exact (at_zero s hs).trans (at_zero t ht).symm

end Propagator

/-- A trace power is the evaluation of the single-label loop record of length `k`.
The loop polynomial is invariant under independent changes of clock origins. -/
theorem casimir_clock_record (W : M) (k : ℕ) :
    let w := List.replicate k ()
    Unification.Quantum.IsClockRecord (V := ι) (Unification.Quantum.wordTrace w) ∧
      MvPolynomial.eval (fun x : Unification.Quantum.Entry Unit ι => W x.2.1 x.2.2)
        (Unification.Quantum.wordTrace w) = (W ^ k).trace := by
  dsimp only
  refine ⟨Unification.Quantum.wordTrace_clockRecord _, ?_⟩
  rw [Unification.Quantum.eval_wordTrace, List.map_replicate, List.prod_replicate]
  rfl

/-- The density matrix defines a positive, normalized record functional on the
chosen matrix algebra. -/
theorem Propagator.state_record {F : ZeitlinFluid ι} (G : Propagator F) {f : M → M}
    (hf : ConjEquivariant f) (hp : (f (F.hamiltonian 0)).PosSemidef)
    (hz : (f (F.hamiltonian 0)).trace ≠ 0) (t : ℝ) (ht : t ∈ F.times) :
    ∃ ω : Unification.Quantum.RecordFunctional ι, ∀ E,
      ω.expectation E = (fluidState F f t * E).trace := by
  obtain ⟨hpos, htr⟩ := G.state_density hf hp hz t ht
  exact Unification.Quantum.density_defines_record hpos htr

/-- **(O1) `fluid_is_quantum`.** For an ideal Zeitlin fluid with transport `U` and any
conjugation-equivariant matrix function `f` with `f(H(0)) ≥ 0`, `tr f(H(0)) ≠ 0`, the one
correspondence `Ad_{U(t)}` gives: `U(t)` unitary; `W(t) = Ad W(0)`; `ρ(t) = Ad ρ(0)` is a density
matrix obeying the von Neumann equation with Hermitian `H_eff = iħ_N P(W)`, `ħ_N = 2π/N`
for the matrix dimension `N`; Casimir records are conserved; effects are transported
bijectively with constant Born probabilities. -/
theorem fluid_is_quantum [Nonempty ι] (F : ZeitlinFluid ι) (G : Propagator F) {f : M → M}
    (hf : ConjEquivariant f) (hpos : (f (F.hamiltonian 0)).PosSemidef)
    (htr : (f (F.hamiltonian 0)).trace ≠ 0) :
    (∀ t ∈ F.times, G.U t ∈ _root_.unitary M) ∧
    (∀ t ∈ F.times, F.W t = G.U t * F.W 0 * (G.U t)ᴴ) ∧
    (∀ t ∈ F.times, fluidState F f t = G.U t * fluidState F f 0 * (G.U t)ᴴ) ∧
    (∀ t ∈ F.times, (fluidState F f t).PosSemidef ∧ (fluidState F f t).trace = 1) ∧
    (∀ t ∈ F.times, (F.effHamiltonian (Unification.Quantum.hbar (Fintype.card ι)) t).IsHermitian ∧
      HasDerivWithinAt (fluidState F f)
        ((-Complex.I / (Unification.Quantum.hbar (Fintype.card ι) : ℂ)) •
          (F.effHamiltonian (Unification.Quantum.hbar (Fintype.card ι)) t * fluidState F f t -
            fluidState F f t * F.effHamiltonian (Unification.Quantum.hbar (Fintype.card ι)) t)) F.times t) ∧
    (∀ (k : ℕ) (s t : ℝ), s ∈ F.times → t ∈ F.times → (F.W s ^ k).trace = (F.W t ^ k).trace) ∧
    ∀ t ∈ F.times,
      (∃ ω : Unification.Quantum.RecordFunctional ι, ∀ E,
        ω.expectation (transport G E t) = (fluidState F f 0 * E).trace) ∧
      (∀ E : M, E.PosSemidef → (1 - E).PosSemidef →
        ((transport G E t).PosSemidef ∧ (1 - transport G E t).PosSemidef) ∧
          (fluidState F f t * transport G E t).trace = (fluidState F f 0 * E).trace) ∧
      (∀ E : M, E.PosSemidef → (1 - E).PosSemidef →
        ∃! A : M, (A.PosSemidef ∧ (1 - A).PosSemidef) ∧ transport G A t = E) :=
  ⟨G.mem_unitary, G.vorticity_conj, G.state_conj hf, G.state_density hf hpos htr,
    fun t ht => ⟨F.effHamiltonian_hermitian _ t ht,
      G.state_vonNeumann hf (Unification.Quantum.hbar_pos (Fintype.card ι)).ne' t ht⟩,
    fun k _ _ hs ht => G.casimir_conserved k hs ht,
    fun t ht => by
      obtain ⟨ω, hω⟩ := G.state_record hf hpos htr t ht
      exact ⟨⟨ω, fun E => (hω _).trans (G.born_constant hf E t ht)⟩,
        fun E h0 h1 => ⟨(G.transport_effect_iff E t ht).mpr ⟨h0, h1⟩,
          G.born_constant hf E t ht⟩,
        fun E h0 h1 => G.transport_effect_bijective E ⟨h0, h1⟩ t ht⟩⟩

/-- **(O1, Gibbs case)** `fluid_is_quantum` for the Gibbs state `exp(βH)/Z`, with no extra
hypothesis: positivity and normalisability are proved. -/
theorem gibbs_fluid_is_quantum [Nonempty ι] (F : ZeitlinFluid ι) (G : Propagator F) (β : ℝ) :
    (∀ t ∈ F.times, (fluidState F (gibbsFn β) t).PosSemidef ∧ (fluidState F (gibbsFn β) t).trace = 1) ∧
    (∀ t ∈ F.times, HasDerivWithinAt (fluidState F (gibbsFn β))
        ((-Complex.I / (Unification.Quantum.hbar (Fintype.card ι) : ℂ)) •
          (F.effHamiltonian (Unification.Quantum.hbar (Fintype.card ι)) t * fluidState F (gibbsFn β) t -
            fluidState F (gibbsFn β) t * F.effHamiltonian (Unification.Quantum.hbar (Fintype.card ι)) t)) F.times t) ∧
    (∀ E : M, ∀ t ∈ F.times, (fluidState F (gibbsFn β) t * transport G E t).trace =
      (fluidState F (gibbsFn β) 0 * E).trace) := by
  have hq := fluid_is_quantum F G (gibbs_equivariant β)
    (gibbs_posSemidef β (F.hamiltonian_hermitian 0 F.zero_mem))
    (gibbs_trace_ne_zero β (F.hamiltonian_hermitian 0 F.zero_mem))
  exact ⟨hq.2.2.2.1, fun t ht => (hq.2.2.2.2.1 t ht).2,
    fun E t ht => G.born_constant (gibbs_equivariant β) E t ht⟩

/-! ## Section 5: viscosity is decoherence -/

/-- Enstrophy-like record `tr(Aᴴ A)` (the squared Hilbert–Schmidt norm, equal to `−tr A²` for
anti-Hermitian `A`). -/
def enstrophy (A : M) : ℝ := (Aᴴ * A).trace.re

/-- For an anti-Hermitian state the enstrophy is the negative second trace record. -/
theorem enstrophy_eq_neg_trace_sq {A : M} (hA : Aᴴ = -A) :
    enstrophy A = -(A ^ 2).trace.re := by
  rw [enstrophy, hA, neg_mul, trace_neg, Complex.neg_re, pow_two]

theorem enstrophy_conj {U : M} (hU : Uᴴ * U = 1) (A : M) :
    enstrophy (U * A * Uᴴ) = enstrophy A := by
  unfold enstrophy
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (U * (Aᴴ * Uᴴ) * (U * A * Uᴴ)).trace.re
      = (U * (Aᴴ * (Uᴴ * U) * A) * Uᴴ).trace.re := by simp only [mul_assoc]
    _ = (Aᴴ * A).trace.re := by rw [hU, mul_one, trace_conj hU]

/-- A viscous matrix fluid `dW/dt = [P(W), W] + ν L(W)`. -/
structure ViscousZeitlinFluid (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Vorticity matrix. -/
  W : ℝ → Matrix ι ι ℂ
  /-- Stream-function map. -/
  P : Matrix ι ι ℂ → Matrix ι ι ℂ
  /-- Matrix Laplacian. -/
  L : Matrix ι ι ℂ → Matrix ι ι ℂ
  /-- Kinematic viscosity. -/
  ν : ℝ
  /-- Positive viscosity (Navier 1822, Stokes 1845). -/
  hν : 0 < ν
  /-- Phase space `u(n)` (Zeitlin 1991). -/
  skew : ∀ t, (W t)ᴴ = -W t
  /-- The Laplacian is negative semidefinite in the Hilbert–Schmidt inner product (the
  matrix Laplacian of Zeitlin 1991 / Hoppe 1982; proved for `dcLaplacian`). -/
  L_dissipative : ∀ A : Matrix ι ι ℂ, (Aᴴ * L A).trace.re ≤ 0
  /-- Equality in the Laplacian's dissipation forces `L A = 0` (kernel of a negative
  semidefinite self-adjoint operator; proved for `dcLaplacian`). -/
  L_strict : ∀ A : Matrix ι ι ℂ, (Aᴴ * L A).trace.re = 0 → L A = 0
  /-- The Laplacian has zero mean: `tr L(A) = 0` (∫Δω = 0 on a closed surface; proved for
  `dcLaplacian`). -/
  L_trace : ∀ A : Matrix ι ι ℂ, (L A).trace = 0
  /-- Viscous matrix Navier–Stokes equation (Zeitlin 1991 with Navier–Stokes viscosity). -/
  eqn : ∀ t, HasDerivAt W (P (W t) * W t - W t * P (W t) + ν • L (W t)) t

namespace ViscousZeitlinFluid

variable (F : ViscousZeitlinFluid ι)

/-- The bracket term is Hilbert–Schmidt orthogonal to an anti-Hermitian `W`. -/
theorem trace_bracket_zero {W B : M} (hW : Wᴴ = -W) : (Wᴴ * (B * W - W * B)).trace = 0 := by
  rw [hW, mul_sub, trace_sub, neg_mul, neg_mul, trace_neg, trace_neg, ← mul_assoc,
    Matrix.trace_mul_comm (W * B) W]
  simp

/-- Energy method: `d/dt tr(WᴴW) = 2ν Re tr(Wᴴ L W)`. -/
theorem enstrophy_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => enstrophy (F.W s)) (2 * F.ν * ((F.W t)ᴴ * F.L (F.W t)).trace.re) t := by
  have hp := (hasDerivAt_conjTranspose (F.eqn t)).mul (F.eqn t)
  set V := F.P (F.W t) * F.W t - F.W t * F.P (F.W t) + F.ν • F.L (F.W t)
  have h : HasDerivAt (fun s => enstrophy (F.W s)) ((Vᴴ * F.W t + (F.W t)ᴴ * V).trace.re) t :=
    (Complex.reCLM.comp (traceCLM (ι := ι))).hasFDerivAt.comp_hasDerivAt t hp
  convert h using 1
  have hc : (Vᴴ * F.W t).trace = star ((F.W t)ᴴ * V).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hV : ((F.W t)ᴴ * V).trace = F.ν • ((F.W t)ᴴ * F.L (F.W t)).trace := by
    simp only [V, mul_add, trace_add, trace_bracket_zero (F.skew t), zero_add, mul_smul_comm,
      trace_smul]
  rw [trace_add, Complex.add_re, hc, Complex.star_def, Complex.conj_re, hV]
  simp only [Complex.real_smul, Complex.re_ofReal_mul]
  ring

/-- (O2) The enstrophy record is non-increasing. -/
theorem enstrophy_antitone : Antitone fun s => enstrophy (F.W s) :=
  antitone_of_hasDerivAt_nonpos F.enstrophy_hasDerivAt fun t =>
    mul_nonpos_of_nonneg_of_nonpos (by linarith [F.hν]) (F.L_dissipative _)

/-- Positive viscosity gives a strictly negative enstrophy derivative off the kernel. -/
theorem deriv_enstrophy_neg (t : ℝ) (hL : F.L (F.W t) ≠ 0) :
    deriv (fun r => enstrophy (F.W r)) t < 0 := by
  rw [(F.enstrophy_hasDerivAt t).deriv]
  exact mul_neg_of_pos_of_neg (by linarith [F.hν])
    (lt_of_le_of_ne (F.L_dissipative _) (fun hz => hL (F.L_strict _ hz)))

/-- (O2) Across any instant where `L(W) ≠ 0` the enstrophy strictly decreases. -/
theorem enstrophy_strict {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hL : F.L (F.W t₀) ≠ 0) :
    enstrophy (F.W b) < enstrophy (F.W a) := by
  set Z := fun s => enstrophy (F.W s)
  have hmono := F.enstrophy_antitone
  by_contra hcon
  push Not at hcon
  have hab : Z b = Z a := le_antisymm (hmono (by linarith)) hcon
  have hconst : ∀ s ∈ Ioo a b, Z s = Z a := fun s hs =>
    le_antisymm (hmono hs.1.le) (by rw [← hab]; exact hmono hs.2.le)
  have hev : Z =ᶠ[𝓝 t₀] fun _ => Z a :=
    Filter.eventually_of_mem (Ioo_mem_nhds ha hb) hconst
  have h0 : HasDerivAt Z 0 t₀ := (hasDerivAt_const t₀ (Z a)).congr_of_eventuallyEq hev
  have hneg := F.deriv_enstrophy_neg t₀ hL
  rw [h0.deriv] at hneg
  exact lt_irrefl _ hneg

/-- (O2) The viscous evolution between `a` and `b` is not a unitary conjugation. -/
theorem not_unitary_conj {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hL : F.L (F.W t₀) ≠ 0) :
    ¬ ∃ V : M, Vᴴ * V = 1 ∧ F.W b = V * F.W a * Vᴴ := by
  rintro ⟨V, hV, hW⟩
  have := F.enstrophy_strict ha hb hL
  rw [hW, enstrophy_conj hV] at this
  exact lt_irrefl _ this

/-- `H = iW`. -/
def hamiltonian (t : ℝ) : M := Complex.I • F.W t

theorem hamiltonian_hermitian (t : ℝ) : (F.hamiltonian t).IsHermitian := by
  unfold hamiltonian
  rw [IsHermitian, conjTranspose_smul, F.skew t]
  simp

theorem enstrophy_hamiltonian (t : ℝ) :
    (F.hamiltonian t * F.hamiltonian t).trace.re = enstrophy (F.W t) := by
  unfold hamiltonian enstrophy
  rw [F.skew t]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_mul, trace_neg,
    trace_smul, smul_eq_mul, one_mul]

end ViscousZeitlinFluid

/-- For a Hermitian matrix, `tr A² = Σ λᵢ²`. -/
theorem trace_sq_eq_sum_eigenvalues {A : M} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, ((hA.eigenvalues i : ℂ)) ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal,
    trace_diagonal]
  simp [sq]

/-- Equal characteristic polynomials of Hermitian matrices force equal `tr A²`. -/
theorem trace_sq_eq_of_charpoly_eq {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A.charpoly = B.charpoly) : (A * A).trace = (B * B).trace := by
  rw [trace_sq_eq_sum_eigenvalues hA, trace_sq_eq_sum_eigenvalues hB,
    (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h]

namespace ViscousZeitlinFluid

variable (F : ViscousZeitlinFluid ι)

/-- (O2) The spectrum of `H = iW` changes across any instant where `L(W) ≠ 0`. -/
theorem spectrum_changes {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hL : F.L (F.W t₀) ≠ 0) :
    (F.hamiltonian b).charpoly ≠ (F.hamiltonian a).charpoly := by
  intro h
  have := trace_sq_eq_of_charpoly_eq (F.hamiltonian_hermitian b) (F.hamiltonian_hermitian a) h
  have hs := F.enstrophy_strict ha hb hL
  rw [← F.enstrophy_hamiltonian, ← F.enstrophy_hamiltonian, this] at hs
  exact lt_irrefl _ hs

/-- The trace of the vorticity is conserved. -/
theorem trace_conserved (s t : ℝ) : (F.W s).trace = (F.W t).trace := by
  refine const_of_hasDerivAt_zero (f := fun r => (F.W r).trace) (fun r => ?_) s t
  have h := hasDerivAt_trace (F.eqn r)
  convert h using 1
  rw [trace_add, trace_sub, Matrix.trace_mul_comm, sub_self, trace_smul, F.L_trace, smul_zero,
    zero_add]

/-- The affine (high-temperature, first-order Gibbs) state `ρ_ε = (1 + εH)/tr(1 + εH)`. -/
def affineState (ε : ℝ) (t : ℝ) : M :=
  ((1 + (ε : ℂ) • F.hamiltonian t).trace)⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t)

/-- Purity `γ(ρ) = Re Tr(ρᴴ ρ)` (reducing to `Re Tr(ρ²)` for Hermitian matrices). -/
def purity (ρ : M) : ℝ := delta% Quantum.purity ρ

/-- `ViscousZeitlinFluid.purity` coincides definitionally with `Quantum.purity`. -/
theorem purity_eq_quantum (ρ : M) : purity ρ = Quantum.purity ρ := rfl

theorem affine_trace_conserved (ε : ℝ) (t : ℝ) :
    (1 + (ε : ℂ) • F.hamiltonian t).trace = (1 + (ε : ℂ) • F.hamiltonian 0).trace := by
  simp only [trace_add, trace_smul, hamiltonian, F.trace_conserved t 0]

theorem trace_hermitian_real {A : M} (hA : A.IsHermitian) : A.trace.im = 0 := by
  have h : star A.trace = A.trace := by rw [← trace_conjTranspose, hA.eq]
  exact Complex.conj_eq_iff_im.mp h

/-- Closed form of the purity of `ρ_ε`: `r⁻² (Re K + ε² · enstrophy W(t))` with constants. -/
theorem affine_purity_eq (ε : ℝ) (t : ℝ) :
    purity (F.affineState ε t) =
      ((1 + (ε : ℂ) • F.hamiltonian 0).trace.re)⁻¹ ^ 2 *
        ((Fintype.card ι : ℝ) + 2 * ε * (F.hamiltonian 0).trace.re + ε ^ 2 * enstrophy (F.W t)) := by
  set c := (1 + (ε : ℂ) • F.hamiltonian 0).trace
  have hcim : c.im = 0 := trace_hermitian_real (by
    unfold IsHermitian
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, (F.hamiltonian_hermitian 0).eq]
    simp)
  have hc : c = (c.re : ℂ) := Complex.ext rfl (by simp [hcim])
  have hH : (F.hamiltonian t).trace = (F.hamiltonian 0).trace := by
    simp only [hamiltonian, trace_smul, F.trace_conserved t 0]
  have hHim : (F.hamiltonian 0).trace.im = 0 := trace_hermitian_real (F.hamiltonian_hermitian 0)
  have hHr : (F.hamiltonian 0).trace = ((F.hamiltonian 0).trace.re : ℂ) :=
    Complex.ext rfl (by simp [hHim])
  have hsq : (F.hamiltonian t * F.hamiltonian t).trace =
      ((enstrophy (F.W t) : ℝ) : ℂ) := by
    have him : (F.hamiltonian t * F.hamiltonian t).trace.im = 0 := by
      apply trace_hermitian_real
      unfold IsHermitian
      rw [conjTranspose_mul, (F.hamiltonian_hermitian t).eq]
    rw [← F.enstrophy_hamiltonian]
    exact Complex.ext rfl (by simp [him])
  have haffH : (F.affineState ε t).IsHermitian := by
    unfold affineState
    rw [F.affine_trace_conserved ε t]
    show (c⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t))ᴴ = c⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      (F.hamiltonian_hermitian t).eq, hc, ← Complex.ofReal_inv]
    simp
  rw [purity_eq_quantum, Quantum.purity_of_isHermitian haffH]
  unfold affineState
  rw [F.affine_trace_conserved ε t]
  change ((c⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t)) * (c⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t))).trace.re
    = _
  have hsq' : (1 + (ε : ℂ) • F.hamiltonian t) * (1 + (ε : ℂ) • F.hamiltonian t) =
      1 + (2 * (ε : ℂ)) • F.hamiltonian t + ((ε : ℂ) * ε) • (F.hamiltonian t * F.hamiltonian t) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have hexp : (c⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t)) * (c⁻¹ • (1 + (ε : ℂ) • F.hamiltonian t)) =
      (c⁻¹ * c⁻¹) • (1 + (2 * (ε : ℂ)) • F.hamiltonian t +
        ((ε : ℂ) * ε) • (F.hamiltonian t * F.hamiltonian t)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq']
  rw [hexp, trace_smul, trace_add, trace_add, trace_smul, trace_smul, trace_one, hsq, hH, hHr, hc]
  simp only [smul_eq_mul]
  rw [← Complex.ofReal_inv]
  norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- (O2, specific `f`) Across any instant where `L(W) ≠ 0` the purity of the affine state
strictly decreases (for `ε ≠ 0` and `tr(1 + εH) ≠ 0`). -/
theorem affine_purity_strict {ε : ℝ} (hε : ε ≠ 0) (hc : (1 + (ε : ℂ) • F.hamiltonian 0).trace ≠ 0)
    {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hL : F.L (F.W t₀) ≠ 0) :
    purity (F.affineState ε b) < purity (F.affineState ε a) := by
  rw [F.affine_purity_eq, F.affine_purity_eq]
  have hcim : (1 + (ε : ℂ) • F.hamiltonian 0).trace.im = 0 := trace_hermitian_real (by
    unfold IsHermitian
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, (F.hamiltonian_hermitian 0).eq]
    simp)
  have hre : (1 + (ε : ℂ) • F.hamiltonian 0).trace.re ≠ 0 := by
    intro h; exact hc (Complex.ext h hcim)
  have hpos : 0 < ((1 + (ε : ℂ) • F.hamiltonian 0).trace.re)⁻¹ ^ 2 := by positivity
  have hε2 : 0 < ε ^ 2 := by positivity
  have hs := F.enstrophy_strict ha hb hL
  apply mul_lt_mul_of_pos_left _ hpos
  nlinarith

/-- (O2, specific `f`) The affine state is a density matrix for all `t ≥ 0` once
`ε² tr(W(0)ᴴ W(0)) ≤ 1` and `tr(1 + εH) ≠ 0`. -/
theorem affine_density {ε : ℝ} (hsmall : ε ^ 2 * enstrophy (F.W 0) ≤ 1)
    (hc : (1 + (ε : ℂ) • F.hamiltonian 0).trace ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (F.affineState ε t).PosSemidef ∧ (F.affineState ε t).trace = 1 := by
  have hH := F.hamiltonian_hermitian t
  have hZ : ε ^ 2 * enstrophy (F.W t) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (F.enstrophy_antitone ht) (sq_nonneg ε)) hsmall
  -- every eigenvalue satisfies `1 + ε λ ≥ 0`
  have heig : ∀ i, 0 ≤ 1 + ε * hH.eigenvalues i := by
    intro i
    have hsum : (enstrophy (F.W t)) = ∑ j, hH.eigenvalues j ^ 2 := by
      rw [← F.enstrophy_hamiltonian, trace_sq_eq_sum_eigenvalues hH]
      simp [← Complex.ofReal_pow, ← Complex.ofReal_sum]
    have hle : hH.eigenvalues i ^ 2 ≤ enstrophy (F.W t) := by
      rw [hsum]
      exact Finset.single_le_sum (f := fun j => hH.eigenvalues j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : (ε * hH.eigenvalues i) ^ 2 ≤ 1 := by
      rw [mul_pow]; exact le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg ε)) hZ
    nlinarith [h1]
  have hpsd : (1 + (ε : ℂ) • F.hamiltonian t).PosSemidef := by
    set U := hH.eigenvectorUnitary
    have hspec : 1 + (ε : ℂ) • F.hamiltonian t =
        (U : M) * diagonal (fun i => ((1 + ε * hH.eigenvalues i : ℝ) : ℂ)) * star (U : M) := by
      conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have hu : (U : M) * star (U : M) = 1 := Unitary.coe_mul_star_self U
      rw [show diagonal (fun i => ((1 + ε * hH.eigenvalues i : ℝ) : ℂ)) =
          1 + (ε : ℂ) • diagonal (RCLike.ofReal ∘ hH.eigenvalues) by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, one_apply_ne hij]]
      rw [mul_add, add_mul, mul_one, hu, mul_smul_comm, smul_mul_assoc]
    rw [hspec, star_eq_conjTranspose]
    apply PosSemidef.mul_mul_conjTranspose_same
    rw [posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (heig i)
  have hct : (1 + (ε : ℂ) • F.hamiltonian t).trace ≠ 0 := by
    intro h; apply hc; rw [← F.affine_trace_conserved ε t]; exact h
  exact stateOf_density (fun _ => 1 + (ε : ℂ) • F.hamiltonian t) (F.hamiltonian t) hpsd hct

/-- **(O2) `viscosity_decoheres`.** For the viscous matrix fluid, across any instant `t₀ ∈ (a,b)`
where `L(W(t₀)) ≠ 0`: the enstrophy record strictly decreases (and never increases); no unitary
conjugation maps `W(a)` to `W(b)`; the spectrum of `H = iW` changes; and for `ε ≠ 0` the purity
of the affine state strictly decreases. -/
theorem viscosity_decoheres {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hL : F.L (F.W t₀) ≠ 0)
    {ε : ℝ} (hε : ε ≠ 0) (hc : (1 + (ε : ℂ) • F.hamiltonian 0).trace ≠ 0) :
    Antitone (fun s => enstrophy (F.W s)) ∧
    enstrophy (F.W b) < enstrophy (F.W a) ∧
    (¬ ∃ V : M, Vᴴ * V = 1 ∧ F.W b = V * F.W a * Vᴴ) ∧
    (F.hamiltonian b).charpoly ≠ (F.hamiltonian a).charpoly ∧
    purity (F.affineState ε b) < purity (F.affineState ε a) :=
  ⟨F.enstrophy_antitone, F.enstrophy_strict ha hb hL, F.not_unitary_conj ha hb hL,
    F.spectrum_changes ha hb hL, F.affine_purity_strict hε hc ha hb hL⟩

end ViscousZeitlinFluid

/-- (O2, general `f`: limit of what can be claimed) The scale-invariant state `f(x) = x²` does
not see pure decay `W ↦ sW`: viscosity need not change `ρ` for every `f`. -/
theorem squareState_scale_invariant (A : M) {s : ℂ} (hs : s ≠ 0) :
    stateOf (fun X : M => X * X) (s • A) = stateOf (fun X : M => X * X) A := by
  unfold stateOf
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, smul_eq_mul]
  rw [mul_inv, mul_inv]
  congr 1
  have h1 : s⁻¹ * s⁻¹ * (s * s) = 1 := by field_simp
  linear_combination (A * A).trace⁻¹ * h1

/-! ## Section 6: the double-commutator matrix Laplacian -/

/-- The double-commutator Laplacian `Σ_a [X_a, [X_a, A]]` (Hoppe 1982; sphere: `X_a` the spin
generators times `i`). -/
def dcLaplacian {κ : Type*} [Fintype κ] (X : κ → M) (A : M) : M :=
  ∑ a, (X a * (X a * A - A * X a) - (X a * A - A * X a) * X a)

theorem trace_inner_commutator {X A : M} (hX : Xᴴ = -X) :
    (Aᴴ * (X * (X * A - A * X) - (X * A - A * X) * X)).trace =
      -((X * A - A * X)ᴴ * (X * A - A * X)).trace := by
  have hC : (X * A - A * X)ᴴ = -(Aᴴ * X - X * Aᴴ) := by
    simp only [conjTranspose_sub, conjTranspose_mul, hX]; noncomm_ring
  generalize X * A - A * X = C at hC ⊢
  rw [hC, neg_mul, trace_neg, neg_neg]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle Aᴴ C X]

theorem dcLaplacian_inner {κ : Type*} [Fintype κ] {X : κ → M} (hX : ∀ a, (X a)ᴴ = -X a) (A : M) :
    (Aᴴ * dcLaplacian X A).trace.re =
      -∑ a, (((X a * A - A * X a)ᴴ * (X a * A - A * X a)).trace.re) := by
  simp only [dcLaplacian, Finset.mul_sum, trace_sum, Complex.re_sum, trace_inner_commutator (hX _),
    Complex.neg_re, Finset.sum_neg_distrib]

theorem re_trace_gram_nonneg (C : M) : 0 ≤ (Cᴴ * C).trace.re :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self C).trace_nonneg).1

/-- (O2 instance) The double-commutator Laplacian is dissipative, strictly so off its kernel,
and trace-free. -/
theorem dcLaplacian_dissipative {κ : Type*} [Fintype κ] {X : κ → M} (hX : ∀ a, (X a)ᴴ = -X a) :
    (∀ A, (Aᴴ * dcLaplacian X A).trace.re ≤ 0) ∧
    (∀ A, (Aᴴ * dcLaplacian X A).trace.re = 0 → dcLaplacian X A = 0) ∧
    (∀ A, (dcLaplacian X A).trace = 0) := by
  refine ⟨fun A => ?_, fun A hA => ?_, fun A => ?_⟩
  · rw [dcLaplacian_inner hX]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun a _ => re_trace_gram_nonneg _)
  · rw [dcLaplacian_inner hX, neg_eq_zero] at hA
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => re_trace_gram_nonneg _).mp hA
    have hC : ∀ a, X a * A - A * X a = 0 := fun a => by
      have h0 : ((X a * A - A * X a)ᴴ * (X a * A - A * X a)).trace = 0 :=
        Complex.ext (hz a (Finset.mem_univ a))
          (by
            have := (Complex.nonneg_iff.mp
              (posSemidef_conjTranspose_mul_self (X a * A - A * X a)).trace_nonneg).2
            rw [← this]; rfl)
      have := ((posSemidef_conjTranspose_mul_self _).trace_eq_zero_iff).mp h0
      exact conjTranspose_mul_self_eq_zero.mp this
    simp [dcLaplacian, hC]
  · simp only [dcLaplacian, trace_sum, trace_sub, Matrix.trace_mul_comm (X _) (X _ * A - A * X _),
      sub_self, Finset.sum_const_zero]

end
end Unification.Correspondence

#print axioms Unification.Correspondence.hasDerivAt_conjTranspose
#print axioms Unification.Correspondence.hasDerivAt_trace
#print axioms Unification.Correspondence.const_of_hasDerivAt_zero
#print axioms Unification.Correspondence.matrix_const_of_hasDerivWithinAt_zero
#print axioms Unification.Correspondence.lax_sandwich_const
#print axioms Unification.Correspondence.lax_one
#print axioms Unification.Correspondence.transport_unitary
#print axioms Unification.Correspondence.transport_unique
#print axioms Unification.Correspondence.lax_transport
#print axioms Unification.Correspondence.conj_orbit_hasDerivWithinAt
#print axioms Unification.Correspondence.trace_conj
#print axioms Unification.Correspondence.ZeitlinFluid.generator_skew
#print axioms Unification.Correspondence.ZeitlinFluid.hamiltonian_hermitian
#print axioms Unification.Correspondence.ZeitlinFluid.effHamiltonian_hermitian
#print axioms Unification.Correspondence.Propagator.isUnitary
#print axioms Unification.Correspondence.Propagator.mem_unitary
#print axioms Unification.Correspondence.Propagator.unique
#print axioms Unification.Correspondence.Propagator.vorticity_conj
#print axioms Unification.Correspondence.Propagator.hamiltonian_conj
#print axioms Unification.Correspondence.polynomial_equivariant
#print axioms Unification.Correspondence.spectral_equivariant
#print axioms Unification.Correspondence.spectral_positive
#print axioms Unification.Correspondence.gibbs_equivariant
#print axioms Unification.Correspondence.gibbs_posSemidef
#print axioms Unification.Correspondence.gibbs_trace_ne_zero
#print axioms Unification.Correspondence.complex_inv_nonneg
#print axioms Unification.Correspondence.stateOf_density
#print axioms Unification.Correspondence.stateOf_conj
#print axioms Unification.Correspondence.Propagator.state_conj
#print axioms Unification.Correspondence.Propagator.state_density
#print axioms Unification.Correspondence.Propagator.state_hasDerivWithinAt
#print axioms Unification.Correspondence.Propagator.state_vonNeumann
#print axioms Unification.Correspondence.Propagator.transport_effect_iff
#print axioms Unification.Correspondence.Propagator.transport_effect_bijective
#print axioms Unification.Correspondence.Propagator.born_constant
#print axioms Unification.Correspondence.Propagator.casimir_conserved
#print axioms Unification.Correspondence.casimir_clock_record
#print axioms Unification.Correspondence.Propagator.state_record
#print axioms Unification.Correspondence.fluid_is_quantum
#print axioms Unification.Correspondence.gibbs_fluid_is_quantum
#print axioms Unification.Correspondence.enstrophy_eq_neg_trace_sq
#print axioms Unification.Correspondence.enstrophy_conj
#print axioms Unification.Correspondence.ViscousZeitlinFluid.trace_bracket_zero
#print axioms Unification.Correspondence.ViscousZeitlinFluid.enstrophy_hasDerivAt
#print axioms Unification.Correspondence.ViscousZeitlinFluid.enstrophy_antitone
#print axioms Unification.Correspondence.ViscousZeitlinFluid.deriv_enstrophy_neg
#print axioms Unification.Correspondence.ViscousZeitlinFluid.enstrophy_strict
#print axioms Unification.Correspondence.ViscousZeitlinFluid.not_unitary_conj
#print axioms Unification.Correspondence.ViscousZeitlinFluid.hamiltonian_hermitian
#print axioms Unification.Correspondence.ViscousZeitlinFluid.enstrophy_hamiltonian
#print axioms Unification.Correspondence.trace_sq_eq_sum_eigenvalues
#print axioms Unification.Correspondence.trace_sq_eq_of_charpoly_eq
#print axioms Unification.Correspondence.ViscousZeitlinFluid.spectrum_changes
#print axioms Unification.Correspondence.ViscousZeitlinFluid.trace_conserved
#print axioms Unification.Correspondence.ViscousZeitlinFluid.purity_eq_quantum
#print axioms Unification.Correspondence.ViscousZeitlinFluid.affine_trace_conserved
#print axioms Unification.Correspondence.ViscousZeitlinFluid.trace_hermitian_real
#print axioms Unification.Correspondence.ViscousZeitlinFluid.affine_purity_eq
#print axioms Unification.Correspondence.ViscousZeitlinFluid.affine_purity_strict
#print axioms Unification.Correspondence.ViscousZeitlinFluid.affine_density
#print axioms Unification.Correspondence.ViscousZeitlinFluid.viscosity_decoheres
#print axioms Unification.Correspondence.squareState_scale_invariant
#print axioms Unification.Correspondence.trace_inner_commutator
#print axioms Unification.Correspondence.dcLaplacian_inner
#print axioms Unification.Correspondence.re_trace_gram_nonneg
#print axioms Unification.Correspondence.dcLaplacian_dissipative
