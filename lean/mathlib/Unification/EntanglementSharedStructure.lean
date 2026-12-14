import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Unification.AlignmentArrow
import Unification.MeasurementAsErasure
import Unification.Quantum.Entanglement

/-!
# Entanglement as Shared High-Dimensional Structure (Cut-Relativity, Registration Fragility, and Goldilocks Coupling)

Formalizes entanglement as shared high-dimensional structure:
- Whether a fixed state is entangled or separable depends on the chosen factorisation (cut) of the
  high-dimensional whole, and registration at a cut destroys entanglement at Landauer cost.
- Bipartite entanglement exhibits an intermediate-coupling ("bubble") optimum: both very weak
  coupling and strong coupling-driven registration suppress shared structure.

## Prior art and physical framing

- **Cut-relativity / virtual subsystems (Section 2):** P. Zanardi, *"Virtual Quantum Subsystems"*,
  Phys. Rev. Lett. **87**, 077901 (2001); P. Zanardi, D. A. Lidar, and S. Lloyd, *"Quantum Tensor
  Product Structures are Observable Induced"*, Phys. Rev. Lett. **92**, 060402 (2004). Whether a
  fixed pure state `ψ` on `ℂ^{a b}` is separable or maximally entangled is not an intrinsic
  property of `ψ` alone — it is jointly determined by `ψ` and the chosen factorisation (cut)
  `ℂ^{a b} ≃ ℂ^a ⊗ ℂ^b`.
- **Fragility = registration (Section 3):** Reusing `Unification.MeasurementAsErasure`,
  registering factor `A` in a basis (`pinch Prod.fst`) and copying the outcome into a third
  register `E` (`measurementDilation`) destroys all `A:B` entanglement — leaving a separable
  convex combination of product states — while erasing coherence equal to the exact relative
  entropy `D(ρ ‖ P_A(ρ)) = S(P_A(ρ)) - S(ρ)` and incurring the Landauer heat price
  `k_B T ln 2 · H₂(p)` per write into a full register (no native blank).
- **Robustness vs. fragility (Section 4):**
  - *Subthreshold / unregistered sectors:* under local reversible (unitary) evolution
    `U_A ⊗ U_B` with no pinch, the Schmidt rank `sharedDim M` and reduced von Neumann entropy
    are strictly invariant for all steps.
  - *Registered sectors:* one pinch suffices (`(pinch Prod.fst)^[k] = pinch Prod.fst` for all
    `k ≥ 1`), immediately collapsing the `A:B` state to a separable mixture at the first
    registration event.
  - **CONJECTURE (physical interpretation, not proved as a theorem):** Gravity-mediated
    entanglement (e.g. Bose–Marletto–Vedral-type sectors) is extraordinarily robust because
    gravitational coupling is so weak that it remains below registration threshold and almost
    never triggers a basis pinch into a thermodynamic register, whereas electromagnetic and
    collisional sectors register rapidly and lose entanglement at the first pinch.
- **Goldilocks coupling — "entanglement is like a bubble" (Section 6):**
  - **6a (Exact two-qubit Ising + dephasing model):** `U(g, t) = exp(-i g t Z ⊗ Z)` on `|+⟩|+⟩`
    generates pure-state concurrence `|sin(2 g t)|`, while local `Z`-dephasing driven by the same
    coupling at rate `γ(g) = κ g^2` damps off-diagonal coherences by `η = exp(-κ g^2 t)`. Both
    the damped concurrence envelope `C_env(g) = |sin(2 g t)| exp(-κ g^2 t)` (the exact top
    Wootters eigenvalue splitting `λ₁ - λ₂`) and the exact mixed-state Wootters concurrence
    `C_exact(g) = max(0, η |sin(2 g t)| - (1 - η^2) / 2)` vanish as `g → 0` and as `g → ∞`
    (exact sudden death for `C_exact`), and attain a strictly positive global maximum at an
    explicitly bounded intermediate coupling `g*` (`1 / √(2 t (t + κ)) ≤ g* < π / (4 t)` for
    `C_env`). Countermodel: at `κ = 0` (no coupling-driven registration), no Goldilocks upper
    cutoff exists and concurrence repeatedly hits `1` at arbitrarily large `g`.
  - **6b (Alignment / oscillator version, linked to `Unification.AlignmentArrow` / `NestedPulse`):**
    At `K = 0` (`AlignmentArrow.zero_coupling_no_arrow`), units are independent and cross-block
    shared structure is `0`; at full phase alignment (`AlignmentArrow.FullPhaseAlignment`,
    `r = 1`), all units lock onto a single collective mode, collapsing the cross-block phase
    correlation rank to `1`; in an explicit finite `m`-mode cross-block correlation model
    (`2 ≤ m`), the participation dimension vanishes at `K = 0`, collapses to `1` as `K → ∞`
    (with limit matrix of exact rank `1`), and attains its exact global maximum `m > 1` at the
    intermediate synchronisation edge `K* = 1`.
    **CONJECTURE (physical analogy, not proved as a theorem):** Identifying the classical/Gaussian
    oscillator cross-block participation dimension with physical quantum entanglement is a
    structural analogy, not an identity of Hilbert-space states.

Scope: finite-dimensional complex matrices only (`[Fintype A] [DecidableEq A] ...`).
Proved with no proof shortcuts, depending only on the standard Lean foundations
(`[propext, Classical.choice, Quot.sound]`).
-/

namespace Unification.EntanglementSharedStructure

open Matrix Finset Filter
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Topology TensorProduct

noncomputable section

/-! ## Section 1: Shared Structure = Schmidt Rank -/

section SchmidtRank

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Flatten an `A × B` coefficient matrix `M` into a state vector on `A × B`. -/
def flatten (M : Matrix A B ℂ) : A × B → ℂ := fun p => M p.1 p.2

/-- Unflatten a state vector `ψ : A × B → ℂ` into an `A × B` coefficient matrix. -/
def unflatten (ψ : A × B → ℂ) : Matrix A B ℂ := Matrix.of fun i j => ψ (i, j)

@[simp]
theorem flatten_unflatten (ψ : A × B → ℂ) : flatten (unflatten ψ) = ψ := rfl

@[simp]
theorem unflatten_flatten (M : Matrix A B ℂ) : unflatten (flatten M) = M := rfl

/-- Normalization of a pure bipartite state represented by its coefficient matrix `M`:
`Tr(M Mᴴ) = 1` (equivalently `∑_{i,j} ‖M i j‖² = 1`). -/
def IsPureState (M : Matrix A B ℂ) : Prop :=
  (M * Mᴴ).trace = 1

/-- `Tr(M Mᴴ) = ∑ i, ∑ j, ‖M i j‖²` as a complex number. -/
theorem trace_mul_conjTranspose_eq_sum_norm_sq (M : Matrix A B ℂ) :
    (M * Mᴴ).trace = ((∑ i : A, ∑ j : B, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pure-state normalization is equivalent to unit Frobenius norm squared `∑_{i,j} ‖M i j‖² = 1`. -/
theorem isPureState_iff_sum_norm_sq (M : Matrix A B ℂ) :
    IsPureState M ↔ ∑ i : A, ∑ j : B, ‖M i j‖ ^ 2 = 1 := by
  unfold IsPureState
  rw [trace_mul_conjTranspose_eq_sum_norm_sq]
  exact_mod_cast Iff.rfl

/-- Pure-state normalization is equivalent to `star (flatten M) ⬝ᵥ flatten M = 1`. -/
theorem isPureState_iff_dotProduct (M : Matrix A B ℂ) :
    IsPureState M ↔ star (flatten M) ⬝ᵥ flatten M = 1 := by
  rw [IsPureState, trace_mul_conjTranspose_eq_sum_norm_sq]
  have hdot : star (flatten M) ⬝ᵥ flatten M =
      ((∑ i : A, ∑ j : B, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, flatten, Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hdot]

/-- A pure state matrix is necessarily nonzero. -/
theorem ne_zero_of_isPureState {M : Matrix A B ℂ} (hM : IsPureState M) : M ≠ 0 := by
  intro h0
  rw [h0] at hM
  simp [IsPureState] at hM

/-- Pure bipartite density matrix `|ψ⟩⟨ψ| = vecMulVec (flatten M) (star (flatten M))` on `A × B`. -/
def pureDensityMat (M : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  delta% Quantum.pureDensityOfMatrix M

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- `EntanglementSharedStructure.pureDensityMat` coincides definitionally with
`Quantum.pureDensityOfMatrix`. -/
theorem pureDensityMat_eq_quantum (M : Matrix A B ℂ) :
    pureDensityMat M = Quantum.pureDensityOfMatrix M := rfl

@[simp]
theorem pureDensityMat_apply (M : Matrix A B ℂ) (p q : A × B) :
    pureDensityMat M p q = M p.1 p.2 * star (M q.1 q.2) := rfl

/-- `pureDensityMat M` is positive semidefinite for every matrix `M`. -/
theorem pureDensityMat_posSemidef (M : Matrix A B ℂ) : (pureDensityMat M).PosSemidef :=
  Quantum.pureDensityOfMatrix_posSemidef M

/-- Trace of `pureDensityMat M` equals `Tr(M Mᴴ)`. -/
theorem pureDensityMat_trace (M : Matrix A B ℂ) :
    (pureDensityMat M).trace = (M * Mᴴ).trace :=
  Quantum.pureDensityOfMatrix_trace M

/-- Pure bipartite state as a `MeasurementAsErasure.DensityMatrix (A × B)`. -/
def pureDensity (M : Matrix A B ℂ) (hM : IsPureState M) :
    MeasurementAsErasure.DensityMatrix (A × B) where
  mat := pureDensityMat M
  posSemidef := pureDensityMat_posSemidef M
  trace_eq_one := by rw [pureDensityMat_trace, hM]

/-- Partial trace over `B` of `|ψ⟩⟨ψ|` is `M * Mᴴ`. -/
theorem partialTraceRight_pureDensityMat (M : Matrix A B ℂ) :
    MeasurementAsErasure.partialTraceRight (pureDensityMat M) = M * Mᴴ :=
  Quantum.partialTraceRight_pureDensityOfMatrix M

/-- Partial trace over `A` of `|ψ⟩⟨ψ|` is `Mᵀ * (Mᵀ)ᴴ`. -/
theorem partialTraceLeft_pureDensityMat (M : Matrix A B ℂ) :
    MeasurementAsErasure.partialTraceLeft (pureDensityMat M) = Mᵀ * (Mᵀ)ᴴ :=
  Quantum.partialTraceLeft_pureDensityOfMatrix M

/-- Reduced density matrix on factor `A`: `ρ_A = Tr_B(|ψ⟩⟨ψ|) = M * Mᴴ`. -/
def reducedLeft (M : Matrix A B ℂ) (hM : IsPureState M) :
    MeasurementAsErasure.DensityMatrix A where
  mat := Quantum.reducedLeftOfMatrix M
  posSemidef := Quantum.reducedLeftOfMatrix_posSemidef M
  trace_eq_one := hM

/-- Reduced density matrix on factor `B`: `ρ_B = Tr_A(|ψ⟩⟨ψ|) = Mᵀ * (Mᵀ)ᴴ`. -/
def reducedRight (M : Matrix A B ℂ) (hM : IsPureState M) :
    MeasurementAsErasure.DensityMatrix B where
  mat := Quantum.reducedRightOfMatrix M
  posSemidef := Quantum.reducedRightOfMatrix_posSemidef M
  trace_eq_one := (Quantum.reducedRightOfMatrix_trace M).trans hM

/-- On the coefficient matrix of a bipartite tensor `ψ`, the underlying matrix of `pureDensity`
equals `Quantum.pureDensity ψ`. -/
theorem pureDensity_coefficients_mat {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ))
    (hψ : IsPureState (Quantum.coefficients ψ)) :
    (pureDensity (Quantum.coefficients ψ) hψ).mat = Quantum.pureDensity ψ := rfl

/-- On the coefficient matrix of a bipartite tensor `ψ`, the underlying matrix of `reducedLeft`
equals `Quantum.reducedLeft ψ`. -/
theorem reducedLeft_coefficients_mat {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ))
    (hψ : IsPureState (Quantum.coefficients ψ)) :
    (reducedLeft (Quantum.coefficients ψ) hψ).mat = Quantum.reducedLeft ψ := rfl

/-- On the coefficient matrix of a bipartite tensor `ψ`, the underlying matrix of `reducedRight`
equals `Quantum.reducedRight ψ`. -/
theorem reducedRight_coefficients_mat {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ))
    (hψ : IsPureState (Quantum.coefficients ψ)) :
    (reducedRight (Quantum.coefficients ψ) hψ).mat = Quantum.reducedRight ψ := rfl

@[simp]
theorem reducedLeft_mat (M : Matrix A B ℂ) (hM : IsPureState M) :
    (reducedLeft M hM).mat = M * Mᴴ := rfl

@[simp]
theorem reducedRight_mat (M : Matrix A B ℂ) (hM : IsPureState M) :
    (reducedRight M hM).mat = Mᵀ * (Mᵀ)ᴴ := rfl

theorem reducedLeft_eq_partialTraceRight (M : Matrix A B ℂ) (hM : IsPureState M) :
    (reducedLeft M hM).mat = MeasurementAsErasure.partialTraceRight (pureDensityMat M) :=
  (partialTraceRight_pureDensityMat M).symm

theorem reducedRight_eq_partialTraceLeft (M : Matrix A B ℂ) (hM : IsPureState M) :
    (reducedRight M hM).mat = MeasurementAsErasure.partialTraceLeft (pureDensityMat M) :=
  (partialTraceLeft_pureDensityMat M).symm

/-- **Shared dimension (Schmidt rank):** the matrix rank of the bipartite coefficient matrix `M`.
"Two parts share high-dimensional structure" means high `sharedDim M`. -/
def sharedDim (M : Matrix A B ℂ) : ℕ := M.rank

/-- On the coefficient matrix of a bipartite tensor `ψ`, `sharedDim` equals `Quantum.schmidtRank ψ`. -/
theorem sharedDim_coefficients {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    sharedDim (Quantum.coefficients ψ) = Quantum.schmidtRank ψ := rfl

/-- Schmidt rank is bounded above by `min |A| |B|`. -/
theorem sharedDim_le_min (M : Matrix A B ℂ) :
    sharedDim M ≤ min (Fintype.card A) (Fintype.card B) :=
  le_min (Matrix.rank_le_card_height M) (Matrix.rank_le_card_width M)

/-- Every pure state has shared dimension at least `1`. -/
theorem one_le_sharedDim {M : Matrix A B ℂ} (hM : IsPureState M) : 1 ≤ sharedDim M := by
  by_contra hlt
  have h0 : M.rank = 0 := by unfold sharedDim at hlt; omega
  have hM0 : M = 0 := by
    ext i j
    have hbot : LinearMap.range M.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hmem : M *ᵥ Pi.single j (1 : ℂ) ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hi := congrFun hmem i
    simpa [Matrix.mulVec_single] using hi
  exact ne_zero_of_isPureState hM hM0

/-- The reduced state `ρ_A = M Mᴴ` has exact matrix rank equal to `sharedDim M`. -/
theorem reducedLeft_rank_eq_sharedDim (M : Matrix A B ℂ) (hM : IsPureState M) :
    (reducedLeft M hM).mat.rank = sharedDim M :=
  Matrix.rank_self_mul_conjTranspose M

/-- The reduced state `ρ_B = Tr_A(|ψ⟩⟨ψ|)` has exact matrix rank equal to `sharedDim M`. -/
theorem reducedRight_rank_eq_sharedDim (M : Matrix A B ℂ) (hM : IsPureState M) :
    (reducedRight M hM).mat.rank = sharedDim M := by
  rw [reducedRight_mat, Matrix.rank_self_mul_conjTranspose, Matrix.rank_transpose, sharedDim]

/-- A bipartite pure state `M` is a **product state** (`|u⟩ ⊗ |v⟩`) iff `M = vecMulVec u v`. -/
def IsProductState (M : Matrix A B ℂ) : Prop :=
  delta% Quantum.IsProductMatrix M

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- `EntanglementSharedStructure.IsProductState` coincides definitionally with
`Quantum.IsProductMatrix`. -/
theorem isProductState_eq_quantum (M : Matrix A B ℂ) :
    IsProductState M = Quantum.IsProductMatrix M := rfl

/-- On the coefficient matrix of a bipartite tensor `ψ`, `IsProductState` is equivalent to
`Quantum.IsProduct ψ`. -/
theorem isProductState_coefficients_iff {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    IsProductState (Quantum.coefficients ψ) ↔ Quantum.IsProduct ψ :=
  (Quantum.isProduct_iff_isProductMatrix ψ).symm

/-- **Part (1a): Product state iff Schmidt rank = 1.**
For any pure state `M` on `ℂ^A ⊗ ℂ^B`, `M` is a product state if and only if `sharedDim M = 1`. -/
theorem isProductState_iff_sharedDim_eq_one {M : Matrix A B ℂ} (hM : IsPureState M) :
    IsProductState M ↔ sharedDim M = 1 :=
  Quantum.isProductMatrix_iff_rank_eq_one (ne_zero_of_isPureState hM)

/-! ### Von Neumann Entropy Bounds via Schmidt Rank -/

/-- Every density matrix has nonnegative von Neumann entropy (`0 ≤ S(ρ)`). -/
theorem vonNeumannEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    0 ≤ MeasurementAsErasure.vonNeumannEntropy ρ := by
  unfold MeasurementAsErasure.vonNeumannEntropy
  refine Finset.sum_nonneg fun i _ => ?_
  have hnn : 0 ≤ ρ.isHermitian.eigenvalues i := ρ.posSemidef.eigenvalues_nonneg i
  have hle1 : ρ.isHermitian.eigenvalues i ≤ 1 := by
    have hsum := ρ.sum_eigenvalues_eq_one
    have hsingle : ρ.isHermitian.eigenvalues i ≤ ∑ j : ι, ρ.isHermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ => ρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    linarith
  exact Real.negMulLog_nonneg hnn hle1

/-- Every density matrix has positive matrix rank (`1 ≤ ρ.mat.rank`). -/
theorem densityMatrix_rank_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    0 < ρ.mat.rank := by
  rw [ρ.isHermitian.rank_eq_card_non_zero_eigs]
  rw [Fintype.card_pos_iff]
  by_contra hne
  have hall : ∀ i : ι, ρ.isHermitian.eigenvalues i = 0 := by
    intro i
    by_contra hnz
    exact hne ⟨⟨i, hnz⟩⟩
  have hsum := ρ.sum_eigenvalues_eq_one
  simp [hall] at hsum

/-- **Entropy–rank upper bound and equality characterization:**
For any density matrix `ρ` of rank `r = ρ.mat.rank`:
1. `S(ρ) ≤ log r`;
2. `S(ρ) = log r` if and only if every nonzero eigenvalue of `ρ` equals `1 / r`. -/
theorem vonNeumannEntropy_le_log_rank_and_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    MeasurementAsErasure.vonNeumannEntropy ρ ≤ Real.log (ρ.mat.rank : ℝ) ∧
    (MeasurementAsErasure.vonNeumannEntropy ρ = Real.log (ρ.mat.rank : ℝ) ↔
      ∀ i : ι, ρ.isHermitian.eigenvalues i ≠ 0 →
        ρ.isHermitian.eigenvalues i = 1 / (ρ.mat.rank : ℝ)) := by
  set lam := ρ.isHermitian.eigenvalues
  set S : Finset ι := Finset.univ.filter (fun i : ι => lam i ≠ 0)
  have hcard : S.card = ρ.mat.rank := by
    rw [ρ.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hr_pos : (0 : ℝ) < (ρ.mat.rank : ℝ) := by
    exact_mod_cast densityMatrix_rank_pos ρ
  have hr_ne : (ρ.mat.rank : ℝ) ≠ 0 := hr_pos.ne'
  have hsumS : ∑ i ∈ S, lam i = 1 := by
    rw [← ρ.sum_eigenvalues_eq_one]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hentS : MeasurementAsErasure.vonNeumannEntropy ρ = ∑ i ∈ S, Real.negMulLog (lam i) := by
    unfold MeasurementAsErasure.vonNeumannEntropy
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hterm_eq : ∀ i ∈ S,
      Real.negMulLog (lam i) - lam i * Real.log (ρ.mat.rank : ℝ) =
        lam i * Real.log (1 / ((ρ.mat.rank : ℝ) * lam i)) := by
    intro i hi
    have hnz : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpos : 0 < lam i := lt_of_le_of_ne (ρ.posSemidef.eigenvalues_nonneg i) hnz.symm
    rw [Real.negMulLog_def, one_div, Real.log_inv, Real.log_mul hr_ne hpos.ne']
    ring
  have hterm_le : ∀ i ∈ S,
      Real.negMulLog (lam i) - lam i * Real.log (ρ.mat.rank : ℝ) ≤
        1 / (ρ.mat.rank : ℝ) - lam i := by
    intro i hi
    have hnz : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpos : 0 < lam i := lt_of_le_of_ne (ρ.posSemidef.eigenvalues_nonneg i) hnz.symm
    have harg : 0 < 1 / ((ρ.mat.rank : ℝ) * lam i) := by positivity
    have hlog := Real.log_le_sub_one_of_pos harg
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    rw [hterm_eq i hi]
    have hrhs : lam i * (1 / ((ρ.mat.rank : ℝ) * lam i) - 1) = 1 / (ρ.mat.rank : ℝ) - lam i := by
      field_simp [hr_ne, hpos.ne']
    linarith
  have hdiff_eq :
      MeasurementAsErasure.vonNeumannEntropy ρ - Real.log (ρ.mat.rank : ℝ) =
        ∑ i ∈ S, (Real.negMulLog (lam i) - lam i * Real.log (ρ.mat.rank : ℝ)) := by
    rw [hentS, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumS, one_mul]
  have hrhs_sum : ∑ i ∈ S, (1 / (ρ.mat.rank : ℝ) - lam i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsumS]
    field_simp [hr_ne]
    ring
  have hle : MeasurementAsErasure.vonNeumannEntropy ρ ≤ Real.log (ρ.mat.rank : ℝ) := by
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← hdiff_eq, hrhs_sum] at hsum_le
    linarith
  refine ⟨hle, ⟨?_, ?_⟩⟩
  · intro heq i hnz
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
    have hsum0 : ∑ j ∈ S, ((1 / (ρ.mat.rank : ℝ) - lam j) -
        (Real.negMulLog (lam j) - lam j * Real.log (ρ.mat.rank : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, hrhs_sum, ← hdiff_eq, heq, sub_self, sub_zero]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => by
      linarith [hterm_le j hj]).mp hsum0 i hi
    have hpos : 0 < lam i := lt_of_le_of_ne (ρ.posSemidef.eigenvalues_nonneg i) hnz.symm
    have harg : 0 < 1 / ((ρ.mat.rank : ℝ) * lam i) := by positivity
    by_contra hne
    have harg_ne : 1 / ((ρ.mat.rank : ℝ) * lam i) ≠ 1 := by
      intro h1
      apply hne
      have hmul : (ρ.mat.rank : ℝ) * lam i = 1 := by
        rw [div_eq_iff (mul_pos hr_pos hpos).ne', one_mul] at h1
        exact h1.symm
      rw [eq_div_iff hr_ne, mul_comm]
      exact hmul
    have hlt := Real.log_lt_sub_one_of_pos harg harg_ne
    have hmul_lt := mul_lt_mul_of_pos_left hlt hpos
    rw [← hterm_eq i hi] at hmul_lt
    have hrhs : lam i * (1 / ((ρ.mat.rank : ℝ) * lam i) - 1) = 1 / (ρ.mat.rank : ℝ) - lam i := by
      field_simp [hr_ne, hpos.ne']
    linarith
  · intro hall
    rw [hentS]
    have hsum_eq : ∑ i ∈ S, Real.negMulLog (lam i) =
        ∑ _i ∈ S, (1 / (ρ.mat.rank : ℝ)) * Real.log (ρ.mat.rank : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnz : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [hall i hnz]
      unfold Real.negMulLog
      rw [one_div, Real.log_inv]
      ring
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [hr_ne]

/-- **Part (1b): Reduced von Neumann entropy is bounded by `log (sharedDim M)`.** -/
theorem vonNeumannEntropy_reducedLeft_le_log_sharedDim (M : Matrix A B ℂ) (hM : IsPureState M) :
    MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) ≤ Real.log (sharedDim M : ℝ) := by
  have h := (vonNeumannEntropy_le_log_rank_and_eq_iff (reducedLeft M hM)).1
  rwa [reducedLeft_rank_eq_sharedDim M hM] at h

/-- **Part (1b', right factor):** `S(ρ_B) ≤ log (sharedDim M)`. -/
theorem vonNeumannEntropy_reducedRight_le_log_sharedDim (M : Matrix A B ℂ) (hM : IsPureState M) :
    MeasurementAsErasure.vonNeumannEntropy (reducedRight M hM) ≤ Real.log (sharedDim M : ℝ) := by
  have h := (vonNeumannEntropy_le_log_rank_and_eq_iff (reducedRight M hM)).1
  rwa [reducedRight_rank_eq_sharedDim M hM] at h

/-- **Zero reduced entropy iff rank 1 (product state):**
`S(ρ_A) = 0 ↔ sharedDim M = 1`. -/
theorem vonNeumannEntropy_reducedLeft_eq_zero_iff (M : Matrix A B ℂ) (hM : IsPureState M) :
    MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = 0 ↔ sharedDim M = 1 := by
  constructor
  · intro h0
    set ρ := reducedLeft M hM
    set lam := ρ.isHermitian.eigenvalues
    have hterm_nn : ∀ i : A, 0 ≤ Real.negMulLog (lam i) := fun i => by
      have hnn := ρ.posSemidef.eigenvalues_nonneg i
      have hle1 : lam i ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => ρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
        linarith [ρ.sum_eigenvalues_eq_one]
      exact Real.negMulLog_nonneg hnn hle1
    have h01 : ∀ i : A, lam i = 0 ∨ lam i = 1 := fun i => by
      have hterm0 : Real.negMulLog (lam i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp h0 i (Finset.mem_univ i)
      unfold Real.negMulLog at hterm0
      rcases mul_eq_zero.mp hterm0 with hneg | hlog
      · left; linarith
      · rcases Real.log_eq_zero.mp hlog with hzero | hone | hneg1
        · left; exact hzero
        · right; exact hone
        · exfalso; linarith [ρ.posSemidef.eigenvalues_nonneg i]
    have hcard_one : (Finset.univ.filter (fun i : A => lam i ≠ 0)).card = 1 := by
      have hsum : ∑ i ∈ Finset.univ.filter (fun i : A => lam i ≠ 0), lam i = 1 := by
        rw [← ρ.sum_eigenvalues_eq_one]
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      have hconst : ∑ i ∈ Finset.univ.filter (fun i : A => lam i ≠ 0), lam i =
          ((Finset.univ.filter (fun i : A => lam i ≠ 0)).card : ℝ) := by
        trans ∑ _i ∈ Finset.univ.filter (fun i : A => lam i ≠ 0), (1 : ℝ)
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hnz : lam i ≠ 0 := (Finset.mem_filter.mp hi).2
          exact (h01 i).resolve_left hnz
        · simp
      rw [hconst] at hsum
      exact_mod_cast hsum
    rw [← reducedLeft_rank_eq_sharedDim M hM, ρ.isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    exact hcard_one
  · intro hr1
    have hle := vonNeumannEntropy_reducedLeft_le_log_sharedDim M hM
    rw [hr1, Nat.cast_one, Real.log_one] at hle
    exact le_antisymm hle (vonNeumannEntropy_nonneg (reducedLeft M hM))

/-- Helper: von Neumann entropy of a diagonal density matrix `diag(d)` equals
`∑ i, Real.negMulLog (d i)`. -/
theorem vonNeumannEntropy_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : MeasurementAsErasure.DensityMatrix ι) (d : ι → ℝ)
    (hdiag : ρ.mat = Matrix.diagonal (fun i => (d i : ℂ))) :
    MeasurementAsErasure.vonNeumannEntropy ρ = ∑ i : ι, Real.negMulLog (d i) := by
  have hchar : ρ.mat.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [hdiag, Matrix.charpoly_diagonal]
  have hroots : ρ.mat.charpoly.roots = Multiset.map (fun i : ι => (d i : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have heigs := ρ.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hroots] at heigs
  have hre := congrArg (Multiset.map Complex.re) heigs
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re] at hre
  have hsum := congrArg (fun s => (s.map Real.negMulLog).sum) hre
  simp only [Multiset.map_map, Function.comp_def] at hsum
  simp only [MeasurementAsErasure.vonNeumannEntropy, Finset.sum_eq_multiset_sum]
  exact hsum.symm

/-- **Maximally entangled state of Schmidt rank `r`** on `ℂ^a ⊗ ℂ^b` (`1 ≤ r ≤ min a b`):
`M_{ij} = 1 / √r` if `i = j < r`, else `0`. -/
def maxEntangledMat (a b r : ℕ) : Matrix (Fin a) (Fin b) ℂ :=
  Matrix.of fun i j =>
    if i.val = j.val ∧ i.val < r then ((1 / Real.sqrt (r : ℝ) : ℝ) : ℂ) else 0

/-- `maxEntangledMat a b r` is a normalized pure state whenever `1 ≤ r`, `r ≤ a`, `r ≤ b`. -/
theorem maxEntangledMat_isPureState {a b r : ℕ} (hr : 1 ≤ r) (ha : r ≤ a) (hb : r ≤ b) :
    IsPureState (maxEntangledMat a b r) := by
  rw [isPureState_iff_sum_norm_sq]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrow : ∀ i : Fin a,
      (∑ j : Fin b, ‖maxEntangledMat a b r i j‖ ^ 2) =
        if i.val < r then (1 / (r : ℝ)) else 0 := by
    intro i
    by_cases hir : i.val < r
    · have hib : i.val < b := lt_of_lt_of_le hir hb
      rw [if_pos hir, Finset.sum_eq_single (⟨i.val, hib⟩ : Fin b)]
      · simp only [maxEntangledMat, Matrix.of_apply, hir, and_self, ↓reduceIte,
          Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt hrpos.le]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [maxEntangledMat, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hir]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [maxEntangledMat, hir]
  simp_rw [hrow]
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun i : Fin a => i.val < r)).card = r := by
    have hbij : (Finset.univ.filter (fun i : Fin a => i.val < r)).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun (i : Fin a) (hi : i ∈ Finset.univ.filter (fun i : Fin a => i.val < r)) =>
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt ha⟩, ?_, ?_⟩
        · simp [k.isLt]
        · exact Fin.ext rfl
    simpa using hbij
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp [hrpos.ne']

/-- Reduced state on `A` of `maxEntangledMat a b r` is `diag(1/r, ..., 1/r, 0, ..., 0)`. -/
theorem maxEntangledMat_reducedLeft_mat {a b r : ℕ} (hr : 1 ≤ r) (hb : r ≤ b) :
    maxEntangledMat a b r * (maxEntangledMat a b r)ᴴ =
      Matrix.diagonal (fun i : Fin a => if i.val < r then ((1 / (r : ℝ) : ℝ) : ℂ) else 0) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, maxEntangledMat,
    Matrix.of_apply]
  by_cases h12 : i₁ = i₂
  · subst h12
    simp only [↓reduceIte]
    by_cases hir : i₁.val < r
    · have hib : i₁.val < b := lt_of_lt_of_le hir hb
      rw [if_pos hir, Finset.sum_eq_single (⟨i₁.val, hib⟩ : Fin b)]
      · simp only [hir, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul]
        congr 1
        rw [one_div_mul_one_div, Real.mul_self_sqrt hrpos.le]
      · intro j _ hj
        have hne : i₁.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [if_neg hir]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hir]
  · simp only [h12, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : i₁.val = j.val ∧ i₁.val < r
    · have h2 : ¬ (i₂.val = j.val ∧ i₂.val < r) := fun h =>
        h12 (Fin.ext (h1.1.trans h.1.symm))
      simp [h1, h2]
    · simp [h1]

/-- **Part (1c): Maximally entangled state of rank `r` has exact Schmidt rank `r` and saturates
`S(ρ_A) = log r`.** -/
theorem maxEntangledMat_sharedDim_and_entropy {a b r : ℕ}
    (hr : 1 ≤ r) (ha : r ≤ a) (hb : r ≤ b) :
    let hM := maxEntangledMat_isPureState hr ha hb
    sharedDim (maxEntangledMat a b r) = r ∧
    MeasurementAsErasure.vonNeumannEntropy (reducedLeft (maxEntangledMat a b r) hM) =
      Real.log (r : ℝ) := by
  dsimp only
  have hM := maxEntangledMat_isPureState hr ha hb
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hdiag := maxEntangledMat_reducedLeft_mat (a := a) hr hb
  have hcard : (Finset.univ.filter (fun i : Fin a => i.val < r)).card = r := by
    have hbij : (Finset.univ.filter (fun i : Fin a => i.val < r)).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun (i : Fin a) (hi : i ∈ Finset.univ.filter (fun i : Fin a => i.val < r)) =>
          (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        exact ⟨⟨k.val, lt_of_lt_of_le k.isLt ha⟩, by simp [k.isLt], Fin.ext rfl⟩
    simpa using hbij
  have hrank : sharedDim (maxEntangledMat a b r) = r := by
    rw [← reducedLeft_rank_eq_sharedDim (maxEntangledMat a b r) hM, reducedLeft_mat, hdiag,
      Matrix.rank_diagonal, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun i : Fin a =>
        (if i.val < r then ((1 / (r : ℝ) : ℝ) : ℂ) else 0) ≠ 0) =
        Finset.univ.filter (fun i : Fin a => i.val < r) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero, hrpos.ne',
          not_false_eq_true]
      · simp [hi]
    rw [hfilt, hcard]
  have hent : MeasurementAsErasure.vonNeumannEntropy (reducedLeft (maxEntangledMat a b r) hM) =
      Real.log (r : ℝ) := by
    rw [vonNeumannEntropy_diagonal (reducedLeft (maxEntangledMat a b r) hM)
      (fun i : Fin a => if i.val < r then 1 / (r : ℝ) else 0) (by
        rw [reducedLeft_mat, hdiag]
        congr 1; ext i; split_ifs <;> simp)]
    have hite : ∀ i : Fin a,
        Real.negMulLog (if i.val < r then 1 / (r : ℝ) else 0) =
          if i.val < r then Real.negMulLog (1 / (r : ℝ)) else 0 := fun i => by
      split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    field_simp [hrpos.ne']
  exact ⟨hrank, hent⟩

end SchmidtRank

/-! ## Section 2: Entanglement Is Cut-Relative (Zanardi 2001; Zanardi–Lidar–Lloyd 2004) -/

section CutRelativity

/-- A square complex matrix `U` is **unitary** iff `U * Uᴴ = 1` and `Uᴴ * U = 1`. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- Unitary matrices preserve the Hermitian inner product `star u ⬝ᵥ u`. -/
theorem unitary_preserves_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (u : ι → ℂ) :
    star (U *ᵥ u) ⬝ᵥ (U *ᵥ u) = star u ⬝ᵥ u := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU.2, Matrix.vecMul_one]

/-- **Unitary transitivity on unit vectors in `ℂ^ι` (via explicit Householder reflection):**
for any two unit vectors `u, w : ι → ℂ` (`star u ⬝ᵥ u = 1`, `star w ⬝ᵥ w = 1`), there exists
a unitary matrix `V : Matrix ι ι ℂ` with `V *ᵥ u = w`. -/
theorem exists_unitary_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u w : ι → ℂ} (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    ∃ V : Matrix ι ι ℂ, IsUnitary V ∧ V *ᵥ u = w := by
  -- Choose unit phase `c` so `⟨u, c • w⟩` is real and `≤ 0`.
  set α : ℂ := star u ⬝ᵥ w
  let c : ℂ := if α = 0 then 1 else -(star α / ((‖α‖ : ℝ) : ℂ))
  have hc_unit : c * star c = 1 := by
    by_cases hα : α = 0
    · simp [c, hα]
    · have hnorm_ne : (‖α‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hα
      have hnormC_ne : ((‖α‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
      simp only [c, hα, ↓reduceIte, star_neg, star_div₀, Complex.star_def,
        Complex.conj_ofReal]
      have hmul : α * starRingEnd ℂ α = ((‖α‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      field_simp [hnormC_ne]
      simpa [mul_comm] using hmul
  have hc_unit' : star c * c = 1 := by rw [mul_comm, hc_unit]
  let w' : ι → ℂ := c • w
  have hw' : star w' ⬝ᵥ w' = 1 := by
    simp only [w', star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw, mul_one]
    exact hc_unit
  have hinner_real : star u ⬝ᵥ w' = ((-‖α‖ : ℝ) : ℂ) := by
    simp only [w', dotProduct_smul, smul_eq_mul]
    change c * α = ((-‖α‖ : ℝ) : ℂ)
    by_cases hα : α = 0
    · simp [c, hα]
    · have hnorm_ne : (‖α‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hα
      have hnormC_ne : ((‖α‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_ne
      simp only [c, hα, ↓reduceIte]
      have hmul : star α * α = ((‖α‖ : ℝ) : ℂ) * ((‖α‖ : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
      have : -(star α / ((‖α‖ : ℝ) : ℂ)) * α = -(star α * α / ((‖α‖ : ℝ) : ℂ)) := by ring
      rw [this, hmul, mul_div_cancel_right₀ _ hnormC_ne]
      push_cast; ring
  have hinner_symm : star w' ⬝ᵥ u = star u ⬝ᵥ w' := by
    have hconj : star (star u ⬝ᵥ w') = star w' ⬝ᵥ u := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hconj, hinner_real, Complex.star_def, Complex.conj_ofReal]
  -- Difference vector `d = u - w'` has norm squared `2 + 2‖α‖ ≥ 2 > 0`.
  let d : ι → ℂ := u - w'
  have hd_norm : star d ⬝ᵥ d = ((2 + 2 * ‖α‖ : ℝ) : ℂ) := by
    simp only [d, star_sub, sub_dotProduct, dotProduct_sub, hu, hw', hinner_symm, hinner_real]
    push_cast; ring
  have hd_ne : star d ⬝ᵥ d ≠ 0 := by
    rw [hd_norm, Complex.ofReal_ne_zero]
    linarith [norm_nonneg α]
  have hd_du : star d ⬝ᵥ u = ((1 + ‖α‖ : ℝ) : ℂ) := by
    simp only [d, star_sub, sub_dotProduct, hu, hinner_symm, hinner_real]
    push_cast; ring
  -- Householder reflection `H = 1 - (2 / ⟨d, d⟩) • (d ⊗ dᴴ)`.
  let β : ℂ := 2 / (star d ⬝ᵥ d)
  have hβ_star : star β = β := by
    simp only [β, hd_norm, star_div₀, Complex.star_def, Complex.conj_ofReal, map_ofNat]
  let H : Matrix ι ι ℂ := 1 - β • Matrix.vecMulVec d (star d)
  have hH_herm : Hᴴ = H := by
    simp only [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      hβ_star]
    congr 1; congr 1
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul',
      star_star]
    ring
  have hvv_sq : Matrix.vecMulVec d (star d) * Matrix.vecMulVec d (star d) =
      (star d ⬝ᵥ d) • Matrix.vecMulVec d (star d) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Pi.star_apply]
    calc ∑ k : ι, d i * star (d k) * (d k * star (d j))
        = ∑ k : ι, (star (d k) * d k) * (d i * star (d j)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k : ι, star (d k) * d k) * (d i * star (d j)) := (Finset.sum_mul _ _ _).symm
  have hH_sq : H * H = 1 := by
    simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hvv_sq, smul_sub, smul_smul]
    have hcoeff : β * (β * (star d ⬝ᵥ d)) = 2 * β := by
      simp only [β]
      field_simp [hd_ne]
    rw [hcoeff]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring
  have hHu : H *ᵥ u = w' := by
    ext i
    simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hmv : (Matrix.vecMulVec d (star d) *ᵥ u) i = d i * (star d ⬝ᵥ u) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmv]
    have hβ_du : β * (star d ⬝ᵥ u) = 1 := by
      simp only [β, hd_norm, hd_du]
      have h1pos : ((1 + ‖α‖ : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; linarith [norm_nonneg α]
      have h2eq : ((2 + 2 * ‖α‖ : ℝ) : ℂ) = 2 * ((1 + ‖α‖ : ℝ) : ℂ) := by push_cast; ring
      rw [h2eq]
      field_simp [h1pos]
    calc u i - β * (d i * (star d ⬝ᵥ u))
        = u i - (β * (star d ⬝ᵥ u)) * d i := by ring
      _ = u i - 1 * (u i - w' i) := by rw [hβ_du]; rfl
      _ = w' i := by ring
  -- Final unitary `V = (star c) • H`.
  refine ⟨(star c) • H, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.conjTranspose_smul, star_star, hH_herm, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc_unit', one_smul, hH_sq]
  · rw [Matrix.conjTranspose_smul, star_star, hH_herm, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hc_unit, one_smul, hH_sq]
  · rw [Matrix.smul_mulVec, hHu, smul_smul, hc_unit', one_smul]

/-- The bipartite `a × b` coefficient matrix of a pure state `ψ` on `ℂ^{a b}` viewed through
a unitary factorisation (virtual tensor product structure) `V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ`. -/
def bipartiteCoeff (a b : ℕ) (V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ)
    (ψ : Fin (a * b) → ℂ) : Matrix (Fin a) (Fin b) ℂ :=
  Matrix.of fun i j => (V *ᵥ ψ) (finProdFinEquiv (i, j))

/-- For any unitary factorisation `V` and unit vector `ψ`, `bipartiteCoeff a b V ψ` is a
normalized pure state. -/
theorem bipartiteCoeff_isPureState (a b : ℕ)
    {V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ} (hV : IsUnitary V)
    {ψ : Fin (a * b) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsPureState (bipartiteCoeff a b V ψ) := by
  rw [isPureState_iff_dotProduct]
  have hsum : star (flatten (bipartiteCoeff a b V ψ)) ⬝ᵥ flatten (bipartiteCoeff a b V ψ) =
      star (V *ᵥ ψ) ⬝ᵥ (V *ᵥ ψ) := by
    simp only [dotProduct, Pi.star_apply, flatten, bipartiteCoeff, Matrix.of_apply]
    exact Equiv.sum_comp finProdFinEquiv (fun k => star ((V *ᵥ ψ) k) * (V *ᵥ ψ) k)
  rw [hsum, unitary_preserves_dotProduct hV, hψ]

/-- **Part (2a): Every pure state is a product state in some factorisation.**
For any `a ≥ 1`, `b ≥ 1` and any fixed pure state `ψ` on `ℂ^{a b}`, there exists a unitary
factorisation `V` in which `ψ` is a product state (`sharedDim = 1`, `S(ρ_A) = 0`). -/
theorem exists_product_factorisation {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (hV : IsUnitary V),
      let M := bipartiteCoeff a b V ψ
      let hM := bipartiteCoeff_isPureState a b hV hψ
      IsProductState M ∧
      sharedDim M = 1 ∧
      MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = 0 := by
  let M₁ := maxEntangledMat a b 1
  have hM₁ : IsPureState M₁ := maxEntangledMat_isPureState le_rfl ha hb
  let w : Fin (a * b) → ℂ := fun k => flatten M₁ (finProdFinEquiv.symm k)
  have hw : star w ⬝ᵥ w = 1 := by
    have hsum : star w ⬝ᵥ w = star (flatten M₁) ⬝ᵥ flatten M₁ := by
      simp only [dotProduct, Pi.star_apply, w]
      exact Equiv.sum_comp finProdFinEquiv.symm (fun p => star (flatten M₁ p) * flatten M₁ p)
    rw [hsum, ← isPureState_iff_dotProduct]
    exact hM₁
  obtain ⟨V, hV, hVψ⟩ := exists_unitary_mulVec_eq hψ hw
  refine ⟨V, hV, ?_⟩
  dsimp only
  have hMeq : bipartiteCoeff a b V ψ = M₁ := by
    ext i j
    rw [bipartiteCoeff, Matrix.of_apply, hVψ]
    simp only [w, Equiv.symm_apply_apply, flatten]
  have h1 := maxEntangledMat_sharedDim_and_entropy le_rfl ha hb
  have hrank : sharedDim (bipartiteCoeff a b V ψ) = 1 := by rw [hMeq]; exact h1.1
  have hprod : IsProductState (bipartiteCoeff a b V ψ) :=
    (isProductState_iff_sharedDim_eq_one (bipartiteCoeff_isPureState a b hV hψ)).mpr hrank
  have hent : MeasurementAsErasure.vonNeumannEntropy
      (reducedLeft (bipartiteCoeff a b V ψ) (bipartiteCoeff_isPureState a b hV hψ)) = 0 :=
    (vonNeumannEntropy_reducedLeft_eq_zero_iff _ _).mpr hrank
  exact ⟨hprod, hrank, hent⟩

/-- **Part (2b): When `a, b ≥ 2`, the SAME pure state is maximally entangled in another factorisation.**
For any `2 ≤ a`, `2 ≤ b` and any fixed pure state `ψ` on `ℂ^{a b}`, there exists a unitary
factorisation `V` in which `ψ` has maximal Schmidt rank `min a b ≥ 2` (not a product) and maximal
reduced entropy `log (min a b) > 0`. -/
theorem exists_max_entangled_factorisation {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (V : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (hV : IsUnitary V),
      let M := bipartiteCoeff a b V ψ
      let hM := bipartiteCoeff_isPureState a b hV hψ
      sharedDim M = min a b ∧
      2 ≤ sharedDim M ∧
      ¬ IsProductState M ∧
      MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = Real.log ((min a b : ℕ) : ℝ) ∧
      0 < MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) := by
  set r := min a b
  have hr2 : 2 ≤ r := le_min ha hb
  have hr1 : 1 ≤ r := by omega
  have hra : r ≤ a := min_le_left a b
  have hrb : r ≤ b := min_le_right a b
  let Mr := maxEntangledMat a b r
  have hMr : IsPureState Mr := maxEntangledMat_isPureState hr1 hra hrb
  let w : Fin (a * b) → ℂ := fun k => flatten Mr (finProdFinEquiv.symm k)
  have hw : star w ⬝ᵥ w = 1 := by
    have hsum : star w ⬝ᵥ w = star (flatten Mr) ⬝ᵥ flatten Mr := by
      simp only [dotProduct, Pi.star_apply, w]
      exact Equiv.sum_comp finProdFinEquiv.symm (fun p => star (flatten Mr p) * flatten Mr p)
    rw [hsum, ← isPureState_iff_dotProduct]
    exact hMr
  obtain ⟨V, hV, hVψ⟩ := exists_unitary_mulVec_eq hψ hw
  refine ⟨V, hV, ?_⟩
  dsimp only
  have hMeq : bipartiteCoeff a b V ψ = Mr := by
    ext i j
    rw [bipartiteCoeff, Matrix.of_apply, hVψ]
    simp only [w, Equiv.symm_apply_apply, flatten]
  have hsr := maxEntangledMat_sharedDim_and_entropy hr1 hra hrb
  have hrank : sharedDim (bipartiteCoeff a b V ψ) = r := by rw [hMeq]; exact hsr.1
  have hnotprod : ¬ IsProductState (bipartiteCoeff a b V ψ) := by
    rw [isProductState_iff_sharedDim_eq_one (bipartiteCoeff_isPureState a b hV hψ), hrank]
    omega
  have hent : MeasurementAsErasure.vonNeumannEntropy
      (reducedLeft (bipartiteCoeff a b V ψ) (bipartiteCoeff_isPureState a b hV hψ)) =
      Real.log (r : ℝ) := by
    have hdm : reducedLeft (bipartiteCoeff a b V ψ) (bipartiteCoeff_isPureState a b hV hψ) =
        reducedLeft Mr hMr := by
      apply MeasurementAsErasure.DensityMatrix.ext
      simp [hMeq]
    rw [hdm]
    exact hsr.2
  have hlogpos : 0 < Real.log (r : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < r by omega))
  exact ⟨hrank, by omega, hnotprod, hent, by linarith⟩

/-- **Section 2 Summary (`entanglement_is_cut_relative`):**
Fix ONE pure state `ψ` on `ℂ^{a b}` with `a, b ≥ 2`. There exist two unitary factorisations
`V_prod` and `V_max` of `ℂ^{a b} ≃ ℂ^a ⊗ ℂ^b` such that:
- under `V_prod`, `ψ` is a product state (`sharedDim = 1`, `S = 0`);
- under `V_max`, `ψ` is maximally entangled (`sharedDim = min a b ≥ 2`, `S = log (min a b) > 0`).
Whether "the universe is entangled with itself" is a joint property of the state AND the cut
(Zanardi 2001; Zanardi–Lidar–Lloyd 2004). -/
theorem entanglement_is_cut_relative {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (∃ (V_prod : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (hVp : IsUnitary V_prod),
      IsProductState (bipartiteCoeff a b V_prod ψ) ∧
      sharedDim (bipartiteCoeff a b V_prod ψ) = 1 ∧
      MeasurementAsErasure.vonNeumannEntropy
        (reducedLeft (bipartiteCoeff a b V_prod ψ) (bipartiteCoeff_isPureState a b hVp hψ)) = 0) ∧
    (∃ (V_max : Matrix (Fin (a * b)) (Fin (a * b)) ℂ) (hVm : IsUnitary V_max),
      sharedDim (bipartiteCoeff a b V_max ψ) = min a b ∧
      ¬ IsProductState (bipartiteCoeff a b V_max ψ) ∧
      MeasurementAsErasure.vonNeumannEntropy
        (reducedLeft (bipartiteCoeff a b V_max ψ) (bipartiteCoeff_isPureState a b hVm hψ)) =
          Real.log ((min a b : ℕ) : ℝ)) := by
  obtain ⟨Vp, hVp, hp1, hp2, hp3⟩ := exists_product_factorisation (by omega) (by omega) ψ hψ
  obtain ⟨Vm, hVm, hm1, _, hm3, hm4, _⟩ := exists_max_entangled_factorisation ha hb ψ hψ
  exact ⟨⟨Vp, hVp, hp1, hp2, hp3⟩, ⟨Vm, hVm, hm1, hm3, hm4⟩⟩

end CutRelativity

/-! ## Section 3: Fragility = Registration (via `Unification.MeasurementAsErasure`) -/

section RegistrationFragility

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- A bipartite matrix `ρ` on `A × B` is **separable** if it is a finite convex combination
of product density matrices `σA_r ⊗ σB_r`. -/
def IsSeparable (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ)
    (σA : Fin k → MeasurementAsErasure.DensityMatrix A)
    (σB : Fin k → MeasurementAsErasure.DensityMatrix B),
    (∀ r, 0 ≤ p r) ∧
    (∑ r : Fin k, p r = 1) ∧
    ρ = ∑ r : Fin k, ((p r : ℝ) : ℂ) • ((σA r).mat ⊗ₖ (σB r).mat)

/-- A positive semidefinite complex matrix with zero trace is identically zero. -/
theorem posSemidef_eq_zero_of_trace_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  have hsum : ∑ i : ι, hM.isHermitian.eigenvalues i = 0 := by
    have h := hM.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    have hre := congrArg Complex.re h
    simpa [Complex.re_sum] using hre.symm
  have hall : hM.isHermitian.eigenvalues = 0 := by
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hM.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  exact hM.isHermitian.eigenvalues_eq_zero_iff.mp hall

/-- Diagonal `B`-block extracted at basis label `a : A` from a bipartite matrix on `A × B`. -/
def leftBlock (ρ : Matrix (A × B) (A × B) ℂ) (a : A) : Matrix B B ℂ :=
  Matrix.of fun j₁ j₂ => ρ (a, j₁) (a, j₂)

/-- Every diagonal `B`-block of a positive semidefinite bipartite matrix is positive semidefinite. -/
theorem leftBlock_posSemidef {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (a : A) :
    (leftBlock ρ a).PosSemidef := by
  let E : Matrix B (A × B) ℂ := Matrix.of fun j p => if p = (a, j) then (1 : ℂ) else 0
  have heq : leftBlock ρ a = E * ρ * Eᴴ := by
    ext j₁ j₂
    simp only [leftBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, E]
    have hL : ∀ q : A × B,
        (∑ p : A × B, (if p = (a, j₁) then (1 : ℂ) else 0) * ρ p q) = ρ (a, j₁) q := by
      intro q
      rw [Finset.sum_eq_single (a, j₁)]
      · simp
      · intro p _ hp; simp [hp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hL]
    rw [Finset.sum_eq_single (a, j₂)]
    · simp
    · intro q _ hq; simp [hq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  exact hρ.mul_mul_conjTranspose_same E

/-- Trace of the `a`-th diagonal `B`-block equals the block probability `Tr(Π_a ρ)`. -/
theorem leftBlock_trace (ρ : Matrix (A × B) (A × B) ℂ) (a : A) :
    (leftBlock ρ a).trace = (MeasurementAsErasure.blockProj (Prod.fst : A × B → A) a * ρ).trace := by
  rw [MeasurementAsErasure.trace_blockProj_mul]
  simp only [Matrix.trace, Matrix.diag, leftBlock, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

/-- **Pinching factor `A` decomposes `ρ` into a sum of product terms `|a⟩⟨a| ⊗ leftBlock ρ a`.** -/
theorem pinch_fst_eq_sum_kronecker (ρ : Matrix (A × B) (A × B) ℂ) :
    MeasurementAsErasure.pinch (Prod.fst : A × B → A) ρ =
      ∑ a : A, MeasurementAsErasure.basisStateMat a ⊗ₖ leftBlock ρ a := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [MeasurementAsErasure.pinch_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    MeasurementAsErasure.basisStateMat, Matrix.single_apply, leftBlock, Matrix.of_apply]
  by_cases h12 : i₁ = i₂
  · subst h12
    rw [if_pos rfl, Finset.sum_eq_single i₁]
    · simp
    · intro a _ ha; simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem
  · rw [if_neg h12]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hnot : ¬ (a = i₁ ∧ a = i₂) := fun h => h12 (h.1.symm.trans h.2)
    simp [hnot]

private theorem ofReal_nonneg_complex {x : ℝ} (hx : 0 ≤ x) : (0 : ℂ) ≤ (x : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hx, by simp⟩

/-- **Part (3a): Pinching factor `A` destroys all `A:B` entanglement — the post-pinch state is
always separable (a convex combination of product states).** -/
theorem pinch_fst_isSeparable [Nonempty B] (ρ : MeasurementAsErasure.DensityMatrix (A × B)) :
    IsSeparable (MeasurementAsErasure.pinch (Prod.fst : A × B → A) ρ.mat) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let pDist := MeasurementAsErasure.blockDist (Prod.fst : A × B → A) ρ
  let σB_of_a : A → MeasurementAsErasure.DensityMatrix B := fun a =>
    if hpos : 0 < pDist.prob a then
      { mat := ((pDist.prob a : ℂ)⁻¹) • leftBlock ρ.mat a
        posSemidef := by
          have hnn : (0 : ℂ) ≤ ((pDist.prob a : ℂ)⁻¹) := by
            rw [← Complex.ofReal_inv]
            exact ofReal_nonneg_complex (inv_nonneg.mpr hpos.le)
          exact (leftBlock_posSemidef ρ.posSemidef a).smul hnn
        trace_eq_one := by
          rw [Matrix.trace_smul, smul_eq_mul, leftBlock_trace,
            ← MeasurementAsErasure.blockDist_prob_ofReal (Prod.fst : A × B → A) ρ a]
          change ((pDist.prob a : ℂ)⁻¹) * (pDist.prob a : ℂ) = 1
          exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne') }
    else MeasurementAsErasure.basisState b₀
  refine ⟨Fintype.card A, fun r => pDist.prob (e r),
    fun r => MeasurementAsErasure.basisState (e r), fun r => σB_of_a (e r), ?_, ?_, ?_⟩
  · intro r; exact pDist.nonneg (e r)
  · rw [Equiv.sum_comp e pDist.prob]; exact pDist.sum_eq_one
  · rw [pinch_fst_eq_sum_kronecker]
    rw [Equiv.sum_comp e
      (fun a => ((pDist.prob a : ℝ) : ℂ) •
        ((MeasurementAsErasure.basisState a).mat ⊗ₖ (σB_of_a a).mat))]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hpos : 0 < pDist.prob a
    · simp only [σB_of_a, hpos, ↓reduceDIte, MeasurementAsErasure.basisState]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      have hne : ((pDist.prob a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp [hne]
    · have hp0 : pDist.prob a = 0 := le_antisymm (not_lt.mp hpos) (pDist.nonneg a)
      have htr0 : (leftBlock ρ.mat a).trace = 0 := by
        rw [leftBlock_trace, ← MeasurementAsErasure.blockDist_prob_ofReal (Prod.fst : A × B → A) ρ a,
          hp0, Complex.ofReal_zero]
      have hB0 : leftBlock ρ.mat a = 0 :=
        posSemidef_eq_zero_of_trace_eq_zero (leftBlock_posSemidef ρ.posSemidef a) htr0
      simp [hp0, hB0]

/-- **Structural lemma:** Any pure state with Schmidt rank `≥ 2` has nonzero entries in at least
two distinct rows (`A`-labels). -/
theorem exists_two_nonzero_rows_of_two_le_sharedDim {M : Matrix A B ℂ} (h2 : 2 ≤ sharedDim M) :
    ∃ (a₁ a₂ : A) (j₁ j₂ : B), a₁ ≠ a₂ ∧ M a₁ j₁ ≠ 0 ∧ M a₂ j₂ ≠ 0 := by
  by_contra h
  push Not at h
  -- Either all entries are 0, or all nonzero entries lie in a single row `a₀` ⇒ rank ≤ 1.
  by_cases hall0 : ∀ a j, M a j = 0
  · have hM0 : M = 0 := by ext a j; exact hall0 a j
    have : sharedDim M = 0 := by simp [sharedDim, hM0]
    omega
  · push Not at hall0
    obtain ⟨a₀, j₀, hnz₀⟩ := hall0
    have hM_eq : M = Matrix.vecMulVec (Pi.single a₀ (1 : ℂ)) (fun j => M a₀ j) := by
      ext a j
      simp only [Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases ha : a = a₀
      · subst ha; simp
      · simp only [ha, ↓reduceIte, zero_mul]
        exact h a₀ a j₀ j (Ne.symm ha) hnz₀
    have hle1 : sharedDim M ≤ 1 := by
      rw [sharedDim, hM_eq]
      exact Matrix.rank_vecMulVec_le _ _
    omega

/-- **Part (3b): Complete registration–fragility–Landauer theorem.**
For a pure bipartite state `M` on `ℂ^A ⊗ ℂ^B` (`ρ = pureDensity M hM`, `[Nonempty B]`),
registering factor `A` in its basis (`blk = Prod.fst`) and copying the outcome into a third
register `E = A` (`measurementDilation Prod.fst a₀`):
1. Tracing out `E` gives exact pinching `pinch Prod.fst ρ.mat`, which is **separable**
   (all `A:B` entanglement destroyed);
2. Destroyed coherence equals the exact relative-entropy erasure content
   `S(P_A(ρ)) - S(ρ) = D(ρ ‖ P_A(ρ)) ≥ 0`;
3. Recording the `A`-basis outcome in a full register (no native blank) costs at least
   `k_B T ln 2 · H₂(p_A)` on average (`MeasurementAsErasure.blockRecord_average_heat_ge`);
4. Whenever `M` is entangled (`2 ≤ sharedDim M`), **strictly positive** coherence is destroyed
   (`0 < D(ρ ‖ P_A(ρ))`) AND every clean overwrite or reset on a full register `E` dissipates
   **strictly positive** Landauer heat (`0 < heat`). -/
theorem registration_destroys_entanglement_and_pays_landauer [Nonempty B]
    {Src : Type*} [Fintype Src]
    (M : Matrix A B ℂ) (hM : IsPureState M) (a₀ : A)
    (bath : Landauer.ThermalBath) (pSrc : Landauer.ProbDist Src) (read : Src → A) :
    let ρ := pureDensity M hM
    let blk : A × B → A := Prod.fst
    let ρ_pinched := MeasurementAsErasure.pinchDensity blk ρ
    let p := MeasurementAsErasure.blockDist blk ρ
    MeasurementAsErasure.partialTraceRight
      (MeasurementAsErasure.measurementDilation blk a₀ ρ.mat) = ρ_pinched.mat ∧
    IsSeparable ρ_pinched.mat ∧
    MeasurementAsErasure.vonNeumannEntropy ρ_pinched -
      MeasurementAsErasure.vonNeumannEntropy ρ =
        MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
    0 ≤ MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × A) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * MeasurementAsErasure.shannonEntropyBits p ≤ w.heat) ∧
    (2 ≤ sharedDim M →
      0 < MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
      0 < MeasurementAsErasure.shannonEntropyBits p ∧
      ∀ w : Landauer.ThermodynamicProcess (Ω := Src × A) bath,
        w.initial = pSrc.prod p →
        w.final = FeedbackBound.codeReadoutJoint pSrc read →
        0 < w.heat) := by
  dsimp only
  set ρ := pureDensity M hM
  set blk : A × B → A := Prod.fst
  set ρ_pinched := MeasurementAsErasure.pinchDensity blk ρ
  have hgap := MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt blk ρ
  have hge := MeasurementAsErasure.vonNeumann_pinch_ge blk ρ
  have havg := (MeasurementAsErasure.blockRecord_average_heat_ge bath blk ρ pSrc read).1
  refine ⟨MeasurementAsErasure.partialTraceRight_measurementDilation blk a₀ ρ.mat,
    pinch_fst_isSeparable ρ, hgap, by linarith, havg, fun h2 => ?_⟩
  obtain ⟨a₁, a₂, j₁, j₂, hne, h1, h2'⟩ := exists_two_nonzero_rows_of_two_le_sharedDim h2
  have hoff : ρ.mat (a₁, j₁) (a₂, j₂) ≠ 0 := by
    simp only [ρ, pureDensity, pureDensityMat_apply]
    exact mul_ne_zero h1 (star_ne_zero.mpr h2')
  have hSlt : MeasurementAsErasure.vonNeumannEntropy ρ <
      MeasurementAsErasure.vonNeumannEntropy ρ_pinched :=
    (MeasurementAsErasure.vonNeumann_pinch_gt_iff blk ρ).mpr
      ⟨(a₁, j₁), (a₂, j₂), hne, hoff⟩
  have hprob_pos : ∀ a j, M a j ≠ 0 → 0 < (MeasurementAsErasure.blockDist blk ρ).prob a := by
    intro a j hnz
    simp only [MeasurementAsErasure.blockDist_prob, MeasurementAsErasure.trace_blockProj_mul,
      ρ, pureDensity, pureDensityMat_apply, blk, Fintype.sum_prod_type, Complex.re_sum]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      have hterm : ∀ k : B, (M a k * star (M a k)).re = ‖M a k‖ ^ 2 := fun k => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      have hposj : 0 < ‖M a j‖ ^ 2 := by positivity
      have hle : ‖M a j‖ ^ 2 ≤ ∑ k : B, ‖M a k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : B => ‖M a k‖ ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ j)
      linarith
    · intro i _ hi
      exact Finset.sum_eq_zero fun k _ => by simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  have hstrict := MeasurementAsErasure.blockRecord_strictly_positive_heat_of_two_blocks
    bath blk ρ hne (hprob_pos a₁ j₁ h1) (hprob_pos a₂ j₂ h2') pSrc read
  exact ⟨by linarith, hstrict.1, hstrict.2.1⟩

end RegistrationFragility

/-! ## Section 4: Robust vs. Fragile (Local Unitary Invariance vs. One Pinch Suffices) -/

section RobustVsFragile

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Local unitary action `(U_A ⊗ U_B) |ψ⟩` acts on the coefficient matrix by `M ↦ U_A * M * U_Bᵀ`. -/
theorem unflatten_kronecker_mulVec (U_A : Matrix A A ℂ) (U_B : Matrix B B ℂ) (M : Matrix A B ℂ) :
    unflatten ((U_A ⊗ₖ U_B) *ᵥ flatten M) = U_A * M * U_Bᵀ := by
  ext i j
  simp only [unflatten, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    flatten, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Every unitary matrix has a unit determinant. -/
theorem isUnit_det_of_isUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) : IsUnit U.det := by
  have h1 : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU.1, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)

/-- Local unitary evolution preserves pure-state normalization. -/
theorem localUnitary_isPureState {U_A : Matrix A A ℂ} {U_B : Matrix B B ℂ}
    (hA : IsUnitary U_A) (hB : IsUnitary U_B) {M : Matrix A B ℂ} (hM : IsPureState M) :
    IsPureState (U_A * M * U_Bᵀ) := by
  have hBconj : U_Bᵀ * (U_Bᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hB.2
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    have heq : (U_Bᴴ)ᵀ = (U_Bᵀ)ᴴ := by ext i j; simp
    rw [heq] at h
    exact h
  unfold IsPureState
  calc (U_A * M * U_Bᵀ * (U_A * M * U_Bᵀ)ᴴ).trace
      = (U_A * M * (U_Bᵀ * (U_Bᵀ)ᴴ) * Mᴴ * U_Aᴴ).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (U_A * (M * Mᴴ) * U_Aᴴ).trace := by
          rw [hBconj, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U_Aᴴ * (U_A * (M * Mᴴ))).trace := Matrix.trace_mul_comm _ U_Aᴴ
    _ = ((U_Aᴴ * U_A) * (M * Mᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (M * Mᴴ).trace := by rw [hA.2, Matrix.one_mul]
    _ = 1 := hM

/-- **Part (4a): Local unitary invariance of Schmidt rank and reduced von Neumann entropy.**
A subthreshold sector evolving reversibly under `U_A ⊗ U_B` (no pinch) keeps its exact
`sharedDim` and its exact reduced von Neumann entropy. -/
theorem localUnitary_sharedDim_and_entropy_invariant
    {U_A : Matrix A A ℂ} {U_B : Matrix B B ℂ}
    (hA : IsUnitary U_A) (hB : IsUnitary U_B) (M : Matrix A B ℂ) (hM : IsPureState M) :
    let M' := U_A * M * U_Bᵀ
    let hM' := localUnitary_isPureState hA hB hM
    sharedDim M' = sharedDim M ∧
    MeasurementAsErasure.vonNeumannEntropy (reducedLeft M' hM') =
      MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) := by
  dsimp only
  have hdetA : IsUnit U_A.det := isUnit_det_of_isUnitary hA
  have hdetBT : IsUnit (U_Bᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_det_of_isUnitary hB
  have hrank : sharedDim (U_A * M * U_Bᵀ) = sharedDim M := by
    unfold sharedDim
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U_Bᵀ (U_A * M) hdetBT,
      Matrix.rank_mul_eq_right_of_isUnit_det U_A M hdetA]
  have hBconj : U_Bᵀ * (U_Bᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hB.2
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    have heq : (U_Bᴴ)ᵀ = (U_Bᵀ)ᴴ := by ext i j; simp
    rw [heq] at h
    exact h
  have hred_eq : reducedLeft (U_A * M * U_Bᵀ) (localUnitary_isPureState hA hB hM) =
      MeasurementAsErasure.unitaryConjDensity hA.2 (reducedLeft M hM) := by
    apply MeasurementAsErasure.DensityMatrix.ext
    change U_A * M * U_Bᵀ * (U_A * M * U_Bᵀ)ᴴ = U_A * (M * Mᴴ) * U_Aᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_Bᵀ, hBconj, Matrix.one_mul]
  have hent : MeasurementAsErasure.vonNeumannEntropy
      (reducedLeft (U_A * M * U_Bᵀ) (localUnitary_isPureState hA hB hM)) =
      MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) := by
    rw [hred_eq]
    exact MeasurementAsErasure.vonNeumann_unitaryConj hA.2 (reducedLeft M hM)
  exact ⟨hrank, hent⟩

/-- Iterated local unitary evolution `(M ↦ U_A * M * U_Bᵀ)^[t]` preserves Schmidt rank for all `t : ℕ`. -/
theorem localUnitary_iter_sharedDim_invariant
    {U_A : Matrix A A ℂ} {U_B : Matrix B B ℂ}
    (hA : IsUnitary U_A) (hB : IsUnitary U_B) (M : Matrix A B ℂ) (t : ℕ) :
    sharedDim ((fun X => U_A * X * U_Bᵀ)^[t] M) = sharedDim M := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hdetA : IsUnit U_A.det := isUnit_det_of_isUnitary hA
    have hdetBT : IsUnit (U_Bᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_det_of_isUnitary hB
    unfold sharedDim at ih ⊢
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U_Bᵀ _ hdetBT,
      Matrix.rank_mul_eq_right_of_isUnit_det U_A _ hdetA, ih]

/-- **Part (4b): One pinch suffices.**
Repeated registration `(pinch Prod.fst)^[k]` stabilizes after a single registration (`k = 1`):
for every `k ≥ 1`, `(pinch Prod.fst)^[k] ρ = pinch Prod.fst ρ`, which is already separable, and
further registrations destroy zero additional coherence.

**CONJECTURE (physical interpretation, not proved as a theorem):** Gravity-mediated entanglement
is robust because gravitational coupling is so weak that it almost never crosses the registration
threshold (remaining in the unitary / subthreshold regime of Part 4a), whereas electromagnetic
and collisional couplings trigger registrations at high rate `r` and destroy entanglement at the
very first pinch (Part 4b). -/
theorem one_pinch_suffices [Nonempty B]
    (ρ : MeasurementAsErasure.DensityMatrix (A × B)) {k : ℕ} (hk : 1 ≤ k) :
    (MeasurementAsErasure.pinch (Prod.fst : A × B → A))^[k] ρ.mat =
      MeasurementAsErasure.pinch (Prod.fst : A × B → A) ρ.mat ∧
    IsSeparable ((MeasurementAsErasure.pinch (Prod.fst : A × B → A))^[k] ρ.mat) ∧
    MeasurementAsErasure.vonNeumannEntropy
      (MeasurementAsErasure.pinchDensity (Prod.fst : A × B → A)
        (MeasurementAsErasure.pinchDensity (Prod.fst : A × B → A) ρ)) =
      MeasurementAsErasure.vonNeumannEntropy
        (MeasurementAsErasure.pinchDensity (Prod.fst : A × B → A) ρ) := by
  have hiter : ∀ n : ℕ, (MeasurementAsErasure.pinch (Prod.fst : A × B → A))^[n + 1] ρ.mat =
      MeasurementAsErasure.pinch (Prod.fst : A × B → A) ρ.mat := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, MeasurementAsErasure.pinch_idempotent]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have heq := hiter n
  have hdm : MeasurementAsErasure.pinchDensity (Prod.fst : A × B → A)
      (MeasurementAsErasure.pinchDensity (Prod.fst : A × B → A) ρ) =
      MeasurementAsErasure.pinchDensity (Prod.fst : A × B → A) ρ := by
    apply MeasurementAsErasure.DensityMatrix.ext
    exact MeasurementAsErasure.pinch_idempotent _ _
  exact ⟨heq, heq ▸ pinch_fst_isSeparable ρ, by rw [hdm]⟩

end RobustVsFragile

/-! ## Section 5: Countermodels (Product States and `a = 1`) -/

section Countermodels

/-- **Countermodel 1 (rank-1 product state):**
For unit vectors `u : A → ℂ`, `v : B → ℂ`, `M = vecMulVec u v` is a pure product state with
minimal shared dimension `1`, zero reduced von Neumann entropy on both factors, and is already
separable without any pinch. -/
theorem countermodel_product_state {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (u : A → ℂ) (v : B → ℂ) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) :
    let M := Matrix.vecMulVec u v
    ∃ hM : IsPureState M,
      IsProductState M ∧
      sharedDim M = 1 ∧
      MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = 0 ∧
      MeasurementAsErasure.vonNeumannEntropy (reducedRight M hM) = 0 ∧
      IsSeparable (pureDensityMat M) := by
  dsimp only
  set M := Matrix.vecMulVec u v
  have hM : IsPureState M := by
    rw [isPureState_iff_dotProduct]
    have hsum : star (flatten M) ⬝ᵥ flatten M = (star u ⬝ᵥ u) * (star v ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, flatten, M, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hu, hv, mul_one]
  have hprod : IsProductState M := ⟨u, v, rfl⟩
  have hrank : sharedDim M = 1 := (isProductState_iff_sharedDim_eq_one hM).mp hprod
  have hentL : MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = 0 :=
    (vonNeumannEntropy_reducedLeft_eq_zero_iff M hM).mpr hrank
  have hentR : MeasurementAsErasure.vonNeumannEntropy (reducedRight M hM) = 0 := by
    have hle := vonNeumannEntropy_reducedRight_le_log_sharedDim M hM
    rw [hrank, Nat.cast_one, Real.log_one] at hle
    exact le_antisymm hle (vonNeumannEntropy_nonneg (reducedRight M hM))
  have hsep : IsSeparable (pureDensityMat M) := by
    let ρA : MeasurementAsErasure.DensityMatrix A :=
      { mat := Matrix.vecMulVec u (star u)
        posSemidef := by
          let cA : Matrix A Unit ℂ := Matrix.of fun i _ => u i
          have heq : Matrix.vecMulVec u (star u) = cA * (1 : Matrix Unit Unit ℂ) * cAᴴ := by
            ext i j; simp [Matrix.vecMulVec_apply, cA, Matrix.mul_apply]
          rw [heq]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same cA
        trace_eq_one := by
          have : (Matrix.vecMulVec u (star u)).trace = star u ⬝ᵥ u := by
            simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [this, hu] }
    let ρB : MeasurementAsErasure.DensityMatrix B :=
      { mat := Matrix.vecMulVec v (star v)
        posSemidef := by
          let cB : Matrix B Unit ℂ := Matrix.of fun j _ => v j
          have heq : Matrix.vecMulVec v (star v) = cB * (1 : Matrix Unit Unit ℂ) * cBᴴ := by
            ext i j; simp [Matrix.vecMulVec_apply, cB, Matrix.mul_apply]
          rw [heq]; exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same cB
        trace_eq_one := by
          have : (Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
            simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [this, hv] }
    refine ⟨1, fun _ => 1, fun _ => ρA, fun _ => ρB, fun _ => zero_le_one, by simp, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
      one_smul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [pureDensityMat_apply, M, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
      ρA, ρB, Pi.star_apply, star_mul']
    ring
  exact ⟨hM, hprod, hrank, hentL, hentR, hsep⟩

/-- **Countermodel 2 (`a = 1`: trivial factorisation, no entanglement possible):**
When `a = 1`, EVERY pure state `M : Matrix (Fin 1) (Fin b) ℂ` — and EVERY unitary factorisation
`V` of any pure state `ψ` on `ℂ^{1 * b}` — has `sharedDim = 1`, is a product state, has zero
reduced entropy, and is separable. -/
theorem countermodel_trivial_factor_a_eq_one {b : ℕ} (hb : 1 ≤ b)
    (M : Matrix (Fin 1) (Fin b) ℂ) (hM : IsPureState M)
    (ψ : Fin (1 * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (V : Matrix (Fin (1 * b)) (Fin (1 * b)) ℂ) (hV : IsUnitary V) :
    sharedDim M = 1 ∧
    IsProductState M ∧
    MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = 0 ∧
    IsSeparable (pureDensityMat M) ∧
    sharedDim (bipartiteCoeff 1 b V ψ) = 1 ∧
    IsProductState (bipartiteCoeff 1 b V ψ) := by
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hrank : sharedDim M = 1 :=
    le_antisymm ((sharedDim_le_min M).trans (by simp)) (one_le_sharedDim hM)
  have hprod : IsProductState M := (isProductState_iff_sharedDim_eq_one hM).mpr hrank
  have hent : MeasurementAsErasure.vonNeumannEntropy (reducedLeft M hM) = 0 :=
    (vonNeumannEntropy_reducedLeft_eq_zero_iff M hM).mpr hrank
  have hsep : IsSeparable (pureDensityMat M) := by
    have hpinch_eq : MeasurementAsErasure.pinch (Prod.fst : Fin 1 × Fin b → Fin 1) (pureDensityMat M) =
        pureDensityMat M := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      rw [MeasurementAsErasure.pinch_apply, Subsingleton.elim i₁ i₂, if_pos rfl]
    rw [← hpinch_eq]
    exact pinch_fst_isSeparable (pureDensity M hM)
  have hMV := bipartiteCoeff_isPureState 1 b hV hψ
  have hrankV : sharedDim (bipartiteCoeff 1 b V ψ) = 1 :=
    le_antisymm ((sharedDim_le_min _).trans (by simp)) (one_le_sharedDim hMV)
  have hprodV : IsProductState (bipartiteCoeff 1 b V ψ) :=
    (isProductState_iff_sharedDim_eq_one hMV).mpr hrankV
  exact ⟨hrank, hprod, hent, hsep, hrankV, hprodV⟩

end Countermodels

/-! ## Section 6: Goldilocks Coupling — "Entanglement Is Like a Bubble" -/

section GoldilocksTwoQubit

/-! ### Part 6a: Exact Two-Qubit Ising Coupling + Local Dephasing Model -/

/-- Pure-state two-qubit concurrence `C(M) = 2 |M₀₁ M₁₀ - M₀₀ M₁₁| = 2 |det M|`. -/
def twoQubitPureConcurrence (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  2 * ‖M 0 1 * M 1 0 - M 0 0 * M 1 1‖

/-- `twoQubitPureConcurrence M = 2 ‖M.det‖`. -/
theorem twoQubitPureConcurrence_eq_two_norm_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitPureConcurrence M = 2 * ‖M.det‖ := by
  unfold twoQubitPureConcurrence
  rw [Matrix.det_fin_two]
  congr 1
  rw [← norm_neg]
  congr 1
  ring

/-- Local unitary invariance of two-qubit pure-state concurrence. -/
theorem twoQubitPureConcurrence_localUnitary_invariant
    {U_A U_B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnitary U_A) (hB : IsUnitary U_B)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitPureConcurrence (U_A * M * U_Bᵀ) = twoQubitPureConcurrence M := by
  have hnorm_det : ∀ {U : Matrix (Fin 2) (Fin 2) ℂ}, IsUnitary U → ‖U.det‖ = 1 := fun {U} hU => by
    have h1 : U.det * star U.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hU.1, Matrix.det_one]
    have hsq : ‖U.det‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h1
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg U.det]
  rw [twoQubitPureConcurrence_eq_two_norm_det, twoQubitPureConcurrence_eq_two_norm_det,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, norm_mul, norm_mul,
    hnorm_det hA, hnorm_det hB, one_mul, mul_one]

/-- Pure-state two-qubit concurrence vanishes iff the state is a product state (`sharedDim = 1`). -/
theorem twoQubitPureConcurrence_eq_zero_iff {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsPureState M) :
    twoQubitPureConcurrence M = 0 ↔ IsProductState M := by
  rw [twoQubitPureConcurrence_eq_two_norm_det, isProductState_iff_sharedDim_eq_one hM]
  constructor
  · intro h0
    have hdet0 : M.det = 0 := norm_eq_zero.mp (by linarith)
    have hne2 : sharedDim M ≠ 2 := by
      intro h2
      have hsurj : LinearMap.range M.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [sharedDim, Matrix.rank] using h2)
      have hinj : Function.Injective M.mulVecLin :=
        LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hsurj)
      have hker : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      have hdet_ne : M.det ≠ 0 := by
        intro hd
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
        have hmem : v ∈ LinearMap.ker M.mulVecLin := hv0
        rw [hker, Submodule.mem_bot] at hmem
        exact hv_ne hmem
      exact hdet_ne hdet0
    have hle := sharedDim_le_min M
    have hge := one_le_sharedDim hM
    simp only [Fintype.card_fin, min_self] at hle
    omega
  · intro hr1
    have hdet0 : M.det = 0 := by
      by_contra hne
      have h2 : M.rank = 2 := by
        simpa using Matrix.rank_of_det_ne_zero hne
      unfold sharedDim at hr1
      omega
    simp [hdet0]

/-- Maximally entangled two-qubit Bell state has concurrence `1`. -/
theorem twoQubitPureConcurrence_bell :
    twoQubitPureConcurrence (maxEntangledMat 2 2 2) = 1 := by
  rw [twoQubitPureConcurrence_eq_two_norm_det, Matrix.det_fin_two]
  have h00 : maxEntangledMat 2 2 2 0 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [maxEntangledMat]
  have h11 : maxEntangledMat 2 2 2 1 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [maxEntangledMat]
  have h01 : maxEntangledMat 2 2 2 0 1 = 0 := by simp [maxEntangledMat]
  have h10 : maxEntangledMat 2 2 2 1 0 = 0 := by simp [maxEntangledMat]
  rw [h00, h11, h01, h10, mul_zero, sub_zero, ← Complex.ofReal_mul, one_div_mul_one_div,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  norm_num

/-- Two-qubit state obtained by applying the Ising unitary `U(g, t) = exp(-i g t Z ⊗ Z)` to
`|+⟩|+⟩`: `ψ(a, b) = (1/2) exp(-i g t s(a, b))` where `s(a, b) = +1` if `a = b`, `-1` if `a ≠ b`. -/
def isingCoeff (g t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b =>
    ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((g * t * if a = b then (1 : ℝ) else -1 : ℝ) : ℂ))

/-- `isingCoeff g t` is a normalized pure state for all `g, t : ℝ`. -/
theorem isingCoeff_isPureState (g t : ℝ) : IsPureState (isingCoeff g t) := by
  rw [isPureState_iff_sum_norm_sq]
  have hnorm : ∀ a b : Fin 2, ‖isingCoeff g t a b‖ ^ 2 = (1 / 4 : ℝ) := by
    intro a b
    simp only [isingCoeff, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-Complex.I * ((g * t * if a = b then (1 : ℝ) else -1 : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((g * t * if a = b then (1 : ℝ) else -1 : ℝ) : ℂ) =
          ((-(g * t * if a = b then (1 : ℝ) else -1) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one, abs_of_nonneg (by norm_num)]
    norm_num
  simp [hnorm]
  norm_num

/-- **Exact pure-state concurrence of the Ising-evolved state `exp(-i g t Z ⊗ Z) |+⟩|+⟩`:**
`C(isingCoeff g t) = |sin(2 g t)|`. -/
theorem twoQubitPureConcurrence_isingCoeff (g t : ℝ) :
    twoQubitPureConcurrence (isingCoeff g t) = |Real.sin (2 * g * t)| := by
  unfold twoQubitPureConcurrence isingCoeff
  simp only [Matrix.of_apply, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, mul_neg, mul_one]
  have h1 : Complex.exp (-Complex.I * (-(g * t) : ℝ)) * Complex.exp (-Complex.I * (-(g * t) : ℝ)) =
      Complex.exp (((2 * g * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ)) =
      Complex.exp (-(((2 * g * t : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hdiff :
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (-(g * t) : ℝ)) *
        (((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (-(g * t) : ℝ))) -
      ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ))) =
      ((1 / 2 : ℝ) : ℂ) * Complex.I * ((Real.sin (2 * g * t) : ℝ) : ℂ) := by
    have hsub : Complex.exp (((2 * g * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((2 * g * t : ℝ) : ℂ) * Complex.I)) =
        2 * Complex.I * ((Real.sin (2 * g * t) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((2 * g * t : ℝ) : ℂ) * Complex.I) =
          ((-(2 * g * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    calc ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (-(g * t) : ℝ)) *
            (((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (-(g * t) : ℝ))) -
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ)) *
            (((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ)))
        = ((1 / 4 : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (-(g * t) : ℝ)) * Complex.exp (-Complex.I * (-(g * t) : ℝ)) -
             Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((g * t : ℝ) : ℂ))) := by
            push_cast; ring
      _ = ((1 / 4 : ℝ) : ℂ) * (2 * Complex.I * ((Real.sin (2 * g * t) : ℝ) : ℂ)) := by
            rw [h1, h2, hsub]
      _ = ((1 / 2 : ℝ) : ℂ) * Complex.I * ((Real.sin (2 * g * t) : ℝ) : ℂ) := by
            push_cast; ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

/-- Pauli `Z` matrix on `ℂ²`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 : ℂ) else -1

/-- Single-qubit `Z`-dephasing channel on qubit `A` with visibility `η ∈ [0, 1]`. -/
def dephaseA (η : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 + η) / 2 : ℝ) : ℂ) • ρ +
    (((1 - η) / 2 : ℝ) : ℂ) • ((pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
      (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ)

/-- Single-qubit `Z`-dephasing channel on qubit `B` with visibility `η ∈ [0, 1]`. -/
def dephaseB (η : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 + η) / 2 : ℝ) : ℂ) • ρ +
    (((1 - η) / 2 : ℝ) : ℂ) • (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * ρ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)ᴴ)

/-- Exact two-qubit density matrix under Ising coupling `g` and coupling-driven local `Z`-dephasing
at rate `γ(g) = κ g^2` for time `t` (`η = exp(-κ g^2 t)`). -/
def isingDephasedMat (g t κ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  dephaseB (Real.exp (-κ * g ^ 2 * t))
    (dephaseA (Real.exp (-κ * g ^ 2 * t)) (pureDensityMat (isingCoeff g t)))

/-- `dephaseA` preserves positive semidefiniteness and trace whenever `|η| ≤ 1`. -/
theorem dephaseA_posSemidef_and_trace {η : ℝ} (hη1 : -1 ≤ η) (hη2 : η ≤ 1)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (dephaseA η ρ).PosSemidef ∧ (dephaseA η ρ).trace = ρ.trace := by
  have h1 : (0 : ℂ) ≤ (((1 + η) / 2 : ℝ) : ℂ) := ofReal_nonneg_complex (by linarith)
  have h2 : (0 : ℂ) ≤ (((1 - η) / 2 : ℝ) : ℂ) := ofReal_nonneg_complex (by linarith)
  have hZ : (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      pauliZ, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.sum_univ_two]
  refine ⟨(hρ.smul h1).add ((hρ.mul_mul_conjTranspose_same _).smul h2), ?_⟩
  simp only [dephaseA, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have htr : ((pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
      (pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ).trace = ρ.trace :=
    MeasurementAsErasure.unitaryConj_trace hZ ρ
  rw [htr]
  push_cast; ring

/-- `dephaseB` preserves positive semidefiniteness and trace whenever `|η| ≤ 1`. -/
theorem dephaseB_posSemidef_and_trace {η : ℝ} (hη1 : -1 ≤ η) (hη2 : η ≤ 1)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (dephaseB η ρ).PosSemidef ∧ (dephaseB η ρ).trace = ρ.trace := by
  have h1 : (0 : ℂ) ≤ (((1 + η) / 2 : ℝ) : ℂ) := ofReal_nonneg_complex (by linarith)
  have h2 : (0 : ℂ) ≤ (((1 - η) / 2 : ℝ) : ℂ) := ofReal_nonneg_complex (by linarith)
  have hZ : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)ᴴ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) = 1 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      pauliZ, Matrix.diagonal_apply, Matrix.one_apply, Fintype.sum_prod_type]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.sum_univ_two]
  refine ⟨(hρ.smul h1).add ((hρ.mul_mul_conjTranspose_same _).smul h2), ?_⟩
  simp only [dephaseB, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have htr : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * ρ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ)ᴴ).trace = ρ.trace :=
    MeasurementAsErasure.unitaryConj_trace hZ ρ
  rw [htr]
  push_cast; ring

/-- Exact dephased Ising two-qubit state as a `DensityMatrix (Fin 2 × Fin 2)` for `t ≥ 0, κ ≥ 0`. -/
def isingDephasedDensity (g t κ : ℝ) (ht : 0 ≤ t) (hκ : 0 ≤ κ) :
    MeasurementAsErasure.DensityMatrix (Fin 2 × Fin 2) where
  mat := isingDephasedMat g t κ
  posSemidef := by
    have hη_pos : 0 < Real.exp (-κ * g ^ 2 * t) := Real.exp_pos _
    have hη_le1 : Real.exp (-κ * g ^ 2 * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ κ * g ^ 2 * t := by positivity
      linarith
    have hA := dephaseA_posSemidef_and_trace (by linarith) hη_le1
      (pureDensityMat_posSemidef (isingCoeff g t))
    exact (dephaseB_posSemidef_and_trace (by linarith) hη_le1 hA.1).1
  trace_eq_one := by
    have hη_pos : 0 < Real.exp (-κ * g ^ 2 * t) := Real.exp_pos _
    have hη_le1 : Real.exp (-κ * g ^ 2 * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hnn : 0 ≤ κ * g ^ 2 * t := by positivity
      linarith
    have hA := dephaseA_posSemidef_and_trace (by linarith) hη_le1
      (pureDensityMat_posSemidef (isingCoeff g t))
    have hB := dephaseB_posSemidef_and_trace (by linarith) hη_le1 hA.1
    rw [isingDephasedMat, hB.2, hA.2, pureDensityMat_trace, isingCoeff_isPureState]

/-- Entrywise damping law for `isingDephasedMat`: each coherence `(a₁, b₁), (a₂, b₂)` is damped by
`η^(δ(a₁ ≠ a₂) + δ(b₁ ≠ b₂))` where `η = exp(-κ g^2 t)`. -/
theorem isingDephasedMat_apply (g t κ : ℝ) (a₁ b₁ a₂ b₂ : Fin 2) :
    let η := Real.exp (-κ * g ^ 2 * t)
    isingDephasedMat g t κ (a₁, b₁) (a₂, b₂) =
      (if a₁ = a₂ then (1 : ℂ) else (η : ℂ)) *
      (if b₁ = b₂ then (1 : ℂ) else (η : ℂ)) *
      pureDensityMat (isingCoeff g t) (a₁, b₁) (a₂, b₂) := by
  dsimp only
  unfold isingDephasedMat dephaseB dephaseA
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, pauliZ, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Fin.sum_univ_two] <;> ring

/-- **Damped concurrence envelope (exact Wootters top-eigenvalue splitting `λ₁ - λ₂`):**
`C_env(t, κ, g) = |sin(2 g t)| * exp(-κ g^2 t)`. -/
def bubbleConcurrenceEnv (t κ g : ℝ) : ℝ :=
  |Real.sin (2 * g * t)| * Real.exp (-κ * g ^ 2 * t)

/-- **Exact mixed-state Wootters concurrence of `isingDephasedDensity g t κ`:**
`C_exact(t, κ, g) = max 0 (exp(-κ g^2 t) * |sin(2 g t)| - (1 - exp(-2 κ g^2 t)) / 2)`.
At `η = exp(-κ g^2 t)`, the four Wootters square-root eigenvalues of `ρ (Y ⊗ Y) ρ* (Y ⊗ Y)`
satisfy `λ₁ - λ₂ = η |sin(2 g t)|` and `λ₃ = λ₄ = (1 - η^2) / 4`, so
`max(0, λ₁ - λ₂ - λ₃ - λ₄) = bubbleConcurrenceExact t κ g`. -/
def bubbleConcurrenceExact (t κ g : ℝ) : ℝ :=
  max 0 (Real.exp (-κ * g ^ 2 * t) * |Real.sin (2 * g * t)| -
    (1 - Real.exp (-2 * κ * g ^ 2 * t)) / 2)

/-- **Exact Wootters algebraic eigenvalue identity for the dephased Ising two-qubit state:**
For `η = exp(-κ g^2 t) ∈ (0, 1]` and `φ = 2 g t`, let the Bell-subspace `2×2` block `A` of
`isingDephasedMat` have trace `(1 + η^2)/2` and determinant `((1 - η^2)/4)^2`; its spin-flipped
product `A * Ã` has trace `((1 + η^2)^2 - 4 η^2 cos(2 φ)) / 8` and determinant `((1 - η^2)/4)^4`,
yielding exact nonnegative roots `r₁ ≥ r₂ ≥ 0` and `r₃ = r₄ = (1 - η^2)/4` with:
1. `r₁ - r₂ = bubbleConcurrenceEnv t κ g`;
2. `max 0 (r₁ - r₂ - r₃ - r₄) = bubbleConcurrenceExact t κ g`. -/
theorem isingDephased_wootters_eigenvalues (g t κ : ℝ) (ht : 0 ≤ t) (hκ : 0 ≤ κ) :
    let η := Real.exp (-κ * g ^ 2 * t)
    let φ := 2 * g * t
    let s := |Real.sin φ|
    let d := (1 - η ^ 2) / 4
    let r₁ := (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2
    let r₂ := (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2
    0 ≤ r₂ ∧ r₂ ≤ r₁ ∧ 0 ≤ d ∧
    r₁ * r₂ = d ^ 2 ∧
    r₁ ^ 2 + r₂ ^ 2 = ((1 + η ^ 2) ^ 2 - 4 * η ^ 2 * Real.cos (2 * φ)) / 8 ∧
    r₁ - r₂ = bubbleConcurrenceEnv t κ g ∧
    max 0 (r₁ - r₂ - d - d) = bubbleConcurrenceExact t κ g := by
  dsimp only
  set η := Real.exp (-κ * g ^ 2 * t)
  set φ := 2 * g * t
  set s := |Real.sin φ|
  set d := (1 - η ^ 2) / 4
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_le1 : η ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ κ * g ^ 2 * t := by positivity
    linarith
  have hd_nn : 0 ≤ d := by
    dsimp only [d]
    have : η ^ 2 ≤ 1 := by nlinarith
    linarith
  have hs_nn : 0 ≤ η * s := mul_nonneg hη_pos.le (abs_nonneg _)
  have hrad_ge : η * s ≤ Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hs_nn]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (show (0 : ℝ) ≤ 4 * d ^ 2 by positivity))
  have hr₂_nn : 0 ≤ (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2 := by linarith
  have hr₂_le : (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2 ≤
      (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2 := by linarith
  have hsq_rad : Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) ^ 2 = (η * s) ^ 2 + 4 * d ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hprod : ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2) *
      ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2) = d ^ 2 := by
    have hmul : ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2) *
        ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2) =
        (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) ^ 2 - (η * s) ^ 2) / 4 := by ring
    rw [hmul, hsq_rad]
    ring
  have hsum_sq : ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2) ^ 2 +
      ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2) ^ 2 =
      ((1 + η ^ 2) ^ 2 - 4 * η ^ 2 * Real.cos (2 * φ)) / 8 := by
    have hcos : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      have := Real.cos_two_mul φ
      have hsc := Real.sin_sq_add_cos_sq φ
      linarith
    have hs2 : s ^ 2 = Real.sin φ ^ 2 := sq_abs (Real.sin φ)
    have h1 : ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2) ^ 2 +
        ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2) ^ 2 =
        (Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) ^ 2 + (η * s) ^ 2) / 2 := by ring
    rw [h1, hsq_rad, mul_pow, hs2, hcos]
    dsimp only [d]
    ring
  have hdiff : ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2) -
      ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2) = bubbleConcurrenceEnv t κ g := by
    unfold bubbleConcurrenceEnv
    ring
  have hexp2 : η ^ 2 = Real.exp (-2 * κ * g ^ 2 * t) := by
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hexact : max 0 (((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) + η * s) / 2) -
      ((Real.sqrt ((η * s) ^ 2 + 4 * d ^ 2) - η * s) / 2) - d - d) =
      bubbleConcurrenceExact t κ g := by
    unfold bubbleConcurrenceExact
    congr 1
    rw [← hexp2]
    ring
  exact ⟨hr₂_nn, hr₂_le, hd_nn, hprod, hsum_sq, hdiff, hexact⟩

/-- Helper: `exp(-c * g^2) → 0` as `g → +∞` for any `c > 0`. -/
private theorem tendsto_exp_neg_mul_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g : ℝ => Real.exp (-c * g ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun g : ℝ => -c * g ^ 2) atTop atBot := by
    have hsq : Tendsto (fun g : ℝ => g ^ 2) atTop atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Tendsto (fun g : ℝ => c * g ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc hsq
    have heq : (fun g : ℝ => -c * g ^ 2) = Neg.neg ∘ (fun g : ℝ => c * g ^ 2) := by
      ext g; simp [neg_mul]
    rw [heq]
    exact Filter.tendsto_neg_atTop_atBot.comp hmul
  exact Real.tendsto_exp_atBot.comp h1

/-- **Part (6a-i): Goldilocks coupling for the damped two-qubit concurrence envelope
`C_env(g) = |sin(2 g t)| exp(-κ g^2 t)`.**
For every `t > 0` and `κ > 0`:
1. Weak coupling fails (`C_env(0) = 0`, `C_env(g) → 0` as `g → 0`);
2. Strong coupling bursts the bubble (`C_env(g) → 0` as `g → ∞`);
3. `C_env` attains a **strictly positive global maximum** on `[0, ∞)` at an interior coupling `g*`
   satisfying the exact stationary equation `cos(2 g* t) = κ g* sin(2 g* t)` and the explicit
   two-sided Goldilocks bounds `1 / √(2 t (t + κ)) ≤ g* < π / (4 t)`. -/
theorem goldilocks_two_qubit_env {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) :
    bubbleConcurrenceEnv t κ 0 = 0 ∧
    Tendsto (bubbleConcurrenceEnv t κ) (𝓝 0) (𝓝 0) ∧
    Tendsto (bubbleConcurrenceEnv t κ) atTop (𝓝 0) ∧
    ∃ g_star : ℝ,
      1 / Real.sqrt (2 * t * (t + κ)) ≤ g_star ∧
      g_star < Real.pi / (4 * t) ∧
      0 < bubbleConcurrenceEnv t κ g_star ∧
      (∀ g : ℝ, 0 ≤ g → bubbleConcurrenceEnv t κ g ≤ bubbleConcurrenceEnv t κ g_star) ∧
      Real.cos (2 * g_star * t) = κ * g_star * Real.sin (2 * g_star * t) := by
  have h0 : bubbleConcurrenceEnv t κ 0 = 0 := by simp [bubbleConcurrenceEnv]
  have hcont : Continuous (bubbleConcurrenceEnv t κ) := by
    unfold bubbleConcurrenceEnv
    refine (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).abs.mul ?_
    exact Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const)
  have htend0 : Tendsto (bubbleConcurrenceEnv t κ) (𝓝 0) (𝓝 0) := by
    have h := hcont.continuousAt (x := 0)
    rwa [ContinuousAt, h0] at h
  have htendInf : Tendsto (bubbleConcurrenceEnv t κ) atTop (𝓝 0) := by
    refine squeeze_zero (fun g => by unfold bubbleConcurrenceEnv; positivity)
      (fun g => ?_) (tendsto_exp_neg_mul_sq_atTop (mul_pos hκ ht))
    unfold bubbleConcurrenceEnv
    have hsin : |Real.sin (2 * g * t)| ≤ 1 := Real.abs_sin_le_one _
    have hexp_eq : Real.exp (-κ * g ^ 2 * t) = Real.exp (-(κ * t) * g ^ 2) := by
      congr 1; ring
    rw [hexp_eq]
    nlinarith [Real.exp_pos (-(κ * t) * g ^ 2)]
  -- Global maximum on `[0, π / (4 t)]`, then show it is global on `[0, ∞)` and strictly interior.
  set B : ℝ := Real.pi / (4 * t)
  have hBpos : 0 < B := div_pos Real.pi_pos (by linarith)
  have hne : (Set.Icc (0 : ℝ) B).Nonempty := ⟨0, le_rfl, hBpos.le⟩
  obtain ⟨g_star, hg_mem, hg_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hg_ge0 : 0 ≤ g_star := hg_mem.1
  have hg_leB : g_star ≤ B := hg_mem.2
  have hC_B_pos : 0 < bubbleConcurrenceEnv t κ B := by
    unfold bubbleConcurrenceEnv
    have h2Bt : 2 * B * t = Real.pi / 2 := by
      simp only [B]; field_simp [ht.ne']; ring
    rw [h2Bt, Real.sin_pi_div_two, abs_one, one_mul]
    exact Real.exp_pos _
  have hC_max_pos : 0 < bubbleConcurrenceEnv t κ g_star :=
    lt_of_lt_of_le hC_B_pos (hg_max ⟨hBpos.le, le_rfl⟩)
  -- `g_star` is a global max on all `[0, ∞)` because for `g > B`, `exp(-κ g^2 t) < exp(-κ B^2 t) = C(B)`.
  have hglobal : ∀ g : ℝ, 0 ≤ g → bubbleConcurrenceEnv t κ g ≤ bubbleConcurrenceEnv t κ g_star := by
    intro g hg0
    by_cases hle : g ≤ B
    · exact hg_max ⟨hg0, hle⟩
    · have hgt : B < g := not_le.mp hle
      have hC_B : bubbleConcurrenceEnv t κ B = Real.exp (-κ * B ^ 2 * t) := by
        unfold bubbleConcurrenceEnv
        have h2Bt : 2 * B * t = Real.pi / 2 := by
          simp only [B]; field_simp [ht.ne']; ring
        rw [h2Bt, Real.sin_pi_div_two, abs_one, one_mul]
      have hCg_le : bubbleConcurrenceEnv t κ g ≤ bubbleConcurrenceEnv t κ B := by
        rw [hC_B]
        unfold bubbleConcurrenceEnv
        have h1 : |Real.sin (2 * g * t)| * Real.exp (-κ * g ^ 2 * t) ≤ Real.exp (-κ * g ^ 2 * t) := by
          nlinarith [Real.abs_sin_le_one (2 * g * t), Real.exp_pos (-κ * g ^ 2 * t)]
        have h2 : Real.exp (-κ * g ^ 2 * t) ≤ Real.exp (-κ * B ^ 2 * t) := by
          apply Real.exp_le_exp.mpr
          have hsq : B ^ 2 < g ^ 2 := by nlinarith
          nlinarith [mul_pos hκ ht]
        linarith
      exact hCg_le.trans (hg_max ⟨hBpos.le, le_rfl⟩)
  -- `g_star > 0` since `C(0) = 0 < C(g_star)`.
  have hg_pos : 0 < g_star := lt_of_le_of_ne hg_ge0 (fun h => by
    rw [← h, h0] at hC_max_pos; exact lt_irrefl _ hC_max_pos)
  -- Define smooth function `f(g) = sin(2 g t) * exp(-κ g^2 t)` agreeing with `C_env` on `[0, B]`.
  let f : ℝ → ℝ := fun g => Real.sin (2 * g * t) * Real.exp (-κ * g ^ 2 * t)
  have hf_deriv : ∀ g : ℝ,
      HasDerivAt f ((2 * t * Real.cos (2 * g * t) - 2 * κ * g * t * Real.sin (2 * g * t)) *
        Real.exp (-κ * g ^ 2 * t)) g := by
    intro g
    have h1 : HasDerivAt (fun x : ℝ => 2 * x * t) (2 * t) g := by
      have := (hasDerivAt_id g).const_mul 2
      have h' := this.mul_const t
      simpa using h'
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * x * t)) (Real.cos (2 * g * t) * (2 * t)) g :=
      h1.sin
    have h2 : HasDerivAt (fun x : ℝ => -κ * x ^ 2 * t) (-2 * κ * g * t) g := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * g) g := by
        simpa using hasDerivAt_pow 2 g
      have h' := (hsq.const_mul (-κ)).mul_const t
      convert h' using 1; ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-κ * x ^ 2 * t))
        (Real.exp (-κ * g ^ 2 * t) * (-2 * κ * g * t)) g :=
      h2.exp
    convert hsin.mul hexp using 1; ring
  -- `g_star < B` strictly, because `f'(B) = -2 κ B t exp(-κ B^2 t) < 0`.
  have hg_ltB : g_star < B := by
    refine lt_of_le_of_ne hg_leB ?_
    intro heq
    have h2Bt : 2 * B * t = Real.pi / 2 := by
      simp only [B]; field_simp [ht.ne']; ring
    have hderivB : HasDerivAt f (-2 * κ * B * t * Real.exp (-κ * B ^ 2 * t)) B := by
      convert hf_deriv B using 1
      rw [h2Bt, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hneg : -2 * κ * B * t * Real.exp (-κ * B ^ 2 * t) < 0 := by
      have : 0 < 2 * κ * B * t * Real.exp (-κ * B ^ 2 * t) := by positivity
      linarith
    -- Since `f'(B) < 0`, for small `ε > 0`, `f(B - ε) > f(B)`.
    have hlim := hderivB.tendsto_slope_zero_left
    have hlt_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ),
        (h⁻¹ • (f (B + h) - f B)) < 0 :=
      hlim.eventually (gt_mem_nhds hneg)
    have hgt_ev : ∀ᶠ h in 𝓝[<] (0 : ℝ), -B < h :=
      eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (by linarith : -B < 0))
    have hmem_neg : ∀ᶠ h in 𝓝[<] (0 : ℝ), h < 0 := self_mem_nhdsWithin
    obtain ⟨h, hh_neg, hh_gt, hh_slope⟩ :=
      (hmem_neg.and (hgt_ev.and hlt_ev)).exists
    have hBh_mem : B + h ∈ Set.Icc (0 : ℝ) B := ⟨by linarith, by linarith⟩
    have hf_gt : f B < f (B + h) := by
      rw [smul_eq_mul] at hh_slope
      have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
      nlinarith
    have hC_eq_f : ∀ x ∈ Set.Icc (0 : ℝ) B, bubbleConcurrenceEnv t κ x = f x := by
      intro x hx
      unfold bubbleConcurrenceEnv
      have hsin_nn : 0 ≤ Real.sin (2 * x * t) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · nlinarith [hx.1]
        · have : 2 * x * t ≤ Real.pi / 2 := by
            have := mul_le_mul_of_nonneg_right hx.2 ht.le
            have hBt : B * t = Real.pi / 4 := by simp only [B]; field_simp [ht.ne']
            linarith
          linarith [Real.pi_pos]
      rw [abs_of_nonneg hsin_nn]
    have hmax_B : bubbleConcurrenceEnv t κ (B + h) ≤ bubbleConcurrenceEnv t κ g_star :=
      hg_max hBh_mem
    rw [heq, hC_eq_f _ hBh_mem, hC_eq_f B ⟨hBpos.le, le_rfl⟩] at hmax_B
    linarith
  -- Interior local max of `f` on `(0, B)` ⇒ `f'(g_star) = 0` ⇒ `cos(2 g* t) = κ g* sin(2 g* t)`.
  have hlocalMax : IsLocalMax f g_star := by
    have hIoo : Set.Ioo (0 : ℝ) B ∈ 𝓝 g_star := Ioo_mem_nhds hg_pos hg_ltB
    filter_upwards [hIoo] with x hx
    have hsin_nn : ∀ y ∈ Set.Icc (0 : ℝ) B, 0 ≤ Real.sin (2 * y * t) := fun y hy => by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · nlinarith [hy.1]
      · have hBt : B * t = Real.pi / 4 := by simp only [B]; field_simp [ht.ne']
        nlinarith [hy.2, Real.pi_pos]
    have hx_eq : f x = bubbleConcurrenceEnv t κ x := by
      unfold bubbleConcurrenceEnv
      rw [abs_of_nonneg (hsin_nn x ⟨hx.1.le, hx.2.le⟩)]
    have hg_eq : f g_star = bubbleConcurrenceEnv t κ g_star := by
      unfold bubbleConcurrenceEnv
      rw [abs_of_nonneg (hsin_nn g_star ⟨hg_ge0, hg_leB⟩)]
    rw [hx_eq, hg_eq]
    exact hg_max ⟨hx.1.le, hx.2.le⟩
  have hderiv0 : (2 * t * Real.cos (2 * g_star * t) -
      2 * κ * g_star * t * Real.sin (2 * g_star * t)) * Real.exp (-κ * g_star ^ 2 * t) = 0 :=
    hlocalMax.hasDerivAt_eq_zero (hf_deriv g_star)
  have hcrit : Real.cos (2 * g_star * t) = κ * g_star * Real.sin (2 * g_star * t) := by
    have hfac : 2 * t * Real.cos (2 * g_star * t) -
        2 * κ * g_star * t * Real.sin (2 * g_star * t) = 0 :=
      (mul_eq_zero.mp hderiv0).resolve_right (Real.exp_pos _).ne'
    have h2t : 2 * t ≠ 0 := by linarith
    have : 2 * t * (Real.cos (2 * g_star * t) - κ * g_star * Real.sin (2 * g_star * t)) = 0 := by
      linarith
    have hsub := (mul_eq_zero.mp this).resolve_left h2t
    linarith
  -- Explicit lower bound `1 / √(2 t (t + κ)) ≤ g_star` from `1 - x^2/2 ≤ cos x` and `sin x ≤ x`.
  have hlower : 1 / Real.sqrt (2 * t * (t + κ)) ≤ g_star := by
    have hcos_lb : 1 - (2 * g_star * t) ^ 2 / 2 ≤ Real.cos (2 * g_star * t) :=
      Real.one_sub_sq_div_two_le_cos
    have hsin_ub : Real.sin (2 * g_star * t) ≤ 2 * g_star * t :=
      Real.sin_le (by positivity)
    have hsq_lb : 1 ≤ 2 * t * (t + κ) * g_star ^ 2 := by
      have hmul : κ * g_star * Real.sin (2 * g_star * t) ≤ κ * g_star * (2 * g_star * t) :=
        mul_le_mul_of_nonneg_left hsin_ub (by positivity)
      nlinarith
    have hdenom_pos : 0 < Real.sqrt (2 * t * (t + κ)) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hdenom_pos]
    have hsq_both : (1 : ℝ) ^ 2 ≤ (g_star * Real.sqrt (2 * t * (t + κ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      linarith
    nlinarith [mul_nonneg hg_ge0 hdenom_pos.le]
  exact ⟨h0, htend0, htendInf, g_star, hlower, hg_ltB, hC_max_pos, hglobal, hcrit⟩

/-- **Part (6a-ii): Goldilocks coupling (with entanglement sudden death) for the exact mixed-state
Wootters concurrence `C_exact(g)` of `isingDephasedDensity g t κ`.**
For EVERY `t > 0` and `κ > 0`:
1. `C_exact(0) = 0` and `C_exact(g) → 0` as `g → 0`;
2. **Sudden death at strong coupling:** `C_exact(g) = 0` identically whenever
   `g² ≥ log 3 / (κ t)`, so `C_exact(g) → 0` as `g → ∞`;
3. `C_exact` attains a **strictly positive global maximum** on `[0, ∞)` at an interior coupling
   `0 < g_star < √(log 3 / (κ t))`. -/
theorem goldilocks_two_qubit_exact {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) :
    bubbleConcurrenceExact t κ 0 = 0 ∧
    Tendsto (bubbleConcurrenceExact t κ) (𝓝 0) (𝓝 0) ∧
    (∀ g : ℝ, Real.log 3 / (κ * t) ≤ g ^ 2 → bubbleConcurrenceExact t κ g = 0) ∧
    Tendsto (bubbleConcurrenceExact t κ) atTop (𝓝 0) ∧
    ∃ g_star : ℝ,
      0 < g_star ∧
      g_star ^ 2 < Real.log 3 / (κ * t) ∧
      0 < bubbleConcurrenceExact t κ g_star ∧
      ∀ g : ℝ, 0 ≤ g → bubbleConcurrenceExact t κ g ≤ bubbleConcurrenceExact t κ g_star := by
  have h0 : bubbleConcurrenceExact t κ 0 = 0 := by simp [bubbleConcurrenceExact]
  have hcont : Continuous (bubbleConcurrenceExact t κ) := by
    unfold bubbleConcurrenceExact
    refine continuous_const.max ?_
    refine ((Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const)).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).mul continuous_const)).abs).sub ?_
    exact (continuous_const.sub
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).mul continuous_const))).div_const 2
  have htend0 : Tendsto (bubbleConcurrenceExact t κ) (𝓝 0) (𝓝 0) := by
    have h := hcont.continuousAt (x := 0)
    rwa [ContinuousAt, h0] at h
  -- Sudden death: when `κ g^2 t ≥ log 3`, `η ≤ 1/3`, so `η |sin| - (1 - η^2)/2 ≤ 1/3 - 4/9 < 0`.
  have hdeath : ∀ g : ℝ, Real.log 3 / (κ * t) ≤ g ^ 2 → bubbleConcurrenceExact t κ g = 0 := by
    intro g hg
    unfold bubbleConcurrenceExact
    have hkt : 0 < κ * t := mul_pos hκ ht
    have hlog3 : Real.log 3 ≤ κ * g ^ 2 * t := by
      have := (div_le_iff₀ hkt).mp hg
      linarith
    have hη_le : Real.exp (-κ * g ^ 2 * t) ≤ 1 / 3 := by
      have : -κ * g ^ 2 * t ≤ -Real.log 3 := by linarith
      calc Real.exp (-κ * g ^ 2 * t) ≤ Real.exp (-Real.log 3) := Real.exp_le_exp.mpr this
        _ = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have hη_pos : 0 < Real.exp (-κ * g ^ 2 * t) := Real.exp_pos _
    have hexp2 : Real.exp (-2 * κ * g ^ 2 * t) = (Real.exp (-κ * g ^ 2 * t)) ^ 2 := by
      symm; rw [sq, ← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (-κ * g ^ 2 * t) * |Real.sin (2 * g * t)| -
        (1 - Real.exp (-2 * κ * g ^ 2 * t)) / 2 ≤ 0 := by
      rw [hexp2]
      have hsin : |Real.sin (2 * g * t)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith
    exact max_eq_left hneg
  have htendInf : Tendsto (bubbleConcurrenceExact t κ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (Real.sqrt (Real.log 3 / (κ * t)) + 1)] with g hg
    have hlog_nn : 0 ≤ Real.log 3 / (κ * t) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (mul_pos hκ ht).le
    have hsq : Real.log 3 / (κ * t) ≤ g ^ 2 := by
      have hs : Real.sqrt (Real.log 3 / (κ * t)) ≤ g := by linarith
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt hlog_nn] at this
    exact (hdeath g hsq).symm
  -- Strictly positive witness at small `g₁ > 0` (linear generation `2 g t` beats quadratic dephasing `κ g^2 t`).
  let g₁ : ℝ := min (1 / (2 * t)) (min (1 / (4 * κ)) (1 / (2 * Real.sqrt (κ * t))))
  have hg₁_pos : 0 < g₁ := by
    have hkt : 0 < κ * t := mul_pos hκ ht
    have : 0 < Real.sqrt (κ * t) := Real.sqrt_pos.mpr hkt
    positivity
  have hC_g₁_pos : 0 < bubbleConcurrenceExact t κ g₁ := by
    unfold bubbleConcurrenceExact
    apply lt_max_of_lt_right
    have hg₁_t : 2 * g₁ * t ≤ 1 := by
      have hle : g₁ ≤ 1 / (2 * t) := min_le_left _ _
      have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * t)
      have h2t : 2 * t ≠ 0 := by linarith
      field_simp [h2t] at this
      linarith
    have hg₁_κ : g₁ ≤ 1 / (4 * κ) := (min_le_right _ _).trans (min_le_left _ _)
    have hg₁_sq : κ * g₁ ^ 2 * t ≤ 1 / 4 := by
      have hkt : 0 < κ * t := mul_pos hκ ht
      have hle : g₁ ≤ 1 / (2 * Real.sqrt (κ * t)) := (min_le_right _ _).trans (min_le_right _ _)
      have hsq := pow_le_pow_left₀ hg₁_pos.le hle 2
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hkt.le] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hkt.le
      have h4 : κ * t * (1 / (2 ^ 2 * (κ * t))) = 1 / 4 := by field_simp [hkt.ne']; ring
      linarith
    have hx_nn : 0 ≤ 2 * g₁ * t := by positivity
    -- `sin x ≥ x - x^3 / 6 ≥ (5/6) x` for `x ∈ [0, 1]`.
    have hsin_lb : (5 / 6 : ℝ) * (2 * g₁ * t) ≤ Real.sin (2 * g₁ * t) := by
      have habs := Real.abs_sub_sin_le (2 * g₁ * t)
      have hsub := (abs_le.mp habs).2
      rw [abs_of_nonneg hx_nn] at hsub
      have hcube : (2 * g₁ * t) ^ 3 ≤ 2 * g₁ * t := by
        have hsq : (2 * g₁ * t) ^ 2 ≤ 1 := by nlinarith
        nlinarith
      linarith
    have hsin_abs : (5 / 6 : ℝ) * (2 * g₁ * t) ≤ |Real.sin (2 * g₁ * t)| :=
      hsin_lb.trans (le_abs_self _)
    -- `exp(-u) ≥ 1 - u` gives `η ≥ 3/4` and `(1 - exp(-2u))/2 ≤ u = κ g₁^2 t`.
    have hη_lb : 3 / 4 ≤ Real.exp (-κ * g₁ ^ 2 * t) := by
      have h1 := Real.add_one_le_exp (-κ * g₁ ^ 2 * t)
      linarith
    have hdeph_ub : (1 - Real.exp (-2 * κ * g₁ ^ 2 * t)) / 2 ≤ κ * g₁ ^ 2 * t := by
      have h1 := Real.add_one_le_exp (-2 * κ * g₁ ^ 2 * t)
      linarith
    have hprod_lb : (3 / 4 : ℝ) * ((5 / 6 : ℝ) * (2 * g₁ * t)) ≤
        Real.exp (-κ * g₁ ^ 2 * t) * |Real.sin (2 * g₁ * t)| :=
      mul_le_mul hη_lb hsin_abs (by positivity) (Real.exp_pos _).le
    have hκg : κ * g₁ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hg₁_κ hκ.le
      field_simp [hκ.ne'] at this
      linarith
    have hquad_ub : κ * g₁ ^ 2 * t ≤ (1 / 4 : ℝ) * g₁ * t := by
      nlinarith [mul_pos hg₁_pos ht]
    nlinarith [mul_pos hg₁_pos ht]
  -- Compact maximum on `[0, B]` where `B = √(log 3 / (κ t))`.
  set B : ℝ := Real.sqrt (Real.log 3 / (κ * t))
  have hlog_pos : 0 < Real.log 3 / (κ * t) :=
    div_pos (Real.log_pos (by norm_num)) (mul_pos hκ ht)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hlog_pos
  obtain ⟨g_star, hg_mem, hg_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hB_pos.le⟩ hcont.continuousOn
  have hg₁_lt_B : g₁ < B := by
    by_contra hge
    have hsq : Real.log 3 / (κ * t) ≤ g₁ ^ 2 := by
      have hs : B ≤ g₁ := not_lt.mp hge
      have := pow_le_pow_left₀ hB_pos.le hs 2
      rwa [Real.sq_sqrt hlog_pos.le] at this
    linarith [hdeath g₁ hsq]
  have hC_max_pos : 0 < bubbleConcurrenceExact t κ g_star :=
    lt_of_lt_of_le hC_g₁_pos (hg_max ⟨hg₁_pos.le, hg₁_lt_B.le⟩)
  have hg_pos : 0 < g_star := lt_of_le_of_ne hg_mem.1 (fun h => by
    rw [← h, h0] at hC_max_pos; exact lt_irrefl _ hC_max_pos)
  have hg_sq_lt : g_star ^ 2 < Real.log 3 / (κ * t) := by
    by_contra hge
    linarith [hdeath g_star (not_lt.mp hge)]
  have hglobal : ∀ g : ℝ, 0 ≤ g → bubbleConcurrenceExact t κ g ≤ bubbleConcurrenceExact t κ g_star := by
    intro g hg0
    by_cases hle : g ≤ B
    · exact hg_max ⟨hg0, hle⟩
    · have hgt : B < g := not_le.mp hle
      have hsq : Real.log 3 / (κ * t) ≤ g ^ 2 := by
        have := pow_le_pow_left₀ hB_pos.le hgt.le 2
        rwa [Real.sq_sqrt hlog_pos.le] at this
      rw [hdeath g hsq]
      exact hC_max_pos.le
  exact ⟨h0, htend0, hdeath, htendInf, g_star, hg_pos, hg_sq_lt, hC_max_pos, hglobal⟩

/-- **Countermodel (Part 6a, `κ = 0` — no Goldilocks upper cutoff):**
If registration rate does not grow with coupling (`κ = 0`), then `C_env = C_exact = |sin(2 g t)|`,
which attains the global maximum `1` at arbitrarily large couplings `g_m = (2m + 1) π / (4 t)`
and does NOT vanish as `g → ∞`. The bubble requires BOTH entanglement generation AND
coupling-driven registration. -/
theorem countermodel_no_dephasing_no_goldilocks {t : ℝ} (ht : 0 < t) :
    (∀ g : ℝ, bubbleConcurrenceEnv t 0 g = |Real.sin (2 * g * t)| ∧
      bubbleConcurrenceExact t 0 g = |Real.sin (2 * g * t)|) ∧
    (∀ g : ℝ, bubbleConcurrenceEnv t 0 g ≤ 1) ∧
    (∀ m : ℕ,
      let g_m := ((2 * (m : ℝ) + 1) * Real.pi) / (4 * t)
      bubbleConcurrenceEnv t 0 g_m = 1 ∧ bubbleConcurrenceExact t 0 g_m = 1) ∧
    ¬ Tendsto (bubbleConcurrenceEnv t 0) atTop (𝓝 0) := by
  have heq : ∀ g : ℝ, bubbleConcurrenceEnv t 0 g = |Real.sin (2 * g * t)| ∧
      bubbleConcurrenceExact t 0 g = |Real.sin (2 * g * t)| := fun g => by
    unfold bubbleConcurrenceEnv bubbleConcurrenceExact
    simp
  have hle1 : ∀ g : ℝ, bubbleConcurrenceEnv t 0 g ≤ 1 := fun g => by
    rw [(heq g).1]; exact Real.abs_sin_le_one _
  have hpeaks : ∀ m : ℕ,
      let g_m := ((2 * (m : ℝ) + 1) * Real.pi) / (4 * t)
      bubbleConcurrenceEnv t 0 g_m = 1 ∧ bubbleConcurrenceExact t 0 g_m = 1 := by
    intro m
    dsimp only
    set g_m := ((2 * (m : ℝ) + 1) * Real.pi) / (4 * t)
    have harg : 2 * g_m * t = (m : ℝ) * Real.pi + Real.pi / 2 := by
      simp only [g_m]; field_simp [ht.ne']; ring
    have hsin1 : |Real.sin (2 * g_m * t)| = 1 := by
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
    rw [(heq g_m).1, (heq g_m).2, hsin1]
    exact ⟨rfl, rfl⟩
  have hnot0 : ¬ Tendsto (bubbleConcurrenceEnv t 0) atTop (𝓝 0) := by
    intro htend
    have hev := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    obtain ⟨m, hm⟩ := exists_nat_gt (M * (4 * t) / Real.pi)
    have hgm_ge : M ≤ ((2 * (m : ℝ) + 1) * Real.pi) / (4 * t) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 := (div_lt_iff₀ Real.pi_pos).mp hm
      nlinarith [Real.pi_pos]
    have hlt := hM _ hgm_ge
    rw [(hpeaks m).1] at hlt
    linarith
  exact ⟨heq, hle1, hpeaks, hnot0⟩

end GoldilocksTwoQubit

/-! ### Part 6b: Alignment Version (Linked to `Unification.AlignmentArrow` / `NestedPulse`) -/

section GoldilocksAlignment

/-- **Effective participation dimension (Schmidt-type rank of a cross-block correlation matrix `C`):**
`PR(C) = (Tr(C Cᴴ))² / Tr((C Cᴴ)²)`, set to `0` when `C = 0`.
For a matrix with singular values `σ₁, ..., σ_m`, `PR(C) = (∑ σ_j²)² / (∑ σ_j⁴) ∈ [1, rank C]`,
reaching `rank C` iff all nonzero singular values are equal.

**CONJECTURE (physical analogy, not proved as a theorem):** Interpreting the classical/Gaussian
oscillator cross-block participation dimension as a proxy for physical quantum entanglement is a
structural analogy between shared modes, not an identity of quantum states. -/
def participationDim {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  let G := C * Cᴴ
  let denom := ((G * G).trace).re
  if denom = 0 then 0 else (((G.trace).re) ^ 2) / denom

/-- Cross-block phase-factor correlation matrix `C_{ij} = exp(i θ_A i) * conj(exp(i θ_B j))`
for two blocks of phase oscillators. -/
def phaseCrossCorr {a b : ℕ} (θA : Fin a → ℝ) (θB : Fin b → ℝ) : Matrix (Fin a) (Fin b) ℂ :=
  Matrix.of fun i j =>
    Complex.exp (Complex.I * (θA i : ℂ)) * star (Complex.exp (Complex.I * (θB j : ℂ)))

/-- **Endpoint link to `AlignmentArrow`:**
1. At `K = 0`, `AlignmentArrow.kuramotoField 0 ω θ = ω` (uncoupled units, zero divergence,
   `AlignmentArrow.zero_coupling_no_arrow`), and the zero cross-block correlation matrix has
   `sharedDim = 0` and `participationDim = 0`.
2. At full alignment (`AlignmentArrow.FullPhaseAlignment θ` on `Fin (a + b)`, where
   `orderParamSq θ = 1`), the cross-block phase correlation matrix across the `a | b` cut has
   exact matrix rank **`1`** (`sharedDim = 1`) and (when `a = b ≥ 1`) `participationDim = 1` —
   the state collapses onto a single collective mode (low-D: the bubble collapses). -/
theorem alignment_endpoints_link {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ω : Fin (a + b) → ℝ) (θ : Fin (a + b) → ℝ) :
    (AlignmentArrow.kuramotoField 0 ω θ = ω ∧
      AlignmentArrow.vecDiv (AlignmentArrow.kuramotoField 0 ω) θ = 0 ∧
      sharedDim (0 : Matrix (Fin a) (Fin b) ℂ) = 0 ∧
      participationDim (0 : Matrix (Fin a) (Fin a) ℂ) = 0) ∧
    (AlignmentArrow.FullPhaseAlignment θ →
      let θA : Fin a → ℝ := fun i => θ (Fin.castAdd b i)
      let θB : Fin b → ℝ := fun j => θ (Fin.natAdd a j)
      AlignmentArrow.orderParamSq θ = 1 ∧
      sharedDim (phaseCrossCorr θA θB) = 1) := by
  have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  have hK0_field : AlignmentArrow.kuramotoField 0 ω θ = ω := by
    ext i; simp [AlignmentArrow.kuramotoField]
  have hK0_div : AlignmentArrow.vecDiv (AlignmentArrow.kuramotoField 0 ω) θ = 0 := by
    have hN : 1 ≤ a + b := by omega
    have hdiv := AlignmentArrow.kuramoto_divergence (N := a + b) hN 0 ω θ
    linarith
  have h0_rank : sharedDim (0 : Matrix (Fin a) (Fin b) ℂ) = 0 := by simp [sharedDim]
  have h0_pr : participationDim (0 : Matrix (Fin a) (Fin a) ℂ) = 0 := by simp [participationDim]
  refine ⟨⟨hK0_field, hK0_div, h0_rank, h0_pr⟩, fun hfull => ?_⟩
  dsimp only
  set θA : Fin a → ℝ := fun i => θ (Fin.castAdd b i)
  set θB : Fin b → ℝ := fun j => θ (Fin.natAdd a j)
  have hr1 : AlignmentArrow.orderParamSq θ = 1 := by
    have hN : 1 ≤ a + b := by omega
    have h0 : Fin (a + b) := ⟨0, by omega⟩
    unfold AlignmentArrow.orderParamSq AlignmentArrow.complexOrderParam
    have hsum : ∑ j : Fin (a + b), Complex.exp (Complex.I * (θ j : ℂ)) =
        ((a + b : ℕ) : ℂ) * Complex.exp (Complex.I * (θ h0 : ℂ)) := by
      have : ∀ j : Fin (a + b), Complex.exp (Complex.I * (θ j : ℂ)) =
          Complex.exp (Complex.I * (θ h0 : ℂ)) := fun j => hfull j h0
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    have hNne : ((a + b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcancel : (1 : ℂ) / ((a + b : ℕ) : ℂ) *
        (((a + b : ℕ) : ℂ) * Complex.exp (Complex.I * (θ h0 : ℂ))) =
        Complex.exp (Complex.I * (θ h0 : ℂ)) := by
      field_simp [hNne]
    rw [hcancel]
    have hnorm : ‖Complex.exp (Complex.I * (θ h0 : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, one_pow]
  have hC_eq : phaseCrossCorr θA θB =
      Matrix.vecMulVec (fun _ : Fin a => (1 : ℂ)) (fun _ : Fin b => (1 : ℂ)) := by
    ext i j
    simp only [phaseCrossCorr, Matrix.of_apply, Matrix.vecMulVec_apply, mul_one]
    have heq : Complex.exp (Complex.I * (θB j : ℂ)) = Complex.exp (Complex.I * (θA i : ℂ)) :=
      hfull (Fin.natAdd a j) (Fin.castAdd b i)
    rw [heq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have hrank1 : sharedDim (phaseCrossCorr θA θB) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [sharedDim, hC_eq]; exact Matrix.rank_vecMulVec_le _ _
    · by_contra hlt
      have h0 : (phaseCrossCorr θA θB).rank = 0 := by unfold sharedDim at hlt; omega
      have hbot : LinearMap.range (phaseCrossCorr θA θB).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hmem : (phaseCrossCorr θA θB) *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℂ) ∈
          LinearMap.range (phaseCrossCorr θA θB).mulVecLin := ⟨Pi.single ⟨0, by omega⟩ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hi := congrFun hmem ⟨0, by omega⟩
      simp [hC_eq, Matrix.mulVec_single, Matrix.vecMulVec_apply] at hi
  exact ⟨hr1, hrank1⟩

/-- **Explicit finite `m`-mode linearised/Gaussian cross-block correlation matrix** at coupling
`K ≥ 0` (`m ≥ 2`):
- Collective alignment mode (`j = 0`): `σ₀(K) = K / (1 + K)` (order-parameter amplitude `r(K) → 1`);
- `m - 1` transverse coherent modes (`j ≥ 1`): `σ_j(K) = K² / (1 + K³)` (grow with `K` near
  coupling onset and are squeezed as `~ 1/K` in the strongly aligned regime, matching the
  dimensional squeeze of `Unification.NestedPulse`). -/
def alignCorrMat (m : ℕ) (K : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal fun j : Fin m =>
    if j.val = 0 then ((K / (1 + K) : ℝ) : ℂ) else ((K ^ 2 / (1 + K ^ 3) : ℝ) : ℂ)

/-- Rank-1 aligned limit matrix `|0⟩⟨0|` (`Matrix.single 0 0 1`) as `K → ∞`. -/
def alignedLimitMat (m : ℕ) (hm : 1 ≤ m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ (1 : ℂ)

/-- Closed-form formula for `participationDim (alignCorrMat m K)` for `m ≥ 1` and `K > 0`. -/
theorem participationDim_alignCorrMat_pos {m : ℕ} (hm : 1 ≤ m) {K : ℝ} (hK : 0 < K) :
    let a := (K / (1 + K)) ^ 2
    let b := (K ^ 2 / (1 + K ^ 3)) ^ 2
    participationDim (alignCorrMat m K) =
      (a + ((m - 1 : ℕ) : ℝ) * b) ^ 2 / (a ^ 2 + ((m - 1 : ℕ) : ℝ) * b ^ 2) := by
  dsimp only
  set a := (K / (1 + K)) ^ 2
  set b := (K ^ 2 / (1 + K ^ 3)) ^ 2
  have ha_pos : 0 < a := by positivity
  have hG : alignCorrMat m K * (alignCorrMat m K)ᴴ =
      Matrix.diagonal fun j : Fin m => if j.val = 0 then (a : ℂ) else (b : ℂ) := by
    ext i j
    simp only [alignCorrMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Pi.star_apply]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, a, sq]
        push_cast; ring
      · simp only [h0, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, b, sq]
        push_cast; ring
    · simp [hij]
  have hG2 : (alignCorrMat m K * (alignCorrMat m K)ᴴ) *
      (alignCorrMat m K * (alignCorrMat m K)ᴴ) =
      Matrix.diagonal fun j : Fin m => if j.val = 0 then ((a ^ 2 : ℝ) : ℂ) else ((b ^ 2 : ℝ) : ℂ) := by
    rw [hG, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; push_cast; ring
    · simp only [h0, ↓reduceIte]; push_cast; ring
  have hsum_split : ∀ (x y : ℝ),
      (∑ j : Fin m, if j.val = 0 then x else y) = x + ((m - 1 : ℕ) : ℝ) * y := by
    intro x y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
    simp only [↓reduceIte]
    congr 1
    trans ∑ _j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), y
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      simp [hne]
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have htr1 : ((alignCorrMat m K * (alignCorrMat m K)ᴴ).trace).re =
      a + ((m - 1 : ℕ) : ℝ) * b := by
    rw [hG, Matrix.trace_diagonal, Complex.re_sum]
    have : ∀ j : Fin m, ((if j.val = 0 then (a : ℂ) else (b : ℂ))).re =
        if j.val = 0 then a else b := fun j => by split_ifs <;> simp
    simp_rw [this]
    exact hsum_split a b
  have htr2 : (((alignCorrMat m K * (alignCorrMat m K)ᴴ) *
      (alignCorrMat m K * (alignCorrMat m K)ᴴ)).trace).re =
      a ^ 2 + ((m - 1 : ℕ) : ℝ) * b ^ 2 := by
    rw [hG2, Matrix.trace_diagonal, Complex.re_sum]
    have : ∀ j : Fin m, ((if j.val = 0 then ((a ^ 2 : ℝ) : ℂ) else ((b ^ 2 : ℝ) : ℂ))).re =
        if j.val = 0 then a ^ 2 else b ^ 2 := fun j => by
      by_cases h0 : j.val = 0 <;> simp only [h0, ↓reduceIte, Complex.ofReal_re]
    simp_rw [this]
    exact hsum_split (a ^ 2) (b ^ 2)
  have hdenom_pos : 0 < a ^ 2 + ((m - 1 : ℕ) : ℝ) * b ^ 2 := by positivity
  unfold participationDim
  dsimp only
  rw [htr1, htr2, if_neg hdenom_pos.ne']

/-- **Part (6b): Alignment Goldilocks theorem (explicit finite `m`-mode model, `m ≥ 2`).**
1. **Uncoupled endpoint (`K = 0`):** `alignCorrMat m 0 = 0`, `sharedDim = 0`,
   `participationDim = 0` (no shared structure across the block cut);
2. **Full-alignment endpoint (`K → ∞`, `r(K) = K/(1+K) → 1`):** `alignCorrMat m K` converges
   entrywise to the rank-1 single-mode matrix `alignedLimitMat m` (`sharedDim = 1`,
   `participationDim = 1`), and `participationDim (alignCorrMat m K) → 1` as `K → ∞` (the
   bubble collapses to low-D);
3. **Exact interior global maximum at the synchronisation edge `K* = 1`:**
   `participationDim (alignCorrMat m 1) = m ≥ 2 > 1` (strictly exceeding both endpoints), and
   `∀ K ≥ 0, participationDim (alignCorrMat m K) ≤ participationDim (alignCorrMat m 1)`. -/
theorem goldilocks_alignment_bubble {m : ℕ} (hm : 2 ≤ m) :
    (alignCorrMat m 0 = 0 ∧
      sharedDim (alignCorrMat m 0) = 0 ∧
      participationDim (alignCorrMat m 0) = 0) ∧
    (sharedDim (alignedLimitMat m (by omega)) = 1 ∧
      participationDim (alignedLimitMat m (by omega)) = 1 ∧
      (∀ i j : Fin m, Tendsto (fun K : ℝ => alignCorrMat m K i j) atTop
        (𝓝 (alignedLimitMat m (by omega) i j))) ∧
      Tendsto (fun K : ℝ => participationDim (alignCorrMat m K)) atTop (𝓝 1)) ∧
    (participationDim (alignCorrMat m 1) = (m : ℝ) ∧
      1 < participationDim (alignCorrMat m 1) ∧
      ∀ K : ℝ, 0 ≤ K → participationDim (alignCorrMat m K) ≤ participationDim (alignCorrMat m 1)) := by
  have hm1 : 1 ≤ m := by omega
  -- 1. Endpoint `K = 0`.
  have hK0_eq : alignCorrMat m 0 = 0 := by
    ext i j
    simp only [alignCorrMat, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> simp
  have hK0_rank : sharedDim (alignCorrMat m 0) = 0 := by rw [hK0_eq]; simp [sharedDim]
  have hK0_pr : participationDim (alignCorrMat m 0) = 0 := by rw [hK0_eq]; simp [participationDim]
  -- 2. Aligned limit matrix `alignedLimitMat m` has rank 1 and participationDim 1.
  have hlim_rank : sharedDim (alignedLimitMat m hm1) = 1 := by
    have hvv : alignedLimitMat m hm1 =
        Matrix.vecMulVec (Pi.single ⟨0, by omega⟩ (1 : ℂ)) (Pi.single ⟨0, by omega⟩ (1 : ℂ)) := by
      ext i j
      simp only [alignedLimitMat, Matrix.single_apply, Matrix.vecMulVec_apply, Pi.single_apply]
      by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩ <;>
        simp [hi, hj, eq_comm]
    refine le_antisymm ?_ ?_
    · rw [sharedDim, hvv]; exact Matrix.rank_vecMulVec_le _ _
    · by_contra hlt
      have h0 : (alignedLimitMat m hm1).rank = 0 := by unfold sharedDim at hlt; omega
      have hbot : LinearMap.range (alignedLimitMat m hm1).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      have hmem : alignedLimitMat m hm1 *ᵥ Pi.single ⟨0, by omega⟩ (1 : ℂ) ∈
          LinearMap.range (alignedLimitMat m hm1).mulVecLin := ⟨Pi.single ⟨0, by omega⟩ 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hi := congrFun hmem ⟨0, by omega⟩
      simp [alignedLimitMat, Matrix.mulVec_single] at hi
  have hlim_pr : participationDim (alignedLimitMat m hm1) = 1 := by
    have hH : (alignedLimitMat m hm1)ᴴ = alignedLimitMat m hm1 := by
      ext i j
      simp only [alignedLimitMat, Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases hi : ⟨0, by omega⟩ = i <;> by_cases hj : ⟨0, by omega⟩ = j <;> simp [hi, hj]
    have hG : alignedLimitMat m hm1 * (alignedLimitMat m hm1)ᴴ = alignedLimitMat m hm1 := by
      ext i j
      simp only [alignedLimitMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)]
      · by_cases hi : ⟨0, by omega⟩ = i <;> by_cases hj : ⟨0, by omega⟩ = j <;> simp [hi, hj]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsq : alignedLimitMat m hm1 * alignedLimitMat m hm1 = alignedLimitMat m hm1 := by
      simpa [hH] using hG
    have htr : (alignedLimitMat m hm1).trace = 1 := by
      simp [alignedLimitMat, Matrix.trace, Matrix.diag, Matrix.single_apply]
    unfold participationDim
    dsimp only
    rw [hG, hsq, htr]
    simp
  -- Entrywise convergence `K / (1 + K) → 1` and `K^2 / (1 + K^3) → 0`.
  have hσ0_lim : Tendsto (fun K : ℝ => K / (1 + K)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun K : ℝ => (1 : ℝ) / K) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hden : Tendsto (fun K : ℝ => (1 : ℝ) / K + 1) atTop (𝓝 (0 + 1)) :=
      hinv.add tendsto_const_nhds
    have hdiv : Tendsto (fun K : ℝ => (1 : ℝ) / ((1 : ℝ) / K + 1)) atTop (𝓝 (1 / (0 + 1))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simp only [zero_add, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
    field_simp [hK.ne', (by linarith : 1 + K ≠ 0)]
  have hσ1_lim : Tendsto (fun K : ℝ => K ^ 2 / (1 + K ^ 3)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun K : ℝ => (1 : ℝ) / K) atTop (𝓝 0))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
      rw [div_le_div_iff₀ (by positivity) hK]
      nlinarith [pow_pos hK 3]
  have hentry_lim : ∀ i j : Fin m, Tendsto (fun K : ℝ => alignCorrMat m K i j) atTop
      (𝓝 (alignedLimitMat m hm1 i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hi0]
        simp only [alignCorrMat, Matrix.diagonal_apply_eq, Fin.val_zero, ↓reduceIte,
          alignedLimitMat, Matrix.single_apply, and_self]
        have ht : Tendsto (fun K : ℝ => ((K / (1 + K) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).comp hσ0_lim
        simpa using ht
      · have hine : (⟨0, by omega⟩ : Fin m) ≠ i := fun h => h0 (congrArg Fin.val h).symm
        simp only [alignCorrMat, Matrix.diagonal_apply_eq, h0, ↓reduceIte,
          alignedLimitMat, Matrix.single_apply, hine, false_and]
        have ht : Tendsto (fun K : ℝ => ((K ^ 2 / (1 + K ^ 3) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hσ1_lim
        simpa using ht
    · have hne : ¬ ((⟨0, by omega⟩ : Fin m) = i ∧ (⟨0, by omega⟩ : Fin m) = j) :=
        fun h => hij (h.1.symm.trans h.2)
      simp only [alignCorrMat, Matrix.diagonal_apply_ne _ hij, alignedLimitMat,
        Matrix.single_apply, hne, ↓reduceIte]
      exact tendsto_const_nhds
  -- `participationDim (alignCorrMat m K) → 1` as `K → ∞`.
  have hPR_lim : Tendsto (fun K : ℝ => participationDim (alignCorrMat m K)) atTop (𝓝 1) := by
    have ha_lim : Tendsto (fun K : ℝ => (K / (1 + K)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
      hσ0_lim.pow 2
    have hb_lim : Tendsto (fun K : ℝ => (K ^ 2 / (1 + K ^ 3)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      hσ1_lim.pow 2
    have hnum : Tendsto (fun K : ℝ =>
        ((K / (1 + K)) ^ 2 + ((m - 1 : ℕ) : ℝ) * (K ^ 2 / (1 + K ^ 3)) ^ 2) ^ 2)
        atTop (𝓝 ((1 ^ 2 + ((m - 1 : ℕ) : ℝ) * 0 ^ 2) ^ 2)) :=
      (ha_lim.add (hb_lim.const_mul _)).pow 2
    have hden : Tendsto (fun K : ℝ =>
        ((K / (1 + K)) ^ 2) ^ 2 + ((m - 1 : ℕ) : ℝ) * ((K ^ 2 / (1 + K ^ 3)) ^ 2) ^ 2)
        atTop (𝓝 ((1 ^ 2) ^ 2 + ((m - 1 : ℕ) : ℝ) * (0 ^ 2) ^ 2)) :=
      (ha_lim.pow 2).add ((hb_lim.pow 2).const_mul _)
    have hquot := hnum.div hden (by norm_num)
    simp only [one_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with K hK
    exact (participationDim_alignCorrMat_pos hm1 hK).symm
  -- 3. Exact interior global maximum at `K = 1` with value `m`.
  have hPR1 : participationDim (alignCorrMat m 1) = (m : ℝ) := by
    rw [participationDim_alignCorrMat_pos hm1 zero_lt_one]
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub hm1
    rw [hm_sub]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp [hm_ne]
    ring
  have hPR1_gt : 1 < participationDim (alignCorrMat m 1) := by
    rw [hPR1]; exact_mod_cast (show 1 < m by omega)
  have hPR_le_m : ∀ K : ℝ, 0 ≤ K →
      participationDim (alignCorrMat m K) ≤ participationDim (alignCorrMat m 1) := by
    intro K hK
    rw [hPR1]
    rcases eq_or_lt_of_le hK with rfl | hKpos
    · rw [hK0_pr]; positivity
    · rw [participationDim_alignCorrMat_pos hm1 hKpos]
      set a := (K / (1 + K)) ^ 2
      set b := (K ^ 2 / (1 + K ^ 3)) ^ 2
      have hdenom_pos : 0 < a ^ 2 + ((m - 1 : ℕ) : ℝ) * b ^ 2 := by positivity
      rw [div_le_iff₀ hdenom_pos]
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub hm1
      rw [hm_sub]
      -- Elementary Cauchy–Schwarz: `(a + (m-1) b)^2 ≤ m (a^2 + (m-1) b^2)`
      -- iff `(m - 1) (a - b)^2 ≥ 0`!
      have hdiff : (m : ℝ) * (a ^ 2 + ((m : ℝ) - 1) * b ^ 2) - (a + ((m : ℝ) - 1) * b) ^ 2 =
          ((m : ℝ) - 1) * (a - b) ^ 2 := by ring
      have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hnn : 0 ≤ ((m : ℝ) - 1) * (a - b) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
  exact ⟨⟨hK0_eq, hK0_rank, hK0_pr⟩, ⟨hlim_rank, hlim_pr, hentry_lim, hPR_lim⟩,
    ⟨hPR1, hPR1_gt, hPR_le_m⟩⟩

end GoldilocksAlignment

end

end Unification.EntanglementSharedStructure

-- Audit coverage: verify every theorem uses only the standard three axioms
-- (`propext`, `Classical.choice`, `Quot.sound`)
#print axioms Unification.EntanglementSharedStructure.flatten_unflatten
#print axioms Unification.EntanglementSharedStructure.unflatten_flatten
#print axioms Unification.EntanglementSharedStructure.trace_mul_conjTranspose_eq_sum_norm_sq
#print axioms Unification.EntanglementSharedStructure.isPureState_iff_sum_norm_sq
#print axioms Unification.EntanglementSharedStructure.isPureState_iff_dotProduct
#print axioms Unification.EntanglementSharedStructure.ne_zero_of_isPureState
#print axioms Unification.EntanglementSharedStructure.pureDensityMat_eq_quantum
#print axioms Unification.EntanglementSharedStructure.pureDensityMat_apply
#print axioms Unification.EntanglementSharedStructure.pureDensityMat_posSemidef
#print axioms Unification.EntanglementSharedStructure.pureDensityMat_trace
#print axioms Unification.EntanglementSharedStructure.partialTraceRight_pureDensityMat
#print axioms Unification.EntanglementSharedStructure.partialTraceLeft_pureDensityMat
#print axioms Unification.EntanglementSharedStructure.pureDensity_coefficients_mat
#print axioms Unification.EntanglementSharedStructure.reducedLeft_coefficients_mat
#print axioms Unification.EntanglementSharedStructure.reducedRight_coefficients_mat
#print axioms Unification.EntanglementSharedStructure.reducedLeft_mat
#print axioms Unification.EntanglementSharedStructure.reducedRight_mat
#print axioms Unification.EntanglementSharedStructure.reducedLeft_eq_partialTraceRight
#print axioms Unification.EntanglementSharedStructure.reducedRight_eq_partialTraceLeft
#print axioms Unification.EntanglementSharedStructure.sharedDim_coefficients
#print axioms Unification.EntanglementSharedStructure.sharedDim_le_min
#print axioms Unification.EntanglementSharedStructure.one_le_sharedDim
#print axioms Unification.EntanglementSharedStructure.reducedLeft_rank_eq_sharedDim
#print axioms Unification.EntanglementSharedStructure.reducedRight_rank_eq_sharedDim
#print axioms Unification.EntanglementSharedStructure.isProductState_eq_quantum
#print axioms Unification.EntanglementSharedStructure.isProductState_coefficients_iff
#print axioms Unification.EntanglementSharedStructure.isProductState_iff_sharedDim_eq_one
#print axioms Unification.EntanglementSharedStructure.vonNeumannEntropy_nonneg
#print axioms Unification.EntanglementSharedStructure.densityMatrix_rank_pos
#print axioms Unification.EntanglementSharedStructure.vonNeumannEntropy_le_log_rank_and_eq_iff
#print axioms Unification.EntanglementSharedStructure.vonNeumannEntropy_reducedLeft_le_log_sharedDim
#print axioms Unification.EntanglementSharedStructure.vonNeumannEntropy_reducedRight_le_log_sharedDim
#print axioms Unification.EntanglementSharedStructure.vonNeumannEntropy_reducedLeft_eq_zero_iff
#print axioms Unification.EntanglementSharedStructure.vonNeumannEntropy_diagonal
#print axioms Unification.EntanglementSharedStructure.maxEntangledMat_isPureState
#print axioms Unification.EntanglementSharedStructure.maxEntangledMat_reducedLeft_mat
#print axioms Unification.EntanglementSharedStructure.maxEntangledMat_sharedDim_and_entropy
#print axioms Unification.EntanglementSharedStructure.unitary_preserves_dotProduct
#print axioms Unification.EntanglementSharedStructure.exists_unitary_mulVec_eq
#print axioms Unification.EntanglementSharedStructure.bipartiteCoeff_isPureState
#print axioms Unification.EntanglementSharedStructure.exists_product_factorisation
#print axioms Unification.EntanglementSharedStructure.exists_max_entangled_factorisation
#print axioms Unification.EntanglementSharedStructure.entanglement_is_cut_relative
#print axioms Unification.EntanglementSharedStructure.posSemidef_eq_zero_of_trace_eq_zero
#print axioms Unification.EntanglementSharedStructure.leftBlock_posSemidef
#print axioms Unification.EntanglementSharedStructure.leftBlock_trace
#print axioms Unification.EntanglementSharedStructure.pinch_fst_eq_sum_kronecker
#print axioms Unification.EntanglementSharedStructure.pinch_fst_isSeparable
#print axioms Unification.EntanglementSharedStructure.exists_two_nonzero_rows_of_two_le_sharedDim
#print axioms Unification.EntanglementSharedStructure.registration_destroys_entanglement_and_pays_landauer
#print axioms Unification.EntanglementSharedStructure.unflatten_kronecker_mulVec
#print axioms Unification.EntanglementSharedStructure.isUnit_det_of_isUnitary
#print axioms Unification.EntanglementSharedStructure.localUnitary_isPureState
#print axioms Unification.EntanglementSharedStructure.localUnitary_sharedDim_and_entropy_invariant
#print axioms Unification.EntanglementSharedStructure.localUnitary_iter_sharedDim_invariant
#print axioms Unification.EntanglementSharedStructure.one_pinch_suffices
#print axioms Unification.EntanglementSharedStructure.countermodel_product_state
#print axioms Unification.EntanglementSharedStructure.countermodel_trivial_factor_a_eq_one
#print axioms Unification.EntanglementSharedStructure.twoQubitPureConcurrence_eq_two_norm_det
#print axioms Unification.EntanglementSharedStructure.twoQubitPureConcurrence_localUnitary_invariant
#print axioms Unification.EntanglementSharedStructure.twoQubitPureConcurrence_eq_zero_iff
#print axioms Unification.EntanglementSharedStructure.twoQubitPureConcurrence_bell
#print axioms Unification.EntanglementSharedStructure.isingCoeff_isPureState
#print axioms Unification.EntanglementSharedStructure.twoQubitPureConcurrence_isingCoeff
#print axioms Unification.EntanglementSharedStructure.dephaseA_posSemidef_and_trace
#print axioms Unification.EntanglementSharedStructure.dephaseB_posSemidef_and_trace
#print axioms Unification.EntanglementSharedStructure.isingDephasedMat_apply
#print axioms Unification.EntanglementSharedStructure.isingDephased_wootters_eigenvalues
#print axioms Unification.EntanglementSharedStructure.goldilocks_two_qubit_env
#print axioms Unification.EntanglementSharedStructure.goldilocks_two_qubit_exact
#print axioms Unification.EntanglementSharedStructure.countermodel_no_dephasing_no_goldilocks
#print axioms Unification.EntanglementSharedStructure.alignment_endpoints_link
#print axioms Unification.EntanglementSharedStructure.participationDim_alignCorrMat_pos
#print axioms Unification.EntanglementSharedStructure.goldilocks_alignment_bubble
