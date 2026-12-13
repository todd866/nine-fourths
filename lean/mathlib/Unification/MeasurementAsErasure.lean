import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Unification.Quantum.PartialTrace
import Unification.RecordRequiresErasure

/-!
# Measurement as Erasure (Finite-Dimensional Block-Diagonalisation Cut)

Formalizes finite-dimensional quantum measurement as block-diagonalisation erasure at a cut
(unitary whole, block cut, and Landauer thermodynamic price):

- **One ontological universe (no separate classical world):** the joint system–pointer evolution
  is a finite-dimensional unitary conjugation `U_meas (ρ ⊗ |b₀⟩⟨b₀|) U_measᴴ` on `ℂ^n ⊗ ℂ^k`,
  which is globally two-sided invertible and changes neither purity nor von Neumann entropy.
- **The cut is a partial trace; measurement is block-diagonalisation:** tracing out the pointer
  register `β` recovers the pinching map `P(ρ) = ∑_b Π_b ρ Π_b` on `ℂ^n`, while tracing out the
  system `ι` recovers the diagonal classical record `diag(p)` carrying the block-label
  distribution `p_b = Tr(Π_b ρ)`.
- **The record is the centre:** block-diagonal matrices form the commutant of the block
  projectors `{Π_b}`, and the centre of the block-diagonal algebra consists precisely of
  block-scalar matrices `∑_b c_b Π_b` (functions of the block label alone).

## Main results

1. **Block-diagonalisation as a cut (Section 1):**
   For any finite basis `ι` partitioned into blocks by `blk : ι → β` and any complex density
   matrix `ρ : DensityMatrix ι` (`PosSemidef`, `trace = 1`):
   - `blockProj` forms a complete family of mutually orthogonal Hermitian projectors (`∑_b Π_b = 1`,
     `Π_b Π_b' = δ_{b,b'} Π_b`).
   - `pinch blk ρ = ∑_b Π_b ρ Π_b` is trace-preserving (`pinch_trace`), idempotent
     (`pinch_idempotent`), preserves Hermiticity and positive semidefiniteness (`pinch_isHermitian`,
     `pinch_posSemidef`), and kills **exactly** the off-block entries (`pinch_apply`,
     `pinch_eq_self_iff`).
   - `center_of_blockDiagonal_iff`: the centre of the block-diagonal subalgebra consists exactly of
     block-scalar matrices `∑_b c_b Π_b`.
   - `partialTraceRight_measurementDilation` and `partialTraceLeft_measurementDilation`: the cut
     is literally a partial trace of a single unitary interaction `measurementUnitary blk b₀` on
     `ι × β` (no separate classical world).
   - `blockDist blk ρ : Landauer.ProbDist β` extracts the block-label probability distribution
     `p_b = Re Tr(Π_b ρ)` (with `((blockDist blk ρ).prob b : ℂ) = Tr(Π_b ρ)`).

2. **Erasure content — off-block alternatives, purity / Rényi-2, AND exact von Neumann entropy
   (Section 2):**
   - `offBlock blk ρ = ρ - pinch blk ρ` captures the discarded off-block coherences/alternatives,
     with Hilbert–Schmidt weight `offBlockNormSq blk ρ = ∑_{blk i ≠ blk j} ‖ρ i j‖²`.
   - **Purity / Rényi-2 Pythagorean law (`purity_eq_pinch_add_offBlock`, `purity_pinch_le`,
     `purity_pinch_lt_iff`, `renyi2Entropy_pinch_ge`, `renyi2Entropy_pinch_gt_iff`):**
     `Tr(ρ²) = Tr(P(ρ)²) + ∑_{blk i ≠ blk j} ‖ρ i j‖²`, so `Tr(P(ρ)²) ≤ Tr(ρ²)` (and
     `S₂(ρ) ≤ S₂(P(ρ))`) with strict inequality **if and only if** some off-block entry is nonzero.
   - **Exact von Neumann entropy (`vonNeumann_pinch_sub_eq_relEnt`, `vonNeumann_pinch_ge`,
     `vonNeumann_pinch_eq_iff`, `vonNeumann_pinch_gt_iff`):**
     proved directly over Mathlib `Matrix.IsHermitian.spectral_theorem` + `InformationTheory.klFun`
     (`quantumRelEnt_nonneg_and_eq_zero_iff` + `commutes_spectralMap_of_commutes`):
     `S(P(ρ)) - S(ρ) = D(ρ ‖ P(ρ)) ≥ 0`, with strict increase `S(ρ) < S(P(ρ))`
     **if and only if** some off-block entry of `ρ` is nonzero.

3. **Thermodynamic price via `Unification.RecordRequiresErasure` (Section 3):**
   - `blockRecord_average_heat_ge`: recording a block label in a full (no native blank) register
     carrying the label distribution `p = blockDist blk ρ` costs at least
     `k_B T ln 2 · H₂(p)` on average (both via reset-then-write and direct clean overwrite from
     `RecordRequiresErasure.write_free_only_onto_blank` / `CleanRecordRun` /
     `DirectCleanRecordRun`), strictly positive whenever `p` is non-degenerate (`no_native_blank`).
   - `blockRecord_universal_register_heat_ge`: any full register `M` that must cleanly accept
     every block outcome (`enc : β → M` injective, `2 ≤ |β| = k`) pays at least
     `k_B T ln 2 · log₂ k` per write (both via `RecordRequiresErasure.record_requires_erasure` /
     `CleanWriteBridge` and directly via `RecordRequiresErasure.clean_record_process_heat_ge`).

4. **Collision link ("codes form from collisions") & `TimeFromReversibleWhole.forced_erasure`
   (Section 4):**
   - Pinching onto `k < n` blocks (`Fintype.card β < Fintype.card ι`) is a many-to-one map on pure
     basis states `basisState i = |i⟩⟨i|`: forced collisions (`basisState_collision_of_card_lt`),
     no left inverse, and quantitative pigeonhole (`exists_block_merged_alternatives_ge`) giving a
     block merging `m ≥ n / k` basis states (`log₂ n - log₂ k ≤ log₂ m`).
   - Connecting to `TimeFromReversibleWhole`: `measurementCut microObs blk` is a clean-record
     `FiniteCut` whose first-step clock advance (when all `n` basis states are realized and
     `k ≤ n`) is `cutTime W C 1 = log₂(n / k)` (and `= log₂ m` for uniform block size `m`), and
     on the bilateral shift `movingSurfaceWhole ι` satisfies `RichHistory` and invokes
     `TimeFromReversibleWhole.forced_erasure`, `erased_goes_to_whole`, and `landauer_per_merge`.

5. **Countermodels (Section 5):**
   - **Countermodel 1 (`countermodel_diagonal_k_eq_n`):** `k = n` (`blk = id : Fin n → Fin n`)
     with `ρ` already diagonal ⇒ zero off-block discard (`offBlock = 0`), zero purity/Rényi-2/von
     Neumann entropy increase, zero first-step clock advance (`cutTime = 0`), and explicit
     zero-heat (`heat = 0`) processes (identity transition for any diagonal `ρ`, and zero-heat
     clean write onto a blank for any pure basis state).
   - **Countermodel 2 (`countermodel_unitary_no_cut`):** unitary conjugation `ρ ↦ U ρ Uᴴ` (no
     cut) is two-sided invertible and preserves purity, Rényi-2 entropy, and von Neumann entropy
     exactly (`S(U ρ Uᴴ) = S(ρ)`). Applied to `measurementUnitary blk b₀`, the global
     system–pointer state has zero entropy change until the partial-trace cut is taken.

Scope: finite-dimensional complex matrices only (`[Fintype ι] [DecidableEq ι]`). Every theorem
concerns finite cuts and their records.
-/

namespace Unification.MeasurementAsErasure

open Matrix Finset Filter
open scoped BigOperators ComplexOrder MatrixOrder Kronecker

noncomputable section

/-! ## Section 1: Block-Diagonalisation as a Cut -/

section BlockPinching

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- A finite-dimensional complex density matrix on `ℂ^ι`: positive semidefinite with unit trace. -/
@[ext]
structure DensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying complex matrix `ρ`. -/
  mat : Matrix ι ι ℂ
  /-- Positivity `ρ ≥ 0` (which also implies `ρ.IsHermitian`). -/
  posSemidef : mat.PosSemidef
  /-- Normalization `Tr(ρ) = 1`. -/
  trace_eq_one : mat.trace = 1

namespace DensityMatrix

/-- Every density matrix is Hermitian. -/
theorem isHermitian (ρ : DensityMatrix ι) : ρ.mat.IsHermitian :=
  ρ.posSemidef.isHermitian

/-- Diagonal entries of a density matrix are real and nonnegative. -/
theorem diag_nonneg_re (ρ : DensityMatrix ι) (i : ι) :
    0 ≤ (ρ.mat i i).re ∧ (ρ.mat i i).im = 0 := by
  have h := ρ.posSemidef.diag_nonneg (i := i)
  have hre := (Complex.nonneg_iff.mp h).1
  have him := (Complex.nonneg_iff.mp h).2
  exact ⟨hre, him.symm⟩

/-- Diagonal entry equals the coercion of its real part. -/
theorem diag_eq_ofReal (ρ : DensityMatrix ι) (i : ι) :
    ((ρ.mat i i).re : ℂ) = ρ.mat i i := by
  apply Complex.ext
  · simp
  · simp [(ρ.diag_nonneg_re i).2]

/-- The eigenvalues of a density matrix sum to `1`. -/
theorem sum_eigenvalues_eq_one (ρ : DensityMatrix ι) :
    ∑ i : ι, ρ.isHermitian.eigenvalues i = 1 := by
  have h := ρ.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_eq_one] at h
  have hre := congrArg Complex.re h
  simpa [Complex.re_sum] using hre.symm

end DensityMatrix

/-- Orthogonal block projector `Π_b` projecting onto the basis elements with label `blk i = b`. -/
def blockProj (blk : ι → β) (b : β) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if blk i = b then (1 : ℂ) else 0

omit [Fintype ι] [Fintype β] in
@[simp]
theorem blockProj_apply (blk : ι → β) (b : β) (i j : ι) :
    blockProj blk b i j = if i = j then (if blk i = b then 1 else 0) else 0 := by
  simp [blockProj, Matrix.diagonal_apply]

omit [Fintype ι] [Fintype β] in
/-- Each block projector is Hermitian (`Π_bᴴ = Π_b`). -/
theorem blockProj_isHermitian (blk : ι → β) (b : β) : (blockProj blk b).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, blockProj_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hb : blk i = b <;> simp [hb]
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

omit [Fintype ι] [Fintype β] in
@[simp]
theorem blockProj_conjTranspose (blk : ι → β) (b : β) :
    (blockProj blk b)ᴴ = blockProj blk b :=
  (blockProj_isHermitian blk b).eq

omit [Fintype β] in
/-- Block projectors are mutually orthogonal and idempotent: `Π_{b₁} Π_{b₂} = δ_{b₁,b₂} Π_{b₁}`. -/
theorem blockProj_mul (blk : ι → β) (b₁ b₂ : β) :
    blockProj blk b₁ * blockProj blk b₂ = if b₁ = b₂ then blockProj blk b₁ else 0 := by
  ext i j
  simp only [blockProj, Matrix.diagonal_mul_diagonal]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte, Matrix.diagonal_apply]
    split_ifs <;> simp
  · simp only [hb, ↓reduceIte, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : blk i = b₁
      · simp [h1, hb]
      · simp [h1]
    · simp [hij]

omit [Fintype β] in
@[simp]
theorem blockProj_mul_same (blk : ι → β) (b : β) :
    blockProj blk b * blockProj blk b = blockProj blk b := by
  simp [blockProj_mul]

omit [Fintype β] in
theorem blockProj_mul_ne (blk : ι → β) {b₁ b₂ : β} (h : b₁ ≠ b₂) :
    blockProj blk b₁ * blockProj blk b₂ = 0 := by
  simp [blockProj_mul, h]

omit [Fintype ι] in
/-- Resolution of the identity: `∑_b Π_b = 1`. -/
theorem sum_blockProj (blk : ι → β) :
    ∑ b : β, blockProj blk b = (1 : Matrix ι ι ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, blockProj_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

omit [Fintype ι] [Fintype β] in
/-- Every block projector is positive semidefinite. -/
theorem blockProj_posSemidef (blk : ι → β) (b : β) :
    (blockProj blk b).PosSemidef := by
  rw [blockProj, Matrix.posSemidef_diagonal_iff]
  intro i
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- **Pinching (block-diagonalisation) map** `P(ρ) = ∑_b Π_b ρ Π_b`. -/
def pinch (blk : ι → β) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ b : β, blockProj blk b * ρ * blockProj blk b

/-- Entrywise characterization of pinching: `P(ρ)_{ij} = ρ_{ij}` if `blk i = blk j`, else `0`. -/
theorem pinch_apply (blk : ι → β) (ρ : Matrix ι ι ℂ) (i j : ι) :
    pinch blk ρ i j = if blk i = blk j then ρ i j else 0 := by
  unfold pinch
  rw [Matrix.sum_apply]
  have hterm : ∀ b : β,
      (blockProj blk b * ρ * blockProj blk b) i j =
        if blk i = b ∧ blk j = b then ρ i j else 0 := by
    intro b
    simp only [blockProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : blk i = b <;> by_cases hj : blk j = b <;> simp [hi, hj]
  simp_rw [hterm]
  by_cases h : blk i = blk j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    rw [Finset.sum_eq_single (blk i)]
    · simp [h]
    · intro b _ hb
      have : ¬ (blk i = b ∧ blk j = b) := fun h1 => hb h1.1.symm
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬ (blk i = b ∧ blk j = b) := fun h1 => h (h1.1.trans h1.2.symm)
    simp [this]

/-- Pinching kills every off-block entry (`blk i ≠ blk j`). -/
theorem pinch_kills_offBlock (blk : ι → β) (ρ : Matrix ι ι ℂ) {i j : ι} (h : blk i ≠ blk j) :
    pinch blk ρ i j = 0 := by
  simp [pinch_apply, h]

/-- Pinching preserves every within-block entry (`blk i = blk j`). -/
theorem pinch_preserves_inBlock (blk : ι → β) (ρ : Matrix ι ι ℂ) {i j : ι} (h : blk i = blk j) :
    pinch blk ρ i j = ρ i j := by
  simp [pinch_apply, h]

/-- Pinching is trace-preserving: `Tr(P(ρ)) = Tr(ρ)`. -/
theorem pinch_trace (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    (pinch blk ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pinch_apply]

/-- Pinching is idempotent: `P(P(ρ)) = P(ρ)`. -/
theorem pinch_idempotent (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    pinch blk (pinch blk ρ) = pinch blk ρ := by
  ext i j
  rw [pinch_apply, pinch_apply]
  split_ifs <;> rfl

/-- Pinching is additive. -/
theorem pinch_add (blk : ι → β) (A B : Matrix ι ι ℂ) :
    pinch blk (A + B) = pinch blk A + pinch blk B := by
  ext i j
  simp only [Matrix.add_apply, pinch_apply]
  split_ifs <;> simp

/-- Pinching is homogeneous under scalar multiplication. -/
theorem pinch_smul (blk : ι → β) (c : ℂ) (A : Matrix ι ι ℂ) :
    pinch blk (c • A) = c • pinch blk A := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, pinch_apply]
  split_ifs <;> simp

/-- Pinching preserves Hermiticity. -/
theorem pinch_isHermitian (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    (pinch blk ρ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, pinch_apply]
  by_cases h : blk i = blk j
  · have h' : blk j = blk i := h.symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    simpa [conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  · have h' : blk j ≠ blk i := Ne.symm h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

/-- Pinching preserves positive semidefiniteness (each Kraus term `Π_b ρ Π_bᴴ` is PSD). -/
theorem pinch_posSemidef (blk : ι → β) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (pinch blk ρ).PosSemidef := by
  unfold pinch
  refine Finset.sum_induction (fun b => blockProj blk b * ρ * blockProj blk b)
    (fun M => M.PosSemidef) (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun b _ => ?_
  simpa only [blockProj_conjTranspose] using hρ.mul_mul_conjTranspose_same (blockProj blk b)

/-- Pinching maps density matrices to density matrices. -/
def pinchDensity (blk : ι → β) (ρ : DensityMatrix ι) : DensityMatrix ι where
  mat := pinch blk ρ.mat
  posSemidef := pinch_posSemidef blk ρ.posSemidef
  trace_eq_one := by rw [pinch_trace, ρ.trace_eq_one]

@[simp]
theorem pinchDensity_mat (blk : ι → β) (ρ : DensityMatrix ι) :
    (pinchDensity blk ρ).mat = pinch blk ρ.mat := rfl

/-- A matrix `A` is **block-diagonal** with respect to `blk` iff all off-block entries vanish. -/
def IsBlockDiagonal (blk : ι → β) (A : Matrix ι ι ℂ) : Prop :=
  ∀ i j : ι, blk i ≠ blk j → A i j = 0

/-- `P(A) = A` if and only if `A` is block-diagonal. -/
theorem pinch_eq_self_iff (blk : ι → β) (A : Matrix ι ι ℂ) :
    pinch blk A = A ↔ IsBlockDiagonal blk A := by
  constructor
  · intro h i j hij
    have he := congrFun (congrFun h i) j
    simp only [pinch_apply, hij, ↓reduceIte] at he
    exact he.symm
  · intro h
    ext i j
    rw [pinch_apply]
    by_cases hij : blk i = blk j
    · simp only [hij, ↓reduceIte]
    · simp only [hij, ↓reduceIte, h i j hij]

/-- Every pinched matrix is block-diagonal. -/
theorem pinch_isBlockDiagonal (blk : ι → β) (A : Matrix ι ι ℂ) :
    IsBlockDiagonal blk (pinch blk A) :=
  (pinch_eq_self_iff blk (pinch blk A)).mp (pinch_idempotent blk A)

omit [Fintype β] in
/-- Block-diagonal matrices are precisely the commutant of the block projectors `{Π_b}`. -/
theorem isBlockDiagonal_iff_commutes_blockProj (blk : ι → β) (A : Matrix ι ι ℂ) :
    IsBlockDiagonal blk A ↔ ∀ b : β, blockProj blk b * A = A * blockProj blk b := by
  constructor
  · intro h b
    ext i j
    simp only [blockProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : blk i = b <;> by_cases hj : blk j = b
    · simp [hi, hj]
    · have hij : blk i ≠ blk j := by intro heq; exact hj (heq ▸ hi)
      simp [hi, hj, h i j hij]
    · have hij : blk i ≠ blk j := by intro heq; exact hi (heq.symm ▸ hj)
      simp [hi, hj, h i j hij]
    · simp [hi, hj]
  · intro h i j hij
    have he := congrFun (congrFun (h (blk i)) i) j
    simp only [blockProj, Matrix.diagonal_mul, Matrix.mul_diagonal, ↓reduceIte, one_mul] at he
    have hji : blk j ≠ blk i := Ne.symm hij
    simpa [hji] using he

/-- **The record is the centre:** a matrix `Z` commutes with every block-diagonal matrix
**if and only if** `Z` is a linear combination of the block projectors `∑_b c_b Π_b`
(a scalar on each block, determined solely by the block label `b : β`). -/
theorem center_of_blockDiagonal_iff (blk : ι → β) (Z : Matrix ι ι ℂ) :
    (∀ A : Matrix ι ι ℂ, IsBlockDiagonal blk A → Z * A = A * Z) ↔
      ∃ c : β → ℂ, Z = ∑ b : β, c b • blockProj blk b := by
  constructor
  · intro hComm
    have hdiag : ∀ i j : ι, i ≠ j → Z i j = 0 := by
      intro i j hij
      have hE : IsBlockDiagonal blk (Matrix.single i i (1 : ℂ)) := by
        intro p q hpq
        simp only [Matrix.single_apply]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          exact absurd rfl hpq
        · rfl
      have he := congrFun (congrFun (hComm _ hE) i) j
      simp only [Matrix.mul_apply, Matrix.single_apply] at he
      have hL : (∑ k : ι, Z i k * (if i = k ∧ i = j then (1 : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hij]
      have hR : (∑ k : ι, (if True ∧ i = k then (1 : ℂ) else 0) * Z k j) = Z i j := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [hL, hR] at he
      exact he.symm
    have hconst : ∀ i j : ι, blk i = blk j → Z i i = Z j j := by
      intro i j hblk
      have hE : IsBlockDiagonal blk (Matrix.single i j (1 : ℂ)) := by
        intro p q hpq
        simp only [Matrix.single_apply]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          exact absurd hblk hpq
        · rfl
      have he := congrFun (congrFun (hComm _ hE) i) j
      simp only [Matrix.mul_apply, Matrix.single_apply] at he
      have hL : (∑ k : ι, Z i k * (if i = k ∧ True then (1 : ℂ) else 0)) = Z i i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      have hR : (∑ k : ι, (if True ∧ j = k then (1 : ℂ) else 0) * Z k j) = Z j j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hL, hR] at he
      exact he
    classical
    refine ⟨fun b => if h : ∃ i : ι, blk i = b then Z h.choose h.choose else 0, ?_⟩
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockProj_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single (blk i)]
      · have hex : ∃ k : ι, blk k = blk i := ⟨i, rfl⟩
        simp only [↓reduceIte, mul_one, hex, ↓reduceDIte]
        exact hconst i hex.choose hex.choose_spec.symm
      · intro b _ hb
        have : blk i ≠ b := Ne.symm hb
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [hdiag i j hij]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hij]
  · rintro ⟨c, rfl⟩ A hA
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul,
      (isBlockDiagonal_iff_commutes_blockProj blk A).mp hA b]

/-! ### Partial-Trace Realisation (One Ontological Universe: No Separate Classical World) -/

-- Expand the canonical definition once so `simp only [partialTraceRight]` and
-- `simp only [partialTraceLeft]` still expose the matrix sums.
/-- Partial trace over the right factor `B` of a bipartite matrix on `A × B`. -/
def partialTraceRight {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  delta% Quantum.partialTraceRight ρ

/-- Tracing out `B` gives the canonical marginal on `A`. -/
theorem partialTraceRight_eq_quantum {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight ρ = Quantum.partialTraceRight ρ := rfl

/-- Partial trace over the left factor `A` of a bipartite matrix on `A × B`. -/
def partialTraceLeft {A B : Type*} [Fintype A]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  delta% Quantum.partialTraceLeft ρ

/-- Tracing out `A` gives the canonical marginal on `B`. -/
theorem partialTraceLeft_eq_quantum {A B : Type*} [Fintype A]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft ρ = Quantum.partialTraceLeft ρ := rfl

/-- Controlled pointer swap `(i, b) ↦ (i, swap b₀ (blk i) b)` on the joint system–pointer basis
`ι × β`. It is a bijection (in fact an involution), requiring no group structure on `β`. -/
def measurementPerm (blk : ι → β) (b₀ : β) : Equiv.Perm (ι × β) where
  toFun p := (p.1, Equiv.swap b₀ (blk p.1) p.2)
  invFun p := (p.1, Equiv.swap b₀ (blk p.1) p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Unitary measurement-coupling matrix `U_meas` on `ℂ^(ι × β)` implementing
`|i, b⟩ ↦ |i, swap b₀ (blk i) b⟩` inside a single quantum universe. -/
def measurementUnitary (blk : ι → β) (b₀ : β) : Matrix (ι × β) (ι × β) ℂ :=
  Matrix.of fun p q => if p = measurementPerm blk b₀ q then (1 : ℂ) else 0

omit [Fintype ι] [Fintype β] in
/-- `measurementUnitary` is Hermitian (since `measurementPerm` is an involution). -/
theorem measurementUnitary_conjTranspose (blk : ι → β) (b₀ : β) :
    (measurementUnitary blk b₀)ᴴ = measurementUnitary blk b₀ := by
  ext p q
  simp only [conjTranspose_apply, measurementUnitary, Matrix.of_apply]
  have hiff : q = measurementPerm blk b₀ p ↔ p = measurementPerm blk b₀ q := by
    constructor
    · intro h
      have := congrArg (measurementPerm blk b₀) h
      simpa [measurementPerm] using this.symm
    · intro h
      have := congrArg (measurementPerm blk b₀) h
      simpa [measurementPerm] using this.symm
  by_cases h1 : q = measurementPerm blk b₀ p
  · have h2 : p = measurementPerm blk b₀ q := hiff.mp h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), star_one]
  · have h2 : p ≠ measurementPerm blk b₀ q := mt hiff.mpr h1
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      star_zero]

/-- `measurementUnitary` is unitary: `U * Uᴴ = 1` and `Uᴴ * U = 1`. -/
theorem measurementUnitary_isUnitary (blk : ι → β) (b₀ : β) :
    measurementUnitary blk b₀ * (measurementUnitary blk b₀)ᴴ = 1 ∧
    (measurementUnitary blk b₀)ᴴ * measurementUnitary blk b₀ = 1 := by
  have h1 : measurementUnitary blk b₀ * (measurementUnitary blk b₀)ᴴ = 1 := by
    rw [measurementUnitary_conjTranspose]
    ext p q
    simp only [Matrix.mul_apply, measurementUnitary, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (measurementPerm blk b₀ p)]
    · have hinv : measurementPerm blk b₀ (measurementPerm blk b₀ p) = p := by
        simp [measurementPerm]
      by_cases hpq : p = q
      · subst hpq
        simp [hinv]
      · have hne : measurementPerm blk b₀ p ≠ measurementPerm blk b₀ q :=
          fun h => hpq ((measurementPerm blk b₀).injective h)
        simp [hinv, hpq, hne]
    · intro r _ hr
      have hne : p ≠ measurementPerm blk b₀ r := by
        intro h
        apply hr
        have := congrArg (measurementPerm blk b₀) h
        simpa [measurementPerm] using this.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨h1, ?_⟩
  rw [measurementUnitary_conjTranspose] at h1 ⊢
  exact h1

/-- Initial joint system–pointer state `ρ ⊗ |b₀⟩⟨b₀|` on `ι × β`. -/
def initialJointState (ρ : Matrix ι ι ℂ) (b₀ : β) : Matrix (ι × β) (ι × β) ℂ :=
  ρ ⊗ₖ Matrix.single b₀ b₀ (1 : ℂ)

/-- Isometric embedding `ι → ι × β` onto slice `b₀`, witnessing `ρ ⊗ |b₀⟩⟨b₀| = E ρ Eᴴ`. -/
private def sliceEmbed (b₀ : β) : Matrix (ι × β) ι ℂ :=
  Matrix.of fun p j => if p.1 = j ∧ p.2 = b₀ then (1 : ℂ) else 0

omit [Fintype β] in
/-- `initialJointState ρ b₀` is `E * ρ * Eᴴ`, hence positive semidefinite whenever `ρ` is. -/
theorem initialJointState_posSemidef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (b₀ : β) :
    (initialJointState ρ b₀).PosSemidef := by
  have heq : initialJointState ρ b₀ = sliceEmbed b₀ * ρ * (sliceEmbed b₀)ᴴ := by
    ext ⟨i, b₁⟩ ⟨j, b₂⟩
    simp only [initialJointState, Matrix.kroneckerMap_apply, Matrix.single_apply,
      Matrix.mul_apply, sliceEmbed, Matrix.of_apply, conjTranspose_apply]
    have hL : ∀ l : ι,
        (∑ k : ι, (if i = k ∧ b₁ = b₀ then (1 : ℂ) else 0) * ρ k l) =
          if b₁ = b₀ then ρ i l else 0 := by
      intro l
      rw [Finset.sum_eq_single i]
      · by_cases h1 : b₁ = b₀ <;> simp [h1]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    simp_rw [hL]
    rw [Finset.sum_eq_single j]
    · by_cases h1 : b₁ = b₀
      · subst h1
        by_cases h2 : b₂ = b₁
        · subst h2; simp
        · simp [h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
    · intro l _ hl; simp [Ne.symm hl]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [heq]
  exact hρ.mul_mul_conjTranspose_same (sliceEmbed b₀)

omit [DecidableEq ι] in
/-- `initialJointState ρ b₀` has the same trace as `ρ`. -/
theorem initialJointState_trace (ρ : Matrix ι ι ℂ) (b₀ : β) :
    (initialJointState ρ b₀).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, initialJointState, Matrix.kroneckerMap_apply,
    Matrix.single_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hmem; exact absurd (Finset.mem_univ b₀) hmem

/-- `initialJointState` on a `DensityMatrix ι` is a `DensityMatrix (ι × β)`. -/
def initialJointDensity (ρ : DensityMatrix ι) (b₀ : β) : DensityMatrix (ι × β) where
  mat := initialJointState ρ.mat b₀
  posSemidef := initialJointState_posSemidef ρ.posSemidef b₀
  trace_eq_one := by rw [initialJointState_trace, ρ.trace_eq_one]

/-- Post-interaction global joint state `U_meas (ρ ⊗ |b₀⟩⟨b₀|) U_measᴴ` on `ι × β` (before any cut). -/
def measurementDilation (blk : ι → β) (b₀ : β) (ρ : Matrix ι ι ℂ) :
    Matrix (ι × β) (ι × β) ℂ :=
  measurementUnitary blk b₀ * initialJointState ρ b₀ * (measurementUnitary blk b₀)ᴴ

/-- Entrywise formula for `measurementDilation`: correlates each basis element `i` with pointer
state `blk i` without discarding any coherence globally. -/
theorem measurementDilation_apply (blk : ι → β) (b₀ : β) (ρ : Matrix ι ι ℂ)
    (i j : ι) (b₁ b₂ : β) :
    measurementDilation blk b₀ ρ (i, b₁) (j, b₂) =
      if b₁ = blk i ∧ b₂ = blk j then ρ i j else 0 := by
  unfold measurementDilation initialJointState
  rw [measurementUnitary_conjTranspose]
  simp only [Matrix.mul_apply, measurementUnitary, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.single_apply]
  have hL : ∀ p : ι × β,
      (∑ x : ι × β, (if (i, b₁) = measurementPerm blk b₀ x then (1 : ℂ) else 0) *
        (ρ x.1 p.1 * if b₀ = x.2 ∧ b₀ = p.2 then 1 else 0)) =
      if b₁ = blk i ∧ b₀ = p.2 then ρ i p.1 else 0 := by
    intro p
    rw [Finset.sum_eq_single (measurementPerm blk b₀ (i, b₁))]
    · have hinv : (if (i, b₁) = measurementPerm blk b₀ (measurementPerm blk b₀ (i, b₁))
          then (1 : ℂ) else 0) = 1 := by simp [measurementPerm]
      rw [hinv, one_mul]
      dsimp only [measurementPerm, Equiv.coe_fn_mk]
      have hswap : b₀ = Equiv.swap b₀ (blk i) b₁ ↔ b₁ = blk i := by
        constructor
        · intro h
          have := congrArg (Equiv.swap b₀ (blk i)) h
          simpa using this.symm
        · intro h
          subst h
          simp
      by_cases hA : b₁ = blk i ∧ b₀ = p.2
      · have hB : b₀ = Equiv.swap b₀ (blk i) b₁ ∧ b₀ = p.2 := ⟨hswap.mpr hA.1, hA.2⟩
        split_ifs
        convert mul_one (ρ i p.1)
        exact ite_eq_left_iff.mpr fun h => absurd hB h
      · have hB : ¬ (b₀ = Equiv.swap b₀ (blk i) b₁ ∧ b₀ = p.2) :=
          fun h => hA ⟨hswap.mp h.1, h.2⟩
        split_ifs
        convert mul_zero (ρ i p.1)
        exact ite_eq_right_iff.mpr fun h => absurd h hB
    · intro x _ hx
      have hne : (i, b₁) ≠ measurementPerm blk b₀ x := by
        intro h
        apply hx
        have := congrArg (measurementPerm blk b₀) h
        simpa [measurementPerm] using this.symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hL]
  rw [Finset.sum_eq_single (measurementPerm blk b₀ (j, b₂))]
  · simp only [↓reduceIte, mul_one, measurementPerm, Equiv.coe_fn_mk]
    have hswap : b₀ = Equiv.swap b₀ (blk j) b₂ ↔ b₂ = blk j := by
      constructor
      · intro h
        have := congrArg (Equiv.swap b₀ (blk j)) h
        simpa using this.symm
      · intro h
        subst h
        simp
    by_cases h1 : b₁ = blk i <;> by_cases h2 : b₂ = blk j <;> simp [hswap, h1, h2]
  · intro x _ hx
    simp [hx]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **The cut is a partial trace (system marginal):** tracing out the pointer register `β` from
the unitary joint state `measurementDilation blk b₀ ρ` yields **exact block-diagonalisation**
`pinch blk ρ`. -/
theorem partialTraceRight_measurementDilation (blk : ι → β) (b₀ : β) (ρ : Matrix ι ι ℂ) :
    partialTraceRight (measurementDilation blk b₀ ρ) = pinch blk ρ := by
  ext i j
  simp only [partialTraceRight, Matrix.of_apply, measurementDilation_apply, pinch_apply]
  by_cases h : blk i = blk j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    rw [Finset.sum_eq_single (blk i)]
    · simp [h]
    · intro b _ hb
      have : ¬ (b = blk i ∧ b = blk j) := fun h1 => hb h1.1
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬ (b = blk i ∧ b = blk j) := fun h1 => h (h1.1.symm.trans h1.2)
    simp [this]

/-- **The record is the pointer marginal:** tracing out the system `ι` from
`measurementDilation blk b₀ ρ` yields the diagonal classical matrix carrying the exact block
probabilities `p_b = Tr(Π_b ρ)`. -/
theorem partialTraceLeft_measurementDilation (blk : ι → β) (b₀ : β) (ρ : Matrix ι ι ℂ) :
    partialTraceLeft (measurementDilation blk b₀ ρ) =
      Matrix.diagonal (fun b : β => (blockProj blk b * ρ).trace) := by
  ext b₁ b₂
  simp only [partialTraceLeft, Matrix.of_apply, measurementDilation_apply, Matrix.diagonal_apply]
  by_cases hb : b₁ = b₂
  · subst hb
    simp only [↓reduceIte, Matrix.trace, Matrix.diag, blockProj, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : blk i = b₁
    · simp [h]
    · have h' : b₁ ≠ blk i := Ne.symm h
      simp [h, h']
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ (b₁ = blk i ∧ b₂ = blk i) := fun h1 => hb (h1.1.trans h1.2.symm)
    simp [this]

/-! ### Block Label Record Distribution `p_b = Tr(Π_b ρ)` -/

omit [Fintype β] in
/-- Trace formula for a block probability: `Tr(Π_b ρ) = ∑_{blk i = b} ρ_{ii}`. -/
theorem trace_blockProj_mul (blk : ι → β) (ρ : Matrix ι ι ℂ) (b : β) :
    (blockProj blk b * ρ).trace = ∑ i : ι, if blk i = b then ρ i i else 0 := by
  simp only [Matrix.trace, Matrix.diag, blockProj, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [Fintype β] in
/-- `Tr(Π_b ρ) = Tr(Π_b ρ Π_b)`. -/
theorem trace_blockProj_mul_eq_sandwich (blk : ι → β) (ρ : Matrix ι ι ℂ) (b : β) :
    (blockProj blk b * ρ).trace = (blockProj blk b * ρ * blockProj blk b).trace := by
  rw [Matrix.trace_mul_comm (blockProj blk b * ρ) (blockProj blk b), ← Matrix.mul_assoc,
    blockProj_mul_same]

omit [Fintype β] in
/-- For a density matrix `ρ`, `Tr(Π_b ρ)` is real and nonnegative. -/
theorem trace_blockProj_mul_nonneg (blk : ι → β) (ρ : DensityMatrix ι) (b : β) :
    0 ≤ ((blockProj blk b * ρ.mat).trace).re ∧
      ((blockProj blk b * ρ.mat).trace).im = 0 := by
  rw [trace_blockProj_mul, Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact (ρ.diag_nonneg_re i).1
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · exact (ρ.diag_nonneg_re i).2
    · simp

/-- **The block-label record distribution** `p_b = Tr(Π_b ρ)` as a `Landauer.ProbDist β`. -/
def blockDist (blk : ι → β) (ρ : DensityMatrix ι) : Landauer.ProbDist β where
  prob b := ((blockProj blk b * ρ.mat).trace).re
  nonneg b := (trace_blockProj_mul_nonneg blk ρ b).1
  sum_eq_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, sum_blockProj, Matrix.one_mul,
      ρ.trace_eq_one]
    simp

@[simp]
theorem blockDist_prob (blk : ι → β) (ρ : DensityMatrix ι) (b : β) :
    (blockDist blk ρ).prob b = ((blockProj blk b * ρ.mat).trace).re := rfl

/-- Complex trace `Tr(Π_b ρ)` equals the real coercion of `(blockDist blk ρ).prob b`. -/
theorem blockDist_prob_ofReal (blk : ι → β) (ρ : DensityMatrix ι) (b : β) :
    (((blockDist blk ρ).prob b : ℝ) : ℂ) = (blockProj blk b * ρ.mat).trace := by
  apply Complex.ext
  · simp
  · simp [(trace_blockProj_mul_nonneg blk ρ b).2]

/-- Pinching leaves the block-label record distribution unchanged. -/
theorem blockDist_pinch (blk : ι → β) (ρ : DensityMatrix ι) :
    blockDist blk (pinchDensity blk ρ) = blockDist blk ρ := by
  ext b
  simp only [blockDist_prob, pinchDensity_mat, trace_blockProj_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pinch_apply]

/-- **Section 1 Summary (`block_diagonalisation_as_cut`):**
For a density matrix `ρ` on `ℂ^ι` and a block partition `blk : ι → β` (with any pointer anchor
`b₀ : β`), the pinching map `P(ρ) = ∑_b Π_b ρ Π_b`:
1. is trace-preserving, idempotent, preserves positivity, and kills exactly the off-block entries;
2. arises as the partial trace over `β` of a single unitary interaction `measurementUnitary blk b₀`
   on `ι × β`;
3. leaves the classical block-label record `p_b = Tr(Π_b ρ)` in the pointer marginal and in the
   centre of the block-diagonal algebra. -/
theorem block_diagonalisation_as_cut (blk : ι → β) (b₀ : β) (ρ : DensityMatrix ι) :
    (pinch blk ρ.mat).trace = ρ.mat.trace ∧
    pinch blk (pinch blk ρ.mat) = pinch blk ρ.mat ∧
    (pinch blk ρ.mat).PosSemidef ∧
    (∀ i j : ι, pinch blk ρ.mat i j = if blk i = blk j then ρ.mat i j else 0) ∧
    partialTraceRight (measurementDilation blk b₀ ρ.mat) = pinch blk ρ.mat ∧
    partialTraceLeft (measurementDilation blk b₀ ρ.mat) =
      Matrix.diagonal (fun b : β => ((blockDist blk ρ).prob b : ℂ)) := by
  refine ⟨pinch_trace blk ρ.mat, pinch_idempotent blk ρ.mat, pinch_posSemidef blk ρ.posSemidef,
    pinch_apply blk ρ.mat, partialTraceRight_measurementDilation blk b₀ ρ.mat, ?_⟩
  rw [partialTraceLeft_measurementDilation]
  congr 1
  ext b
  exact (blockDist_prob_ofReal blk ρ b).symm

end BlockPinching

/-! ## Section 2: Erasure Content (Off-Block Alternatives, Purity / Rényi-2, and Von Neumann Entropy) -/

section ErasureContent

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The **off-block alternatives** discarded by pinching: `Δ_off(ρ) = ρ - P(ρ)`. -/
def offBlock (blk : ι → β) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ρ - pinch blk ρ

@[simp]
theorem offBlock_apply (blk : ι → β) (ρ : Matrix ι ι ℂ) (i j : ι) :
    offBlock blk ρ i j = if blk i = blk j then 0 else ρ i j := by
  simp only [offBlock, Matrix.sub_apply, pinch_apply]
  split_ifs <;> simp

/-- Exact orthogonal decomposition `ρ = P(ρ) + offBlock(ρ)`. -/
theorem eq_pinch_add_offBlock (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    ρ = pinch blk ρ + offBlock blk ρ := by
  unfold offBlock
  abel

/-- The discarded off-block matrix vanishes iff `ρ` is block-diagonal. -/
theorem offBlock_eq_zero_iff (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    offBlock blk ρ = 0 ↔ IsBlockDiagonal blk ρ := by
  rw [offBlock, sub_eq_zero, eq_comm, pinch_eq_self_iff]

/-- The discarded off-block matrix is traceless. -/
theorem offBlock_trace (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    (offBlock blk ρ).trace = 0 := by
  rw [offBlock, Matrix.trace_sub, pinch_trace, sub_self]

/-- The discarded off-block matrix of a Hermitian matrix is Hermitian. -/
theorem offBlock_isHermitian (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    (offBlock blk ρ).IsHermitian :=
  hH.sub (pinch_isHermitian blk hH)

/-- Squared Hilbert–Schmidt norm of the discarded off-block alternatives:
`‖offBlock blk ρ‖_HS² = ∑_{blk i ≠ blk j} ‖ρ i j‖²`. -/
def offBlockNormSq (blk : ι → β) (ρ : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if blk i ≠ blk j then ‖ρ i j‖ ^ 2 else 0

omit [DecidableEq ι] [Fintype β] in
theorem offBlockNormSq_nonneg (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    0 ≤ offBlockNormSq blk ρ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

omit [DecidableEq ι] [Fintype β] in
/-- `offBlockNormSq blk ρ = 0` iff `ρ` is block-diagonal. -/
theorem offBlockNormSq_eq_zero_iff (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    offBlockNormSq blk ρ = 0 ↔ IsBlockDiagonal blk ρ := by
  unfold offBlockNormSq IsBlockDiagonal
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => by split_ifs <;> positivity]
  constructor
  · intro h i j hij
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> positivity] at hi
    have hj := hi j (Finset.mem_univ j)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hij)] at hj
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h i _
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · simp [h i j hij]
    · rfl

omit [DecidableEq ι] [Fintype β] in
/-- `offBlockNormSq blk ρ > 0` iff some off-block entry of `ρ` is nonzero. -/
theorem offBlockNormSq_pos_iff (blk : ι → β) (ρ : Matrix ι ι ℂ) :
    0 < offBlockNormSq blk ρ ↔ ∃ i j : ι, blk i ≠ blk j ∧ ρ i j ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    have hnot : ¬ IsBlockDiagonal blk ρ := fun h =>
      hne ((offBlockNormSq_eq_zero_iff blk ρ).mpr h).symm
    unfold IsBlockDiagonal at hnot
    push Not at hnot
    exact hnot
  · intro hex
    refine ⟨offBlockNormSq_nonneg blk ρ, fun h0 => ?_⟩
    have hbd := (offBlockNormSq_eq_zero_iff blk ρ).mp h0.symm
    rcases hex with ⟨i, j, hij, hne⟩
    exact hne (hbd i j hij)

/-! ### Part 2A: Purity and Rényi-2 Entropy (Pythagorean Identity) -/

/-- Purity `γ(ρ) = Re Tr(ρ²)` of a complex matrix. -/
def purity (ρ : Matrix ι ι ℂ) : ℝ :=
  ((ρ * ρ).trace).re

omit [DecidableEq ι] in
/-- For any Hermitian matrix `ρ`, `Tr(ρ²) = ∑_{i,j} ‖ρ i j‖²`. -/
theorem purity_eq_sum_norm_sq {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    purity ρ = ∑ i : ι, ∑ j : ι, ‖ρ i j‖ ^ 2 := by
  unfold purity
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : ρ j i = star (ρ i j) := by
    have h := congrFun (congrFun hH.eq j) i
    simpa [conjTranspose_apply] using h.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Purity of the off-block residual equals `offBlockNormSq`. -/
theorem purity_offBlock_eq_normSq (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    purity (offBlock blk ρ) = offBlockNormSq blk ρ := by
  rw [purity_eq_sum_norm_sq (offBlock_isHermitian blk hH)]
  unfold offBlockNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [offBlock_apply]
  by_cases h : blk i = blk j <;> simp [h]

/-- **Pythagorean purity identity:** for every Hermitian matrix `ρ`,
`Tr(ρ²) = Tr(P(ρ)²) + ∑_{blk i ≠ blk j} ‖ρ i j‖² = Tr(P(ρ)²) + Tr((ρ - P(ρ))²)`. -/
theorem purity_eq_pinch_add_offBlock (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    purity ρ = purity (pinch blk ρ) + offBlockNormSq blk ρ := by
  rw [purity_eq_sum_norm_sq hH, purity_eq_sum_norm_sq (pinch_isHermitian blk hH)]
  unfold offBlockNormSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pinch_apply]
  by_cases h : blk i = blk j <;> simp [h]

/-- **Purity monotonicity:** pinching never increases purity (`Tr(P(ρ)²) ≤ Tr(ρ²)`). -/
theorem purity_pinch_le (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    purity (pinch blk ρ) ≤ purity ρ := by
  rw [purity_eq_pinch_add_offBlock blk hH]
  linarith [offBlockNormSq_nonneg blk ρ]

/-- **Purity equality characterization:** `Tr(P(ρ)²) = Tr(ρ²)` iff `ρ` is block-diagonal. -/
theorem purity_pinch_eq_iff (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    purity (pinch blk ρ) = purity ρ ↔ IsBlockDiagonal blk ρ := by
  rw [purity_eq_pinch_add_offBlock blk hH, ← offBlockNormSq_eq_zero_iff blk ρ]
  constructor <;> intro h <;> linarith

/-- **Strict purity drop:** `Tr(P(ρ)²) < Tr(ρ²)` iff some off-block entry of `ρ` is nonzero. -/
theorem purity_pinch_lt_iff (blk : ι → β) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    purity (pinch blk ρ) < purity ρ ↔ ∃ i j : ι, blk i ≠ blk j ∧ ρ i j ≠ 0 := by
  rw [purity_eq_pinch_add_offBlock blk hH, ← offBlockNormSq_pos_iff blk ρ]
  constructor <;> intro h <;> linarith

/-- Every density matrix has strictly positive purity (`0 < Tr(ρ²)`). -/
theorem purity_pos (ρ : DensityMatrix ι) : 0 < purity ρ.mat := by
  rw [purity_eq_sum_norm_sq ρ.isHermitian]
  have hsum_diag : (∑ i : ι, (ρ.mat i i).re) = 1 := by
    rw [← Complex.re_sum]
    have htr := congrArg Complex.re ρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag] using htr
  have hex : ∃ i : ι, ρ.mat i i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ i : ι, (ρ.mat i i).re) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hall i]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < ‖ρ.mat i₀ i₀‖ ^ 2 := by positivity
  have hle_row : ‖ρ.mat i₀ i₀‖ ^ 2 ≤ ∑ j : ι, ‖ρ.mat i₀ j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖ρ.mat i₀ j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i₀)
  have hle_all : (∑ j : ι, ‖ρ.mat i₀ j‖ ^ 2) ≤ ∑ i : ι, ∑ j : ι, ‖ρ.mat i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j : ι, ‖ρ.mat i j‖ ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
  linarith

/-- Rényi-2 collision entropy in bits: `S₂(ρ) = -log₂ Tr(ρ²)`. -/
def renyi2Entropy (ρ : Matrix ι ι ℂ) : ℝ :=
  -Real.logb 2 (purity ρ)

/-- **Rényi-2 entropy monotonicity under pinching:** `S₂(ρ) ≤ S₂(P(ρ))`. -/
theorem renyi2Entropy_pinch_ge (blk : ι → β) (ρ : DensityMatrix ι) :
    renyi2Entropy ρ.mat ≤ renyi2Entropy (pinch blk ρ.mat) := by
  unfold renyi2Entropy
  have hpos : 0 < purity (pinch blk ρ.mat) := purity_pos (pinchDensity blk ρ)
  have hle : purity (pinch blk ρ.mat) ≤ purity ρ.mat := purity_pinch_le blk ρ.isHermitian
  linarith [Real.logb_le_logb_of_le one_lt_two hpos hle]

/-- **Rényi-2 strict increase iff off-block entry nonzero:**
`S₂(ρ) < S₂(P(ρ)) ↔ ∃ i j, blk i ≠ blk j ∧ ρ i j ≠ 0`. -/
theorem renyi2Entropy_pinch_gt_iff (blk : ι → β) (ρ : DensityMatrix ι) :
    renyi2Entropy ρ.mat < renyi2Entropy (pinch blk ρ.mat) ↔
      ∃ i j : ι, blk i ≠ blk j ∧ ρ.mat i j ≠ 0 := by
  unfold renyi2Entropy
  rw [← purity_pinch_lt_iff blk ρ.isHermitian]
  have hposP : 0 < purity (pinch blk ρ.mat) := purity_pos (pinchDensity blk ρ)
  have hposR : 0 < purity ρ.mat := purity_pos ρ
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have := Real.logb_le_logb_of_le one_lt_two hposR hge
    linarith
  · intro hlt
    have := Real.logb_lt_logb one_lt_two hposP hlt
    linarith

/-! ### Part 2B: Exact Von Neumann Entropy Monotonicity and Strictness (Direct Mathlib Proof) -/

/-- Spectral functional calculus `g(A) = U diag(g(λ)) Uᴴ` for a Hermitian matrix `A`. -/
def spectralMap {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (g : ℝ → ℝ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  U * Matrix.diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * star U

/-- Spectral matrix logarithm `log A = spectralMap hH Real.log`. -/
def matrixLog {A : Matrix ι ι ℂ} (hH : A.IsHermitian) : Matrix ι ι ℂ :=
  spectralMap hH Real.log

/-- Von Neumann entropy (nats) of a density matrix `ρ`:
`S(ρ) = ∑_i (-λ_i ln λ_i) = ∑_i Real.negMulLog (λ_i)`. -/
def vonNeumannEntropy (ρ : DensityMatrix ι) : ℝ :=
  ∑ i : ι, Real.negMulLog (ρ.isHermitian.eigenvalues i)

/-- Umegaki quantum relative entropy trace pairing `D(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))`. -/
def quantumRelEnt (ρ σ : DensityMatrix ι) : ℝ :=
  ((ρ.mat * (matrixLog ρ.isHermitian - matrixLog σ.isHermitian)).trace).re

private lemma unitary_row_sum_norm_sq {U : Matrix ι ι ℂ} (hU : U * star U = 1) (i : ι) :
    (∑ j : ι, ‖U i j‖ ^ 2) = 1 := by
  have hent := congrArg Complex.re (congrFun (congrFun hU i) i)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma unitary_col_sum_norm_sq {U : Matrix ι ι ℂ} (hU : star U * U = 1) (j : ι) :
    (∑ i : ι, ‖U i j‖ ^ 2) = 1 := by
  have hent := congrArg Complex.re (congrFun (congrFun hU j) j)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Trace pairing of `A` against `spectralMap hB g` expands in the unitary overlap `C = U_Aᴴ U_B`. -/
private lemma trace_mul_spectralMap_eq_sum {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    let C : Matrix ι ι ℂ := star hA.eigenvectorUnitary.val * hB.eigenvectorUnitary.val
    ((A * spectralMap hB g).trace).re =
      ∑ i : ι, ∑ j : ι, hA.eigenvalues i * g (hB.eigenvalues j) * ‖C i j‖ ^ 2 := by
  dsimp only
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  set V : Matrix ι ι ℂ := hB.eigenvectorUnitary.val
  set C : Matrix ι ι ℂ := star U * V
  set p := hA.eigenvalues
  set q := hB.eigenvalues
  have hspecA : A = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hCstar : star C = star V * U := by
    simp [C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
  have htr : (A * spectralMap hB g).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ p) * C *
        Matrix.diagonal (fun k => (g (q k) : ℂ)) * star C).trace := by
    change (A * (V * Matrix.diagonal (fun k => (g (q k) : ℂ)) * star V)).trace = _
    rw [hspecA]
    have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U *
        (V * Matrix.diagonal (fun k => (g (q k) : ℂ)) * star V)).trace =
        (star V * (U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * V) *
        Matrix.diagonal (fun k => (g (q k) : ℂ)))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (star V)]
      simp only [Matrix.mul_assoc]
    rw [h1]
    have h2 : star V * (U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * V) *
        Matrix.diagonal (fun k => (g (q k) : ℂ))) =
        star C * (Matrix.diagonal (RCLike.ofReal ∘ p) * C *
        Matrix.diagonal (fun k => (g (q k) : ℂ))) := by
      rw [hCstar]
      simp only [C, Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  have hterm : (p i : ℂ) * C i j * (g (q j) : ℂ) * star (C i j) =
      ((p i * g (q j) * ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : C i j * star (C i j) = ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      (p i : ℂ) * C i j * (g (q j) : ℂ) * star (C i j)
          = (p i : ℂ) * (g (q j) : ℂ) * (C i j * star (C i j)) := by ring
      _ = (p i : ℂ) * (g (q j) : ℂ) * ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
      _ = ((p i * g (q j) * ‖C i j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hterm, Complex.ofReal_re]

/-- `Re Tr(A * g(A)) = ∑ i, λ_i * g(λ_i)`. -/
private lemma trace_self_mul_spectralMap {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    ((A * spectralMap hA g).trace).re = ∑ i : ι, hA.eigenvalues i * g (hA.eigenvalues i) := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  set p := hA.eigenvalues
  have hUU : star U * U = 1 := hA.eigenvectorUnitary.2.1
  have hspecA : A = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have htr : (A * spectralMap hA g).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ p) * Matrix.diagonal (fun k => (g (p k) : ℂ))).trace := by
    calc
      (A * spectralMap hA g).trace
          = (U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * U) *
              Matrix.diagonal (fun k => (g (p k) : ℂ)) * star U).trace := by
                change (A * (U * Matrix.diagonal (fun k => (g (p k) : ℂ)) * star U)).trace = _
                rw [hspecA]
                simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal (RCLike.ofReal ∘ p) *
              Matrix.diagonal (fun k => (g (p k) : ℂ))) * star U).trace := by
                rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (star U * U * (Matrix.diagonal (RCLike.ofReal ∘ p) *
              Matrix.diagonal (fun k => (g (p k) : ℂ)))).trace := by
                rw [Matrix.trace_mul_comm _ (star U)]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.one_mul]
  rw [htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  have : ((p i : ℂ) * (g (p i) : ℂ)) = ((p i * g (p i) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

/-- `S(ρ) = -Re Tr(ρ log ρ)`. -/
theorem vonNeumannEntropy_eq_neg_trace_log (ρ : DensityMatrix ι) :
    vonNeumannEntropy ρ = -((ρ.mat * matrixLog ρ.isHermitian).trace).re := by
  unfold vonNeumannEntropy matrixLog
  rw [trace_self_mul_spectralMap ρ.isHermitian Real.log, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.negMulLog_def]
  ring

/-- If `ρ` is PSD and `vᴴ ρ v = 0`, then `ρ v = 0`. -/
private lemma mulVec_eq_zero_of_dotProduct_zero {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    {v : ι → ℂ} (hv : star v ⬝ᵥ (ρ *ᵥ v) = 0) :
    ρ *ᵥ v = 0 := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  change ρ = Cᴴ * C at hC
  have hnorm : ∑ i : ι, ‖(C *ᵥ v) i‖ ^ 2 = 0 := by
    have hdot : star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = 0 := by
      have heq : star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = star v ⬝ᵥ ((Cᴴ * C) *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      rw [heq, ← hC]
      exact hv
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hCv : C *ᵥ v = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖(C *ᵥ v) j‖).mp hnorm i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [hC, ← Matrix.mulVec_mulVec, hCv, Matrix.mulVec_zero]

/-- **Support inclusion under pinching:** `ker(P(ρ)) ≤ ker(ρ)` for every density matrix `ρ`. -/
theorem ker_pinch_le_ker (blk : ι → β) (ρ : DensityMatrix ι) :
    ∀ v : ι → ℂ, (pinch blk ρ.mat) *ᵥ v = 0 → ρ.mat *ᵥ v = 0 := by
  intro v hv
  have hquad : star v ⬝ᵥ ((pinch blk ρ.mat) *ᵥ v) = 0 := by
    rw [hv, dotProduct_zero]
  have hsum : ∑ b : β, star (blockProj blk b *ᵥ v) ⬝ᵥ (ρ.mat *ᵥ (blockProj blk b *ᵥ v)) = 0 := by
    rw [← hquad]
    unfold pinch
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, blockProj_conjTranspose, Matrix.mul_assoc]
  have hsum_re : ∑ b : β,
      (star (blockProj blk b *ᵥ v) ⬝ᵥ (ρ.mat *ᵥ (blockProj blk b *ᵥ v))).re = 0 := by
    have := congrArg Complex.re hsum
    simpa [Complex.re_sum] using this
  have hterm_zero : ∀ b : β, ρ.mat *ᵥ (blockProj blk b *ᵥ v) = 0 := by
    intro b
    have hnn : ∀ b' : β,
        0 ≤ (star (blockProj blk b' *ᵥ v) ⬝ᵥ (ρ.mat *ᵥ (blockProj blk b' *ᵥ v))).re :=
      fun b' => (Complex.nonneg_iff.mp (ρ.posSemidef.dotProduct_mulVec_nonneg (blockProj blk b' *ᵥ v))).1
    have hre0 := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hnn b').mp hsum_re b (Finset.mem_univ b)
    have him0 := (Complex.nonneg_iff.mp (ρ.posSemidef.dotProduct_mulVec_nonneg (blockProj blk b *ᵥ v))).2.symm
    exact mulVec_eq_zero_of_dotProduct_zero ρ.posSemidef (Complex.ext hre0 him0)
  calc
    ρ.mat *ᵥ v = ρ.mat *ᵥ ((1 : Matrix ι ι ℂ) *ᵥ v) := by simp
    _ = ρ.mat *ᵥ ((∑ b : β, blockProj blk b) *ᵥ v) := by rw [sum_blockProj blk]
    _ = ρ.mat *ᵥ (∑ b : β, blockProj blk b *ᵥ v) := by rw [Matrix.sum_mulVec]
    _ = ∑ b : β, ρ.mat *ᵥ (blockProj blk b *ᵥ v) := by rw [Matrix.mulVec_sum]
    _ = 0 := Finset.sum_eq_zero fun b _ => hterm_zero b

/-- **Spectral commutativity:** if `P` commutes with a Hermitian matrix `A`, then `P` commutes
with every spectral function `spectralMap hA g` (in particular with `matrixLog hA`). -/
theorem commutes_spectralMap_of_commutes {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (P : Matrix ι ι ℂ)
    (hcomm : P * A = A * P) (g : ℝ → ℝ) :
    P * spectralMap hA g = spectralMap hA g * P := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  set lam := hA.eigenvalues
  have hUU : star U * U = 1 := hA.eigenvectorUnitary.2.1
  have hUU' : U * star U = 1 := hA.eigenvectorUnitary.2.2
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  set B : Matrix ι ι ℂ := star U * P * U
  have hBcomm : B * Matrix.diagonal (RCLike.ofReal ∘ lam) =
      Matrix.diagonal (RCLike.ofReal ∘ lam) * B := by
    calc
      B * Matrix.diagonal (RCLike.ofReal ∘ lam)
          = star U * P * (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U) * U := by
              simp only [B, Matrix.mul_assoc, hUU, Matrix.mul_one]
      _ = star U * (P * A) * U := by rw [← hspec]; simp only [Matrix.mul_assoc]
      _ = star U * (A * P) * U := by rw [hcomm]
      _ = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ lam) * (star U * P * U) := by
              rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ lam) * B := by rw [hUU, Matrix.one_mul]
  have hBg : B * Matrix.diagonal (fun k => (g (lam k) : ℂ)) =
      Matrix.diagonal (fun k => (g (lam k) : ℂ)) * B := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hB0 : B i j = 0
    · simp [hB0]
    · have hent := congrFun (congrFun hBcomm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal] at hent
      have hdiff : ((lam j - lam i : ℝ) : ℂ) * B i j = 0 := by
        push_cast
        linear_combination hent
      rcases mul_eq_zero.mp hdiff with hlam | h0
      · have heq : lam j = lam i := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hlam)
        rw [heq, mul_comm]
      · exact (hB0 h0).elim
  calc
    P * spectralMap hA g
        = (U * star U) * P * (U * Matrix.diagonal (fun k => (g (lam k) : ℂ)) * star U) := by
            rw [hUU', Matrix.one_mul]; rfl
    _ = U * (B * Matrix.diagonal (fun k => (g (lam k) : ℂ))) * star U := by
            simp only [B, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun k => (g (lam k) : ℂ)) * B) * star U := by rw [hBg]
    _ = (U * Matrix.diagonal (fun k => (g (lam k) : ℂ)) * star U) * P * (U * star U) := by
            simp only [B, Matrix.mul_assoc]
    _ = spectralMap hA g * P := by
            rw [hUU', Matrix.mul_one]; rfl

/-- **Quantum Klein Inequality and Strictness:**
For any two finite-dimensional density matrices `ρ, σ` with `ker σ ≤ ker ρ`:
1. `0 ≤ D(ρ ‖ σ) = Re Tr(ρ (log ρ - log σ))`;
2. `D(ρ ‖ σ) = 0` **if and only if** `ρ = σ`. -/
theorem quantumRelEnt_nonneg_and_eq_zero_iff {ρ σ : DensityMatrix ι}
    (hker : ∀ v : ι → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0) :
    0 ≤ quantumRelEnt ρ σ ∧ (quantumRelEnt ρ σ = 0 ↔ ρ = σ) := by
  set U : Matrix ι ι ℂ := ρ.isHermitian.eigenvectorUnitary.val
  set V : Matrix ι ι ℂ := σ.isHermitian.eigenvectorUnitary.val
  set C : Matrix ι ι ℂ := star U * V
  set p := ρ.isHermitian.eigenvalues
  set q := σ.isHermitian.eigenvalues
  have hUU : star U * U = 1 := ρ.isHermitian.eigenvectorUnitary.2.1
  have hUU' : U * star U = 1 := ρ.isHermitian.eigenvectorUnitary.2.2
  have hVV : star V * V = 1 := σ.isHermitian.eigenvectorUnitary.2.1
  have hVV' : V * star V = 1 := σ.isHermitian.eigenvectorUnitary.2.2
  have hC_row (i : ι) : (∑ j : ι, ‖C i j‖ ^ 2) = 1 := by
    apply unitary_row_sum_norm_sq
    calc C * star C = star U * (V * star V) * U := by
            simp [C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVV', Matrix.mul_one, hUU]
  have hC_col (j : ι) : (∑ i : ι, ‖C i j‖ ^ 2) = 1 := by
    apply unitary_col_sum_norm_sq
    calc star C * C = star V * (U * star U) * V := by
            simp [C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, hVV]
  have hp_nonneg (i : ι) : 0 ≤ p i := ρ.posSemidef.eigenvalues_nonneg i
  have hq_nonneg (j : ι) : 0 ≤ q j := σ.posSemidef.eigenvalues_nonneg j
  have hp_sum : (∑ i : ι, p i) = 1 := ρ.sum_eigenvalues_eq_one
  have hq_sum : (∑ j : ι, q j) = 1 := σ.sum_eigenvalues_eq_one
  have hspec_σ : σ.mat = V * Matrix.diagonal (RCLike.ofReal ∘ q) * star V := by
    simpa [Unitary.conjStarAlgAut_apply] using σ.isHermitian.spectral_theorem
  have hspec_ρ : ρ.mat = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using ρ.isHermitian.spectral_theorem
  have hker_entry (i j : ι) (hq0 : q j = 0) : p i * ‖C i j‖ ^ 2 = 0 := by
    let vj : ι → ℂ := fun k => V k j
    have hvj_σ : σ.mat *ᵥ vj = 0 := by
      have hSV : σ.mat * V = V * Matrix.diagonal (RCLike.ofReal ∘ q) := by
        calc σ.mat * V = V * Matrix.diagonal (RCLike.ofReal ∘ q) * (star V * V) := by
                conv_lhs => rw [hspec_σ]
                simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (RCLike.ofReal ∘ q) := by rw [hVV, Matrix.mul_one]
      ext k
      have hent := congrFun (congrFun hSV k) j
      simpa [Matrix.mulVec, dotProduct, vj, Matrix.mul_apply, Matrix.diagonal_apply, hq0] using hent
    have hvj_ρ : ρ.mat *ᵥ vj = 0 := hker vj hvj_σ
    have hUρ : star U * ρ.mat = Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
      calc star U * ρ.mat = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
              conv_lhs => rw [hspec_ρ]
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by rw [hUU, Matrix.one_mul]
    have hzero_c : (p i : ℂ) * C i j = 0 := by
      have h1 : (star U *ᵥ (ρ.mat *ᵥ vj)) i = 0 := by simp [hvj_ρ]
      rw [Matrix.mulVec_mulVec, hUρ] at h1
      simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul] at h1
      simpa [C, vj, Matrix.mul_apply, Finset.mul_sum, mul_assoc] using h1
    rcases mul_eq_zero.mp hzero_c with hp0 | hC0
    · rw [Complex.ofReal_eq_zero.mp hp0, zero_mul]
    · simp [hC0]
  have h1 : ((ρ.mat * matrixLog ρ.isHermitian).trace).re =
      ∑ i : ι, ∑ j : ι, (p i * Real.log (p i)) * ‖C i j‖ ^ 2 := by
    rw [matrixLog, trace_self_mul_spectralMap ρ.isHermitian Real.log]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hC_row i, mul_one]
  have h2 : ((ρ.mat * matrixLog σ.isHermitian).trace).re =
      ∑ i : ι, ∑ j : ι, p i * Real.log (q j) * ‖C i j‖ ^ 2 :=
    trace_mul_spectralMap_eq_sum ρ.isHermitian σ.isHermitian Real.log
  have hsum_p : (∑ i : ι, ∑ j : ι, p i * ‖C i j‖ ^ 2) = 1 := by
    simp_rw [← Finset.mul_sum, hC_row, mul_one, hp_sum]
  have hsum_q : (∑ i : ι, ∑ j : ι, q j * ‖C i j‖ ^ 2) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hC_col, mul_one, hq_sum]
  have hexpand :
      quantumRelEnt ρ σ =
        ∑ i : ι, ∑ j : ι,
          ‖C i j‖ ^ 2 * (p i * Real.log (p i) - p i * Real.log (q j) + q j - p i) := by
    unfold quantumRelEnt
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h1, h2]
    have hzero : (∑ i : ι, ∑ j : ι, q j * ‖C i j‖ ^ 2) -
        (∑ i : ι, ∑ j : ι, p i * ‖C i j‖ ^ 2) = 0 := by rw [hsum_q, hsum_p, sub_self]
    calc
      (∑ i : ι, ∑ j : ι, p i * Real.log (p i) * ‖C i j‖ ^ 2) -
          (∑ i : ι, ∑ j : ι, p i * Real.log (q j) * ‖C i j‖ ^ 2)
          = ((∑ i : ι, ∑ j : ι, p i * Real.log (p i) * ‖C i j‖ ^ 2) -
              (∑ i : ι, ∑ j : ι, p i * Real.log (q j) * ‖C i j‖ ^ 2)) +
              ((∑ i : ι, ∑ j : ι, q j * ‖C i j‖ ^ 2) -
                (∑ i : ι, ∑ j : ι, p i * ‖C i j‖ ^ 2)) := by rw [hzero, add_zero]
      _ = _ := by
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm_nn : ∀ i j : ι,
      0 ≤ ‖C i j‖ ^ 2 * (p i * Real.log (p i) - p i * Real.log (q j) + q j - p i) := by
    intro i j
    by_cases hq0 : q j = 0
    · rcases mul_eq_zero.mp (hker_entry i j hq0) with hp0 | hw0
      · simp [hq0, hp0]
      · simp [hw0]
    · by_cases hp0 : p i = 0
      · simp only [hp0, zero_mul, sub_zero, zero_add]
        exact mul_nonneg (sq_nonneg _) (hq_nonneg j)
      · have hkl : p i * Real.log (p i) - p i * Real.log (q j) + q j - p i =
            q j * InformationTheory.klFun (p i / q j) := by
          unfold InformationTheory.klFun
          rw [Real.log_div hp0 hq0]
          field_simp [hq0]
        rw [hkl]
        exact mul_nonneg (sq_nonneg _)
          (mul_nonneg (hq_nonneg j)
            (InformationTheory.klFun_nonneg (div_nonneg (hp_nonneg i) (hq_nonneg j))))
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [hexpand]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j
  · intro h0
    rw [hexpand] at h0
    have heig_eq : ∀ i j : ι, C i j ≠ 0 → p i = q j := by
      intro i j hCne
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => hterm_nn a b).mp h0 i (Finset.mem_univ i)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm_nn i b).mp hi0 j
        (Finset.mem_univ j)
      have hCsq_ne : ‖C i j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hCne)
      have hterm0 : p i * Real.log (p i) - p i * Real.log (q j) + q j - p i = 0 :=
        (mul_eq_zero.mp hj0).resolve_left hCsq_ne
      by_cases hq0 : q j = 0
      · have hp0 : p i = 0 := (mul_eq_zero.mp (hker_entry i j hq0)).resolve_right hCsq_ne
        rw [hp0, hq0]
      · by_cases hp0 : p i = 0
        · simp only [hp0, zero_mul, sub_zero, zero_add] at hterm0
          exact absurd hterm0 hq0
        · have hkl : p i * Real.log (p i) - p i * Real.log (q j) + q j - p i =
              q j * InformationTheory.klFun (p i / q j) := by
            unfold InformationTheory.klFun
            rw [Real.log_div hp0 hq0]
            field_simp [hq0]
          rw [hkl] at hterm0
          have hkl0 : InformationTheory.klFun (p i / q j) = 0 :=
            (mul_eq_zero.mp hterm0).resolve_left hq0
          have hdiv1 : p i / q j = 1 :=
            (InformationTheory.klFun_eq_zero_iff (div_nonneg (hp_nonneg i) (hq_nonneg j))).mp hkl0
          exact (div_eq_one_iff_eq hq0).mp hdiv1
    have hCD : C * Matrix.diagonal (RCLike.ofReal ∘ q) =
        Matrix.diagonal (RCLike.ofReal ∘ p) * C := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]
      by_cases hC0 : C i j = 0
      · simp [hC0]
      · rw [heig_eq i j hC0, mul_comm]
    apply DensityMatrix.ext
    calc
      ρ.mat = U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * (V * star V)) := by
          rw [hVV', Matrix.mul_one, hspec_ρ]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ p) * C) * star V := by
          simp only [C, Matrix.mul_assoc]
      _ = U * (C * Matrix.diagonal (RCLike.ofReal ∘ q)) * star V := by rw [← hCD]
      _ = (U * star U) * V * Matrix.diagonal (RCLike.ofReal ∘ q) * star V := by
          simp only [C, Matrix.mul_assoc]
      _ = σ.mat := by rw [hUU', Matrix.one_mul, hspec_σ]
  · rintro rfl
    simp [quantumRelEnt]

/-- **Exact von Neumann entropy gap under pinching:**
`S(P(ρ)) - S(ρ) = D(ρ ‖ P(ρ)) = Re Tr(ρ (log ρ - log P(ρ)))`. -/
theorem vonNeumann_pinch_sub_eq_relEnt (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ =
      quantumRelEnt ρ (pinchDensity blk ρ) := by
  set σ := pinchDensity blk ρ
  have hcomm_log : ∀ b : β,
      blockProj blk b * matrixLog σ.isHermitian = matrixLog σ.isHermitian * blockProj blk b := by
    intro b
    have hcomm_σ : blockProj blk b * σ.mat = σ.mat * blockProj blk b :=
      (isBlockDiagonal_iff_commutes_blockProj blk σ.mat).mp (pinch_isBlockDiagonal blk ρ.mat) b
    exact commutes_spectralMap_of_commutes σ.isHermitian (blockProj blk b) hcomm_σ Real.log
  have htr_eq :
      (σ.mat * matrixLog σ.isHermitian).trace = (ρ.mat * matrixLog σ.isHermitian).trace := by
    change (pinch blk ρ.mat * matrixLog σ.isHermitian).trace =
      (ρ.mat * matrixLog σ.isHermitian).trace
    unfold pinch
    rw [Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ b : β,
        (blockProj blk b * ρ.mat * blockProj blk b * matrixLog σ.isHermitian).trace =
          (ρ.mat * blockProj blk b * matrixLog σ.isHermitian).trace := by
      intro b
      calc
        (blockProj blk b * ρ.mat * blockProj blk b * matrixLog σ.isHermitian).trace
            = (blockProj blk b * (ρ.mat * blockProj blk b * matrixLog σ.isHermitian)).trace := by
                simp only [Matrix.mul_assoc]
        _ = (ρ.mat * blockProj blk b * matrixLog σ.isHermitian * blockProj blk b).trace := by
                rw [Matrix.trace_mul_comm]
        _ = (ρ.mat * blockProj blk b * (blockProj blk b * matrixLog σ.isHermitian)).trace := by
                rw [Matrix.mul_assoc (ρ.mat * blockProj blk b), ← hcomm_log b]
        _ = (ρ.mat * (blockProj blk b * blockProj blk b) * matrixLog σ.isHermitian).trace := by
                simp only [Matrix.mul_assoc]
        _ = (ρ.mat * blockProj blk b * matrixLog σ.isHermitian).trace := by rw [blockProj_mul_same]
    simp_rw [hterm]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_blockProj blk, Matrix.mul_one]
  unfold quantumRelEnt
  rw [vonNeumannEntropy_eq_neg_trace_log σ, vonNeumannEntropy_eq_neg_trace_log ρ, htr_eq,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  ring

/-- **Von Neumann entropy monotonicity under pinching:** `S(ρ) ≤ S(P(ρ))`. -/
theorem vonNeumann_pinch_ge (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (pinchDensity blk ρ) := by
  have hgap := vonNeumann_pinch_sub_eq_relEnt blk ρ
  have hnn := (quantumRelEnt_nonneg_and_eq_zero_iff (ρ := ρ) (σ := pinchDensity blk ρ)
    (ker_pinch_le_ker blk ρ)).1
  linarith

/-- **Von Neumann entropy equality iff block-diagonal:**
`S(P(ρ)) = S(ρ) ↔ IsBlockDiagonal blk ρ.mat`. -/
theorem vonNeumann_pinch_eq_iff (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ) = vonNeumannEntropy ρ ↔ IsBlockDiagonal blk ρ.mat := by
  rw [← pinch_eq_self_iff blk ρ.mat]
  have hgap := vonNeumann_pinch_sub_eq_relEnt blk ρ
  have hklein := (quantumRelEnt_nonneg_and_eq_zero_iff (ρ := ρ) (σ := pinchDensity blk ρ)
    (ker_pinch_le_ker blk ρ)).2
  constructor
  · intro heq
    have h0 : quantumRelEnt ρ (pinchDensity blk ρ) = 0 := by linarith
    have hdm : ρ = pinchDensity blk ρ := hklein.mp h0
    exact (congrArg DensityMatrix.mat hdm).symm
  · intro hpinch
    have hdm : pinchDensity blk ρ = ρ := DensityMatrix.ext hpinch
    rw [hdm]

/-- **Von Neumann entropy strictly increases iff some off-block entry is nonzero:**
`S(ρ) < S(P(ρ)) ↔ ∃ i j, blk i ≠ blk j ∧ ρ.mat i j ≠ 0`. -/
theorem vonNeumann_pinch_gt_iff (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity blk ρ) ↔
      ∃ i j : ι, blk i ≠ blk j ∧ ρ.mat i j ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    have hnot : ¬ IsBlockDiagonal blk ρ.mat := fun h =>
      hne ((vonNeumann_pinch_eq_iff blk ρ).mpr h).symm
    unfold IsBlockDiagonal at hnot
    push Not at hnot
    exact hnot
  · intro hex
    refine ⟨vonNeumann_pinch_ge blk ρ, fun heq => ?_⟩
    have hbd := (vonNeumann_pinch_eq_iff blk ρ).mp heq.symm
    rcases hex with ⟨i, j, hij, hne⟩
    exact hne (hbd i j hij)

/-- **Section 2 Summary (`erasure_content_of_pinching`):**
Combines purity, Rényi-2 entropy, and exact von Neumann entropy monotonicity and strictness
under pinching. -/
theorem erasure_content_of_pinching (blk : ι → β) (ρ : DensityMatrix ι) :
    (purity (pinch blk ρ.mat) ≤ purity ρ.mat ∧
      (purity (pinch blk ρ.mat) < purity ρ.mat ↔ ∃ i j : ι, blk i ≠ blk j ∧ ρ.mat i j ≠ 0)) ∧
    (renyi2Entropy ρ.mat ≤ renyi2Entropy (pinch blk ρ.mat) ∧
      (renyi2Entropy ρ.mat < renyi2Entropy (pinch blk ρ.mat) ↔
        ∃ i j : ι, blk i ≠ blk j ∧ ρ.mat i j ≠ 0)) ∧
    (vonNeumannEntropy ρ ≤ vonNeumannEntropy (pinchDensity blk ρ) ∧
      (vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity blk ρ) ↔
        ∃ i j : ι, blk i ≠ blk j ∧ ρ.mat i j ≠ 0)) :=
  ⟨⟨purity_pinch_le blk ρ.isHermitian, purity_pinch_lt_iff blk ρ.isHermitian⟩,
    ⟨renyi2Entropy_pinch_ge blk ρ, renyi2Entropy_pinch_gt_iff blk ρ⟩,
    ⟨vonNeumann_pinch_ge blk ρ, vonNeumann_pinch_gt_iff blk ρ⟩⟩

end ErasureContent

/-! ## Section 3: Thermodynamic Price of Recording the Block Label (via `RecordRequiresErasure`) -/

section RecordingPrice

variable {ι β M : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype M] [DecidableEq M]

/-- Shannon entropy of a finite distribution measured in **bits**: `H₂(p) = H(p) / ln 2`. -/
abbrev shannonEntropyBits {α : Type*} [Fintype α] (p : Landauer.ProbDist α) : ℝ :=
  delta% Landauer.shannonEntropyBits p

/-- `shannonEntropyBits p` equals the entropy in bits defined in `Landauer`. -/
theorem shannonEntropyBits_eq_landauer {α : Type*} [Fintype α] (p : Landauer.ProbDist α) :
    shannonEntropyBits p = Landauer.shannonEntropyBits p := rfl

/-- Bit-to-nat identity: `k_B T ln 2 · H₂(p) = k_B T · H(p)`. -/
theorem landauer_mul_shannonEntropyBits {α : Type*} [Fintype α]
    (bath : Landauer.ThermalBath) (p : Landauer.ProbDist α) :
    bath.kT * Real.log 2 * shannonEntropyBits p = bath.kT * Landauer.shannonEntropy p := by
  exact Landauer.landauer_mul_shannonEntropyBits bath p

/-- The label entropy in bits never exceeds `log₂ |β|`: `H₂(p) ≤ log₂ k`. -/
theorem shannonEntropyBits_le_logb_card {α : Type*} [Fintype α] (p : Landauer.ProbDist α) :
    shannonEntropyBits p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold shannonEntropyBits Real.logb
  exact div_le_div_of_nonneg_right (Landauer.shannonEntropy_le_log_card p) hlogPos.le

/-- **Average Landauer price of recording the block label in a full (no native blank) register:**
Let `p = blockDist blk ρ` be the block-label distribution on `β` (of size `k = |β|`).
1. **Direct clean overwrite (`RecordRequiresErasure.write_free_only_onto_blank`):** overwriting a
   full register holding prior block-label distribution `p` with a new measurement outcome
   `p_new` costs at least `k_B T ln 2 · H₂(p)` on average; a zero-heat write exists **iff** `p` is
   already a deterministic blank (`∃ b, p = pointMass b`); otherwise heat is strictly positive.
2. **Reset-then-write (`Landauer.heat_ge_of_second_law`):** resetting a register holding `p` to a
   blank `blank : β` costs at least `k_B T ln 2 · H₂(p)`.
3. **`R`-measurement runs (`RecordRequiresErasure.CleanRecordRun` & `DirectCleanRecordRun`):**
   over `R` measurements with each full register carrying at least `H₂(p)` bits, total heat is
   at least `k_B T ln 2 · R · H₂(p)`. -/
theorem blockRecord_average_heat_ge {Src : Type*} [Fintype Src]
    (bath : Landauer.ThermalBath) (blk : ι → β) (ρ : DensityMatrix ι)
    (pSrc : Landauer.ProbDist Src) (read : Src → β) :
    let p := blockDist blk ρ
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × β) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * shannonEntropyBits p ≤ w.heat) ∧
    ((∃ w : Landauer.ThermodynamicProcess (Ω := Src × β) bath,
        w.initial = pSrc.prod p ∧
        w.final = FeedbackBound.codeReadoutJoint pSrc read ∧
        w.heat = 0) ↔
      ∃ blank : β, p = Landauer.ProbDist.pointMass blank) ∧
    (∀ (blank : β) (reset : Landauer.ThermodynamicProcess (Ω := β) bath),
      reset.initial = p →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 * shannonEntropyBits p ≤ reset.heat) ∧
    (∀ (R : ℕ) (run : RecordRequiresErasure.CleanRecordRun Src β bath R (shannonEntropyBits p)),
      bath.kT * Real.log 2 * (R : ℝ) * shannonEntropyBits p ≤ run.totalHeat) ∧
    (∀ (R : ℕ) (run : RecordRequiresErasure.DirectCleanRecordRun Src β bath R
        (shannonEntropyBits p)),
      bath.kT * Real.log 2 * (R : ℝ) * shannonEntropyBits p ≤ run.totalHeat) := by
  dsimp only
  set p := blockDist blk ρ
  have hwf := RecordRequiresErasure.write_free_only_onto_blank bath pSrc p read
  refine ⟨fun w hI hF => ?_, hwf.2.1, fun blank reset hI hF => ?_,
    fun R run => run.totalHeat_ge.2.2, fun R run => run.totalHeat_ge⟩
  · rw [landauer_mul_shannonEntropyBits]
    exact hwf.1 w hI hF
  · rw [landauer_mul_shannonEntropyBits]
    have h2 := Landauer.heat_ge_of_second_law reset
    rw [hI, hF, Landauer.shannonEntropy_pointMass, sub_zero] at h2
    exact h2

/-- **No native blank for a non-degenerate block distribution (`RecordRequiresErasure.no_native_blank`):**
Whenever two distinct blocks `b₁ ≠ b₂` have strictly positive probability under `p = blockDist blk ρ`,
`p` is not a point mass, `0 < H₂(p)`, and every reset or clean overwrite on a full register holding
`p` dissipates strictly positive heat `0 < heat`. -/
theorem blockRecord_strictly_positive_heat_of_two_blocks {Src : Type*} [Fintype Src]
    (bath : Landauer.ThermalBath) (blk : ι → β) (ρ : DensityMatrix ι)
    {b₁ b₂ : β} (hbne : b₁ ≠ b₂)
    (hb₁ : 0 < (blockDist blk ρ).prob b₁) (hb₂ : 0 < (blockDist blk ρ).prob b₂)
    (pSrc : Landauer.ProbDist Src) (read : Src → β) :
    let p := blockDist blk ρ
    0 < shannonEntropyBits p ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × β) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      0 < w.heat) ∧
    (∀ (blank : β) (reset : Landauer.ThermodynamicProcess (Ω := β) bath),
      reset.initial = p →
      reset.final = Landauer.ProbDist.pointMass blank →
      0 < reset.heat) := by
  dsimp only
  set p := blockDist blk ρ
  have hNotPoint : ¬ ∃ b : β, p = Landauer.ProbDist.pointMass b := by
    rintro ⟨b, hb⟩
    by_cases h1 : b₁ = b
    · subst h1
      have h0 : p.prob b₂ = 0 := by rw [hb]; simp [Landauer.ProbDist.pointMass, Ne.symm hbne]
      linarith
    · have h0 : p.prob b₁ = 0 := by rw [hb]; simp [Landauer.ProbDist.pointMass, h1]
      linarith
  have hEntPos : 0 < Landauer.shannonEntropy p :=
    WriteResetCycle.shannonEntropy_pos_iff.mpr hNotPoint
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBitsPos : 0 < shannonEntropyBits p := div_pos hEntPos hlogPos
  have hwf := RecordRequiresErasure.write_free_only_onto_blank bath pSrc p read
  refine ⟨hBitsPos, hwf.2.2 hNotPoint, fun blank reset hI hF => ?_⟩
  have h2 := Landauer.heat_ge_of_second_law reset
  rw [hI, hF, Landauer.shannonEntropy_pointMass, sub_zero] at h2
  exact lt_of_lt_of_le (mul_pos bath.kT_pos hEntPos) h2

omit [DecidableEq β] in
/-- **Universal-outcome register price (`≥ k_B T ln 2 · log₂ k`):**
Suppose a finite register `M` must cleanly accept **every** block outcome `b : β` via an injective
encoding `enc : β → M` (`|β| = k`, `2 ≤ k`), with `C` a clean-record cut (`IsCleanRecord C enc`).
Then:
1. `k ≤ |M|` and `log₂ k ≤ log₂ |M|`;
2. Every clean write on the full register merges all `|M| ≥ k` prior states and, via
   `RecordRequiresErasure.record_requires_erasure`, costs at least
   `k_B T ln 2 · log₂ k ≤ k_B T ln 2 · log₂ |M|` in both `resetHeat` and `totalHeat`;
3. Directly via `RecordRequiresErasure.clean_record_process_heat_ge` (no external bridge), any
   thermodynamic process on `M` taking the uniform full-register prior to `pointMass (enc b)`
   dissipates at least `k_B T ln 2 · log₂ k`;
4. Over `R` measurements in a uniform full-register `CleanRecordRun`, total heat is at least
   `k_B T ln 2 · R · log₂ k`, which upper-bounds the average label floor
   `k_B T ln 2 · R · H₂(p)`. -/
theorem blockRecord_universal_register_heat_ge
    {Omega Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {Src : Type*} [Fintype Src]
    {bath : Landauer.ThermalBath}
    (hk : 2 ≤ Fintype.card β)
    (enc : β → M) (henc : Function.Injective enc)
    (C : TimeFromReversibleWhole.FiniteCut Omega β M)
    (hClean : RecordRequiresErasure.IsCleanRecord C enc)
    (bridge : RecordRequiresErasure.CleanWriteBridge C Cell bath) :
    Fintype.card β ≤ Fintype.card M ∧
    Real.logb 2 (Fintype.card β : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) ∧
    (∀ b : β,
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card β : ℝ) ≤ (bridge.writeRun b).resetHeat ∧
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card β : ℝ) ≤ (bridge.writeRun b).totalHeat) ∧
    (∀ (b : β) (proc : Landauer.ThermodynamicProcess (Ω := M) bath),
      proc.initial =
        @Landauer.ProbDist.uniform M _ (Fintype.card_pos_iff.mp
          (lt_of_lt_of_le (by omega : 0 < Fintype.card β) (Fintype.card_le_of_injective enc henc))) →
      proc.final = Landauer.ProbDist.pointMass (enc b) →
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card β : ℝ) ≤ proc.heat) ∧
    (∀ (R : ℕ)
      (run : RecordRequiresErasure.CleanRecordRun Src M bath R (Real.logb 2 (Fintype.card M : ℝ))),
      bath.kT * Real.log 2 * (R : ℝ) * Real.logb 2 (Fintype.card β : ℝ) ≤ run.totalHeat) := by
  have hcard : Fintype.card β ≤ Fintype.card M := Fintype.card_le_of_injective enc henc
  have hM : 2 ≤ Fintype.card M := le_trans hk hcard
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast (show 0 < Fintype.card β by omega)
  have hleR : (Fintype.card β : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hcard
  have hlog : Real.logb 2 (Fintype.card β : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hβpos hleR
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hRec := RecordRequiresErasure.record_requires_erasure C enc hClean hM bridge
  refine ⟨hcard, hlog, fun b => ?_, fun b proc hI hF => ?_, fun R run => ?_⟩
  · have hstep := mul_le_mul_of_nonneg_left hlog hlandPos
    exact ⟨hstep.trans (hRec.2.2 b).1, hstep.trans (hRec.2.2 b).2.1⟩
  · have hP := RecordRequiresErasure.clean_record_process_heat_ge C enc hClean hM b proc hI hF
    exact (mul_le_mul_of_nonneg_left hlog hlandPos).trans hP.1
  · have hRun := (RecordRequiresErasure.clean_record_run_uniform_heat_floor hM run).1
    have hRnn : 0 ≤ bath.kT * Real.log 2 * (R : ℝ) := mul_nonneg hlandPos (Nat.cast_nonneg R)
    exact (mul_le_mul_of_nonneg_left hlog hRnn).trans hRun

end RecordingPrice

/-! ## Section 4: Collision Link ("Codes Form from Collisions") and `TimeFromReversibleWhole` -/

section CollisionAndClock

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Pure basis density matrix `|i⟩⟨i| = Matrix.single i i 1` on `ℂ^ι`. -/
def basisStateMat (i : ι) : Matrix ι ι ℂ :=
  Matrix.single i i (1 : ℂ)

omit [Fintype ι] in
theorem basisStateMat_posSemidef (i : ι) : (basisStateMat i).PosSemidef := by
  have hdiag : basisStateMat i = Matrix.diagonal (fun j => if i = j then (1 : ℂ) else 0) := by
    ext p q
    simp only [basisStateMat, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases hp : i = p <;> by_cases hq : i = q <;> by_cases hpq : p = q <;> simp_all
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro j
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem basisStateMat_trace (i : ι) : (basisStateMat i).trace = 1 := by
  simp [basisStateMat, Matrix.trace, Matrix.diag, Matrix.single_apply]

/-- Pure basis state `|i⟩⟨i|` as a `DensityMatrix ι`. -/
def basisState (i : ι) : DensityMatrix ι where
  mat := basisStateMat i
  posSemidef := basisStateMat_posSemidef i
  trace_eq_one := basisStateMat_trace i

/-- Distinct basis indices give distinct pure basis density matrices. -/
theorem basisState_injective : Function.Injective (basisState (ι := ι)) := by
  intro i j h
  have hent := congrFun (congrFun (congrArg DensityMatrix.mat h) i) i
  simp only [basisState, basisStateMat, Matrix.single_apply, and_self, ↓reduceIte] at hent
  by_contra hne
  simp [Ne.symm hne] at hent

/-- Pinching fixes every pure basis state `|i⟩⟨i|` (it is already diagonal). -/
theorem pinch_basisState (blk : ι → β) (i : ι) :
    pinch blk (basisState i).mat = (basisState i).mat := by
  ext p q
  simp only [pinch_apply, basisState, basisStateMat, Matrix.single_apply]
  by_cases hp : i = p <;> by_cases hq : i = q <;> simp_all

/-- The block-label record of pure basis state `|i⟩⟨i|` is the point mass on `blk i`. -/
theorem blockDist_basisState (blk : ι → β) (i : ι) :
    blockDist blk (basisState i) = Landauer.ProbDist.pointMass (blk i) := by
  ext b
  simp only [blockDist_prob, trace_blockProj_mul, basisState, basisStateMat, Matrix.single_apply,
    Landauer.ProbDist.pointMass]
  rw [Finset.sum_eq_single i]
  · by_cases h : b = blk i
    · subst h; simp
    · have h' : blk i ≠ b := Ne.symm h
      simp [h, h']
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- **Forced collisions under `k < n` pinching (pigeonhole on pure basis states):**
Whenever the number of blocks is strictly smaller than the basis dimension
(`Fintype.card β < Fintype.card ι`), the block-label record map `i ↦ blockDist blk (basisState i)`
is many-to-one:
1. `blk` is non-injective and admits no left inverse `β → ι`;
2. There exist two distinct pure basis states `basisState i₁ ≠ basisState i₂` that produce the
   **exact same** block-label record `blockDist blk (basisState i₁) = blockDist blk (basisState i₂)`. -/
theorem basisState_collision_of_card_lt (blk : ι → β)
    (hlt : Fintype.card β < Fintype.card ι) :
    ¬ Function.Injective blk ∧
    (¬ ∃ inv : β → ι, Function.LeftInverse inv blk) ∧
    ∃ i₁ i₂ : ι,
      i₁ ≠ i₂ ∧
      basisState i₁ ≠ basisState i₂ ∧
      blk i₁ = blk i₂ ∧
      blockDist blk (basisState i₁) = blockDist blk (basisState i₂) := by
  have hNotInj : ¬ Function.Injective blk := fun hInj =>
    not_le_of_gt hlt (Fintype.card_le_of_injective blk hInj)
  have hNoInv := TimeFromReversibleWhole.no_leftInverse_of_not_injective hNotInj
  have hColl : ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ blk i₁ = blk i₂ := by
    by_contra h
    push Not at h
    exact hNotInj fun i₁ i₂ heq => by
      by_contra hne
      exact h i₁ i₂ hne heq
  obtain ⟨i₁, i₂, hne, hblk⟩ := hColl
  refine ⟨hNotInj, hNoInv, i₁, i₂, hne, fun h => hne (basisState_injective h), hblk, ?_⟩
  rw [blockDist_basisState, blockDist_basisState, hblk]

omit [DecidableEq ι] in
/-- **Quantitative pigeonhole (merged alternatives in bits):**
Reusing `TimeFromReversibleWhole.exists_merged_fiber_ge` directly, for any nonempty basis `ι`
pinched onto `β` (`Nonempty β`), some block `b : β` merges a fiber of basis states of cardinality
`m_b` satisfying `|ι| ≤ |β| · m_b` and `log₂ |ι| - log₂ |β| ≤ log₂ m_b`. When `|β| < |ι|`,
necessarily `2 ≤ m_b` and `0 < log₂ m_b`. -/
theorem exists_block_merged_alternatives_ge [Nonempty ι] [Nonempty β] (blk : ι → β) :
    ∃ b : β,
      0 < (Finset.univ.filter (fun i : ι => blk i = b)).card ∧
      Fintype.card ι ≤ Fintype.card β * (Finset.univ.filter (fun i : ι => blk i = b)).card ∧
      Real.logb 2 (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card β : ℝ) ≤
        Real.logb 2 ((Finset.univ.filter (fun i : ι => blk i = b)).card : ℝ) ∧
      (Fintype.card β < Fintype.card ι →
        2 ≤ (Finset.univ.filter (fun i : ι => blk i = b)).card ∧
        0 < Real.logb 2 ((Finset.univ.filter (fun i : ι => blk i = b)).card : ℝ)) := by
  have hSpos : 0 < (Finset.univ : Finset ι).card := by
    simpa [Finset.card_univ] using Fintype.card_pos (α := ι)
  obtain ⟨b, hm⟩ := TimeFromReversibleWhole.exists_merged_fiber_ge (Finset.univ : Finset ι) blk
  have hfib_pos : 0 < (Finset.univ.filter (fun i : ι => blk i = b)).card := by
    by_contra h0
    have hz : (Finset.univ.filter (fun i : ι => blk i = b)).card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hm
    omega
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hιpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : (Fintype.card ι : ℝ) / (Fintype.card β : ℝ) ≤
      ((Finset.univ.filter (fun i : ι => blk i = b)).card : ℝ) := by
    rw [div_le_iff₀ hβpos]
    have hmR : (Fintype.card ι : ℝ) ≤
        (Fintype.card β : ℝ) * ((Finset.univ.filter (fun i : ι => blk i = b)).card : ℝ) := by
      simpa [Finset.card_univ] using (show ((Finset.univ : Finset ι).card : ℝ) ≤ _ from by
        exact_mod_cast hm)
    linarith
  have hlog : Real.logb 2 (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card β : ℝ) ≤
      Real.logb 2 ((Finset.univ.filter (fun i : ι => blk i = b)).card : ℝ) := by
    rw [← Real.logb_div hιpos.ne' hβpos.ne']
    exact Real.logb_le_logb_of_le one_lt_two (div_pos hιpos hβpos) hdiv
  refine ⟨b, hfib_pos, by simpa [Finset.card_univ] using hm, hlog, fun hlt => ?_⟩
  have hge2 : 2 ≤ (Finset.univ.filter (fun i : ι => blk i = b)).card := by
    by_contra hlt2
    have hle1 : (Finset.univ.filter (fun i : ι => blk i = b)).card ≤ 1 := by omega
    have hmul : Fintype.card β * (Finset.univ.filter (fun i : ι => blk i = b)).card ≤
        Fintype.card β * 1 := Nat.mul_le_mul_left _ hle1
    simp only [Finset.card_univ, mul_one] at hm hmul
    omega
  have h1lt : (1 : ℝ) < ((Finset.univ.filter (fun i : ι => blk i = b)).card : ℝ) := by
    exact_mod_cast (show 1 < (Finset.univ.filter (fun i : ι => blk i = b)).card by omega)
  exact ⟨hge2, Real.logb_pos one_lt_two h1lt⟩

/-- **Measurement cut as a `TimeFromReversibleWhole.FiniteCut`:**
Observing a micro-basis state `microObs : Omega → ι` of a reversible whole `W` and writing only
its block label `blk : ι → β` into the finite block register `β`. -/
def measurementCut {Omega : Type*} (microObs : Omega → ι) (blk : ι → β) :
    TimeFromReversibleWhole.FiniteCut Omega ι β where
  obs := microObs
  u _ i := blk i

omit [Fintype ι] [DecidableEq ι] [DecidableEq β] in
/-- `measurementCut` produces a clean record of the block label (`RecordRequiresErasure.IsCleanRecord`). -/
theorem measurementCut_isCleanRecord {Omega : Type*} (microObs : Omega → ι) (blk : ι → β) :
    RecordRequiresErasure.IsCleanRecord (measurementCut microObs blk) blk :=
  fun _ _ => rfl

omit [DecidableEq ι] [DecidableEq β] in
/-- When all `n = |ι|` basis states are realized by `microObs : Omega → ι` (`Surjective`),
the step-1 history count of `measurementCut` is `n` and its cut clock advances from `0` to
`log₂(n / k)` (when `k ≤ n`), i.e., `log₂` of the average merged alternatives per block.
When every block merges `m` alternatives (`n = k * m`), the clock advances by **exactly `log₂ m`**. -/
theorem measurementCut_step_one_clock {Omega : Type*} [Nonempty β]
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (microObs : Omega → ι) (hSurj : Function.Surjective microObs)
    (blk : ι → β) (hle : Fintype.card β ≤ Fintype.card ι) :
    let C := measurementCut microObs blk
    TimeFromReversibleWhole.histCount W C 1 = Fintype.card ι ∧
    TimeFromReversibleWhole.cutTime W C 0 = 0 ∧
    TimeFromReversibleWhole.cutTime W C 1 - TimeFromReversibleWhole.cutTime W C 0 =
      Real.logb 2 ((Fintype.card ι : ℝ) / (Fintype.card β : ℝ)) ∧
    (∀ m : ℕ, Fintype.card ι = Fintype.card β * m →
      TimeFromReversibleWhole.cutTime W C 1 - TimeFromReversibleWhole.cutTime W C 0 =
        Real.logb 2 (m : ℝ)) := by
  dsimp only
  set C := measurementCut microObs blk
  have hreal1 : TimeFromReversibleWhole.realizedHistories W C 1 = Set.univ := by
    ext h
    simp only [TimeFromReversibleWhole.realizedHistories, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨w, hw⟩ := hSurj (h 0)
    refine ⟨w, ?_⟩
    ext j
    fin_cases j
    simpa [TimeFromReversibleWhole.history, C, measurementCut] using hw
  have hcount1 : TimeFromReversibleWhole.histCount W C 1 = Fintype.card ι := by
    unfold TimeFromReversibleWhole.histCount
    rw [hreal1]
    simp
  have hzero : TimeFromReversibleWhole.cutTime W C 0 = 0 :=
    TimeFromReversibleWhole.cutTime_zero W C
  have hβpos : 0 < Fintype.card β := Fintype.card_pos
  have hιpos : 0 < Fintype.card ι := lt_of_lt_of_le hβpos hle
  have hβR : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr hβpos
  have hιR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hιpos
  have hleR : (Fintype.card β : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hle
  have hlog_nn : 0 ≤ Real.logb 2 (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card β : ℝ) := by
    have := Real.logb_le_logb_of_le one_lt_two hβR hleR
    linarith
  have hclk1 : TimeFromReversibleWhole.cutTime W C 1 =
      Real.logb 2 ((Fintype.card ι : ℝ) / (Fintype.card β : ℝ)) := by
    unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
    rw [hcount1, max_eq_right hlog_nn, Real.logb_div hιR.ne' hβR.ne']
  refine ⟨hcount1, hzero, by rw [hclk1, hzero, sub_zero], fun m hm => ?_⟩
  rw [hclk1, hzero, sub_zero, hm, Nat.cast_mul, mul_div_cancel_left₀ _ hβR.ne']

omit [DecidableEq ι] in
/-- **Full link to `TimeFromReversibleWhole.forced_erasure` on sequential measurements:**
For a reversible whole of basis trajectories `W = RecordRequiresErasure.movingSurfaceWhole ι`
(`2 ≤ |ι| = n`) pinched onto `k < n` blocks (`C = measurementCut (fun ω => ω 0) blk`):
1. `TimeFromReversibleWhole.RichHistory W C` holds;
2. `TimeFromReversibleWhole.forced_erasure W C b₀ hRich` fires: the cut's record map is
   eventually non-injective, some block merges at least `log₂(n^t) - log₂ k` bits of basis
   histories at every step `t`, and the one-step update has no left inverse;
3. At step `t = 1`, `cutTime W C 1 = log₂(n / k) > 0` (positive clock advance from the first
   pinch's merged alternatives); at every step `t ≥ 1`, `cutTime W C t = t · log₂ n - log₂ k`,
   so each subsequent measurement tick advances the clock by `log₂ n` bits;
4. Under any `CutThermodynamicBridge`, Landauer heat backs the clock:
   `k_B T ln 2 · cutTime W C t ≤ (bridge.run t).totalHeat`;
5. Under any globally reversible joint evolution realizing the measurement update, all `k` prior
   register states inject into the unread whole (`TimeFromReversibleWhole.erased_goes_to_whole`). -/
theorem measurement_cut_forced_erasure_and_clock
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    [Nonempty β] (blk : ι → β)
    (hn : 2 ≤ Fintype.card ι) (hlt : Fintype.card β < Fintype.card ι)
    (b₀ : β)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge
      (RecordRequiresErasure.movingSurfaceWhole ι)
      (measurementCut (fun ω : ℤ → ι => ω 0) blk) Cell bath) :
    let W := RecordRequiresErasure.movingSurfaceWhole ι
    let C := measurementCut (fun ω : ℤ → ι => ω 0) blk
    TimeFromReversibleWhole.RichHistory W C ∧
    (∃ t₀ : ℕ, ∀ t ≥ t₀,
      ¬ Set.InjOn (TimeFromReversibleWhole.foldHistory C b₀)
          (TimeFromReversibleWhole.realizedHistories W C t) ∧
      ¬ Function.Injective (TimeFromReversibleWhole.recordAt W C b₀ t)) ∧
    (¬ Function.Injective (Function.uncurry C.u) ∧
      ¬ ∃ inv : β → β × ι, Function.LeftInverse inv (Function.uncurry C.u)) ∧
    TimeFromReversibleWhole.cutTime W C 1 =
      Real.logb 2 ((Fintype.card ι : ℝ) / (Fintype.card β : ℝ)) ∧
    0 < TimeFromReversibleWhole.cutTime W C 1 ∧
    (∀ t : ℕ, 1 ≤ t →
      TimeFromReversibleWhole.cutTime W C t =
        (t : ℝ) * Real.logb 2 (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card β : ℝ)) ∧
    (∀ t : ℕ, 1 ≤ t →
      TimeFromReversibleWhole.cutTime W C (t + 1) - TimeFromReversibleWhole.cutTime W C t =
        Real.logb 2 (Fintype.card ι : ℝ)) ∧
    (∀ t : ℕ, bath.kT * Real.log 2 * TimeFromReversibleWhole.cutTime W C t ≤
      (bridge.run t).totalHeat) ∧
    (∀ (F : ((ℤ → ι) × β) ≃ ((ℤ → ι) × β)) (ω : ℤ → ι),
      (∀ b : β, (F (ω, b)).2 = blk (ω 0)) →
      Function.Injective (fun b : β => (F (ω, b)).1)) := by
  dsimp only
  let W := RecordRequiresErasure.movingSurfaceWhole ι
  let C := measurementCut (fun ω : ℤ → ι => ω 0) blk
  have hCeq : C = RecordRequiresErasure.movingSurfaceCut ι β blk := rfl
  have hRich : TimeFromReversibleWhole.RichHistory W C :=
    RecordRequiresErasure.movingSurfaceCut_richHistory hn blk
  have hForced := TimeFromReversibleWhole.forced_erasure W C b₀ hRich
  have hSurj : Function.Surjective (fun ω : ℤ → ι => ω 0) :=
    fun i => ⟨fun _ => i, rfl⟩
  have hStep1 := measurementCut_step_one_clock W (fun ω : ℤ → ι => ω 0) hSurj blk hlt.le
  have hβpos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_gt1 : 1 < (Fintype.card ι : ℝ) / (Fintype.card β : ℝ) := by
    rw [one_lt_div hβpos]
    exact_mod_cast hlt
  have hclk1_eq : TimeFromReversibleWhole.cutTime W C 1 =
      Real.logb 2 ((Fintype.card ι : ℝ) / (Fintype.card β : ℝ)) := by
    have := hStep1.2.2.1
    rw [hStep1.2.1, sub_zero] at this
    exact this
  have hclk1_pos : 0 < TimeFromReversibleWhole.cutTime W C 1 := by
    rw [hclk1_eq]
    exact Real.logb_pos one_lt_two hdiv_gt1
  have hclk_ge1 : ∀ t : ℕ, 1 ≤ t →
      TimeFromReversibleWhole.cutTime W C t =
        (t : ℝ) * Real.logb 2 (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card β : ℝ) := by
    intro t ht
    rw [hCeq, RecordRequiresErasure.movingSurfaceCut_cutTime_eq hn blk t]
    have hlogι_nn : 0 ≤ Real.logb 2 (Fintype.card ι : ℝ) := by
      have := RecordRequiresErasure.logb_card_ge_one hn
      linarith
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hlog_le : Real.logb 2 (Fintype.card β : ℝ) ≤ Real.logb 2 (Fintype.card ι : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hβpos (by exact_mod_cast hlt.le)
    have hnn : 0 ≤ (t : ℝ) * Real.logb 2 (Fintype.card ι : ℝ) -
        Real.logb 2 (Fintype.card β : ℝ) := by
      have hmul : 1 * Real.logb 2 (Fintype.card ι : ℝ) ≤
          (t : ℝ) * Real.logb 2 (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_right ht1 hlogι_nn
      linarith
    exact max_eq_right hnn
  have hclk_step : ∀ t : ℕ, 1 ≤ t →
      TimeFromReversibleWhole.cutTime W C (t + 1) - TimeFromReversibleWhole.cutTime W C t =
        Real.logb 2 (Fintype.card ι : ℝ) := by
    intro t ht
    rw [hclk_ge1 (t + 1) (by omega), hclk_ge1 t ht]
    push_cast
    ring
  have hExport : ∀ (F : ((ℤ → ι) × β) ≃ ((ℤ → ι) × β)) (ω : ℤ → ι),
      (∀ b : β, (F (ω, b)).2 = blk (ω 0)) →
      Function.Injective (fun b : β => (F (ω, b)).1) := by
    intro F ω hF b₁ b₂ hEq
    by_contra hne
    exact TimeFromReversibleWhole.erased_goes_to_whole F hne ((hF b₁).trans (hF b₂).symm) hEq
  exact ⟨hRich, hForced.1, ⟨hForced.2.2.1, hForced.2.2.2.1⟩, hclk1_eq, hclk1_pos,
    hclk_ge1, hclk_step, fun t => (TimeFromReversibleWhole.landauer_per_merge W C bridge t).2.1,
    hExport⟩

end CollisionAndClock

/-! ## Section 5: Countermodels -/

section Countermodels

/-- Unitary conjugation channel `ρ ↦ U ρ Uᴴ` (no cut, globally reversible). -/
def unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * ρ * Uᴴ

/-- Unitary conjugation preserves Hermiticity. -/
theorem unitaryConj_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    (unitaryConj U ρ).IsHermitian := by
  change (U * ρ * Uᴴ)ᴴ = U * ρ * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]

/-- Unitary conjugation preserves positive semidefiniteness. -/
theorem unitaryConj_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (unitaryConj U ρ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same U

/-- Unitary conjugation is trace-preserving when `Uᴴ U = 1`. -/
theorem unitaryConj_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : Matrix ι ι ℂ) :
    (unitaryConj U ρ).trace = ρ.trace := by
  unfold unitaryConj
  rw [Matrix.trace_mul_comm (U * ρ) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Unitary conjugation is two-sided invertible (`Uᴴ (U ρ Uᴴ) U = ρ`). -/
theorem unitaryConj_invertible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (ρ : Matrix ι ι ℂ) :
    unitaryConj Uᴴ (unitaryConj U ρ) = ρ ∧
    unitaryConj U (unitaryConj Uᴴ ρ) = ρ := by
  unfold unitaryConj
  rw [Matrix.conjTranspose_conjTranspose]
  constructor
  · calc Uᴴ * (U * ρ * Uᴴ) * U = (Uᴴ * U) * ρ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
  · calc U * (Uᴴ * ρ * U) * Uᴴ = (U * Uᴴ) * ρ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]

/-- Unitary conjugation on `DensityMatrix ι`. -/
def unitaryConjDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : DensityMatrix ι) : DensityMatrix ι where
  mat := unitaryConj U ρ.mat
  posSemidef := unitaryConj_posSemidef U ρ.posSemidef
  trace_eq_one := by rw [unitaryConj_trace hU, ρ.trace_eq_one]

/-- Unitary conjugation preserves purity exactly (`Tr((U ρ Uᴴ)²) = Tr(ρ²)`). -/
theorem purity_unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : Matrix ι ι ℂ) :
    purity (unitaryConj U ρ) = purity ρ := by
  unfold purity unitaryConj
  congr 1
  calc
    (U * ρ * Uᴴ * (U * ρ * Uᴴ)).trace
        = (U * ρ * (Uᴴ * U) * ρ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (U * ρ * ρ * Uᴴ).trace := by rw [hU, Matrix.mul_one]
    _ = (Uᴴ * (U * ρ * ρ)).trace := Matrix.trace_mul_comm _ Uᴴ
    _ = ((Uᴴ * U) * (ρ * ρ)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * ρ).trace := by rw [hU, Matrix.one_mul]

/-- Unitary conjugation preserves Rényi-2 entropy exactly. -/
theorem renyi2Entropy_unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : Matrix ι ι ℂ) :
    renyi2Entropy (unitaryConj U ρ) = renyi2Entropy ρ := by
  unfold renyi2Entropy
  rw [purity_unitaryConj hU]

/-- Unitary conjugation preserves von Neumann entropy exactly (`S(U ρ Uᴴ) = S(ρ)`). -/
theorem vonNeumann_unitaryConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (unitaryConjDensity hU ρ) = vonNeumannEntropy ρ := by
  have hchar : (unitaryConjDensity hU ρ).mat.charpoly = ρ.mat.charpoly := by
    change (U * ρ.mat * Uᴴ).charpoly = ρ.mat.charpoly
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hr1 := (unitaryConjDensity hU ρ).isHermitian.roots_charpoly_eq_eigenvalues
  have hr2 := ρ.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hchar, hr2] at hr1
  have hre := congrArg (Multiset.map Complex.re) hr1
  simp only [Multiset.map_map, Function.comp_def] at hre
  have hsum := congrArg (fun s => (s.map Real.negMulLog).sum) hre
  simp only [Multiset.map_map, Function.comp_def] at hsum
  simp only [vonNeumannEntropy, Finset.sum_eq_multiset_sum]
  exact hsum.symm

/-- **Countermodel 1 (`k = n` with `ρ` already diagonal ⇒ zero discard, zero entropy change,
zero first-step clock advance, zero heat):**
Take `ι = Fin n`, `β = Fin n`, `blk = id : Fin n → Fin n` (`k = n`), and a diagonal density
matrix `ρ` (`∀ i j, i ≠ j → ρ.mat i j = 0`). Then:
1. **Zero discard:** `pinch id ρ.mat = ρ.mat`, `offBlock id ρ.mat = 0`, `offBlockNormSq id ρ.mat = 0`;
2. **Zero entropy change:** `purity`, `renyi2Entropy`, and `vonNeumannEntropy` are all unchanged;
3. **Zero collisions & zero step-1 clock advance:** `blk = id` is injective and
   `cutTime W (measurementCut microObs id) 1 = 0` for any surjective `microObs`;
4. **Zero heat:** there exists an explicit zero-heat (`heat = 0`) thermodynamic process on
   `blockDist id ρ` (the identity transition, since no state is discarded), and for any pure
   diagonal basis state `ρ = basisState i` there exists a zero-heat (`heat = 0`) clean write onto
   the register holding `blockDist id (basisState i)` via
   `RecordRequiresErasure.write_free_only_onto_blank`. -/
theorem countermodel_diagonal_k_eq_n {n : ℕ} [NeZero n]
    {Omega Src : Type*} [Fintype Src]
    (bath : Landauer.ThermalBath)
    (ρ : DensityMatrix (Fin n))
    (hdiag : ∀ i j : Fin n, i ≠ j → ρ.mat i j = 0)
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (microObs : Omega → Fin n) (hSurj : Function.Surjective microObs)
    (pSrc : Landauer.ProbDist Src) (read : Src → Fin n) (i₀ : Fin n) :
    let blk : Fin n → Fin n := id
    pinch blk ρ.mat = ρ.mat ∧
    offBlock blk ρ.mat = 0 ∧
    offBlockNormSq blk ρ.mat = 0 ∧
    purity (pinch blk ρ.mat) = purity ρ.mat ∧
    renyi2Entropy (pinch blk ρ.mat) = renyi2Entropy ρ.mat ∧
    vonNeumannEntropy (pinchDensity blk ρ) = vonNeumannEntropy ρ ∧
    Function.Injective blk ∧
    TimeFromReversibleWhole.cutTime W (measurementCut microObs blk) 1 = 0 ∧
    (∃ proc : Landauer.ThermodynamicProcess (Ω := Fin n) bath,
      proc.initial = blockDist blk ρ ∧ proc.final = blockDist blk ρ ∧ proc.heat = 0) ∧
    (∃ w : Landauer.ThermodynamicProcess (Ω := Src × Fin n) bath,
      w.initial = pSrc.prod (blockDist blk (basisState i₀)) ∧
      w.final = FeedbackBound.codeReadoutJoint pSrc read ∧
      w.heat = 0) := by
  dsimp only
  have hbd : IsBlockDiagonal (id : Fin n → Fin n) ρ.mat := fun i j hij => hdiag i j hij
  have hpinch : pinch (id : Fin n → Fin n) ρ.mat = ρ.mat :=
    (pinch_eq_self_iff id ρ.mat).mpr hbd
  have hoff : offBlock (id : Fin n → Fin n) ρ.mat = 0 :=
    (offBlock_eq_zero_iff id ρ.mat).mpr hbd
  have hnsq : offBlockNormSq (id : Fin n → Fin n) ρ.mat = 0 :=
    (offBlockNormSq_eq_zero_iff id ρ.mat).mpr hbd
  have hpur : purity (pinch (id : Fin n → Fin n) ρ.mat) = purity ρ.mat := by rw [hpinch]
  have hr2 : renyi2Entropy (pinch (id : Fin n → Fin n) ρ.mat) = renyi2Entropy ρ.mat := by
    rw [hpinch]
  have hvn : vonNeumannEntropy (pinchDensity (id : Fin n → Fin n) ρ) = vonNeumannEntropy ρ :=
    (vonNeumann_pinch_eq_iff id ρ).mpr hbd
  have hStep := measurementCut_step_one_clock W microObs hSurj (id : Fin n → Fin n) le_rfl
  have hclk0 : TimeFromReversibleWhole.cutTime W (measurementCut microObs id) 1 = 0 := by
    have hdiff := hStep.2.2.1
    rw [hStep.2.1, sub_zero] at hdiff
    have hpos : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
      simp [NeZero.ne n]
    rw [div_self hpos, Real.logb_one] at hdiff
    exact hdiff
  let idProc : Landauer.ThermodynamicProcess (Ω := Fin n) bath :=
    { initial := blockDist id ρ
      final := blockDist id ρ
      heat := 0
      second_law := by simp [Landauer.ThermalBath.entropyChange] }
  have hWrite0 : ∃ w : Landauer.ThermodynamicProcess (Ω := Src × Fin n) bath,
      w.initial = pSrc.prod (blockDist id (basisState i₀)) ∧
      w.final = FeedbackBound.codeReadoutJoint pSrc read ∧
      w.heat = 0 := by
    have hwf := (RecordRequiresErasure.write_free_only_onto_blank bath pSrc
      (blockDist id (basisState i₀)) read).2.1
    exact hwf.mpr ⟨i₀, blockDist_basisState id i₀⟩
  exact ⟨hpinch, hoff, hnsq, hpur, hr2, hvn, Function.injective_id, hclk0,
    ⟨idProc, rfl, rfl, rfl⟩, hWrite0⟩

/-- **Countermodel 2 (Unitary conjugation — no cut — changes no entropy):**
For any finite-dimensional unitary `U` (`U * Uᴴ = 1`, `Uᴴ * U = 1`) and any density matrix `ρ`:
1. `U ρ Uᴴ` is trace-preserving, positive semidefinite, and two-sided invertible;
2. Purity, Rényi-2 entropy, and von Neumann entropy are strictly unchanged;
3. In particular, the global measurement interaction `measurementDilation blk b₀ ρ` on `ι × β`
   preserves purity, Rényi-2 entropy, and von Neumann entropy of the joint state `ρ ⊗ |b₀⟩⟨b₀|` —
   entropy increases **only** when the partial-trace cut discards the pointer subsystem. -/
theorem countermodel_unitary_no_cut {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β]
    (U : Matrix ι ι ℂ) (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (ρ : DensityMatrix ι) (blk : ι → β) (b₀ : β) :
    (unitaryConj U ρ.mat).trace = ρ.mat.trace ∧
    (unitaryConj U ρ.mat).PosSemidef ∧
    unitaryConj Uᴴ (unitaryConj U ρ.mat) = ρ.mat ∧
    purity (unitaryConj U ρ.mat) = purity ρ.mat ∧
    renyi2Entropy (unitaryConj U ρ.mat) = renyi2Entropy ρ.mat ∧
    vonNeumannEntropy (unitaryConjDensity hU₂ ρ) = vonNeumannEntropy ρ ∧
    purity (measurementDilation blk b₀ ρ.mat) = purity (initialJointState ρ.mat b₀) ∧
    renyi2Entropy (measurementDilation blk b₀ ρ.mat) =
      renyi2Entropy (initialJointState ρ.mat b₀) ∧
    vonNeumannEntropy (unitaryConjDensity (measurementUnitary_isUnitary blk b₀).2
      (initialJointDensity ρ b₀)) =
      vonNeumannEntropy (initialJointDensity ρ b₀) := by
  have hUm := measurementUnitary_isUnitary blk b₀
  refine ⟨unitaryConj_trace hU₂ ρ.mat, unitaryConj_posSemidef U ρ.posSemidef,
    (unitaryConj_invertible hU₁ hU₂ ρ.mat).1,
    purity_unitaryConj hU₂ ρ.mat, renyi2Entropy_unitaryConj hU₂ ρ.mat,
    vonNeumann_unitaryConj hU₂ ρ,
    purity_unitaryConj hUm.2 (initialJointState ρ.mat b₀),
    renyi2Entropy_unitaryConj hUm.2 (initialJointState ρ.mat b₀),
    vonNeumann_unitaryConj hUm.2 (initialJointDensity ρ b₀)⟩

end Countermodels

end

end Unification.MeasurementAsErasure

-- Audit coverage: verify every theorem uses only the standard three axioms
-- (`propext`, `Classical.choice`, `Quot.sound`)
#print axioms Unification.MeasurementAsErasure.DensityMatrix.isHermitian
#print axioms Unification.MeasurementAsErasure.DensityMatrix.diag_nonneg_re
#print axioms Unification.MeasurementAsErasure.DensityMatrix.diag_eq_ofReal
#print axioms Unification.MeasurementAsErasure.DensityMatrix.sum_eigenvalues_eq_one
#print axioms Unification.MeasurementAsErasure.blockProj_apply
#print axioms Unification.MeasurementAsErasure.blockProj_isHermitian
#print axioms Unification.MeasurementAsErasure.blockProj_conjTranspose
#print axioms Unification.MeasurementAsErasure.blockProj_mul
#print axioms Unification.MeasurementAsErasure.blockProj_mul_same
#print axioms Unification.MeasurementAsErasure.blockProj_mul_ne
#print axioms Unification.MeasurementAsErasure.sum_blockProj
#print axioms Unification.MeasurementAsErasure.blockProj_posSemidef
#print axioms Unification.MeasurementAsErasure.pinch_apply
#print axioms Unification.MeasurementAsErasure.pinch_kills_offBlock
#print axioms Unification.MeasurementAsErasure.pinch_preserves_inBlock
#print axioms Unification.MeasurementAsErasure.pinch_trace
#print axioms Unification.MeasurementAsErasure.pinch_idempotent
#print axioms Unification.MeasurementAsErasure.pinch_add
#print axioms Unification.MeasurementAsErasure.pinch_smul
#print axioms Unification.MeasurementAsErasure.pinch_isHermitian
#print axioms Unification.MeasurementAsErasure.pinch_posSemidef
#print axioms Unification.MeasurementAsErasure.pinchDensity_mat
#print axioms Unification.MeasurementAsErasure.pinch_eq_self_iff
#print axioms Unification.MeasurementAsErasure.pinch_isBlockDiagonal
#print axioms Unification.MeasurementAsErasure.isBlockDiagonal_iff_commutes_blockProj
#print axioms Unification.MeasurementAsErasure.center_of_blockDiagonal_iff
#print axioms Unification.MeasurementAsErasure.measurementUnitary_conjTranspose
#print axioms Unification.MeasurementAsErasure.measurementUnitary_isUnitary
#print axioms Unification.MeasurementAsErasure.initialJointState_posSemidef
#print axioms Unification.MeasurementAsErasure.initialJointState_trace
#print axioms Unification.MeasurementAsErasure.measurementDilation_apply
#print axioms Unification.MeasurementAsErasure.partialTraceRight_eq_quantum
#print axioms Unification.MeasurementAsErasure.partialTraceLeft_eq_quantum
#print axioms Unification.MeasurementAsErasure.partialTraceRight_measurementDilation
#print axioms Unification.MeasurementAsErasure.partialTraceLeft_measurementDilation
#print axioms Unification.MeasurementAsErasure.trace_blockProj_mul
#print axioms Unification.MeasurementAsErasure.trace_blockProj_mul_eq_sandwich
#print axioms Unification.MeasurementAsErasure.trace_blockProj_mul_nonneg
#print axioms Unification.MeasurementAsErasure.blockDist_prob
#print axioms Unification.MeasurementAsErasure.blockDist_prob_ofReal
#print axioms Unification.MeasurementAsErasure.blockDist_pinch
#print axioms Unification.MeasurementAsErasure.block_diagonalisation_as_cut
#print axioms Unification.MeasurementAsErasure.offBlock_apply
#print axioms Unification.MeasurementAsErasure.eq_pinch_add_offBlock
#print axioms Unification.MeasurementAsErasure.offBlock_eq_zero_iff
#print axioms Unification.MeasurementAsErasure.offBlock_trace
#print axioms Unification.MeasurementAsErasure.offBlock_isHermitian
#print axioms Unification.MeasurementAsErasure.offBlockNormSq_nonneg
#print axioms Unification.MeasurementAsErasure.offBlockNormSq_eq_zero_iff
#print axioms Unification.MeasurementAsErasure.offBlockNormSq_pos_iff
#print axioms Unification.MeasurementAsErasure.purity_eq_sum_norm_sq
#print axioms Unification.MeasurementAsErasure.purity_offBlock_eq_normSq
#print axioms Unification.MeasurementAsErasure.purity_eq_pinch_add_offBlock
#print axioms Unification.MeasurementAsErasure.purity_pinch_le
#print axioms Unification.MeasurementAsErasure.purity_pinch_eq_iff
#print axioms Unification.MeasurementAsErasure.purity_pinch_lt_iff
#print axioms Unification.MeasurementAsErasure.purity_pos
#print axioms Unification.MeasurementAsErasure.renyi2Entropy_pinch_ge
#print axioms Unification.MeasurementAsErasure.renyi2Entropy_pinch_gt_iff
#print axioms Unification.MeasurementAsErasure.vonNeumannEntropy_eq_neg_trace_log
#print axioms Unification.MeasurementAsErasure.ker_pinch_le_ker
#print axioms Unification.MeasurementAsErasure.commutes_spectralMap_of_commutes
#print axioms Unification.MeasurementAsErasure.quantumRelEnt_nonneg_and_eq_zero_iff
#print axioms Unification.MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt
#print axioms Unification.MeasurementAsErasure.vonNeumann_pinch_ge
#print axioms Unification.MeasurementAsErasure.vonNeumann_pinch_eq_iff
#print axioms Unification.MeasurementAsErasure.vonNeumann_pinch_gt_iff
#print axioms Unification.MeasurementAsErasure.erasure_content_of_pinching
#print axioms Unification.MeasurementAsErasure.shannonEntropyBits_eq_landauer
#print axioms Unification.MeasurementAsErasure.landauer_mul_shannonEntropyBits
#print axioms Unification.MeasurementAsErasure.shannonEntropyBits_le_logb_card
#print axioms Unification.MeasurementAsErasure.blockRecord_average_heat_ge
#print axioms Unification.MeasurementAsErasure.blockRecord_strictly_positive_heat_of_two_blocks
#print axioms Unification.MeasurementAsErasure.blockRecord_universal_register_heat_ge
#print axioms Unification.MeasurementAsErasure.basisStateMat_posSemidef
#print axioms Unification.MeasurementAsErasure.basisStateMat_trace
#print axioms Unification.MeasurementAsErasure.basisState_injective
#print axioms Unification.MeasurementAsErasure.pinch_basisState
#print axioms Unification.MeasurementAsErasure.blockDist_basisState
#print axioms Unification.MeasurementAsErasure.basisState_collision_of_card_lt
#print axioms Unification.MeasurementAsErasure.exists_block_merged_alternatives_ge
#print axioms Unification.MeasurementAsErasure.measurementCut_isCleanRecord
#print axioms Unification.MeasurementAsErasure.measurementCut_step_one_clock
#print axioms Unification.MeasurementAsErasure.measurement_cut_forced_erasure_and_clock
#print axioms Unification.MeasurementAsErasure.unitaryConj_isHermitian
#print axioms Unification.MeasurementAsErasure.unitaryConj_posSemidef
#print axioms Unification.MeasurementAsErasure.unitaryConj_trace
#print axioms Unification.MeasurementAsErasure.unitaryConj_invertible
#print axioms Unification.MeasurementAsErasure.purity_unitaryConj
#print axioms Unification.MeasurementAsErasure.renyi2Entropy_unitaryConj
#print axioms Unification.MeasurementAsErasure.vonNeumann_unitaryConj
#print axioms Unification.MeasurementAsErasure.countermodel_diagonal_k_eq_n
#print axioms Unification.MeasurementAsErasure.countermodel_unitary_no_cut
