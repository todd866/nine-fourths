import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import Unification.MeasurementAsErasure
import Unification.RecordRequiresErasure
import Unification.TimeFromReversibleWhole

/-!
# Echo Recoverability vs. Record Formation (`Unification.EchoRecord`)

Formalizes echo recoverability vs. record formation on the reversible-whole / finite-cut
spine (importing `MeasurementAsErasure`, `RecordRequiresErasure`, and
`TimeFromReversibleWhole`):

- **One reversible whole (`P1`):** forward evolution is a bijection `W.T^[t]` on the whole `Omega`
  (or unitary conjugation `ρ ↦ U ρ Uᴴ` on `ℂ^ι`), and the **echo** is its exact inverse `W.T.symm^[t]`
  (or `ρ ↦ Uᴴ ρ U`). Without a record-forming merge/pinch at the cut, the echo recovers the initial
  state with fidelity `1` and zero heat.
- **Record formation at the cut (`P2`, `P3`):** forming a record merges alternatives at the cut
  (combinatorially: a non-injective map `rec : M → M`; quantum-mechanically: coupling to a pointer
  via `MeasurementAsErasure.measurementDilation` and taking the partial-trace cut `pinch blk`).
  Once a record is formed, the echo fails to recover the initial cut state **precisely** to the
  extent of the erased alternatives/coherences, and each recorded bit raises the minimal Landauer
  erasure heat while lowering the maximal achievable echo fidelity.

## Main results

1. **Combinatorial whole & cut echo (`Section 1`):**
   - `whole_echo_exact`: in any `ReversibleWhole Omega`, `W.T.symm^[t] (W.T^[t] w) = w`.
   - `cut_echo_recovers_iff_no_merge`: a cut update `rec : M → M` admits a left-inverse echo
     recovery **if and only if** `rec` is injective (no merge at the cut).
   - `clean_record_forbids_cut_echo`: any clean record (`RecordRequiresErasure.IsCleanRecord`) on a
     nontrivial memory (`2 ≤ |M|`) forbids cut echo recovery and forces all `|M|` merged prior
     cut states into the unread whole under any globally reversible joint map.

2. **Quantum unitary echo vs. block-pinching record (`Section 2`):**
   - `unrecordedEcho_eq_initial`: without a record, `Uᴴ (U ρ Uᴴ) U = ρ` identically.
   - `recordedEcho_eq_initial_iff_no_record_erasure`: with a turnaround record `pinchDensity blk`
     (the exact partial trace of `MeasurementAsErasure.measurementDilation`),
     `recordedEcho hU₁ hU₂ blk ρ = ρ` **iff** `IsBlockDiagonal blk (unitaryConj U ρ.mat)`
     **iff** `offBlockNormSq blk (unitaryConj U ρ.mat) = 0`
     **iff** `vonNeumannEntropy (recordedEcho ...) = vonNeumannEntropy ρ`.
   - **Pythagorean echo-fidelity drop (`echoOverlap_recorded_eq_purity_sub_offBlock`):**
     For `echoOverlap ρ σ := (ρ.mat * σ.mat).trace.re` (the exact Uhlmann fidelity `⟨ψ|σ|ψ⟩` for
     any pure initial state `ρ = |ψ⟩⟨ψ|`),
     `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = purity (pinch blk (U ρ Uᴴ)) = purity ρ - offBlockNormSq blk (U ρ Uᴴ)`.
     For any pure initial state (`purity ρ.mat = 1`), `echoOverlap = 1 ↔ IsBlockDiagonal blk (U ρ Uᴴ)`.

3. **Quantitative recorded-bits vs. echo-fidelity & Landauer-heat tradeoffs (`Section 3`):**
   - **Block collision-probability ceiling (`echoOverlap_recorded_le_collisionProb`):**
     For **every** density matrix `ρ` (pure or mixed) and every block cut `blk : ι → β`,
     `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ collisionProb (blockDist blk (U ρ Uᴴ))`,
     where `collisionProb p = ∑ b, (p.prob b)² = 2^(-H₂_coll(p))`.
   - **Exact `2^(-b)` Rényi-2 recorded-bits law (`echoOverlap_recorded_le_two_pow_neg_collisionBits`):**
     `echoOverlap ρ (recordedEcho ...) ≤ 2 ^ (-collisionEntropyBits p)`.
     For a uniform `k`-outcome record (`b = log₂ k` recorded bits), **simultaneously**
     `echoOverlap ≤ 2^(-b) = 1/k` **and** every full-register recording/reset pays Landauer heat
     `k_B T ln 2 · b ≤ heat` (`uniform_record_echo_and_heat_tradeoff`).
   - **General Shannon-bits echo-fidelity & Landauer-heat theorem (`recorded_bits_echo_heat_tradeoff`):**
     For **any** `k`-block distribution `p = blockDist blk (U ρ Uᴴ)` (`2 ≤ k = |β|`), proving
     the elementary sharp bound `H(p) ≤ (2 + ln k) √(1 - collisionProb p)` yields **simultaneously**:
     - `echoOverlap ρ (recordedEcho ...) ≤ 1 - (ln 2 · H₂(p) / (2 + ln k))²`,
     - `k_B T ln 2 · H₂(p) ≤ heat` for every full-register clean overwrite or reset of `p`
       (via `MeasurementAsErasure.blockRecord_average_heat_ge` / `RecordRequiresErasure`),
     - strictly `< 1` echo fidelity and strictly `> 0` Landauer heat whenever two distinct blocks
       carry positive probability.

4. **Exact 1-qubit partial-record model of Test (a) (`Section 4`):**
   - Models the tunable heteronuclear controlled-rotation coupling `θ ∈ [0, π/4]` on `Fin 2`
     with initial coherent state `plusState = |+⟩⟨+|` and post-echo state
     `partialRecordEcho θ = ½ [[1, cos(2θ)], [cos(2θ), 1]]`:
     - `echoOverlap plusState (partialRecordEcho θ) = (Real.cos θ)²` (exact Uhlmann fidelity);
     - `partialRecord_echo_full_recovery_iff`: `echoOverlap = 1 ↔ Real.sin θ = 0`;
     - `partialRecord_echo_and_heat_monotone_tradeoff`: on `[0, π/4]`, as `θ` sweeps from `0`
       (0 bits) to `π/4` (1 full bit), `echoOverlap` decreases strictly from `1` to `1/2`,
       while the recorded-bit entropy `shannonEntropyBits (partialRecordDist θ)` and the minimal
       Landauer erasure heat `k_B T ln 2 · H₂(partialRecordDist θ)` increase strictly from `0` to
       `1` bit (`k_B T ln 2`), with exact full-bit pinch match `partialRecordEcho (π/4) = pinchDensity id plusState`.

5. **Countermodels (`Section 5`):**
   - `countermodel_global_unitary_no_cut_perfect_echo`: entangling system and pointer via
     `measurementUnitary blk b₀` **without** taking the partial-trace cut / reset allows exact
     global echo `(measurementUnitary blk b₀)ᴴ` with fidelity `1`, zero entropy increase, and
     zero heat (modeling the coherent-echo control arm vs. the dissipative-record arm).
   - `countermodel_blockDiagonal_no_echo_loss`: when `U ρ Uᴴ` is already block-diagonal, pinching
     causes zero echo fidelity loss and zero entropy jump.

## Physical Status (**CONJECTURE**)

All theorems in this file are mathematical theorems about finite cuts, finite-dimensional complex
density matrices, and `Landauer.ThermodynamicProcess`. **CONJECTURE (physical identification, not
proved in Lean):** identifying `plusState`, `unitaryConj`, `partialRecordEcho θ`, and `bath` with
the $^{31}\text{P}$–$^1\text{H}$ (or $^{13}\text{C}$–$^1\text{H}$) liquid-state nuclear spin
ensemble, RF/gradient echo sequence, selective ancilla crusher/reset, and spin-temperature
calorimetry on a clinical 3.0 T MRI scanner is an empirical physics bridge to be tested
experimentally.

All proofs are complete and verified against `[propext, Classical.choice, Quot.sound]` only.
-/

namespace Unification.EchoRecord

open Matrix Finset Filter
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

/-! ## Section 1: Combinatorial Reversible Whole and Cut Echo -/

section CombinatorialEcho

variable {Omega O M : Type*} [Fintype M]

/-- **Whole echo is always exact:** in any reversible whole `W`, applying the inverse evolution
`W.T.symm^[t]` after `W.T^[t]` recovers every state `w : Omega` identically. -/
theorem whole_echo_exact (W : TimeFromReversibleWhole.ReversibleWhole Omega) (t : ℕ) (w : Omega) :
    W.T.symm^[t] (W.T^[t] w) = w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', W.T.symm_apply_apply]
    exact ih

/-- Forward-after-backward whole echo is also exact. -/
theorem whole_echo_exact_symm (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (t : ℕ) (w : Omega) :
    W.T^[t] (W.T.symm^[t] w) = w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', W.T.apply_symm_apply]
    exact ih

/-- A cut map `rec : M → M` admits **exact echo recovery** if there exists a recovery map
`echo : M → M` restoring every initial cut state (`∀ m, echo (rec m) = m`). -/
def HasEchoRecovery (rec : M → M) : Prop :=
  ∃ echo : M → M, Function.LeftInverse echo rec

omit [Fintype M] in
/-- **No-merge criterion for cut echo recovery:**
On a finite cut memory `M`, a record-formation map `rec : M → M` admits exact echo recovery
**if and only if** `rec` is injective (equivalently, no two distinct cut states are merged). -/
theorem cut_echo_recovers_iff_no_merge (rec : M → M) :
    HasEchoRecovery rec ↔ Function.Injective rec := by
  constructor
  · rintro ⟨echo, hinv⟩ m₁ m₂ heq
    have := congrArg echo heq
    simpa [hinv m₁, hinv m₂] using this
  · intro hinj
    by_cases hne : Nonempty M
    · exact ⟨Function.invFun rec, Function.leftInverse_invFun hinj⟩
    · refine ⟨fun m => False.elim (hne ⟨m⟩), fun m => False.elim (hne ⟨m⟩)⟩

omit [Fintype M] in
/-- Equivalent formulation in terms of absence of merged pairs. -/
theorem cut_echo_recovers_iff_no_merged_pair (rec : M → M) :
    HasEchoRecovery rec ↔ ¬ ∃ m₁ m₂ : M, m₁ ≠ m₂ ∧ rec m₁ = rec m₂ := by
  rw [cut_echo_recovers_iff_no_merge, Function.Injective]
  constructor
  · rintro hinj ⟨m₁, m₂, hne, heq⟩
    exact hne (hinj heq)
  · intro hno m₁ m₂ heq
    by_contra hne
    exact hno ⟨m₁, m₂, hne, heq⟩

/-- **Clean records forbid cut echo recovery and export erased distinctions to the whole:**
For any clean-record cut (`RecordRequiresErasure.IsCleanRecord C f`) on a nontrivial finite memory
(`2 ≤ |M|`), no fixed-observation slice admits cut echo recovery, and any globally reversible joint
map realizing the write injects all `|M|` merged prior cut states into the unread whole `Omega`. -/
theorem clean_record_forbids_cut_echo [DecidableEq M]
    (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M)
    (hClean : RecordRequiresErasure.IsCleanRecord C f) (hM : 2 ≤ Fintype.card M) :
    (∀ o : O, ¬ HasEchoRecovery (fun m : M => C.u m o)) ∧
    (∀ (F : (Omega × M) ≃ (Omega × M)) (w : Omega),
      (∀ m : M, (F (w, m)).2 = f (C.obs w)) →
      Function.Injective (fun m : M => (F (w, m)).1)) := by
  have h := RecordRequiresErasure.clean_record_slice_merges_all C f hClean hM
  exact ⟨fun o => (h.1 o).2.2.2.2.2, h.2⟩

end CombinatorialEcho

/-! ## Section 2: Quantum Unitary Echo vs. Block-Pinching Record -/

section QuantumEcho

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Auxiliary unitarity rewrite: `U * Uᴴ = 1` implies `(Uᴴ)ᴴ * Uᴴ = 1`. -/
theorem conjTranspose_mul_self_of_unitary {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) :
    (Uᴴ)ᴴ * Uᴴ = 1 := by
  simpa only [Matrix.conjTranspose_conjTranspose] using hU₁

/-- **Unrecorded quantum echo:** evolve forward by `U`, form no record, then apply the inverse
unitary `Uᴴ`. -/
def unrecordedEcho {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (ρ : MeasurementAsErasure.DensityMatrix ι) : MeasurementAsErasure.DensityMatrix ι :=
  MeasurementAsErasure.unitaryConjDensity (conjTranspose_mul_self_of_unitary hU₁)
    (MeasurementAsErasure.unitaryConjDensity hU₂ ρ)

/-- **Unrecorded echo recovers the initial state identically (`Uᴴ (U ρ Uᴴ) U = ρ`).** -/
theorem unrecordedEcho_eq_initial {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    unrecordedEcho hU₁ hU₂ ρ = ρ := by
  ext i j
  have h := (MeasurementAsErasure.unitaryConj_invertible hU₁ hU₂ ρ.mat).1
  exact congrFun (congrFun h i) j

/-- **Recorded quantum echo:** evolve forward by `U`, form a block record at the cut via
`pinchDensity blk` (the exact partial trace of `MeasurementAsErasure.measurementDilation`),
then apply the echo unitary `Uᴴ`. -/
def recordedEcho {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (blk : ι → β) (ρ : MeasurementAsErasure.DensityMatrix ι) :
    MeasurementAsErasure.DensityMatrix ι :=
  MeasurementAsErasure.unitaryConjDensity (conjTranspose_mul_self_of_unitary hU₁)
    (MeasurementAsErasure.pinchDensity blk (MeasurementAsErasure.unitaryConjDensity hU₂ ρ))

/-- The recorded echo equals the partial-trace cut of the global unitary measurement dilation
followed by the local echo `Uᴴ`. -/
theorem recordedEcho_eq_echo_of_partialTrace_dilation {U : Matrix ι ι ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (blk : ι → β) (b₀ : β)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    (recordedEcho hU₁ hU₂ blk ρ).mat =
      MeasurementAsErasure.unitaryConj Uᴴ
        (MeasurementAsErasure.partialTraceRight
          (MeasurementAsErasure.measurementDilation blk b₀
            (MeasurementAsErasure.unitaryConj U ρ.mat))) := by
  rw [MeasurementAsErasure.partialTraceRight_measurementDilation]
  rfl

/-- Unitary conjugation preserves von Neumann entropy of `recordedEcho`, so the echo's entropy
equals the pinched forward state's entropy. -/
theorem vonNeumannEntropy_recordedEcho {U : Matrix ι ι ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (blk : ι → β)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    MeasurementAsErasure.vonNeumannEntropy (recordedEcho hU₁ hU₂ blk ρ) =
      MeasurementAsErasure.vonNeumannEntropy
        (MeasurementAsErasure.pinchDensity blk (MeasurementAsErasure.unitaryConjDensity hU₂ ρ)) :=
  MeasurementAsErasure.vonNeumann_unitaryConj (conjTranspose_mul_self_of_unitary hU₁) _

/-- **Exact recovery iff no off-block record erasure:**
The recorded echo recovers the initial cut state `ρ` **if and only if** the forward-evolved state
`U ρ Uᴴ` is already block-diagonal (zero off-block coherence erased), equivalently `offBlockNormSq = 0`,
equivalently zero von Neumann entropy increase. -/
theorem recordedEcho_eq_initial_iff_no_record_erasure {U : Matrix ι ι ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (blk : ι → β)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    let ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
    (recordedEcho hU₁ hU₂ blk ρ = ρ ↔ MeasurementAsErasure.IsBlockDiagonal blk ρ'.mat) ∧
    (recordedEcho hU₁ hU₂ blk ρ = ρ ↔ MeasurementAsErasure.offBlockNormSq blk ρ'.mat = 0) ∧
    (recordedEcho hU₁ hU₂ blk ρ = ρ ↔
      MeasurementAsErasure.vonNeumannEntropy (recordedEcho hU₁ hU₂ blk ρ) =
        MeasurementAsErasure.vonNeumannEntropy ρ) := by
  dsimp only
  set ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
  have h1 : recordedEcho hU₁ hU₂ blk ρ = ρ ↔ MeasurementAsErasure.IsBlockDiagonal blk ρ'.mat := by
    constructor
    · intro heq
      have hmat : MeasurementAsErasure.unitaryConj Uᴴ (MeasurementAsErasure.pinch blk ρ'.mat) =
          ρ.mat := congrArg MeasurementAsErasure.DensityMatrix.mat heq
      have hpinch : MeasurementAsErasure.pinch blk ρ'.mat = ρ'.mat := by
        have hUapply := congrArg (MeasurementAsErasure.unitaryConj U) hmat
        have hinv := (MeasurementAsErasure.unitaryConj_invertible hU₁ hU₂
          (MeasurementAsErasure.pinch blk ρ'.mat)).2
        rw [hinv] at hUapply
        exact hUapply
      exact (MeasurementAsErasure.pinch_eq_self_iff blk ρ'.mat).mp hpinch
    · intro hbd
      have hpinch : MeasurementAsErasure.pinch blk ρ'.mat = ρ'.mat :=
        (MeasurementAsErasure.pinch_eq_self_iff blk ρ'.mat).mpr hbd
      ext i j
      change (MeasurementAsErasure.unitaryConj Uᴴ (MeasurementAsErasure.pinch blk ρ'.mat)) i j =
        ρ.mat i j
      rw [hpinch]
      exact congrFun (congrFun (MeasurementAsErasure.unitaryConj_invertible hU₁ hU₂ ρ.mat).1 i) j
  have h2 : MeasurementAsErasure.IsBlockDiagonal blk ρ'.mat ↔
      MeasurementAsErasure.offBlockNormSq blk ρ'.mat = 0 :=
    (MeasurementAsErasure.offBlockNormSq_eq_zero_iff blk ρ'.mat).symm
  have h3 : MeasurementAsErasure.IsBlockDiagonal blk ρ'.mat ↔
      MeasurementAsErasure.vonNeumannEntropy (recordedEcho hU₁ hU₂ blk ρ) =
        MeasurementAsErasure.vonNeumannEntropy ρ := by
    rw [vonNeumannEntropy_recordedEcho]
    have hρ' : MeasurementAsErasure.vonNeumannEntropy ρ' =
        MeasurementAsErasure.vonNeumannEntropy ρ :=
      MeasurementAsErasure.vonNeumann_unitaryConj hU₂ ρ
    rw [← hρ']
    exact (MeasurementAsErasure.vonNeumann_pinch_eq_iff blk ρ').symm
  exact ⟨h1, h1.trans h2, h1.trans h3⟩

/-- **Hilbert–Schmidt echo overlap `Tr(ρ σ).re`:**
For any pure initial state `ρ = |ψ⟩⟨ψ|` (`purity ρ.mat = 1`), `echoOverlap ρ σ = ⟨ψ|σ|ψ⟩` is
the exact Uhlmann quantum fidelity `F(ρ, σ) ∈ [0, 1]`. -/
def echoOverlap (ρ σ : MeasurementAsErasure.DensityMatrix ι) : ℝ :=
  (ρ.mat * σ.mat).trace.re

/-- Unrecorded echo achieves echo overlap equal to `purity ρ.mat` (`= 1` for every pure state). -/
theorem echoOverlap_unrecorded {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    echoOverlap ρ (unrecordedEcho hU₁ hU₂ ρ) = MeasurementAsErasure.purity ρ.mat := by
  rw [unrecordedEcho_eq_initial, MeasurementAsErasure.purity_eq_quantum,
    Quantum.purity_of_isHermitian ρ.isHermitian]
  rfl

/-- Off-block part and pinched part are Hilbert–Schmidt orthogonal (`Tr(offBlock(A) · pinch(A)) = 0`). -/
theorem trace_offBlock_mul_pinch (blk : ι → β) (A : Matrix ι ι ℂ) :
    (MeasurementAsErasure.offBlock blk A * MeasurementAsErasure.pinch blk A).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [MeasurementAsErasure.offBlock_apply, MeasurementAsErasure.pinch_apply]
  by_cases h : blk i = blk j
  · simp [h]
  · have hji : blk j ≠ blk i := Ne.symm h
    simp [h, hji]

/-- **Exact Pythagorean Echo-Fidelity Drop:**
For any initial density matrix `ρ`, unitary `U`, and block cut `blk`,
1. `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = purity (pinch blk (U ρ Uᴴ))`;
2. `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = purity ρ.mat - offBlockNormSq blk (U ρ Uᴴ)`;
3. `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ purity ρ.mat`, with equality **iff**
   `IsBlockDiagonal blk (U ρ Uᴴ)` (no off-block coherence erased). -/
theorem echoOverlap_recorded_eq_purity_sub_offBlock {U : Matrix ι ι ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (blk : ι → β)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    let A := MeasurementAsErasure.unitaryConj U ρ.mat
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) =
      MeasurementAsErasure.purity (MeasurementAsErasure.pinch blk A) ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) =
      MeasurementAsErasure.purity ρ.mat - MeasurementAsErasure.offBlockNormSq blk A ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ MeasurementAsErasure.purity ρ.mat ∧
    (echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = MeasurementAsErasure.purity ρ.mat ↔
      MeasurementAsErasure.IsBlockDiagonal blk A) := by
  dsimp only
  set A := MeasurementAsErasure.unitaryConj U ρ.mat
  have htr : (ρ.mat * (recordedEcho hU₁ hU₂ blk ρ).mat).trace =
      (MeasurementAsErasure.pinch blk A * MeasurementAsErasure.pinch blk A).trace := by
    have hmat : (recordedEcho hU₁ hU₂ blk ρ).mat =
        Uᴴ * MeasurementAsErasure.pinch blk A * U := by
      simp [recordedEcho, MeasurementAsErasure.unitaryConjDensity,
        MeasurementAsErasure.pinchDensity, MeasurementAsErasure.unitaryConj, A]
    rw [hmat]
    have hstep1 : (ρ.mat * (Uᴴ * MeasurementAsErasure.pinch blk A * U)).trace =
        (A * MeasurementAsErasure.pinch blk A).trace := by
      calc (ρ.mat * (Uᴴ * MeasurementAsErasure.pinch blk A * U)).trace
          = ((ρ.mat * Uᴴ * MeasurementAsErasure.pinch blk A) * U).trace := by
              simp only [Matrix.mul_assoc]
        _ = (U * (ρ.mat * Uᴴ * MeasurementAsErasure.pinch blk A)).trace :=
              Matrix.trace_mul_comm _ U
        _ = (A * MeasurementAsErasure.pinch blk A).trace := by
              simp only [A, MeasurementAsErasure.unitaryConj, Matrix.mul_assoc]
    rw [hstep1]
    have hsplit : A = MeasurementAsErasure.pinch blk A + MeasurementAsErasure.offBlock blk A :=
      MeasurementAsErasure.eq_pinch_add_offBlock blk A
    calc (A * MeasurementAsErasure.pinch blk A).trace
        = ((MeasurementAsErasure.pinch blk A + MeasurementAsErasure.offBlock blk A) *
            MeasurementAsErasure.pinch blk A).trace := by rw [← hsplit]
      _ = (MeasurementAsErasure.pinch blk A * MeasurementAsErasure.pinch blk A).trace +
            (MeasurementAsErasure.offBlock blk A * MeasurementAsErasure.pinch blk A).trace := by
          rw [Matrix.add_mul, Matrix.trace_add]
      _ = (MeasurementAsErasure.pinch blk A * MeasurementAsErasure.pinch blk A).trace := by
          rw [trace_offBlock_mul_pinch, add_zero]
  have hAH : A.IsHermitian := MeasurementAsErasure.unitaryConj_isHermitian U ρ.isHermitian
  have h1 : echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) =
      MeasurementAsErasure.purity (MeasurementAsErasure.pinch blk A) := by
    rw [MeasurementAsErasure.purity_eq_quantum,
      Quantum.purity_of_isHermitian (MeasurementAsErasure.pinch_isHermitian blk hAH)]
    unfold echoOverlap
    rw [htr]
  have hpyth := MeasurementAsErasure.purity_eq_pinch_add_offBlock blk hAH
  have hpU : MeasurementAsErasure.purity A = MeasurementAsErasure.purity ρ.mat :=
    MeasurementAsErasure.purity_unitaryConj hU₂ ρ.mat
  have h2 : echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) =
      MeasurementAsErasure.purity ρ.mat - MeasurementAsErasure.offBlockNormSq blk A := by
    linarith [h1, hpyth, hpU]
  have hnn : 0 ≤ MeasurementAsErasure.offBlockNormSq blk A :=
    MeasurementAsErasure.offBlockNormSq_nonneg blk A
  have h3 : echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ MeasurementAsErasure.purity ρ.mat := by
    linarith
  have h4 : echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = MeasurementAsErasure.purity ρ.mat ↔
      MeasurementAsErasure.IsBlockDiagonal blk A := by
    rw [h2, sub_eq_self, MeasurementAsErasure.offBlockNormSq_eq_zero_iff]
  exact ⟨h1, h2, h3, h4⟩

/-- **Pure-state echo fidelity:** for any pure initial state (`purity ρ.mat = 1`),
`echoOverlap ρ (recordedEcho ...) = 1 - offBlockNormSq blk (U ρ Uᴴ) ≤ 1`,
with full recovery (`= 1`) **iff** no off-block coherence was erased. -/
theorem pure_echoOverlap_recorded {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (blk : ι → β) (ρ : MeasurementAsErasure.DensityMatrix ι)
    (hPure : MeasurementAsErasure.purity ρ.mat = 1) :
    let A := MeasurementAsErasure.unitaryConj U ρ.mat
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = 1 - MeasurementAsErasure.offBlockNormSq blk A ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ 1 ∧
    (echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = 1 ↔
      MeasurementAsErasure.IsBlockDiagonal blk A) := by
  dsimp only
  have h := echoOverlap_recorded_eq_purity_sub_offBlock hU₁ hU₂ blk ρ
  rw [hPure] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end QuantumEcho

/-! ## Section 3: Recorded Bits vs. Echo Fidelity & Landauer Heat Tradeoffs -/

section BitsEchoHeatTradeoff

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- **Collision probability** `∑ b, p(b)²` of a finite probability distribution `p`. -/
def collisionProb {α : Type*} [Fintype α] (p : Landauer.ProbDist α) : ℝ :=
  ∑ a : α, (p.prob a) ^ 2

/-- **Collision (Rényi-2) entropy in bits:** `H₂_coll(p) = -log₂(∑_a p(a)²)`. -/
def collisionEntropyBits {α : Type*} [Fintype α] (p : Landauer.ProbDist α) : ℝ :=
  -Real.logb 2 (collisionProb p)

/-- Collision probability is strictly positive and at most `1`. -/
theorem collisionProb_pos_and_le_one {α : Type*} [Fintype α] (p : Landauer.ProbDist α) :
    0 < collisionProb p ∧ collisionProb p ≤ 1 := by
  have hle : collisionProb p ≤ 1 := by
    calc collisionProb p
        = ∑ a : α, p.prob a * p.prob a := by
            refine Finset.sum_congr rfl fun a _ => sq (p.prob a)
      _ ≤ ∑ a : α, p.prob a * 1 := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (p.prob_le_one a) (p.nonneg a)
      _ = 1 := by simp [p.sum_eq_one]
  have hpos : 0 < collisionProb p := by
    have hex : ∃ a : α, 0 < p.prob a := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a : α, p.prob a = 0 :=
        Finset.sum_eq_zero fun a _ => le_antisymm (hall a) (p.nonneg a)
      linarith [p.sum_eq_one]
    obtain ⟨a₀, ha₀⟩ := hex
    have hsq : 0 < (p.prob a₀) ^ 2 := sq_pos_of_pos ha₀
    exact lt_of_lt_of_le hsq
      (Finset.single_le_sum (f := fun a : α => (p.prob a) ^ 2)
        (fun a _ => sq_nonneg (p.prob a)) (Finset.mem_univ a₀))
  exact ⟨hpos, hle⟩

/-- Exact inversion identity: `collisionProb p = 2 ^ (-collisionEntropyBits p)`. -/
theorem collisionProb_eq_two_rpow_neg_collisionEntropyBits {α : Type*} [Fintype α]
    (p : Landauer.ProbDist α) :
    collisionProb p = (2 : ℝ) ^ (-collisionEntropyBits p) := by
  unfold collisionEntropyBits
  rw [neg_neg]
  exact (Real.rpow_logb (by norm_num) (by norm_num) (collisionProb_pos_and_le_one p).1).symm

/-- For every positive semidefinite complex matrix `M`, `purity M ≤ (M.trace.re)²`. -/
theorem purity_le_trace_re_sq {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    MeasurementAsErasure.purity M ≤ (M.trace.re) ^ 2 := by
  have hH : M.IsHermitian := hM.isHermitian
  have htr : M.trace.re = ∑ i : ι, hH.eigenvalues i := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using h
  have hMsq : (M * M).trace = ∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2) := by
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
    have hspec : M = U * D * Uᴴ := by
      simpa [U, D, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    have hUU : Uᴴ * U = 1 := by
      have hmem := hH.eigenvectorUnitary.2
      exact Matrix.mem_unitaryGroup_iff'.mp hmem
    calc (M * M).trace
        = ((U * D * Uᴴ) * (U * D * Uᴴ)).trace := by rw [hspec]
      _ = (U * D * (Uᴴ * U) * D * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (D * D) * Uᴴ).trace := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (D * D))).trace := Matrix.trace_mul_comm _ Uᴴ
      _ = ((Uᴴ * U) * (D * D)).trace := by simp only [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [hUU, Matrix.one_mul]
      _ = ∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2) := by
            simp [D, Matrix.trace, Matrix.diag, sq]
  have hpur : MeasurementAsErasure.purity M = ∑ i : ι, (hH.eigenvalues i) ^ 2 := by
    rw [MeasurementAsErasure.purity_eq_quantum, Quantum.purity_of_isHermitian hH, hMsq]
    have hre : (∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2)).re =
        ∑ i : ι, (hH.eigenvalues i) ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      norm_cast
    exact hre
  rw [hpur, htr, sq, Finset.sum_mul_sum]
  have hdiag : ∑ i : ι, (hH.eigenvalues i) ^ 2 =
      ∑ i : ι, ∑ j : ι, if i = j then hH.eigenvalues i * hH.eigenvalues j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq Finset.univ i (fun j => hH.eigenvalues i * hH.eigenvalues j)]
    simp [sq]
  rw [hdiag]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hM.eigenvalues_nonneg i) (hM.eigenvalues_nonneg j)

/-- Purity of a pinched matrix decomposes cleanly as the sum of purities of its diagonal blocks. -/
theorem purity_pinch_eq_sum_block_purity (blk : ι → β) (A : Matrix ι ι ℂ) :
    MeasurementAsErasure.purity (MeasurementAsErasure.pinch blk A) =
      ∑ b : β, MeasurementAsErasure.purity
        (MeasurementAsErasure.blockProj blk b * A * MeasurementAsErasure.blockProj blk b) := by
  simp_rw [MeasurementAsErasure.purity_eq_quantum]
  unfold Quantum.purity MeasurementAsErasure.pinch
  have hmul :
      (∑ b : β, MeasurementAsErasure.blockProj blk b * A * MeasurementAsErasure.blockProj blk b)ᴴ *
      (∑ c : β, MeasurementAsErasure.blockProj blk c * A * MeasurementAsErasure.blockProj blk c) =
      ∑ b : β,
        (MeasurementAsErasure.blockProj blk b * A * MeasurementAsErasure.blockProj blk b)ᴴ *
        (MeasurementAsErasure.blockProj blk b * A * MeasurementAsErasure.blockProj blk b) := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single b]
    · intro c _ hcb
      have h0 : MeasurementAsErasure.blockProj blk b * MeasurementAsErasure.blockProj blk c = 0 :=
        MeasurementAsErasure.blockProj_mul_ne blk (Ne.symm hcb)
      calc (MeasurementAsErasure.blockProj blk b * A * MeasurementAsErasure.blockProj blk b)ᴴ *
            (MeasurementAsErasure.blockProj blk c * A * MeasurementAsErasure.blockProj blk c)
          = MeasurementAsErasure.blockProj blk b * Aᴴ *
              (MeasurementAsErasure.blockProj blk b * MeasurementAsErasure.blockProj blk c) *
              A * MeasurementAsErasure.blockProj blk c := by
              simp only [Matrix.conjTranspose_mul, MeasurementAsErasure.blockProj_conjTranspose,
                Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hmul, Matrix.trace_sum, Complex.re_sum]

/-- **Universal collision-probability ceiling on echo fidelity:**
For **every** initial density matrix `ρ` (pure or mixed), unitary `U`, and block cut `blk`,
the post-record echo overlap never exceeds the collision probability `∑_b p_b²` of the recorded
block distribution `p = blockDist blk (U ρ Uᴴ)`:
`echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ collisionProb p = 2^(-H₂_coll(p))`. -/
theorem echoOverlap_recorded_le_collisionProb {U : Matrix ι ι ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (blk : ι → β)
    (ρ : MeasurementAsErasure.DensityMatrix ι) :
    let ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤
      collisionProb (MeasurementAsErasure.blockDist blk ρ') ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤
      (2 : ℝ) ^ (-collisionEntropyBits (MeasurementAsErasure.blockDist blk ρ')) := by
  dsimp only
  set ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
  have h1 := (echoOverlap_recorded_eq_purity_sub_offBlock hU₁ hU₂ blk ρ).1
  have hle : echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤
      collisionProb (MeasurementAsErasure.blockDist blk ρ') := by
    rw [h1, purity_pinch_eq_sum_block_purity]
    unfold collisionProb
    refine Finset.sum_le_sum fun b _ => ?_
    have hpsd : (MeasurementAsErasure.blockProj blk b * ρ'.mat *
        MeasurementAsErasure.blockProj blk b).PosSemidef := by
      simpa only [MeasurementAsErasure.blockProj_conjTranspose] using
        ρ'.posSemidef.mul_mul_conjTranspose_same (MeasurementAsErasure.blockProj blk b)
    have htr : (MeasurementAsErasure.blockProj blk b * ρ'.mat *
        MeasurementAsErasure.blockProj blk b).trace.re =
        (MeasurementAsErasure.blockDist blk ρ').prob b := by
      rw [← MeasurementAsErasure.trace_blockProj_mul_eq_sandwich,
        MeasurementAsErasure.blockDist_prob]
    rw [← htr]
    exact purity_le_trace_re_sq hpsd
  rw [← collisionProb_eq_two_rpow_neg_collisionEntropyBits]
  exact ⟨hle, hle⟩

/-- Elementary bound 1: `-x log x ≤ 1 - x` for all `x ∈ [0, 1]`. -/
theorem neg_mul_log_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -(x * Real.log x) ≤ 1 - x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have hlog : Real.log (1 / x) ≤ 1 / x - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    have hmul := mul_le_mul_of_nonneg_left hlog hx0
    have h1 : x * Real.log (1 / x) = -(x * Real.log x) := by
      rw [one_div, Real.log_inv]
      ring
    have h2 : x * (1 / x - 1) = 1 - x := by
      field_simp [hpos.ne']
    linarith

/-- Elementary bound 2: `-u log u ≤ √u` for all `u ∈ [0, 1]`. -/
theorem neg_mul_log_le_sqrt {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    -(u * Real.log u) ≤ Real.sqrt u := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp
  · set t := Real.sqrt u
    have ht : 0 < t := Real.sqrt_pos.mpr hpos
    have ht2 : t ^ 2 = u := Real.sq_sqrt hu0
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog : Real.log (1 / (2 * t)) ≤ 1 / (2 * t) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsplit : Real.log (1 / t) = Real.log 2 + Real.log (1 / (2 * t)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      field_simp [ht.ne']
    have hinv : Real.log (1 / t) ≤ 1 / (2 * t) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * t ^ 2 by positivity)
    have hL : 2 * t ^ 2 * Real.log (1 / t) = -(u * Real.log u) := by
      have hlog_u : Real.log u = 2 * Real.log t := by
        rw [← ht2, Real.log_pow]
        norm_num
      rw [one_div, Real.log_inv, hlog_u, ht2]
      ring
    have hR : 2 * t ^ 2 * (1 / (2 * t)) = t := by
      field_simp [ht.ne']
    linarith

/-- **Elementary Shannon-entropy vs. collision-probability bound:**
For any finite probability distribution `p` on `β` with `2 ≤ |β| = k`,
`H(p) ≤ (2 + ln k) · √(1 - collisionProb p)`.
Equivalently, `collisionProb p ≤ 1 - (H(p) / (2 + ln k))²`. -/
theorem shannonEntropy_le_mul_sqrt_one_sub_collisionProb
    (p : Landauer.ProbDist β) (hk : 2 ≤ Fintype.card β) :
    Landauer.shannonEntropy p ≤
      (2 + Real.log (Fintype.card β : ℝ)) * Real.sqrt (1 - collisionProb p) := by
  have hne : (Finset.univ : Finset β).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  obtain ⟨bmax, _, hbmax⟩ := Finset.exists_max_image Finset.univ p.prob hne
  set pmax := p.prob bmax
  set u := 1 - pmax
  have hpmax0 : 0 ≤ pmax := p.nonneg bmax
  have hpmax1 : pmax ≤ 1 := p.prob_le_one bmax
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  -- collisionProb p ≤ pmax, so u ≤ 1 - collisionProb p
  have hcoll_le : collisionProb p ≤ pmax := by
    calc collisionProb p
        = ∑ b : β, p.prob b * p.prob b := Finset.sum_congr rfl fun b _ => sq (p.prob b)
      _ ≤ ∑ b : β, p.prob b * pmax := Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hbmax b (Finset.mem_univ b)) (p.nonneg b)
      _ = (∑ b : β, p.prob b) * pmax := (Finset.sum_mul _ _ _).symm
      _ = pmax := by rw [p.sum_eq_one, one_mul]
  have hu_le : u ≤ 1 - collisionProb p := by linarith
  -- Split H(p) = -pmax log pmax + ∑_{b ≠ bmax} (-p_b log p_b)
  set rest := Finset.univ.erase bmax
  have hrest_sum : ∑ b ∈ rest, p.prob b = u := by
    have hadd := Finset.add_sum_erase Finset.univ p.prob (Finset.mem_univ bmax)
    linarith [p.sum_eq_one]
  have hrest_card : rest.card = Fintype.card β - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ bmax), Finset.card_univ]
  have hrest_card_pos : 0 < (rest.card : ℝ) := by
    rw [hrest_card]
    have : 0 < Fintype.card β - 1 := by omega
    exact_mod_cast this
  have hH_split : Landauer.shannonEntropy p =
      -(pmax * Real.log pmax) + ∑ b ∈ rest, -(p.prob b * Real.log (p.prob b)) := by
    rw [Landauer.shannonEntropy_eq_neg_sum, ← Finset.sum_neg_distrib]
    exact (Finset.add_sum_erase Finset.univ (fun b => -(p.prob b * Real.log (p.prob b)))
      (Finset.mem_univ bmax)).symm
  -- Bound the tail sum by -u log u + u log(k - 1) via log(x) ≤ x - 1
  have htail : ∑ b ∈ rest, -(p.prob b * Real.log (p.prob b)) ≤
      -(u * Real.log u) + u * Real.log (rest.card : ℝ) := by
    rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
    · have hall0 : ∀ b ∈ rest, p.prob b = 0 := by
        intro b hb
        have hle := Finset.single_le_sum (f := p.prob) (fun c _ => p.nonneg c) hb
        linarith [p.nonneg b]
      have hsum0 : ∑ b ∈ rest, -(p.prob b * Real.log (p.prob b)) = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [hall0 b hb]; simp
      rw [hsum0, ← hu_eq]
      simp
    · set m : ℝ := (rest.card : ℝ)
      have hterm : ∀ b ∈ rest,
          -(p.prob b * Real.log (p.prob b)) ≤
            p.prob b * Real.log (m / u) + (u / m - p.prob b) := by
        intro b _
        rcases eq_or_lt_of_le (p.nonneg b) with hb0 | hbpos
        · rw [← hb0]
          have : 0 ≤ u / m := by positivity
          simp [this]
        · have hlog : Real.log ((u / m) / p.prob b) ≤ (u / m) / p.prob b - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hlog (p.nonneg b)
          have hR : p.prob b * ((u / m) / p.prob b - 1) = u / m - p.prob b := by
            field_simp [hbpos.ne']
          have hL : p.prob b * Real.log ((u / m) / p.prob b) =
              -(p.prob b * Real.log (p.prob b)) - p.prob b * Real.log (m / u) := by
            rw [Real.log_div (by positivity) hbpos.ne', Real.log_div hu_pos.ne' hrest_card_pos.ne',
              Real.log_div hrest_card_pos.ne' hu_pos.ne']
            ring
          linarith
      calc ∑ b ∈ rest, -(p.prob b * Real.log (p.prob b))
          ≤ ∑ b ∈ rest, (p.prob b * Real.log (m / u) + (u / m - p.prob b)) :=
            Finset.sum_le_sum hterm
        _ = (∑ b ∈ rest, p.prob b) * Real.log (m / u) +
              (∑ _b ∈ rest, (u / m) - ∑ b ∈ rest, p.prob b) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_sub_distrib]
        _ = u * Real.log (m / u) + (m * (u / m) - u) := by
            rw [hrest_sum, Finset.sum_const, nsmul_eq_mul]
        _ = -(u * Real.log u) + u * Real.log m := by
            have hcancel : m * (u / m) - u = 0 := by field_simp [hrest_card_pos.ne']; ring
            rw [hcancel, add_zero, Real.log_div hrest_card_pos.ne' hu_pos.ne']
            ring
  -- Combine head + tail and replace u ≤ √u, log(k - 1) ≤ log k, √u ≤ √(1 - coll)
  have hhead : -(pmax * Real.log pmax) ≤ u := neg_mul_log_le_one_sub hpmax0 hpmax1
  have hneg_u : -(u * Real.log u) ≤ Real.sqrt u := neg_mul_log_le_sqrt hu0 hu1
  have hu_le_sqrt : u ≤ Real.sqrt u := by
    have hsq : u ^ 2 ≤ u := by nlinarith
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu0).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hsq
  have hlog_le : Real.log (rest.card : ℝ) ≤ Real.log (Fintype.card β : ℝ) := by
    refine Real.log_le_log hrest_card_pos ?_
    rw [hrest_card]
    have : Fintype.card β - 1 ≤ Fintype.card β := Nat.sub_le _ _
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (Fintype.card β : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card β by omega))
  have hsqrt_le : Real.sqrt u ≤ Real.sqrt (1 - collisionProb p) := Real.sqrt_le_sqrt hu_le
  have hcoeff_nn : 0 ≤ 2 + Real.log (Fintype.card β : ℝ) := by linarith
  calc Landauer.shannonEntropy p
      = -(pmax * Real.log pmax) + ∑ b ∈ rest, -(p.prob b * Real.log (p.prob b)) := hH_split
    _ ≤ u + (-(u * Real.log u) + u * Real.log (rest.card : ℝ)) := add_le_add hhead htail
    _ ≤ Real.sqrt u + (Real.sqrt u + Real.sqrt u * Real.log (Fintype.card β : ℝ)) := by
          have h3 : u * Real.log (rest.card : ℝ) ≤ Real.sqrt u * Real.log (Fintype.card β : ℝ) := by
            calc u * Real.log (rest.card : ℝ)
                ≤ u * Real.log (Fintype.card β : ℝ) := mul_le_mul_of_nonneg_left hlog_le hu0
              _ ≤ Real.sqrt u * Real.log (Fintype.card β : ℝ) :=
                  mul_le_mul_of_nonneg_right hu_le_sqrt hlog_nn
          linarith
    _ = (2 + Real.log (Fintype.card β : ℝ)) * Real.sqrt u := by ring
    _ ≤ (2 + Real.log (Fintype.card β : ℝ)) * Real.sqrt (1 - collisionProb p) :=
          mul_le_mul_of_nonneg_left hsqrt_le hcoeff_nn

/-- **Squared form:** `collisionProb p ≤ 1 - (ln 2 · H₂(p) / (2 + ln k))²`. -/
theorem collisionProb_le_one_sub_shannonBits_sq
    (p : Landauer.ProbDist β) (hk : 2 ≤ Fintype.card β) :
    collisionProb p ≤
      1 - (Real.log 2 * MeasurementAsErasure.shannonEntropyBits p /
        (2 + Real.log (Fintype.card β : ℝ))) ^ 2 := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogk : 0 ≤ Real.log (Fintype.card β : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card β by omega))
  have hdenPos : 0 < 2 + Real.log (Fintype.card β : ℝ) := by linarith
  have hH := shannonEntropy_le_mul_sqrt_one_sub_collisionProb p hk
  have hHbits : Real.log 2 * MeasurementAsErasure.shannonEntropyBits p =
      Landauer.shannonEntropy p := by
    unfold MeasurementAsErasure.shannonEntropyBits
    field_simp [hlogPos.ne']
  rw [hHbits]
  have hdiv : Landauer.shannonEntropy p / (2 + Real.log (Fintype.card β : ℝ)) ≤
      Real.sqrt (1 - collisionProb p) :=
    (div_le_iff₀ hdenPos).mpr (by linarith)
  have hnn : 0 ≤ Landauer.shannonEntropy p / (2 + Real.log (Fintype.card β : ℝ)) :=
    div_nonneg (Landauer.shannonEntropy_nonneg p) hdenPos.le
  have hsq : (Landauer.shannonEntropy p / (2 + Real.log (Fintype.card β : ℝ))) ^ 2 ≤
      (Real.sqrt (1 - collisionProb p)) ^ 2 := by
    nlinarith
  have h1c : 0 ≤ 1 - collisionProb p := by linarith [(collisionProb_pos_and_le_one p).2]
  rw [Real.sq_sqrt h1c] at hsq
  linarith

/-- **Main Uniform-Record Echo & Heat Tradeoff (`2^(-b)` fidelity ceiling + `k_B T ln 2 · b` heat):**
When a cut forms a uniform `k`-outcome record (`b = log₂ k` recorded bits, `∀ c, p(c) = 1/k`,
`2 ≤ k`):
1. `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ 2^(-b) = 1 / k` (each recorded bit halves the
   maximal echo overlap);
2. Every full-register clean overwrite or reset of the recorded distribution `p` dissipates at
   least `k_B T ln 2 · b` of Landauer heat. -/
theorem uniform_record_echo_and_heat_tradeoff {Src : Type*} [Fintype Src]
    {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (bath : Landauer.ThermalBath) (blk : ι → β) (ρ : MeasurementAsErasure.DensityMatrix ι)
    (hk : 2 ≤ Fintype.card β)
    (hUnif : ∀ b : β,
      (MeasurementAsErasure.blockDist blk (MeasurementAsErasure.unitaryConjDensity hU₂ ρ)).prob b =
        1 / (Fintype.card β : ℝ))
    (pSrc : Landauer.ProbDist Src) (read : Src → β) :
    let ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
    let p := MeasurementAsErasure.blockDist blk ρ'
    let b := Real.logb 2 (Fintype.card β : ℝ)
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ (2 : ℝ) ^ (-b) ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ 1 / (Fintype.card β : ℝ) ∧
    MeasurementAsErasure.shannonEntropyBits p = b ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × β) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * b ≤ w.heat) ∧
    (∀ (blank : β) (reset : Landauer.ThermodynamicProcess (Ω := β) bath),
      reset.initial = p →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 * b ≤ reset.heat) := by
  dsimp only
  set ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
  set p := MeasurementAsErasure.blockDist blk ρ'
  set b := Real.logb 2 (Fintype.card β : ℝ)
  have hkpos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast (show 0 < Fintype.card β by omega)
  have hcoll : collisionProb p = 1 / (Fintype.card β : ℝ) := by
    unfold collisionProb
    have hsum : ∑ c : β, (p.prob c) ^ 2 = ∑ _c : β, (1 / (Fintype.card β : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun c _ => by rw [hUnif c]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hkpos.ne']
  have hpow : (2 : ℝ) ^ (-b) = 1 / (Fintype.card β : ℝ) := by
    rw [Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hkpos, one_div]
  have hecho := (echoOverlap_recorded_le_collisionProb hU₁ hU₂ blk ρ).1
  rw [hcoll] at hecho
  let _ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  have hp_unif : p = Landauer.ProbDist.uniform := by
    ext c
    simp [Landauer.ProbDist.uniform, hUnif c]
  have hHbits : MeasurementAsErasure.shannonEntropyBits p = b := by
    unfold MeasurementAsErasure.shannonEntropyBits b Real.logb
    rw [hp_unif, Landauer.shannonEntropy_uniform]
  have hheat := MeasurementAsErasure.blockRecord_average_heat_ge bath blk ρ' pSrc read
  refine ⟨by rwa [hpow], hecho, hHbits, ?_, ?_⟩
  · intro w hI hF
    rw [← hHbits]
    exact hheat.1 w hI hF
  · intro blank reset hI hF
    rw [← hHbits]
    exact hheat.2.2.1 blank reset hI hF

/-- **Main General Echo-Fidelity vs. Recorded-Bits & Landauer-Heat Tradeoff:**
For **every** density matrix `ρ`, unitary `U`, and `k`-block cut `blk : ι → β` (`2 ≤ k`), let
`p = blockDist blk (U ρ Uᴴ)` and `b = H₂(p)` be the recorded Shannon bits. Then:
1. `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ 2^(-collisionEntropyBits p)` (Rényi-2 bound);
2. `echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ 1 - (ln 2 · b / (2 + ln k))²` (general Shannon-bits
   fidelity ceiling);
3. Every full-register clean overwrite or reset of `p` pays Landauer heat `k_B T ln 2 · b ≤ heat`.
Hence any non-trivial recorded information `b > 0` simultaneously forces maximal echo fidelity
strictly below `1` and minimal Landauer erasure heat strictly above `0`. -/
theorem recorded_bits_echo_heat_tradeoff {Src : Type*} [Fintype Src]
    {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (bath : Landauer.ThermalBath) (blk : ι → β) (ρ : MeasurementAsErasure.DensityMatrix ι)
    (hk : 2 ≤ Fintype.card β)
    (pSrc : Landauer.ProbDist Src) (read : Src → β) :
    let ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
    let p := MeasurementAsErasure.blockDist blk ρ'
    let b := MeasurementAsErasure.shannonEntropyBits p
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤ (2 : ℝ) ^ (-collisionEntropyBits p) ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) ≤
      1 - (Real.log 2 * b / (2 + Real.log (Fintype.card β : ℝ))) ^ 2 ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × β) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * b ≤ w.heat) ∧
    (∀ (blank : β) (reset : Landauer.ThermodynamicProcess (Ω := β) bath),
      reset.initial = p →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 * b ≤ reset.heat) := by
  dsimp only
  set ρ' := MeasurementAsErasure.unitaryConjDensity hU₂ ρ
  set p := MeasurementAsErasure.blockDist blk ρ'
  have hc := echoOverlap_recorded_le_collisionProb hU₁ hU₂ blk ρ
  have hsh := collisionProb_le_one_sub_shannonBits_sq p hk
  have hheat := MeasurementAsErasure.blockRecord_average_heat_ge bath blk ρ' pSrc read
  exact ⟨hc.2, hc.1.trans hsh, hheat.1, hheat.2.2.1⟩

end BitsEchoHeatTradeoff

/-! ## Section 4: Exact 1-Qubit Partial-Record Model of Spin Echo -/

section PartialRecordQubit

/-- Coherent initial 1-qubit state `|+⟩⟨+| = ½ [[1, 1], [1, 1]]` on `Fin 2`. -/
def plusMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ => (1 / 2 : ℂ)

theorem plusMat_posSemidef : plusMat.PosSemidef := by
  let v : Matrix (Fin 2) Unit ℂ := Matrix.of fun _ _ => (Real.sqrt (1 / 2 : ℝ) : ℂ)
  have heq : plusMat = v * (1 : Matrix Unit Unit ℂ) * vᴴ := by
    ext i j
    simp only [plusMat, v, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_unique, ↓reduceIte, mul_one, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [heq]
  exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same v

theorem plusMat_trace : plusMat.trace = 1 := by
  simp [plusMat, Matrix.trace, Matrix.diag]

/-- `|+⟩⟨+|` as a `MeasurementAsErasure.DensityMatrix (Fin 2)`. -/
def plusState : MeasurementAsErasure.DensityMatrix (Fin 2) where
  mat := plusMat
  posSemidef := plusMat_posSemidef
  trace_eq_one := plusMat_trace

theorem plusState_pure : MeasurementAsErasure.purity plusState.mat = 1 := by
  rw [MeasurementAsErasure.purity_eq_quantum, Quantum.purity_of_isHermitian plusState.isHermitian]
  unfold plusState plusMat
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Post-echo 1-qubit state after coupling `|+⟩⟨+|` to a pointer spin by angle `θ`
(`C(θ) = exp(-i θ σ_z ⊗ σ_x)`), pinching/resetting the pointer, and running the echo:
`ρ_echo(θ) = ½ [[1, cos(2θ)], [cos(2θ), 1]]`. -/
def partialRecordEchoMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then (1 / 2 : ℂ) else ((Real.cos (2 * θ) / 2 : ℝ) : ℂ)

theorem partialRecordEchoMat_isHermitian (θ : ℝ) :
    (partialRecordEchoMat θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialRecordEchoMat, Matrix.of_apply]
  by_cases h : i = j
  · subst h
    simp [one_div]
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, Complex.star_def, Complex.conj_ofReal]

theorem partialRecordEchoMat_posSemidef (θ : ℝ) :
    (partialRecordEchoMat θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialRecordEchoMat_isHermitian θ, fun x => ?_⟩
  set c : ℝ := Real.cos θ ^ 2
  set s : ℝ := Real.sin θ ^ 2
  have hcos : Real.cos (2 * θ) = c - s := Real.cos_two_mul' θ
  have hsc : c + s = 1 := Real.cos_sq_add_sin_sq θ
  have hval : star x ⬝ᵥ (partialRecordEchoMat θ).mulVec x =
      (c : ℂ) * ((star (x 0) + star (x 1)) * (x 0 + x 1)) / 2 +
      (s : ℂ) * ((star (x 0) - star (x 1)) * (x 0 - x 1)) / 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [dotProduct, Matrix.mulVec, partialRecordEchoMat, Matrix.of_apply,
      Fin.sum_univ_two, Pi.star_apply, ↓reduceIte, h01, h10, hcos]
    have hscC : (c : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hsc
    have hsubC : (((c - s) / 2 : ℝ) : ℂ) = ((c : ℂ) - (s : ℂ)) / 2 := by push_cast; ring
    rw [hsubC]
    linear_combination (1 / 2) * (star (x 0) * x 0 + star (x 1) * x 1) * hscC.symm
  rw [hval, Complex.nonneg_iff]
  have hmul_conj : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have h1 : (star (x 0) + star (x 1)) * (x 0 + x 1) =
      ((Complex.normSq (x 0 + x 1) : ℝ) : ℂ) := by
    simpa [star_add] using hmul_conj (x 0 + x 1)
  have h2 : (star (x 0) - star (x 1)) * (x 0 - x 1) =
      ((Complex.normSq (x 0 - x 1) : ℝ) : ℂ) := by
    simpa [star_sub] using hmul_conj (x 0 - x 1)
  rw [h1, h2]
  constructor
  · simp only [Complex.add_re, Complex.div_ofNat_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hc : 0 ≤ c := sq_nonneg (Real.cos θ)
    have hs : 0 ≤ s := sq_nonneg (Real.sin θ)
    have hn1 := Complex.normSq_nonneg (x 0 + x 1)
    have hn2 := Complex.normSq_nonneg (x 0 - x 1)
    positivity
  · simp only [Complex.add_im, Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_div]

theorem partialRecordEchoMat_trace (θ : ℝ) : (partialRecordEchoMat θ).trace = 1 := by
  simp [partialRecordEchoMat, Matrix.trace, Matrix.diag]

/-- Post-echo 1-qubit density matrix as a `MeasurementAsErasure.DensityMatrix (Fin 2)`. -/
def partialRecordEcho (θ : ℝ) : MeasurementAsErasure.DensityMatrix (Fin 2) where
  mat := partialRecordEchoMat θ
  posSemidef := partialRecordEchoMat_posSemidef θ
  trace_eq_one := partialRecordEchoMat_trace θ

/-- **Exact 1-qubit echo fidelity curve (Test (a) prediction):**
`echoOverlap |+⟩⟨+| (partialRecordEcho θ) = (1 + cos(2θ)) / 2 = cos²(θ)`. -/
theorem partialRecord_echoOverlap_eq_cos_sq (θ : ℝ) :
    echoOverlap plusState (partialRecordEcho θ) = (Real.cos θ) ^ 2 := by
  unfold echoOverlap plusState plusMat partialRecordEcho partialRecordEchoMat
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Fin.sum_univ_two, ↓reduceIte, h01, h10]
  have hcos : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  linarith

/-- **Full echo recovery iff zero coupling (`sin θ = 0`):**
`echoOverlap |+⟩⟨+| (partialRecordEcho θ) = 1 ↔ sin θ = 0`. -/
theorem partialRecord_echo_full_recovery_iff (θ : ℝ) :
    echoOverlap plusState (partialRecordEcho θ) = 1 ↔ Real.sin θ = 0 := by
  rw [partialRecord_echoOverlap_eq_cos_sq]
  have hsc := Real.cos_sq_add_sin_sq θ
  constructor
  · intro h
    have hs2 : Real.sin θ ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hs2
  · intro h
    rw [h] at hsc
    linarith

/-- At full 1-bit record (`θ = π / 4`), `partialRecordEcho (π / 4)` coincides exactly with the
full basis pinch `pinchDensity id plusState`, dropping echo fidelity to `1 / 2`. -/
theorem partialRecord_full_bit_eq_pinch :
    partialRecordEcho (Real.pi / 4) = MeasurementAsErasure.pinchDensity id plusState ∧
    echoOverlap plusState (partialRecordEcho (Real.pi / 4)) = 1 / 2 := by
  constructor
  · ext i j
    change partialRecordEchoMat (Real.pi / 4) i j =
      MeasurementAsErasure.pinch id plusMat i j
    rw [MeasurementAsErasure.pinch_apply]
    simp only [partialRecordEchoMat, plusMat, Matrix.of_apply, id_eq]
    by_cases h : i = j
    · simp [h]
    · have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
      simp [h, h2, Real.cos_pi_div_two]
  · rw [partialRecord_echoOverlap_eq_cos_sq, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num

/-- The binary pointer-record probability distribution `(cos²θ, sin²θ)` created by coupling angle `θ`. -/
def partialRecordDist (θ : ℝ) : Landauer.ProbDist Bool where
  prob b := if b then Real.cos θ ^ 2 else Real.sin θ ^ 2
  nonneg b := by split_ifs <;> positivity
  sum_eq_one := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    exact Real.cos_sq_add_sin_sq θ

/-- The binary Shannon entropy in bits `h₂(sin²θ)` equals `0` at `θ = 0` and `1` bit at `θ = π / 4`. -/
theorem partialRecordDist_endpoints :
    MeasurementAsErasure.shannonEntropyBits (partialRecordDist 0) = 0 ∧
    MeasurementAsErasure.shannonEntropyBits (partialRecordDist (Real.pi / 4)) = 1 := by
  have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · have hp : partialRecordDist 0 = Landauer.ProbDist.pointMass true := by
      ext b; cases b <;> simp [partialRecordDist, Landauer.ProbDist.pointMass]
    unfold MeasurementAsErasure.shannonEntropyBits
    rw [hp, Landauer.shannonEntropy_pointMass, zero_div]
  · have hp : partialRecordDist (Real.pi / 4) = Landauer.ProbDist.uniform := by
      ext b
      cases b <;> simp [partialRecordDist, Landauer.ProbDist.uniform,
        Real.cos_pi_div_four, Real.sin_pi_div_four, hsq2]
    unfold MeasurementAsErasure.shannonEntropyBits
    rw [hp, Landauer.shannonEntropy_uniform]
    simp [Fintype.card_bool, div_self hlogNe]

/-- **Exact 1-Qubit Test (a) Monotone Echo–Heat Law on `[0, π / 4]`:**
As the coupling angle `θ` increases from `0` (no record) to `π / 4` (1 full bit recorded):
1. `echoOverlap plusState (partialRecordEcho θ) = (Real.cos θ)²` is **strictly decreasing**
   from `1` down to `1 / 2`;
2. The recorded-bit entropy `b(θ) = shannonEntropyBits (partialRecordDist θ)` is **strictly
   increasing** from `0` up to `1` bit;
3. At every angle `θ`, any Landauer reset of the pointer distribution `partialRecordDist θ`
   dissipates at least `k_B T ln 2 · b(θ)` of heat, which equals `0` at `θ = 0` and at least
   `k_B T ln 2` at `θ = π / 4`. -/
theorem partialRecord_echo_and_heat_monotone_tradeoff (bath : Landauer.ThermalBath) :
    StrictAntiOn (fun θ => echoOverlap plusState (partialRecordEcho θ))
      (Set.Icc 0 (Real.pi / 4)) ∧
    StrictMonoOn (fun θ => MeasurementAsErasure.shannonEntropyBits (partialRecordDist θ))
      (Set.Icc 0 (Real.pi / 4)) ∧
    (∀ (θ : ℝ) (blank : Bool) (reset : Landauer.ThermodynamicProcess (Ω := Bool) bath),
      reset.initial = partialRecordDist θ →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 *
        MeasurementAsErasure.shannonEntropyBits (partialRecordDist θ) ≤ reset.heat) := by
  have hEchoAnti : StrictAntiOn (fun θ => echoOverlap plusState (partialRecordEcho θ))
      (Set.Icc 0 (Real.pi / 4)) := by
    intro a ha b hb hab
    simp only [partialRecord_echoOverlap_eq_cos_sq]
    have hcos_gt : Real.cos b < Real.cos a :=
      Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩
        ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩ hab
    have hcos_b_pos : 0 < Real.cos b :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
    nlinarith
  -- Binary entropy g(p) = -(p log p + (1-p) log(1-p)) is strictly increasing on [0, 1/2]
  have hBinMono : StrictMonoOn (fun p : ℝ => -(p * Real.log p + (1 - p) * Real.log (1 - p)))
      (Set.Icc 0 (1 / 2)) := by
    have hcont : ContinuousOn (fun p : ℝ => -(p * Real.log p + (1 - p) * Real.log (1 - p)))
        (Set.Icc 0 (1 / 2)) := by
      refine ContinuousOn.neg (ContinuousOn.add ?_ ?_)
      · exact Real.continuous_mul_log.continuousOn
      · exact (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont ?_
    intro p hp
    rw [interior_Icc] at hp
    have hp0 : p ≠ 0 := hp.1.ne'
    have h1p0 : 1 - p ≠ 0 := by linarith [hp.2]
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log p + 1) p := by
      have hd : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
        (hasDerivAt_id p).mul (Real.hasDerivAt_log hp0)
      have heq : 1 * Real.log p + p * p⁻¹ = Real.log p + 1 := by field_simp [hp0]
      rwa [heq] at hd
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        (-(Real.log (1 - p) + 1)) p := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) p :=
        (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
      have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - p)⁻¹ * (0 - 1)) p :=
        (Real.hasDerivAt_log h1p0).comp p hsub
      have hprod : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
          ((0 - 1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (0 - 1))) p :=
        hsub.mul hlog
      have heq : (0 - 1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (0 - 1)) =
          -(Real.log (1 - p) + 1) := by
        field_simp [h1p0]
        ring
      rwa [heq] at hprod
    have htot : HasDerivAt (fun x : ℝ => -(x * Real.log x + (1 - x) * Real.log (1 - x)))
        (-(Real.log p + 1 + -(Real.log (1 - p) + 1))) p := (h1.add h2).neg
    rw [htot.deriv]
    have hlt : p < 1 - p := by linarith [hp.2]
    have hloglt : Real.log p < Real.log (1 - p) := Real.log_lt_log hp.1 hlt
    linarith
  have hSinSqMono : StrictMonoOn (fun θ : ℝ => Real.sin θ ^ 2) (Set.Icc 0 (Real.pi / 4)) := by
    intro a ha b hb hab
    have hsin_lt : Real.sin a < Real.sin b :=
      Real.strictMonoOn_sin ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, Real.pi_pos]⟩
        ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩ hab
    have hsin_a_nn : 0 ≤ Real.sin a :=
      Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2, Real.pi_pos])
    nlinarith
  have hEntMono : StrictMonoOn
      (fun θ => MeasurementAsErasure.shannonEntropyBits (partialRecordDist θ))
      (Set.Icc 0 (Real.pi / 4)) := by
    intro a ha b hb hab
    have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsin_mem : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 4), Real.sin θ ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      intro θ hθ
      refine ⟨sq_nonneg _, ?_⟩
      have hle : Real.sin θ ≤ Real.sin (Real.pi / 4) :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
      have hnn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      rw [Real.sin_pi_div_four] at hle
      have hsq : Real.sin θ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by nlinarith
      have hval : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hrepr : ∀ θ : ℝ,
        Landauer.shannonEntropy (partialRecordDist θ) =
          -(Real.sin θ ^ 2 * Real.log (Real.sin θ ^ 2) +
            (1 - Real.sin θ ^ 2) * Real.log (1 - Real.sin θ ^ 2)) := by
      intro θ
      rw [Landauer.shannonEntropy_eq_neg_sum]
      simp only [Fintype.sum_bool, partialRecordDist, ↓reduceIte, Bool.false_eq_true]
      have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
      rw [hcos]
      ring
    dsimp only
    unfold MeasurementAsErasure.shannonEntropyBits
    rw [hrepr a, hrepr b]
    exact div_lt_div_of_pos_right
      (hBinMono (hsin_mem a ha) (hsin_mem b hb) (hSinSqMono ha hb hab)) hlogPos
  have hReset : ∀ (θ : ℝ) (blank : Bool) (reset : Landauer.ThermodynamicProcess (Ω := Bool) bath),
      reset.initial = partialRecordDist θ →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 *
        MeasurementAsErasure.shannonEntropyBits (partialRecordDist θ) ≤ reset.heat := by
    intro θ blank reset hI hF
    rw [MeasurementAsErasure.landauer_mul_shannonEntropyBits]
    have h2 := Landauer.heat_ge_of_second_law reset
    rw [hI, hF, Landauer.shannonEntropy_pointMass, sub_zero] at h2
    exact h2
  exact ⟨hEchoAnti, hEntMono, hReset⟩

end PartialRecordQubit

/-! ## Section 5: Countermodels (No Cut = Perfect Echo Even After Maximal Coupling) -/

section Countermodels

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- **Countermodel 1 (Arm 1 of Test 1 — global coupling without a cut/reset echoes perfectly):**
Even after maximally coupling the system `ℂ^ι` to the pointer `ℂ^β` via
`MeasurementAsErasure.measurementUnitary blk b₀`, if no partial-trace cut / pointer reset is
performed, applying the inverse global unitary `(measurementUnitary blk b₀)ᴴ` restores the
exact initial joint state `initialJointDensity ρ b₀` with echo overlap `= purity ρ.mat` (`= 1`
when `ρ` is pure) and zero von Neumann entropy change. -/
theorem countermodel_global_unitary_no_cut_perfect_echo
    (blk : ι → β) (b₀ : β) (ρ : MeasurementAsErasure.DensityMatrix ι) :
    let hU₁ := (MeasurementAsErasure.measurementUnitary_isUnitary blk b₀).1
    let hU₂ := (MeasurementAsErasure.measurementUnitary_isUnitary blk b₀).2
    let joint₀ := MeasurementAsErasure.initialJointDensity ρ b₀
    unrecordedEcho hU₁ hU₂ joint₀ = joint₀ ∧
    echoOverlap joint₀ (unrecordedEcho hU₁ hU₂ joint₀) =
      MeasurementAsErasure.purity joint₀.mat ∧
    MeasurementAsErasure.vonNeumannEntropy (unrecordedEcho hU₁ hU₂ joint₀) =
      MeasurementAsErasure.vonNeumannEntropy joint₀ := by
  dsimp only
  have hU₁ := (MeasurementAsErasure.measurementUnitary_isUnitary blk b₀).1
  have hU₂ := (MeasurementAsErasure.measurementUnitary_isUnitary blk b₀).2
  set joint₀ := MeasurementAsErasure.initialJointDensity ρ b₀
  refine ⟨unrecordedEcho_eq_initial hU₁ hU₂ joint₀, echoOverlap_unrecorded hU₁ hU₂ joint₀, ?_⟩
  rw [unrecordedEcho_eq_initial hU₁ hU₂ joint₀]

/-- **Countermodel 2 (already block-diagonal state suffers zero echo loss):**
If `U ρ Uᴴ` is already block-diagonal in the cut basis `blk` (zero off-block coherence),
then the recorded echo recovers `ρ` identically with zero echo-fidelity drop and zero von Neumann
entropy increase. -/
theorem countermodel_blockDiagonal_no_echo_loss {U : Matrix ι ι ℂ}
    (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (blk : ι → β)
    (ρ : MeasurementAsErasure.DensityMatrix ι)
    (hbd : MeasurementAsErasure.IsBlockDiagonal blk (MeasurementAsErasure.unitaryConj U ρ.mat)) :
    recordedEcho hU₁ hU₂ blk ρ = ρ ∧
    echoOverlap ρ (recordedEcho hU₁ hU₂ blk ρ) = MeasurementAsErasure.purity ρ.mat ∧
    MeasurementAsErasure.vonNeumannEntropy (recordedEcho hU₁ hU₂ blk ρ) =
      MeasurementAsErasure.vonNeumannEntropy ρ := by
  have hrec := recordedEcho_eq_initial_iff_no_record_erasure hU₁ hU₂ blk ρ
  have heq : recordedEcho hU₁ hU₂ blk ρ = ρ := hrec.1.mpr hbd
  have hover := (echoOverlap_recorded_eq_purity_sub_offBlock hU₁ hU₂ blk ρ).2.2.2.mpr hbd
  exact ⟨heq, hover, hrec.2.2.mp heq⟩

end Countermodels

end

end Unification.EchoRecord
