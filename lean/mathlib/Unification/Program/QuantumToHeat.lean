import Unification.Program.NotEquation
import Unification.RegistrationHeat.QuantumClausius

/-!
# Stage 1 (QM → heat): quantum measurement histories as a stateful program

Premise 33 of `docs/ONTOLOGY.md`, applied to the quantum-to-thermodynamics transition.
A finite history of quantum measurements (`List (MeasOp ι β)`) is registered by a stateful
program `qmToHeatProgram` whose state holds the post-measurement density matrix, the
accumulated outcome record, and cumulative heat paid, and whose step output `HeatStep β`
emits the outcome distribution, the minimal Landauer heat `k_B T ΔS_vN`, and the tight
full-memory erasure heat `k_B T H(outcome)`.

**Proved.**
* `qmToHeat_step_books`: at every step, `0 ≤ vnHeat ≤ erasureHeat`.
* `qmToHeat_sum_vnHeat`: over any finite history `xs`, the emitted Landauer step heats
  telescope to `k_B T (S(ρ_t) − S(ρ₀))`.
* `qmToHeat_le_cutRecord_heat`: for any `QuantumCutRecord` (NAMED INPUT: second-law
  thermodynamic process realizing each step) matching `xs` with a full initial memory, the
  heat exported by the record is at least the summed `vnHeat` (`QuantumCutRecord.quantum_clausius_of_full`).
* `tightFullCutRecord`: inhabits `QuantumCutRecord` on a 1-state full memory for any
  `QuantumHistory`, and `tightFullCutRecord_heat_eq` proves its exported heat equals the
  summed `erasureHeat` of `qmToHeatProgram`.
* **Non-commuting qubit witness** (`measZ`, `measX` on `|0⟩⟨0|`):
  * `hadamard_not_commute_ket0`: `Z` and `X` measurements do not commute.
  * `qubit_same_final_state`: both orders `[measZ, measX]` and `[measX, measZ]` leave the
    qubit in the exact same final state `I/2` (`maxMixed`).
  * `qubit_diff_records`: the two orders produce different outcome records.
  * `qubit_diff_totalErasure`: `[measZ, measX]` pays total tight erasure heat `k_B T ln 2`,
    whereas `[measX, measZ]` pays `2 k_B T ln 2`.
  * `qmToHeat_not_fn_of_final_state`: total erasure heat is not a function of the final
    quantum state.
  * `qmToHeatProgram_not_equation`, `qmToHeat_vnHeat_not_equation`,
    `qmToHeat_erasureHeat_not_equation`: Stage 1 is a program and not an equation, even when
    restricted to the heat output alone.

**INPUT.** `QuantumCutRecord` (Landauer's second law on each registration step, carried from
`RegistrationHeat/QuantumClausius.lean`) is the sole physical input for the lower bound on
exported heat. The non-equation and order-dependence theorems need no physical input beyond
finite-dimensional density matrices.

**READING.** Measuring a quantum system is dimensional collapse (premise 0); registering
its outcomes is a history-dependent program whose heat book depends on the order in which
non-commuting measurements are performed.
-/

namespace Unification.Program

open Unification.RegistrationCore MeasurementAsErasure Landauer Matrix Finset
open scoped ComplexOrder

noncomputable section

/-! ## Single-step measurement instruction and heat output -/

/-- One quantum measurement instruction on `ℂ^ι` with outcomes in `β`: a reversible unitary
evolution `U` followed by pinching onto the blocks of `blk`. -/
structure MeasOp (ι β : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Reversible unitary step before pinching. -/
  U : Matrix ι ι ℂ
  unitary : Uᴴ * U = 1
  /-- Block partition read by the cut. -/
  blk : ι → β

/-- The record and heat emitted by one quantum measurement step. -/
structure HeatStep (β : Type*) [Fintype β] where
  /-- Outcome distribution of this measurement step. -/
  outcome : ProbDist β
  /-- Minimal Landauer heat floor from von Neumann entropy production: `k_B T (S(ρ') − S(ρ))`. -/
  vnHeat : ℝ
  /-- Tight erasure heat for a full memory absorbing this outcome: `k_B T H(outcome)`. -/
  erasureHeat : ℝ

/-- Internal state carried by the QM → heat registration program: the current quantum state,
the accumulated list of outcome records (most recent first), and cumulative heat totals. -/
structure QMState (ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] where
  ρ : DensityMatrix ι
  record : List (ProbDist β)
  totalHeat : ℝ
  totalErasure : ℝ

section General

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- Post-measurement state of one step `op` applied to `ρ`. -/
def MeasOp.apply (op : MeasOp ι β) (ρ : DensityMatrix ι) : DensityMatrix ι :=
  pinchDensity op.blk (unitaryConjDensity op.unitary ρ)

/-- Outcome distribution of one step `op` applied to `ρ`. -/
def MeasOp.outcomeDist (op : MeasOp ι β) (ρ : DensityMatrix ι) : ProbDist β :=
  blockDist op.blk (unitaryConjDensity op.unitary ρ)

private theorem unitaryConjDensity_mat' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : DensityMatrix ι) :
    (unitaryConjDensity hU ρ).mat = unitaryConj U ρ.mat := rfl

/-- **Stage 1 program (QM → heat).** Given a thermal bath and an initial quantum state `ρ₀`,
registers any finite sequence of measurements `List (MeasOp ι β)`, updating the quantum
state and accumulated record while emitting the step outcome distribution and heat books. -/
def qmToHeatProgram (bath : ThermalBath) (ρ₀ : DensityMatrix ι) :
    Mealy (QMState ι β) (MeasOp ι β) (HeatStep β) where
  init := ⟨ρ₀, [], 0, 0⟩
  step st op :=
    let ρ' := op.apply st.ρ
    let p := op.outcomeDist st.ρ
    let dQ := bath.kT * (vonNeumannEntropy ρ' - vonNeumannEntropy st.ρ)
    let eQ := bath.kT * shannonEntropy p
    (⟨ρ', p :: st.record, st.totalHeat + dQ, st.totalErasure + eQ⟩, ⟨p, dQ, eQ⟩)

@[simp] theorem qmToHeatProgram_init (bath : ThermalBath) (ρ₀ : DensityMatrix ι) :
    (qmToHeatProgram (β := β) bath ρ₀).init = ⟨ρ₀, [], 0, 0⟩ := rfl

@[simp] theorem qmToHeatProgram_step (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (st : QMState ι β) (op : MeasOp ι β) :
    (qmToHeatProgram bath ρ₀).step st op =
      (⟨op.apply st.ρ, op.outcomeDist st.ρ :: st.record,
          st.totalHeat + bath.kT * (vonNeumannEntropy (op.apply st.ρ) - vonNeumannEntropy st.ρ),
          st.totalErasure + bath.kT * shannonEntropy (op.outcomeDist st.ρ)⟩,
        ⟨op.outcomeDist st.ρ,
          bath.kT * (vonNeumannEntropy (op.apply st.ρ) - vonNeumannEntropy st.ρ),
          bath.kT * shannonEntropy (op.outcomeDist st.ρ)⟩) := rfl

/-- **THEOREM (Per-step quantum heat books).** At every step, `0 ≤ vnHeat ≤ erasureHeat`. -/
theorem qmToHeat_step_books (bath : ThermalBath) (st : QMState ι β) (op : MeasOp ι β) :
    let out := ((qmToHeatProgram bath st.ρ).step st op).2
    0 ≤ out.vnHeat ∧ out.vnHeat ≤ out.erasureHeat := by
  dsimp only [qmToHeatProgram, MeasOp.apply, MeasOp.outcomeDist]
  have hkT := bath.kT_pos.le
  have hpre : vonNeumannEntropy (unitaryConjDensity op.unitary st.ρ) = vonNeumannEntropy st.ρ :=
    vonNeumann_unitaryConj op.unitary st.ρ
  have hge : vonNeumannEntropy st.ρ ≤
      vonNeumannEntropy (pinchDensity op.blk (unitaryConjDensity op.unitary st.ρ)) := by
    rw [← hpre]; exact vonNeumann_pinch_ge _ _
  have hle : vonNeumannEntropy (pinchDensity op.blk (unitaryConjDensity op.unitary st.ρ)) -
      vonNeumannEntropy st.ρ ≤ shannonEntropy (blockDist op.blk (unitaryConjDensity op.unitary st.ρ)) := by
    rw [← hpre]; exact vonNeumann_pinch_sub_le _ _
  exact ⟨mul_nonneg hkT (sub_nonneg.mpr hge), mul_le_mul_of_nonneg_left hle hkT⟩

/-- Sum of `vnHeat` across a run equals the change in `totalHeat` and telescopes to
`k_B T (S(ρ_final) − S(ρ_start))`. -/
theorem qmToHeat_runFrom_totals (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (st : QMState ι β) (xs : List (MeasOp ι β)) :
    let r := (qmToHeatProgram bath ρ₀).runFrom st xs
    (r.2.map HeatStep.vnHeat).sum = bath.kT * (vonNeumannEntropy r.1.ρ - vonNeumannEntropy st.ρ) ∧
      r.1.totalHeat = st.totalHeat + (r.2.map HeatStep.vnHeat).sum ∧
      r.1.totalErasure = st.totalErasure + (r.2.map HeatStep.erasureHeat).sum := by
  induction xs generalizing st with
  | nil =>
    simp [Mealy.runFrom]
  | cons op ops ih =>
    simp only [Mealy.runFrom_cons]
    obtain ⟨h1, h2, h3⟩ := ih ((qmToHeatProgram bath ρ₀).step st op).1
    simp only [List.map_cons, List.sum_cons, qmToHeatProgram] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **THEOREM (Telescoping Landauer heat).** Over any finite measurement history `xs`, the
sum of step Landauer heats emitted by `qmToHeatProgram` equals `k_B T (S(ρ_final) − S(ρ₀))`. -/
theorem qmToHeat_sum_vnHeat (bath : ThermalBath) (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β)) :
    (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.vnHeat).sum =
      bath.kT * (vonNeumannEntropy ((qmToHeatProgram bath ρ₀).stateAfter xs).ρ -
        vonNeumannEntropy ρ₀) :=
  (qmToHeat_runFrom_totals bath ρ₀ (qmToHeatProgram bath ρ₀).init xs).1

theorem qmToHeat_totalErasure_eq_sum (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β)) :
    ((qmToHeatProgram bath ρ₀).stateAfter xs).totalErasure =
      (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.erasureHeat).sum := by
  have h := (qmToHeat_runFrom_totals bath ρ₀ (qmToHeatProgram bath ρ₀).init xs).2.2
  simpa [Mealy.stateAfter, Mealy.run, qmToHeatProgram] using h

/-! ## Bridge to `QuantumHistory` and `QuantumCutRecord` -/

/-- A `QuantumHistory` matches a finite measurement list `xs` when its initial state is `ρ₀`
and its first `xs.length` steps use the unitaries and block maps of `xs`. -/
def MatchesHistory (H : QuantumHistory ι β) (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β)) : Prop :=
  H.ρ₀ = ρ₀ ∧ ∀ (k : ℕ) (hk : k < xs.length), H.U k = (xs[k]).U ∧ H.blk k = (xs[k]).blk

/-- Extend a finite measurement list `xs` (padded with identity measurements after `xs.length`)
into a `QuantumHistory`. -/
def MeasOp.toQuantumHistory (ρ₀ : DensityMatrix ι) (defaultBlk : ι → β) (xs : List (MeasOp ι β)) :
    QuantumHistory ι β where
  ρ₀ := ρ₀
  U k := if hk : k < xs.length then (xs[k]).U else 1
  unitary k := by
    by_cases hk : k < xs.length
    · simp only [hk, ↓reduceDIte]; exact (xs[k]).unitary
    · simp only [hk, ↓reduceDIte, conjTranspose_one, Matrix.one_mul]
  blk k := if hk : k < xs.length then (xs[k]).blk else defaultBlk

omit [Fintype β] [DecidableEq β] in
theorem MeasOp.toQuantumHistory_matches (ρ₀ : DensityMatrix ι) (defaultBlk : ι → β)
    (xs : List (MeasOp ι β)) :
    MatchesHistory (MeasOp.toQuantumHistory ρ₀ defaultBlk xs) ρ₀ xs := by
  refine ⟨rfl, fun k hk => ?_⟩
  simp [MeasOp.toQuantumHistory, hk]

theorem qmToHeat_runFrom_matches_history (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (H : QuantumHistory ι β) (xs : List (MeasOp ι β)) :
    ∀ (t : ℕ) (st : QMState ι β),
      st.ρ = H.state t →
      (∀ (k : ℕ) (hk : k < xs.length), H.U (t + k) = (xs[k]).U ∧ H.blk (t + k) = (xs[k]).blk) →
      ((qmToHeatProgram bath ρ₀).runFrom st xs).1.ρ = H.state (t + xs.length) := by
  induction xs with
  | nil =>
    intro t st hρ _
    simpa [Mealy.runFrom] using hρ
  | cons op ops ih =>
    intro t st hρ hmatch
    have h0 := hmatch 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hstep : ((qmToHeatProgram bath ρ₀).step st op).1.ρ = H.state (t + 1) := by
      apply densityMatrix_ext
      simp only [qmToHeatProgram_step, MeasOp.apply, QuantumHistory.state_succ, QuantumHistory.pre,
        pinchDensity_mat, unitaryConjDensity_mat', hρ, h0.1, h0.2]
    have htail : ∀ (k : ℕ) (hk : k < ops.length),
        H.U ((t + 1) + k) = (ops[k]).U ∧ H.blk ((t + 1) + k) = (ops[k]).blk := by
      intro k hk
      have h' := hmatch (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h'
    have := ih (t + 1) ((qmToHeatProgram bath ρ₀).step st op).1 hstep htail
    simpa [Mealy.runFrom_cons, Nat.add_assoc, Nat.add_comm 1 ops.length] using this

theorem qmToHeat_state_eq_history (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {xs : List (MeasOp ι β)} (hmatch : MatchesHistory H ρ₀ xs) :
    ((qmToHeatProgram bath ρ₀).stateAfter xs).ρ = H.state xs.length := by
  have := qmToHeat_runFrom_matches_history bath ρ₀ H xs 0 (qmToHeatProgram bath ρ₀).init
    hmatch.1.symm (by simpa using hmatch.2)
  simpa [Mealy.stateAfter] using this

/-- **THEOREM (QM → heat Clausius bound, arbitrary initial memory).** Under the NAMED INPUT
`Q : QuantumCutRecord` whose history matches `xs`, the exported heat plus `k_B T ΔH(memory)`
is at least the summed Landauer heat emitted by `qmToHeatProgram`. -/
theorem qmToHeat_le_cutRecord_heat_general {M : Type*} [Fintype M] [DecidableEq M]
    {bath : ThermalBath} {ρ₀ : DensityMatrix ι} {xs : List (MeasOp ι β)}
    (Q : QuantumCutRecord bath ι β M) (hmatch : MatchesHistory Q.hist ρ₀ xs) :
    (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.vnHeat).sum -
        bath.kT * (shannonEntropy (Q.toHistory.record xs.length) - shannonEntropy Q.init) ≤
      Q.toHistory.heat 0 xs.length := by
  rw [qmToHeat_sum_vnHeat, qmToHeat_state_eq_history bath ρ₀ hmatch, ← hmatch.1]
  have h := Q.quantum_clausius xs.length
  linarith

/-- **THEOREM (QM → heat Clausius bound, full memory).** Under the NAMED INPUT
`Q : QuantumCutRecord` matching `xs` with a full initial memory (`H(init) = ln |M|`),
the heat exported by `Q` is at least the summed Landauer heat emitted by `qmToHeatProgram`. -/
theorem qmToHeat_le_cutRecord_heat {M : Type*} [Fintype M] [DecidableEq M]
    {bath : ThermalBath} {ρ₀ : DensityMatrix ι} {xs : List (MeasOp ι β)}
    (Q : QuantumCutRecord bath ι β M) (hmatch : MatchesHistory Q.hist ρ₀ xs)
    (hfull : shannonEntropy Q.init = Real.log (Fintype.card M : ℝ)) :
    (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.vnHeat).sum ≤
      Q.toHistory.heat 0 xs.length := by
  rw [qmToHeat_sum_vnHeat, qmToHeat_state_eq_history bath ρ₀ hmatch, ← hmatch.1]
  exact (Q.quantum_clausius_of_full hfull xs.length).1

/-! ## Inhabitation: a tight 1-state full-memory `QuantumCutRecord` for any history -/

/-- A concrete, tight full-memory `QuantumCutRecord` on `M = Unit` for any quantum history
`H`: each step absorbs the arriving outcome into the 1-state memory via `tightProcess`,
exporting exactly `k_B T H(outcome)`. -/
def tightFullCutRecord (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β) :
    QuantumCutRecord bath ι β Unit where
  hist := H
  init := ProbDist.pointMass ()
  u _ _ _ := ()
  slot := slot
  proc k := tightProcess bath
    (H.recJoint (ProbDist.pointMass ()) (fun _ _ _ => ()) k)
    ((H.recLaw (ProbDist.pointMass ()) (fun _ _ _ => ()) (k + 1)).prod (ProbDist.pointMass slot))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem tightFullCutRecord_full (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β) :
    shannonEntropy (tightFullCutRecord bath H slot).init = Real.log (Fintype.card Unit : ℝ) := by
  simp [tightFullCutRecord, shannonEntropy_of_subsingleton]

theorem tightFullCutRecord_step_heat (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β)
    (k : ℕ) :
    ((tightFullCutRecord bath H slot).proc k).heat =
      bath.kT * shannonEntropy (blockDist (H.blk k) (H.pre k)) := by
  simp only [tightFullCutRecord, tightProcess]
  have hfin : shannonEntropy
      ((H.recLaw (ProbDist.pointMass ()) (fun _ _ _ => ()) (k + 1)).prod (ProbDist.pointMass slot)) = 0 := by
    rw [shannonEntropy_prod, shannonEntropy_of_subsingleton, shannonEntropy_pointMass, add_zero]
  have hinj : Function.Injective (Prod.snd : Unit × β → β) := by
    rintro ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ h; exact congrArg (Prod.mk ()) h
  have hinit : shannonEntropy (H.recJoint (ProbDist.pointMass ()) (fun _ _ _ => ()) k) =
      shannonEntropy (blockDist (H.blk k) (H.pre k)) := by
    rw [← H.sndDist_recJoint (ProbDist.pointMass ()) (fun _ _ _ => ()) k]
    exact (shannonEntropy_push_of_injective hinj _).symm
  rw [hinit, hfin, sub_zero]

theorem tightFullCutRecord_heat_eq_sum (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (H : QuantumHistory ι β) (slot : β) (xs : List (MeasOp ι β))
    (hmatch : MatchesHistory H ρ₀ xs) :
    (tightFullCutRecord bath H slot).toHistory.heat 0 xs.length =
      (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.erasureHeat).sum := by
  suffices hgen : ∀ (t : ℕ) (st : QMState ι β) (ys : List (MeasOp ι β)),
      st.ρ = H.state t →
      (∀ (k : ℕ) (hk : k < ys.length), H.U (t + k) = (ys[k]).U ∧ H.blk (t + k) = (ys[k]).blk) →
      (tightFullCutRecord bath H slot).toHistory.heat t (t + ys.length) =
        (((qmToHeatProgram bath ρ₀).runFrom st ys).2.map HeatStep.erasureHeat).sum by
    have := hgen 0 (qmToHeatProgram bath ρ₀).init xs hmatch.1.symm (by simpa using hmatch.2)
    simpa [Mealy.run] using this
  intro t st ys
  induction ys generalizing t st with
  | nil =>
    intro _ _
    simp [CorrRecordHistory.heat, Mealy.runFrom]
  | cons op ops ih =>
    intro hρ hm
    have h0 := hm 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hstep_ρ : ((qmToHeatProgram bath ρ₀).step st op).1.ρ = H.state (t + 1) := by
      apply densityMatrix_ext
      simp only [qmToHeatProgram_step, MeasOp.apply, QuantumHistory.state_succ, QuantumHistory.pre,
        pinchDensity_mat, unitaryConjDensity_mat', hρ, h0.1, h0.2]
    have htail : ∀ (k : ℕ) (hk : k < ops.length),
        H.U ((t + 1) + k) = (ops[k]).U ∧ H.blk ((t + 1) + k) = (ops[k]).blk := by
      intro k hk
      have h' := hm (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h'
    have hrec := ih (t + 1) ((qmToHeatProgram bath ρ₀).step st op).1 hstep_ρ htail
    have hsplit : (tightFullCutRecord bath H slot).toHistory.heat t (t + (op :: ops).length) =
        ((tightFullCutRecord bath H slot).proc t).heat +
          (tightFullCutRecord bath H slot).toHistory.heat (t + 1) ((t + 1) + ops.length) := by
      simp only [CorrRecordHistory.heat, QuantumCutRecord.toHistory, List.length_cons]
      rw [show t + (ops.length + 1) = (t + 1) + ops.length by omega]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t < (t + 1) + ops.length)]
    have hpre_eq : unitaryConjDensity op.unitary st.ρ = H.pre t := by
      apply densityMatrix_ext
      simp [QuantumHistory.pre, unitaryConjDensity_mat', hρ, h0.1]
    have hout : op.outcomeDist st.ρ = blockDist (H.blk t) (H.pre t) := by
      unfold MeasOp.outcomeDist
      rw [hpre_eq, h0.2]
    rw [hsplit, hrec, tightFullCutRecord_step_heat, Mealy.runFrom_cons, List.map_cons,
      List.sum_cons, qmToHeatProgram_step]
    dsimp only
    rw [hout]

end General

/-! ## Concrete non-commuting qubit example: same final state, different records and heat -/

section QubitExample

/-- Pure computational basis state `|0⟩⟨0|` on `Bool` (`false = 0`, `true = 1`). -/
def ket0 : DensityMatrix Bool where
  mat := Matrix.vecMulVec (fun b => if b then 0 else 1) (star fun b => if b then 0 else 1)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq_one := by
    simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fintype.univ_bool]

/-- Maximally mixed qubit state `I / 2`. -/
def maxMixed : DensityMatrix Bool where
  mat := Matrix.diagonal (fun _ : Bool => ((1 / 2 : ℝ) : ℂ))
  posSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro _
    rw [Complex.nonneg_iff]
    norm_num
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Fintype.univ_bool,
      Finset.sum_pair Bool.false_ne_true.symm]
    norm_num

/-- Hadamard matrix `H = (1/√2) [[1, 1], [1, -1]]` on `Bool`. -/
def hadamard : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i && j then -halfAmp else halfAmp

theorem halfAmp_conj : star halfAmp = halfAmp := by
  simp [halfAmp]

theorem hadamard_conjTranspose : hadamardᴴ = hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, halfAmp_conj]

theorem hadamard_unitary : hadamardᴴ * hadamard = 1 := by
  rw [hadamard_conjTranspose]
  ext i j
  have hh : halfAmp * halfAmp = 1 / 2 := by
    have := halfAmp_mul_star
    rwa [halfAmp_conj] at this
  fin_cases i <;> fin_cases j <;> simp [hadamard, Matrix.mul_apply, Fintype.univ_bool, hh]
  norm_num

/-- Hadamard does not commute with `|0⟩⟨0|` (so `Z` and `X` measurements do not commute). -/
theorem hadamard_not_commute_ket0 : hadamard * ket0.mat ≠ ket0.mat * hadamard := by
  intro h
  have h01 := congrFun (congrFun h false) true
  have hne : halfAmp ≠ 0 := by
    intro hz
    have := halfAmp_mul_star
    rw [hz, zero_mul] at this
    norm_num at this
  simp [hadamard, ket0, Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.univ_bool] at h01
  exact hne h01.symm

/-- Computational (`Z`-basis) measurement on a qubit. -/
def measZ : MeasOp Bool Bool where
  U := 1
  unitary := by simp
  blk := id

/-- Hadamard-rotated (`X`-basis) measurement on a qubit. -/
def measX : MeasOp Bool Bool where
  U := hadamard
  unitary := hadamard_unitary
  blk := id

/-- Uniform distribution `(1/2, 1/2)` on `Bool`. -/
def uniformBool : ProbDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_eq_one := by
    simp only [Fintype.univ_bool, Finset.sum_pair Bool.false_ne_true.symm]
    norm_num

theorem shannonEntropy_uniformBool : shannonEntropy uniformBool = Real.log 2 := by
  unfold shannonEntropy uniformBool
  simp only [Fintype.univ_bool, Finset.sum_pair Bool.false_ne_true.symm, Real.negMulLog]
  rw [one_div, Real.log_inv]
  ring

theorem shannonEntropy_pointMass_false : shannonEntropy (ProbDist.pointMass false) = 0 := by
  unfold shannonEntropy ProbDist.pointMass
  simp [Fintype.univ_bool, Real.negMulLog]

theorem hadamard_conj_ket0 : unitaryConjDensity hadamard_unitary ket0 = coherentPair := by
  apply densityMatrix_ext
  rw [unitaryConjDensity_mat', unitaryConj, hadamard_conjTranspose]
  have hh : halfAmp * halfAmp = 1 / 2 := by
    have := halfAmp_mul_star
    rwa [halfAmp_conj] at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, ket0, coherentPair_mat, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.univ_bool, hh]

theorem hadamard_conj_maxMixed : unitaryConjDensity hadamard_unitary maxMixed = maxMixed := by
  apply densityMatrix_ext
  rw [unitaryConjDensity_mat', unitaryConj, hadamard_conjTranspose]
  have hh : halfAmp * halfAmp = 1 / 2 := by
    have := halfAmp_mul_star
    rwa [halfAmp_conj] at this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, maxMixed, Matrix.mul_apply, Fintype.univ_bool] <;> linear_combination hh

theorem measZ_apply_ket0 : measZ.apply ket0 = ket0 := by
  apply densityMatrix_ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MeasOp.apply, measZ, ket0, pinchDensity_mat, pinch_apply, unitaryConjDensity_mat',
      unitaryConj, Matrix.vecMulVec_apply]

theorem measX_apply_ket0 : measX.apply ket0 = maxMixed := by
  apply densityMatrix_ext
  change (pinchDensity id (unitaryConjDensity hadamard_unitary ket0)).mat = maxMixed.mat
  rw [hadamard_conj_ket0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [maxMixed, pinchDensity_mat, pinch_apply, coherentPair_mat]

theorem measZ_apply_maxMixed : measZ.apply maxMixed = maxMixed := by
  apply densityMatrix_ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MeasOp.apply, measZ, maxMixed, pinchDensity_mat, pinch_apply, unitaryConjDensity_mat',
      unitaryConj]

theorem measX_apply_maxMixed : measX.apply maxMixed = maxMixed := by
  apply densityMatrix_ext
  change (pinchDensity id (unitaryConjDensity hadamard_unitary maxMixed)).mat = maxMixed.mat
  rw [hadamard_conj_maxMixed]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [maxMixed, pinchDensity_mat, pinch_apply]

theorem measZ_outcome_ket0 : measZ.outcomeDist ket0 = ProbDist.pointMass false := by
  ext b
  rw [MeasOp.outcomeDist, blockDist_eq_pushDist]
  have hd : diagDist (unitaryConjDensity measZ.unitary ket0) = ProbDist.pointMass false := by
    ext i
    fin_cases i <;> simp [diagDist, measZ, ket0, unitaryConjDensity_mat', unitaryConj,
      Matrix.vecMulVec_apply, ProbDist.pointMass]
  rw [hd]
  change (pushDist (fun x => x) (ProbDist.pointMass false)).prob b = _
  rw [pushDist_id']

theorem measX_outcome_ket0 : measX.outcomeDist ket0 = uniformBool := by
  ext b
  change (blockDist id (unitaryConjDensity hadamard_unitary ket0)).prob b = _
  rw [hadamard_conj_ket0, blockDist_eq_pushDist]
  have hd : diagDist coherentPair = uniformBool := by
    ext i
    fin_cases i <;> simp [diagDist, coherentPair_mat, uniformBool]
  rw [hd]
  change (pushDist (fun x => x) uniformBool).prob b = _
  rw [pushDist_id']

theorem measZ_outcome_maxMixed : measZ.outcomeDist maxMixed = uniformBool := by
  ext b
  rw [MeasOp.outcomeDist, blockDist_eq_pushDist]
  have hd : diagDist (unitaryConjDensity measZ.unitary maxMixed) = uniformBool := by
    ext i
    fin_cases i <;> simp [diagDist, measZ, maxMixed, unitaryConjDensity_mat', unitaryConj, uniformBool]
  rw [hd]
  change (pushDist (fun x => x) uniformBool).prob b = _
  rw [pushDist_id']

theorem measX_outcome_maxMixed : measX.outcomeDist maxMixed = uniformBool := by
  ext b
  change (blockDist id (unitaryConjDensity hadamard_unitary maxMixed)).prob b = _
  rw [hadamard_conj_maxMixed, blockDist_eq_pushDist]
  have hd : diagDist maxMixed = uniformBool := by
    ext i
    fin_cases i <;> simp [diagDist, maxMixed, uniformBool]
  rw [hd]
  change (pushDist (fun x => x) uniformBool).prob b = _
  rw [pushDist_id']

theorem vonNeumannEntropy_ket0 : vonNeumannEntropy ket0 = 0 := by
  have h : pinchDensity (fun i : Bool => i) ket0 = ket0 := by
    apply densityMatrix_ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ket0, pinchDensity_mat, pinch_apply, Matrix.vecMulVec_apply]
  rw [← h, vonNeumann_pinch_id]
  have hd : diagDist ket0 = ProbDist.pointMass false := by
    ext i
    fin_cases i <;> simp [diagDist, ket0, Matrix.vecMulVec_apply, ProbDist.pointMass]
  rw [hd, shannonEntropy_pointMass_false]

theorem vonNeumannEntropy_maxMixed : vonNeumannEntropy maxMixed = Real.log 2 := by
  have h : pinchDensity (fun i : Bool => i) maxMixed = maxMixed := by
    apply densityMatrix_ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [maxMixed, pinchDensity_mat, pinch_apply]
  rw [← h, vonNeumann_pinch_id]
  have hd : diagDist maxMixed = uniformBool := by
    ext i
    fin_cases i <;> simp [diagDist, maxMixed, uniformBool]
  rw [hd, shannonEntropy_uniformBool]

/-- **THEOREM (Same final state for both orders).** Measuring `[measZ, measX]` and
`[measX, measZ]` on `|0⟩⟨0|` leave the qubit in the exact same final state `I / 2`. -/
theorem qubit_same_final_state (bath : ThermalBath) :
    ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).ρ = maxMixed ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).ρ = maxMixed := by
  constructor <;>
    simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measZ_apply_ket0, measX_apply_ket0, measZ_apply_maxMixed]

/-- **THEOREM (Different records for the two orders).** `[measZ, measX]` and `[measX, measZ]`
produce distinct outcome records despite ending in the same quantum state. -/
theorem qubit_diff_records (bath : ThermalBath) :
    ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).record ≠
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).record := by
  simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
    qmToHeatProgram_step, measZ_apply_ket0, measX_apply_ket0, measZ_outcome_ket0,
    measX_outcome_ket0, measZ_outcome_maxMixed, ne_eq, List.cons.injEq, true_and, and_true]
  intro h
  have hfalse := congrArg (fun p : ProbDist Bool => p.prob false) h
  simp [ProbDist.pointMass, uniformBool] at hfalse

/-- **THEOREM (Different total heat for the two orders).** `[measZ, measX]` pays tight
erasure heat `k_B T ln 2`, whereas `[measX, measZ]` pays `2 k_B T ln 2`, strictly more,
despite reaching the exact same final quantum state `I / 2`. -/
theorem qubit_diff_totalErasure (bath : ThermalBath) :
    ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).totalErasure =
        bath.kT * Real.log 2 ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).totalErasure =
        2 * (bath.kT * Real.log 2) ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).totalErasure <
        ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).totalErasure := by
  have hZX : ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).totalErasure =
      bath.kT * Real.log 2 := by
    simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measZ_apply_ket0, measZ_outcome_ket0, measX_outcome_ket0,
      shannonEntropy_pointMass_false, shannonEntropy_uniformBool, mul_zero, zero_add]
  have hXZ : ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).totalErasure =
      2 * (bath.kT * Real.log 2) := by
    simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_apply_ket0, measX_outcome_ket0, measZ_outcome_maxMixed,
      shannonEntropy_uniformBool, zero_add]
    ring
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  refine ⟨hZX, hXZ, ?_⟩
  rw [hZX, hXZ]
  linarith

/-- **THEOREM (Not a function of the final quantum state).** No function `f : DensityMatrix → ℝ`
of the present quantum state reproduces the total erasure heat paid by `qmToHeatProgram`. -/
theorem qmToHeat_not_fn_of_final_state (bath : ThermalBath) :
    ¬ ∃ f : DensityMatrix Bool → ℝ,
        ∀ xs : List (MeasOp Bool Bool),
          ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xs).totalErasure =
            f ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xs).ρ := by
  intro hex
  rcases hex with ⟨f, hf⟩
  have h1 := hf [measZ, measX]
  have h2 := hf [measX, measZ]
  rw [(qubit_same_final_state bath).1, (qubit_diff_totalErasure bath).1] at h1
  rw [(qubit_same_final_state bath).2, (qubit_diff_totalErasure bath).2.1] at h2
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  linarith

/-- **THEOREM (Stage 1 Landauer heat alone is not an equation).** Running `[measX, measX]` on
`|0⟩⟨0|` emits Landauer step heats `[k_B T ln 2, 0]`, so the same measurement instruction
`measX` produces different heat depending on history. -/
theorem qmToHeat_vnHeat_not_equation (bath : ThermalBath) :
    ¬ IsEquation ((qmToHeatProgram (β := Bool) bath ket0).mapOut HeatStep.vnHeat) := by
  rintro ⟨f, hf⟩
  have h := hf [measX, measX]
  rw [Mealy.run_mapOut] at h
  simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil,
    qmToHeatProgram_init, qmToHeatProgram_step, measX_apply_ket0, measX_apply_maxMixed,
    vonNeumannEntropy_ket0, vonNeumannEntropy_maxMixed, sub_zero, sub_self, mul_zero,
    List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  linarith [h.1, h.2]

/-- **THEOREM (Stage 1 tight erasure heat alone is not an equation).** -/
theorem qmToHeat_erasureHeat_not_equation (bath : ThermalBath) :
    ¬ IsEquation ((qmToHeatProgram (β := Bool) bath ket0).mapOut HeatStep.erasureHeat) := by
  rintro ⟨f, hf⟩
  have hZX := hf [measZ, measX]
  have hXZ := hf [measX, measZ]
  rw [Mealy.run_mapOut] at hZX hXZ
  simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil,
    qmToHeatProgram_init, qmToHeatProgram_step, measZ_apply_ket0, measX_apply_ket0,
    measZ_outcome_ket0, measX_outcome_ket0, measZ_outcome_maxMixed,
    shannonEntropy_pointMass_false, shannonEntropy_uniformBool, mul_zero,
    List.map_cons, List.map_nil, List.cons.injEq, and_true] at hZX hXZ
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  linarith [hZX.1, hXZ.2]

/-- **THEOREM (Stage 1 QM → heat is a program, not an equation).** -/
theorem qmToHeatProgram_not_equation (bath : ThermalBath) :
    ¬ IsEquation (qmToHeatProgram (β := Bool) bath ket0) :=
  not_equation_of_mapOut HeatStep.vnHeat (qmToHeat_vnHeat_not_equation bath)

end QubitExample

end

end Unification.Program

#print axioms Unification.Program.qmToHeat_step_books
#print axioms Unification.Program.qmToHeat_sum_vnHeat
#print axioms Unification.Program.qmToHeat_le_cutRecord_heat_general
#print axioms Unification.Program.qmToHeat_le_cutRecord_heat
#print axioms Unification.Program.tightFullCutRecord_full
#print axioms Unification.Program.tightFullCutRecord_heat_eq_sum
#print axioms Unification.Program.hadamard_not_commute_ket0
#print axioms Unification.Program.qubit_same_final_state
#print axioms Unification.Program.qubit_diff_records
#print axioms Unification.Program.qubit_diff_totalErasure
#print axioms Unification.Program.qmToHeat_not_fn_of_final_state
#print axioms Unification.Program.qmToHeat_vnHeat_not_equation
#print axioms Unification.Program.qmToHeat_erasureHeat_not_equation
#print axioms Unification.Program.qmToHeatProgram_not_equation
