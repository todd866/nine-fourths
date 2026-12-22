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

Each measurement instruction `op : MeasOp ι β` acts as a genuine rotated projective
measurement in the lab basis: `op.apply ρ = Uᴴ · pinch_{blk}(U ρ Uᴴ) · U`, which is
idempotent (`MeasOp.apply_idempotent`). Its rotated outcome projectors are
`op.proj b = Uᴴ · Π_b · U`.

Following premise 0 (time is the count of registrations), a step `h : HeatStep β` registers
(`h.registered`) when `0 < h.erasureHeat`. Along any measurement history, the cumulative
count of registrations is a `RegistrationCore.TickCount ℕ` (`qmTickCount`), matching the
quantum history's registration tick count (`QuantumHistory.regTickCount`).

**Proved.**
* `MeasOp.apply_idempotent`: applying the same measurement twice equals applying it once.
* `qmToHeat_step_books`: at every step, `0 ≤ vnHeat ≤ erasureHeat`; hence any step with
  `0 < vnHeat` is registered (`HeatStep.registered_of_vnHeat_pos`).
* `qmToHeat_sum_vnHeat`: over any finite history `xs`, the emitted Landauer step heats
  telescope to `k_B T (S(ρ_t) − S(ρ₀))`.
* `qmToHeat_regCount_eq_history_tickCount`: for any `QuantumHistory` matching `xs`, the
  registration count of `qmToHeatProgram.run xs` equals `H.regTickCount.count xs.length`.
* `qmToHeat_le_cutRecord_heat`: for any `QuantumCutRecord` (NAMED INPUT: second-law
  thermodynamic process realizing each step) matching `xs` with a full initial memory, the
  heat exported by the record is at least the summed `vnHeat`
  (`QuantumCutRecord.quantum_clausius_of_full`).
* `tightFullCutRecord`: inhabits `QuantumCutRecord` on an outcome-storing memory `M = β`
  (uniform full initial memory `H = ln |β|`, update `u _ _ b := b` storing each arriving
  outcome). For a 0-bit (`M = Unit`) structural witness whose exported heat equals the
  summed `erasureHeat` `k_B T H(outcome)`, see `zeroBitCutRecord` and
  `zeroBitCutRecord_heat_eq_sum`.
* **Non-commuting qubit witness** (`measZ`, `measX` on `|0⟩⟨0|`, plus `|+⟩⟨+|` and `I/2`):
  * `measZ_measX_proj_not_commute`: the projectors `measZ.proj false` (`|0⟩⟨0|`) and
    `measX.proj false` (`|+⟩⟨+|`) do not commute.
  * `measX_apply_coherentPair`, `qubit_measX_coherentPair_zero_heat`: `measX` fixes
    `|+⟩⟨+|` (`coherentPair`) and `[measX, measX]` on `|+⟩⟨+|` emits `[0, 0]` heat and
    `0` registrations.
  * `qubit_same_final_state`: starting from `|0⟩⟨0|`, both orders `[measZ, measX]` and
    `[measX, measZ]` leave the qubit in the exact same final state `I/2` (`maxMixed`).
  * `qubit_diff_records`, `qubit_diff_totalErasure`, `qubit_diff_reg_count`: on `|0⟩⟨0|`,
    `[measZ, measX]` and `[measX, measZ]` produce different outcome records, different
    tight erasure heats (`k_B T ln 2` vs `2 k_B T ln 2`), and different registration counts
    (`1` vs `2`).
  * `qmToHeat_not_fn_of_final_state`: on `|0⟩⟨0|`, total erasure heat is not a function of
    the final quantum state.
  * `qmToHeat_erasureHeat_not_equation`, `qmToHeatProgram_not_equation`: starting from
    `|0⟩⟨0|`, Stage 1 is a program and not an equation, proved directly from the
    non-commuting order comparison `[measZ, measX]` vs `[measX, measZ]`.
  * `qmToHeatProgram_maxMixed_isEquation`: qualification — starting from `I/2` (`maxMixed`),
    every `MeasOp Bool Bool` fixes `I/2`, so `qmToHeatProgram bath maxMixed` *is* a
    memoryless equation.

**INPUT.** `QuantumCutRecord` (Landauer's second law on each registration step, carried from
`RegistrationHeat/QuantumClausius.lean`) is the sole physical input for the lower bound on
exported heat. The non-equation, tick-count, and order-dependence theorems need no physical
input beyond finite-dimensional density matrices.

**READING.** Measuring a quantum system is dimensional collapse (premise 0); registering
its outcomes is a history-dependent program whose heat book and registration tick count
depend on the order in which non-commuting measurements are performed.
-/

namespace Unification.Program

open Unification.RegistrationCore MeasurementAsErasure Landauer Matrix Finset
open scoped ComplexOrder Classical

noncomputable section

/-! ## Single-step measurement instruction and heat output -/

/-- One quantum measurement instruction on `ℂ^ι` with outcomes in `β`: rotate into the
measurement basis by `U`, pinch onto the blocks of `blk`, and rotate back by `Uᴴ`. -/
structure MeasOp (ι β : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Basis-change unitary `U` (`Uᴴ U = 1`). -/
  U : Matrix ι ι ℂ
  unitary : Uᴴ * U = 1
  /-- Block partition read by the cut in the rotated basis. -/
  blk : ι → β

/-- The record and heat emitted by one quantum measurement step. -/
structure HeatStep (β : Type*) [Fintype β] where
  /-- Outcome distribution of this measurement step. -/
  outcome : ProbDist β
  /-- Minimal Landauer heat floor from von Neumann entropy production: `k_B T (S(ρ') − S(ρ))`. -/
  vnHeat : ℝ
  /-- Tight 0-bit erasure heat for this outcome distribution: `k_B T H(outcome)`. -/
  erasureHeat : ℝ

/-- Internal state carried by the QM → heat registration program: the current quantum state,
the accumulated list of outcome records (most recent first), and cumulative heat totals. -/
structure QMState (ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] where
  ρ : DensityMatrix ι
  record : List (ProbDist β)
  totalHeat : ℝ
  totalErasure : ℝ

section Ticks

variable {β : Type*} [Fintype β]

/-! ## Registration ticks (premise 0: time is the count of registrations) -/

/-- A step emitted by Stage 1 **registers** when its erasure heat is strictly positive
(`0 < h.erasureHeat`, i.e., the outcome distribution has positive Shannon entropy). -/
def HeatStep.registered (h : HeatStep β) : Prop :=
  0 < h.erasureHeat

/-- Indicator tick (`1` if registered, `0` otherwise) for one emitted `HeatStep`. -/
def HeatStep.tick (h : HeatStep β) : ℕ :=
  if h.registered then 1 else 0

@[simp] theorem HeatStep.tick_of_registered {h : HeatStep β} (hr : h.registered) :
    h.tick = 1 := by
  unfold HeatStep.tick; simp [hr]

@[simp] theorem HeatStep.tick_of_not_registered {h : HeatStep β} (hr : ¬ h.registered) :
    h.tick = 0 := by
  unfold HeatStep.tick; simp [hr]

theorem HeatStep.tick_le_one (h : HeatStep β) : h.tick ≤ 1 := by
  unfold HeatStep.tick
  split_ifs <;> omega

/-- Number of registrations along a list of `HeatStep` outputs. -/
def registrationCount : List (HeatStep β) → ℕ
  | [] => 0
  | h :: hs => h.tick + registrationCount hs

@[simp] theorem registrationCount_nil : registrationCount ([] : List (HeatStep β)) = 0 := rfl

@[simp] theorem registrationCount_cons (h : HeatStep β) (hs : List (HeatStep β)) :
    registrationCount (h :: hs) = h.tick + registrationCount hs := rfl

theorem registrationCount_append (hs₁ hs₂ : List (HeatStep β)) :
    registrationCount (hs₁ ++ hs₂) = registrationCount hs₁ + registrationCount hs₂ := by
  induction hs₁ with
  | nil => simp
  | cons h hs ih => simp [ih, Nat.add_assoc]

theorem registrationCount_eq_zero_of_all_not_registered {hs : List (HeatStep β)}
    (h0 : ∀ h ∈ hs, ¬ h.registered) :
    registrationCount hs = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [registrationCount_cons, HeatStep.tick_of_not_registered (h0 h (by simp)),
      ih (fun x hx => h0 x (by simp [hx]))]

theorem registrationCount_take_mono (hs : List (HeatStep β)) :
    Monotone (fun t => registrationCount (hs.take t)) := by
  refine monotone_nat_of_le_succ fun t => ?_
  by_cases ht : t < hs.length
  · rw [List.take_succ_eq_append_getElem ht, registrationCount_append]
    exact Nat.le_add_right _ _
  · have hle : hs.length ≤ t := Nat.le_of_not_lt ht
    rw [List.take_of_length_le hle, List.take_of_length_le (by omega)]

end Ticks

section General

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
/-- Right-inverse unitarity of `op.Uᴴ`: `(op.Uᴴ)ᴴ * op.Uᴴ = 1`. -/
theorem MeasOp.unitaryAdj (op : MeasOp ι β) : (op.Uᴴ)ᴴ * op.Uᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp op.unitary

/-- Post-measurement state of one step `op` applied to `ρ` in the lab basis:
`Uᴴ · pinch_{blk}(U ρ Uᴴ) · U`. -/
def MeasOp.apply (op : MeasOp ι β) (ρ : DensityMatrix ι) : DensityMatrix ι :=
  unitaryConjDensity op.unitaryAdj (pinchDensity op.blk (unitaryConjDensity op.unitary ρ))

/-- Outcome distribution of one step `op` applied to `ρ`:
`p(b) = tr(Π_b U ρ Uᴴ) = tr((Uᴴ Π_b U) ρ)`. -/
def MeasOp.outcomeDist (op : MeasOp ι β) (ρ : DensityMatrix ι) : ProbDist β :=
  blockDist op.blk (unitaryConjDensity op.unitary ρ)

/-- Rotated projective measurement operator for outcome `b` in the lab basis:
`P_b = Uᴴ · Π_b · U`. -/
def MeasOp.proj (op : MeasOp ι β) (b : β) : Matrix ι ι ℂ :=
  op.Uᴴ * blockProj op.blk b * op.U

private theorem unitaryConjDensity_mat' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : DensityMatrix ι) :
    (unitaryConjDensity hU ρ).mat = unitaryConj U ρ.mat := rfl

private theorem pinch_pinch (blk : ι → β) (M : Matrix ι ι ℂ) :
    pinch blk (pinch blk M) = pinch blk M := by
  ext i j
  simp only [pinch_apply]
  split_ifs <;> rfl

/-- **THEOREM (Idempotence of projective measurement).** Repeating the same measurement `op`
immediately leaves the post-measurement state unchanged: `op.apply (op.apply ρ) = op.apply ρ`. -/
theorem MeasOp.apply_idempotent (op : MeasOp ι β) (ρ : DensityMatrix ι) :
    op.apply (op.apply ρ) = op.apply ρ := by
  apply densityMatrix_ext
  have hinv := (unitaryConj_invertible (mul_eq_one_comm.mp op.unitary) op.unitary
    (pinch op.blk (unitaryConj op.U ρ.mat))).2
  simp only [MeasOp.apply, unitaryConjDensity_mat', pinchDensity_mat, hinv, pinch_pinch]

/-- The registration tick count of a `QuantumHistory` (`RegistrationCore.TickCount ℕ`):
cumulative count of steps `k < t` whose outcome distribution has positive Shannon entropy. -/
def _root_.Unification.RegistrationCore.QuantumHistory.regTickCount
    (H : QuantumHistory ι β) : TickCount ℕ where
  count t := ((Finset.range t).sum (fun k =>
    if 0 < shannonEntropy (blockDist (H.blk k) (H.pre k)) then (1 : ℕ) else 0) : ℕ)
  mono := monotone_nat_of_le_succ fun t => by
    apply Nat.cast_le.mpr
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _

/-! ## Stage 1 program (`qmToHeatProgram`) -/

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

/-- The cumulative registration tick count along prefixes of a finite measurement history `xs`
as a `RegistrationCore.TickCount ℕ`. -/
def qmTickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β)) :
    TickCount ℕ where
  count t := (registrationCount ((qmToHeatProgram bath ρ₀).run (xs.take t)) : ℝ)
  mono := fun a b hab => by
    simp only [Mealy.run_take]
    exact Nat.cast_le.mpr (registrationCount_take_mono ((qmToHeatProgram bath ρ₀).run xs) hab)

@[simp] theorem qmTickCount_length (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β)) :
    (qmTickCount bath ρ₀ xs).count xs.length =
      (registrationCount ((qmToHeatProgram bath ρ₀).run xs) : ℝ) := by
  simp [qmTickCount]

/-- **THEOREM (Per-step quantum heat books).** At every step, `0 ≤ vnHeat ≤ erasureHeat`. -/
theorem qmToHeat_step_books (bath : ThermalBath) (st : QMState ι β) (op : MeasOp ι β) :
    let out := ((qmToHeatProgram bath st.ρ).step st op).2
    0 ≤ out.vnHeat ∧ out.vnHeat ≤ out.erasureHeat := by
  dsimp only [qmToHeatProgram, MeasOp.apply, MeasOp.outcomeDist]
  have hkT := bath.kT_pos.le
  have hpost : vonNeumannEntropy
      (unitaryConjDensity op.unitaryAdj (pinchDensity op.blk (unitaryConjDensity op.unitary st.ρ))) =
      vonNeumannEntropy (pinchDensity op.blk (unitaryConjDensity op.unitary st.ρ)) :=
    vonNeumann_unitaryConj op.unitaryAdj _
  have hpre : vonNeumannEntropy (unitaryConjDensity op.unitary st.ρ) = vonNeumannEntropy st.ρ :=
    vonNeumann_unitaryConj op.unitary st.ρ
  rw [hpost]
  have hge : vonNeumannEntropy st.ρ ≤
      vonNeumannEntropy (pinchDensity op.blk (unitaryConjDensity op.unitary st.ρ)) := by
    rw [← hpre]; exact vonNeumann_pinch_ge _ _
  have hle : vonNeumannEntropy (pinchDensity op.blk (unitaryConjDensity op.unitary st.ρ)) -
      vonNeumannEntropy st.ρ ≤ shannonEntropy (blockDist op.blk (unitaryConjDensity op.unitary st.ρ)) := by
    rw [← hpre]; exact vonNeumann_pinch_sub_le _ _
  exact ⟨mul_nonneg hkT (sub_nonneg.mpr hge), mul_le_mul_of_nonneg_left hle hkT⟩

/-- Every step with strictly positive von Neumann entropy production (`0 < vnHeat`, a
collapse across distinct blocks) is registered (`0 < erasureHeat`). -/
theorem HeatStep.registered_of_vnHeat_pos (bath : ThermalBath) (st : QMState ι β)
    (op : MeasOp ι β) (hpos : 0 < ((qmToHeatProgram bath st.ρ).step st op).2.vnHeat) :
    ((qmToHeatProgram bath st.ρ).step st op).2.registered :=
  lt_of_lt_of_le hpos (qmToHeat_step_books bath st op).2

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

/-- Preceding measurement basis unitary at step `k` starting from frame unitary `V`
(`V` at `k = 0`, `(xs[j]).U` at `k = j + 1`). -/
def MeasOp.prevUFrom (V : Matrix ι ι ℂ) (xs : List (MeasOp ι β)) : ℕ → Matrix ι ι ℂ
  | 0 => V
  | k + 1 => if hk : k < xs.length then (xs[k]).U else 1

/-- Preceding measurement basis unitary at step `k` (`1` at `k = 0`, `(xs[j]).U` at `k = j + 1`).
Used to translate lab-frame `MeasOp` steps (`Uᴴ pinch(U ρ Uᴴ) U`) into the rotating-frame
`QuantumHistory` convention (`state (k+1) = pinch(H.U k · state k · (H.U k)ᴴ)`). -/
abbrev MeasOp.prevU (xs : List (MeasOp ι β)) : ℕ → Matrix ι ι ℂ :=
  MeasOp.prevUFrom 1 xs

omit [Fintype β] [DecidableEq β] in
theorem MeasOp.prevU_unitary (xs : List (MeasOp ι β)) (k : ℕ) :
    (MeasOp.prevU xs k)ᴴ * MeasOp.prevU xs k = 1 := by
  cases k with
  | zero => simp [MeasOp.prevU, MeasOp.prevUFrom]
  | succ k =>
    dsimp only [MeasOp.prevU, MeasOp.prevUFrom]
    split_ifs with hk
    · exact (xs[k]).unitary
    · simp

private theorem unitary_mul_conjTranspose {U V : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * Vᴴ)ᴴ * (U * Vᴴ) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U Vᴴ, hU, Matrix.one_mul]
  exact mul_eq_one_comm.mp hV

private theorem unitaryConj_rel {U V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (M : Matrix ι ι ℂ) :
    unitaryConj (U * Vᴴ) (unitaryConj V M) = unitaryConj U M := by
  have hVV : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  unfold unitaryConj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Vᴴ) * (V * M * Vᴴ) * (V * Uᴴ)
      = U * ((Vᴴ * V) * M * (Vᴴ * V)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * M * Uᴴ := by rw [hV, Matrix.one_mul, Matrix.mul_one]

/-- A `QuantumHistory` matches a finite lab-frame measurement list `xs` when its initial
state is `ρ₀` and its rotating-frame step `k` applies the relative basis change
`H.U k = (xs[k]).U * (prevU xs k)ᴴ` followed by pinching onto `(xs[k]).blk`. -/
def MatchesHistory (H : QuantumHistory ι β) (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β)) : Prop :=
  H.ρ₀ = ρ₀ ∧
    ∀ (k : ℕ) (hk : k < xs.length),
      H.U k = (xs[k]).U * (MeasOp.prevU xs k)ᴴ ∧ H.blk k = (xs[k]).blk

/-- Extend a finite lab-frame measurement list `xs` (padded with identity measurements after
`xs.length`) into a rotating-frame `QuantumHistory`. -/
def MeasOp.toQuantumHistory (ρ₀ : DensityMatrix ι) (defaultBlk : ι → β) (xs : List (MeasOp ι β)) :
    QuantumHistory ι β where
  ρ₀ := ρ₀
  U k := if hk : k < xs.length then (xs[k]).U * (MeasOp.prevU xs k)ᴴ else 1
  unitary k := by
    by_cases hk : k < xs.length
    · simp only [hk, ↓reduceDIte]
      exact unitary_mul_conjTranspose (xs[k]).unitary (MeasOp.prevU_unitary xs k)
    · simp only [hk, ↓reduceDIte, conjTranspose_one, Matrix.one_mul]
  blk k := if hk : k < xs.length then (xs[k]).blk else defaultBlk

omit [Fintype β] [DecidableEq β] in
theorem MeasOp.toQuantumHistory_matches (ρ₀ : DensityMatrix ι) (defaultBlk : ι → β)
    (xs : List (MeasOp ι β)) :
    MatchesHistory (MeasOp.toQuantumHistory ρ₀ defaultBlk xs) ρ₀ xs := by
  refine ⟨rfl, fun k hk => ?_⟩
  simp [MeasOp.toQuantumHistory, hk]

private theorem qmToHeat_runFrom_matches_history_aux (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (H : QuantumHistory ι β) (ys : List (MeasOp ι β)) :
    ∀ (t : ℕ) (V : Matrix ι ι ℂ) (hV : Vᴴ * V = 1) (st : QMState ι β),
      H.state t = unitaryConjDensity hV st.ρ →
      (∀ (k : ℕ) (hk : k < ys.length),
        H.U (t + k) = (ys[k]).U * (MeasOp.prevUFrom V ys k)ᴴ ∧
        H.blk (t + k) = (ys[k]).blk) →
      vonNeumannEntropy ((qmToHeatProgram bath ρ₀).runFrom st ys).1.ρ =
          vonNeumannEntropy (H.state (t + ys.length)) ∧
        registrationCount ((qmToHeatProgram bath ρ₀).runFrom st ys).2 =
          (Finset.Ico t (t + ys.length)).sum (fun k =>
            if 0 < shannonEntropy (blockDist (H.blk k) (H.pre k)) then (1 : ℕ) else 0) := by
  induction ys with
  | nil =>
    intro t V hV st hρ _
    simp only [Mealy.runFrom_nil, List.length_nil, Nat.add_zero, registrationCount_nil,
      Finset.Ico_self, Finset.sum_empty, and_true]
    rw [hρ, vonNeumann_unitaryConj]
  | cons op ops ih =>
    intro t V hV st hρ hmatch
    have h0 := hmatch 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, MeasOp.prevUFrom] at h0
    have hpre_eq : H.pre t = unitaryConjDensity op.unitary st.ρ := by
      apply densityMatrix_ext
      simp only [QuantumHistory.pre, unitaryConjDensity_mat', hρ, h0.1]
      exact unitaryConj_rel hV st.ρ.mat
    have hstate_succ : H.state (t + 1) =
        unitaryConjDensity op.unitary ((qmToHeatProgram bath ρ₀).step st op).1.ρ := by
      apply densityMatrix_ext
      have hinv := (unitaryConj_invertible (mul_eq_one_comm.mp op.unitary) op.unitary
        (pinch op.blk (unitaryConj op.U st.ρ.mat))).2
      simp only [QuantumHistory.state_succ, qmToHeatProgram_step, MeasOp.apply,
        pinchDensity_mat, unitaryConjDensity_mat', hpre_eq, h0.2, hinv]
    have htail : ∀ (k : ℕ) (hk : k < ops.length),
        H.U ((t + 1) + k) = (ops[k]).U * (MeasOp.prevUFrom op.U ops k)ᴴ ∧
          H.blk ((t + 1) + k) = (ops[k]).blk := by
      intro k hk
      have h' := hmatch (k + 1) (by simp; omega)
      have hadd : t + (k + 1) = (t + 1) + k := by omega
      rw [hadd] at h'
      cases k with
      | zero => simpa [MeasOp.prevUFrom] using h'
      | succ j =>
        have hj : j < ops.length := by omega
        simpa [MeasOp.prevUFrom, hj] using h'
    obtain ⟨hS, hreg⟩ := ih (t + 1) op.U op.unitary ((qmToHeatProgram bath ρ₀).step st op).1
      hstate_succ htail
    have hlen : t + (op :: ops).length = (t + 1) + ops.length := by simp; omega
    constructor
    · rw [Mealy.runFrom_cons, hlen]
      exact hS
    · rw [Mealy.runFrom_cons, registrationCount_cons, hreg, hlen,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : t < (t + 1) + ops.length)]
      congr 1
      have hout : op.outcomeDist st.ρ = blockDist (H.blk t) (H.pre t) := by
        unfold MeasOp.outcomeDist
        rw [hpre_eq, h0.2]
      have hiff : (0 < bath.kT * shannonEntropy (op.outcomeDist st.ρ)) ↔
          0 < shannonEntropy (blockDist (H.blk t) (H.pre t)) := by
        rw [hout]
        exact mul_pos_iff_of_pos_left bath.kT_pos
      change (if 0 < bath.kT * shannonEntropy (op.outcomeDist st.ρ) then 1 else 0) = _
      exact if_congr hiff rfl rfl

omit [Fintype β] [DecidableEq β] in
private theorem matchesHistory_aux_hyp {H : QuantumHistory ι β} {ρ₀ : DensityMatrix ι}
    {xs : List (MeasOp ι β)} (hmatch : MatchesHistory H ρ₀ xs) :
    ∀ (k : ℕ) (hk : k < xs.length),
      H.U (0 + k) = (xs[k]).U * (MeasOp.prevUFrom (1 : Matrix ι ι ℂ) xs k)ᴴ ∧
      H.blk (0 + k) = (xs[k]).blk := by
  intro k hk
  simpa only [Nat.zero_add] using hmatch.2 k hk

theorem qmToHeat_entropy_eq_history (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {xs : List (MeasOp ι β)} (hmatch : MatchesHistory H ρ₀ xs) :
    vonNeumannEntropy ((qmToHeatProgram bath ρ₀).stateAfter xs).ρ =
      vonNeumannEntropy (H.state xs.length) := by
  have h1 : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  have h0 : H.state 0 = unitaryConjDensity h1 (qmToHeatProgram (β := β) bath ρ₀).init.ρ := by
    apply densityMatrix_ext
    simp [QuantumHistory.state, hmatch.1, unitaryConjDensity_mat', unitaryConj]
  have h := (qmToHeat_runFrom_matches_history_aux bath ρ₀ H xs 0 1 h1 _ h0
    (matchesHistory_aux_hyp hmatch)).1
  simpa [Mealy.stateAfter] using h

/-- **THEOREM (Stage 1 registration count equals the quantum history's `TickCount`).**
For any `QuantumHistory` matching `xs`, the number of registered steps emitted by
`qmToHeatProgram` equals `H.regTickCount.count xs.length`. -/
theorem qmToHeat_regCount_eq_history_tickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {xs : List (MeasOp ι β)} (hmatch : MatchesHistory H ρ₀ xs) :
    (registrationCount ((qmToHeatProgram bath ρ₀).run xs) : ℝ) =
      H.regTickCount.count xs.length := by
  have h1 : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  have h0 : H.state 0 = unitaryConjDensity h1 (qmToHeatProgram (β := β) bath ρ₀).init.ρ := by
    apply densityMatrix_ext
    simp [QuantumHistory.state, hmatch.1, unitaryConjDensity_mat', unitaryConj]
  have h := (qmToHeat_runFrom_matches_history_aux bath ρ₀ H xs 0 1 h1 _ h0
    (matchesHistory_aux_hyp hmatch)).2
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range] at h
  change (registrationCount ((qmToHeatProgram bath ρ₀).runFrom _ xs).2 : ℝ) = _
  rw [h]
  rfl

/-- **THEOREM (QM → heat Clausius bound, arbitrary initial memory).** Under the NAMED INPUT
`Q : QuantumCutRecord` whose history matches `xs`, the exported heat plus `k_B T ΔH(memory)`
is at least the summed Landauer heat emitted by `qmToHeatProgram`. -/
theorem qmToHeat_le_cutRecord_heat_general {M : Type*} [Fintype M] [DecidableEq M]
    {bath : ThermalBath} {ρ₀ : DensityMatrix ι} {xs : List (MeasOp ι β)}
    (Q : QuantumCutRecord bath ι β M) (hmatch : MatchesHistory Q.hist ρ₀ xs) :
    (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.vnHeat).sum -
        bath.kT * (shannonEntropy (Q.toHistory.record xs.length) - shannonEntropy Q.init) ≤
      Q.toHistory.heat 0 xs.length := by
  rw [qmToHeat_sum_vnHeat, qmToHeat_entropy_eq_history bath ρ₀ hmatch, ← hmatch.1]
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
  rw [qmToHeat_sum_vnHeat, qmToHeat_entropy_eq_history bath ρ₀ hmatch, ← hmatch.1]
  exact (Q.quantum_clausius_of_full hfull xs.length).1

/-! ## Inhabitation: outcome-storing (`M = β`) and 0-bit (`M = Unit`) `QuantumCutRecord` witnesses -/

/-- Uniform probability distribution on a nonempty finite alphabet `β`. -/
def uniformProbDist (β : Type*) [Fintype β] [Nonempty β] : ProbDist β where
  prob _ := (Fintype.card β : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    simp [Finset.sum_const, nsmul_eq_mul]

theorem shannonEntropy_uniformProbDist (β : Type*) [Fintype β] [Nonempty β] :
    shannonEntropy (uniformProbDist β) = Real.log (Fintype.card β : ℝ) := by
  have hpos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  unfold shannonEntropy uniformProbDist
  simp only [Real.negMulLog, Real.log_inv, mul_neg, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hpos.ne']

/-- A tight full-memory `QuantumCutRecord` on `M = β` that genuinely stores each arriving
outcome (`u _ _ b := b`), initialized at full capacity (`uniformProbDist β`, entropy
`ln |β|`), with each step realized by `tightProcess`. -/
def tightFullCutRecord [Nonempty β] (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β) :
    QuantumCutRecord bath ι β β where
  hist := H
  init := uniformProbDist β
  u _ _ b := b
  slot := slot
  proc k := tightProcess bath
    (H.recJoint (uniformProbDist β) (fun _ _ b => b) k)
    ((H.recLaw (uniformProbDist β) (fun _ _ b => b) (k + 1)).prod (ProbDist.pointMass slot))
  initial_eq _ := rfl
  final_eq _ := rfl

/-- `tightFullCutRecord` starts at full capacity `H(init) = ln |β|` (e.g., `ln 2` for `Bool`). -/
theorem tightFullCutRecord_full [Nonempty β] (bath : ThermalBath) (H : QuantumHistory ι β)
    (slot : β) :
    shannonEntropy (tightFullCutRecord bath H slot).init = Real.log (Fintype.card β : ℝ) :=
  shannonEntropy_uniformProbDist β

/-- After step `k + 1`, `tightFullCutRecord`'s memory holds the outcome `b_k` of that step. -/
theorem tightFullCutRecord_stores_outcome [Nonempty β] (bath : ThermalBath) (H : QuantumHistory ι β)
    (slot : β) (k : ℕ) (m₀ : β) (bs : Fin (k + 1) → β) :
    cutMemAt (tightFullCutRecord bath H slot).u (k + 1) m₀ bs = bs (Fin.last k) := rfl

/-- **0-bit structural witness (`M = Unit`).** A degenerate 1-state (`0`-bit) `QuantumCutRecord`
with trivial update `u _ _ _ = ()`: it stores zero bits and therefore erases the full
outcome entropy `k_B T H(outcome)` at every step, matching the `erasureHeat` column of
`HeatStep`. -/
def zeroBitCutRecord (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β) :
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

theorem zeroBitCutRecord_full (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β) :
    shannonEntropy (zeroBitCutRecord bath H slot).init = Real.log (Fintype.card Unit : ℝ) := by
  simp [zeroBitCutRecord, shannonEntropy_of_subsingleton]

theorem zeroBitCutRecord_step_heat (bath : ThermalBath) (H : QuantumHistory ι β) (slot : β)
    (k : ℕ) :
    ((zeroBitCutRecord bath H slot).proc k).heat =
      bath.kT * shannonEntropy (blockDist (H.blk k) (H.pre k)) := by
  simp only [zeroBitCutRecord, tightProcess]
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

private theorem zeroBitCutRecord_heat_eq_sum_aux (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (H : QuantumHistory ι β) (slot : β) (ys : List (MeasOp ι β)) :
    ∀ (t : ℕ) (V : Matrix ι ι ℂ) (hV : Vᴴ * V = 1) (st : QMState ι β),
      H.state t = unitaryConjDensity hV st.ρ →
      (∀ (k : ℕ) (hk : k < ys.length),
        H.U (t + k) = (ys[k]).U * (MeasOp.prevUFrom V ys k)ᴴ ∧
        H.blk (t + k) = (ys[k]).blk) →
      (zeroBitCutRecord bath H slot).toHistory.heat t (t + ys.length) =
        (((qmToHeatProgram bath ρ₀).runFrom st ys).2.map HeatStep.erasureHeat).sum := by
  induction ys with
  | nil =>
    intro t V hV st _ _
    simp [CorrRecordHistory.heat, Mealy.runFrom]
  | cons op ops ih =>
    intro t V hV st hρ hm
    have h0 := hm 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, MeasOp.prevUFrom] at h0
    have hpre_eq : H.pre t = unitaryConjDensity op.unitary st.ρ := by
      apply densityMatrix_ext
      simp only [QuantumHistory.pre, unitaryConjDensity_mat', hρ, h0.1]
      exact unitaryConj_rel hV st.ρ.mat
    have hstate_succ : H.state (t + 1) =
        unitaryConjDensity op.unitary ((qmToHeatProgram bath ρ₀).step st op).1.ρ := by
      apply densityMatrix_ext
      have hinv := (unitaryConj_invertible (mul_eq_one_comm.mp op.unitary) op.unitary
        (pinch op.blk (unitaryConj op.U st.ρ.mat))).2
      simp only [QuantumHistory.state_succ, qmToHeatProgram_step, MeasOp.apply,
        pinchDensity_mat, unitaryConjDensity_mat', hpre_eq, h0.2, hinv]
    have htail : ∀ (k : ℕ) (hk : k < ops.length),
        H.U ((t + 1) + k) = (ops[k]).U * (MeasOp.prevUFrom op.U ops k)ᴴ ∧
          H.blk ((t + 1) + k) = (ops[k]).blk := by
      intro k hk
      have h' := hm (k + 1) (by simp; omega)
      have hadd : t + (k + 1) = (t + 1) + k := by omega
      rw [hadd] at h'
      cases k with
      | zero => simpa [MeasOp.prevUFrom] using h'
      | succ j =>
        have hj : j < ops.length := by omega
        simpa [MeasOp.prevUFrom, hj] using h'
    have hrec := ih (t + 1) op.U op.unitary ((qmToHeatProgram bath ρ₀).step st op).1
      hstate_succ htail
    have hsplit : (zeroBitCutRecord bath H slot).toHistory.heat t (t + (op :: ops).length) =
        ((zeroBitCutRecord bath H slot).proc t).heat +
          (zeroBitCutRecord bath H slot).toHistory.heat (t + 1) ((t + 1) + ops.length) := by
      simp only [CorrRecordHistory.heat, QuantumCutRecord.toHistory, List.length_cons]
      rw [show t + (ops.length + 1) = (t + 1) + ops.length by omega]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t < (t + 1) + ops.length)]
    have hout : op.outcomeDist st.ρ = blockDist (H.blk t) (H.pre t) := by
      unfold MeasOp.outcomeDist
      rw [hpre_eq, h0.2]
    rw [hsplit, hrec, zeroBitCutRecord_step_heat, Mealy.runFrom_cons, List.map_cons,
      List.sum_cons, qmToHeatProgram_step]
    dsimp only
    rw [hout]

/-- The 0-bit witness `zeroBitCutRecord` exports total heat equal to the summed `erasureHeat`
emitted by `qmToHeatProgram`. -/
theorem zeroBitCutRecord_heat_eq_sum (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (H : QuantumHistory ι β) (slot : β) (xs : List (MeasOp ι β))
    (hmatch : MatchesHistory H ρ₀ xs) :
    (zeroBitCutRecord bath H slot).toHistory.heat 0 xs.length =
      (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.erasureHeat).sum := by
  have h1 : (1 : Matrix ι ι ℂ)ᴴ * 1 = 1 := by simp
  have h0 : H.state 0 = unitaryConjDensity h1 (qmToHeatProgram (β := β) bath ρ₀).init.ρ := by
    apply densityMatrix_ext
    simp [QuantumHistory.state, hmatch.1, unitaryConjDensity_mat', unitaryConj]
  have h := zeroBitCutRecord_heat_eq_sum_aux bath ρ₀ H slot xs 0 1 h1 _ h0
    (matchesHistory_aux_hyp hmatch)
  simpa [Mealy.run] using h

end General

/-! ## Concrete non-commuting qubit example: same final state, different records, heat, and ticks -/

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

/-- Computational (`Z`-basis) measurement on a qubit. -/
def measZ : MeasOp Bool Bool where
  U := 1
  unitary := by simp
  blk := id

/-- Genuine `X`-basis projective measurement on a qubit: `H · pinch_Z(H ρ H) · H`. -/
def measX : MeasOp Bool Bool where
  U := hadamard
  unitary := hadamard_unitary
  blk := id

theorem measZ_proj_false : measZ.proj false = ket0.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MeasOp.proj, measZ, ket0, Matrix.vecMulVec_apply]

theorem measX_proj_false : measX.proj false = coherentPair.mat := by
  have hh : halfAmp * halfAmp = 1 / 2 := by
    have := halfAmp_mul_star
    rwa [halfAmp_conj] at this
  have hc : (starRingEnd ℂ) halfAmp = halfAmp := halfAmp_conj
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MeasOp.proj, measX, hadamard, coherentPair_mat,
      Matrix.mul_apply, Fintype.univ_bool, hc, hh]

/-- **THEOREM (Non-commuting `Z` and `X` measurement projectors).** The `false`-outcome
projectors of `measZ` (`|0⟩⟨0|`) and `measX` (`|+⟩⟨+|`) do not commute. -/
theorem measZ_measX_proj_not_commute :
    measZ.proj false * measX.proj false ≠ measX.proj false * measZ.proj false := by
  rw [measZ_proj_false, measX_proj_false]
  intro h
  have h01 := congrFun (congrFun h false) true
  simp [ket0, coherentPair_mat, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Fintype.univ_bool] at h01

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

theorem hadamard_conj_coherentPair :
    unitaryConjDensity hadamard_unitary coherentPair = ket0 := by
  apply densityMatrix_ext
  rw [← hadamard_conj_ket0, unitaryConjDensity_mat', unitaryConjDensity_mat']
  have hinv := (unitaryConj_invertible (mul_eq_one_comm.mp hadamard_unitary)
    hadamard_unitary ket0.mat).1
  rwa [hadamard_conjTranspose] at hinv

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
  have hpinch : pinchDensity id (unitaryConjDensity hadamard_unitary ket0) = maxMixed := by
    apply densityMatrix_ext
    rw [hadamard_conj_ket0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [maxMixed, pinchDensity_mat, pinch_apply, coherentPair_mat]
  change (unitaryConjDensity measX.unitaryAdj
    (pinchDensity id (unitaryConjDensity hadamard_unitary ket0))).mat = maxMixed.mat
  rw [hpinch, unitaryConjDensity_mat']
  change unitaryConj hadamardᴴ maxMixed.mat = maxMixed.mat
  rw [hadamard_conjTranspose]
  exact congrArg DensityMatrix.mat hadamard_conj_maxMixed

/-- `measX` fixes the `X`-eigenstate `|+⟩⟨+|` (`coherentPair`). -/
theorem measX_apply_coherentPair : measX.apply coherentPair = coherentPair := by
  apply densityMatrix_ext
  have hpinch : pinchDensity id (unitaryConjDensity hadamard_unitary coherentPair) = ket0 := by
    apply densityMatrix_ext
    rw [hadamard_conj_coherentPair]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ket0, pinchDensity_mat, pinch_apply, Matrix.vecMulVec_apply]
  change (unitaryConjDensity measX.unitaryAdj
    (pinchDensity id (unitaryConjDensity hadamard_unitary coherentPair))).mat = coherentPair.mat
  rw [hpinch, unitaryConjDensity_mat']
  change unitaryConj hadamardᴴ ket0.mat = coherentPair.mat
  rw [hadamard_conjTranspose]
  exact congrArg DensityMatrix.mat hadamard_conj_ket0

theorem measZ_apply_coherentPair : measZ.apply coherentPair = maxMixed := by
  apply densityMatrix_ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MeasOp.apply, measZ, coherentPair_mat, maxMixed, pinchDensity_mat, pinch_apply,
      unitaryConjDensity_mat', unitaryConj]

/-- Every qubit `MeasOp Bool Bool` fixes the maximally mixed state `I/2`. -/
theorem measOp_apply_maxMixed (op : MeasOp Bool Bool) : op.apply maxMixed = maxMixed := by
  have hmat : maxMixed.mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [maxMixed]
  have hU1 : op.U * op.Uᴴ = 1 := mul_eq_one_comm.mp op.unitary
  have h1 : unitaryConj op.U maxMixed.mat = maxMixed.mat := by
    rw [hmat, unitaryConj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  have h2 : pinch op.blk maxMixed.mat = maxMixed.mat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [maxMixed, pinch_apply]
  have h3 : unitaryConj op.Uᴴ maxMixed.mat = maxMixed.mat := by
    rw [hmat, unitaryConj, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, op.unitary]
  apply densityMatrix_ext
  simp only [MeasOp.apply, unitaryConjDensity_mat', pinchDensity_mat, h1, h2, h3]

theorem measZ_apply_maxMixed : measZ.apply maxMixed = maxMixed :=
  measOp_apply_maxMixed measZ

theorem measX_apply_maxMixed : measX.apply maxMixed = maxMixed :=
  measOp_apply_maxMixed measX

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

theorem measX_outcome_coherentPair :
    measX.outcomeDist coherentPair = ProbDist.pointMass false := by
  ext b
  change (blockDist id (unitaryConjDensity hadamard_unitary coherentPair)).prob b = _
  rw [hadamard_conj_coherentPair, blockDist_eq_pushDist]
  have hd : diagDist ket0 = ProbDist.pointMass false := by
    ext i
    fin_cases i <;> simp [diagDist, ket0, Matrix.vecMulVec_apply, ProbDist.pointMass]
  rw [hd]
  change (pushDist (fun x => x) (ProbDist.pointMass false)).prob b = _
  rw [pushDist_id']

theorem measZ_outcome_coherentPair : measZ.outcomeDist coherentPair = uniformBool := by
  ext b
  rw [MeasOp.outcomeDist, blockDist_eq_pushDist]
  have hd : diagDist (unitaryConjDensity measZ.unitary coherentPair) = uniformBool := by
    ext i
    fin_cases i <;> simp [diagDist, measZ, coherentPair_mat, unitaryConjDensity_mat',
      unitaryConj, uniformBool]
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

theorem vonNeumannEntropy_coherentPair : vonNeumannEntropy coherentPair = 0 := by
  rw [← hadamard_conj_ket0, vonNeumann_unitaryConj, vonNeumannEntropy_ket0]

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

/-- **THEOREM (X-basis measurement on `|+⟩⟨+|` pays zero heat and registers nothing).**
Running `[measX, measX]` on `coherentPair` (`|+⟩⟨+|`) emits `[0, 0]` for both `vnHeat`
and `erasureHeat`, and produces `0` registrations. -/
theorem qubit_measX_coherentPair_zero_heat (bath : ThermalBath) :
    let out := (qmToHeatProgram (β := Bool) bath coherentPair).run [measX, measX]
    out.map HeatStep.vnHeat = [0, 0] ∧
      out.map HeatStep.erasureHeat = [0, 0] ∧
      registrationCount out = 0 := by
  dsimp only
  simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
    qmToHeatProgram_step, measX_apply_coherentPair, measX_outcome_coherentPair,
    vonNeumannEntropy_coherentPair, shannonEntropy_pointMass_false, sub_self, mul_zero,
    List.map_cons, List.map_nil, registrationCount_cons, registrationCount_nil]
  simp [HeatStep.tick, HeatStep.registered]

/-- **THEOREM (Z-basis measurement on `|0⟩⟨0|` registers nothing).** -/
theorem qubit_measZ_ket0_zero_reg (bath : ThermalBath) :
    registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run [measZ, measZ]) = 0 := by
  simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
    qmToHeatProgram_step, measZ_apply_ket0, measZ_outcome_ket0,
    shannonEntropy_pointMass_false, mul_zero, registrationCount_cons, registrationCount_nil]
  simp [HeatStep.tick, HeatStep.registered]

/-- **THEOREM (Same final state for both orders).** Starting from `|0⟩⟨0|`, measuring
`[measZ, measX]` and `[measX, measZ]` leave the qubit in the exact same final state `I / 2`. -/
theorem qubit_same_final_state (bath : ThermalBath) :
    ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).ρ = maxMixed ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).ρ = maxMixed := by
  constructor <;>
    simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measZ_apply_ket0, measX_apply_ket0, measZ_apply_maxMixed]

/-- **THEOREM (Different records for the two orders).** Starting from `|0⟩⟨0|`, `[measZ, measX]`
and `[measX, measZ]` produce distinct outcome records despite ending in the same quantum state. -/
theorem qubit_diff_records (bath : ThermalBath) :
    ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measZ, measX]).record ≠
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter [measX, measZ]).record := by
  simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
    qmToHeatProgram_step, measZ_apply_ket0, measX_apply_ket0, measZ_outcome_ket0,
    measX_outcome_ket0, measZ_outcome_maxMixed, ne_eq, List.cons.injEq, true_and, and_true]
  intro h
  have hfalse := congrArg (fun p : ProbDist Bool => p.prob false) h
  simp [ProbDist.pointMass, uniformBool] at hfalse

/-- **THEOREM (Different total heat for the two orders).** Starting from `|0⟩⟨0|`,
`[measZ, measX]` pays tight erasure heat `k_B T ln 2`, whereas `[measX, measZ]` pays
`2 k_B T ln 2`, strictly more, despite reaching the exact same final quantum state `I / 2`. -/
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

/-- **THEOREM (Different registration tick counts for the two orders).** Starting from
`|0⟩⟨0|`, `[measZ, measX]` registers `1` tick whereas `[measX, measZ]` registers `2` ticks. -/
theorem qubit_diff_reg_count (bath : ThermalBath) :
    registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run [measZ, measX]) = 1 ∧
      registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run [measX, measZ]) = 2 := by
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  constructor
  · simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measZ_apply_ket0, measX_apply_ket0, measZ_outcome_ket0,
      measX_outcome_ket0, shannonEntropy_pointMass_false, shannonEntropy_uniformBool, mul_zero,
      registrationCount_cons, registrationCount_nil]
    simp [HeatStep.tick, HeatStep.registered, hpos]
  · simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_apply_ket0, measZ_apply_maxMixed, measX_outcome_ket0,
      measZ_outcome_maxMixed, shannonEntropy_uniformBool,
      registrationCount_cons, registrationCount_nil]
    simp [HeatStep.tick, HeatStep.registered, hpos]

private theorem qubit_measX_maxMixed_reg_count (bath : ThermalBath) (st : QMState Bool Bool)
    (hρ : st.ρ = maxMixed) (m : ℕ) :
    registrationCount ((qmToHeatProgram (β := Bool) bath ket0).runFrom st (List.replicate m measX)).2 = m := by
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  induction m generalizing st with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Mealy.runFrom_cons, registrationCount_cons, qmToHeatProgram_step]
    have hstep_ρ : ((qmToHeatProgram (β := Bool) bath ket0).step st measX).1.ρ = maxMixed := by
      simp [qmToHeatProgram_step, hρ, measX_apply_maxMixed]
    have hrec := ih _ hstep_ρ
    simp only [qmToHeatProgram_step] at hrec
    rw [hrec, hρ, measX_outcome_maxMixed, shannonEntropy_uniformBool]
    simp [HeatStep.tick, HeatStep.registered, hpos]
    omega

/-- **THEOREM (Unbounded registration count on a qubit).** Running `m` copies of `measX` on
`|0⟩⟨0|` produces exactly `m` registrations. -/
theorem qubit_measX_ket0_reg_count (bath : ThermalBath) (m : ℕ) :
    registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run (List.replicate m measX)) = m := by
  cases m with
  | zero => simp [Mealy.run]
  | succ m =>
    have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
    rw [Mealy.run, List.replicate_succ, Mealy.runFrom_cons, registrationCount_cons]
    have hst : ((qmToHeatProgram (β := Bool) bath ket0).step
        (qmToHeatProgram (β := Bool) bath ket0).init measX).1.ρ = maxMixed := by
      simp [qmToHeatProgram_init, qmToHeatProgram_step, measX_apply_ket0]
    have hrec := qubit_measX_maxMixed_reg_count bath _ hst m
    rw [hrec]
    simp [qmToHeatProgram_init, qmToHeatProgram_step, measX_outcome_ket0,
      shannonEntropy_uniformBool, HeatStep.tick, HeatStep.registered, hpos]
    omega

/-- **THEOREM (Not a function of the final quantum state).** Starting from `|0⟩⟨0|`, no
function `f : DensityMatrix → ℝ` of the present quantum state reproduces the total erasure
heat paid by `qmToHeatProgram`. -/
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

/-- **THEOREM (Stage 1 tight erasure heat is not an equation, from measurement order).**
Starting from `|0⟩⟨0|`, `[measZ, measX]` emits erasure heats `[0, k_B T ln 2]` whereas
`[measX, measZ]` emits `[k_B T ln 2, k_B T ln 2]`, so `measZ` produces different erasure
heat depending on whether `measX` came first. -/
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

/-- **THEOREM (Stage 1 Landauer heat alone is not an equation, from repeated `measX`).**
Starting from `|0⟩⟨0|`, `[measX, measX]` emits Landauer step heats `[k_B T ln 2, 0]`, so
a repeated measurement of the same observable yields different Landauer heat after collapse. -/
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

/-- **THEOREM (Stage 1 QM → heat is a program, not an equation).** Starting from `|0⟩⟨0|`,
`qmToHeatProgram bath ket0` equals no memoryless equation — deduced directly from the
non-commuting measurement-order comparison `[measZ, measX]` vs `[measX, measZ]`
(`qmToHeat_erasureHeat_not_equation`). -/
theorem qmToHeatProgram_not_equation (bath : ThermalBath) :
    ¬ IsEquation (qmToHeatProgram (β := Bool) bath ket0) :=
  not_equation_of_mapOut HeatStep.erasureHeat (qmToHeat_erasureHeat_not_equation bath)

/-- **THEOREM (Initial-state qualification: on `I/2`, Stage 1 is a memoryless equation).**
Because every `MeasOp Bool Bool` leaves `maxMixed` (`I/2`) unchanged, `qmToHeatProgram`
started at `maxMixed` depends only on the current measurement instruction. -/
theorem qmToHeatProgram_maxMixed_isEquation (bath : ThermalBath) :
    IsEquation (qmToHeatProgram (β := Bool) bath maxMixed) := by
  let f : MeasOp Bool Bool → HeatStep Bool := fun op =>
    ⟨op.outcomeDist maxMixed, 0, bath.kT * shannonEntropy (op.outcomeDist maxMixed)⟩
  refine ⟨f, fun xs => ?_⟩
  suffices h : ∀ (st : QMState Bool Bool), st.ρ = maxMixed →
      ((qmToHeatProgram (β := Bool) bath maxMixed).runFrom st xs).2 = xs.map f by
    exact h _ rfl
  induction xs with
  | nil => intro _ _; rfl
  | cons op ops ih =>
    intro st hρ
    rw [Mealy.runFrom_cons, List.map_cons, qmToHeatProgram_step]
    have hnext : ((qmToHeatProgram (β := Bool) bath maxMixed).step st op).1.ρ = maxMixed := by
      simp [qmToHeatProgram_step, hρ, measOp_apply_maxMixed]
    have hrec := ih _ hnext
    simp only [qmToHeatProgram_step] at hrec
    rw [hrec, hρ, measOp_apply_maxMixed, sub_self, mul_zero]

end QubitExample

end

end Unification.Program

#print axioms Unification.Program.MeasOp.apply_idempotent
#print axioms Unification.Program.qmToHeat_step_books
#print axioms Unification.Program.qmToHeat_sum_vnHeat
#print axioms Unification.Program.qmToHeat_regCount_eq_history_tickCount
#print axioms Unification.Program.qmToHeat_le_cutRecord_heat_general
#print axioms Unification.Program.qmToHeat_le_cutRecord_heat
#print axioms Unification.Program.tightFullCutRecord_full
#print axioms Unification.Program.tightFullCutRecord_stores_outcome
#print axioms Unification.Program.zeroBitCutRecord_full
#print axioms Unification.Program.zeroBitCutRecord_heat_eq_sum
#print axioms Unification.Program.measZ_measX_proj_not_commute
#print axioms Unification.Program.measX_apply_coherentPair
#print axioms Unification.Program.qubit_measX_coherentPair_zero_heat
#print axioms Unification.Program.qubit_measZ_ket0_zero_reg
#print axioms Unification.Program.qubit_same_final_state
#print axioms Unification.Program.qubit_diff_records
#print axioms Unification.Program.qubit_diff_totalErasure
#print axioms Unification.Program.qubit_diff_reg_count
#print axioms Unification.Program.qubit_measX_ket0_reg_count
#print axioms Unification.Program.qmToHeat_not_fn_of_final_state
#print axioms Unification.Program.qmToHeat_erasureHeat_not_equation
#print axioms Unification.Program.qmToHeat_vnHeat_not_equation
#print axioms Unification.Program.qmToHeatProgram_not_equation
#print axioms Unification.Program.qmToHeatProgram_maxMixed_isEquation
