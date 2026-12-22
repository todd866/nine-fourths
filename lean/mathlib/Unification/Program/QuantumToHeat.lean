import Unification.Program.NotEquation
import Unification.RegistrationHeat.QuantumClausius

/-!
# Stage 1 (QM → heat): selective quantum measurement histories as a stateful program

Premises 0 and 33 of `docs/ONTOLOGY.md`, applied to the quantum-to-thermodynamics transition.
A measurement registers only when it distinguishes among outcomes with nonzero probability
(premise 0: dimensional collapse that identifies distinct states); repeating the same
measurement immediately on the post-outcome state learns nothing and registers zero ticks.

Accordingly, Stage 1 (`qmToHeatProgram`) is **selective**:
* its internal state `QMState ι β` carries the conditional (post-outcome) density matrix `ρ`,
  cumulative branch probability `branchProb`, accumulated outcome record, and cumulative
  selective heats (`totalSurprisalHeat`, `totalCondErasureHeat`);
* its input alphabet is `MeasOp ι β × β`, pairing a rotated projective measurement `op` with
  the realized outcome `b`;
* on input `(op, b)` from conditional state `ρ`, it computes the conditional outcome
  distribution `q = op.outcomeDist ρ` and outcome probability `p = q.prob b`, collapses to
  the Lüders post-outcome state `op.collapse ρ b` (`P_b ρ P_b / p` when `0 < p`, unchanged
  on zero-probability branches), and emits `HeatStep β` carrying `q`, `b`, `p`, single-branch
  surprisal heat `k_B T (-ln p)` (or `0` when `p = 0`), and conditional erasure heat
  `k_B T H(q)`.

A step `h : HeatStep β` **registers** (`h.registered`) when `0 < h.surprisalHeat`, which is
equivalent to `0 < h.prob ∧ h.prob < 1` (a genuinely stochastic, nonzero-probability
collapse) and, on any valid (`0 < h.prob`) step, equivalent to `0 < h.condErasureHeat`.
Cumulative registration counts form a `RegistrationCore.TickCount ℕ` (`qmTickCount`,
`qmStreamTickCount`).

**Proved.**
* **Selective collapse & idempotence** (`MeasOp.collapse_idempotent`,
  `MeasOp.outcomeDist_collapse_self`, `qmToHeat_repeat_step_zero`,
  `qmToHeat_replicate_succ_regCount`, `qmToHeat_replicate_regCount_le_one`):
  after any valid step `(op, b)` (`0 < p`), the conditional state has probability `1` for
  outcome `b`, so immediately repeating `(op, b)` emits `0` surprisal heat, `0` conditional
  erasure heat, and `0` ticks; `List.replicate (m + 1) (op, b)` registers at most once.
* **Exact selective ↔ ensemble link** (`MeasOp.ensemble_eq_sum_collapse`,
  `qmToHeat_branchProb_eq_seqDist`, `qmToHeat_validBranch_iff_seqDist_pos`,
  `qmToHeat_expected_state_eq_ensemble`, `qmToHeat_expected_surprisalHeat_eq_seqDist`,
  `qmToHeat_expected_condErasureHeat_eq_seqDist`,
  `qmToHeat_ensemble_vnHeat_le_expected_selective`,
  `qmToHeat_expected_selective_le_cutRecord_heat_general`,
  `qmToHeat_expected_selective_le_cutRecord_heat`):
  for any measurement stream `opStream : ℕ → MeasOp ι β` and matching `QuantumHistory` `H`:
  1. each branch's cumulative probability equals `(H.seqDist m).prob bs`, and the
     expectation of the conditional states over `H.seqDist m` equals the non-selective
     ensemble state `H.state m` (rotated back to the lab frame);
  2. the expectation of total selective surprisal heat equals the expectation of total
     conditional erasure heat, and both equal `k_B T H(H.seqDist m)` exactly;
  3. for any full-memory `QuantumCutRecord` `Q` matching `opStream`,
     `k_B T (S(Q.hist.state m) − S(ρ₀)) ≤ 𝔼[selective heat] = k_B T H(Q.hist.seqDist m) ≤ Q.toHistory.heat 0 m`.
     The first inequality is strict in general (e.g. non-commuting measurements or mixed
     initial states extract more outcome entropy than the ensemble von Neumann entropy gain).
* **Inhabitation** (`tightFullCutRecord`, `tightFullCutRecord_full`,
  `tightFullCutRecord_stores_outcome`): inhabits `QuantumCutRecord` on an outcome-storing
  memory `M = β` (uniform full initial memory `H = ln |β|`, update `u _ _ b := b`).
* **Non-commuting qubit witnesses** (`measZ`, `measX` on `|0⟩⟨0|`, `|+⟩⟨+|`, and `I/2`):
  * `measZ_measX_proj_not_commute`: `measZ.proj false` (`|0⟩⟨0|`) and `measX.proj false`
    (`|+⟩⟨+|`) do not commute.
  * `qubit_repeat_measX_registers_once`: on `|0⟩⟨0|`, `[(measX, false), (measX, false)]`
    is a valid branch (`prob = 1/2`), emits surprisal heats `[k_B T ln 2, 0]`, and registers
    exactly `1` tick (and `List.replicate (m + 1) (measX, false)` registers `1` tick).
  * `qubit_measZ_ket0_zero_reg`, `qubit_measX_coherentPair_zero_heat`: measuring an
    eigenstate emits `[0, 0]` heat and `0` registrations.
  * `qubit_diff_order_ZX_vs_XZ`: on `|0⟩⟨0|`, valid histories `[(measZ, false), (measX, false)]`
    and `[(measX, false), (measZ, false)]` yield distinct records, different total surprisal
    heats (`k_B T ln 2` vs `2 k_B T ln 2`), different conditional erasure heats, and different
    registration counts (`1` vs `2`).
  * `qubit_same_final_state_diff_heat`, `qmToHeat_not_fn_of_final_state`: on `|0⟩⟨0|`,
    `[(measZ, false), (measZ, false)]` and `[(measX, false), (measZ, false)]` both end in
    `|0⟩⟨0|`, yet pay `0` vs `2 k_B T ln 2` heat and `0` vs `2` ticks.
  * `qubit_alternatingZX_valid`, `qubit_alternatingZX_reg_count`: alternating non-commuting
    measurements `[(measX, false), (measZ, false), (measX, false), ...]` from `|0⟩⟨0|` form
    a valid branch (`branchProb = (1/2)^m > 0`) that registers every step (`m` ticks in `m` steps).
  * `qmToHeat_surprisalHeat_not_equation`, `qmToHeatProgram_not_equation`: starting from
    `|0⟩⟨0|`, Stage 1 equals no memoryless equation, proved directly from the `Z`/`X` order
    comparison (`(measZ, false)` emits `0` before `(measX, false)` and `k_B T ln 2` after).
  * `qmToHeatProgram_maxMixed_not_equation`: unlike the non-selective ensemble map, starting
    from `I/2` (`maxMixed`) is also not an equation because the first `(measZ, false)`
    collapses `I/2` to `|0⟩⟨0|`, so a second `(measZ, false)` emits `0` heat.

**INPUT.** `QuantumCutRecord` (Landauer's second law on each registration step, carried from
`RegistrationHeat/QuantumClausius.lean`) is the sole physical input for the Clausius lower
bound on exported heat. The selective collapse, expectation identities, tick-count,
repetition, alternating-sequence, and non-equation theorems need no physical input beyond
finite-dimensional density matrices.

**READING.** Selective measurement is dimensional collapse onto a realized block (premise 0);
repeating the same measurement learns nothing, whereas alternating non-commuting measurements
keep registering, and averaging selective trajectories recovers the ensemble state and
the sequential outcome entropy bounded by `QuantumClausius`.
-/

namespace Unification.Program

open Unification.RegistrationCore MeasurementAsErasure Landauer Matrix Finset
open scoped ComplexOrder Classical

noncomputable section

/-! ## Single-step measurement instruction, selective heat output, and state -/

/-- One quantum measurement instruction on `ℂ^ι` with outcomes in `β`: rotated projective
measurement with projectors `P_b = Uᴴ Π_b U` in the lab basis. -/
structure MeasOp (ι β : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Basis-change unitary `U` (`Uᴴ U = 1`). -/
  U : Matrix ι ι ℂ
  unitary : Uᴴ * U = 1
  /-- Block partition read by the cut in the rotated basis. -/
  blk : ι → β

/-- The selective record and heat emitted by one quantum measurement step `(op, b)`. -/
structure HeatStep (β : Type*) [Fintype β] where
  /-- Pre-collapse conditional outcome distribution `q = op.outcomeDist ρ`. -/
  outcome : ProbDist β
  /-- Realized outcome `b` read at this step. -/
  realized : β
  /-- Conditional probability `p = q.prob b` of the realized outcome. -/
  prob : ℝ
  /-- Single-trajectory surprisal heat `k_B T (-ln p)` (or `0` if `p = 0`). -/
  surprisalHeat : ℝ
  /-- Conditional erasure heat `k_B T H(q)` at the current conditional state. -/
  condErasureHeat : ℝ

/-- Internal state carried by the selective QM → heat registration program: current conditional
(post-outcome) density matrix, cumulative branch probability, accumulated outcome record
(most recent first), and cumulative selective heat totals. -/
structure QMState (ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] where
  ρ : DensityMatrix ι
  branchProb : ℝ
  record : List (β × ProbDist β)
  totalSurprisalHeat : ℝ
  totalCondErasureHeat : ℝ

section Ticks

variable {β : Type*} [Fintype β]

/-! ## Registration ticks (premise 0: time is the count of registrations) -/

/-- A selective step emitted by Stage 1 **registers** when its surprisal heat is strictly
positive (`0 < h.surprisalHeat`, i.e., a nonzero-probability outcome was not already
certain: `0 < p < 1`). -/
def HeatStep.registered (h : HeatStep β) : Prop :=
  0 < h.surprisalHeat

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

omit [Fintype β] in
/-- Rotated projective measurement operator for outcome `b` in the lab basis:
`P_b = Uᴴ · Π_b · U`. -/
def MeasOp.proj (op : MeasOp ι β) (b : β) : Matrix ι ι ℂ :=
  op.Uᴴ * blockProj op.blk b * op.U

omit [Fintype β] in
theorem MeasOp.proj_conjTranspose (op : MeasOp ι β) (b : β) :
    (op.proj b)ᴴ = op.proj b := by
  unfold MeasOp.proj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    blockProj_conjTranspose, Matrix.mul_assoc]

omit [Fintype β] in
theorem MeasOp.proj_mul_self (op : MeasOp ι β) (b : β) :
    op.proj b * op.proj b = op.proj b := by
  unfold MeasOp.proj
  calc op.Uᴴ * blockProj op.blk b * op.U * (op.Uᴴ * blockProj op.blk b * op.U)
      = op.Uᴴ * blockProj op.blk b * (op.U * op.Uᴴ) * blockProj op.blk b * op.U := by
        simp only [Matrix.mul_assoc]
    _ = op.Uᴴ * (blockProj op.blk b * blockProj op.blk b) * op.U := by
        rw [mul_eq_one_comm.mp op.unitary, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = op.Uᴴ * blockProj op.blk b * op.U := by
        rw [blockProj_mul_same]

omit [Fintype β] in
theorem MeasOp.U_mul_proj (op : MeasOp ι β) (b : β) :
    op.U * op.proj b = blockProj op.blk b * op.U := by
  unfold MeasOp.proj
  calc op.U * (op.Uᴴ * blockProj op.blk b * op.U)
      = (op.U * op.Uᴴ) * blockProj op.blk b * op.U := by simp only [Matrix.mul_assoc]
    _ = blockProj op.blk b * op.U := by rw [mul_eq_one_comm.mp op.unitary, Matrix.one_mul]

omit [Fintype β] in
theorem MeasOp.proj_mul_UAdj (op : MeasOp ι β) (b : β) :
    op.proj b * op.Uᴴ = op.Uᴴ * blockProj op.blk b := by
  unfold MeasOp.proj
  calc op.Uᴴ * blockProj op.blk b * op.U * op.Uᴴ
      = op.Uᴴ * blockProj op.blk b * (op.U * op.Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = op.Uᴴ * blockProj op.blk b := by rw [mul_eq_one_comm.mp op.unitary, Matrix.mul_one]

/-- Non-selective (ensemble) post-measurement state of one step `op` applied to `ρ` in the
lab basis: `Uᴴ · pinch_{blk}(U ρ Uᴴ) · U = ∑_b P_b ρ P_b`. -/
def MeasOp.apply (op : MeasOp ι β) (ρ : DensityMatrix ι) : DensityMatrix ι :=
  unitaryConjDensity op.unitaryAdj (pinchDensity op.blk (unitaryConjDensity op.unitary ρ))

/-- Outcome distribution of one step `op` applied to `ρ`:
`p(b) = tr(Π_b U ρ Uᴴ) = tr(P_b ρ P_b)`. -/
def MeasOp.outcomeDist (op : MeasOp ι β) (ρ : DensityMatrix ι) : ProbDist β :=
  blockDist op.blk (unitaryConjDensity op.unitary ρ)

private theorem unitaryConjDensity_mat' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ρ : DensityMatrix ι) :
    (unitaryConjDensity hU ρ).mat = unitaryConj U ρ.mat := rfl

private theorem pinch_pinch (blk : ι → β) (M : Matrix ι ι ℂ) :
    pinch blk (pinch blk M) = pinch blk M := by
  ext i j
  simp only [pinch_apply]
  split_ifs <;> rfl

/-- **THEOREM (Idempotence of non-selective ensemble measurement).** -/
theorem MeasOp.apply_idempotent (op : MeasOp ι β) (ρ : DensityMatrix ι) :
    op.apply (op.apply ρ) = op.apply ρ := by
  apply densityMatrix_ext
  have hinv := (unitaryConj_invertible (mul_eq_one_comm.mp op.unitary) op.unitary
    (pinch op.blk (unitaryConj op.U ρ.mat))).2
  simp only [MeasOp.apply, unitaryConjDensity_mat', pinchDensity_mat, hinv, pinch_pinch]

/-- Complex trace identity `tr(P_b ρ P_bᴴ) = (op.outcomeDist ρ).prob b`. -/
theorem MeasOp.trace_proj_mul (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β) :
    (op.proj b * ρ.mat * (op.proj b)ᴴ).trace = (((op.outcomeDist ρ).prob b : ℝ) : ℂ) := by
  rw [op.proj_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, op.proj_mul_self]
  unfold MeasOp.proj MeasOp.outcomeDist
  rw [blockDist_prob_ofReal, unitaryConjDensity_mat', unitaryConj]
  calc (op.Uᴴ * blockProj op.blk b * op.U * ρ.mat).trace
      = (op.Uᴴ * (blockProj op.blk b * (op.U * ρ.mat))).trace := by simp only [Matrix.mul_assoc]
    _ = (blockProj op.blk b * (op.U * ρ.mat) * op.Uᴴ).trace := by rw [Matrix.trace_mul_comm]
    _ = (blockProj op.blk b * (op.U * ρ.mat * op.Uᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- Selective (Lüders) post-outcome density matrix when outcome `b` has strictly positive
probability: `P_b ρ P_bᴴ / tr(P_b ρ P_bᴴ)`. -/
def MeasOp.collapsePos (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β)
    (hpos : 0 < (op.outcomeDist ρ).prob b) : DensityMatrix ι where
  mat := (((op.outcomeDist ρ).prob b)⁻¹ : ℝ) • (op.proj b * ρ.mat * (op.proj b)ᴴ)
  posSemidef := (ρ.posSemidef.mul_mul_conjTranspose_same (op.proj b)).smul (by
    exact_mod_cast (inv_nonneg.2 hpos.le))
  trace_eq_one := by
    rw [Matrix.trace_smul, op.trace_proj_mul, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

/-- Selective (Lüders) post-outcome state of measurement `op` on `ρ` given realized outcome
`b`: returns `op.collapsePos ρ b hpos` when `0 < (op.outcomeDist ρ).prob b`, and leaves `ρ`
unchanged on zero-probability (impossible) outcomes. -/
def MeasOp.collapse (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β) : DensityMatrix ι :=
  if h : 0 < (op.outcomeDist ρ).prob b then op.collapsePos ρ b h else ρ

theorem MeasOp.collapse_mat_of_pos (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β)
    (hpos : 0 < (op.outcomeDist ρ).prob b) :
    (op.collapse ρ b).mat =
      (((op.outcomeDist ρ).prob b)⁻¹ : ℝ) • (op.proj b * ρ.mat * (op.proj b)ᴴ) := by
  simp [MeasOp.collapse, hpos, MeasOp.collapsePos]

theorem MeasOp.proj_mul_eq_zero_of_prob_eq_zero (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β)
    (h0 : (op.outcomeDist ρ).prob b = 0) :
    op.proj b * ρ.mat * (op.proj b)ᴴ = 0 :=
  ((ρ.posSemidef.mul_mul_conjTranspose_same (op.proj b)).trace_eq_zero_iff).1
    (by rw [op.trace_proj_mul, h0]; simp)

/-- One-step selective-to-ensemble identity: averaging the selective post-outcome states
`op.collapse ρ b` weighted by `(op.outcomeDist ρ).prob b` recovers the non-selective
ensemble state `op.apply ρ`. -/
theorem MeasOp.ensemble_eq_sum_collapse (op : MeasOp ι β) (ρ : DensityMatrix ι) :
    ∑ b : β, (((op.outcomeDist ρ).prob b : ℝ) : ℂ) • (op.collapse ρ b).mat =
      (op.apply ρ).mat := by
  have hterm : ∀ b : β,
      (((op.outcomeDist ρ).prob b : ℝ) : ℂ) • (op.collapse ρ b).mat =
        op.proj b * ρ.mat * (op.proj b)ᴴ := by
    intro b
    rcases ((op.outcomeDist ρ).nonneg b).eq_or_lt with h0 | hpos
    · rw [← h0, Complex.ofReal_zero, zero_smul]
      exact (op.proj_mul_eq_zero_of_prob_eq_zero ρ b h0.symm).symm
    · rw [op.collapse_mat_of_pos ρ b hpos, ← Complex.coe_smul, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  simp_rw [hterm]
  simp only [MeasOp.apply, unitaryConjDensity_mat', pinchDensity_mat, pinch, unitaryConj]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [op.proj_conjTranspose]
  unfold MeasOp.proj
  simp only [Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose]

omit [Fintype β] in
private theorem MeasOp.proj_sandwich (op : MeasOp ι β) (b : β) (M : Matrix ι ι ℂ) :
    op.proj b * (op.proj b * M * op.proj b) * op.proj b = op.proj b * M * op.proj b := by
  calc op.proj b * (op.proj b * M * op.proj b) * op.proj b
      = (op.proj b * op.proj b) * M * (op.proj b * op.proj b) := by simp only [Matrix.mul_assoc]
    _ = op.proj b * M * op.proj b := by rw [op.proj_mul_self]

/-- **THEOREM (Post-collapse certainty).** After collapsing `ρ` onto a nonzero-probability
outcome `b`, immediately repeating `op` yields outcome `b` with probability `1`. -/
theorem MeasOp.outcomeProb_collapse_self (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β)
    (hpos : 0 < (op.outcomeDist ρ).prob b) :
    (op.outcomeDist (op.collapse ρ b)).prob b = 1 := by
  have htr : (((op.outcomeDist (op.collapse ρ b)).prob b : ℝ) : ℂ) = 1 := by
    have htr' := op.trace_proj_mul ρ b
    rw [op.proj_conjTranspose] at htr'
    rw [← op.trace_proj_mul, op.collapse_mat_of_pos ρ b hpos, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, op.proj_conjTranspose, op.proj_sandwich, htr', Complex.real_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  exact Complex.ofReal_injective htr

private theorem probDist_eq_pointMass_of_prob_eq_one {p : ProbDist β} {b : β}
    (hb : p.prob b = 1) : p = ProbDist.pointMass b := by
  ext x
  by_cases hxb : x = b
  · subst hxb; simp [ProbDist.pointMass, hb]
  · simp only [ProbDist.pointMass, hxb, ↓reduceIte]
    have hsum := p.sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hb] at hsum
    have hrest : ∑ y ∈ Finset.univ.erase b, p.prob y = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => p.nonneg y)).1 hrest x
      (Finset.mem_erase.2 ⟨hxb, Finset.mem_univ x⟩)

/-- **THEOREM (Post-collapse outcome distribution is a point mass).** After collapsing `ρ`
onto a nonzero-probability outcome `b`, immediately repeating `op` has deterministic outcome
distribution `ProbDist.pointMass b`. -/
theorem MeasOp.outcomeDist_collapse_self (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β)
    (hpos : 0 < (op.outcomeDist ρ).prob b) :
    op.outcomeDist (op.collapse ρ b) = ProbDist.pointMass b :=
  probDist_eq_pointMass_of_prob_eq_one (op.outcomeProb_collapse_self ρ b hpos)

/-- **THEOREM (Idempotence of selective projective collapse).** Repeating `(op, b)`
immediately after `(op, b)` leaves the conditional post-outcome state unchanged. -/
theorem MeasOp.collapse_idempotent (op : MeasOp ι β) (ρ : DensityMatrix ι) (b : β) :
    op.collapse (op.collapse ρ b) b = op.collapse ρ b := by
  by_cases hpos : 0 < (op.outcomeDist ρ).prob b
  · have h1 : (op.outcomeDist (op.collapse ρ b)).prob b = 1 :=
      op.outcomeProb_collapse_self ρ b hpos
    have hpos1 : 0 < (op.outcomeDist (op.collapse ρ b)).prob b := by rw [h1]; norm_num
    apply densityMatrix_ext
    rw [op.collapse_mat_of_pos (op.collapse ρ b) b hpos1, h1, inv_one, one_smul,
      op.collapse_mat_of_pos ρ b hpos, Matrix.mul_smul, Matrix.smul_mul,
      op.proj_conjTranspose, op.proj_sandwich]
  · simp [MeasOp.collapse, hpos]

/-! ## Stage 1 selective program (`qmToHeatProgram`) -/

/-- **Stage 1 program (QM → heat, selective).** Given a thermal bath and an initial quantum
state `ρ₀`, processes a finite sequence of `(measurement, outcome)` pairs `List (MeasOp ι β × β)`,
updating the conditional (post-outcome) density matrix by Lüders collapse and emitting each
step's conditional outcome distribution, realized outcome, probability, single-branch
surprisal heat, and conditional erasure heat. -/
def qmToHeatProgram (bath : ThermalBath) (ρ₀ : DensityMatrix ι) :
    Mealy (QMState ι β) (MeasOp ι β × β) (HeatStep β) where
  init := ⟨ρ₀, 1, [], 0, 0⟩
  step st inp :=
    let op := inp.1
    let b := inp.2
    let q := op.outcomeDist st.ρ
    let p := q.prob b
    let ρ' := op.collapse st.ρ b
    let sQ := if 0 < p then bath.kT * (-Real.log p) else 0
    let eQ := bath.kT * shannonEntropy q
    (⟨ρ', st.branchProb * p, (b, q) :: st.record,
        st.totalSurprisalHeat + sQ, st.totalCondErasureHeat + eQ⟩,
      ⟨q, b, p, sQ, eQ⟩)

@[simp] theorem qmToHeatProgram_init (bath : ThermalBath) (ρ₀ : DensityMatrix ι) :
    (qmToHeatProgram (β := β) bath ρ₀).init = ⟨ρ₀, 1, [], 0, 0⟩ := rfl

@[simp] theorem qmToHeatProgram_step (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (st : QMState ι β) (op : MeasOp ι β) (b : β) :
    (qmToHeatProgram bath ρ₀).step st (op, b) =
      (⟨op.collapse st.ρ b,
          st.branchProb * (op.outcomeDist st.ρ).prob b,
          (b, op.outcomeDist st.ρ) :: st.record,
          st.totalSurprisalHeat +
            (if 0 < (op.outcomeDist st.ρ).prob b then
              bath.kT * (-Real.log ((op.outcomeDist st.ρ).prob b)) else 0),
          st.totalCondErasureHeat + bath.kT * shannonEntropy (op.outcomeDist st.ρ)⟩,
        ⟨op.outcomeDist st.ρ, b, (op.outcomeDist st.ρ).prob b,
          if 0 < (op.outcomeDist st.ρ).prob b then
            bath.kT * (-Real.log ((op.outcomeDist st.ρ).prob b)) else 0,
          bath.kT * shannonEntropy (op.outcomeDist st.ρ)⟩) := rfl

/-- Bath-independent cumulative branch probability of a selective measurement-outcome list
starting from conditional state `ρ`. -/
def branchProbFrom (ρ : DensityMatrix ι) : List (MeasOp ι β × β) → ℝ
  | [] => 1
  | (op, b) :: rest => (op.outcomeDist ρ).prob b * branchProbFrom (op.collapse ρ b) rest

/-- A selective measurement-outcome history `xs` is a **valid branch** from `ρ₀` when its
realized outcome sequence has strictly positive Born probability (`0 < branchProbFrom ρ₀ xs`),
equivalently every step's realized outcome has strictly positive conditional probability. -/
def ValidBranch (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β × β)) : Prop :=
  0 < branchProbFrom ρ₀ xs

private theorem qmToHeat_runFrom_branchProb (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (st : QMState ι β) (xs : List (MeasOp ι β × β)) :
    ((qmToHeatProgram bath ρ₀).runFrom st xs).1.branchProb =
      st.branchProb * branchProbFrom st.ρ xs := by
  induction xs generalizing st with
  | nil => simp [Mealy.runFrom, branchProbFrom]
  | cons inp rest ih =>
    rcases inp with ⟨op, b⟩
    simp only [Mealy.runFrom_cons, qmToHeatProgram_step, branchProbFrom]
    rw [ih]
    ring

theorem qmToHeat_stateAfter_branchProb (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β × β)) :
    ((qmToHeatProgram bath ρ₀).stateAfter xs).branchProb = branchProbFrom ρ₀ xs := by
  unfold Mealy.stateAfter
  simpa using qmToHeat_runFrom_branchProb bath ρ₀ (qmToHeatProgram bath ρ₀).init xs

theorem validBranch_iff_stateAfter_pos (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β × β)) :
    ValidBranch ρ₀ xs ↔ 0 < ((qmToHeatProgram bath ρ₀).stateAfter xs).branchProb := by
  rw [ValidBranch, qmToHeat_stateAfter_branchProb]

/-- Prefix of length `m` of an infinite stream `stream : ℕ → α`. -/
def streamPrefix {α : Type*} (stream : ℕ → α) (m : ℕ) : List α :=
  List.ofFn (fun i : Fin m => stream i.val)

@[simp] theorem streamPrefix_zero {α : Type*} (stream : ℕ → α) :
    streamPrefix stream 0 = [] := rfl

@[simp] theorem streamPrefix_length {α : Type*} (stream : ℕ → α) (m : ℕ) :
    (streamPrefix stream m).length = m := by
  simp [streamPrefix]

theorem streamPrefix_succ {α : Type*} (stream : ℕ → α) (m : ℕ) :
    streamPrefix stream (m + 1) = streamPrefix stream m ++ [stream m] := by
  apply List.ext_getElem
  · simp [streamPrefix]
  · intro i h1 h2
    simp only [streamPrefix, List.getElem_ofFn]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simpa [streamPrefix] using hi)]
      simp
    · have him : i = m := by
        simp only [streamPrefix, List.length_ofFn] at h1
        omega
      subst him
      rw [List.getElem_append_right (by simp)]
      simp

theorem streamPrefix_take {α : Type*} (stream : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    (streamPrefix stream b).take a = streamPrefix stream a := by
  apply List.ext_getElem
  · simp [streamPrefix, hab]
  · intro i h1 h2
    simp [streamPrefix]

/-- The cumulative registration tick count along prefixes of a finite selective history `xs`
as a `RegistrationCore.TickCount ℕ`. -/
def qmTickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι) (xs : List (MeasOp ι β × β)) :
    TickCount ℕ where
  count t := (registrationCount ((qmToHeatProgram bath ρ₀).run (xs.take t)) : ℝ)
  mono := fun a b hab => by
    simp only [Mealy.run_take]
    exact Nat.cast_le.mpr (registrationCount_take_mono ((qmToHeatProgram bath ρ₀).run xs) hab)

@[simp] theorem qmTickCount_length (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β × β)) :
    (qmTickCount bath ρ₀ xs).count xs.length =
      (registrationCount ((qmToHeatProgram bath ρ₀).run xs) : ℝ) := by
  simp [qmTickCount]

/-- The cumulative registration tick count along prefixes of an infinite selective stream
as a `RegistrationCore.TickCount ℕ`. -/
def qmStreamTickCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (stream : ℕ → MeasOp ι β × β) : TickCount ℕ where
  count t := (registrationCount ((qmToHeatProgram bath ρ₀).run (streamPrefix stream t)) : ℝ)
  mono := fun a b hab => by
    dsimp only
    rw [← streamPrefix_take stream hab, Mealy.run_take]
    have htake : ((qmToHeatProgram bath ρ₀).run (streamPrefix stream b)).take b =
        (qmToHeatProgram bath ρ₀).run (streamPrefix stream b) :=
      List.take_of_length_le (by simp)
    exact Nat.cast_le.mpr
      ((registrationCount_take_mono ((qmToHeatProgram bath ρ₀).run (streamPrefix stream b)) hab).trans_eq
        (congrArg registrationCount htake))

private theorem prob_le_one (q : ProbDist β) (b : β) : q.prob b ≤ 1 := by
  have hsum := q.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hsum
  have hrest : 0 ≤ ∑ y ∈ Finset.univ.erase b, q.prob y :=
    Finset.sum_nonneg fun y _ => q.nonneg y
  linarith

/-- **THEOREM (Per-step selective heat nonnegativity).** At every step, both
`surprisalHeat` and `condErasureHeat` are nonnegative. -/
theorem qmToHeat_step_books (bath : ThermalBath) (st : QMState ι β)
    (op : MeasOp ι β) (b : β) :
    let out := ((qmToHeatProgram bath st.ρ).step st (op, b)).2
    0 ≤ out.surprisalHeat ∧ 0 ≤ out.condErasureHeat := by
  dsimp only [qmToHeatProgram_step]
  constructor
  · split_ifs with hpos
    · have hle : (op.outcomeDist st.ρ).prob b ≤ 1 := prob_le_one _ _
      have hlog : Real.log ((op.outcomeDist st.ρ).prob b) ≤ 0 := Real.log_nonpos hpos.le hle
      exact mul_nonneg bath.kT_pos.le (neg_nonneg.mpr hlog)
    · exact le_rfl
  · exact mul_nonneg bath.kT_pos.le (shannonEntropy_nonneg _)

/-- **THEOREM (Selective registration criterion).** A selective step registers iff its
realized outcome has probability strictly between `0` and `1` (`0 < p < 1`). -/
theorem qmToHeat_step_registered_iff (bath : ThermalBath) (st : QMState ι β)
    (op : MeasOp ι β) (b : β) :
    ((qmToHeatProgram bath st.ρ).step st (op, b)).2.registered ↔
      0 < (op.outcomeDist st.ρ).prob b ∧ (op.outcomeDist st.ρ).prob b < 1 := by
  dsimp only [HeatStep.registered, qmToHeatProgram_step]
  split_ifs with hpos
  · rw [mul_pos_iff_of_pos_left bath.kT_pos, neg_pos, Real.log_neg_iff hpos]
    exact ⟨fun hlt => ⟨hpos, hlt⟩, fun h => h.2⟩
  · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h.1 hpos⟩

/-- On any valid step (`0 < p`), selective registration (`0 < surprisalHeat`) is equivalent
to positive conditional erasure heat (`0 < condErasureHeat`). -/
theorem qmToHeat_step_registered_iff_condErasure (bath : ThermalBath) (st : QMState ι β)
    (op : MeasOp ι β) (b : β) (hpos : 0 < (op.outcomeDist st.ρ).prob b) :
    ((qmToHeatProgram bath st.ρ).step st (op, b)).2.registered ↔
      0 < ((qmToHeatProgram bath st.ρ).step st (op, b)).2.condErasureHeat := by
  rw [qmToHeat_step_registered_iff]
  dsimp only [qmToHeatProgram_step]
  rw [mul_pos_iff_of_pos_left bath.kT_pos]
  constructor
  · rintro ⟨_, hlt⟩
    unfold shannonEntropy
    have hterm : 0 < Real.negMulLog ((op.outcomeDist st.ρ).prob b) := by
      unfold Real.negMulLog
      have hlog : Real.log ((op.outcomeDist st.ρ).prob b) < 0 := Real.log_neg hpos hlt
      nlinarith
    have hnonneg : ∀ x ∈ (Finset.univ : Finset β),
        0 ≤ Real.negMulLog ((op.outcomeDist st.ρ).prob x) := fun x _ => by
      unfold Real.negMulLog
      rcases ((op.outcomeDist st.ρ).nonneg x).eq_or_lt with h0 | hx
      · rw [← h0]; simp
      · have hle := prob_le_one (op.outcomeDist st.ρ) x
        have hlog := Real.log_nonpos hx.le hle
        nlinarith
    calc (0 : ℝ) < Real.negMulLog ((op.outcomeDist st.ρ).prob b) := hterm
      _ ≤ ∑ x ∈ Finset.univ, Real.negMulLog ((op.outcomeDist st.ρ).prob x) :=
        Finset.single_le_sum hnonneg (Finset.mem_univ b)
  · intro hH
    refine ⟨hpos, ?_⟩
    by_contra hnot
    have hge : 1 ≤ (op.outcomeDist st.ρ).prob b := not_lt.mp hnot
    have h1 : (op.outcomeDist st.ρ).prob b = 1 := le_antisymm (prob_le_one _ _) hge
    have hpm : op.outcomeDist st.ρ = ProbDist.pointMass b := probDist_eq_pointMass_of_prob_eq_one h1
    rw [hpm, shannonEntropy_pointMass] at hH
    exact lt_irrefl 0 hH

/-- Cumulative heat totals equal the sums of emitted step heats. -/
theorem qmToHeat_runFrom_totals (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (st : QMState ι β) (xs : List (MeasOp ι β × β)) :
    let r := (qmToHeatProgram bath ρ₀).runFrom st xs
    r.1.totalSurprisalHeat = st.totalSurprisalHeat + (r.2.map HeatStep.surprisalHeat).sum ∧
      r.1.totalCondErasureHeat = st.totalCondErasureHeat + (r.2.map HeatStep.condErasureHeat).sum := by
  induction xs generalizing st with
  | nil => simp [Mealy.runFrom]
  | cons inp rest ih =>
    rcases inp with ⟨op, b⟩
    simp only [Mealy.runFrom_cons]
    obtain ⟨h1, h2⟩ := ih ((qmToHeatProgram bath ρ₀).step st (op, b)).1
    simp only [List.map_cons, List.sum_cons, qmToHeatProgram_step] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩

theorem qmToHeat_totalSurprisalHeat_eq_sum (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β × β)) :
    ((qmToHeatProgram bath ρ₀).stateAfter xs).totalSurprisalHeat =
      (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.surprisalHeat).sum := by
  have h := (qmToHeat_runFrom_totals bath ρ₀ (qmToHeatProgram bath ρ₀).init xs).1
  simpa [Mealy.stateAfter, Mealy.run, qmToHeatProgram_init] using h

theorem qmToHeat_totalCondErasureHeat_eq_sum (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (xs : List (MeasOp ι β × β)) :
    ((qmToHeatProgram bath ρ₀).stateAfter xs).totalCondErasureHeat =
      (((qmToHeatProgram bath ρ₀).run xs).map HeatStep.condErasureHeat).sum := by
  have h := (qmToHeat_runFrom_totals bath ρ₀ (qmToHeatProgram bath ρ₀).init xs).2
  simpa [Mealy.stateAfter, Mealy.run, qmToHeatProgram_init] using h

/-! ## Repeating the same measurement registers at most once -/

/-- **THEOREM (Immediate repetition registers nothing).** After a step `(op, b)` on any state
`st` with `0 < (op.outcomeDist st.ρ).prob b`, an immediate second `(op, b)` emits `0`
surprisal heat, `0` conditional erasure heat, and does not register (`tick = 0`). -/
theorem qmToHeat_repeat_step_zero (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (st : QMState ι β) (op : MeasOp ι β) (b : β)
    (hpos : 0 < (op.outcomeDist st.ρ).prob b) :
    let st₁ := ((qmToHeatProgram bath ρ₀).step st (op, b)).1
    let out₂ := ((qmToHeatProgram bath ρ₀).step st₁ (op, b)).2
    out₂.surprisalHeat = 0 ∧ out₂.condErasureHeat = 0 ∧ ¬ out₂.registered := by
  dsimp only [qmToHeatProgram_step]
  have hdist : op.outcomeDist (op.collapse st.ρ b) = ProbDist.pointMass b :=
    op.outcomeDist_collapse_self st.ρ b hpos
  have hprob : (op.outcomeDist (op.collapse st.ρ b)).prob b = 1 :=
    op.outcomeProb_collapse_self st.ρ b hpos
  refine ⟨?_, ?_, ?_⟩
  · simp [hprob]
  · rw [hdist, shannonEntropy_pointMass, mul_zero]
  · simp [HeatStep.registered, hprob]

private theorem qmToHeat_replicate_after_first (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (op : MeasOp ι β) (b : β) (m : ℕ) :
    ∀ (st : QMState ι β),
      ((op.outcomeDist st.ρ).prob b = 1 ∨ (op.outcomeDist st.ρ).prob b = 0) →
      registrationCount ((qmToHeatProgram bath ρ₀).runFrom st (List.replicate m (op, b))).2 = 0 := by
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro st h01
    rw [List.replicate_succ, Mealy.runFrom_cons, registrationCount_cons]
    have hnot : ¬ ((qmToHeatProgram bath ρ₀).step st (op, b)).2.registered := by
      rcases h01 with h1 | h0
      · simp [HeatStep.registered, qmToHeatProgram_step, h1]
      · simp [HeatStep.registered, qmToHeatProgram_step, h0]
    have hnext : ((op.outcomeDist ((qmToHeatProgram bath ρ₀).step st (op, b)).1.ρ).prob b = 1 ∨
        (op.outcomeDist ((qmToHeatProgram bath ρ₀).step st (op, b)).1.ρ).prob b = 0) := by
      simp only [qmToHeatProgram_step]
      rcases h01 with h1 | h0
      · left; exact op.outcomeProb_collapse_self st.ρ b (by rw [h1]; norm_num)
      · right; simp [MeasOp.collapse, h0]
    rw [HeatStep.tick_of_not_registered hnot, Nat.zero_add]
    exact ih _ hnext

/-- **THEOREM (Repeating `(op, b)` `m + 1` times registers the same as once).** For every
initial state `ρ₀`, measurement `op`, outcome `b`, and `m : ℕ`, repeating `(op, b)`
`m + 1` times produces the exact same registration count as `[(op, b)]`. -/
theorem qmToHeat_replicate_succ_regCount (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (op : MeasOp ι β) (b : β) (m : ℕ) :
    registrationCount ((qmToHeatProgram bath ρ₀).run (List.replicate (m + 1) (op, b))) =
      registrationCount ((qmToHeatProgram bath ρ₀).run [(op, b)]) := by
  rw [Mealy.run, List.replicate_succ, Mealy.runFrom_cons, registrationCount_cons]
  have hst : ((op.outcomeDist ((qmToHeatProgram bath ρ₀).step
      (qmToHeatProgram bath ρ₀).init (op, b)).1.ρ).prob b = 1 ∨
      (op.outcomeDist ((qmToHeatProgram bath ρ₀).step
      (qmToHeatProgram bath ρ₀).init (op, b)).1.ρ).prob b = 0) := by
    simp only [qmToHeatProgram_init, qmToHeatProgram_step]
    rcases ((op.outcomeDist ρ₀).nonneg b).eq_or_lt with h0 | hpos
    · right; simp [MeasOp.collapse, h0.symm]
    · left; exact op.outcomeProb_collapse_self ρ₀ b hpos
  rw [qmToHeat_replicate_after_first bath ρ₀ op b m _ hst, Nat.add_zero]
  simp [Mealy.run]

/-- **THEOREM (Repeating any single `(op, b)` registers at most once).** -/
theorem qmToHeat_replicate_regCount_le_one (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    (op : MeasOp ι β) (b : β) (m : ℕ) :
    registrationCount ((qmToHeatProgram bath ρ₀).run (List.replicate m (op, b))) ≤ 1 := by
  cases m with
  | zero => simp [Mealy.run]
  | succ m =>
    rw [qmToHeat_replicate_succ_regCount]
    simp [Mealy.run, HeatStep.tick_le_one]

/-! ## Bridge to `QuantumHistory` and `QuantumCutRecord` (selective ↔ ensemble expectation) -/

/-- Preceding measurement basis unitary at step `k` along an infinite measurement stream
(`1` at `k = 0`, `(opStream j).U` at `k = j + 1`). -/
def prevUStream (opStream : ℕ → MeasOp ι β) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | k + 1 => (opStream k).U

omit [Fintype β] [DecidableEq β] in
theorem prevUStream_unitary (opStream : ℕ → MeasOp ι β) (k : ℕ) :
    (prevUStream opStream k)ᴴ * prevUStream opStream k = 1 := by
  cases k with
  | zero => simp [prevUStream]
  | succ k => exact (opStream k).unitary

private theorem unitary_mul_conjTranspose {U V : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U * Vᴴ)ᴴ * (U * Vᴴ) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U Vᴴ, hU, Matrix.one_mul]
  exact mul_eq_one_comm.mp hV

/-- A rotating-frame `QuantumHistory` matches an infinite lab-frame measurement stream
`opStream : ℕ → MeasOp ι β` from initial state `ρ₀`. -/
def MatchesStream (H : QuantumHistory ι β) (ρ₀ : DensityMatrix ι)
    (opStream : ℕ → MeasOp ι β) : Prop :=
  H.ρ₀ = ρ₀ ∧
    ∀ k : ℕ, H.U k = (opStream k).U * (prevUStream opStream k)ᴴ ∧ H.blk k = (opStream k).blk

/-- Build the rotating-frame `QuantumHistory` of an infinite lab-frame measurement stream. -/
def MeasOp.streamToQuantumHistory (ρ₀ : DensityMatrix ι) (opStream : ℕ → MeasOp ι β) :
    QuantumHistory ι β where
  ρ₀ := ρ₀
  U k := (opStream k).U * (prevUStream opStream k)ᴴ
  unitary k := unitary_mul_conjTranspose (opStream k).unitary (prevUStream_unitary opStream k)
  blk k := (opStream k).blk

omit [Fintype β] [DecidableEq β] in
theorem MeasOp.streamToQuantumHistory_matches (ρ₀ : DensityMatrix ι)
    (opStream : ℕ → MeasOp ι β) :
    MatchesStream (MeasOp.streamToQuantumHistory ρ₀ opStream) ρ₀ opStream :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Finite selective history pairing the first `m` measurements of `opStream` with an outcome
tuple `bs : Fin m → β`. -/
def streamHistory (opStream : ℕ → MeasOp ι β) (m : ℕ) (bs : Fin m → β) :
    List (MeasOp ι β × β) :=
  List.ofFn fun i : Fin m => (opStream i.val, bs i)

omit [Fintype β] [DecidableEq β] in
@[simp] theorem streamHistory_zero (opStream : ℕ → MeasOp ι β) (bs : Fin 0 → β) :
    streamHistory opStream 0 bs = [] := rfl

omit [Fintype β] [DecidableEq β] in
theorem streamHistory_succ (opStream : ℕ → MeasOp ι β) (m : ℕ) (bs : Fin (m + 1) → β) :
    streamHistory opStream (m + 1) bs =
      streamHistory opStream m (Fin.init bs) ++ [(opStream m, bs (Fin.last m))] := by
  apply List.ext_getElem
  · simp [streamHistory]
  · intro i h1 h2
    simp only [streamHistory, List.getElem_ofFn]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simpa [streamHistory] using hi)]
      simp [Fin.init]
    · have him : i = m := by
        simp only [streamHistory, List.length_ofFn] at h1
        omega
      subst him
      rw [List.getElem_append_right (by simp)]
      simp [Fin.last]

omit [Fintype β] [DecidableEq β] in
theorem streamPrefix_eq_streamHistory (stream : ℕ → MeasOp ι β × β) (m : ℕ) :
    streamPrefix stream m =
      streamHistory (fun k => (stream k).1) m (fun i => (stream i.val).2) := by
  apply List.ext_getElem
  · simp [streamPrefix, streamHistory]
  · intro i h1 h2
    simp [streamPrefix, streamHistory]

private theorem step_branch_conj_alg {U V P K R M : Matrix ι ι ℂ} {s : ℂ}
    (hV : Vᴴ * V = 1) (hP : Pᴴ = P) (hM : s • (V * M * Vᴴ) = K * R * Kᴴ) :
    (P * (U * Vᴴ) * K) * R * (P * (U * Vᴴ) * K)ᴴ = s • (P * U * M * Uᴴ * P) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hP]
  calc P * (U * Vᴴ) * K * R * (Kᴴ * (V * Uᴴ * P))
      = P * U * Vᴴ * (K * R * Kᴴ) * V * Uᴴ * P := by simp only [Matrix.mul_assoc]
    _ = P * U * Vᴴ * (s • (V * M * Vᴴ)) * V * Uᴴ * P := by rw [← hM]
    _ = s • (P * U * (Vᴴ * V) * M * (Vᴴ * V) * Uᴴ * P) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = s • (P * U * M * Uᴴ * P) := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc, Matrix.one_mul]

omit [Fintype β] in
private theorem rotated_proj_sandwich (op : MeasOp ι β) (x : β) (M : Matrix ι ι ℂ) :
    op.U * (op.proj x * M * (op.proj x)ᴴ) * op.Uᴴ =
      blockProj op.blk x * op.U * M * op.Uᴴ * blockProj op.blk x := by
  rw [op.proj_conjTranspose]
  calc op.U * (op.proj x * M * op.proj x) * op.Uᴴ
      = (op.U * op.proj x) * M * (op.proj x * op.Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = (blockProj op.blk x * op.U) * M * (op.Uᴴ * blockProj op.blk x) := by
        rw [op.U_mul_proj, op.proj_mul_UAdj]
    _ = blockProj op.blk x * op.U * M * op.Uᴴ * blockProj op.blk x := by
        simp only [Matrix.mul_assoc]

private theorem qmToHeat_stream_invariants (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) :
    ∀ (m : ℕ) (bs : Fin m → β),
      let st := (qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)
      st.branchProb = (H.seqDist m).prob bs ∧
      ((st.branchProb : ℝ) : ℂ) • unitaryConj (prevUStream opStream m) st.ρ.mat =
        H.seqOp m bs * ρ₀.mat * (H.seqOp m bs)ᴴ ∧
      (0 < (H.seqDist m).prob bs →
        st.totalSurprisalHeat = bath.kT * (-Real.log ((H.seqDist m).prob bs))) := by
  intro m
  induction m with
  | zero =>
    intro bs
    dsimp only
    have hprob0 : (H.seqDist 0).prob bs = 1 := by
      simp [QuantumHistory.seqDist, krausDist, QuantumHistory.seqKraus, QuantumHistory.seqOp,
        hmatch.1, ρ₀.trace_eq_one]
    refine ⟨?_, ?_, ?_⟩
    · simp [hprob0]
    · simp [prevUStream, unitaryConj, QuantumHistory.seqOp]
    · intro _
      simp [hprob0]
  | succ m ih =>
    intro bs
    dsimp only
    let c : Fin m → β := Fin.init bs
    let x : β := bs (Fin.last m)
    let op : MeasOp ι β := opStream m
    obtain ⟨hbpPrev, hmatPrev, hheatPrev⟩ := ih c
    have hstep_eq : (qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream (m + 1) bs) =
        ((qmToHeatProgram bath ρ₀).step
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)) (op, x)).1 := by
      rw [streamHistory_succ, Mealy.stateAfter_append]
      rfl
    rw [hstep_eq]
    have hseq : H.seqOp (m + 1) bs =
        blockProj op.blk x * (op.U * (prevUStream opStream m)ᴴ) * H.seqOp m c := by
      simp only [QuantumHistory.seqOp, (hmatch.2 m).1, (hmatch.2 m).2, x, c, op]
    have hMnext : H.seqOp (m + 1) bs * ρ₀.mat * (H.seqOp (m + 1) bs)ᴴ =
        (((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).branchProb : ℂ) •
          (blockProj op.blk x * op.U *
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ.mat *
            op.Uᴴ * blockProj op.blk x) := by
      rw [hseq]
      exact step_branch_conj_alg (prevUStream_unitary opStream m)
        (blockProj_conjTranspose op.blk x) hmatPrev
    have htr_step : (blockProj op.blk x * op.U *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ.mat *
        op.Uᴴ * blockProj op.blk x).trace =
        (((op.outcomeDist
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x : ℝ) : ℂ) := by
      rw [← rotated_proj_sandwich op x, ← op.trace_proj_mul]
      calc (op.U * (op.proj x *
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ.mat *
            (op.proj x)ᴴ) * op.Uᴴ).trace
          = (op.Uᴴ * (op.U * (op.proj x *
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ.mat *
            (op.proj x)ᴴ))).trace := Matrix.trace_mul_comm _ _
        _ = (op.proj x *
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ.mat *
            (op.proj x)ᴴ).trace := by rw [← Matrix.mul_assoc, op.unitary, Matrix.one_mul]
    have hprob_next : ((qmToHeatProgram bath ρ₀).step
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)) (op, x)).1.branchProb =
        (H.seqDist (m + 1)).prob bs := by
      have hdist : (H.seqDist (m + 1)).prob bs =
          ((H.seqOp (m + 1) bs * ρ₀.mat * (H.seqOp (m + 1) bs)ᴴ).trace).re := by
        simp [QuantumHistory.seqDist, krausDist, QuantumHistory.seqKraus, hmatch.1]
      rw [hdist, hMnext, Matrix.trace_smul, htr_step, smul_eq_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re, qmToHeatProgram_step]
    refine ⟨hprob_next, ?_, ?_⟩
    · rw [qmToHeatProgram_step, hMnext]
      change (((((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).branchProb *
        (op.outcomeDist ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x : ℝ) : ℂ) •
        unitaryConj op.U (op.collapse ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ x).mat) = _
      rcases ((op.outcomeDist ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).nonneg x).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, Complex.ofReal_zero, zero_smul]
        have hzero := op.proj_mul_eq_zero_of_prob_eq_zero
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ x h0.symm
        rw [← rotated_proj_sandwich op x, hzero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      · rw [op.collapse_mat_of_pos _ x hpos, unitaryConj, Matrix.mul_smul, Matrix.smul_mul,
          ← Complex.coe_smul, smul_smul, Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, mul_one, rotated_proj_sandwich op x]
    · intro hpos_next
      rw [← hprob_next, qmToHeatProgram_step] at hpos_next ⊢
      have hnonneg_prev : 0 ≤ ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).branchProb := by
        rw [hbpPrev]; exact (H.seqDist m).nonneg c
      have hnonneg_step : 0 ≤ (op.outcomeDist
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x :=
        (op.outcomeDist _).nonneg x
      have hpos_prev : 0 < ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).branchProb := by
        rcases hnonneg_prev.eq_or_lt with h0 | hp
        · rw [← h0, zero_mul] at hpos_next; exact absurd hpos_next (lt_irrefl 0)
        · exact hp
      have hpos_step : 0 < (op.outcomeDist
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x := by
        rcases hnonneg_step.eq_or_lt with h0 | hp
        · rw [← h0, mul_zero] at hpos_next; exact absurd hpos_next (lt_irrefl 0)
        · exact hp
      have hprev_eq := hheatPrev (by rwa [← hbpPrev])
      simp only [hpos_step, ↓reduceIte, hprev_eq]
      rw [← hbpPrev, Real.log_mul hpos_prev.ne' hpos_step.ne']
      ring

/-- **THEOREM (Selective trajectory probability equals sequential Lüders law `seqDist`).** -/
theorem qmToHeat_branchProb_eq_seqDist (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) (m : ℕ) (bs : Fin m → β) :
    ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).branchProb =
      (H.seqDist m).prob bs :=
  (qmToHeat_stream_invariants bath ρ₀ hmatch m bs).1

/-- A trajectory `bs : Fin m → β` is a valid branch iff it has positive probability under
`H.seqDist m`. -/
theorem qmToHeat_validBranch_iff_seqDist_pos (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) (m : ℕ) (bs : Fin m → β) :
    ValidBranch ρ₀ (streamHistory opStream m bs) ↔ 0 < (H.seqDist m).prob bs := by
  let bath : ThermalBath := ⟨1, 1, one_pos, one_pos⟩
  rw [validBranch_iff_stateAfter_pos bath, qmToHeat_branchProb_eq_seqDist bath ρ₀ hmatch]

/-- **THEOREM (Expectation of selective post-outcome states equals the non-selective ensemble
state).** Averaging the conditional density matrices produced by `qmToHeatProgram` over
`H.seqDist m` recovers `H.state m` (rotated back to the lab frame by `(prevUStream opStream m)ᴴ`). -/
theorem qmToHeat_expected_state_eq_ensemble (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) (m : ℕ) :
    ∑ bs : Fin m → β, (((H.seqDist m).prob bs : ℝ) : ℂ) •
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).ρ.mat =
      unitaryConj (prevUStream opStream m)ᴴ (H.state m).mat := by
  set V := prevUStream opStream m
  have hV : Vᴴ * V = 1 := prevUStream_unitary opStream m
  have hterm : ∀ bs : Fin m → β,
      (((H.seqDist m).prob bs : ℝ) : ℂ) •
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).ρ.mat =
        unitaryConj Vᴴ (H.seqOp m bs * ρ₀.mat * (H.seqOp m bs)ᴴ) := by
    intro bs
    obtain ⟨hbp, hmat, _⟩ := qmToHeat_stream_invariants bath ρ₀ hmatch m bs
    rw [← hbp, ← hmat, unitaryConj, unitaryConj, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    symm
    calc Vᴴ * (V * ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).ρ.mat * Vᴴ) * V
        = (Vᴴ * V) * ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).ρ.mat *
            (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).ρ.mat := by
        rw [hV, Matrix.one_mul, Matrix.mul_one]
  simp_rw [hterm]
  rw [H.state_mat_eq_seq m, hmatch.1, unitaryConj, Finset.mul_sum, Finset.sum_mul]
  rfl

/-- **THEOREM (Expectation of selective surprisal heat equals `k_B T · H(seqDist m)`).** -/
theorem qmToHeat_expected_surprisalHeat_eq_seqDist (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) (m : ℕ) :
    ∑ bs : Fin m → β, (H.seqDist m).prob bs *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalSurprisalHeat =
      bath.kT * shannonEntropy (H.seqDist m) := by
  unfold shannonEntropy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rcases ((H.seqDist m).nonneg bs).eq_or_lt with h0 | hpos
  · rw [← h0]; simp [Real.negMulLog]
  · rw [(qmToHeat_stream_invariants bath ρ₀ hmatch m bs).2.2 hpos]
    unfold Real.negMulLog
    ring

/-- **THEOREM (Expectation of selective conditional erasure heat also equals
`k_B T · H(seqDist m)`).** -/
theorem qmToHeat_expected_condErasureHeat_eq_seqDist (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) (m : ℕ) :
    ∑ bs : Fin m → β, (H.seqDist m).prob bs *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalCondErasureHeat =
      bath.kT * shannonEntropy (H.seqDist m) := by
  induction m with
  | zero =>
    simp [shannonEntropy_of_subsingleton]
  | succ m ih =>
    rw [H.seqDist_succ m, mul_add, ← ih, sum_fin_succ_fun]
    have hsplit : ∀ (c : Fin m → β) (x : β),
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream (m + 1) (Fin.snoc c x))).totalCondErasureHeat =
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).totalCondErasureHeat +
            bath.kT * shannonEntropy ((opStream m).outcomeDist
              ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ) := by
      intro c x
      rw [streamHistory_succ, Fin.init_snoc, Fin.snoc_last, Mealy.stateAfter_append]
      rfl
    have hprob_snoc : ∀ (c : Fin m → β) (x : β),
        (H.seqDist (m + 1)).prob (Fin.snoc c x) =
          (H.seqDist m).prob c *
            ((opStream m).outcomeDist
              ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x := by
      intro c x
      rw [← qmToHeat_branchProb_eq_seqDist bath ρ₀ hmatch (m + 1) (Fin.snoc c x),
        streamHistory_succ, Fin.init_snoc, Fin.snoc_last, Mealy.stateAfter_append]
      change ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).branchProb * _ = _
      rw [qmToHeat_branchProb_eq_seqDist bath ρ₀ hmatch m c]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp_rw [hprob_snoc, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    · -- Second term equals `bath.kT * condEntropy (H.seqJoint m)`
      have hcond : bath.kT * condEntropy (H.seqJoint m) =
          bath.kT * shannonEntropy (H.seqDist (m + 1)) - bath.kT * shannonEntropy (H.seqDist m) := by
        rw [H.seqDist_succ m]; ring
      rw [← qmToHeat_expected_surprisalHeat_eq_seqDist bath ρ₀ hmatch (m + 1),
        ← qmToHeat_expected_surprisalHeat_eq_seqDist bath ρ₀ hmatch m] at hcond
      rw [hcond, sum_fin_succ_fun]
      have hsurp_split : ∀ (c : Fin m → β) (x : β),
          ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream (m + 1) (Fin.snoc c x))).totalSurprisalHeat =
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).totalSurprisalHeat +
              (if 0 < ((opStream m).outcomeDist
                ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x
              then bath.kT * (-Real.log (((opStream m).outcomeDist
                ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ).prob x))
              else 0) := by
        intro c x
        rw [streamHistory_succ, Fin.init_snoc, Fin.snoc_last, Mealy.stateAfter_append]
        rfl
      simp_rw [hsurp_split, mul_add, Finset.sum_add_distrib]
      have hfirst :
          ∑ c : Fin m → β, ∑ x : β, (H.seqDist (m + 1)).prob (Fin.snoc c x) *
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).totalSurprisalHeat =
          ∑ c : Fin m → β, (H.seqDist m).prob c *
            ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).totalSurprisalHeat := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        simp_rw [hprob_snoc, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
      rw [hfirst, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun c _ => ?_
      set q := (opStream m).outcomeDist
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m c)).ρ
      calc ∑ x : β, (H.seqDist (m + 1)).prob (Fin.snoc c x) * (bath.kT * shannonEntropy q)
          = (∑ x : β, (H.seqDist (m + 1)).prob (Fin.snoc c x)) * (bath.kT * shannonEntropy q) := by
            rw [Finset.sum_mul]
        _ = (H.seqDist m).prob c * (bath.kT * shannonEntropy q) := by
            congr 1; simp_rw [hprob_snoc, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
        _ = ∑ x : β, (H.seqDist m).prob c * (q.prob x *
              (if 0 < q.prob x then bath.kT * (-Real.log (q.prob x)) else 0)) := by
            unfold shannonEntropy
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rcases (q.nonneg x).eq_or_lt with h0 | hpos
            · rw [← h0]; simp [Real.negMulLog]
            · simp only [hpos, ↓reduceIte, Real.negMulLog]; ring
        _ = ∑ x : β, (H.seqDist (m + 1)).prob (Fin.snoc c x) *
              (if 0 < q.prob x then bath.kT * (-Real.log (q.prob x)) else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hprob_snoc, mul_assoc]

/-- **THEOREM (Ensemble von Neumann entropy gain ≤ expected selective heat).** -/
theorem qmToHeat_ensemble_vnHeat_le_expected_selective (bath : ThermalBath) (ρ₀ : DensityMatrix ι)
    {H : QuantumHistory ι β} {opStream : ℕ → MeasOp ι β}
    (hmatch : MatchesStream H ρ₀ opStream) (m : ℕ) :
    bath.kT * (vonNeumannEntropy (H.state m) - vonNeumannEntropy ρ₀) ≤
      ∑ bs : Fin m → β, (H.seqDist m).prob bs *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalSurprisalHeat := by
  rw [qmToHeat_expected_surprisalHeat_eq_seqDist bath ρ₀ hmatch m, ← hmatch.1]
  exact mul_le_mul_of_nonneg_left (H.entropy_le_seqDist m) bath.kT_pos.le

/-- **THEOREM (Selective QM → heat Clausius bound, arbitrary initial memory).** Under the
NAMED INPUT `Q : QuantumCutRecord` matching `opStream`, the exported heat plus
`k_B T ΔH(memory)` is at least the expected selective heat `𝔼[totalSurprisalHeat]`
(`= k_B T H(seqDist m)`). -/
theorem qmToHeat_expected_selective_le_cutRecord_heat_general
    {M : Type*} [Fintype M] [DecidableEq M]
    {bath : ThermalBath} {ρ₀ : DensityMatrix ι} {opStream : ℕ → MeasOp ι β}
    (Q : QuantumCutRecord bath ι β M) (hmatch : MatchesStream Q.hist ρ₀ opStream) (m : ℕ) :
    (∑ bs : Fin m → β, (Q.hist.seqDist m).prob bs *
        ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalSurprisalHeat) -
        bath.kT * (shannonEntropy (Q.toHistory.record m) - shannonEntropy Q.init) ≤
      Q.toHistory.heat 0 m := by
  rw [qmToHeat_expected_surprisalHeat_eq_seqDist bath ρ₀ hmatch m]
  have h := Q.heat_ge_outcomes (Nat.zero_le m)
  rw [shannonEntropy_of_subsingleton (Q.hist.seqDist 0), sub_zero, Q.toHistory_record_zero,
    mul_sub] at h
  exact h

/-- **THEOREM (Full selective ↔ ensemble Quantum Clausius chain, full initial memory).**
Under the NAMED INPUT `Q : QuantumCutRecord` matching `opStream` with full initial memory
(`H(init) = ln |M|`), for every prefix length `m`:
`k_B T (S(ρ_ensemble_m) − S(ρ₀)) ≤ 𝔼[totalSurprisalHeat] = 𝔼[totalCondErasureHeat] = k_B T H(seqDist m) ≤ Q.toHistory.heat 0 m`. -/
theorem qmToHeat_expected_selective_le_cutRecord_heat
    {M : Type*} [Fintype M] [DecidableEq M]
    {bath : ThermalBath} {ρ₀ : DensityMatrix ι} {opStream : ℕ → MeasOp ι β}
    (Q : QuantumCutRecord bath ι β M) (hmatch : MatchesStream Q.hist ρ₀ opStream)
    (hfull : shannonEntropy Q.init = Real.log (Fintype.card M : ℝ)) (m : ℕ) :
    let expSurp := ∑ bs : Fin m → β, (Q.hist.seqDist m).prob bs *
      ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalSurprisalHeat
    let expCond := ∑ bs : Fin m → β, (Q.hist.seqDist m).prob bs *
      ((qmToHeatProgram bath ρ₀).stateAfter (streamHistory opStream m bs)).totalCondErasureHeat
    bath.kT * (vonNeumannEntropy (Q.hist.state m) - vonNeumannEntropy ρ₀) ≤ expSurp ∧
      expSurp = expCond ∧
      expSurp = bath.kT * shannonEntropy (Q.hist.seqDist m) ∧
      expSurp ≤ Q.toHistory.heat 0 m := by
  dsimp only
  have h1 := qmToHeat_ensemble_vnHeat_le_expected_selective bath ρ₀ hmatch m
  have h2 := qmToHeat_expected_surprisalHeat_eq_seqDist bath ρ₀ hmatch m
  have h3 := qmToHeat_expected_condErasureHeat_eq_seqDist bath ρ₀ hmatch m
  have h4 := qmToHeat_expected_selective_le_cutRecord_heat_general Q hmatch m
  have hrec_le : shannonEntropy (Q.toHistory.record m) ≤ shannonEntropy Q.init := by
    rw [hfull]; exact shannonEntropy_le_log_card _
  have hterm : bath.kT * (shannonEntropy (Q.toHistory.record m) - shannonEntropy Q.init) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos bath.kT_pos.le (sub_nonpos.mpr hrec_le)
  exact ⟨h1, h2.trans h3.symm, h2, by linarith⟩

/-! ## Inhabitation: outcome-storing (`M = β`) `QuantumCutRecord` witness -/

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

end General

/-! ## Concrete non-commuting qubit witnesses (selective collapse, repetition vs alternation) -/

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

/-- Selective collapse of `|0⟩⟨0|` on `(measZ, false)` stays `|0⟩⟨0|`. -/
theorem measZ_collapse_ket0_false : measZ.collapse ket0 false = ket0 := by
  have hpos : 0 < (measZ.outcomeDist ket0).prob false := by
    rw [measZ_outcome_ket0]; simp [ProbDist.pointMass]
  apply densityMatrix_ext
  rw [measZ.collapse_mat_of_pos ket0 false hpos, measZ.proj_conjTranspose, measZ_proj_false,
    measZ_outcome_ket0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ProbDist.pointMass, ket0, Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.univ_bool]

/-- Selective collapse of `|0⟩⟨0|` on `(measX, false)` yields `|+⟩⟨+|` (`coherentPair`). -/
theorem measX_collapse_ket0_false : measX.collapse ket0 false = coherentPair := by
  have hpos : 0 < (measX.outcomeDist ket0).prob false := by
    rw [measX_outcome_ket0]; norm_num [uniformBool]
  apply densityMatrix_ext
  rw [measX.collapse_mat_of_pos ket0 false hpos, measX.proj_conjTranspose, measX_proj_false,
    measX_outcome_ket0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uniformBool, ket0, coherentPair_mat, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.univ_bool]

/-- Selective collapse of `|+⟩⟨+|` on `(measX, false)` stays `|+⟩⟨+|`. -/
theorem measX_collapse_coherentPair_false :
    measX.collapse coherentPair false = coherentPair := by
  rw [← measX_collapse_ket0_false, measX.collapse_idempotent]

/-- Selective collapse of `|+⟩⟨+|` on `(measZ, false)` yields `|0⟩⟨0|`. -/
theorem measZ_collapse_coherentPair_false : measZ.collapse coherentPair false = ket0 := by
  have hpos : 0 < (measZ.outcomeDist coherentPair).prob false := by
    rw [measZ_outcome_coherentPair]; norm_num [uniformBool]
  apply densityMatrix_ext
  rw [measZ.collapse_mat_of_pos coherentPair false hpos, measZ.proj_conjTranspose, measZ_proj_false,
    measZ_outcome_coherentPair]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uniformBool, ket0, coherentPair_mat, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.univ_bool]

/-- Selective collapse of `I/2` on `(measZ, false)` yields `|0⟩⟨0|`. -/
theorem measZ_collapse_maxMixed_false : measZ.collapse maxMixed false = ket0 := by
  have hpos : 0 < (measZ.outcomeDist maxMixed).prob false := by
    rw [measZ_outcome_maxMixed]; norm_num [uniformBool]
  apply densityMatrix_ext
  rw [measZ.collapse_mat_of_pos maxMixed false hpos, measZ.proj_conjTranspose, measZ_proj_false,
    measZ_outcome_maxMixed]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uniformBool, ket0, maxMixed, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fintype.univ_bool]

private theorem neg_log_half : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
  rw [one_div, Real.log_inv, neg_neg]

/-- **THEOREM (Repeating `measX` on `|0⟩⟨0|` registers ONCE, not twice).**
Running `[(measX, false), (measX, false)]` on `|0⟩⟨0|` is a valid branch (`prob = 1/2`),
emits surprisal heats `[k_B T ln 2, 0]`, and produces exactly `1` registration tick.
More generally, `List.replicate (m + 1) (measX, false)` registers `1` tick for every `m`. -/
theorem qubit_repeat_measX_registers_once (bath : ThermalBath) :
    let xs := [(measX, false), (measX, false)]
    let out := (qmToHeatProgram (β := Bool) bath ket0).run xs
    ValidBranch ket0 xs ∧
      branchProbFrom ket0 xs = 1 / 2 ∧
      out.map HeatStep.surprisalHeat = [bath.kT * Real.log 2, 0] ∧
      registrationCount out = 1 ∧
      ∀ m : ℕ, registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run
        (List.replicate (m + 1) (measX, false))) = 1 := by
  have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos_log : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hbp : branchProbFrom ket0 [(measX, false), (measX, false)] = 1 / 2 := by
    simp [branchProbFrom, measX_outcome_ket0, measX_collapse_ket0_false,
      measX_outcome_coherentPair, uniformBool, ProbDist.pointMass]
  have hsingle : registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run
      [(measX, false)]) = 1 := by
    simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_outcome_ket0, uniformBool, hpos_half, ↓reduceIte,
      neg_log_half, registrationCount_cons, registrationCount_nil]
    simp [HeatStep.tick, HeatStep.registered, hpos_log]
  refine ⟨by rw [ValidBranch, hbp]; norm_num, hbp, ?_, ?_, fun m => ?_⟩
  · simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_outcome_ket0, measX_collapse_ket0_false,
      measX_outcome_coherentPair, uniformBool, ProbDist.pointMass, hpos_half, one_pos,
      ↓reduceIte, neg_log_half, Real.log_one, neg_zero, mul_zero, List.map_cons, List.map_nil]
  · simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_outcome_ket0, measX_collapse_ket0_false,
      measX_outcome_coherentPair, uniformBool, ProbDist.pointMass, hpos_half, one_pos,
      ↓reduceIte, neg_log_half, Real.log_one, neg_zero, mul_zero,
      registrationCount_cons, registrationCount_nil]
    simp [HeatStep.tick, HeatStep.registered, hpos_log]
  · rw [qmToHeat_replicate_succ_regCount, hsingle]

/-- **THEOREM (`X`-basis measurement on `|+⟩⟨+|` pays zero heat and registers nothing).** -/
theorem qubit_measX_coherentPair_zero_heat (bath : ThermalBath) :
    let xs := [(measX, false), (measX, false)]
    let out := (qmToHeatProgram (β := Bool) bath coherentPair).run xs
    ValidBranch coherentPair xs ∧
      out.map HeatStep.surprisalHeat = [0, 0] ∧
      out.map HeatStep.condErasureHeat = [0, 0] ∧
      registrationCount out = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ValidBranch, branchProbFrom, measX_outcome_coherentPair,
      measX_collapse_coherentPair_false, ProbDist.pointMass]
  · simp [Mealy.run, measX_outcome_coherentPair, measX_collapse_coherentPair_false,
      ProbDist.pointMass]
  · simp [Mealy.run, measX_outcome_coherentPair, measX_collapse_coherentPair_false,
      shannonEntropy_pointMass_false]
  · simp [Mealy.run, measX_outcome_coherentPair, measX_collapse_coherentPair_false,
      ProbDist.pointMass, HeatStep.tick, HeatStep.registered]

/-- **THEOREM (`Z`-basis measurement on `|0⟩⟨0|` registers nothing).** -/
theorem qubit_measZ_ket0_zero_reg (bath : ThermalBath) :
    ValidBranch ket0 [(measZ, false), (measZ, false)] ∧
      registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run
        [(measZ, false), (measZ, false)]) = 0 := by
  constructor
  · simp [ValidBranch, branchProbFrom, measZ_outcome_ket0, measZ_collapse_ket0_false,
      ProbDist.pointMass]
  · simp [Mealy.run, measZ_outcome_ket0, measZ_collapse_ket0_false,
      ProbDist.pointMass, HeatStep.tick, HeatStep.registered]

/-- **THEOREM (Measurement order matters on `|0⟩⟨0|` in the selective program).**
Comparing the two valid branches `[(measZ, false), (measX, false)]` (prob `1/2`) and
`[(measX, false), (measZ, false)]` (prob `1/4`) from `|0⟩⟨0|`:
they produce distinct outcome records, different total surprisal heat (`k_B T ln 2` vs
`2 k_B T ln 2`), different total conditional erasure heat, and different registration tick
counts (`1` vs `2`). -/
theorem qubit_diff_order_ZX_vs_XZ (bath : ThermalBath) :
    let zx := [(measZ, false), (measX, false)]
    let xz := [(measX, false), (measZ, false)]
    ValidBranch ket0 zx ∧ ValidBranch ket0 xz ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter zx).record ≠
        ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xz).record ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter zx).totalSurprisalHeat =
        bath.kT * Real.log 2 ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xz).totalSurprisalHeat =
        2 * (bath.kT * Real.log 2) ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter zx).totalCondErasureHeat =
        bath.kT * Real.log 2 ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xz).totalCondErasureHeat =
        2 * (bath.kT * Real.log 2) ∧
      registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run zx) = 1 ∧
      registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run xz) = 2 := by
  have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos_log : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ValidBranch, branchProbFrom, measZ_outcome_ket0, measZ_collapse_ket0_false,
      measX_outcome_ket0, ProbDist.pointMass, uniformBool]
  · simp [ValidBranch, branchProbFrom, measX_outcome_ket0, measX_collapse_ket0_false,
      measZ_outcome_coherentPair, uniformBool]
  · simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measZ_outcome_ket0, measZ_collapse_ket0_false, measX_outcome_ket0,
      measX_collapse_ket0_false, measZ_outcome_coherentPair, ne_eq, List.cons.injEq,
      Prod.mk.injEq, true_and, and_true]
    intro h
    have hfalse := congrArg (fun p : ProbDist Bool => p.prob false) h
    simp [ProbDist.pointMass, uniformBool] at hfalse
  · simp [Mealy.stateAfter, measZ_outcome_ket0, measZ_collapse_ket0_false, measX_outcome_ket0,
      ProbDist.pointMass, uniformBool, hpos_half, neg_log_half]
  · simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_outcome_ket0, measX_collapse_ket0_false,
      measZ_outcome_coherentPair, uniformBool, hpos_half, ↓reduceIte, neg_log_half, zero_add]
    ring
  · simp [Mealy.stateAfter, measZ_outcome_ket0, measZ_collapse_ket0_false, measX_outcome_ket0,
      shannonEntropy_pointMass_false, shannonEntropy_uniformBool]
  · simp only [Mealy.stateAfter, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_outcome_ket0, measX_collapse_ket0_false,
      measZ_outcome_coherentPair, shannonEntropy_uniformBool, zero_add]
    ring
  · simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measZ_outcome_ket0, measZ_collapse_ket0_false, measX_outcome_ket0,
      ProbDist.pointMass, uniformBool, one_pos, hpos_half, ↓reduceIte, Real.log_one, neg_zero,
      mul_zero, neg_log_half, registrationCount_cons, registrationCount_nil]
    simp [HeatStep.tick, HeatStep.registered, hpos_log]
  · simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_init,
      qmToHeatProgram_step, measX_outcome_ket0, measX_collapse_ket0_false,
      measZ_outcome_coherentPair, uniformBool, hpos_half, ↓reduceIte, neg_log_half,
      registrationCount_cons, registrationCount_nil]
    simp [HeatStep.tick, HeatStep.registered, hpos_log]

/-- **THEOREM (Same final conditional state, different heat and registration counts).**
Starting from `|0⟩⟨0|`, both `[(measZ, false), (measZ, false)]` and
`[(measX, false), (measZ, false)]` are valid branches ending in `|0⟩⟨0|`, yet pay `0` vs
`2 k_B T ln 2` surprisal heat and `0` vs `2` registration ticks. -/
theorem qubit_same_final_state_diff_heat (bath : ThermalBath) :
    let zz := [(measZ, false), (measZ, false)]
    let xz := [(measX, false), (measZ, false)]
    ((qmToHeatProgram (β := Bool) bath ket0).stateAfter zz).ρ = ket0 ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xz).ρ = ket0 ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter zz).totalSurprisalHeat = 0 ∧
      ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xz).totalSurprisalHeat =
        2 * (bath.kT * Real.log 2) := by
  refine ⟨?_, ?_, ?_, (qubit_diff_order_ZX_vs_XZ bath).2.2.2.2.1⟩
  · simp [Mealy.stateAfter, measZ_collapse_ket0_false]
  · simp [Mealy.stateAfter, measX_collapse_ket0_false, measZ_collapse_coherentPair_false]
  · simp [Mealy.stateAfter, measZ_outcome_ket0, measZ_collapse_ket0_false, ProbDist.pointMass]

/-- **THEOREM (Not a function of the final conditional quantum state).** Starting from
`|0⟩⟨0|`, no function `f : DensityMatrix Bool → ℝ` of the post-measurement conditional
state reproduces the total surprisal heat paid by `qmToHeatProgram`. -/
theorem qmToHeat_not_fn_of_final_state (bath : ThermalBath) :
    ¬ ∃ f : DensityMatrix Bool → ℝ,
        ∀ xs : List (MeasOp Bool Bool × Bool),
          ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xs).totalSurprisalHeat =
            f ((qmToHeatProgram (β := Bool) bath ket0).stateAfter xs).ρ := by
  rintro ⟨f, hf⟩
  have h1 := hf [(measZ, false), (measZ, false)]
  have h2 := hf [(measX, false), (measZ, false)]
  obtain ⟨hρ1, hρ2, hq1, hq2⟩ := qubit_same_final_state_diff_heat bath
  rw [hρ1, hq1] at h1
  rw [hρ2, hq2] at h2
  have hpos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  linarith

/-! ## Growing-registration witness by alternating non-commuting measurements -/

/-- Infinite alternating non-commuting measurement-outcome stream:
`(measX, false), (measZ, false), (measX, false), (measZ, false), …` -/
def alternatingZXStep (k : ℕ) : MeasOp Bool Bool × Bool :=
  if k % 2 = 0 then (measX, false) else (measZ, false)

/-- Length-`m` prefix of the alternating `X`/`Z` non-commuting sequence. -/
def alternatingZX (m : ℕ) : List (MeasOp Bool Bool × Bool) :=
  streamPrefix alternatingZXStep m

private theorem alternatingZX_invariants (bath : ThermalBath) (m : ℕ) :
    let xs := alternatingZX m
    let st := (qmToHeatProgram (β := Bool) bath ket0).stateAfter xs
    st.ρ = (if m % 2 = 0 then ket0 else coherentPair) ∧
      st.branchProb = (1 / 2 : ℝ) ^ m ∧
      registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run xs) = m := by
  have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos_log : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  induction m with
  | zero =>
    simp [alternatingZX, streamPrefix, Mealy.stateAfter, Mealy.run]
  | succ m ih =>
    obtain ⟨hρ, hbp, hreg⟩ := ih
    dsimp only
    have hsplit : alternatingZX (m + 1) = alternatingZX m ++ [alternatingZXStep m] :=
      streamPrefix_succ alternatingZXStep m
    rw [hsplit, Mealy.stateAfter_append, Mealy.run_append, registrationCount_append, hreg]
    set st := (qmToHeatProgram (β := Bool) bath ket0).stateAfter (alternatingZX m)
    by_cases heven : m % 2 = 0
    · have hodd : (m + 1) % 2 ≠ 0 := by omega
      have hstep : alternatingZXStep m = (measX, false) := by simp [alternatingZXStep, heven]
      have hρ0 : st.ρ = ket0 := by simpa [heven] using hρ
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · simp [hodd, Mealy.runFrom, qmToHeatProgram_step, hρ0, measX_collapse_ket0_false]
      · simp only [Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_step, hρ0, hbp,
          measX_outcome_ket0, uniformBool, pow_succ]
      · simp only [Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_step, hρ0,
          measX_outcome_ket0, uniformBool, hpos_half, ↓reduceIte, neg_log_half,
          registrationCount_cons, registrationCount_nil, Nat.add_zero]
        simp [HeatStep.tick, HeatStep.registered, hpos_log]
    · have hnext_even : (m + 1) % 2 = 0 := by omega
      have hstep : alternatingZXStep m = (measZ, false) := by simp [alternatingZXStep, heven]
      have hρ1 : st.ρ = coherentPair := by simpa [heven] using hρ
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · simp [hnext_even, Mealy.runFrom, qmToHeatProgram_step, hρ1,
          measZ_collapse_coherentPair_false]
      · simp only [Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_step, hρ1, hbp,
          measZ_outcome_coherentPair, uniformBool, pow_succ]
      · simp only [Mealy.runFrom_cons, Mealy.runFrom_nil, qmToHeatProgram_step, hρ1,
          measZ_outcome_coherentPair, uniformBool, hpos_half, ↓reduceIte, neg_log_half,
          registrationCount_cons, registrationCount_nil, Nat.add_zero]
        simp [HeatStep.tick, HeatStep.registered, hpos_log]

/-- **THEOREM (Alternating non-commuting sequence is a valid branch at every length).** -/
theorem qubit_alternatingZX_valid (m : ℕ) :
    ValidBranch ket0 (alternatingZX m) ∧ branchProbFrom ket0 (alternatingZX m) = (1 / 2 : ℝ) ^ m := by
  let bath : ThermalBath := ⟨1, 1, one_pos, one_pos⟩
  have hbp : branchProbFrom ket0 (alternatingZX m) = (1 / 2 : ℝ) ^ m := by
    rw [← qmToHeat_stateAfter_branchProb bath]
    exact (alternatingZX_invariants bath m).2.1
  exact ⟨by rw [ValidBranch, hbp]; positivity, hbp⟩

/-- **THEOREM (Alternating non-commuting measurements register every step).**
Starting from `|0⟩⟨0|`, the length-`m` alternating sequence `[(measX, false), (measZ, false), ...]`
registers exactly `m` ticks (in contrast to repeating `(measX, false)`, which registers once). -/
theorem qubit_alternatingZX_reg_count (bath : ThermalBath) (m : ℕ) :
    registrationCount ((qmToHeatProgram (β := Bool) bath ket0).run (alternatingZX m)) = m :=
  (alternatingZX_invariants bath m).2.2

/-! ## Non-equation theorems on the selective program (from Z/X order) -/

/-- **THEOREM (Stage 1 selective surprisal heat is not an equation, from Z/X order).**
Starting from `|0⟩⟨0|`, `[(measZ, false), (measX, false)]` emits surprisal heats
`[0, k_B T ln 2]` whereas `[(measX, false), (measZ, false)]` emits
`[k_B T ln 2, k_B T ln 2]`, so the same input `(measZ, false)` produces different heat
depending on whether `(measX, false)` came first. -/
theorem qmToHeat_surprisalHeat_not_equation (bath : ThermalBath) :
    ¬ IsEquation ((qmToHeatProgram (β := Bool) bath ket0).mapOut HeatStep.surprisalHeat) := by
  have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos_log : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  rintro ⟨f, hf⟩
  have hZX := hf [(measZ, false), (measX, false)]
  have hXZ := hf [(measX, false), (measZ, false)]
  rw [Mealy.run_mapOut] at hZX hXZ
  simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil,
    qmToHeatProgram_init, qmToHeatProgram_step, measZ_outcome_ket0, measZ_collapse_ket0_false,
    measX_outcome_ket0, measX_collapse_ket0_false, measZ_outcome_coherentPair,
    ProbDist.pointMass, uniformBool, one_pos, hpos_half, ↓reduceIte, Real.log_one, neg_zero,
    mul_zero, neg_log_half, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hZX hXZ
  linarith [hZX.1, hXZ.2]

/-- **THEOREM (Selective Stage 1 QM → heat is a program, not an equation).** Starting from
`|0⟩⟨0|`, `qmToHeatProgram bath ket0` equals no memoryless equation — deduced directly from
the non-commuting Z/X measurement-order comparison (`qmToHeat_surprisalHeat_not_equation`). -/
theorem qmToHeatProgram_not_equation (bath : ThermalBath) :
    ¬ IsEquation (qmToHeatProgram (β := Bool) bath ket0) :=
  not_equation_of_mapOut HeatStep.surprisalHeat (qmToHeat_surprisalHeat_not_equation bath)

/-- **THEOREM (Selective collapse breaks equationhood even on `I/2`).** Unlike the
non-selective ensemble map (which fixed `I/2`), starting from `maxMixed` (`I/2`) is not a
memoryless equation: `[(measZ, false), (measZ, false)]` emits `[k_B T ln 2, 0]` because the
first measurement collapses `I/2` onto `|0⟩⟨0|`. -/
theorem qmToHeatProgram_maxMixed_not_equation (bath : ThermalBath) :
    ¬ IsEquation (qmToHeatProgram (β := Bool) bath maxMixed) := by
  apply not_equation_of_mapOut HeatStep.surprisalHeat
  have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
  have hpos_log : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  rintro ⟨f, hf⟩
  have h := hf [(measZ, false), (measZ, false)]
  rw [Mealy.run_mapOut] at h
  simp only [Mealy.run, Mealy.runFrom_cons, Mealy.runFrom_nil,
    qmToHeatProgram_init, qmToHeatProgram_step, measZ_outcome_maxMixed,
    measZ_collapse_maxMixed_false, measZ_outcome_ket0, uniformBool, ProbDist.pointMass,
    hpos_half, one_pos, ↓reduceIte, neg_log_half, Real.log_one, neg_zero, mul_zero,
    List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  linarith [h.1, h.2]

end QubitExample

end

end Unification.Program

#print axioms Unification.Program.MeasOp.apply_idempotent
#print axioms Unification.Program.MeasOp.ensemble_eq_sum_collapse
#print axioms Unification.Program.MeasOp.outcomeDist_collapse_self
#print axioms Unification.Program.MeasOp.collapse_idempotent
#print axioms Unification.Program.qmToHeat_step_books
#print axioms Unification.Program.qmToHeat_step_registered_iff
#print axioms Unification.Program.qmToHeat_step_registered_iff_condErasure
#print axioms Unification.Program.qmToHeat_repeat_step_zero
#print axioms Unification.Program.qmToHeat_replicate_succ_regCount
#print axioms Unification.Program.qmToHeat_replicate_regCount_le_one
#print axioms Unification.Program.qmToHeat_branchProb_eq_seqDist
#print axioms Unification.Program.qmToHeat_validBranch_iff_seqDist_pos
#print axioms Unification.Program.qmToHeat_expected_state_eq_ensemble
#print axioms Unification.Program.qmToHeat_expected_surprisalHeat_eq_seqDist
#print axioms Unification.Program.qmToHeat_expected_condErasureHeat_eq_seqDist
#print axioms Unification.Program.qmToHeat_ensemble_vnHeat_le_expected_selective
#print axioms Unification.Program.qmToHeat_expected_selective_le_cutRecord_heat_general
#print axioms Unification.Program.qmToHeat_expected_selective_le_cutRecord_heat
#print axioms Unification.Program.tightFullCutRecord_full
#print axioms Unification.Program.tightFullCutRecord_stores_outcome
#print axioms Unification.Program.measZ_measX_proj_not_commute
#print axioms Unification.Program.qubit_repeat_measX_registers_once
#print axioms Unification.Program.qubit_measX_coherentPair_zero_heat
#print axioms Unification.Program.qubit_measZ_ket0_zero_reg
#print axioms Unification.Program.qubit_diff_order_ZX_vs_XZ
#print axioms Unification.Program.qubit_same_final_state_diff_heat
#print axioms Unification.Program.qmToHeat_not_fn_of_final_state
#print axioms Unification.Program.qubit_alternatingZX_valid
#print axioms Unification.Program.qubit_alternatingZX_reg_count
#print axioms Unification.Program.qmToHeat_surprisalHeat_not_equation
#print axioms Unification.Program.qmToHeatProgram_not_equation
#print axioms Unification.Program.qmToHeatProgram_maxMixed_not_equation
