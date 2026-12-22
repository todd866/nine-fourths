import Unification.Quantum.BornFromHeat
import Unification.Landauer
import Unification.RegistrationHeat.TickAction

/-!
# Does a record that is not blind to the unread part run a cycle with negative heat?

`docs/archive/REGISTRATION_HEAT_LOG.md`, section S′. Section S (`BornFromHeat`) proved the weights
`‖c_a‖²` from `Blind`, `Unoccupied`, `PhaseBlind` and `Relabel`, and left open whether `Blind`
follows from the second law in cycle form (Kelvin: no cycle at one temperature exports net negative
heat). This module answers that question in the ledger the programme uses, and finds that it does
not.

**§1. The cycle form.** A `Ledger` has states `X`, an entropy `S` (nats) and allowed steps
`x ⟶ y` exporting heat `q` (units `k_B T`). A `Run` chains steps. `CycleForm`: every closed run
exports `≥ 0`. `StepClausius`: every step exports at least the entropy it removes, `S x − S y ≤ q`.
* `run_clausius`, `cycleForm_of_stepClausius` (THEOREM): per-step Clausius against one state
  function gives the cycle form (telescoping).
* `stepClausius_of_cycleForm` (THEOREM): the converse, for a step that can be undone at its floor
  (`Reversal`).
* `landauerLedger_cycleForm` (THEOREM): the library's `Landauer.ThermodynamicProcess` (one bath,
  the second law as its one field) is such a ledger: chains of them satisfy the cycle form.

**§2. The registration ledger of a weight rule.** `RegLedger ι κ`: a ledger containing the states
`cut Ψ` (the cut reading `ι` of the whole `Ψ` on `ι × κ`) and `record p`, with the entropy of a
cut a function `σ` of the state it reads (`S_cut`: Peres's premise, granted) and the entropy of a
record its Shannon entropy. `toLedger R` adds the registrations of the rule `R`:
`cut Ψ ⟶ record (marginal R Ψ)` exporting the entropy it produces, `H(record) − σ(ρ_ι)` (the
programme's floor, `RegistrationHeat.Reversible`). `CountForm`: `σ(ρ_ι) ≤ H(marginal R Ψ)` for
every whole, the count form of section S.
* `cycleForm_of_countForm` (THEOREM): count form and Clausius for the other steps give the cycle
  form.
* `countForm_of_cycleForm` (THEOREM): the cycle form gives the count form for every registration
  that can be undone at its floor (`Restorable`).

**§3. Engines.** `witnessLedger`: `σ` the entropy of the diagonal, every record restorable to every
cut at its floor. `witness_cycleForm_iff`: there the cycle form is the count form.
`born_witness_cycleForm`: the rule `‖c_a‖²` satisfies it. `power_four_engine`,
`power_one_engine` (THEOREM): explicit closed runs with negative heat for `k = 4` (on `Ψ4`) and
`k = 1` (on `Ψ1`). `power_gt_two_not_cycleForm` (THEOREM): every power rule with `k > 2`.

**§4. The swap rule: not blind, and no ledger of this kind sees it.** `swapRule` gives
`1 − ‖c_a‖²` to each of the two occupied alternatives when exactly two are occupied, and `‖c_a‖²`
otherwise. `swapRule_phaseBlind`, `swapRule_relabel`, `swapRule_unoccupied` (THEOREM);
`swap_not_unreadBlind`, `swap_not_blind` (THEOREM: on `Ψ4` the reflection `Hw` of the unread qubit
flips the read qubit's record from `(16/25, 9/25)` to `(9/25, 16/25)`, `swap_signal`).
* `swap_push_perm` (THEOREM): for every whole and every coarse-graining of its registration, the
  swap rule's record is a permutation of the record of `‖c_a‖²`.
* `swap_marginal_perm`, `swap_entropy` (THEOREM): every cut's record is a permutation of the Born
  record; every symmetric function of it (Shannon entropy, every count) is the Born value.
  `swap_count_blind`: so its counts depend only on what the cut reads, while its records do not.
* `swap_labelled_entropy` (THEOREM): the same for a registration labelled by a classical bit that
  chose a reversible change of the unread part (the signalling engine): the joint record of
  (bit, cut) has the Born entropy, although the bit is in the cut's record (`swap_bit_in_record`).
* `swap_countForm_iff`, `swap_cycleForm` (THEOREM): in every registration ledger, the swap rule
  satisfies the count form exactly when the rule `‖c_a‖²` does, and then the cycle form.
* `cycleForm_not_blind` (THEOREM): there is a rule with `PhaseBlind`, `Relabel`, `Unoccupied`,
  not `UnreadBlind`, that satisfies the cycle form in every registration ledger where the Born
  rule satisfies the count form. So the cycle form does not imply `UnreadBlind`.

**§5. `Unoccupied` and the energy budget.** `ZeroWeight`: an alternative with zero amplitude has
weight zero. `zeroWeight_of_branchPays` (THEOREM): it follows from `BranchPays` (NAMED HYPOTHESIS:
an outcome of positive weight is at least one registration paid from the energy of its own branch,
`ε ‖c_a‖²`) by `TickAction.bits_le_budget` at `E = 0`. `zeroWeight_of_unoccupied` (THEOREM):
`Unoccupied` contains it. `primeRule` (`|c_a|⁴` normalised when the number of alternatives is
prime, `‖c_a‖²` otherwise): `PhaseBlind`, `Relabel`, `Blind`, `ZeroWeight`, not `Unoccupied`, not
the Born weights (`primeRule_*`, THEOREM). So the budget gives `ZeroWeight`, strictly weaker than
`Unoccupied`; `Unoccupied` is what ties registrations with different numbers of alternatives.

Rung: every whole is finite, as in section S.
-/

namespace Unification.Quantum.BlindCycle

open Finset Unification.Quantum.BornFromHeat

/-! ## §1. Ledgers and the cycle form -/

/-- A ledger: states with an entropy `S` (nats) and the allowed steps `x ⟶ y`, each exporting a
heat `q` (in units of `k_B T`) to the one bath. -/
structure Ledger (X : Type*) where
  /-- The entropy of a state. -/
  S : X → ℝ
  /-- `step x y q`: the ledger allows a step from `x` to `y` exporting heat `q`. -/
  step : X → X → ℝ → Prop

variable {X : Type*}

/-- A run of steps from `x` to `y` exporting total heat `Q`. -/
inductive Run (L : Ledger X) : X → X → ℝ → Prop
  | nil (x : X) : Run L x x 0
  | cons {x y z : X} {q Q : ℝ} : L.step x y q → Run L y z Q → Run L x z (q + Q)

/-- THE CYCLE FORM (Kelvin). No closed run exports net negative heat to the bath. -/
def CycleForm (L : Ledger X) : Prop := ∀ x Q, Run L x x Q → 0 ≤ Q

/-- Every step exports at least the entropy it removes from the states (Clausius per step). -/
def StepClausius (L : Ledger X) : Prop := ∀ x y q, L.step x y q → L.S x - L.S y ≤ q

/-- The step from `x` to `y` can be undone at its floor: a run back exporting at most
`S y − S x`. -/
def Reversal (L : Ledger X) (x y : X) : Prop := ∃ Q, Run L y x Q ∧ Q ≤ L.S y - L.S x

theorem run_clausius {L : Ledger X} (h : StepClausius L) {x y : X} {Q : ℝ} (r : Run L x y Q) :
    L.S x - L.S y ≤ Q := by
  induction r with
  | nil x => simp
  | cons hs _ ih => have := h _ _ _ hs; linarith

/-- THEOREM. Per-step Clausius against one entropy gives the cycle form. -/
theorem cycleForm_of_stepClausius {L : Ledger X} (h : StepClausius L) : CycleForm L := by
  intro x Q r
  have := run_clausius h r
  simpa using this

theorem run_append {L : Ledger X} {x y z : X} {Q Q' : ℝ} (r : Run L x y Q) (r' : Run L y z Q') :
    Run L x z (Q + Q') := by
  induction r with
  | nil x => simpa using r'
  | cons hs _ ih => rw [add_assoc]; exact Run.cons hs (ih r')

/-- THEOREM. The cycle form gives Clausius for every step that can be undone at its floor. -/
theorem stepClausius_of_cycleForm {L : Ledger X} (hC : CycleForm L) {x y : X} {q : ℝ}
    (hs : L.step x y q) (hR : Reversal L x y) : L.S x - L.S y ≤ q := by
  obtain ⟨Q, r, hQ⟩ := hR
  have := hC x (q + Q) (Run.cons hs r)
  linarith

/-- THEOREM. A step exporting less than the entropy it removes, undone at its floor, is a closed
run with negative heat. -/
theorem negative_cycle {L : Ledger X} {x y : X} {q : ℝ} (hs : L.step x y q)
    (hq : q < L.S x - L.S y) (hR : Reversal L x y) : ∃ Q < 0, Run L x x Q := by
  obtain ⟨Q, r, hQ⟩ := hR
  exact ⟨q + Q, by linarith, Run.cons hs r⟩

/-- The ledger of the library's thermodynamic processes on a memory `Ω` with one bath: a step is
a `Landauer.ThermodynamicProcess` from `μ` to `ν` exporting `k_B T q`. -/
noncomputable def landauerLedger (Ω : Type*) [Fintype Ω] (bath : Landauer.ThermalBath) :
    Ledger (Landauer.ProbDist Ω) where
  S := Landauer.shannonEntropy
  step μ ν q := ∃ proc : Landauer.ThermodynamicProcess (Ω := Ω) bath,
    proc.initial = μ ∧ proc.final = ν ∧ proc.heat = bath.kT * q

theorem landauerLedger_clausius (Ω : Type*) [Fintype Ω] (bath : Landauer.ThermalBath) :
    StepClausius (landauerLedger Ω bath) := by
  rintro μ ν q ⟨proc, hi, hf, hq⟩
  have h := Landauer.heat_ge_of_second_law proc
  rw [hi, hf, hq] at h
  exact le_of_mul_le_mul_left h (Landauer.ThermalBath.kT_pos bath)

/-- THEOREM (formalisation of the standard step from Clausius to Kelvin). No chain of the
library's thermodynamic processes with one bath, returning the memory to its start, exports net
negative heat. -/
theorem landauerLedger_cycleForm (Ω : Type*) [Fintype Ω] (bath : Landauer.ThermalBath) :
    CycleForm (landauerLedger Ω bath) :=
  cycleForm_of_stepClausius (landauerLedger_clausius Ω bath)

/-! ## §2. The registration ledger of a weight rule -/

/-- Shannon entropy (nats) of a weight vector. -/
noncomputable def H {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- A registration ledger on the whole `ι × κ`: states include the cut reading `ι` of each whole
and each record of `ι`; the entropy of a cut is a function `σ` of the state it reads (granted:
the cut's thermodynamic state is fixed by what it reads), that of a record its Shannon entropy.
`other` are the steps that are not registrations (reversible changes, Landauer processes,
preparations), whatever they are. -/
structure RegLedger (ι κ : Type) [Fintype ι] [Fintype κ] where
  /-- States. -/
  X : Type
  /-- Entropy. -/
  S : X → ℝ
  /-- The steps that are not registrations. -/
  other : X → X → ℝ → Prop
  /-- The cut reading `ι` of the whole `Ψ`. -/
  cut : (ι × κ → ℂ) → X
  /-- A record of `ι` with weights `p`. -/
  record : (ι → ℝ) → X
  /-- The entropy of a cut as a function of the state it reads. -/
  σ : (ι → ι → ℂ) → ℝ
  S_cut : ∀ Ψ, S (cut Ψ) = σ (reduced Ψ)
  S_record : ∀ p, S (record p) = H p

namespace RegLedger

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The ledger with the registrations of the rule `R`: from the cut of a whole `Ψ` to the record
`marginal R Ψ`, exporting the entropy the registration produces. -/
def toLedger (L : RegLedger ι κ) (R : WeightRule) : Ledger L.X where
  S := L.S
  step x y q := L.other x y q ∨ ∃ Ψ, IsState Ψ ∧ x = L.cut Ψ ∧ y = L.record (marginal R Ψ) ∧
    q = H (marginal R Ψ) - L.σ (reduced Ψ)

/-- The other steps obey Clausius. -/
def OtherClausius (L : RegLedger ι κ) : Prop := ∀ x y q, L.other x y q → L.S x - L.S y ≤ q

/-- THE COUNT FORM: no registration of a cut lowers its count below the entropy of the state it
read. -/
def CountForm (L : RegLedger ι κ) (R : WeightRule) : Prop :=
  ∀ Ψ : ι × κ → ℂ, IsState Ψ → L.σ (reduced Ψ) ≤ H (marginal R Ψ)

/-- NAMED HYPOTHESIS. Every registration of `R` can be undone at its floor. -/
def Restorable (L : RegLedger ι κ) (R : WeightRule) : Prop :=
  ∀ Ψ : ι × κ → ℂ, IsState Ψ → Reversal (L.toLedger R) (L.cut Ψ) (L.record (marginal R Ψ))

theorem stepClausius_of_countForm {L : RegLedger ι κ} {R : WeightRule} (ho : L.OtherClausius)
    (hc : L.CountForm R) : StepClausius (L.toLedger R) := by
  rintro x y q (h | ⟨Ψ, hΨ, rfl, rfl, rfl⟩)
  · exact ho x y q h
  · show L.S _ - L.S _ ≤ _
    rw [L.S_cut, L.S_record]
    have := hc Ψ hΨ
    linarith

/-- THEOREM. The count form, with Clausius for the other steps, gives the cycle form. -/
theorem cycleForm_of_countForm {L : RegLedger ι κ} {R : WeightRule} (ho : L.OtherClausius)
    (hc : L.CountForm R) : CycleForm (L.toLedger R) :=
  cycleForm_of_stepClausius (stepClausius_of_countForm ho hc)

/-- THEOREM. The cycle form gives the count form when the registrations can be undone at their
floor. -/
theorem countForm_of_cycleForm {L : RegLedger ι κ} {R : WeightRule}
    (hC : CycleForm (L.toLedger R)) (hR : L.Restorable R) : L.CountForm R := by
  intro Ψ hΨ
  have h := stepClausius_of_cycleForm hC (Or.inr ⟨Ψ, hΨ, rfl, rfl, rfl⟩) (hR Ψ hΨ)
  change L.S _ - L.S _ ≤ _ at h
  rw [L.S_cut, L.S_record] at h
  linarith

theorem cycleForm_iff_countForm {L : RegLedger ι κ} {R : WeightRule} (ho : L.OtherClausius)
    (hR : L.Restorable R) : CycleForm (L.toLedger R) ↔ L.CountForm R :=
  ⟨fun h => countForm_of_cycleForm h hR, cycleForm_of_countForm ho⟩

end RegLedger

/-! ## §3. The witness ledger and the engines -/

/-- The entropy of the diagonal of a cut's state: the record a registration with the weights
`ρ_ii` would leave. For a diagonal state it is the von Neumann entropy. -/
noncomputable def diagEntropy {ι : Type} [Fintype ι] (ρ : ι → ι → ℂ) : ℝ :=
  H (fun i => (ρ i i).re)

/-- The witness ledger on `ι × κ`: states are wholes (their cuts) and records; `σ` is the entropy
of the diagonal; the other steps prepare any whole from any record at the floor. -/
noncomputable def witnessLedger (ι κ : Type) [Fintype ι] [Fintype κ] : RegLedger ι κ where
  X := (ι × κ → ℂ) ⊕ (ι → ℝ)
  S := Sum.elim (fun Ψ => diagEntropy (reduced Ψ)) H
  other x y q := ∃ p Ψ, x = Sum.inr p ∧ y = Sum.inl Ψ ∧ q = H p - diagEntropy (reduced Ψ)
  cut := Sum.inl
  record := Sum.inr
  σ := diagEntropy
  S_cut _ := rfl
  S_record _ := rfl

theorem witness_otherClausius (ι κ : Type) [Fintype ι] [Fintype κ] :
    (witnessLedger ι κ).OtherClausius := by
  rintro x y q ⟨p, Ψ, rfl, rfl, rfl⟩
  simp [witnessLedger]

theorem witness_restorable (ι κ : Type) [Fintype ι] [Fintype κ] (R : WeightRule) :
    (witnessLedger ι κ).Restorable R := by
  intro Ψ _
  refine ⟨H (marginal R Ψ) - diagEntropy (reduced Ψ), ?_, ?_⟩
  · have := Run.cons (L := (witnessLedger ι κ).toLedger R)
      (Or.inl ⟨marginal R Ψ, Ψ, rfl, rfl, rfl⟩) (Run.nil _)
    simpa [witnessLedger] using this
  · simp [witnessLedger, RegLedger.toLedger]

/-- THEOREM. In the witness ledger the cycle form is the count form. -/
theorem witness_cycleForm_iff (ι κ : Type) [Fintype ι] [Fintype κ] (R : WeightRule) :
    CycleForm ((witnessLedger ι κ).toLedger R) ↔ (witnessLedger ι κ).CountForm R :=
  RegLedger.cycleForm_iff_countForm (witness_otherClausius ι κ) (witness_restorable ι κ R)

theorem H_born {ι κ : Type} [Fintype ι] [Fintype κ] (Ψ : ι × κ → ℂ) :
    H (marginal bornRule Ψ) = diagEntropy (reduced Ψ) := by
  unfold diagEntropy
  congr 1
  funext i
  exact marginal_bornRule Ψ i

/-- THEOREM. The rule `‖c_a‖²` satisfies the cycle form in the witness ledger. -/
theorem born_witness_cycleForm (ι κ : Type) [Fintype ι] [Fintype κ] :
    CycleForm ((witnessLedger ι κ).toLedger bornRule) := by
  rw [witness_cycleForm_iff]
  intro Ψ _
  exact (H_born Ψ).ge

theorem marginal_sum (R : WeightRule) {ι κ : Type} [Fintype ι] [Fintype κ] {Ψ : ι × κ → ℂ}
    (hΨ : IsState Ψ) : ∑ i, marginal R Ψ i = 1 := by
  have := R.sum_one (ι × κ) Ψ hΨ
  rw [Fintype.sum_prod_type] at this
  exact this

theorem H_fin2 (p : Fin 2 → ℝ) (h : p 0 + p 1 = 1) : H p = Real.binEntropy (p 0) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, H, Fin.sum_univ_two,
    show 1 - p 0 = p 1 by linarith]

theorem diagEntropy_Ψ4 : diagEntropy (reduced Ψ4) = Real.binEntropy (9 / 25) := by
  rw [diagEntropy, H_fin2]
  · simp [Ψ4_reduced]
  · simp [Ψ4_reduced]; norm_num

theorem diagEntropy_Ψ1 : diagEntropy (reduced Ψ1) = Real.binEntropy (16 / 25) := by
  rw [diagEntropy, H_fin2]
  · simp [Ψ1_reduced]
  · simp [Ψ1_reduced]; norm_num

/-- THEOREM (engine, `k = 4`). In the witness ledger the power rule `k = 4` has a closed run from
the cut of `Ψ4` back to it with negative heat: register (the count falls from `h(9/25)` to
`h(81/337)`), then prepare `Ψ4` again at the floor. -/
theorem power_four_engine :
    ∃ Q < 0, Run ((witnessLedger (Fin 2) (Fin 2)).toLedger (powerRule 4))
      (Sum.inl Ψ4) (Sum.inl Ψ4) Q := by
  obtain ⟨h0, hlt⟩ := power_four_lowers_count
  have hH : H (marginal (powerRule 4) Ψ4) = Real.binEntropy (81 / 337) := by
    rw [H_fin2, h0]
    have := marginal_sum (powerRule 4) Ψ4_state
    rwa [Fin.sum_univ_two] at this
  refine negative_cycle (L := (witnessLedger (Fin 2) (Fin 2)).toLedger (powerRule 4))
    (x := Sum.inl Ψ4) (y := Sum.inr (marginal (powerRule 4) Ψ4))
    (Or.inr ⟨Ψ4, Ψ4_state, rfl, rfl, rfl⟩) ?_ (witness_restorable _ _ _ Ψ4 Ψ4_state)
  show _ < diagEntropy (reduced Ψ4) - H (marginal (powerRule 4) Ψ4)
  simp only [witnessLedger, hH, diagEntropy_Ψ4]
  linarith

/-- THEOREM (engine, `k = 1`). The same on `Ψ1` for the power rule `k = 1`. -/
theorem power_one_engine :
    ∃ Q < 0, Run ((witnessLedger (Fin 2) (Fin 3)).toLedger (powerRule 1))
      (Sum.inl Ψ1) (Sum.inl Ψ1) Q := by
  obtain ⟨h0, hlt⟩ := power_one_lowers_count
  have hH : H (marginal (powerRule 1) Ψ1) = Real.binEntropy (28 / 43) := by
    rw [H_fin2, h0]
    have := marginal_sum (powerRule 1) Ψ1_state
    rwa [Fin.sum_univ_two] at this
  refine negative_cycle (L := (witnessLedger (Fin 2) (Fin 3)).toLedger (powerRule 1))
    (x := Sum.inl Ψ1) (y := Sum.inr (marginal (powerRule 1) Ψ1))
    (Or.inr ⟨Ψ1, Ψ1_state, rfl, rfl, rfl⟩) ?_ (witness_restorable _ _ _ Ψ1 Ψ1_state)
  show _ < diagEntropy (reduced Ψ1) - H (marginal (powerRule 1) Ψ1)
  simp only [witnessLedger, hH, diagEntropy_Ψ1]
  linarith

/-- The record of the read qubit of `Ψ4` under the power rule `k`. -/
theorem marginal_power_Ψ4 (k : ℝ) (hk : k ≠ 0) :
    marginal (powerRule k) Ψ4 0 =
      (9 / 25 : ℝ) ^ (k / 2) / ((9 / 25 : ℝ) ^ (k / 2) + (16 / 25 : ℝ) ^ (k / 2)) := by
  have hs : k / 2 ≠ 0 := by intro h; apply hk; linarith
  have z : ((0 : ℝ) ^ 2) ^ (k / 2) = 0 := by rw [sq, mul_zero, Real.zero_rpow hs]
  simp only [powerRule, marginal_fRule, Fintype.sum_prod_type, Fin.sum_univ_two, Ψ4, nsq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [z]
  norm_num

/-- THEOREM. Every power rule with `k > 2` violates the cycle form in the witness ledger: on
`Ψ4` the record is more concentrated than the diagonal the cut held. -/
theorem power_gt_two_not_cycleForm {k : ℝ} (hk : 2 < k) :
    ¬ CycleForm ((witnessLedger (Fin 2) (Fin 2)).toLedger (powerRule k)) := by
  rw [witness_cycleForm_iff]
  intro h
  have hc := h Ψ4 Ψ4_state
  set s := k / 2 with hsdef
  have hs1 : 0 < s - 1 := by rw [hsdef]; linarith
  set A := (9 / 25 : ℝ) ^ s with hA
  set B := (16 / 25 : ℝ) ^ s with hB
  have Ap : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have Bp : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have h0 := marginal_power_Ψ4 k (by linarith)
  have hH : H (marginal (powerRule k) Ψ4) = Real.binEntropy (A / (A + B)) := by
    rw [H_fin2, h0]
    have := marginal_sum (powerRule k) Ψ4_state
    rwa [Fin.sum_univ_two] at this
  have key : 16 * A < 9 * B := by
    have e1 : A = (9 / 25 : ℝ) ^ (s - 1) * (9 / 25) := by
      rw [← Real.rpow_add_one (by norm_num), sub_add_cancel, hA]
    have e2 : B = (16 / 25 : ℝ) ^ (s - 1) * (16 / 25) := by
      rw [← Real.rpow_add_one (by norm_num), sub_add_cancel, hB]
    have := Real.rpow_lt_rpow (x := 9 / 25) (y := 16 / 25) (by norm_num) (by norm_num) hs1
    rw [e1, e2]; nlinarith
  have hlt : A / (A + B) < 9 / 25 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hlow : Real.binEntropy (A / (A + B)) < Real.binEntropy (9 / 25) := by
    apply Real.binEntropy_strictMonoOn
    · exact ⟨by positivity, by linarith⟩
    · constructor <;> norm_num
    · exact hlt
  change diagEntropy (reduced Ψ4) ≤ _ at hc
  rw [hH, diagEntropy_Ψ4] at hc
  linarith

/-! ## §4. The swap rule -/

open Classical in
/-- The swap rule's weight: when exactly two alternatives are occupied, each of them gets the
branch weight of the other, `1 − ‖c_a‖²`; otherwise `‖c_a‖²`. -/
noncomputable def swapWeight {α : Type} [Fintype α] (c : α → ℂ) (a : α) : ℝ :=
  if {b | c b ≠ 0}.ncard = 2 ∧ c a ≠ 0 then 1 - ‖c a‖ ^ 2 else ‖c a‖ ^ 2

theorem norm_sq_le_one {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) (a : α) :
    ‖c a‖ ^ 2 ≤ 1 := by
  rw [← hc]
  exact Finset.single_le_sum (f := fun b => ‖c b‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ a)

/-- A function vanishing off `{u, v}` sums over the fibres of `π` to its two values. -/
theorem push_pair {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (π : α → β)
    (f : α → ℝ) {u v : α} (huv : u ≠ v) (hf : ∀ a, a ≠ u → a ≠ v → f a = 0) (b : β) :
    push π f b = (if π u = b then f u else 0) + (if π v = b then f v else 0) := by
  unfold push
  rw [← Finset.sum_pair (f := fun a => if π a = b then f a else 0) huv]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  simp [hf a ha.1 ha.2]

theorem sum_pair_of_support {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) {u v : α}
    (huv : u ≠ v) (hf : ∀ a, a ≠ u → a ≠ v → f a = 0) : ∑ a, f a = f u + f v := by
  rw [← Finset.sum_pair huv]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro a _ ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact hf a ha.1 ha.2

/-- With exactly two occupied alternatives `u, v`, the swap rule is the rule `‖c_a‖²` read
through the transposition of `u` and `v`. -/
theorem swapWeight_two {α : Type} [Fintype α] [DecidableEq α] {c : α → ℂ} (hc : IsState c)
    {u v : α} (huv : u ≠ v) (hs : {b | c b ≠ 0} = {u, v}) :
    swapWeight c = fun a => ‖c (Equiv.swap u v a)‖ ^ 2 := by
  have hz : ∀ a, a ≠ u → a ≠ v → c a = 0 := by
    intro a hu hv
    by_contra h
    have : a ∈ ({b | c b ≠ 0} : Set α) := h
    rw [hs] at this
    rcases this with h1 | h1
    · exact hu h1
    · exact hv h1
  have hcu : c u ≠ 0 := by
    have : u ∈ ({u, v} : Set α) := Or.inl rfl
    rw [← hs] at this; exact this
  have hcv : c v ≠ 0 := by
    have : v ∈ ({u, v} : Set α) := Or.inr rfl
    rw [← hs] at this; exact this
  have hsum : ‖c u‖ ^ 2 + ‖c v‖ ^ 2 = 1 := by
    rw [← hc, sum_pair_of_support (fun a => ‖c a‖ ^ 2) huv (fun a h1 h2 => by simp [hz a h1 h2])]
  have hn : ({b | c b ≠ 0} : Set α).ncard = 2 := by rw [hs]; exact Set.ncard_pair huv
  funext a
  unfold swapWeight
  by_cases hau : a = u
  · subst hau
    rw [Equiv.swap_apply_left]
    split_ifs with h
    · linarith
    · exact absurd ⟨hn, hcu⟩ h
  by_cases hav : a = v
  · subst hav
    rw [Equiv.swap_apply_right]
    split_ifs with h
    · linarith
    · exact absurd ⟨hn, hcv⟩ h
  rw [Equiv.swap_apply_of_ne_of_ne hau hav]
  split_ifs with h
  · exact absurd (hz a hau hav) h.2
  · rfl

theorem swapWeight_not_two {α : Type} [Fintype α] {c : α → ℂ}
    (hn : ({b | c b ≠ 0} : Set α).ncard ≠ 2) : swapWeight c = fun a => ‖c a‖ ^ 2 := by
  funext a
  unfold swapWeight
  split_ifs with h
  · exact absurd h.1 hn
  · rfl

theorem swapWeight_sum {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) :
    ∑ a, swapWeight c a = 1 := by
  classical
  by_cases hn : ({b | c b ≠ 0} : Set α).ncard = 2
  · obtain ⟨u, v, huv, hs⟩ := Set.ncard_eq_two.1 hn
    rw [swapWeight_two hc huv hs]
    rw [Equiv.sum_comp (Equiv.swap u v) (fun a => ‖c a‖ ^ 2)]
    exact hc
  · rw [swapWeight_not_two hn]; exact hc

/-- The swap rule. -/
noncomputable def swapRule : WeightRule where
  weight := fun _ _ c a => swapWeight c a
  nonneg := by
    intro α _ c hc a
    unfold swapWeight
    split_ifs
    · linarith [norm_sq_le_one hc a]
    · positivity
  sum_one := fun _ _ _ hc => swapWeight_sum hc

theorem support_mul {α : Type} {c u : α → ℂ} (hu : ∀ a, ‖u a‖ = 1) :
    {b | u b * c b ≠ 0} = {b | c b ≠ 0} := by
  ext b
  have : u b ≠ 0 := by intro h; have := hu b; rw [h, norm_zero] at this; norm_num at this
  simp [this]

theorem swapRule_phaseBlind : PhaseBlind swapRule := by
  intro α _ c u hu _
  funext a
  show swapWeight _ a = swapWeight c a
  unfold swapWeight
  rw [support_mul hu]
  have h1 : ‖u a * c a‖ = ‖c a‖ := by rw [norm_mul, hu a, one_mul]
  have h2 : (u a * c a ≠ 0) ↔ (c a ≠ 0) := by
    rw [← norm_ne_zero_iff, h1, norm_ne_zero_iff]
  simp only [h1, h2]

theorem swapRule_relabel : Relabel swapRule := by
  intro α β _ _ e c _
  funext b
  show swapWeight (c ∘ e) b = swapWeight c (e b)
  unfold swapWeight
  have : ({x | (c ∘ e) x ≠ 0} : Set β) = e ⁻¹' {a | c a ≠ 0} := rfl
  rw [this, Set.ncard_preimage_of_injective_subset_range e.injective (by simp)]
  rfl

theorem swapRule_unoccupied : Unoccupied swapRule := by
  intro α β _ _ c _ a
  show swapWeight (Sum.elim c 0) (Sum.inl a) = swapWeight c a
  unfold swapWeight
  have : ({x | Sum.elim c (0 : β → ℂ) x ≠ 0} : Set (α ⊕ β)) = Sum.inl '' {a | c a ≠ 0} := by
    ext x
    cases x with
    | inl a => simp
    | inr b => simp
  rw [this, Set.ncard_image_of_injective _ Sum.inl_injective]
  rfl

/-- THEOREM. For every whole and every coarse-graining `π` of its registration, the swap rule's
record is a permutation of the record of the rule `‖c_a‖²`. -/
theorem swap_push_perm {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (π : α → β)
    {c : α → ℂ} (hc : IsState c) :
    ∃ e : β ≃ β, ∀ b, push π (swapWeight c) b = push π (fun a => ‖c a‖ ^ 2) (e b) := by
  classical
  by_cases hn : ({b | c b ≠ 0} : Set α).ncard = 2
  · obtain ⟨u, v, huv, hs⟩ := Set.ncard_eq_two.1 hn
    have hz : ∀ a, a ≠ u → a ≠ v → c a = 0 := by
      intro a hu hv
      by_contra h
      have : a ∈ ({b | c b ≠ 0} : Set α) := h
      rw [hs] at this
      rcases this with h1 | h1
      · exact hu h1
      · exact hv h1
    refine ⟨Equiv.swap (π u) (π v), fun b => ?_⟩
    rw [swapWeight_two hc huv hs]
    have f0 : ∀ a, a ≠ u → a ≠ v → ‖c (Equiv.swap u v a)‖ ^ 2 = 0 := by
      intro a h1 h2; rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hz a h1 h2]; simp
    have g0 : ∀ a, a ≠ u → a ≠ v → ‖c a‖ ^ 2 = 0 := by
      intro a h1 h2; rw [hz a h1 h2]; simp
    rw [push_pair π _ huv f0, push_pair π _ huv g0, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    have k1 : (π u = Equiv.swap (π u) (π v) b) ↔ (π v = b) := by
      rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
    have k2 : (π v = Equiv.swap (π u) (π v) b) ↔ (π u = b) := by
      rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
    simp only [k1, k2]
    ring
  · exact ⟨Equiv.refl β, fun b => by rw [swapWeight_not_two hn]; rfl⟩

theorem marginal_eq_push (R : WeightRule) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Ψ : ι × κ → ℂ) (i : ι) : marginal R Ψ i = push Prod.fst (R.weight (ι × κ) Ψ) i := by
  unfold marginal push
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- THEOREM. The record of every cut under the swap rule is a permutation of its Born record. -/
theorem swap_marginal_perm {ι κ : Type} [Fintype ι] [Fintype κ] {Ψ : ι × κ → ℂ}
    (hΨ : IsState Ψ) : ∃ e : ι ≃ ι, marginal swapRule Ψ = marginal bornRule Ψ ∘ e := by
  classical
  obtain ⟨e, he⟩ := swap_push_perm Prod.fst hΨ
  refine ⟨e, funext fun i => ?_⟩
  rw [marginal_eq_push, Function.comp_apply, marginal_eq_push]
  exact he i

/-- THEOREM. Every symmetric function of a cut's record (its Shannon entropy, any count) takes
the Born value under the swap rule. -/
theorem swap_sum {ι κ : Type} [Fintype ι] [Fintype κ] {Ψ : ι × κ → ℂ} (hΨ : IsState Ψ)
    (φ : ℝ → ℝ) : ∑ i, φ (marginal swapRule Ψ i) = ∑ i, φ (marginal bornRule Ψ i) := by
  obtain ⟨e, he⟩ := swap_marginal_perm hΨ
  rw [he]
  exact Equiv.sum_comp e (fun i => φ (marginal bornRule Ψ i))

theorem swap_entropy {ι κ : Type} [Fintype ι] [Fintype κ] {Ψ : ι × κ → ℂ} (hΨ : IsState Ψ) :
    H (marginal swapRule Ψ) = H (marginal bornRule Ψ) :=
  swap_sum hΨ Real.negMulLog

/-- THEOREM. The swap rule's counts are blind: two wholes in which the cut reads the same state
give records of equal entropy. Its records are not blind (`swap_not_blind`). -/
theorem swap_count_blind {ι κ : Type} [Fintype ι] [Fintype κ] {Ψ Φ : ι × κ → ℂ}
    (hΨ : IsState Ψ) (hΦ : IsState Φ) (h : reduced Ψ = reduced Φ) :
    H (marginal swapRule Ψ) = H (marginal swapRule Φ) := by
  rw [swap_entropy hΨ, swap_entropy hΦ, H_born, H_born, h]

/-- THEOREM (the signalling engine). A classical label `b` (Alice's memory, weights `μ`)
chooses the whole `Ψ b` (a reversible change of the unread part). The joint record of label and
cut has the same entropy under the swap rule as under the rule `‖c_a‖²`. -/
theorem swap_labelled_entropy {β ι κ : Type} [Fintype β] [Fintype ι] [Fintype κ] (μ : β → ℝ)
    {Ψ : β → ι × κ → ℂ} (hΨ : ∀ b, IsState (Ψ b)) :
    H (fun x : β × ι => μ x.1 * marginal swapRule (Ψ x.1) x.2) =
      H (fun x : β × ι => μ x.1 * marginal bornRule (Ψ x.1) x.2) := by
  choose e he using fun b => swap_marginal_perm (hΨ b)
  let E : β × ι ≃ β × ι := Equiv.prodShear (Equiv.refl β) e
  have hE : (fun x : β × ι => μ x.1 * marginal swapRule (Ψ x.1) x.2) =
      (fun x : β × ι => μ x.1 * marginal bornRule (Ψ x.1) x.2) ∘ E := by
    funext x
    simp only [Function.comp_apply, E, Equiv.prodShear_apply, Equiv.refl_apply, he x.1]
  unfold H
  rw [hE]
  exact Equiv.sum_comp E (fun x => Real.negMulLog (μ x.1 * marginal bornRule (Ψ x.1) x.2))

/-- THEOREM. In every registration ledger the swap rule satisfies the count form exactly when the
rule `‖c_a‖²` does. -/
theorem swap_countForm_iff {ι κ : Type} [Fintype ι] [Fintype κ] (L : RegLedger ι κ) :
    L.CountForm swapRule ↔ L.CountForm bornRule := by
  constructor
  · intro h Ψ hΨ; rw [← swap_entropy hΨ]; exact h Ψ hΨ
  · intro h Ψ hΨ; rw [swap_entropy hΨ]; exact h Ψ hΨ

/-- THEOREM. In every registration ledger whose other steps obey Clausius and in which the rule
`‖c_a‖²` satisfies the count form, the swap rule satisfies the cycle form. -/
theorem swap_cycleForm {ι κ : Type} [Fintype ι] [Fintype κ] (L : RegLedger ι κ)
    (ho : L.OtherClausius) (hb : L.CountForm bornRule) : CycleForm (L.toLedger swapRule) :=
  RegLedger.cycleForm_of_countForm ho ((swap_countForm_iff L).2 hb)

/-- THEOREM. If the Born registrations of a ledger satisfy the cycle form and can be undone at
their floor, the swap rule satisfies the cycle form there too. -/
theorem swap_cycleForm_of_born {ι κ : Type} [Fintype ι] [Fintype κ] (L : RegLedger ι κ)
    (ho : L.OtherClausius) (hC : CycleForm (L.toLedger bornRule))
    (hR : L.Restorable bornRule) : CycleForm (L.toLedger swapRule) :=
  swap_cycleForm L ho (RegLedger.countForm_of_cycleForm hC hR)

theorem swap_witness_cycleForm (ι κ : Type) [Fintype ι] [Fintype κ] :
    CycleForm ((witnessLedger ι κ).toLedger swapRule) :=
  swap_cycleForm _ (witness_otherClausius ι κ) fun Ψ _ => (H_born Ψ).ge

/-- `Ψ4` after the reflection `Hw` of the unread qubit: all four alternatives occupied. -/
noncomputable def Φ4 : Fin 2 × Fin 2 → ℂ :=
  fun x => ((![![9 / 25, 12 / 25], ![16 / 25, -12 / 25]] x.1 x.2 : ℝ) : ℂ)

theorem witness4_step : unread Hw Ψ4 = Φ4 := by
  funext x
  rcases x with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [unread, Hw, Ψ4, Φ4, Fin.sum_univ_two] <;> norm_num

theorem Ψ4_support : ({b | Ψ4 b ≠ 0} : Set (Fin 2 × Fin 2)) = {(0, 0), (1, 1)} := by
  ext x
  rcases x with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [Ψ4]

theorem Φ4_support : ({b | Φ4 b ≠ 0} : Set (Fin 2 × Fin 2)) = Set.univ := by
  ext x
  rcases x with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [Φ4]

/-- THEOREM (the signal). The cut reading the first qubit holds the same state before and after
the reflection `Hw` of the unread qubit, and its swap-rule record flips from `16/25` to `9/25`. -/
theorem swap_signal :
    reduced Ψ4 = reduced (unread Hw Ψ4) ∧ marginal swapRule Ψ4 0 = 16 / 25 ∧
      marginal swapRule (unread Hw Ψ4) 0 = 9 / 25 := by
  refine ⟨(reduced_unread Hw Hw_unitary Ψ4).symm, ?_, ?_⟩
  · have h2 : ({b | Ψ4 b ≠ 0} : Set (Fin 2 × Fin 2)).ncard = 2 := by
      rw [Ψ4_support]; exact Set.ncard_pair (by decide)
    show ∑ k, swapWeight Ψ4 (0, k) = 16 / 25
    unfold swapWeight
    simp only [h2, Fin.sum_univ_two, true_and]
    simp [Ψ4]
    norm_num
  · rw [witness4_step]
    have h4 : ({b | Φ4 b ≠ 0} : Set (Fin 2 × Fin 2)).ncard ≠ 2 := by
      rw [Φ4_support, Set.ncard_univ, Nat.card_eq_fintype_card]; simp
    show ∑ k, swapWeight Φ4 (0, k) = 9 / 25
    rw [swapWeight_not_two h4]
    simp [Φ4, Fin.sum_univ_two]
    norm_num

/-- THEOREM. The swap rule violates `UnreadBlind`, so it violates `Blind`. -/
theorem swap_not_unreadBlind : ¬ UnreadBlind swapRule := by
  intro h
  have := h (Fin 2) (Fin 2) Hw Hw_unitary Ψ4 Ψ4_state 0
  rw [swap_signal.2.1, swap_signal.2.2] at this
  norm_num at this

theorem swap_not_blind : ¬ Blind swapRule :=
  fun h => swap_not_unreadBlind (blind_unreadBlind h)

/-- THEOREM (the bit is in the record). With Alice's uniform bit choosing `Ψ4` or `Hw Ψ4`, the
cut's record averaged over the bit has entropy `ln 2`, above the entropy `h(9/25)` of the record
given the bit: the mutual information of bit and record is `ln 2 − h(9/25) > 0`. Under the rule
`‖c_a‖²` it is zero (`bornRule_blind`). -/
theorem swap_bit_in_record :
    (marginal swapRule Ψ4 0 + marginal swapRule (unread Hw Ψ4) 0) / 2 = 1 / 2 ∧
      Real.binEntropy (9 / 25) < Real.log 2 := by
  refine ⟨by rw [swap_signal.2.1, swap_signal.2.2]; norm_num, ?_⟩
  rw [Real.binEntropy_lt_log_two]; norm_num

/-- THEOREM (the cycle form does not give blindness). There is a weight rule with `PhaseBlind`,
`Relabel` and `Unoccupied` that violates `UnreadBlind` and satisfies the cycle form in every
registration ledger whose other steps obey Clausius and in which the rule `‖c_a‖²` satisfies the
count form. -/
theorem cycleForm_not_blind :
    ∃ R : WeightRule, PhaseBlind R ∧ Relabel R ∧ Unoccupied R ∧ ¬ UnreadBlind R ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (L : RegLedger ι κ), L.OtherClausius →
        L.CountForm bornRule → CycleForm (L.toLedger R) :=
  ⟨swapRule, swapRule_phaseBlind, swapRule_relabel, swapRule_unoccupied, swap_not_unreadBlind,
    fun _ _ _ _ L ho hb => swap_cycleForm L ho hb⟩

/-! ## §5. `Unoccupied` and the energy budget -/

/-- An alternative with zero amplitude has weight zero. -/
def ZeroWeight (R : WeightRule) : Prop :=
  ∀ (α : Type) [Fintype α] (c : α → ℂ), IsState c → ∀ a, c a = 0 → R.weight α c a = 0

/-- NAMED HYPOTHESIS. An outcome of positive weight is at least one registration (one tick of a
`RegistrationHeat` ledger) whose heat is drawn from the energy of its own branch, `ε ‖c_a‖²`. -/
def BranchPays (R : WeightRule) (ε : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (c : α → ℂ), IsState c → ∀ a, 0 < R.weight α c a →
    ∃ (P : Type) (_ : Preorder P) (L : RegistrationCore.RegistrationHeat P) (p q : P),
      p ≤ q ∧ 1 ≤ L.count.elapsed p q ∧ L.heat q - L.heat p ≤ ε * ‖c a‖ ^ 2

/-- THEOREM. If every outcome is paid from its own branch, an alternative with no amplitude (no
energy) is never registered: `TickAction.bits_le_budget` at `E = 0`. -/
theorem zeroWeight_of_branchPays {R : WeightRule} {ε : ℝ} (h : BranchPays R ε) :
    ZeroWeight R := by
  intro α _ c hc a ha
  by_contra hne
  have hpos : 0 < R.weight α c a := lt_of_le_of_ne (R.nonneg α c hc a) (Ne.symm hne)
  obtain ⟨P, _, L, p, q, hpq, h1, hE⟩ := h α c hc a hpos
  rw [ha, norm_zero] at hE
  have hb := RegistrationCore.TickAction.bits_le_budget L hpq (E := 0) (by simpa using hE)
  rw [zero_div] at hb
  linarith

/-- THEOREM. `Unoccupied` (with `PhaseBlind` and `Relabel`) contains `ZeroWeight`. -/
theorem zeroWeight_of_unoccupied {R : WeightRule} (hP : PhaseBlind R) (hR : Relabel R)
    (hU : Unoccupied R) : ZeroWeight R := by
  classical
  intro α _ c hc a ha
  rw [weight_eq_W hP hc]
  let p : {x : α // c x ≠ 0} → ℝ := fun x => ‖c x.1‖ ^ 2
  have hp : IsProb p := by
    refine ⟨fun _ => by positivity, ?_⟩
    have hs := Fintype.sum_subtype_add_sum_subtype (fun x => c x ≠ 0) (fun x => ‖c x‖ ^ 2)
    have h0 : ∑ x : {x : α // ¬ c x ≠ 0}, ‖c x.1‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [not_not.1 x.2]; simp
    rw [h0, add_zero] at hs
    rw [← hc, ← hs]
  have hpad := W_pad hR hU (γ := α) Subtype.val Subtype.val_injective hp
    (fun x => ‖c x‖ ^ 2) (fun _ => rfl) (fun y hy => by
      by_contra hne
      exact hy ⟨⟨y, fun h => hne (by rw [h]; simp)⟩, rfl⟩)
  exact hpad.2 a (by rintro ⟨x, rfl⟩; exact x.2 ha)

/-- The rule `|c_a|⁴ / Σ_b |c_b|⁴`. -/
noncomputable def sqRule : WeightRule :=
  fRule (fun x => x ^ 2) (fun x _ => sq_nonneg x) (fun _ hx => pow_pos hx 2)

open Classical in
/-- `|c_a|⁴` normalised when the number of alternatives is prime, `‖c_a‖²` otherwise. -/
noncomputable def primeRule : WeightRule where
  weight := fun α _ c a => if (Fintype.card α).Prime then sqRule.weight α c a else ‖c a‖ ^ 2
  nonneg := by
    intro α _ c hc a
    by_cases hp : (Fintype.card α).Prime
    · simp only [hp, ite_true]; exact sqRule.nonneg α c hc a
    · simp only [hp, ite_false]; positivity
  sum_one := by
    intro α _ c hc
    by_cases hp : (Fintype.card α).Prime
    · simp only [hp, ite_true]; exact sqRule.sum_one α c hc
    · simp only [hp, ite_false]; exact hc

theorem primeRule_prime {α : Type} [Fintype α] (hp : (Fintype.card α).Prime) (c : α → ℂ) :
    primeRule.weight α c = sqRule.weight α c := by
  funext a; simp [primeRule, hp]

theorem primeRule_not_prime {α : Type} [Fintype α] (hp : ¬ (Fintype.card α).Prime)
    (c : α → ℂ) : primeRule.weight α c = bornRule.weight α c := by
  funext a; simp [primeRule, hp, bornRule]

theorem primeRule_phaseBlind : PhaseBlind primeRule := by
  intro α _ c u hu hc
  by_cases hp : (Fintype.card α).Prime
  · rw [primeRule_prime hp, primeRule_prime hp]
    exact fRule_phaseBlind _ _ _ α c u hu hc
  · rw [primeRule_not_prime hp, primeRule_not_prime hp]
    exact bornRule_phaseBlind α c u hu hc

theorem primeRule_relabel : Relabel primeRule := by
  intro α β _ _ e c hc
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e
  by_cases hp : (Fintype.card α).Prime
  · rw [primeRule_prime hp, primeRule_prime (hcard ▸ hp)]
    exact fRule_relabel _ _ _ α β e c hc
  · rw [primeRule_not_prime hp, primeRule_not_prime (by rwa [hcard])]
    exact bornRule_relabel α β e c hc

theorem primeRule_zeroWeight : ZeroWeight primeRule := by
  intro α _ c _ a ha
  by_cases hp : (Fintype.card α).Prime
  · rw [primeRule_prime hp]; simp [sqRule, fRule, ha]
  · rw [primeRule_not_prime hp]; simp [bornRule, ha]

/-- A cut with a single alternative records it with weight one, under any rule. -/
theorem marginal_card_one (R : WeightRule) {ι κ : Type} [Fintype ι] [Fintype κ]
    (h1 : Fintype.card ι = 1) {Ψ : ι × κ → ℂ} (hΨ : IsState Ψ) (i : ι) : marginal R Ψ i = 1 := by
  have hs := marginal_sum R hΨ
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.le
  rwa [Fintype.sum_subsingleton _ i] at hs

/-- With a single unread alternative, `|c|⁴` reads only the diagonal of the cut's state. -/
theorem marginal_sq_card_one {ι κ : Type} [Fintype ι] [Fintype κ] (h1 : Fintype.card κ = 1)
    (Ψ : ι × κ → ℂ) (i : ι) :
    marginal sqRule Ψ i = ((reduced Ψ i i).re) ^ 2 / ∑ j, ((reduced Ψ j j).re) ^ 2 := by
  obtain ⟨k0, hk0⟩ := Fintype.card_eq_one_iff.1 h1
  have d : ∀ j, ‖Ψ (j, k0)‖ ^ 2 = (reduced Ψ j j).re := by
    intro j
    rw [← marginal_bornRule]
    show _ = ∑ k, ‖Ψ (j, k)‖ ^ 2
    rw [Fintype.sum_eq_single k0 (fun k hk => absurd (hk0 k) hk)]
  rw [sqRule, marginal_fRule, Fintype.sum_prod_type]
  simp only [Fintype.sum_eq_single k0 (fun k hk => absurd (hk0 k) hk)] at *
  simp only [d]

/-- THEOREM. The prime rule is blind: a joint registration of two cuts with at least two
alternatives each has a composite number of alternatives and gets the weights `‖c_a‖²`; when one
cut has a single alternative the record is fixed by the diagonal of the state the other reads. -/
theorem primeRule_blind : Blind primeRule := by
  intro ι κ _ _ Ψ Φ hΨ hΦ h i
  by_cases hp : (Fintype.card (ι × κ)).Prime
  · have hm : ∀ Ξ : ι × κ → ℂ, marginal primeRule Ξ i = marginal sqRule Ξ i := by
      intro Ξ; unfold marginal; rw [primeRule_prime hp]
    rw [Fintype.card_prod, Nat.prime_mul_iff] at hp
    rcases hp with ⟨_, hκ⟩ | ⟨_, hι⟩
    · rw [hm, hm, marginal_sq_card_one hκ, marginal_sq_card_one hκ, h]
    · rw [marginal_card_one _ hι hΨ, marginal_card_one _ hι hΦ]
  · have hm : ∀ Ξ : ι × κ → ℂ, marginal primeRule Ξ i = marginal bornRule Ξ i := by
      intro Ξ; unfold marginal; rw [primeRule_not_prime hp]
    rw [hm, hm]
    exact bornRule_blind ι κ Ψ Φ hΨ hΦ h i

/-- The qubit state `(3/5, 4/5)`. -/
noncomputable def c2 : Fin 2 → ℂ := fun i => ((![3 / 5, 4 / 5] i : ℝ) : ℂ)

theorem c2_state : IsState c2 := by
  simp only [IsState, Fin.sum_univ_two, c2, nsq]; norm_num

theorem primeRule_c2 : primeRule.weight (Fin 2) c2 0 = 81 / 337 := by
  rw [primeRule_prime (by simpa using Nat.prime_two)]
  simp only [sqRule, fRule, Fin.sum_univ_two, c2, nsq]
  norm_num

/-- THEOREM. The prime rule does not give the Born weights. -/
theorem primeRule_not_born : primeRule.weight (Fin 2) c2 0 ≠ ‖c2 0‖ ^ 2 := by
  rw [primeRule_c2]; simp only [c2, nsq]; norm_num

/-- THEOREM. The prime rule violates `Unoccupied`: padding the qubit with two empty alternatives
(four alternatives, not prime) changes `81/337` to `9/25`. -/
theorem primeRule_not_unoccupied : ¬ Unoccupied primeRule := by
  intro h
  have h1 := h (Fin 2) (Fin 2) c2 c2_state 0
  rw [primeRule_c2, primeRule_not_prime (by simp; norm_num)] at h1
  simp only [bornRule, Sum.elim_inl, c2, nsq] at h1
  norm_num at h1

/-- THEOREM. `PhaseBlind`, `Relabel`, `Blind` and `ZeroWeight` do not give the Born weights:
the energy budget supplies `ZeroWeight`, and `Unoccupied` is strictly stronger. -/
theorem zeroWeight_not_enough :
    ∃ R : WeightRule, PhaseBlind R ∧ Relabel R ∧ Blind R ∧ ZeroWeight R ∧ ¬ Unoccupied R ∧
      R.weight (Fin 2) c2 0 ≠ ‖c2 0‖ ^ 2 :=
  ⟨primeRule, primeRule_phaseBlind, primeRule_relabel, primeRule_blind, primeRule_zeroWeight,
    primeRule_not_unoccupied, primeRule_not_born⟩

end Unification.Quantum.BlindCycle

#print axioms Unification.Quantum.BlindCycle.run_clausius
#print axioms Unification.Quantum.BlindCycle.cycleForm_of_stepClausius
#print axioms Unification.Quantum.BlindCycle.run_append
#print axioms Unification.Quantum.BlindCycle.stepClausius_of_cycleForm
#print axioms Unification.Quantum.BlindCycle.negative_cycle
#print axioms Unification.Quantum.BlindCycle.landauerLedger_clausius
#print axioms Unification.Quantum.BlindCycle.landauerLedger_cycleForm
#print axioms Unification.Quantum.BlindCycle.RegLedger.stepClausius_of_countForm
#print axioms Unification.Quantum.BlindCycle.RegLedger.cycleForm_of_countForm
#print axioms Unification.Quantum.BlindCycle.RegLedger.countForm_of_cycleForm
#print axioms Unification.Quantum.BlindCycle.RegLedger.cycleForm_iff_countForm
#print axioms Unification.Quantum.BlindCycle.witness_otherClausius
#print axioms Unification.Quantum.BlindCycle.witness_restorable
#print axioms Unification.Quantum.BlindCycle.witness_cycleForm_iff
#print axioms Unification.Quantum.BlindCycle.H_born
#print axioms Unification.Quantum.BlindCycle.born_witness_cycleForm
#print axioms Unification.Quantum.BlindCycle.marginal_sum
#print axioms Unification.Quantum.BlindCycle.H_fin2
#print axioms Unification.Quantum.BlindCycle.diagEntropy_Ψ4
#print axioms Unification.Quantum.BlindCycle.diagEntropy_Ψ1
#print axioms Unification.Quantum.BlindCycle.power_four_engine
#print axioms Unification.Quantum.BlindCycle.power_one_engine
#print axioms Unification.Quantum.BlindCycle.marginal_power_Ψ4
#print axioms Unification.Quantum.BlindCycle.power_gt_two_not_cycleForm
#print axioms Unification.Quantum.BlindCycle.norm_sq_le_one
#print axioms Unification.Quantum.BlindCycle.push_pair
#print axioms Unification.Quantum.BlindCycle.sum_pair_of_support
#print axioms Unification.Quantum.BlindCycle.swapWeight_two
#print axioms Unification.Quantum.BlindCycle.swapWeight_not_two
#print axioms Unification.Quantum.BlindCycle.swapWeight_sum
#print axioms Unification.Quantum.BlindCycle.support_mul
#print axioms Unification.Quantum.BlindCycle.swapRule_phaseBlind
#print axioms Unification.Quantum.BlindCycle.swapRule_relabel
#print axioms Unification.Quantum.BlindCycle.swapRule_unoccupied
#print axioms Unification.Quantum.BlindCycle.swap_push_perm
#print axioms Unification.Quantum.BlindCycle.marginal_eq_push
#print axioms Unification.Quantum.BlindCycle.swap_marginal_perm
#print axioms Unification.Quantum.BlindCycle.swap_sum
#print axioms Unification.Quantum.BlindCycle.swap_entropy
#print axioms Unification.Quantum.BlindCycle.swap_count_blind
#print axioms Unification.Quantum.BlindCycle.swap_labelled_entropy
#print axioms Unification.Quantum.BlindCycle.swap_countForm_iff
#print axioms Unification.Quantum.BlindCycle.swap_cycleForm
#print axioms Unification.Quantum.BlindCycle.swap_cycleForm_of_born
#print axioms Unification.Quantum.BlindCycle.swap_witness_cycleForm
#print axioms Unification.Quantum.BlindCycle.witness4_step
#print axioms Unification.Quantum.BlindCycle.Ψ4_support
#print axioms Unification.Quantum.BlindCycle.Φ4_support
#print axioms Unification.Quantum.BlindCycle.swap_signal
#print axioms Unification.Quantum.BlindCycle.swap_not_unreadBlind
#print axioms Unification.Quantum.BlindCycle.swap_not_blind
#print axioms Unification.Quantum.BlindCycle.swap_bit_in_record
#print axioms Unification.Quantum.BlindCycle.cycleForm_not_blind
#print axioms Unification.Quantum.BlindCycle.zeroWeight_of_branchPays
#print axioms Unification.Quantum.BlindCycle.zeroWeight_of_unoccupied
#print axioms Unification.Quantum.BlindCycle.primeRule_prime
#print axioms Unification.Quantum.BlindCycle.primeRule_not_prime
#print axioms Unification.Quantum.BlindCycle.primeRule_phaseBlind
#print axioms Unification.Quantum.BlindCycle.primeRule_relabel
#print axioms Unification.Quantum.BlindCycle.primeRule_zeroWeight
#print axioms Unification.Quantum.BlindCycle.marginal_card_one
#print axioms Unification.Quantum.BlindCycle.marginal_sq_card_one
#print axioms Unification.Quantum.BlindCycle.primeRule_blind
#print axioms Unification.Quantum.BlindCycle.c2_state
#print axioms Unification.Quantum.BlindCycle.primeRule_c2
#print axioms Unification.Quantum.BlindCycle.primeRule_not_born
#print axioms Unification.Quantum.BlindCycle.primeRule_not_unoccupied
#print axioms Unification.Quantum.BlindCycle.zeroWeight_not_enough
