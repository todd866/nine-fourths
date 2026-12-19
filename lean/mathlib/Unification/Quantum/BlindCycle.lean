import Unification.Quantum.BornFromHeat
import Unification.Landauer
import Unification.RegistrationHeat.TickAction

/-!
# Does a record that is not blind to the unread part run a cycle with negative heat?

`docs/REGISTRATION_HEAT.md`, section S′. Section S (`BornFromHeat`) proved the weights `‖c_a‖²`
from `Blind`, `Unoccupied`, `PhaseBlind` and `Relabel`, and left open whether `Blind` follows from
the second law in cycle form (Kelvin: no cycle at one temperature exports net negative heat).
This module answers that question in the ledger the programme uses, and finds that it does not.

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
* `swap_labelled_entropy` (THEOREM): the same for a registration labelled by a classical bit that
  chose a reversible change of the unread part (the engine of the brief): the joint record of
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

end Unification.Quantum.BlindCycle
