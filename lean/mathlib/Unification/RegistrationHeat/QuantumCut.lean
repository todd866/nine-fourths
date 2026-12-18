import Unification.RegistrationHeat.CutRecord
import Unification.RegistrationHeat.QuantumBound

/-!
# The quantum corollary with correlated labels, and with a finite cut as the record

This module uses the standard finite-dimensional formalism (density matrices, von Neumann
entropy, `MeasurementAsErasure`), through one inequality proved in `QuantumBound.lean`: a pinching
produces at most its label's information, `S(P ρ) − S(ρ) ≤ H(p)` (`vonNeumann_pinch_sub_le`).
Everything else is the oscillator-side bookkeeping of `CutRecord.lean`.

**Correlated labels** (`CorrRecordedQuantumHistory`). The labels of a `QuantumHistory` (the block
distributions of its pinchings) are the labels of a `CorrRecordHistory`, with no independence from
the record. Then between steps `p ≤ q` (`quantum_clausius_corr`):

  `heat + k_B T ΔH(record) ≥ k_B T (ΔS_vN − Σₖ I(labelₖ; recordₖ))`.

The correction is the mutual information between each label and what the record already held.
With fresh labels it is zero (`RecordHistory.toCorr_condInfo`) and the statement is
`RecordedQuantumHistory.quantum_clausius`.

**NOT SHOWN** (the statement without the correction, for a record of fixed capacity).
`heat + k_B T ΔH(record) ≥ k_B T ΔS_vN` for correlated labels. `KrausBound.lean` proves
`S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k | b₀ … b_{k−1})` for the history's own sequential law of outcomes
(`QuantumHistory.entropy_le_sum_condEntropy`). What is missing is a model in which the record's
content is a function `f` of the earlier outcomes with that law, and the classical inequality
`H(b_k | f(b_{<k})) ≥ H(b_k | b_{<k})`. In `CorrRecordHistory` the joint law of (record, label) is a
free input and the bound fails there: a record whose initial content is a copy of the first label
can absorb it at no heat while the pinching of `|+⟩` produces `ln 2` (a sketch, not formalised).
It is not claimed.

**A finite cut as the record** (`CutRecordedQuantumHistory`). The labels are registered by a
finite cut with memory `M` (`CutRegistrar`). Then (`cut_quantum_clausius`) between steps `p ≤ q`

  `heat ≥ k_B T (ΔS_vN − Σₖ I(obsₖ; memₖ) − ln |M|)`,

and with each observation independent of the memory, `heat ≥ k_B T (ΔS_vN − ln |M|)`, in bits
`k_B T ln 2 (Δ entropyCount − log₂ |M|)` (`cut_quantum_heat_law`). The capacity is the cut's memory,
not an exponent: `n ^ w` of `heat_ge_triples` is the case `|M| ≤ n ^ w`.
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Landauer Finset

noncomputable section

section Corr

variable {ι β R : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype R]
  [DecidableEq R]

/-- A quantum history whose pinching labels are the labels of a record history with correlated
labels. -/
structure CorrRecordedQuantumHistory (bath : ThermalBath) (ι β R : Type*) [Fintype ι]
    [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype R] [DecidableEq R] where
  /-- The quantum history. -/
  hist : QuantumHistory ι β
  /-- The record of its labels. -/
  record : CorrRecordHistory bath R β
  label_eq : ∀ k, record.label k = blockDist (hist.blk k) (hist.pre k)

namespace CorrRecordedQuantumHistory

variable {bath : ThermalBath} (Q : CorrRecordedQuantumHistory bath ι β R)

theorem entropy_le_labelInfo {p q : ℕ} (hpq : p ≤ q) :
    vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p) ≤
      Q.record.labelInfo p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [CorrRecordHistory.labelInfo]
  | succ q hpq ih =>
    have : vonNeumannEntropy (Q.hist.state (q + 1)) - vonNeumannEntropy (Q.hist.state q) ≤
        shannonEntropy (Q.record.label q) := by
      rw [Q.label_eq, Q.hist.state_succ, ← Q.hist.entropy_pre]
      exact vonNeumann_pinch_sub_le _ _
    simp only [CorrRecordHistory.labelInfo, Finset.sum_Ico_succ_top hpq] at ih ⊢
    linarith

/-- **THEOREM** (Clausius with correlated labels). Between steps `p ≤ q`,
`heat + k_B T ΔH(record) ≥ k_B T (ΔS_vN − Σₖ I(labelₖ; recordₖ))`. -/
theorem quantum_clausius_corr {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Q.record.sharedInfo p q -
      (shannonEntropy (Q.record.record q) - shannonEntropy (Q.record.record p))) ≤
      Q.record.heat p q := by
  have h1 := Q.record.heat_ge hpq
  have h2 := Q.entropy_le_labelInfo hpq
  have h3 := Q.record.labelInfo_eq p q
  have := bath.kT_pos
  nlinarith

/-- **THEOREM**. `heat ≥ k_B T (ΔS_vN − Σₖ I(labelₖ; recordₖ) − ln |R|)`. -/
theorem quantum_clausius_corr_sub_capacity {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Q.record.sharedInfo p q - Real.log (Fintype.card R : ℝ)) ≤ Q.record.heat p q := by
  have h := Q.quantum_clausius_corr hpq
  have h1 := shannonEntropy_le_log_card (Q.record.record q)
  have h2 := shannonEntropy_nonneg (Q.record.record p)
  have := bath.kT_pos
  nlinarith

end CorrRecordedQuantumHistory

/-- A `RecordedQuantumHistory` (fresh labels) as one with correlated labels. -/
def RecordedQuantumHistory.toCorr {bath : ThermalBath} (Q : RecordedQuantumHistory bath ι β R) :
    CorrRecordedQuantumHistory bath ι β R where
  hist := Q.hist
  record := Q.record.toCorr
  label_eq k := by
    change sndDist ((Q.record.record k).prod (Q.record.label k)) = _
    rw [sndDist_prod]; exact Q.label_eq k

/-- **THEOREM**. With fresh labels the correction vanishes: `Σₖ I(labelₖ; recordₖ) = 0`, and
`quantum_clausius_corr` is `RecordedQuantumHistory.quantum_clausius`. -/
theorem RecordedQuantumHistory.toCorr_sharedInfo {bath : ThermalBath}
    (Q : RecordedQuantumHistory bath ι β R) (p q : ℕ) : Q.toCorr.record.sharedInfo p q = 0 :=
  (Q.record.toCorr_condInfo p q).2.1

end Corr

/-! ## A finite cut as the record of a quantum history -/

section Cut

variable {Omega ι M Ξ β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype M] [DecidableEq M] [Fintype Ξ]

/-- A quantum history whose pinching labels are the observations of a finite cut with memory `M`,
carried out by a `CutRegistrar`. -/
structure CutRecordedQuantumHistory (bath : ThermalBath) (W : Metatime.ForwardWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega β M) (m₀ : M) (μ : ProbDist Ξ)
    (x : Ξ → Omega) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The quantum history. -/
  hist : QuantumHistory ι β
  /-- The cut's registrations. -/
  reg : CutRegistrar W C m₀ μ x bath
  label_eq : ∀ k, sndDist (cutJoint W C m₀ μ x k) = blockDist (hist.blk k) (hist.pre k)

namespace CutRecordedQuantumHistory

variable {bath : ThermalBath} {W : Metatime.ForwardWhole Omega}
  {C : TimeFromReversibleWhole.FiniteCut Omega β M} {m₀ : M} {μ : ProbDist Ξ} {x : Ξ → Omega}
  (Q : CutRecordedQuantumHistory bath W C m₀ μ x ι)

/-- The same history with the cut's memory as a correlated record. -/
def toCorr : CorrRecordedQuantumHistory bath ι β M where
  hist := Q.hist
  record := Q.reg.toHistory
  label_eq := Q.label_eq

/-- **THEOREM** (the quantum bound with a finite cut's memory as the record). Between steps
`p ≤ q`, `heat ≥ k_B T (ΔS_vN − Σₖ I(obsₖ; memₖ) − ln |M|)`. -/
theorem cut_quantum_clausius {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Q.reg.toHistory.sharedInfo p q - Real.log (Fintype.card M : ℝ)) ≤
      Q.reg.toHistory.heat p q :=
  Q.toCorr.quantum_clausius_corr_sub_capacity hpq

/-- **THEOREM** (the quantum heat law with capacity `|M|`). If at every step the cut's observation
is independent of its memory, then between steps `p ≤ q`

* `heat ≥ k_B T (ΔS_vN − ln |M|)`, and
* in bits, `heat ≥ k_B T ln 2 (Δ entropyCount − log₂ |M|)`. -/
theorem cut_quantum_heat_law
    (hfresh : ∀ k, cutJoint W C m₀ μ x k =
      (fstDist (cutJoint W C m₀ μ x k)).prod (sndDist (cutJoint W C m₀ μ x k)))
    {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
        Real.log (Fintype.card M : ℝ)) ≤ Q.reg.toHistory.heat p q ∧
      bath.kT * Real.log 2 *
          (Q.hist.entropyCount.elapsed p q - Real.logb 2 (Fintype.card M : ℝ)) ≤
        Q.reg.toHistory.heat p q := by
  have hzero : Q.reg.toHistory.sharedInfo p q = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have := condEntropy_eq_of_indep (hfresh k)
    simp only [mutualInfo, CutRegistrar.toHistory, this, sub_self]
  have h := Q.cut_quantum_clausius hpq
  rw [hzero, sub_zero] at h
  refine ⟨h, ?_⟩
  rw [QuantumHistory.entropyCount_elapsed]
  have e : bath.kT * Real.log 2 *
      ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) / Real.log 2 -
        Real.logb 2 (Fintype.card M : ℝ)) =
      bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
        Real.log (Fintype.card M : ℝ)) := by
    rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
  rw [e]; exact h

end CutRecordedQuantumHistory

end Cut

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.CorrRecordedQuantumHistory.quantum_clausius_corr
#print axioms Unification.RegistrationCore.CorrRecordedQuantumHistory.quantum_clausius_corr_sub_capacity
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.toCorr_sharedInfo
#print axioms Unification.RegistrationCore.CutRecordedQuantumHistory.cut_quantum_clausius
#print axioms Unification.RegistrationCore.CutRecordedQuantumHistory.cut_quantum_heat_law
