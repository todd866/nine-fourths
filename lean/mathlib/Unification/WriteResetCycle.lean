import Unification.ComplexityEngine

/-!
# The write–reset cycle: which stroke pays

The complexity engine's cycle (`Unification.ComplexityEngine`) is EXPAND, WRITE, RESET. Its law
`cycle_direction` prices the third stroke, and its scope note says that a correlated WRITE is not
covered by that clause and "must not be charged twice". This module turns that note into
theorems. Everything is on the existing model, `Landauer.ThermodynamicProcess`: a finite state
space, an initial and a final distribution on it, a heat `Q`, and the Clausius inequality. No new
physical assumption is added.

## What "without source access" means in this model

The model has no notion of one system reading another. What it has is a state space: a process
carries a distribution on ONE finite type, and Clausius prices the entropy change of THAT
distribution. The strokes are therefore told apart by their state spaces:

* WRITE, and its reversal, are processes on the joint type `S × R` (source and record together);
* a RESET without source access is a process on the record type `R` alone.

On the joint type Clausius prices the joint entropy, which a write leaves unchanged: the record's
entropy is then entirely correlation with the source. On `R` alone there is no correlation to
spend, so the record's own (marginal) entropy drop is paid in full. `unwrite_free` shows the
distinction is real and not a turn of phrase: returning the record to blank, with the same
record-entropy drop, costs nothing on `S × R` and at least `k_B T · H(record)` on `R`. A heat
floor stated on the record's marginal entropy alone, without saying which state space the process
acts on, would be false.

## Limits of the model, stated once

* Heat is bounded from below only. Nothing here says a stroke cannot dissipate more.
* The expansion is not a `ThermodynamicProcess`: the model assigns it no heat.
  `expansion_heat_floor` says what Clausius would give if it were modelled as one (a negative
  floor), and `heat_floor_with_expansion` sums the three floors.
* The model has no work and no time. "Free" below always means "no heat is forced".

## Laws

1. `write_free`: copying a source bit into a blank memory raises the information between record and
   source from `0` to `log 2`, leaves the joint entropy unchanged, and forces no heat; undoing it
   with the source still on the table also forces no heat (`unwrite_free`).
2. `reset_costs`: resetting a record without source access lowers its entropy by its marginal
   entropy and pays at least `k_B T` times that drop; `reset_cost_is_exact` shows the bound is the
   whole requirement.
3. `three_stroke_cycle`: on `Cube n` expanded by `k` fair bits, written into an `r`-bit record by a
   fresh write, then reset without source access, the only stroke that must give heat to the bath
   is the reset.
4. `no_double_charge`, `no_double_charge_on_reversal`: charging the write for the information it
   creates, on top of the reset, demands strictly more heat than the cycle requires.
-/

namespace Unification.WriteResetCycle

open Landauer FeedbackBound Collapse ComplexityEngine

open scoped BigOperators

noncomputable section

/-! ### Entropy facts -/

section Entropy

variable {Ω : Type*} [Fintype Ω]

/-- A distribution has zero entropy exactly when it is a point mass. -/
theorem shannonEntropy_eq_zero_iff [DecidableEq Ω] {p : ProbDist Ω} :
    shannonEntropy p = 0 ↔ ∃ ω₀ : Ω, p = ProbDist.pointMass ω₀ := by
  constructor
  · intro hzero
    have hterm : ∀ ω : Ω, Real.negMulLog (p.prob ω) = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
        Real.negMulLog_nonneg (p.nonneg ω) (p.prob_le_one ω)).mp hzero ω (Finset.mem_univ ω)
    have h01 : ∀ ω : Ω, p.prob ω = 0 ∨ p.prob ω = 1 := by
      intro ω
      have h := hterm ω
      rw [Real.negMulLog_def, mul_eq_zero] at h
      rcases h with h0 | h0
      · exact Or.inl (neg_eq_zero.mp h0)
      · rcases Real.log_eq_zero.mp h0 with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · linarith [p.nonneg ω]
    obtain ⟨ω₁, h₁⟩ : ∃ ω₁ : Ω, p.prob ω₁ = 1 := by
      by_contra hcon
      push Not at hcon
      have hne : (∑ ω : Ω, p.prob ω) ≠ 1 := by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun ω _ => p.nonneg ω).mpr
          fun ω _ => (h01 ω).resolve_right (hcon ω)]
        exact zero_ne_one
      exact hne p.sum_eq_one
    refine ⟨ω₁, ProbDist.ext fun ω => ?_⟩
    by_cases h : ω = ω₁
    · simp [ProbDist.pointMass, h, h₁]
    · -- every state has probability `0` or `1`; a state other than `ω₁` cannot have `1`,
      -- since the probabilities already sum to one
      rcases h01 ω with h0 | h1
      · simp [ProbDist.pointMass, h, h0]
      · exfalso
        have hsub : p.prob ω + p.prob ω₁ ≤ ∑ ξ : Ω, p.prob ξ := by
          calc p.prob ω + p.prob ω₁ = ∑ ξ ∈ ({ω, ω₁} : Finset Ω), p.prob ξ :=
                (Finset.sum_pair h).symm
            _ ≤ ∑ ξ : Ω, p.prob ξ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ξ _ _ => p.nonneg ξ
        rw [h₁, h1, p.sum_eq_one] at hsub
        norm_num at hsub
  · rintro ⟨ω₀, rfl⟩
    exact shannonEntropy_pointMass ω₀

/-- A distribution has positive entropy exactly when it is not a point mass. -/
theorem shannonEntropy_pos_iff [DecidableEq Ω] {p : ProbDist Ω} :
    0 < shannonEntropy p ↔ ¬ ∃ ω₀ : Ω, p = ProbDist.pointMass ω₀ := by
  constructor
  · rintro h ⟨ω₀, rfl⟩
    rw [shannonEntropy_pointMass] at h
    exact lt_irrefl 0 h
  · intro h
    by_contra hle
    push Not at hle
    exact h (shannonEntropy_eq_zero_iff.mp (le_antisymm hle (shannonEntropy_nonneg p)))

end Entropy

/-! ### Copies and readouts: what the joint distribution looks like -/

section Readout

variable {W S R : Type*} [Fintype W] [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]

/-- The source marginal of a copy joint distribution `copyDist p` is the source `p`. -/
theorem fstMarginal_copyDist (p : ProbDist S) :
    fstMarginal (ProbDist.copyDist p) = p := by
  ext a
  simp [fstMarginal, ProbDist.copyDist]

/-- The record marginal of a copy joint distribution `copyDist p` is again `p`: the record holds
a faithful copy of the source. -/
theorem sndMarginal_copyDist (p : ProbDist S) :
    sndMarginal (ProbDist.copyDist p) = p := by
  ext b
  simp [sndMarginal, ProbDist.copyDist]

/-- Copying is the readout `id`: `copyDist p` is the joint distribution `codeReadoutJoint p id`
of a source drawn from `p` and a record written with the identity readout. -/
theorem copyDist_eq_codeReadoutJoint (p : ProbDist S) :
    ProbDist.copyDist p = codeReadoutJoint p id := by
  ext ⟨a, b⟩
  simp [ProbDist.copyDist, codeReadoutJoint, channelJoint, ProbDist.pointMass]

/-- A readout does not change the joint entropy: the joint `(state, record)` of a deterministic
readout has the entropy of the state alone. -/
theorem shannonEntropy_codeReadoutJoint {W Code : Type*} [Fintype W] [Fintype Code] [DecidableEq Code]
    (pW : ProbDist W) (read : W → Code) :
    shannonEntropy (codeReadoutJoint pW read) = shannonEntropy pW := by
  unfold shannonEntropy codeReadoutJoint channelJoint ProbDist.pointMass
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hite : ∀ c : Code,
      Real.negMulLog (pW.prob w * if c = read w then 1 else 0) =
        if c = read w then Real.negMulLog (pW.prob w) else 0 := by
    intro c
    split_ifs <;> simp
  simp_rw [hite]
  simp

end Readout

/-- Joint entropy before and after a write. The write takes the joint `(source, record)` from
`p × δ_blank` (a blank record, independent of the source) to `codeReadoutJoint p read`. The joint
entropy is the same on both sides. -/
theorem write_joint_entropy {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]
    (p : ProbDist S) (read : S → R) (blank : R) :
    shannonEntropy (codeReadoutJoint p read) =
      shannonEntropy (p.prod (ProbDist.pointMass blank)) := by
  rw [shannonEntropy_codeReadoutJoint, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]

/-! ### WRITE: free, and reversible for free -/

section Write

variable {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]

/-- **No Clausius process that performs a write is forced to dissipate.** Any process on the joint
`S × R` taking `p × δ_blank` to `codeReadoutJoint p read` has `0 ≤ Q`: the second law gives
`k_B T · 0 ≤ Q` and nothing stronger. -/
theorem write_heat_nonneg {bath : ThermalBath} {p : ProbDist S} {read : S → R} {blank : R}
    (w : ThermodynamicProcess (Ω := S × R) bath)
    (hinit : w.initial = p.prod (ProbDist.pointMass blank))
    (hfinal : w.final = codeReadoutJoint p read) : 0 ≤ w.heat := by
  have h := heat_ge_of_second_law w
  rw [hinit, hfinal, write_joint_entropy, sub_self, mul_zero] at h
  exact h

/-- A zero-heat write satisfies the second law: writing is admitted at no modelled heat. -/
theorem exists_zero_heat_write (bath : ThermalBath) (p : ProbDist S) (read : S → R) (blank : R) :
    ∃ w : ThermodynamicProcess (Ω := S × R) bath,
      w.initial = p.prod (ProbDist.pointMass blank) ∧ w.final = codeReadoutJoint p read ∧
        w.heat = 0 := by
  refine ⟨⟨p.prod (ProbDist.pointMass blank), codeReadoutJoint p read, 0, ?_⟩, rfl, rfl, rfl⟩
  exact Landauer.second_law_of_heat_ge_entropy_drop _ _
    (le_of_eq (by rw [write_joint_entropy, sub_self, mul_zero]))

/-- **What a write does, and what it costs** (general form). For any source distribution `p` and
any deterministic readout `read` into a blank record:

* before the write, record and source are independent, so the information between them is `0`;
* after the write, the information between record and source is the entropy of the record;
* the joint entropy is unchanged;
* every process performing the write has `0 ≤ Q`, and one performs it with `Q = 0`. -/
theorem write_free_general (bath : ThermalBath) (p : ProbDist S) (read : S → R) (blank : R) :
    mutualInfo (p.prod (ProbDist.pointMass blank)) = 0 ∧
      mutualInfo (codeReadoutJoint p read) =
        shannonEntropy (sndMarginal (codeReadoutJoint p read)) ∧
      shannonEntropy (codeReadoutJoint p read) =
        shannonEntropy (p.prod (ProbDist.pointMass blank)) ∧
      (∀ w : ThermodynamicProcess (Ω := S × R) bath,
        w.initial = p.prod (ProbDist.pointMass blank) → w.final = codeReadoutJoint p read →
          0 ≤ w.heat) ∧
      (∃ w : ThermodynamicProcess (Ω := S × R) bath,
        w.initial = p.prod (ProbDist.pointMass blank) ∧ w.final = codeReadoutJoint p read ∧
          w.heat = 0) :=
  ⟨mutualInfo_prod _ _, mutualInfo_codeReadoutJoint p read, write_joint_entropy p read blank,
    fun w h1 h2 => write_heat_nonneg w h1 h2, exists_zero_heat_write bath p read blank⟩

/-- **The write is free.** Copy a source bit, drawn uniformly, into a blank memory cell `blank`.
The information between record and source (mutual information is symmetric, so this is
`I(record; source)` as much as `I(source; record)`) rises from `0` to `log 2`, the joint entropy
is unchanged, and no process performing the copy is forced to dissipate: one performs it with
`Q = 0`. This is `WriteRate.Controlled.reversible_imprint_zero_heat` with its information
content made explicit. -/
theorem write_free (bath : ThermalBath) (blank : Bool) :
    mutualInfo (ProbDist.uniformBit.prod (ProbDist.pointMass blank)) = 0 ∧
      mutualInfo (ProbDist.copyDist ProbDist.uniformBit) = Real.log 2 ∧
      shannonEntropy (ProbDist.copyDist ProbDist.uniformBit) =
        shannonEntropy (ProbDist.uniformBit.prod (ProbDist.pointMass blank)) ∧
      (∀ proc : ThermodynamicProcess (Ω := Bool × Bool) bath,
        proc.initial = ProbDist.uniformBit.prod (ProbDist.pointMass blank) →
        proc.final = ProbDist.copyDist ProbDist.uniformBit → 0 ≤ proc.heat) ∧
      (∃ proc : ThermodynamicProcess (Ω := Bool × Bool) bath,
        proc.initial = ProbDist.uniformBit.prod (ProbDist.pointMass blank) ∧
          proc.final = ProbDist.copyDist ProbDist.uniformBit ∧ proc.heat = 0) := by
  refine ⟨mutualInfo_prod _ _, ?_, ?_, fun proc h1 h2 =>
    write_heat_nonneg proc h1 (h2.trans (copyDist_eq_codeReadoutJoint _)), ?_⟩
  · rw [copyDist_eq_codeReadoutJoint, mutualInfo_codeReadoutJoint,
      ← copyDist_eq_codeReadoutJoint, sndMarginal_copyDist, shannonEntropy_uniformBit]
  · rw [shannonEntropy_copyDist, shannonEntropy_prod_pointMass]
  · obtain ⟨proc, h1, h2, h3⟩ := exists_zero_heat_write bath ProbDist.uniformBit id blank
    exact ⟨proc, h1, h2.trans (copyDist_eq_codeReadoutJoint _).symm, h3⟩

/-- Undoing a write with the source still on the table is a process on `S × R` taking
`codeReadoutJoint p read` back to `p × δ_blank`. The joint entropy is again unchanged, so no such
process is forced to dissipate. -/
theorem unwrite_heat_nonneg {bath : ThermalBath} {p : ProbDist S} {read : S → R} {blank : R}
    (u : ThermodynamicProcess (Ω := S × R) bath)
    (hinit : u.initial = codeReadoutJoint p read)
    (hfinal : u.final = p.prod (ProbDist.pointMass blank)) : 0 ≤ u.heat := by
  have h := heat_ge_of_second_law u
  rw [hinit, hfinal, ← write_joint_entropy, sub_self, mul_zero] at h
  exact h

/-- A zero-heat unwriting satisfies the second law. -/
theorem exists_zero_heat_unwrite (bath : ThermalBath) (p : ProbDist S) (read : S → R) (blank : R) :
    ∃ u : ThermodynamicProcess (Ω := S × R) bath,
      u.initial = codeReadoutJoint p read ∧ u.final = p.prod (ProbDist.pointMass blank) ∧
        u.heat = 0 := by
  refine ⟨⟨codeReadoutJoint p read, p.prod (ProbDist.pointMass blank), 0, ?_⟩, rfl, rfl, rfl⟩
  exact Landauer.second_law_of_heat_ge_entropy_drop _ _
    (le_of_eq (by rw [← write_joint_entropy, sub_self, mul_zero]))

/-- **Undoing the write is free too.** With the source still part of the process's state space,
the record can be returned to blank by a process with `Q = 0`. The record's own entropy falls by
its full marginal entropy `H(record)` on the way: the drop is paid out of the correlation with
the source, not out of heat. -/
theorem unwrite_free (bath : ThermalBath) (p : ProbDist S) (read : S → R) (blank : R) :
    ∃ u : ThermodynamicProcess (Ω := S × R) bath,
      u.initial = codeReadoutJoint p read ∧ u.final = p.prod (ProbDist.pointMass blank) ∧ u.heat = 0 ∧
      sndMarginal u.final = ProbDist.pointMass blank ∧
      shannonEntropy (sndMarginal u.initial) - shannonEntropy (sndMarginal u.final) =
        shannonEntropy (sndMarginal (codeReadoutJoint p read)) := by
  obtain ⟨u, h1, h2, h3⟩ := exists_zero_heat_unwrite bath p read blank
  refine ⟨u, h1, h2, h3, ?_, ?_⟩
  · rw [h2, sndMarginal_prod]
  · rw [h2, h1, sndMarginal_prod, shannonEntropy_pointMass, sub_zero]

end Write

/-! ### RESET without source access: the stroke that pays -/

section Reset

variable {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]

/-- **The reset pays.** Let `q` be any joint distribution of a source `S` and a record `R`, and let
`reset` be a process on the record `R` ALONE (so it has no access to the source) that takes the
record's marginal to the point mass `blank`. Then:

* the record's entropy falls by exactly its marginal entropy `H(record)`;
* Clausius forces `k_B T · (entropy drop) ≤ Q`, that is `k_B T · H(record) ≤ Q`;
* in particular `0 ≤ Q`.

Compare `unwrite_free`: the same final record state and the same record-entropy drop cost
nothing when the process acts on `S × R`. -/
theorem reset_costs {q : ProbDist (S × R)} {bath : ThermalBath}
    (reset : ThermodynamicProcess (Ω := R) bath) (blank : R)
    (hinit : reset.initial = sndMarginal q) (hfinal : reset.final = ProbDist.pointMass blank) :
    shannonEntropy reset.initial - shannonEntropy reset.final = shannonEntropy (sndMarginal q) ∧
      bath.kT * (shannonEntropy reset.initial - shannonEntropy reset.final) ≤ reset.heat ∧
      bath.kT * shannonEntropy (sndMarginal q) ≤ reset.heat ∧
      0 ≤ reset.heat := by
  have hQ := heat_ge_of_second_law reset
  rw [hfinal, shannonEntropy_pointMass, sub_zero] at hQ
  refine ⟨by rw [hfinal, shannonEntropy_pointMass, sub_zero, hinit], ?_, ?_,
    (mul_nonneg bath.kT_pos.le (shannonEntropy_nonneg reset.initial)).trans hQ⟩
  · rw [hfinal, shannonEntropy_pointMass, sub_zero]
    exact hQ
  · rw [← hinit]
    exact hQ

/-- **The reset's price is exact.** For every joint `q` and every blank state there is a process
on the record alone, taking the record's marginal to `blank`, with heat exactly
`k_B T · H(record)`. So `reset_costs` is the whole requirement of the reset: the cycle cannot be
made to pay less, and need not pay more. -/
theorem reset_cost_is_exact (bath : ThermalBath) (q : ProbDist (S × R)) (blank : R) :
    ∃ reset : ThermodynamicProcess (Ω := R) bath,
      reset.initial = sndMarginal q ∧ reset.final = ProbDist.pointMass blank ∧
        reset.heat = bath.kT * shannonEntropy (sndMarginal q) := by
  refine ⟨⟨sndMarginal q, ProbDist.pointMass blank, bath.kT * shannonEntropy (sndMarginal q), ?_⟩,
    rfl, rfl, rfl⟩
  refine Landauer.second_law_of_heat_ge_entropy_drop _ _ (le_of_eq ?_)
  rw [shannonEntropy_pointMass, sub_zero]

end Reset

/-! ### Charging the write and its reversal twice -/

section Reversal

variable {S R : Type*} [Fintype S] [Fintype R] [DecidableEq R]

/-- **No double charge on the write and its reversal.** Take the reversible pair: write `p` into a
blank record through `read`, then undo the write with the source still on the table. Suppose the
record is informative, `0 < I`, where `I` is the information between record and source.

* What the cycle requires: nothing. Every admissible pair of strokes has `0 ≤ Q_write + Q_unwrite`,
  and one pair achieves `0`.
* What double charging demands: if each stroke is charged the Landauer price `k_B T · I` of the
  information it creates or destroys, the total is strictly positive: `2 k_B T · I ≤ Q_write + Q_unwrite`.

So the charged accounting demands strictly more than the cycle requires, whenever `I > 0`. -/
theorem no_double_charge_on_reversal (bath : ThermalBath) (p : ProbDist S) (read : S → R)
    (blank : R) (hI : 0 < mutualInfo (codeReadoutJoint p read)) :
    (∀ w u : ThermodynamicProcess (Ω := S × R) bath,
        w.initial = p.prod (ProbDist.pointMass blank) → w.final = codeReadoutJoint p read →
        u.initial = codeReadoutJoint p read → u.final = p.prod (ProbDist.pointMass blank) →
        0 ≤ w.heat + u.heat) ∧
      (∀ w u : ThermodynamicProcess (Ω := S × R) bath,
        w.initial = p.prod (ProbDist.pointMass blank) → w.final = codeReadoutJoint p read →
        u.initial = codeReadoutJoint p read → u.final = p.prod (ProbDist.pointMass blank) →
        bath.kT * mutualInfo (codeReadoutJoint p read) ≤ w.heat →
        bath.kT * mutualInfo (codeReadoutJoint p read) ≤ u.heat →
        0 < w.heat + u.heat) ∧
      (∃ w u : ThermodynamicProcess (Ω := S × R) bath,
        w.initial = p.prod (ProbDist.pointMass blank) ∧ w.final = codeReadoutJoint p read ∧
        u.initial = codeReadoutJoint p read ∧ u.final = p.prod (ProbDist.pointMass blank) ∧
        w.heat + u.heat = 0) := by
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_zero_heat_write bath p read blank
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_zero_heat_unwrite bath p read blank
  refine ⟨fun w u hw1 hw2 hu1 hu2 =>
    add_nonneg (write_heat_nonneg w hw1 hw2) (unwrite_heat_nonneg u hu1 hu2), ?_,
    ⟨w, u, hw1, hw2, hu1, hu2, by rw [hw3, hu3]; ring⟩⟩
  intro w u hw1 hw2 hu1 hu2 hcw hcu
  have hprice : 0 < bath.kT * mutualInfo (codeReadoutJoint p read) :=
    mul_pos bath.kT_pos hI
  linarith

end Reversal

/-! ### The three-stroke cycle on the expanded cube -/

section ThreeStroke

/-- Joint distribution of the expanded state and the record after the write: the state is uniform
on `Cube (n + k)`, and the record is the readout `rho` of `Cube n` read through the projection
`cubeProject n k`, so the `k` bits the expansion created are not read. -/
def writtenJoint (n k r : ℕ) (rho : Cube n → (Fin r → Bool)) :
    ProbDist (Cube (n + k) × (Fin r → Bool)) :=
  codeReadoutJoint (ProbDist.uniform : ProbDist (Cube (n + k))) (rho ∘ cubeProject n k)

/-- The entropy of the record written from the expanded cube is `ComplexityEngine.recordEntropy`
of the readout read through the projection. -/
theorem recordEntropy_comp_cubeProject (n k r : ℕ) (rho : Cube n → (Fin r → Bool)) :
    recordEntropy (rho ∘ cubeProject n k) =
      shannonEntropy (sndMarginal (writtenJoint n k r rho)) :=
  rfl

/-- The information the record carries about the expanded state is the record's entropy: the
record is a function of the state, so all of its entropy is information about the state. -/
theorem mutualInfo_writtenJoint (n k r : ℕ) (rho : Cube n → (Fin r → Bool)) :
    mutualInfo (writtenJoint n k r rho) = recordEntropy (rho ∘ cubeProject n k) :=
  mutualInfo_codeReadoutJoint _ _

/-- A uniformly drawn state and a nonconstant readout give a record of strictly positive
entropy: a record that takes two distinct values is not a point mass. -/
theorem recordEntropy_pos_of_nonconstant {m : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {read : Cube m → R} (h : ∃ x y : Cube m, read x ≠ read y) : 0 < recordEntropy read := by
  obtain ⟨x, y, hxy⟩ := h
  by_contra hle
  push Not at hle
  change shannonEntropy (sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube m)) read))
    ≤ 0 at hle
  obtain ⟨c, hc⟩ :=
    shannonEntropy_eq_zero_iff.mp (le_antisymm hle (shannonEntropy_nonneg _))
  have hnz : ∀ z : Cube m, (ProbDist.uniform : ProbDist (Cube m)).prob z ≠ 0 := by
    intro z
    show ((Fintype.card (Cube m) : ℕ) : ℝ)⁻¹ ≠ 0
    exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  -- the record takes the value `read z` with at least the probability of the state `z`
  have hpos : ∀ z : Cube m,
      0 < (sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube m)) read)).prob (read z) := by
    intro z
    have h1 := Finset.single_le_sum
      (f := fun w : Cube m =>
        (ProbDist.uniform : ProbDist (Cube m)).prob w * (ProbDist.pointMass (read w)).prob (read z))
      (fun w _ => mul_nonneg ((ProbDist.uniform : ProbDist (Cube m)).nonneg w)
        ((ProbDist.pointMass (read w)).nonneg (read z)))
      (Finset.mem_univ z)
    have h2 : (ProbDist.uniform : ProbDist (Cube m)).prob z *
        (ProbDist.pointMass (read z)).prob (read z) = (ProbDist.uniform : ProbDist (Cube m)).prob z := by
      unfold ProbDist.pointMass
      dsimp only
      simp
    rw [h2] at h1
    change (ProbDist.uniform : ProbDist (Cube m)).prob z ≤
      (sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube m)) read)).prob (read z) at h1
    exact lt_of_lt_of_le
      (lt_of_le_of_ne ((ProbDist.uniform : ProbDist (Cube m)).nonneg z) (Ne.symm (hnz z))) h1
  have heq : ∀ z : Cube m, read z = c := by
    intro z
    by_contra hne
    have h0 : (ProbDist.pointMass c).prob (read z) = 0 := by
      show (if read z = c then (1 : ℝ) else 0) = 0
      split
      · exact absurd (by assumption) hne
      · rfl
    rw [← hc] at h0
    exact absurd (h0 ▸ hpos z) (lt_irrefl 0)
  exact hxy ((heq x).trans (heq y).symm)

/-- One EXPAND, WRITE, RESET cycle of the complexity engine on the state cube, with each stroke
that the model prices realised by a Clausius process.

* EXPAND: the state was `Cube n` and is now `Cube (n + k)`: the `k` new bits are fair and unread.
  The readout `rho` is the readout of the original cube; after the expansion it is read through
  the projection `cubeProject n k`. The model assigns the expansion no heat.
* WRITE (`write`): a process on the joint state × record. The record starts blank and independent
  of the state ("fresh"), and ends holding `rho` of the state.
* RESET (`reset`): a process on the record ALONE, so without access to the state. It takes the
  record's marginal back to blank. -/
structure ThreeStrokeCycle (n k r : ℕ) (bath : ThermalBath) where
  /-- Readout of the original cube `Cube n`: what the engine measures. -/
  rho : Cube n → (Fin r → Bool)
  /-- Blank state of the `r`-bit record. -/
  blank : Fin r → Bool
  /-- WRITE stroke, on the joint state × record. -/
  write : ThermodynamicProcess (Ω := Cube (n + k) × (Fin r → Bool)) bath
  /-- The record starts blank, independent of the expanded state. -/
  write_initial : write.initial =
    (ProbDist.uniform : ProbDist (Cube (n + k))).prod (ProbDist.pointMass blank)
  /-- The record ends holding the readout of the state. -/
  write_final : write.final = writtenJoint n k r rho
  /-- RESET stroke, on the record alone: no access to the state. -/
  reset : ThermodynamicProcess (Ω := Fin r → Bool) bath
  /-- Before the reset the record holds its marginal of the written joint. -/
  reset_initial : reset.initial = sndMarginal (writtenJoint n k r rho)
  /-- After the reset the record is blank again. -/
  reset_final : reset.final = ProbDist.pointMass blank

namespace ThreeStrokeCycle

variable {n k r : ℕ} {bath : ThermalBath} (c : ThreeStrokeCycle n k r bath)

/-- EXPAND leaves the record what it was. -/
theorem recordEntropy_after_expansion :
    recordEntropy (c.rho ∘ cubeProject n k) = recordEntropy c.rho :=
  (expansion_preserves_record_info n k c.rho).1

/-- EXPAND raises the unread entropy by exactly `k log 2`. -/
theorem unreadEntropy_after_expansion :
    unreadEntropy (c.rho ∘ cubeProject n k) = unreadEntropy c.rho + (k : ℝ) * Real.log 2 :=
  (expansion_preserves_record_info n k c.rho).2.1

/-- WRITE forces no heat. -/
theorem write_heat_nonneg : 0 ≤ c.write.heat :=
  WriteResetCycle.write_heat_nonneg c.write c.write_initial c.write_final

/-- The record's information about the state is at most `r log 2`: an `r`-bit record cannot
carry more. -/
theorem info_le_bits : mutualInfo (writtenJoint n k r c.rho) ≤ (r : ℝ) * Real.log 2 :=
  mutualInfo_le_codeBits _

/-- RESET forces at least `k_B T · H(record)` of heat, where `H(record)` is the record's entropy
(and, the record being a function of the state, exactly the information it carries). -/
theorem reset_heat_ge :
    bath.kT * recordEntropy (c.rho ∘ cubeProject n k) ≤ c.reset.heat := by
  have h := (reset_costs c.reset c.blank c.reset_initial c.reset_final).2.2.1
  rwa [← recordEntropy_comp_cubeProject] at h

/-- RESET forces strictly positive heat as soon as the record is not constant. -/
theorem reset_heat_pos_of_nonconstant (hnc : ∃ x y : Cube n, c.rho x ≠ c.rho y) :
    0 < c.reset.heat := by
  have hH : 0 < recordEntropy (c.rho ∘ cubeProject n k) :=
    recordEntropy_pos_of_nonconstant ⟨cubeExpand n k hnc.choose,
      cubeExpand n k hnc.choose_spec.choose, by
        simp only [Function.comp_apply, cubeProject_cubeExpand]
        exact hnc.choose_spec.choose_spec⟩
  exact lt_of_lt_of_le (mul_pos bath.kT_pos hH) c.reset_heat_ge

/-- **The cycle's heat floor.** Net heat over the write and the reset is at least `k_B T` times
the information the record carried and the reset discarded. -/
theorem heat_floor :
    bath.kT * mutualInfo (writtenJoint n k r c.rho) ≤ c.write.heat + c.reset.heat := by
  rw [mutualInfo_writtenJoint]
  linarith [c.write_heat_nonneg, c.reset_heat_ge]

end ThreeStrokeCycle

/-- **The three-stroke cycle.** On `Cube n` expanded by `k` fair bits to `Cube (n + k)`, written
into an `r`-bit record by a fresh write, then reset without access to the state:

* EXPAND: the unread entropy `H - I` rises by exactly `k log 2`, and the record is unchanged;
* WRITE: forces no heat (`0 ≤ Q_write`, and `0` is attained); the record's information about the
  state is at most `r log 2`;
* RESET: forces at least `k_B T · H(record)`, which is `≥ 0` and strictly positive whenever the
  readout is not constant;
* so the reset is the only stroke with a positive heat floor, and net heat over the write and the
  reset is at least `k_B T` times the information discarded.

What this does not say. The expansion is not a process in the model and has no heat here; see
`expansion_heat_floor` for what Clausius would give if it were modelled. And `0 ≤ Q_write` is a
floor, not a value: a sloppy write may dissipate. The floors are exact
(`exists_cycle_attaining_heat_floor`). -/
theorem three_stroke_cycle {n k r : ℕ} {bath : ThermalBath} (c : ThreeStrokeCycle n k r bath) :
    unreadEntropy (c.rho ∘ cubeProject n k) = unreadEntropy c.rho + (k : ℝ) * Real.log 2 ∧
      recordEntropy (c.rho ∘ cubeProject n k) = recordEntropy c.rho ∧
      0 ≤ c.write.heat ∧
      mutualInfo (writtenJoint n k r c.rho) ≤ (r : ℝ) * Real.log 2 ∧
      bath.kT * recordEntropy (c.rho ∘ cubeProject n k) ≤ c.reset.heat ∧
      0 ≤ c.reset.heat ∧
      ((∃ x y : Cube n, c.rho x ≠ c.rho y) → 0 < c.reset.heat) ∧
      bath.kT * mutualInfo (writtenJoint n k r c.rho) ≤ c.write.heat + c.reset.heat :=
  ⟨c.unreadEntropy_after_expansion, c.recordEntropy_after_expansion, c.write_heat_nonneg,
    c.info_le_bits, c.reset_heat_ge,
    (mul_nonneg bath.kT_pos.le (shannonEntropy_nonneg _)).trans c.reset_heat_ge,
    fun hnc => c.reset_heat_pos_of_nonconstant hnc, c.heat_floor⟩

/-- **The floors are exact.** For every readout and every blank state there is a cycle whose
write dissipates nothing and whose reset dissipates exactly `k_B T · H(record)`. So the cycle
requires `k_B T · H(record)` of heat and no less. -/
theorem exists_cycle_attaining_heat_floor (n k r : ℕ) (bath : ThermalBath)
    (rho : Cube n → (Fin r → Bool)) (blank : Fin r → Bool) :
    ∃ c : ThreeStrokeCycle n k r bath, c.rho = rho ∧ c.blank = blank ∧ c.write.heat = 0 ∧
      c.reset.heat = bath.kT * recordEntropy (rho ∘ cubeProject n k) := by
  obtain ⟨w, hw1, hw2, hw3⟩ :=
    exists_zero_heat_write bath (ProbDist.uniform : ProbDist (Cube (n + k))) (rho ∘ cubeProject n k)
      blank
  obtain ⟨z, hz1, hz2, hz3⟩ := reset_cost_is_exact bath (writtenJoint n k r rho) blank
  exact ⟨⟨rho, blank, w, hw1, hw2, z, hz1, hz2⟩, rfl, rfl, hw3, hz3⟩

/-- **If the expansion is priced, its floor is negative.** Model the expansion as a Clausius
process on `Cube n × Cube k` taking the original uniform state with the `k` new bits blank to the
uniform state on `Cube n × Cube k`, which is the uniform state on the expanded cube `Cube (n + k)`
read through `cubeSplit` (the state's entropy rises by `k log 2`).
Clausius then forces `Q ≥ -k_B T · k log 2`: the expansion may take up to `k_B T · k log 2` of
heat FROM the bath, and is never forced to give heat to the bath. So it is not a heat-dissipating
stroke either; but a "net heat over all three strokes" would start from
`k_B T · (H(record) - k log 2)`, not from `k_B T · H(record)`. -/
theorem expansion_heat_floor (n k : ℕ) {bath : ThermalBath}
    (e : ThermodynamicProcess (Ω := Cube n × Cube k) bath)
    (hinit : e.initial = (ProbDist.uniform : ProbDist (Cube n)).prod
      (ProbDist.pointMass (fun _ => false)))
    (hfinal : e.final = ProbDist.uniform) :
    -bath.kT * ((k : ℝ) * Real.log 2) ≤ e.heat := by
  have h := heat_ge_of_second_law e
  rw [hinit, hfinal, shannonEntropy_prod, shannonEntropy_pointMass, add_zero,
    shannonEntropy_uniform_cube n] at h
  have hc : Fintype.card (Cube n × Cube k) = Fintype.card (Cube (n + k)) := by
    simp only [Cube, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      pow_add]
  have hu : shannonEntropy (ProbDist.uniform : ProbDist (Cube n × Cube k)) =
      shannonEntropy (ProbDist.uniform : ProbDist (Cube (n + k))) := by
    rw [shannonEntropy_uniform, shannonEntropy_uniform, hc]
  rw [hu, shannonEntropy_uniform_cube (n + k)] at h
  refine (le_of_eq ?_).trans h
  push_cast
  ring

/-- **The three floors summed.** With the expansion modelled as in `expansion_heat_floor`, net heat
over all three strokes is at least `k_B T · (H(record) - k log 2)`: the reset's floor plus a
negative expansion floor plus a write floor of zero. This is the honest form of "net heat over the
cycle" once the expansion is priced. -/
theorem heat_floor_with_expansion {n k r : ℕ} {bath : ThermalBath} (c : ThreeStrokeCycle n k r bath)
    (e : ThermodynamicProcess (Ω := Cube n × Cube k) bath)
    (hinit : e.initial = (ProbDist.uniform : ProbDist (Cube n)).prod
      (ProbDist.pointMass (fun _ => false)))
    (hfinal : e.final = ProbDist.uniform) :
    bath.kT * (recordEntropy (c.rho ∘ cubeProject n k) - (k : ℝ) * Real.log 2) ≤
      e.heat + c.write.heat + c.reset.heat := by
  have he := expansion_heat_floor n k e hinit hfinal
  have hrw : bath.kT * (recordEntropy (c.rho ∘ cubeProject n k) - (k : ℝ) * Real.log 2) =
      bath.kT * recordEntropy (c.rho ∘ cubeProject n k) - bath.kT * ((k : ℝ) * Real.log 2) := by
    ring
  linarith [c.write_heat_nonneg, c.reset_heat_ge]

/-- **No double charge.** Fix a readout `rho` that is not constant, so the record it writes has
positive entropy `H`, and a blank state.

* What the cycle requires: exactly `k_B T · H`. Every cycle with this readout and blank has
  `k_B T · H ≤ Q_write + Q_reset`, and one attains equality.
* What double charging demands: any cycle whose WRITE is also charged the price
  `k_B T · I = k_B T · H` of the information it creates has total heat strictly above
  `k_B T · H`; in fact `2 k_B T · H ≤ Q_write + Q_reset`.

So charging the write, on top of the reset that reverses it, demands strictly more heat than the
cycle requires, whenever the record is not constant. (For a constant record `H = 0` and both
accountings agree at zero.) -/
theorem no_double_charge {n k r : ℕ} {bath : ThermalBath} (rho : Cube n → (Fin r → Bool))
    (blank : Fin r → Bool) (hnc : ∃ x y : Cube n, rho x ≠ rho y) :
    (∀ c : ThreeStrokeCycle n k r bath, c.rho = rho → c.blank = blank →
        bath.kT * recordEntropy (rho ∘ cubeProject n k) ≤ c.write.heat + c.reset.heat) ∧
      (∀ c : ThreeStrokeCycle n k r bath, c.rho = rho → c.blank = blank →
        bath.kT * mutualInfo (writtenJoint n k r rho) ≤ c.write.heat →
        bath.kT * recordEntropy (rho ∘ cubeProject n k) < c.write.heat + c.reset.heat ∧
          2 * (bath.kT * recordEntropy (rho ∘ cubeProject n k)) ≤ c.write.heat + c.reset.heat) ∧
      (∃ c : ThreeStrokeCycle n k r bath, c.rho = rho ∧ c.blank = blank ∧
        c.write.heat + c.reset.heat = bath.kT * recordEntropy (rho ∘ cubeProject n k)) := by
  have hH : 0 < recordEntropy (rho ∘ cubeProject n k) :=
    recordEntropy_pos_of_nonconstant ⟨cubeExpand n k hnc.choose, cubeExpand n k hnc.choose_spec.choose,
      by simp only [Function.comp_apply, cubeProject_cubeExpand]; exact hnc.choose_spec.choose_spec⟩
  obtain ⟨c₀, h0, h0', h0w, h0z⟩ := exists_cycle_attaining_heat_floor n k r bath rho blank
  refine ⟨fun c hcrho hblank => ?_, ?_, ⟨c₀, h0, h0', by linarith⟩⟩
  · subst hcrho
    have hfloor := c.heat_floor
    rw [mutualInfo_writtenJoint] at hfloor
    exact hfloor
  intro c hcrho hblank hcharge
  subst hcrho
  rw [mutualInfo_writtenJoint] at hcharge
  have hpos : 0 < bath.kT * recordEntropy (c.rho ∘ cubeProject n k) := mul_pos bath.kT_pos hH
  exact ⟨by linarith [c.reset_heat_ge], by linarith [c.reset_heat_ge]⟩

end ThreeStroke

end

end Unification.WriteResetCycle

#print axioms Unification.WriteResetCycle.shannonEntropy_eq_zero_iff
#print axioms Unification.WriteResetCycle.shannonEntropy_pos_iff
#print axioms Unification.WriteResetCycle.fstMarginal_copyDist
#print axioms Unification.WriteResetCycle.sndMarginal_copyDist
#print axioms Unification.WriteResetCycle.copyDist_eq_codeReadoutJoint
#print axioms Unification.WriteResetCycle.shannonEntropy_codeReadoutJoint
#print axioms Unification.WriteResetCycle.write_joint_entropy
#print axioms Unification.WriteResetCycle.write_heat_nonneg
#print axioms Unification.WriteResetCycle.exists_zero_heat_write
#print axioms Unification.WriteResetCycle.write_free_general
#print axioms Unification.WriteResetCycle.write_free
#print axioms Unification.WriteResetCycle.unwrite_heat_nonneg
#print axioms Unification.WriteResetCycle.exists_zero_heat_unwrite
#print axioms Unification.WriteResetCycle.unwrite_free
#print axioms Unification.WriteResetCycle.reset_costs
#print axioms Unification.WriteResetCycle.reset_cost_is_exact
#print axioms Unification.WriteResetCycle.no_double_charge_on_reversal
#print axioms Unification.WriteResetCycle.recordEntropy_comp_cubeProject
#print axioms Unification.WriteResetCycle.mutualInfo_writtenJoint
#print axioms Unification.WriteResetCycle.recordEntropy_pos_of_nonconstant
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.recordEntropy_after_expansion
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.unreadEntropy_after_expansion
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.write_heat_nonneg
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.info_le_bits
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.reset_heat_ge
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.reset_heat_pos_of_nonconstant
#print axioms Unification.WriteResetCycle.ThreeStrokeCycle.heat_floor
#print axioms Unification.WriteResetCycle.three_stroke_cycle
#print axioms Unification.WriteResetCycle.exists_cycle_attaining_heat_floor
#print axioms Unification.WriteResetCycle.expansion_heat_floor
#print axioms Unification.WriteResetCycle.heat_floor_with_expansion
#print axioms Unification.WriteResetCycle.no_double_charge
