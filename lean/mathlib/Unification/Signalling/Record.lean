import Unification.Landauer
import Unification.TimeFromReversibleWhole
import Unification.Signalling.SelfOpaque

/-!
# A commitment is a record

Ruling out `m` of `n` future actions writes a record of the future. If the
action was uniform on `n` possibilities and the commitment leaves `n - m`
equally likely, the Shannon information in the record is
`log (n / (n - m))` nats, which is `log₂ (n / (n - m))` bits. Any final
distribution merely supported on some set of that size carries at least that
much: the uniform distribution on the surviving set maximises the leftover
entropy.

`Unification.Landauer.heat_ge_of_second_law` prices the drop. Writing the
commitment, as a thermodynamic process from the uniform prior to the uniform
distribution on the surviving set, delivers heat at least `k_B T` times that
logarithm to the bath. Erasing a memory that still holds the uncommitted
uniform distribution on `n` actions, down to a blank, costs at least
`k_B T log n`. The gap between that floor and the floor for erasing a uniform
memory of the `n - m` survivors is the same `k_B T log (n / (n - m))`.

The second law is already the field `ThermodynamicProcess.second_law`. The
library does not assert that every commitment is such a process.
`CommitmentRecord` is that modelling hypothesis, named as such.

The support bound is `Unification.TimeFromReversibleWhole.shannonEntropy_le_log_support`,
the same estimate the clean-record accounting in `Unification.RecordRequiresErasure`
uses when a write merges prior states. For two actions and one ruled out, the
record is `log 2` nats, which is the drop
`Unification.Signalling.SelfOpaque.commitment_improves_prediction` produces.
-/

namespace Unification.Signalling.Record

open Unification.Landauer

/-- Modelling hypothesis. A commitment that rules out `m` of `n` actions is a
thermodynamic process on `Fin n` from the uniform distribution to the uniform
distribution on a surviving set of cardinality `n - m`. The only physical law
in the process is `ThermodynamicProcess.second_law` (Clausius 1865), already
the field Landauer's bound is proved from. -/
structure CommitmentRecord (bath : ThermalBath) where
  n : ℕ
  m : ℕ
  hn : 0 < n
  hm : m < n
  surviving : Finset (Fin n)
  hcard : surviving.card = n - m
  hne : surviving.Nonempty
  proc : ThermodynamicProcess (Ω := Fin n) bath
  hinit : proc.initial = @ProbDist.uniform (Fin n) _ ⟨⟨0, hn⟩⟩
  hfinal : proc.final = ProbDist.uniformOn surviving hne

variable {bath : ThermalBath}

private lemma entropy_uniform_pos {n : ℕ} (hn : 0 < n) :
    shannonEntropy (@ProbDist.uniform (Fin n) _ ⟨⟨0, hn⟩⟩) = Real.log (n : ℝ) := by
  have hcard : Fintype.card (Fin n) ≠ 0 := by simp [hn.ne']
  have hcardR : (Fintype.card (Fin n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
  unfold shannonEntropy ProbDist.uniform
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [hcardR]
  simp

private lemma log_ratio (n m : ℕ) (hn : 0 < n) (hm : m < n) :
    Real.log (n : ℝ) - Real.log ((n - m : ℕ) : ℝ) =
      Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by
  symm
  exact Real.log_div (Nat.cast_ne_zero.mpr hn.ne')
    (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hm).ne')

/-- The uniform commitment carries exactly `log (n / (n - m))` nats about the
future action. -/
theorem commitment_record_nats (R : CommitmentRecord bath) :
    shannonEntropy R.proc.initial - shannonEntropy R.proc.final =
      Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) := by
  rw [R.hinit, R.hfinal, entropy_uniform_pos R.hn, shannonEntropy_uniformOn, R.hcard]
  exact log_ratio R.n R.m R.hn R.hm

/-- In bits: the same record divided by `log 2`, which is the base-2 logarithm. -/
theorem commitment_record_bits (R : CommitmentRecord bath) :
    (shannonEntropy R.proc.initial - shannonEntropy R.proc.final) / Real.log 2 =
      Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) / Real.log 2 := by
  rw [commitment_record_nats]

/-- Any distribution supported on some set of `n - m` actions has entropy at
most `log (n - m)`. Against a uniform prior on `n` actions, the information
about the future is therefore at least `log (n / (n - m))` nats. -/
theorem commitment_record_at_least {n m : ℕ} (hn : 0 < n) (hm : m < n)
    (S : Finset (Fin n)) (hS : S.card = n - m)
    (proc : ThermodynamicProcess (Ω := Fin n) bath)
    (hinit : proc.initial = @ProbDist.uniform (Fin n) _ ⟨⟨0, hn⟩⟩)
    (hsupp : ∀ ω, proc.final.prob ω ≠ 0 → ω ∈ S) :
    Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) ≤
      shannonEntropy proc.initial - shannonEntropy proc.final := by
  rw [hinit, entropy_uniform_pos hn]
  have hle :=
    Unification.TimeFromReversibleWhole.shannonEntropy_le_log_support proc.final S hsupp
  rw [hS] at hle
  have hlog := log_ratio n m hn hm
  linarith

/-- Writing the commitment delivers heat at least `k_B T log (n / (n - m))`
to the bath. -/
theorem commitment_write_heat (R : CommitmentRecord bath) :
    bath.kT * Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) ≤ R.proc.heat := by
  have h := heat_ge_of_second_law R.proc
  rw [commitment_record_nats R] at h
  exact h

/-- The same bound in bits: heat at least `k_B T log 2` times the base-2 record. -/
theorem commitment_write_heat_bits (R : CommitmentRecord bath) :
    bath.kT * Real.log 2 *
        (Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) / Real.log 2) ≤
      R.proc.heat := by
  have h := commitment_write_heat R
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrew :
      bath.kT * Real.log 2 *
          (Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) / Real.log 2) =
        bath.kT * Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) := by
    field_simp [hlog]
  rw [hrew]
  exact h

/-- Erasing a memory that still holds the uncommitted uniform distribution on
`n` actions, down to a blank, costs at least `k_B T log n`. -/
theorem precommitment_erasure_heat {n : ℕ} (hn : 0 < n)
    (proc : ThermodynamicProcess (Ω := Fin n) bath) (ω₀ : Fin n)
    (hinit : proc.initial = @ProbDist.uniform (Fin n) _ ⟨⟨0, hn⟩⟩)
    (hfinal : proc.final = ProbDist.pointMass ω₀) :
    bath.kT * Real.log (n : ℝ) ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc ω₀ hfinal
  rw [hinit, entropy_uniform_pos hn] at h
  exact h

/-- Erasing a memory that holds only the surviving uniform distribution costs
at least `k_B T log (n - m)`. -/
theorem survivor_erasure_heat (R : CommitmentRecord bath) (ω₀ : Fin R.n)
    (erase : ThermodynamicProcess (Ω := Fin R.n) bath)
    (hinit : erase.initial = ProbDist.uniformOn R.surviving R.hne)
    (hfinal : erase.final = ProbDist.pointMass ω₀) :
    bath.kT * Real.log ((R.n - R.m : ℕ) : ℝ) ≤ erase.heat := by
  have h := erasure_to_pointMass_heat_ge erase ω₀ hfinal
  rw [hinit, shannonEntropy_uniformOn, R.hcard] at h
  exact h

/-- The gap between the uncommitted erasure floor and the survivor erasure
floor is the Landauer price of the record. -/
theorem erasure_floor_gap (n m : ℕ) (hn : 0 < n) (hm : m < n) :
    bath.kT * Real.log (n : ℝ) - bath.kT * Real.log ((n - m : ℕ) : ℝ) =
      bath.kT * Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by
  have hlog := log_ratio n m hn hm
  calc
    bath.kT * Real.log (n : ℝ) - bath.kT * Real.log ((n - m : ℕ) : ℝ)
        = bath.kT * (Real.log (n : ℝ) - Real.log ((n - m : ℕ) : ℝ)) := by ring
    _ = bath.kT * Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by rw [hlog]

/-- Two actions, one ruled out: the record is `log 2` nats. That is the drop
in `SelfOpaque.commitment_improves_prediction` when the sunk cost meets a
unit temptation. -/
theorem binary_record_matches_commitment :
    Real.log ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) =
      shannonEntropy (SelfOpaque.actionLaw 1 0) -
        shannonEntropy (SelfOpaque.actionLaw 1 1) := by
  have h := SelfOpaque.commitment_improves_prediction (temptation := (1 : ℚ)) (cost := 1)
    (by linarith) (by linarith)
  rw [h.1, h.2.1]
  have hcast : ((2 - 1 : ℕ) : ℝ) = 1 := by
    have : (2 - 1 : ℕ) = 1 := by decide
    rw [this]
    exact Nat.cast_one
  rw [hcast, div_one]
  ring

end Unification.Signalling.Record

#print axioms Unification.Signalling.Record.commitment_record_nats
#print axioms Unification.Signalling.Record.commitment_record_bits
#print axioms Unification.Signalling.Record.commitment_record_at_least
#print axioms Unification.Signalling.Record.commitment_write_heat
#print axioms Unification.Signalling.Record.commitment_write_heat_bits
#print axioms Unification.Signalling.Record.precommitment_erasure_heat
#print axioms Unification.Signalling.Record.survivor_erasure_heat
#print axioms Unification.Signalling.Record.erasure_floor_gap
#print axioms Unification.Signalling.Record.binary_record_matches_commitment
