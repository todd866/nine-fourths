import Unification.CellBio.Folding.LastingFold

/-!
# A protein can pay to write its fold about once

A pattern of folds that is written costs heat: `k_B T log` of the number of patterns it
was picked from (`LastingFold.clearing_heat`). The energy for that comes from what the
chain and its water give up in folding, `cost + spare`: the cost of writing the one
pattern it ends in, and what is left over. What is left over is what holds the fold
together, and it is small.

* `tries`: writing `n` patterns, right or wrong, takes `n` times the cost.
* `one_record`: **if less is left over than one pattern costs, at most one is written.**
* `hundred`: a hundred places with three shapes each, and 36 bits or less to spare. At most
  one pattern is written.

**Reading.** So the search through patterns is not a series of records. It cannot be paid
for. Either the whole passes through them without a record, or it does not pass through
them. By premise 1 (docs/ONTOLOGY.md) what leaves no record takes no time, and `OneMove`
is that motion. `Rivals` works out the other ways it could be. That a protein is only just stable says the same: it has paid
for one record.

**Taken, not derived.** The heat law, that every pattern starts equally likely, and that a
written pattern is not got back for free. The figures are the usual rough ones: three
shapes a place, and a stability of 5 to 15 kcal/mol, which is about 12 to 36 bits.

**What this does not show.** The heat law excludes a search that is recorded. It does not
by itself say that an unrecorded one is outside time; for that see `Rivals`. Nor does it
say when the one record is written.
-/

namespace Unification.CellBio.Folding.Budget

open Unification.Landauer

variable {L : Type*} [Fintype L] [Nonempty L] [DecidableEq L] {bath : ThermalBath}

/-- Each pattern that is written costs the same again. -/
theorem tries {n : ℕ} (write : Fin n → RegistrationCycle bath (ProbDist.uniform (Ω := L)))
    {E : ℝ} (hE : ∑ i, (write i).totalHeat ≤ E) :
    n * (bath.kT * Real.log (Fintype.card L)) ≤ E := by
  refine le_trans ?_ hE
  calc _ = ∑ _i : Fin n, bath.kT * Real.log (Fintype.card L) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => LastingFold.clearing_heat (write i)

/-- **One record.** With less to spare than one pattern costs, at most one is written. -/
theorem one_record {n : ℕ} (write : Fin n → RegistrationCycle bath (ProbDist.uniform (Ω := L)))
    {spare : ℝ} (hs : spare < bath.kT * Real.log (Fintype.card L))
    (hE : ∑ i, (write i).totalHeat ≤ bath.kT * Real.log (Fintype.card L) + spare) :
    n ≤ 1 := by
  have h := tries write hE
  by_contra hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have h0 : 0 ≤ bath.kT * Real.log (Fintype.card L) :=
    mul_nonneg bath.kT_pos.le (Real.log_natCast_nonneg _)
  have := mul_le_mul_of_nonneg_right h2 h0
  linarith

/-- A hundred places with three shapes each and at most 36 bits to spare: one record. -/
theorem hundred {n : ℕ}
    (write : Fin n → RegistrationCycle bath (ProbDist.uniform (Ω := Fin 100 → Fin 3)))
    {spare : ℝ} (hs : spare ≤ 36 * (bath.kT * Real.log 2))
    (hE : ∑ i, (write i).totalHeat ≤
      bath.kT * Real.log (Fintype.card (Fin 100 → Fin 3)) + spare) : n ≤ 1 := by
  refine one_record write (hs.trans_lt ?_) hE
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hc : ((Fintype.card (Fin 100 → Fin 3) : ℕ) : ℝ) = 3 ^ 100 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc, Real.log_pow]
  have := mul_lt_mul_of_pos_left (show 36 * Real.log 2 < (100 : ℕ) * Real.log 3 by
    push_cast; linarith) bath.kT_pos
  linarith

#print axioms tries
#print axioms one_record
#print axioms hundred

end Unification.CellBio.Folding.Budget
