import Unification.RegistrationHeat.WholeRecord

/-!
# The record of a rank-optimal whole

`WholeRecord.lean` takes `WholeRecord D` (each history in exactly one term of the whole, every term
registering some history) as a named hypothesis and proves the record has one cell per term. Its
heat bound for the cheapest whole (`rankRecord_heat_ge`) uses only a record with `R(n)` states. This
module asks for which `n` a whole with exactly `R(n) = Whole.separatedRank ℝ n` terms and
`WholeRecord` is known.

**THEOREMS.**
* `schoolbook_wholeRecord`: the schoolbook whole (`n³` terms, one per history) satisfies
  `WholeRecord` for every `n`.
* `rankOptimal_wholeRecord_one`: at `n = 1`, `R(1) = 1` and the schoolbook whole is a rank-optimal
  whole with `WholeRecord`.
* `strassenReal`, `strassenReal_wholeRecord`: Strassen's seven terms, over `ℝ`, satisfy
  `WholeRecord`; every history lies in exactly one term and term `0` holds two
  (`NineFourthsTime.strassen_cover_once`, `strassen_first_term_two`).
* `strassenReal_cells`: its record has `7` cells, and the library bounds `5 ≤ R(2) ≤ 7`.
* `rankOptimal_wholeRecord_two_iff`: Strassen's whole is rank-optimal exactly when `R(2) = 7`.
  With `R(2) = 7` as an input (Winograd 1971; **not in the library**), there is a rank-optimal
  whole over `ℝ` at `n = 2` with `WholeRecord` (`rankOptimal_wholeRecord_two`).

**NOT SHOWN.** `R(2) ≥ 7` (the library proves `R(2) ≥ 5` from `n ^ (9/4) ≤ R(n)`). For `n ≥ 3` the
library knows `R(n)` only up to `n ^ (9/4) ≤ R(n) ≤ C_ε n ^ (9/4 + ε)`; no whole with exactly
`R(n)` terms is exhibited, and nothing here shows that a rank-optimal whole can be chosen with
each history in one term. So `WholeRecord` for a rank-optimal whole is a theorem at `n = 1`, a
theorem given `R(2) = 7` at `n = 2`, and open for `n ≥ 3`.
-/

namespace Unification.RegistrationCore

open NineFourthsTime MergingRecord

noncomputable section

/-! ## The schoolbook whole -/

/-- **THEOREM**. The schoolbook whole registers each history in its own term. -/
theorem schoolbook_wholeRecord (n : ℕ) : WholeRecord (schoolbook ℝ n) where
  once x := ⟨x, (schoolbook_covers_iff x x).2 rfl, fun t ht => (schoolbook_covers_iff t x).1 ht⟩
  covers t := ⟨t, by
    classical
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (schoolbook_covers_iff t t).2 rfl⟩

/-- **THEOREM** (`n = 1`). `R(1) = 1`, and the schoolbook whole is a whole over `ℝ` with exactly
`R(1)` terms whose record is `WholeRecord`. -/
theorem rankOptimal_wholeRecord_one :
    Whole.separatedRank ℝ 1 = 1 ∧
      Fintype.card (Triple 1) = Whole.separatedRank ℝ 1 ∧ WholeRecord (schoolbook ℝ 1) := by
  have hle : Whole.separatedRank ℝ 1 ≤ 1 := by
    have := separatedRank_le_card (schoolbook ℝ 1)
    rwa [card_triple, one_pow] at this
  have hpos := TimeFromCancellation.separatedRank_pos ℝ (n := 1) le_rfl
  have hge : 1 ≤ Whole.separatedRank ℝ 1 := by exact_mod_cast hpos
  have h1 : Whole.separatedRank ℝ 1 = 1 := le_antisymm hle hge
  exact ⟨h1, by rw [card_triple, h1, one_pow], schoolbook_wholeRecord 1⟩

/-! ## Strassen's whole over `ℝ` -/

/-- Strassen's seven terms over `ℝ`. -/
def strassenReal : Decomp ℝ 2 (Fin 7) where
  u t a := (strassen.u t a : ℝ)
  v t b := (strassen.v t b : ℝ)
  w t c := (strassen.w t c : ℝ)
  spec a b c := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (strassen.spec a b c)
    simp only [Int.cast_sum, Int.cast_mul] at h
    rw [h]
    unfold matTensor
    split_ifs <;> simp

theorem strassenReal_covers_iff (t : Fin 7) (x : Triple 2) :
    Covers strassenReal t x ↔ Covers strassen t x := by
  simp only [Covers, strassenReal]
  rw [← Int.cast_mul, ← Int.cast_mul]
  exact Int.cast_ne_zero

theorem strassen_term_covers : ∀ t : Fin 7, ∃ x : Triple 2, Covers strassen t x := by
  unfold Covers
  decide

/-- **THEOREM**. Strassen's whole over `ℝ` satisfies `WholeRecord`. -/
theorem strassenReal_wholeRecord : WholeRecord strassenReal where
  once x := by
    obtain ⟨t, ht, huniq⟩ := strassen_cover_once x
    exact ⟨t, (strassenReal_covers_iff t x).2 ht,
      fun t' h' => huniq t' ((strassenReal_covers_iff t' x).1 h')⟩
  covers t := by
    classical
    obtain ⟨x, hx⟩ := strassen_term_covers t
    refine ⟨x, ?_⟩
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (strassenReal_covers_iff t x).2 hx

/-- **THEOREM**. The record of Strassen's whole has `7` cells, and the library gives
`5 ≤ R(2) ≤ 7`. -/
theorem strassenReal_cells :
    registrations (cellOf strassenReal strassenReal_wholeRecord.once) = 7 ∧
      5 ≤ Whole.separatedRank ℝ 2 ∧ Whole.separatedRank ℝ 2 ≤ 7 := by
  refine ⟨by rw [strassenReal_wholeRecord.registrations_eq, Fintype.card_fin], ?_, ?_⟩
  · have h := OmegaUpper.rpow_separatedOmega_le_separatedRank ℝ (n := 2) (by norm_num)
    rw [OmegaNetworks.separatedOmega_real] at h
    have h4 : (4 : ℝ) < (2 : ℝ) ^ ((9 : ℝ) / 4) := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (2 : ℝ) < 9 / 4)
      norm_num at this ⊢
      linarith
    have : (4 : ℝ) < Whole.separatedRank ℝ 2 := by push_cast at h; linarith
    have : 4 < Whole.separatedRank ℝ 2 := by exact_mod_cast this
    omega
  · have := separatedRank_le_card strassenReal
    rwa [Fintype.card_fin] at this

/-- **THEOREM**. Strassen's whole is rank-optimal exactly when `R(2) = 7`. -/
theorem rankOptimal_wholeRecord_two_iff :
    Fintype.card (Fin 7) = Whole.separatedRank ℝ 2 ↔ Whole.separatedRank ℝ 2 = 7 := by
  rw [Fintype.card_fin]; exact eq_comm

/-- **THEOREM** (given `R(2) = 7`). If `R(2) = 7` (Winograd's lower bound, an input here), there is
a whole over `ℝ` at `n = 2` with exactly `R(2)` terms whose record is `WholeRecord`; its record has
`R(2)` cells and its term `0` holds two histories. -/
theorem rankOptimal_wholeRecord_two (h7 : Whole.separatedRank ℝ 2 = 7) :
    ∃ D : Decomp ℝ 2 (Fin 7), Fintype.card (Fin 7) = Whole.separatedRank ℝ 2 ∧
      ∃ h : WholeRecord D, registrations (cellOf D h.once) = Whole.separatedRank ℝ 2 :=
  ⟨strassenReal, rankOptimal_wholeRecord_two_iff.2 h7, strassenReal_wholeRecord,
    by rw [strassenReal_wholeRecord.registrations_eq, Fintype.card_fin, h7]⟩

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.schoolbook_wholeRecord
#print axioms Unification.RegistrationCore.rankOptimal_wholeRecord_one
#print axioms Unification.RegistrationCore.strassenReal_covers_iff
#print axioms Unification.RegistrationCore.strassenReal_wholeRecord
#print axioms Unification.RegistrationCore.strassenReal_cells
#print axioms Unification.RegistrationCore.rankOptimal_wholeRecord_two_iff
#print axioms Unification.RegistrationCore.rankOptimal_wholeRecord_two
