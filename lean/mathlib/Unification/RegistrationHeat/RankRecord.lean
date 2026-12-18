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

**Toward `R(2) ≥ 7`** (the substitution step, over any field). `card_termWeight_ne_zero_ge`: for an
invertible `A₀`, at least `n²` terms have `u_t(A₀) ≠ 0` (the `A₀`-slice of the tensor is
`A₀ᵀ ⊗ 1`, of rank `n²`, and is a sum of one rank-one matrix per such term); so
`card_ge_sq_add_kills`: `|ι| ≥ n² + #{t : u_t(A₀) = 0}`. For `n = 2`, `R(2) ≥ 7` follows from an
invertible `A₀` at which three `A`-forms of every decomposition vanish; that is not shown (Strassen's
decomposition has such an `A₀`, a hypothetical six-term one is not ruled out here).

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


/-! ## Toward `R(2) ≥ 7`: the substitution step -/

section Substitution

open Matrix

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ} {ι : Type*} [Fintype ι]

/-- The weight `u_t(A₀) = Σ_a u_t(a) A₀(a)` of an `A`-matrix `A₀` in term `t`. -/
def termWeight (D : Decomp K n ι) (A₀ : Matrix (Fin n) (Fin n) K) (t : ι) : K :=
  ∑ a : Idx n, D.u t a * A₀ a.1 a.2

omit [DecidableEq K] in
theorem slice_eq (D : Decomp K n ι) (A₀ : Matrix (Fin n) (Fin n) K) (b c : Idx n) :
    ∑ t, termWeight D A₀ t * D.v t b * D.w t c =
      kroneckerMap (fun x y => x * y) A₀ᵀ (1 : Matrix (Fin n) (Fin n) K) b c := by
  have h : ∀ t, termWeight D A₀ t * D.v t b * D.w t c =
      ∑ a : Idx n, A₀ a.1 a.2 * (D.u t a * D.v t b * D.w t c) := by
    intro t; unfold termWeight; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, D.spec]
  rw [kroneckerMap_apply, transpose_apply, Fintype.sum_prod_type]
  by_cases h2 : b.2 = c.2
  · simp [matTensor, h2, Matrix.one_apply, ite_and]
  · simp [matTensor, h2]

/-- **THEOREM** (the terms that see an invertible matrix). For a decomposition of the `n × n`
matrix-multiplication tensor over a field and an invertible `A₀`, at least `n²` terms have
`u_t(A₀) ≠ 0`. -/
theorem card_termWeight_ne_zero_ge (D : Decomp K n ι) (A₀ : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A₀.det) :
    n ^ 2 ≤ Fintype.card {t // termWeight D A₀ t ≠ 0} := by
  classical
  set S := {t // termWeight D A₀ t ≠ 0}
  let X : Matrix (Idx n) S K := fun b t => termWeight D A₀ t.1 * D.v t.1 b
  let Y : Matrix S (Idx n) K := fun t c => D.w t.1 c
  have hXY : X * Y = kroneckerMap (fun x y => x * y) A₀ᵀ (1 : Matrix (Fin n) (Fin n) K) := by
    ext b c
    rw [← slice_eq D A₀ b c, Matrix.mul_apply]
    calc ∑ t : S, X b t * Y t c
        = ∑ t ∈ Finset.univ.filter (fun t => termWeight D A₀ t ≠ 0),
            termWeight D A₀ t * D.v t b * D.w t c :=
          (Finset.sum_subtype (Finset.univ.filter (fun t => termWeight D A₀ t ≠ 0))
            (fun t => by simp) (fun t => termWeight D A₀ t * D.v t b * D.w t c)).symm
      _ = ∑ t, termWeight D A₀ t * D.v t b * D.w t c :=
          Finset.sum_filter_of_ne fun t _ h => fun h0 => h (by rw [h0]; ring)
  have hunit : IsUnit (kroneckerMap (fun x y => x * y) A₀ᵀ (1 : Matrix (Fin n) (Fin n) K)) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_kronecker, det_transpose, det_one, one_pow, mul_one]
    exact hA.pow _
  have hr := rank_of_isUnit _ hunit
  have h1 : (X * Y).rank ≤ Fintype.card S := (rank_mul_le_left X Y).trans (rank_le_card_width X)
  rw [hXY, hr] at h1
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  rw [sq]; exact h1

/-- **THEOREM** (substitution: terms an invertible matrix kills). For a decomposition over a field
with `|ι|` terms and an invertible `A₀`, `|ι| ≥ n² + #{t : u_t(A₀) = 0}`. -/
theorem card_ge_sq_add_kills (D : Decomp K n ι) (A₀ : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A₀.det) :
    n ^ 2 + Fintype.card {t // termWeight D A₀ t = 0} ≤ Fintype.card ι := by
  classical
  have h := card_termWeight_ne_zero_ge D A₀ hA
  have e := Fintype.card_subtype_compl (fun t => termWeight D A₀ t = 0)
  have e2 : Fintype.card {t // termWeight D A₀ t = 0} + Fintype.card {t // ¬termWeight D A₀ t = 0} =
      Fintype.card ι := by
    rw [Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (fun t => termWeight D A₀ t = 0)
    omega
  have : Fintype.card {t // termWeight D A₀ t ≠ 0} = Fintype.card {t // ¬termWeight D A₀ t = 0} := rfl
  omega

end Substitution

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.schoolbook_wholeRecord
#print axioms Unification.RegistrationCore.rankOptimal_wholeRecord_one
#print axioms Unification.RegistrationCore.strassenReal_covers_iff
#print axioms Unification.RegistrationCore.strassenReal_wholeRecord
#print axioms Unification.RegistrationCore.strassenReal_cells
#print axioms Unification.RegistrationCore.rankOptimal_wholeRecord_two_iff
#print axioms Unification.RegistrationCore.rankOptimal_wholeRecord_two
#print axioms Unification.RegistrationCore.slice_eq
#print axioms Unification.RegistrationCore.card_termWeight_ne_zero_ge
#print axioms Unification.RegistrationCore.card_ge_sq_add_kills
