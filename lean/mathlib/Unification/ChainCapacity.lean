import Unification.ChainRequest
import Unification.FoldListening
import Unification.ModeRepertoire

/-!
# A target named before the surroundings are known

One word is written for the request. A later observation may be any
joint state. The receiver can use both to choose its binary action.
The guarantee concerns loss at each state, not only a mean over starts.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset FoldListening
variable {J H C P : Type*}

/-- At zero tolerance, a set of tasks admits a single best action exactly
when pooling them loses none of the value of knowing the request. -/
theorem pooling_exact (t : Finset J) (x y : J → ℝ) :
    (∑ j ∈ t, max (x j) (y j)) = max (∑ j ∈ t, x j) (∑ j ∈ t, y j) ↔
    ∃ a : Bool, ∀ j ∈ t, acceptable 0 (x j - y j) a := by
  constructor
  · intro eq
    by_cases h : ∃ j ∈ t, y j < x j
    · refine ⟨true, fun j hj => ?_⟩
      have le : y j ≤ x j := le_of_not_gt fun bad =>
        ((request_useful t x y).mpr ⟨h, j, hj, bad⟩).ne eq.symm
      simp only [acceptable, if_true]
      linarith
    · refine ⟨false, fun j hj => ?_⟩
      have le : x j ≤ y j := le_of_not_gt fun bad => h ⟨j, hj, bad⟩
      simpa [acceptable] using sub_nonpos.mpr le
  · rintro ⟨a,h⟩
    apply le_antisymm
    · by_contra! bad
      obtain ⟨⟨i, hi, u⟩, ⟨j, hj, v⟩⟩ := (request_useful t x y).mp bad
      have p := h i hi
      have q := h j hj
      cases a <;> simp [acceptable] at p q <;> linarith
    · exact max_le (sum_le_sum fun i _ => le_max_left _ _)
        (sum_le_sum fun i _ => le_max_right _ _)

/-- A message fixed before the challenge must separate every pair
that would require opposed choices at some later state. -/
theorem request_message (write : J → C) (d : J → H → ℝ) (e : ℝ) :
    (∃ read : C → H → Bool, ∀ j h, acceptable e (d j h) (read (write j) h)) ↔
      ∀ i j h, e < d i h → d j h < -e → write i ≠ write j := by
  rw [FoldTask.shared write (fun j h a => acceptable e (d j h) a)]
  constructor
  · intro works i j h hi hj eq
    obtain ⟨a, ok⟩ := works (write j) h
    have p := ok i eq
    have q := ok j rfl
    cases a <;> simp [acceptable] at p q <;> linarith
  · intro sep c h
    by_cases win : ∃ i, write i = c ∧ e < d i h
    · obtain ⟨i, hi, pos⟩ := win
      refine ⟨true, fun j hj => ?_⟩
      have le := le_of_not_gt fun bad => sep i j h pos bad (hi.trans hj.symm)
      simp only [acceptable, if_true]
      linarith
    · exact ⟨false, fun j hj => by
        simpa [acceptable] using (le_of_not_gt fun bad => win ⟨j,hj,bad⟩ : d j h ≤ e)⟩

/-- The phase law has to support the whole sign bank against detuning.
The decoding task only requires those words used by the chosen writer.
The reader observes the signs and the later state without error. -/
theorem request_bank (n : ℕ) (d : J → H → ℝ) (e D B L : ℝ)
    (hD : 0 ≤ D) (pos : 0 < L) :
    (ModeLock.supports (fun _ : Fin n => D) B L ∧
      ∃ (write : J → Fin n → Bool) (read : (Fin n → Bool) → H → Bool),
        ∀ j h, acceptable e (d j h) (read (write j) h)) ↔
    (n : ℝ) * Real.sqrt (L^2 + 4*D^2) ≤ B ∧
      ∃ write : J → Fin n → Bool, ∀ i j h, e < d i h → d j h < -e →
        write i ≠ write j := by
  rw [ModeLock.allocation _ _ _ (fun _ => hD) pos]
  simp only [request_message, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A group of pairwise conflicting targets gives a lower bound on
the number of distinct sign patterns, even with unrestricted decoding. -/
theorem request_clique [Fintype P] (n : ℕ) (d : J → H → ℝ) (e : ℝ)
    (pick : P → J)
    (clash : ∀ i j, i ≠ j → ∃ h, (e < d (pick i) h ∧ d (pick j) h < -e) ∨
      (e < d (pick j) h ∧ d (pick i) h < -e))
    (write : J → Fin n → Bool) (read : (Fin n → Bool) → H → Bool)
    (works : ∀ j h, acceptable e (d j h) (read (write j) h)) :
    Fintype.card P ≤ 2^n := by
  have sep := (request_message write d e).mp ⟨read, works⟩
  have inj : Function.Injective (fun i => write (pick i)) := by
    intro i j eq
    by_contra ne
    obtain ⟨h, pair⟩ := clash i j ne
    rcases pair with ⟨a,b⟩ | ⟨a,b⟩
    · exact sep _ _ h a b eq
    · exact sep _ _ h a b eq.symm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

/-- When the writer can already see the state, the answer itself is
one bit. This does not bound the cost of computing that answer. -/
theorem request_after_state (d : J → H → ℝ) :
    ∃ write : J → H → Bool, ∀ j h, acceptable 0 (d j h) (write j h) := by
  classical
  refine ⟨fun j h => decide (0 < d j h), fun j h => ?_⟩
  by_cases t : 0 < d j h <;> simp [acceptable, t] <;> linarith

end
end Unification.CellBio.Folding
