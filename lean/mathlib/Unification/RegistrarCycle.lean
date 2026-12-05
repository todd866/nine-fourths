import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Checking a cycle of registrar writes and resets

Each input word selects a cell. The trace writes all selected cells, then resets them
in reverse order. On an initially empty registrar, the trace succeeds exactly when
the words are pairwise distinct. The input representation uses contiguous rows of bits.
-/

namespace Unification.SteadyRegistrar

/-- One operation on the memory. -/
inductive Op (Cell : Type*)
  /-- Write a record into a blank cell. -/
  | write (c : Cell)
  /-- Erase the record held in a cell, returning it to blank. -/
  | reset (c : Cell)

variable {Cell : Type*} [DecidableEq Cell]

/-- One step on the occupied set; `none` if illegal (writing an occupied cell, resetting a blank
one). -/
def step (s : Finset Cell) : Op Cell → Option (Finset Cell)
  | .write c => if c ∈ s then none else some (insert c s)
  | .reset c => if c ∈ s then some (s.erase c) else none

/-- Running a list of operations. -/
def run : Finset Cell → List (Op Cell) → Option (Finset Cell)
  | s, [] => some s
  | s, o :: os => (step s o).bind fun s' => run s' os

/-- Write the listed addresses, then reset them in reverse order. -/
def roundTrip (xs : List Cell) : List (Op Cell) :=
  xs.map Op.write ++ xs.reverse.map Op.reset

omit [DecidableEq Cell] in
private theorem roundTrip_cons (c : Cell) (xs : List Cell) :
    roundTrip (c :: xs) = Op.write c :: (roundTrip xs ++ [Op.reset c]) := by
  simp [roundTrip, List.reverse_cons, List.append_assoc]

/-- A round trip can precede any continuation precisely when all its addresses are
distinct and initially blank. The continuation sees the original occupied set. -/
private theorem run_roundTrip_then_iff (xs : List Cell) (s final : Finset Cell)
    (tail : List (Op Cell)) :
    run s (roundTrip xs ++ tail) = some final ↔
      xs.Nodup ∧ (∀ c ∈ xs, c ∉ s) ∧ run s tail = some final := by
  induction xs generalizing s tail with
  | nil => simp [roundTrip]
  | cons c xs ih =>
    by_cases hc : c ∈ s
    · simp [roundTrip_cons, run, step, hc]
    · have undo : run (insert c s) (Op.reset c :: tail) = run s tail := by
        simp [run, step, Finset.erase_insert hc]
      simp only [roundTrip_cons, List.cons_append, List.append_assoc, List.nil_append,
        run, step, hc, ite_false, Option.bind_some]
      rw [ih, undo]
      constructor
      · rintro ⟨hn, hfresh, htail⟩
        have hnot : c ∉ xs := fun h => hfresh c h (Finset.mem_insert_self _ _)
        refine ⟨List.nodup_cons.mpr ⟨hnot, hn⟩, ?_, htail⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · exact fun h => hfresh d hd (Finset.mem_insert_of_mem h)
      · rintro ⟨hn, hfresh, htail⟩
        obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
        refine ⟨hn, ?_, htail⟩
        intro d hd hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact hnot hd
        · exact hfresh d (List.mem_cons_of_mem _ hd) hs

/-- Every successful round trip returns to its starting state. Arbitrary initially
occupied cells are allowed, provided none of them occurs in the input list. -/
theorem run_roundTrip_iff (xs : List Cell) (s final : Finset Cell) :
    run s (roundTrip xs) = some final ↔
      xs.Nodup ∧ (∀ c ∈ xs, c ∉ s) ∧ s = final := by
  simpa [run] using run_roundTrip_then_iff xs s final []

/-- Operational acceptance of a batch of `m` cell addresses of `k` bits each.
The initial occupied set is empty and acceptance requires returning to empty. -/
def cycleAccepts (m k : Nat) (x : Fin (m * k) → Bool) : Bool :=
  decide (run ∅ (roundTrip (List.ofFn fun (i : Fin m) (b : Fin k) =>
    x (finProdFinEquiv (i, b)))) = some ∅)

/-- The cycle verifier and element distinctness compute the same Boolean function
on exactly the same input bits. -/
theorem cycleAccepts_eq_decide_injective (m k : Nat) (x : Fin (m * k) → Bool) :
    cycleAccepts m k x =
      decide (Function.Injective (fun (i : Fin m) (b : Fin k) => x (finProdFinEquiv (i, b)))) := by
  simp [cycleAccepts, run_roundTrip_iff, List.nodup_ofFn]

#print axioms run_roundTrip_iff
#print axioms cycleAccepts_eq_decide_injective

end Unification.SteadyRegistrar
