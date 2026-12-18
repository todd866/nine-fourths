import Unification.HilbertHydrodynamics.HarmonicPair

/-!
# Alternating disjoint pairs in an infinite ladder

Cell j holds amplitudes at levels 2j and 2j+1. One layer acts within
each cell, the other across cell boundaries and fixes the bottom mode.
Both maps are bijective on arbitrary signed data.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

abbrev Ladder := ℕ → ℝ × ℝ

def shift : Ladder ≃ ℝ × Ladder where
  toFun x := ((x 0).1, fun j => ((x j).2, (x (j+1)).1))
  invFun y j := (Nat.casesOn j y.1 (fun i => (y.2 i).2), (y.2 j).1)
  left_inv x := by funext j; cases j <;> rfl
  right_inv y := rfl

def inside : Ladder ≃ Ladder := Equiv.piCongrRight (fun _ => gate)

def across : Ladder ≃ Ladder :=
  shift.trans (((Equiv.refl ℝ).prodCongr inside).trans shift.symm)

def cycle : Ladder ≃ Ladder := inside.trans across

def Aligned (x : Ladder) := ∀ j, 0 ≤ (x j).1 ∧ 0 ≤ (x j).2

theorem across_pair (x : Ladder) (j : ℕ) :
    (across x j).2 = lower (x j).2 (x (j+1)).1 ∧
    (across x (j+1)).1 = upper (x j).2 (x (j+1)).1 := ⟨rfl, rfl⟩

theorem aligned_inside {x : Ladder} (h : Aligned x) : Aligned (inside x) :=
  fun j => nonneg (h j).1 (h j).2

theorem aligned_across {x : Ladder} (h : Aligned x) : Aligned (across x) := by
  intro j
  refine ⟨?_, (nonneg (h j).2 (h (j+1)).1).1⟩
  cases j with
  | zero => exact (h 0).1
  | succ j => exact (nonneg (h j).2 (h (j+1)).1).2

def cell (x : Ladder) (j : ℕ) := (x j).1 ^ 2 + (x j).2 ^ 2
def Energy (x : Ladder) (E : ℝ) := HasSum (cell x) E

theorem cell_pos (x : Ladder) (j : ℕ) : 0 ≤ cell x j := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem inside_cell (x : Ladder) (j : ℕ) : cell (inside x) j = cell x j :=
  balance (x j).1 (x j).2

theorem across_cell (x : Ladder) (j : ℕ) : cell (shift (across x)).2 j = cell (shift x).2 j :=
  balance (x j).2 (x (j+1)).1

theorem energy_shift (x : Ladder) (E : ℝ) :
    Energy x E ↔ Energy (shift x).2 (E - (x 0).1 ^ 2) := by
  have split (u : Ladder) (R : ℝ) (h : Energy u R) :
      Summable (fun j => (u j).1 ^ 2) ∧ Summable (fun j => (u j).2 ^ 2) :=
    ⟨Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
       (fun _ => le_add_of_nonneg_right (sq_nonneg _)) h.summable,
     Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
       (fun _ => le_add_of_nonneg_left (sq_nonneg _)) h.summable⟩
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := split x E h
    have tail : Summable (fun j => (x (j+1)).1 ^ 2) := (summable_nat_add_iff 1).mpr ha
    have e : (∑' j, ((x j).1 ^ 2 + (x j).2 ^ 2)) = E := h.tsum_eq
    rw [ha.tsum_add hb, ha.tsum_eq_zero_add] at e
    have eq : E - (x 0).1 ^ 2 =
        (∑' j, (x j).2 ^ 2) + ∑' j, (x (j+1)).1 ^ 2 := by linarith only [e]
    rw [eq]
    exact hb.hasSum.add tail.hasSum
  · intro h
    obtain ⟨hb,ht⟩ := split _ _ h
    change Summable (fun j => (x j).2 ^ 2) at hb
    change Summable (fun j => (x (j+1)).1 ^ 2) at ht
    have ha : Summable (fun j => (x j).1 ^ 2) := (summable_nat_add_iff 1).mp ht
    have e : (∑' j, ((x j).2 ^ 2 + (x (j+1)).1 ^ 2)) = E - (x 0).1 ^ 2 := h.tsum_eq
    rw [hb.tsum_add ht] at e
    have eq : E = (∑' j, (x j).1 ^ 2) + ∑' j, (x j).2 ^ 2 := by
      rw [ha.tsum_eq_zero_add]
      linarith only [e]
    rw [eq]
    exact ha.hasSum.add hb.hasSum

theorem inside_energy (x : Ladder) (E : ℝ) : Energy (inside x) E ↔ Energy x E := by
  simp only [Energy, funext (inside_cell x)]

theorem across_energy (x : Ladder) (E : ℝ) : Energy (across x) E ↔ Energy x E := by
  rw [energy_shift (across x), energy_shift x, Energy, funext (across_cell x)]
  rfl

theorem cycle_energy (x : Ladder) (E : ℝ) : Energy (cycle x) E ↔ Energy x E :=
  (across_energy (inside x) E).trans (inside_energy x E)

theorem inverse_energy (x : Ladder) (E : ℝ) : Energy (cycle.symm x) E ↔ Energy x E := by
  rw [← cycle_energy (cycle.symm x), Equiv.apply_symm_apply]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.across_pair
#print axioms HilbertSpine.Harmonic.aligned_inside
#print axioms HilbertSpine.Harmonic.aligned_across
#print axioms HilbertSpine.Harmonic.cell_pos
#print axioms HilbertSpine.Harmonic.inside_cell
#print axioms HilbertSpine.Harmonic.across_cell
#print axioms HilbertSpine.Harmonic.energy_shift
#print axioms HilbertSpine.Harmonic.inside_energy
#print axioms HilbertSpine.Harmonic.across_energy
#print axioms HilbertSpine.Harmonic.cycle_energy
#print axioms HilbertSpine.Harmonic.inverse_energy
