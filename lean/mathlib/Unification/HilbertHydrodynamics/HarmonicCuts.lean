import Unification.HilbertHydrodynamics.HarmonicLayers

/-!
# The exact transfer through each finite cutoff

A cut ends either just before cell j or just after its lower mode.
Only one of the two disjoint layers crosses each cut.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def before (x : Ladder) (j : ℕ) := ∑ i ∈ Finset.range j, cell x i
def middle (x : Ladder) (j : ℕ) := before x j + (x j).1 ^ 2

theorem before_nonneg (x : Ladder) (j : ℕ) : 0 ≤ before x j :=
  Finset.sum_nonneg fun i _ => cell_pos x i

theorem middle_nonneg (x : Ladder) (j : ℕ) : 0 ≤ middle x j :=
  add_nonneg (before_nonneg _ _) (sq_nonneg _)

theorem before_succ (x : Ladder) (j : ℕ) : before x (j+1) = middle x j + (x j).2 ^ 2 := by
  rw [before, Finset.sum_range_succ, cell, middle, before, add_assoc]

theorem middle_succ (x : Ladder) (j : ℕ) :
    middle x (j+1) = middle x j + cell (shift x).2 j := by
  rw [middle, before_succ, add_assoc]
  rfl

theorem stable_inside (x : Ladder) (j : ℕ) : before (inside x) j = before x j := by
  simp only [before, inside_cell]

theorem stable_across (x : Ladder) (j : ℕ) : middle (across x) j = middle x j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [middle_succ, middle_succ, ih, across_cell]

theorem inside_loss (x : Ladder) (j : ℕ) :
    middle x j - middle (cycle x) j = (x j).1 ^ 2 - lower (x j).1 (x j).2 ^ 2 := by
  change middle x j - middle (across (inside x)) j = _
  rw [stable_across, middle, middle, stable_inside, add_sub_add_left_eq_sub]
  rfl

theorem across_loss (x : Ladder) (j : ℕ) :
    before x (j+1) - before (cycle x) (j+1) =
      (inside x j).2 ^ 2 - lower (inside x j).2 (inside x (j+1)).1 ^ 2 := by
  change before x (j+1) - before (across (inside x)) (j+1) = _
  rw [← stable_inside x, before_succ, before_succ, stable_across,
    add_sub_add_left_eq_sub, (across_pair _ _).1]

theorem cell_bound {x : Ladder} {E : ℝ} (h : Energy x E) (j : ℕ) : cell x j ≤ E := by
    have h' : HasSum (cell x) E := h
    have hs := h'.summable.sum_le_tsum {j} (fun i _ => cell_pos x i)
    rwa [Finset.sum_singleton, h'.tsum_eq] at hs

theorem inside_budget {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    ((x j).1 ^ 2) ^ 2 ≤ 4*(1+E) * (middle x j - middle (cycle x) j) := by
  rw [inside_loss]
  exact cost (ha j).2 (cell_bound he j)

theorem across_budget {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    ((x j).2 ^ 2) ^ 2 ≤ 4*(1+E) * (before x (j+1) - before (cycle x) (j+1)) := by
  have hi := (inside_energy x E).mpr he
  have bound := cell_bound ((energy_shift (inside x) E).mp hi) j
  have less : (x j).2 ≤ (inside x j).2 :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (denom_pos _ _).le)
  have h4 := pow_le_pow_left₀ (pow_nonneg (ha j).2 2) (pow_le_pow_left₀ (ha j).2 less 2) 2
  rw [across_loss]
  exact h4.trans (cost (aligned_inside ha (j+1)).1 (bound.trans (sub_le_self _ (sq_nonneg _))))

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.before_nonneg
#print axioms HilbertSpine.Harmonic.middle_nonneg
#print axioms HilbertSpine.Harmonic.before_succ
#print axioms HilbertSpine.Harmonic.middle_succ
#print axioms HilbertSpine.Harmonic.stable_inside
#print axioms HilbertSpine.Harmonic.stable_across
#print axioms HilbertSpine.Harmonic.inside_loss
#print axioms HilbertSpine.Harmonic.across_loss
#print axioms HilbertSpine.Harmonic.cell_bound
#print axioms HilbertSpine.Harmonic.inside_budget
#print axioms HilbertSpine.Harmonic.across_budget
