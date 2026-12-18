import Unification.HilbertHydrodynamics.HarmonicCuts
import Unification.HilbertHydrodynamics.ChainDecay

/-!
# Energy moves past every fixed cut in the aligned sector

A fixed initial state evolves under the same two layers at every tick.
For nonnegative amplitudes each prefix energy decreases. The decrease
bounds the fourth power of the amplitude adjacent to the cut.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

def run (x : Ladder) (n : ℕ) : Ladder := cycle^[n] x

theorem step (x : Ladder) (n : ℕ) : run x (n+1) = cycle (run x n) :=
  Function.iterate_succ_apply' _ _ _

theorem conserved {x : Ladder} {E : ℝ} (he : Energy x E) (n : ℕ) :
    Energy (run x n) E ∧ Energy (cycle.symm^[n] x) E := by
  induction n with
  | zero => exact ⟨he,he⟩
  | succ n ih =>
    rw [step, Function.iterate_succ_apply', cycle_energy, inverse_energy]
    exact ih

theorem stays {x : Ladder} (h : Aligned x) (n : ℕ) : Aligned (run x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [step]
    exact aligned_across (aligned_inside ih)

theorem total_nonneg {x : Ladder} {E : ℝ} (h : Energy x E) : 0 ≤ E :=
  (cell_pos x 0).trans (cell_bound h 0)

theorem spend {f v : ℕ → ℝ} {C : ℝ} (hc : 0 < C) (hv : ∀ n, 0 ≤ v n)
    (h : ∀ n, (f n ^ 2)^2 ≤ C * (v n - v (n+1))) :
    Antitone v ∧ Summable (fun n => (f n ^ 2)^2) := by
  constructor
  · apply antitone_nat_of_succ_le
    intro n
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h n)) hc)
  · apply Chain.budget (v := fun n => C * v n) (fun n => sq_nonneg _)
      (fun n => mul_nonneg hc.le (hv n))
    intro n
    linarith only [h n]

theorem low_visits {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    Antitone (fun n => middle (run x n) j) ∧
    Summable (fun n => ((run x n j).1 ^ 2)^2) := by
  apply spend (f := fun n => (run x n j).1)
    (show 0 < 4*(1+E) by linarith [total_nonneg he]) (fun _ => middle_nonneg _ _)
  intro n
  rw [step]
  exact inside_budget (conserved he n).1 (stays ha n) j

theorem high_visits {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    Antitone (fun n => before (run x n) (j+1)) ∧
    Summable (fun n => ((run x n j).2 ^ 2)^2) := by
  apply spend (f := fun n => (run x n j).2)
    (show 0 < 4*(1+E) by linarith [total_nonneg he]) (fun _ => before_nonneg _ _)
  intro n
  rw [step]
  exact across_budget (conserved he n).1 (stays ha n) j

theorem square_limit {f : ℕ → ℝ} (h : Summable (fun n => (f n ^ 2)^2)) :
    Tendsto (fun n => f n ^ 2) atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq (sq_nonneg _), Real.sqrt_zero] using h.tendsto_atTop_zero.sqrt

theorem cell_limit {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    Tendsto (fun n => cell (run x n) j) atTop (𝓝 0) := by
  have l := square_limit (f := fun n => (run x n j).1) (low_visits he ha j).2
  have u := square_limit (f := fun n => (run x n j).2) (high_visits he ha j).2
  simpa only [cell, add_zero] using l.add u

theorem before_limit {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    Tendsto (fun n => before (run x n) j) atTop (𝓝 0) := by
  have h : Tendsto (fun n => before (run x n) j) atTop
      (𝓝 (∑ _i ∈ Finset.range j, (0:ℝ))) :=
    tendsto_finsetSum _ fun i _ => cell_limit he ha i
  simpa only [Finset.sum_const_zero] using h

theorem middle_limit {x : Ladder} {E : ℝ} (he : Energy x E) (ha : Aligned x) (j : ℕ) :
    Tendsto (fun n => middle (run x n) j) atTop (𝓝 0) := by
  have l := square_limit (f := fun n => (run x n j).1) (low_visits he ha j).2
  simpa only [middle, add_zero] using (before_limit he ha j).add l

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.step
#print axioms HilbertSpine.Harmonic.conserved
#print axioms HilbertSpine.Harmonic.stays
#print axioms HilbertSpine.Harmonic.total_nonneg
#print axioms HilbertSpine.Harmonic.spend
#print axioms HilbertSpine.Harmonic.low_visits
#print axioms HilbertSpine.Harmonic.high_visits
#print axioms HilbertSpine.Harmonic.square_limit
#print axioms HilbertSpine.Harmonic.cell_limit
#print axioms HilbertSpine.Harmonic.before_limit
#print axioms HilbertSpine.Harmonic.middle_limit
