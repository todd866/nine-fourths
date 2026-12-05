import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Unification.MixtureKraft

/-!
# Shannon entropy under mixing

A finite record with `n` entries has Shannon entropy at most `log n`. Uniform weights attain
the bound. A doubly stochastic matrix preserves total weight and cannot lower entropy.
-/

namespace Unification.MixingEntropy

open Landauer Matrix
open scoped BigOperators

variable {n : ℕ}

/-- The Shannon entropy of a probability vector on `Fin n` is at most `log n`. -/
theorem entropy_le_log (p : ProbDist (Fin n)) : shannonEntropy p ≤ Real.log (n : ℝ) := by
  simpa only [Fintype.card_fin] using shannonEntropy_le_log_card p

/-- The uniform probability vector on a nonempty `Fin n` attains the entropy bound. -/
alias entropy_uniform := Landauer.shannonEntropy_uniform_fin

/-- Apply a doubly stochastic matrix to the weights of a probability vector. -/
def mix {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin n))
    (p : ProbDist (Fin n)) : ProbDist (Fin n) where
  prob := M *ᵥ p.prob
  nonneg i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (nonneg_of_mem_doublyStochastic hM) (p.nonneg j)
  sum_eq_one := (sum_mulVec_of_mem_doublyStochastic hM).trans p.sum_eq_one

/-- Applying a doubly stochastic matrix to a record's weights cannot lower its Shannon entropy. -/
theorem doubly_stochastic_increases {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) (p : ProbDist (Fin n)) :
    shannonEntropy p ≤ shannonEntropy (mix hM p) := by
  let entropyTerm i := Real.negMulLog (p.prob i)
  calc
    shannonEntropy p = ∑ i, (M *ᵥ entropyTerm) i :=
      (sum_mulVec_of_mem_doublyStochastic hM).symm
    _ ≤ shannonEntropy (mix hM p) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact MixtureKraft.negMulLog_finset_sum_ge Finset.univ
        (fun j _ => nonneg_of_mem_doublyStochastic hM (i := i) (j := j))
        (sum_row_of_mem_doublyStochastic hM i) (fun j _ => p.nonneg j)

section Pinching

variable {κ : Type*} [DecidableEq κ]

private noncomputable def blockRow (block : Fin n → κ) (i : Fin n) : ProbDist (Fin n) :=
  ProbDist.uniformOn (Finset.univ.filter fun j => block j = block i) ⟨i, by simp⟩

/-- Each row assigns equal weight to all coordinates in its block and zero elsewhere. -/
noncomputable def blockAveragingMatrix (block : Fin n → κ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => (blockRow block i).prob

/-- The rows are normalized and symmetry gives the same normalization for columns. -/
theorem blockAveragingMatrix_mem_doublyStochastic (block : Fin n → κ) :
    blockAveragingMatrix block ∈ doublyStochastic ℝ (Fin n) := by
  have hrow (i : Fin n) : ∑ j, blockAveragingMatrix block i j = 1 :=
    (blockRow block i).sum_eq_one
  have hsymm (i j : Fin n) : blockAveragingMatrix block i j = blockAveragingMatrix block j i := by
    by_cases h : block i = block j
    · simp [blockAveragingMatrix, blockRow, ProbDist.uniformOn, h]
    · simp [blockAveragingMatrix, blockRow, ProbDist.uniformOn, h, Ne.symm h]
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => (blockRow block i).nonneg j, hrow, fun j => ?_⟩
  exact (Finset.sum_congr rfl fun i _ => hsymm i j).trans (hrow j)

/-- Replace each weight by the mean of the weights in its block. -/
noncomputable def pinchingDiag (block : Fin n → κ) (p : ProbDist (Fin n)) : ProbDist (Fin n) :=
  mix (blockAveragingMatrix_mem_doublyStochastic block) p

/-- The pinched weight is the original block's total weight divided by its size. -/
theorem pinchingDiag_prob (block : Fin n → κ) (p : ProbDist (Fin n)) (i : Fin n) :
    (pinchingDiag block p).prob i =
      (∑ j ∈ Finset.univ.filter (fun j => block j = block i), p.prob j) /
        ((Finset.univ.filter fun j => block j = block i).card : ℝ) := by
  change (∑ j, blockAveragingMatrix block i j * p.prob j) = _
  simp only [blockAveragingMatrix, Matrix.of_apply, blockRow, ProbDist.uniformOn, ite_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_comm _ _

/-- Block averaging cannot lower the Shannon entropy of the record's weights.

Reading (classical shadow of pinching). Erasing cross-block structure in measurement can only
spread the record's weights. The lost structure is what the record did not store.
-/
theorem pinching_diag_entropy (block : Fin n → κ) (p : ProbDist (Fin n)) :
    shannonEntropy p ≤ shannonEntropy (pinchingDiag block p) :=
  doubly_stochastic_increases (blockAveragingMatrix_mem_doublyStochastic block) p

end Pinching

#print axioms entropy_le_log
#print axioms entropy_uniform
#print axioms doubly_stochastic_increases
#print axioms pinching_diag_entropy

end Unification.MixingEntropy
