import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sufficient observation horizon for a known finite set of frequencies

A sum of exponentials with at most n terms is determined by its first
n samples at integer times. Apply this to the difference of intensities.
Equal conserved weights remove the diagonal terms. Repeated frequencies
are allowed throughout.
-/

noncomputable section
namespace HilbertSpine.Observation

open Finset
open scoped ComplexConjugate

/-- Annihilate one exponential by a first-order difference. -/
theorem moments {ι : Type} (s : Finset ι) (z c : ι → ℂ)
    (h : ∀ k : ℕ, k < s.card → ∑ j ∈ s, c j * z j ^ k = 0) :
    ∀ k : ℕ, ∑ j ∈ s, c j * z j ^ k = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i s hi ih =>
    let a (j : ι) := c j * (z j - z i)
    have diff (k : ℕ) :
        ∑ j ∈ s, a j * z j ^ k =
          ∑ j ∈ insert i s, c j * z j ^ (k+1) -
            z i * ∑ j ∈ insert i s, c j * z j ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi,
        show c i * z i ^ (k+1) - z i * (c i * z i ^ k) = 0 by ring, zero_add]
      exact Finset.sum_congr rfl (fun j _ => by unfold a; ring)
    have aux := ih a (by
      intro k hk
      rw [diff, h (k+1) (by rw [card_insert_of_notMem hi]; omega),
        h k (by rw [card_insert_of_notMem hi]; omega), mul_zero, sub_zero])
    intro k
    induction k with
    | zero => exact h 0 (by rw [card_insert_of_notMem hi]; omega)
    | succ k prev =>
      have step := (diff k).symm.trans (aux k)
      rwa [prev, mul_zero, sub_zero] at step

variable {ι : Type} [Fintype ι]

def intensity (z c : ι → ℂ) (k : ℕ) := ‖∑ j, c j * z j ^ k‖ ^ 2

def beat (z : ι → ℂ) (ij : ι × ι) := z ij.1 * conj (z ij.2)

theorem expand (z c : ι → ℂ) (k : ℕ) :
    (intensity z c k : ℂ) = ∑ ij : ι × ι, beat c ij * beat z ij ^ k := by
  rw [intensity, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [beat, map_mul, map_pow, mul_pow]
  ring

/-- With known frequencies, cancellations and coincident beats do not
obstruct future intensity prediction after this many exact samples. -/
theorem sufficient (z c b : ι → ℂ)
    (h : ∀ k : ℕ, k < Fintype.card ι ^ 2 → intensity z c k = intensity z b k) :
    ∀ k : ℕ, intensity z c k = intensity z b k := by
  have eq (k : ℕ) : intensity z c k = intensity z b k ↔
      ∑ ij : ι × ι, (beat c ij - beat b ij) * beat z ij ^ k = 0 := by
    rw [← Complex.ofReal_inj, expand, expand, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  intro k
  apply (eq k).mpr
  apply moments univ (beat z) (fun ij => beat c ij - beat b ij) _ k
  intro l hl
  exact (eq l).mp (h l (by simpa [sq] using hl))

/-- For unit phases and a common total weight, the diagonal cancels.
Only ordered pairs of different modes remain. -/
theorem off_diagonal (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (k : ℕ) :
    (intensity z c k : ℂ) = (↑(∑ i, ‖c i‖ ^ 2) : ℂ) +
      ∑ ij ∈ (univ : Finset ι).offDiag, beat c ij * beat z ij ^ k := by
  classical
  rw [expand, ← univ_product_univ, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
    sum_diag, Complex.ofReal_sum]
  simp [beat, Complex.mul_conj', hz]

theorem sufficient_equal_weight (z c b : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∑ i, ‖c i‖ ^ 2 = ∑ i, ‖b i‖ ^ 2)
    (h : ∀ k : ℕ, k < Fintype.card ι * (Fintype.card ι - 1) →
      intensity z c k = intensity z b k) :
    ∀ k : ℕ, intensity z c k = intensity z b k := by
  have eq (k : ℕ) : intensity z c k = intensity z b k ↔
      ∑ ij ∈ (univ : Finset ι).offDiag, (beat c ij - beat b ij) * beat z ij ^ k = 0 := by
    rw [← Complex.ofReal_inj, off_diagonal _ _ hz, off_diagonal _ _ hz,
      hw, add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  intro k
  apply (eq k).mpr
  apply moments univ.offDiag (beat z) (fun ij => beat c ij - beat b ij) _ k
  intro l hl
  exact (eq l).mp (h l (by simpa [offDiag_card, Nat.mul_sub] using hl))

end HilbertSpine.Observation

#print axioms HilbertSpine.Observation.moments
#print axioms HilbertSpine.Observation.expand
#print axioms HilbertSpine.Observation.sufficient
#print axioms HilbertSpine.Observation.off_diagonal
#print axioms HilbertSpine.Observation.sufficient_equal_weight
