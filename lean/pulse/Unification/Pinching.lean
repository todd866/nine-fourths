import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Pinching by a finite partition

A block labelling `b` specifies the diagonal projections in the Lüders update with the
outcome ignored. The entry formula shows that pinching erases cross-block entries and
preserves every entry within a block.

**Reading.** The record is the centre of the block-diagonal description of the whole.
It carries the block labels, and its dimension belongs to that description. Measuring
in this model erases cross-block terms and retains the structure inside each block.

J. von Neumann, *Mathematische Grundlagen der Quantenmechanik* (1932),
chapter VI, “Der Meßprozeß”, gives the measurement context.
[Original edition](https://gdz.sub.uni-goettingen.de/id/PPN379400774).
G. Lüders, *Über die Zustandsänderung durch den Meßprozeß*, Ann. Phys. 8,
322–328 (1951), gives the projection update used here.
[English translation](https://doi.org/10.1002/andp.20065180904).
-/

namespace Unification.Pinching

open Matrix
open scoped BigOperators ComplexOrder

variable {n k : ℕ} (b : Fin n → Fin k)

/-- The diagonal projection onto the coordinates labelled `i`. -/
def blockProjection (i : Fin k) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun a => if b a = i then 1 else 0

/-- Sum the compressions to the blocks of `b`. -/
def pinching (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i : Fin k, blockProjection b i * ρ * blockProjection b i

theorem pinching_entry (ρ : Matrix (Fin n) (Fin n) ℂ) (a c : Fin n) :
    pinching b ρ a c = if b a = b c then ρ a c else 0 := by
  simp only [pinching, Matrix.sum_apply, blockProjection, mul_diagonal, diagonal_mul]
  calc
    _ = ∑ i : Fin k, if b a = i then (if b a = b c then ρ a c else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha : b a = i
      · subst i
        by_cases h : b a = b c
        · simp [h]
        · simp [h, Ne.symm h]
      · simp [ha]
    _ = _ := by simp

theorem pinching_idempotent (ρ : Matrix (Fin n) (Fin n) ℂ) :
    pinching b (pinching b ρ) = pinching b ρ := by
  ext a c
  by_cases h : b a = b c <;> simp [pinching_entry, h]

theorem pinching_trace (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (pinching b ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, pinching_entry]

private theorem blockProjection_conjTranspose (i : Fin k) :
    (blockProjection b i)ᴴ = blockProjection b i := by
  simp only [blockProjection, diagonal_conjTranspose]
  congr 1
  funext a
  change star (if b a = i then (1 : ℂ) else 0) = _
  split <;> simp

theorem pinching_posSemidef {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) :
    (pinching b ρ).PosSemidef := by
  unfold pinching
  refine Matrix.posSemidef_sum Finset.univ fun i _ => ?_
  simpa only [blockProjection_conjTranspose] using hρ.mul_mul_conjTranspose_same (blockProjection b i)

theorem pinching_commutes (ρ : Matrix (Fin n) (Fin n) ℂ) (i : Fin k) :
    blockProjection b i * pinching b ρ = pinching b ρ * blockProjection b i := by
  ext a c
  simp only [blockProjection, diagonal_mul, mul_diagonal, pinching_entry]
  by_cases h : b a = b c
  · simp [h, mul_comm]
  · simp [h]

theorem pinching_fixed_iff (ρ : Matrix (Fin n) (Fin n) ℂ) :
    pinching b ρ = ρ ↔ ∀ a c, b a ≠ b c → ρ a c = 0 := by
  constructor
  · intro hρ a c h
    rw [← hρ]
    simp [pinching_entry, h]
  · intro hρ
    ext a c
    by_cases h : b a = b c
    · simp [pinching_entry, h]
    · simp [pinching_entry, h, hρ a c h]

#print axioms pinching_idempotent
#print axioms pinching_trace
#print axioms pinching_entry
#print axioms pinching_posSemidef
#print axioms pinching_commutes
#print axioms pinching_fixed_iff

end Unification.Pinching
