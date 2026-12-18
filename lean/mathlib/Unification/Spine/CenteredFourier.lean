import Whole.ZeitlinSide
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Centered finite Fourier transform on difference diagonals

Centered finite Fourier synthesis and analysis matrices on difference diagonals for square complex
matrices.

Reusable mathematical helper module under `Unification.Spine`; for the canonical seven-item
capstone theorem of the repository, see `Unification.Spine.emergent_spacetime`.
-/

namespace Unification.Spine.CenteredFourier

open Matrix Whole
open scoped BigOperators

variable {N : ℕ} [NeZero N]

/-- Replace the column index by the row minus the column. -/
def differenceCoordinates : Square N ℂ ≃ₗ[ℂ] Square N ℂ where
  toFun W := Matrix.of fun i d => W i (i - d)
  invFun W := Matrix.of fun i j => W i (i - j)
  left_inv W := by ext i j; simp
  right_inv W := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Column `k` is the character with exponent `k - ⌊N/2⌋` at a primitive root. -/
noncomputable def synthesis (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun i k => (ζ ^ i.val) ^ k.val / (ζ ^ i.val) ^ (N / 2)

/-- The analysis matrix transposes the synthesis matrix and inverts each entry, scaling by `1/N`. -/
noncomputable def analysis (ζ : ℂ) : Square N ℂ :=
  Matrix.of fun k i => ((synthesis ζ : Square N ℂ) i k)⁻¹ / N

/-- For a primitive `N`-th root `ζ` with `N > 0`, the product of synthesis and analysis
entries at frequency `k` is a normalized power of the ratio of the two row phases. -/
theorem synthesis_analysis_entry {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) (i l k : Fin N) :
    synthesis ζ i k * analysis ζ k l =
      ((ζ ^ i.val / ζ ^ l.val) ^ (N / 2))⁻¹ / N * (ζ ^ i.val / ζ ^ l.val) ^ k.val := by
  have hζ := hz.ne_zero (NeZero.ne N)
  simp only [synthesis, analysis, Matrix.of_apply, div_pow]
  field_simp [pow_ne_zero _ hζ]

/-- For a primitive `N`-th root `ζ` with `N > 0`, the synthesis matrix times the analysis
matrix is the identity. -/
theorem synthesis_mul_analysis {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    (synthesis ζ : Square N ℂ) * analysis ζ = 1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hζ := hz.ne_zero (NeZero.ne N)
  ext i l
  rw [Matrix.mul_apply]
  simp only [synthesis_analysis_entry hz, ← Finset.mul_sum]
  by_cases h : i = l
  · subst l
    simp [pow_ne_zero _ hζ, hN]
  · let x := ζ ^ i.val / ζ ^ l.val
    have hx : x ≠ 1 := by
      intro heq
      exact h (Fin.ext (hz.pow_inj i.isLt l.isLt ((div_eq_one_iff_eq
        (pow_ne_zero _ hζ)).mp heq)))
    have hxN : x ^ N = 1 := by
      dsimp [x]
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i.val N, Nat.mul_comm l.val N,
        pow_mul, pow_mul, hz.pow_eq_one]
      simp
    have hsum : ∑ k : Fin N, x ^ k.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      exact (mul_eq_zero.mp (by rw [geom_sum_mul, hxN, sub_self])).resolve_right (sub_ne_zero.mpr hx)
    change (x ^ (N / 2))⁻¹ / N * (∑ k : Fin N, x ^ k.val) = _
    rw [hsum, mul_zero]
    simp [h]

/-- The centered finite Fourier transform, separately on each difference diagonal.
The output indices are the row frequency and the difference diagonal. -/
noncomputable def centeredFourier {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) :
    Square N ℂ ≃ₗ[ℂ] Square N ℂ where
  toFun W := analysis ζ * differenceCoordinates W
  invFun A := differenceCoordinates.symm (synthesis ζ * A)
  left_inv W := by
    dsimp only
    rw [← Matrix.mul_assoc, synthesis_mul_analysis hz, one_mul, LinearEquiv.symm_apply_apply]
  right_inv A := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp (synthesis_mul_analysis hz), one_mul]
  map_add' W V := by rw [map_add, Matrix.mul_add]
  map_smul' c W := by simp

end Unification.Spine.CenteredFourier

#print axioms Unification.Spine.CenteredFourier.synthesis_analysis_entry
#print axioms Unification.Spine.CenteredFourier.synthesis_mul_analysis
