import OmegaBridge.GrainSqueeze
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Poly

namespace OmegaBridge

open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Upper
open OAI.LinearAlgebra.MatrixExponent.Upper.TensorClass
open OAI.LinearAlgebra.MatrixExponent.Upper.TagHeterogeneous

/-- The determinant tag floor and degeneration cap bound the same character value. -/
theorem determinant_is_squeeze (f : Character) (a b : ℕ) (hp : 0 < f.pX) :
    let branches := twoFamily (determinantQuotientTensor a b) (determinantKernelTensor a b)
    GrainSqueeze (f (ofTensor (determinantGradedTensor a b)) : ℝ)
      ((∑ i, (f (ofTensor (branches i)) : ℝ) ^ (1 / f.pX)) ^ f.pX)
      ((2 : ℝ) ^ f.pX * (f (ofTensor (polynomialTensor (a + 1) (b + 2))) : ℝ)) := by
  dsimp only
  refine ⟨?_, f.determinant_graded_le a b⟩
  rw [← ofTensor_determinant_uniform]
  exact f.shared_tag_optimized_of_pos (by decide : 0 < 2) _
    (determinant_family_value_pos f a b) hp

/-- The three-sector tag floor and degeneration cap bound the same character value. -/
theorem tripling_is_squeeze (f : Character) (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hp : 0 < f.pX) :
    let branches := threeFamily (polynomialTensor a h) (triplingMiddleTensor a h)
      (polynomialTensor a h)
    GrainSqueeze (f (ofTensor (triplingSectorTensor a h)) : ℝ)
      ((∑ i, (f (ofTensor (branches i)) : ℝ) ^ (1 / f.pX)) ^ f.pX)
      (f (ofTensor (polynomialTensor a (3 * h + a - 1))) : ℝ) := by
  dsimp only
  refine ⟨?_, f.tripling_graded_le a h ha hh⟩
  rw [← ofTensor_tripling_uniform]
  exact f.shared_tag_optimized_of_pos (by decide : 0 < 3) _
    (tripling_family_value_pos f a h ha hh) hp

end OmegaBridge
