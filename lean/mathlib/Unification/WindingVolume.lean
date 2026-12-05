import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.MeanInequalities

/-!
# Volume and gain of winding readouts

The rows of a winding matrix give the gradients of the readout phases with
respect to the input phases. Their squared Euclidean lengths therefore give the
squared gains in normalized angular coordinates. The determinant is the signed
volume factor. For an integer winding matrix of full rank, its absolute value
is also the covering degree of the corresponding torus map.
-/

namespace Unification.WindingVolume

open Finset

/-- Squared volume is at most the product of the row energies (Hadamard). -/
theorem det_sq_le_prod_row_energy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2 := by
  let row (i : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A i)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let o := b.toBasis.orientation
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  have hmatrix : b.toBasis.toMatrix row = A.transpose := by
    ext i j
    rfl
  have h := o.abs_volumeForm_apply_le row
  rw [o.volumeForm_robust' b row, Module.Basis.det_apply, hmatrix, Matrix.det_transpose] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs, ← Finset.prod_pow, EuclideanSpace.real_norm_sq_eq, row,
    WithLp.ofLp_toLp] using hsq

/-- The determinant bound expressed through the mean squared row gain. -/
theorem det_sq_le_mean_row_energy_pow {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    A.det ^ 2 ≤ ((∑ i, ∑ j, A i j ^ 2) / d) ^ d := by
  let E (i : Fin d) : ℝ := ∑ j, A i j ^ 2
  have hE (i : Fin d) : 0 ≤ E i := Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  have hprod : 0 ≤ ∏ i, E i := Finset.prod_nonneg fun i _ ↦ hE i
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hGM : (∏ i, E i) ^ (d : ℝ)⁻¹ ≤ (∑ i, E i) / d := by
    simpa using Real.geom_mean_le_arith_mean univ (fun _ : Fin d ↦ (1 : ℝ)) E
      (fun _ _ ↦ zero_le_one) (by simpa using hdR) (fun i _ ↦ hE i)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hGM d
  rw [← Real.rpow_mul_natCast hprod, inv_mul_cancel₀ hdR.ne', Real.rpow_one] at h
  exact (det_sq_le_prod_row_energy A).trans h

/-- The squared degree bound for integer winding matrices. -/
theorem int_det_sq_le_mean_row_energy_pow {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℤ) :
    (A.det : ℝ) ^ 2 ≤ ((∑ i, ∑ j, (A i j : ℝ) ^ 2) / d) ^ d := by
  rw [Int.cast_det]
  exact det_sq_le_mean_row_energy_pow hd (A.map fun x ↦ (x : ℝ))

end Unification.WindingVolume
