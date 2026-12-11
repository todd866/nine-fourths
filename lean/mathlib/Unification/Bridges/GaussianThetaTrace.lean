import Unification.ClockScaleJets
import Unification.WeilGapTheta

/-! # The Gaussian theta trace in length and squared-length coordinates

The lattice trace at length `x` equals the squared-gap theta kernel at `x ^ 2`.
Thus a length dilation by 16 becomes a dilation by 256 in the kernel argument,
and the same weighted trace occurs in both reciprocal laws after normalization.
At zero the identities use the totalized sums, whose value there is zero. -/

namespace Unification.Bridges.GaussianThetaTrace

open Unification.ClockScaleJets Unification.WeilGapTheta

/-- For every real length `x`, the integer lattice trace equals the squared-gap
theta kernel at `x ^ 2`. -/
theorem gaussianTheta_eq_theta_sq (x : ℝ) : gaussianTheta x = theta (x ^ 2) := by
  by_cases hx : x = 0
  · subst x
    simp [gaussianTheta, theta, HurwitzZeta.evenKernel_undef]
  · rw [gaussianTheta, ← (hasSum_squared_gaps (sq_pos_of_ne_zero hx)).tsum_eq]
    apply tsum_congr
    intro n
    simp [halfGap_eq, mul_right_comm]

/-- For every real `x`, the length trace with weights 1, 10 and 16 equals
27 times the normalized squared-gap mixture at `x ^ 2`. -/
theorem threeScaleTrace_eq_mixture_sq (x : ℝ) :
    threeScaleTrace gaussianTheta 16 10 x = 27 * mixture theta (x ^ 2) := by
  simp only [threeScaleTrace, mixture, gaussianTheta_eq_theta_sq, div_pow, mul_pow]
  norm_num
  ring

end Unification.Bridges.GaussianThetaTrace

#print axioms Unification.Bridges.GaussianThetaTrace.gaussianTheta_eq_theta_sq
#print axioms Unification.Bridges.GaussianThetaTrace.threeScaleTrace_eq_mixture_sq
