import Unification.HilbertHydrodynamics.HilbertModes

/-!
A fixed observation scale has a continuous flux on the energy space even
though the raw three-input test has no such extension. The gain is explicit
and depends on the test scale. No estimate uniform in that scale is claimed.
-/

noncomputable section
namespace HilbertSpine

open Filter Unification.OnsagerFlux Unification.RecordAnomalyD
open scoped Topology

private def mixed (u v w : Field) (r p : Wave) : ℝ :=
  (-Complex.I * kDot r (coeff u p) * cDot (coeff v (-p - r)) (coeff w r)).re

private theorem finite_norm (u : Field) (s : Finset Wave) :
    Real.sqrt (∑ p ∈ s, modeNorm (coeff u p) ^ 2) ≤ ‖u‖ := by
  have h := (energy u).summable.sum_le_tsum s (fun i _ => sq_nonneg _)
  rw [(energy u).tsum_eq] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (norm_nonneg _))

private theorem mixed_bound (u v w : Field) (r : Wave) (s : Finset Wave) :
    |∑ p ∈ s, mixed u v w r p| ≤ waveNorm r * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hi : Function.Injective (fun p : Wave => -p - r) := by
    intro x y h
    simpa using h
  have hv := finite_norm v (s.image (fun p => -p - r))
  rw [Finset.sum_image hi.injOn] at hv
  have hcs := (Real.sum_mul_le_sqrt_mul_sqrt s (fun p => modeNorm (coeff u p))
    (fun p => modeNorm (coeff v (-p - r)))).trans
    (mul_le_mul (finite_norm u s) hv (Real.sqrt_nonneg _) (norm_nonneg _))
  have hw : modeNorm (coeff w r) ≤ ‖w‖ := by
    rw [mode_norm]
    exact lp.norm_apply_le_norm (by norm_num) w r
  have hr := waveNorm_nonneg r
  calc
    _ ≤ ∑ p ∈ s, |mixed u v w r p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ s, waveNorm r * ‖w‖ *
        (modeNorm (coeff u p) * modeNorm (coeff v (-p - r))) := by
      refine Finset.sum_le_sum fun p _ => ?_
      unfold mixed
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hvw := (norm_cDot_le (coeff v (-p - r)) (coeff w r)).trans
        (mul_le_mul_of_nonneg_left hw (modeNorm_nonneg _))
      exact (mul_le_mul (norm_kDot_le r (coeff u p)) hvw (norm_nonneg _)
        (mul_nonneg hr (modeNorm_nonneg _))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hcs (mul_nonneg hr (norm_nonneg _))).trans_eq (by ring)

private theorem telescope (u v : Field) (r p : Wave) :
    modeFluxPair (coeff u) r p - modeFluxPair (coeff v) r p =
      mixed (u - v) u u r p + mixed v (u - v) u r p + mixed v v (u - v) r p := by
  have h (k : Wave) : coeff (u - v) k = coeff u k - coeff v k := rfl
  unfold modeFluxPair mixed
  simp only [h, kDot, cDot, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    Complex.sub_re]
  ring

def sensitivity (u v : Field) : ℝ := ‖u‖ ^ 2 + ‖v‖ * ‖u‖ + ‖v‖ ^ 2

theorem mode_response_bound (u v : Field) (r : Wave) :
    |(∑' p, modeFluxPair (coeff u) r p) - ∑' p, modeFluxPair (coeff v) r p| ≤
      waveNorm r * ‖u - v‖ * sensitivity u v := by
  have h := ((summable_modeFluxPair (square u) r).hasSum.sub
    (summable_modeFluxPair (square v) r).hasSum)
  apply le_of_tendsto h.abs
  refine .of_forall fun s => ?_
  simp only [telescope, Finset.sum_add_distrib]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans
    (add_le_add (mixed_bound (u-v) u u r s) (mixed_bound v (u-v) u r s)))
    (mixed_bound v v (u-v) r s)).trans
  unfold sensitivity
  exact le_of_eq (by ring)

def gain (K : ℝ) : ℝ :=
  ∑ r ∈ cubeFinset 3 ⌈2 * K⌉₊, lowPassWeight K r * waveNorm r

/-- Uniform Lipschitz control on every energy ball at each fixed positive scale. -/
theorem flux_error (u v : Field) {K : ℝ} (hK : 0 < K) :
    |energyFluxInf K (coeff u) - energyFluxInf K (coeff v)| ≤
      gain K * ‖u - v‖ * sensitivity u v := by
  unfold energyFluxInf gain
  rw [ite_eq_right hK.not_ge, ite_eq_right hK.not_ge, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun r _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (lowPassWeight_nonneg K r)]
  exact (mul_le_mul_of_nonneg_left (mode_response_bound u v r) (lowPassWeight_nonneg K r)).trans_eq
    (by ring)

theorem continuous_flux {K : ℝ} (hK : 0 < K) :
    Continuous (fun u : Field => energyFluxInf K (coeff u)) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun u : Field => gain K * ‖u - v‖ * sensitivity u v)
      (𝓝 v) (𝓝 (gain K * ‖v - v‖ * sensitivity v v)) := by
    apply Continuous.tendsto
    unfold sensitivity
    fun_prop
  rw [sub_self, norm_zero, mul_zero, zero_mul] at ht
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun u => by rw [Real.dist_eq]; exact flux_error u v hK) ht

end HilbertSpine

#print axioms HilbertSpine.mode_response_bound
#print axioms HilbertSpine.flux_error
#print axioms HilbertSpine.continuous_flux
