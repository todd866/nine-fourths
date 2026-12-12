import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Unification.ClockScaleComposition
import Unification.ShearClockGenerator
import Mathlib.Tactic

/-! # Voltage-driven clocks in three radial geometries

In a steady two-dimensional annulus, `AnnularFlux.flux` assumes constant
radial flux `r V′(r) = C` for `r₀ < r < R`. Each ideal probe converts
its voltage relative to the inner electrode to angular phase rate with a
common gain κ. The AC Josephson model takes κ = 2e/ℏ. The conversion law and
the absence of loading by the readouts are physical assumptions.
-/

namespace Unification.AnnularVoltageClock

open Set

/-- The electrode potentials are continuous up to both boundaries. Flux is
specified only in the interior of a finite annulus. -/
structure AnnularFlux (V : ℝ → ℝ) (C r₀ R : ℝ) : Prop where
  inner_pos : 0 < r₀
  outer_gt : r₀ < R
  continuous : ContinuousOn V (Icc r₀ R)
  differentiable : ∀ r ∈ Ioo r₀ R, DifferentiableAt ℝ V r
  flux : ∀ r ∈ Ioo r₀ R, r * deriv V r = C

variable {V : ℝ → ℝ} {C r₀ R : ℝ}

/-- Cauchy's mean value theorem compares the potential to log radius. -/
theorem voltage_drop (h : AnnularFlux V C r₀ R) {r : ℝ} (hr : r ∈ Icc r₀ R) :
    V r - V r₀ = C * Real.log (r / r₀) := by
  rcases hr.1.eq_or_lt with hrfl | hlt
  · subst r; simp [h.inner_pos.ne']
  have subc : Icc r₀ r ⊆ Icc r₀ R := fun _ hx => ⟨hx.1, hx.2.trans hr.2⟩
  have subi : Ioo r₀ r ⊆ Ioo r₀ R := fun _ hx => ⟨hx.1, hx.2.trans_le hr.2⟩
  have hlog : ContinuousOn Real.log (Icc r₀ r) :=
    fun _ hx => (Real.continuousAt_log (h.inner_pos.trans_le hx.1).ne').continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_ratio_deriv_eq_ratio_slope V hlt (h.continuous.mono subc)
    (fun x hx => (h.differentiable x (subi hx)).differentiableWithinAt) Real.log hlog
    (fun _ hx => (Real.hasDerivAt_log (h.inner_pos.trans hx.1).ne').differentiableAt.differentiableWithinAt)
  have hs' := (h.inner_pos.trans hs.1).ne'
  rw [(Real.hasDerivAt_log hs').deriv] at he
  rw [Real.log_div (h.inner_pos.trans_le hr.1).ne' h.inner_pos.ne', ← h.flux s (subi hs)]
  calc
    V r - V r₀ = ((V r - V r₀) * s⁻¹) * s := by field_simp
    _ = ((Real.log r - Real.log r₀) * deriv V s) * s := by rw [he]
    _ = _ := by ring

/-- Fixing the voltage difference between the electrodes fixes the normalization. -/
theorem voltage_from_bias (h : AnnularFlux V C r₀ R) {r : ℝ} (hr : r ∈ Icc r₀ R) :
    V r - V r₀ = (V R - V r₀) * Real.log (r/r₀) / Real.log (R/r₀) := by
  rw [voltage_drop h hr, voltage_drop h ⟨h.outer_gt.le, le_rfl⟩]
  have hlog : 0 < Real.log (R/r₀) := Real.log_pos ((one_lt_div h.inner_pos).mpr h.outer_gt)
  field_simp

/-- Ideal angular phase rate of a probe referenced to the inner electrode. -/
def rate (κ : ℝ) (V : ℝ → ℝ) (r₀ r : ℝ) : ℝ := κ * (V r - V r₀)

/-- A radial multiplier m gives a rate proportional to log m. -/
theorem rate_at_tap (h : AnnularFlux V C r₀ R) (κ : ℝ) {m : ℝ}
    (hm : 1 ≤ m) (hin : m*r₀ ≤ R) : rate κ V r₀ (m*r₀) = (κ*C) * Real.log m := by
  rw [rate, voltage_drop h ⟨by nlinarith [h.inner_pos], hin⟩,
    mul_div_cancel_right₀ _ h.inner_pos.ne', mul_assoc]

open ShearSpectralZeta ShearClockGenerator in
/-- Each tap at an integer shear magnitude reproduces the corresponding
coordinate of the imposed logarithmic evolution after one common time calibration. -/
theorem annular_shear_phase (h : AnnularFlux V C r₀ R) (κ t : ℝ) {K : ℕ} (u : Mode K)
    (hin : (magnitude u : ℝ)*r₀ ≤ R) :
    phase (rate κ V r₀ ((magnitude u : ℝ)*r₀)) t = logEvolution K ((κ*C)*t) u u := by
  have hm : (1 : ℝ) ≤ magnitude u := by
    cases u <;> simp [magnitude]
  rw [rate_at_tap h κ hm hin, logEvolution, Matrix.diagonal_apply_eq, logRate_eq]
  unfold phase
  push_cast
  congr 1
  ring

/-- For in-range taps at m r₀ and 2 r₀ with nonzero gain times flux, the rate
ratio equals log m / log 2. -/
theorem tap_rate_ratio_at_two (h : AnnularFlux V C r₀ R) {κ m : ℝ} (hgain : κ*C ≠ 0)
    (hm : 1 ≤ m) (hin : m*r₀ ≤ R) (h₂ : 2*r₀ ≤ R) :
    rate κ V r₀ (m*r₀) / rate κ V r₀ (2*r₀) = Real.log m / Real.log 2 := by
  rw [rate_at_tap h κ hm hin, rate_at_tap h κ (by norm_num : (1 : ℝ) ≤ 2) h₂]
  exact mul_div_mul_left _ _ hgain

/-- The ratio of in-range annular rates at m r₀ and 2 r₀ equals f m / f 2
for every continuous dilation-additive f on positive scales with f 2 nonzero,
provided the gain times flux is nonzero. -/
theorem tap_rate_ratio_eq_dilation_ratio (h : AnnularFlux V C r₀ R) {κ m : ℝ}
    (hgain : κ*C ≠ 0) (hm : 1 ≤ m) (hin : m*r₀ ≤ R) (h₂ : 2*r₀ ≤ R)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) (hf : ClockScaleComposition.AdditiveUnderDilation f)
    (hf₂ : f 2 ≠ 0) : rate κ V r₀ (m*r₀) / rate κ V r₀ (2*r₀) = f m / f 2 :=
  (tap_rate_ratio_at_two h hgain hm hin h₂).trans
    (ClockScaleComposition.rate_ratio_at_two hc hf hf₂ (lt_of_lt_of_le zero_lt_one hm)).symm

/-- Under `AnnularFlux V C r₀ R`, if `κ*C ≠ 0` and `3*r₀ ≤ R`, the rate ratio
at 3r₀ and 2r₀ equals log 3 / log 2, independent of bias and gain. -/
theorem annular_three_two (h : AnnularFlux V C r₀ R) {κ : ℝ} (hgain : κ*C ≠ 0)
    (hin : 3*r₀ ≤ R) : rate κ V r₀ (3*r₀) / rate κ V r₀ (2*r₀) = Real.log 3 / Real.log 2 :=
  tap_rate_ratio_at_two h hgain (by norm_num) hin (by linarith [h.inner_pos])

/-- For nonzero gain times flux and an in-range tap at 3r₀, the ratio of the
annular rates at 3r₀ and 2r₀ is irrational. -/
theorem annular_three_two_irrational (h : AnnularFlux V C r₀ R) {κ : ℝ} (hgain : κ*C ≠ 0)
    (hin : 3*r₀ ≤ R) : Irrational (rate κ V r₀ (3*r₀) / rate κ V r₀ (2*r₀)) := by
  rw [annular_three_two h hgain hin]
  exact ShearClockGenerator.three_two_ratio_irrational

/-- Two further probe predictions use the multiplicative relations 4=2² and 6=2·3. -/
theorem four_and_six (h : AnnularFlux V C r₀ R) (κ : ℝ) (hin : 6*r₀ ≤ R) :
    rate κ V r₀ (4*r₀) = 2 * rate κ V r₀ (2*r₀) ∧
    rate κ V r₀ (6*r₀) = rate κ V r₀ (2*r₀) + rate κ V r₀ (3*r₀) := by
  have h2 := rate_at_tap h κ (by norm_num : (1:ℝ) ≤ 2) (by linarith [h.inner_pos])
  have h3 := rate_at_tap h κ (by norm_num : (1:ℝ) ≤ 3) (by linarith [h.inner_pos])
  have h4 := rate_at_tap h κ (by norm_num : (1:ℝ) ≤ 4) (by linarith [h.inner_pos])
  have h6 := rate_at_tap h κ (by norm_num : (1:ℝ) ≤ 6) hin
  rw [h2,h3,h4,h6, show (4:ℝ) = 2*2 by norm_num, show (6:ℝ) = 2*3 by norm_num,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
  constructor <;> ring

/-- In a planar uniform field the potential is affine in distance. -/
theorem planar_three_two (A E κ : ℝ) (hr : 0 < r₀) (hg : κ*E ≠ 0) :
    let V := fun r : ℝ => A + E*r
    rate κ V r₀ (3*r₀) / rate κ V r₀ (2*r₀) = 2 := by
  dsimp [rate]
  obtain ⟨hk, hE⟩ := mul_ne_zero_iff.mp hg
  ring_nf
  field_simp [hk,hE,hr.ne']

/-- A three-dimensional spherically symmetric solution has constant r²V′. -/
theorem spherical_flux (A C : ℝ) {r : ℝ} (hr : 0 < r) :
    r^2 * deriv (fun x : ℝ => A - C/x) r = C := by
  have hd := (hasDerivAt_const r A).sub ((hasDerivAt_const r C).div (hasDerivAt_id r) hr.ne')
  change r^2 * deriv ((fun _ : ℝ => A) - (fun _ : ℝ => C) / id) r = C
  rw [hd.deriv]
  dsimp
  field_simp [hr.ne']
  ring

/-- With the same reference and tap radii the spherical model predicts the ratio 4/3. -/
theorem spherical_three_two (A C κ : ℝ) (hr : 0 < r₀) (hg : κ*C ≠ 0) :
    let V := fun r : ℝ => A - C/r
    rate κ V r₀ (3*r₀) / rate κ V r₀ (2*r₀) = 4/3 := by
  dsimp [rate]
  obtain ⟨hk, hC⟩ := mul_ne_zero_iff.mp hg
  field_simp [hk,hC,hr.ne']
  ring_nf
  field_simp [hk,hC,hr.ne']

end Unification.AnnularVoltageClock

#print axioms Unification.AnnularVoltageClock.voltage_drop
#print axioms Unification.AnnularVoltageClock.voltage_from_bias
#print axioms Unification.AnnularVoltageClock.rate_at_tap
#print axioms Unification.AnnularVoltageClock.tap_rate_ratio_at_two
#print axioms Unification.AnnularVoltageClock.tap_rate_ratio_eq_dilation_ratio
#print axioms Unification.AnnularVoltageClock.annular_three_two
#print axioms Unification.AnnularVoltageClock.annular_three_two_irrational
#print axioms Unification.AnnularVoltageClock.four_and_six
#print axioms Unification.AnnularVoltageClock.planar_three_two
#print axioms Unification.AnnularVoltageClock.spherical_flux
#print axioms Unification.AnnularVoltageClock.spherical_three_two
#print axioms Unification.AnnularVoltageClock.annular_shear_phase
