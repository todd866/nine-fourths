import Unification.WeakEntrainment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The phase-slip period

In the positive-drift regime of the Adler phase equation, the time per unit phase is
the reciprocal phase velocity. Integrating it over a full turn gives the slip period.

Reading: near locking, the two clocks spend longer and longer nearly agreeing before
slipping (critical slowing). The free beat is the record of their mismatch.
-/

namespace Unification.PhaseSlipPeriod

open Filter Real Set
open scoped Interval Topology

/-- The tangent half-angle primitive on a half turn centered at zero. -/
private theorem half_turn_integral {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ x in -(π / 2)..π / 2, 1 / (s ^ 2 * cos (x / 2) ^ 2 + t ^ 2 * sin (x / 2) ^ 2)) =
      4 / (s * t) * arctan (t / s) := by
  have hcos (x : ℝ) (hx : x ∈ uIcc (-(π / 2)) (π / 2)) : 0 < cos (x / 2) := by
    rw [uIcc_of_le (by linarith [pi_pos] : -(π / 2) ≤ π / 2)] at hx
    exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have hden (x : ℝ) (hx : x ∈ uIcc (-(π / 2)) (π / 2)) :
      0 < s ^ 2 * cos (x / 2) ^ 2 + t ^ 2 * sin (x / 2) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (pow_pos hs _) (pow_pos (hcos x hx) _)) (by positivity)
  have hderiv (x : ℝ) (hx : x ∈ uIcc (-(π / 2)) (π / 2)) :
      HasDerivAt (fun y => 2 / (s * t) * arctan (t / s * tan (y / 2)))
        (1 / (s ^ 2 * cos (x / 2) ^ 2 + t ^ 2 * sin (x / 2) ^ 2)) x := by
    have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x :=
      (hasDerivAt_id' x).div_const 2
    have htan_at : HasDerivAt tan (1 / cos (x / 2) ^ 2) (x / 2) :=
      hasDerivAt_tan (hcos x hx).ne'
    have htan : HasDerivAt (fun y : ℝ => tan (y / 2))
        (1 / 2 * (1 / cos (x / 2) ^ 2)) x := by
      simpa only [Function.comp_def, smul_eq_mul] using htan_at.scomp_of_eq x hhalf rfl
    have harg : HasDerivAt (fun y : ℝ => t / s * tan (y / 2))
        (t / s * (1 / 2 * (1 / cos (x / 2) ^ 2))) x :=
      htan.const_mul (t / s)
    have hprimitive := harg.arctan.const_mul (2 / (s * t))
    convert hprimitive using 1
    have harctan : 0 < 1 + (t / s * tan (x / 2)) ^ 2 := by positivity
    field_simp [hs.ne', ht.ne', (hcos x hx).ne', (hden x hx).ne', harctan.ne']
    rw [tan_eq_sin_div_cos]
    field_simp [(hcos x hx).ne']
  have hcont : ContinuousOn
      (fun x : ℝ => 1 / (s ^ 2 * cos (x / 2) ^ 2 + t ^ 2 * sin (x / 2) ^ 2))
      (uIcc (-(π / 2)) (π / 2)) := by
    have hhalf : Continuous (fun x : ℝ => x / 2) := continuous_id.div_const 2
    exact continuousOn_const.div
      ((continuous_const.mul ((continuous_cos.comp hhalf).pow 2)).add
        (continuous_const.mul ((continuous_sin.comp hhalf).pow 2))).continuousOn
      (fun x hx => (hden x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [show π / 2 / 2 = π / 4 by ring, show -(π / 2) / 2 = -(π / 4) by ring,
    tan_neg, tan_pi_div_four, mul_one, mul_neg, arctan_neg]
  ring

/-- For positive drift, the reciprocal Adler phase speed integrates to a closed form. -/
theorem slip_integral {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    (∫ φ in (0 : ℝ)..2 * π, 1 / (a - b * sin φ)) = 2 * π / √(a ^ 2 - b ^ 2) := by
  let f := fun φ : ℝ => 1 / (a - b * sin φ)
  let s := √(a - b)
  let t := √(a + b)
  have hs : 0 < s := sqrt_pos.2 (sub_pos.2 hab)
  have ht : 0 < t := sqrt_pos.2 (by linarith)
  have hs_sq : s ^ 2 = a - b := sq_sqrt (sub_nonneg.2 hab.le)
  have ht_sq : t ^ 2 = a + b := sq_sqrt (by linarith)
  have hst : s * t = √(a ^ 2 - b ^ 2) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, sqrt_mul (sub_nonneg.2 hab.le)]
  have hcont : Continuous f := by
    refine continuous_const.div (continuous_const.sub (continuous_const.mul continuous_sin)) ?_
    intro φ
    exact (sub_pos.2 ((mul_le_of_le_one_right hb (sin_le_one φ)).trans_lt hab)).ne'
  have hcos_double (x : ℝ) : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    simpa only [show 2 * (x / 2) = x by ring] using cos_two_mul' (x / 2)
  have hfirst :
      (∫ φ in (0 : ℝ)..π, f φ) = 4 / (s * t) * arctan (t / s) := by
    calc
      _ = ∫ x in -(π / 2)..π / 2, f (x + π / 2) := by
        rw [intervalIntegral.integral_comp_add_right,
          show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring]
      _ = _ := by
        rw [← half_turn_integral hs ht]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [f]
        rw [sin_add_pi_div_two, hs_sq, ht_sq, hcos_double]
        congr 1
        linear_combination -a * (sin_sq_add_cos_sq (x / 2))
  have hsecond :
      (∫ φ in π..2 * π, f φ) = 4 / (t * s) * arctan (s / t) := by
    calc
      _ = ∫ x in -(π / 2)..π / 2, f (x + (π / 2 + π)) := by
        rw [intervalIntegral.integral_comp_add_right,
          show -(π / 2) + (π / 2 + π) = π by ring,
          show π / 2 + (π / 2 + π) = 2 * π by ring]
      _ = _ := by
        rw [← half_turn_integral ht hs]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [f]
        rw [← add_assoc, sin_add_pi, sin_add_pi_div_two, hs_sq, ht_sq, hcos_double]
        congr 1
        linear_combination -a * (sin_sq_add_cos_sq (x / 2))
  change (∫ φ in (0 : ℝ)..2 * π, f φ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 π) (hcont.intervalIntegrable π (2 * π)),
    hfirst, hsecond, mul_comm t s, ← hst, ← mul_add,
    show s / t = (t / s)⁻¹ by rw [inv_div], arctan_inv_of_pos (div_pos ht hs)]
  ring

#print axioms slip_integral

/-- The time in the Adler model for one full turn of the relative phase. -/
noncomputable def slipPeriod (Δω K : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..2 * π, 1 / WeakEntrainment.adlerRate Δω (2 * K) φ

/-- Above the locking threshold, the time per slip is the reciprocal-speed integral. -/
theorem slip_period {Δω K : ℝ} (hK : 0 ≤ K) (hΔω : 2 * K < Δω) :
    slipPeriod Δω K = 2 * π / √(Δω ^ 2 - 4 * K ^ 2) := by
  simpa only [slipPeriod, WeakEntrainment.adlerRate, show (2 * K) ^ 2 = 4 * K ^ 2 by ring]
    using slip_integral (show 0 ≤ 2 * K by positivity) hΔω

/-- The Adler model for a phase trajectory over the elapsed-time interval. -/
def FollowsAdler (Δω K : ℝ) (phase : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop :=
  ∀ t ∈ uIcc t₀ t₁, HasDerivAt phase (WeakEntrainment.adlerRate Δω (2 * K) (phase t)) t

/-- A full turn from any initial phase takes one slip period along an Adler trajectory. -/
theorem elapsed_eq_slip_period {Δω K t₀ t₁ : ℝ} {phase : ℝ → ℝ}
    (hK : 0 ≤ K) (hΔω : 2 * K < Δω) (hAdler : FollowsAdler Δω K phase t₀ t₁)
    (hturn : phase t₁ = phase t₀ + 2 * π) :
    t₁ - t₀ = slipPeriod Δω K := by
  let f := fun φ : ℝ => 1 / WeakEntrainment.adlerRate Δω (2 * K) φ
  have hnonneg : 0 ≤ 2 * K := by positivity
  have hrate (φ : ℝ) : WeakEntrainment.adlerRate Δω (2 * K) φ ≠ 0 :=
    WeakEntrainment.adler_no_lock hnonneg
      (by simpa only [abs_of_pos (hnonneg.trans_lt hΔω)] using hΔω) φ
  have hcont : Continuous f := continuous_const.div
    (continuous_const.sub (continuous_const.mul continuous_sin)) hrate
  have hderiv (t : ℝ) (ht : t ∈ uIcc t₀ t₁) :
      HasDerivAt (fun u => ∫ φ in phase t₀..phase u, f φ) 1 t := by
    have hprimitive := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (phase t₀) (phase t))
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    simpa only [Function.comp_def, f, smul_eq_mul, ← mul_div_assoc, mul_one,
      div_self (hrate (phase t))] using hprimitive.scomp_of_eq t (hAdler t ht) rfl
  have htime := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_const.intervalIntegrable t₀ t₁)
  have hperiodic : Function.Periodic f (2 * π) := by
    intro φ
    simp only [f, WeakEntrainment.adlerRate, sin_periodic φ]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_same,
    sub_zero, hturn, hperiodic.intervalIntegral_add_eq (phase t₀) 0, zero_add, slipPeriod, f]
    using htime

/-- The period tends to positive infinity as the mismatch approaches the threshold from above. -/
theorem slip_period_diverges {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun Δω => slipPeriod Δω K) (𝓝[>] (2 * K)) atTop := by
  have hgap : ∀ᶠ Δω : ℝ in 𝓝[>] (2 * K), Δω ∈ Ioi (2 * K) := eventually_mem_nhdsWithin
  have hroot : Tendsto (fun Δω : ℝ => √(Δω ^ 2 - 4 * K ^ 2)) (𝓝[>] (2 * K)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun Δω : ℝ => √(Δω ^ 2 - 4 * K ^ 2)) :=
        continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const)
      have hthreshold : (2 * K) ^ 2 - 4 * K ^ 2 = 0 := by ring
      simpa only [ContinuousWithinAt, hthreshold, sqrt_zero] using
        hcont.continuousAt.continuousWithinAt (x := 2 * K) (s := Ioi (2 * K))
    · filter_upwards [hgap] with Δω hΔω
      change 0 < √(Δω ^ 2 - 4 * K ^ 2)
      rw [sqrt_pos, show Δω ^ 2 - 4 * K ^ 2 = (Δω - 2 * K) * (Δω + 2 * K) by ring]
      exact mul_pos (sub_pos.2 hΔω) (by linarith [mem_Ioi.1 hΔω])
  have hlim : Tendsto (fun Δω : ℝ => 2 * π / √(Δω ^ 2 - 4 * K ^ 2))
      (𝓝[>] (2 * K)) atTop := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using hroot.inv_tendsto_nhdsGT_zero.const_mul_atTop
      (mul_pos two_pos pi_pos)
  refine hlim.congr' ?_
  filter_upwards [hgap] with Δω hΔω
  exact (slip_period hK hΔω).symm

/-- At positive coupling, multiplying the period by the square root of the excess mismatch
gives a finite positive limit. This is the coefficient of the inverse square-root divergence. -/
theorem slip_period_asymptotic {K : ℝ} (hK : 0 < K) :
    Tendsto (fun Δω => slipPeriod Δω K * √(Δω - 2 * K))
      (𝓝[>] (2 * K)) (𝓝 (2 * π / √(4 * K))) := by
  have hsum : 2 * K + 2 * K = 4 * K := by ring
  have hcont : ContinuousAt (fun Δω : ℝ => 2 * π / √(Δω + 2 * K)) (2 * K) :=
    continuousAt_const.div ((continuous_id.add continuous_const).continuousAt.sqrt)
      (sqrt_pos.2 (by positivity)).ne'
  have hlim : Tendsto (fun Δω : ℝ => 2 * π / √(Δω + 2 * K))
      (𝓝[>] (2 * K)) (𝓝 (2 * π / √(4 * K))) := by
    simpa only [ContinuousWithinAt, hsum] using hcont.continuousWithinAt (s := Ioi (2 * K))
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := 2 * K) (s := Ioi (2 * K))] with Δω hΔω
  have hgap : 0 < Δω - 2 * K := sub_pos.2 hΔω
  rw [slip_period hK.le hΔω,
    show Δω ^ 2 - 4 * K ^ 2 = (Δω - 2 * K) * (Δω + 2 * K) by ring,
    sqrt_mul hgap.le, mul_comm (√(Δω - 2 * K)), ← div_div,
    div_mul_cancel₀ _ (sqrt_pos.2 hgap).ne']

/-- With zero coupling and positive mismatch, the phase slips at the free beat period. -/
theorem beat_limit {Δω : ℝ} (hΔω : 0 < Δω) :
    slipPeriod Δω 0 = 2 * π / Δω := by
  rw [slip_period (K := 0) le_rfl (by simpa only [mul_zero] using hΔω)]
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, sqrt_sq hΔω.le]

#print axioms slip_period
#print axioms elapsed_eq_slip_period
#print axioms slip_period_diverges
#print axioms slip_period_asymptotic
#print axioms beat_limit

end Unification.PhaseSlipPeriod
