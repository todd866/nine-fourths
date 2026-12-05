import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-!
# Resolution comparison and the orders of zeros

For the comparison `C(y)/k - C(y/k)`, the Mellin multiplier is
`1/k - exp(-s log k)`. Starting from the Dirichlet series of the jumps, the
cumulative count supplies an additional factor `1/s`. These two factors form
the readout considered here. The assertions concern the analytic transfer
once the transform of the measurement has been identified.
-/

namespace Unification.ClockRecordTransfer

open Complex Filter
open scoped Topology

noncomputable def delay (k : ℝ) (s : ℂ) : ℂ := exp (-s * (Real.log k : ℂ))

noncomputable def transfer (k : ℝ) (s : ℂ) : ℂ := (k : ℂ)⁻¹ - delay k s

noncomputable def readoutFactor (k : ℝ) (s : ℂ) : ℂ := transfer k s / s

theorem delay_norm {k : ℝ} (hk : 0 < k) (s : ℂ) :
    ‖delay k s‖ = k ^ (-s.re) := by
  rw [delay, Complex.norm_exp, Real.rpow_def_of_pos hk]
  simp [Complex.mul_re, mul_comm]

theorem delay_norm_gt {k : ℝ} (hk : 1 < k) {s : ℂ} (hs : s.re < 1) :
    1/k < ‖delay k s‖ := by
  rw [delay_norm (by linarith) s, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_lt_rpow_of_exponent_lt hk (by linarith)

theorem transfer_ne_zero {k : ℝ} (hk : 1 < k) {s : ℂ} (hs : s.re < 1) :
    transfer k s ≠ 0 := by
  intro h
  have he := (sub_eq_zero.mp h : (k : ℂ)⁻¹ = delay k s)
  have hn := congrArg norm he
  exact (delay_norm_gt hk hs).ne (by simpa [one_div, abs_of_pos (lt_trans zero_lt_one hk)] using hn)

/-- Reverse-triangle lower bound used to separate a readout zero from small
nonzero signal on a finite contour. -/
theorem readout_norm_lower {k : ℝ} (hk : 1 < k) (s : ℂ) :
    (k ^ (-s.re) - 1/k) / ‖s‖ ≤ ‖readoutFactor k s‖ := by
  rw [readoutFactor, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have h := norm_sub_norm_le (delay k s) ((k : ℂ)⁻¹)
  simpa only [delay_norm (lt_trans zero_lt_one hk), norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans zero_lt_one hk), one_div, transfer, norm_sub_rev (delay k s)] using h

private theorem delay_one {k : ℝ} (hk : 0 < k) : delay k 1 = (k : ℂ)⁻¹ := by
  simp only [delay, neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hk]

/-- Every exceptional point is on the line of real part one; consecutive ones
are separated in imaginary frequency by `2π/log k`. -/
theorem transfer_zero_iff {k : ℝ} (hk : 1 < k) (s : ℂ) :
    transfer k s = 0 ↔ ∃ n : ℤ, s = 1 + (n : ℂ)*(2*(Real.pi : ℂ)*I)/(Real.log k : ℂ) := by
  have hL : (Real.log k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hk).ne'
  rw [transfer, sub_eq_zero, ← delay_one (lt_trans zero_lt_one hk), eq_comm,
    delay, delay, Complex.exp_eq_exp_iff_exists_int]
  simp only [neg_one_mul]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    push_cast
    field_simp [hL]
    linear_combination -hn
  · rintro ⟨n, rfl⟩
    refine ⟨-n, ?_⟩
    push_cast
    field_simp [hL]
    ring

private theorem transfer_analytic (k : ℝ) (s : ℂ) : AnalyticAt ℂ (transfer k) s := by
  unfold transfer delay
  fun_prop

theorem transfer_derivative (k : ℝ) (s : ℂ) :
    HasDerivAt (transfer k) (delay k s * (Real.log k : ℂ)) s := by
  have hd := ((hasDerivAt_id s).neg.mul_const (Real.log k : ℂ)).cexp
  change HasDerivAt (fun x : ℂ ↦ (k : ℂ)⁻¹ - exp (-x * (Real.log k : ℂ))) _ s
  simpa [delay] using hd.const_sub ((k : ℂ)⁻¹)

theorem transfer_zero_order {k : ℝ} (hk : 1 < k) {s : ℂ} (hz : transfer k s = 0) :
    analyticOrderAt (transfer k) s = 1 := by
  apply (transfer_analytic k s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
  rw [(transfer_derivative k s).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (Real.log_pos hk).ne')

private theorem readout_unit {k : ℝ} (hk : 1 < k) {s : ℂ} (hs : s.re < 1) (hs₀ : s ≠ 0) :
    AnalyticAt ℂ (readoutFactor k) s ∧ readoutFactor k s ≠ 0 :=
  ⟨(transfer_analytic k s).div (by fun_prop) hs₀, div_ne_zero (transfer_ne_zero hk hs) hs₀⟩

theorem strip_order {k : ℝ} (hk : 1 < k) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) :
    analyticOrderAt (fun z ↦ readoutFactor k z * f z) s = analyticOrderAt f s := by
  have h := readout_unit hk hs₁ (fun h ↦ by simp [h] at hs₀)
  exact (analyticOrderAt_fun_mul h.1 hf).trans (by rw [h.1.analyticOrderAt_eq_zero.mpr h.2, zero_add])

/-- For meromorphic signals this also preserves pole orders; the library's order
convention in fact allows this identity for an arbitrary signal germ. -/
theorem strip_meromorphic_order {k : ℝ} (hk : 1 < k) {s : ℂ} (hs₀ : 0 < s.re)
    (hs₁ : s.re < 1) (f : ℂ → ℂ) :
    meromorphicOrderAt (fun z ↦ readoutFactor k z * f z) s = meromorphicOrderAt f s := by
  have h := readout_unit hk hs₁ (fun he ↦ by simp [he] at hs₀)
  exact meromorphicOrderAt_mul_of_ne_zero h.1 h.2

theorem strip_zeta_order {k : ℝ} (hk : 1 < k) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    analyticOrderAt (fun z ↦ readoutFactor k z * riemannZeta z) s = analyticOrderAt riemannZeta s :=
  strip_order hk hs₀ hs₁ (analyticOn_riemannZeta s (fun h ↦ by
    have : s = 1 := h
    simp [this] at hs₁))

/-- At the original simple zeta pole the analytic continuation of the measured
transform has finite limiting value `log k / k`. -/
theorem zeta_readout_limit_one {k : ℝ} (hk : 1 < k) :
    Tendsto (fun s ↦ readoutFactor k s * riemannZeta s) (𝓝[≠] 1)
      (𝓝 ((Real.log k : ℂ) / k)) := by
  have hd := (transfer_derivative k 1).tendsto_slope
  have hval : transfer k 1 = 0 := by simp [transfer, delay_one (lt_trans zero_lt_one hk)]
  have hdiv : Tendsto (fun s ↦ transfer k s / (s-1)) (𝓝[≠] 1)
      (𝓝 ((Real.log k : ℂ) / k)) := by
    have hsl : slope (transfer k) 1 = fun z ↦ transfer k z / (z - 1) := by
      funext z
      rw [slope_def_field, hval, sub_zero]
    simpa only [hsl, delay_one (lt_trans zero_lt_one hk), div_eq_mul_inv, mul_comm] using hd
  have hi : Tendsto (fun s : ℂ ↦ s) (𝓝[≠] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (hdiv.mul riemannZeta_residue_one).div hi one_ne_zero
  simp only [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 1 := hs
  dsimp [readoutFactor]
  field_simp [sub_ne_zero.mpr hs']

end Unification.ClockRecordTransfer

#print axioms Unification.ClockRecordTransfer.readout_norm_lower
#print axioms Unification.ClockRecordTransfer.delay_norm_gt
#print axioms Unification.ClockRecordTransfer.transfer_zero_iff
#print axioms Unification.ClockRecordTransfer.transfer_zero_order
#print axioms Unification.ClockRecordTransfer.strip_zeta_order
#print axioms Unification.ClockRecordTransfer.strip_meromorphic_order
#print axioms Unification.ClockRecordTransfer.zeta_readout_limit_one
