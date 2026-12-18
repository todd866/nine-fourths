import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic

/-!
# A finite positive Gibbs control for reflection-symmetric partition functions

Attach a finite subsystem with energies `0, L, 2L` and respective multiplicities
`1, 10, 16`, where `L = log 16`. Its gap is an integer multiple of the existing
prime frequency `log 2`. Its completed partition factor has reflection symmetry
and two explicit off-line zeros. Tensoring the zeta partition sum by this factor
retains a simple real pole. The control concerns partition functions.
-/

namespace Unification.PrimeGasControl

open Complex Filter
open scoped Topology

noncomputable def gap : ℝ := Real.log 16

theorem gap_eq_four_log_two : gap = 4 * Real.log 2 := by
  change Real.log 16 = _
  rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
  norm_num

private theorem gap_pos : 0 < gap := Real.log_pos (by norm_num)

noncomputable def weight (s : ℂ) : ℂ := exp (-s * gap)

noncomputable def factor (s : ℂ) : ℂ := (1 + 2 * weight s) * (1 + 8 * weight s)

/-- The positive state multiplicities of the three energy levels are 1, 10 and 16. -/
theorem finite_gibbs_sum (s : ℂ) :
    factor s = 1 + 10 * exp (-s * gap) + 16 * exp (-s * (2 * gap)) := by
  rw [show -s * (2 * (gap : ℂ)) = -s * gap + -s * gap by ring, Complex.exp_add]
  unfold factor weight
  ring

theorem state_count : factor 0 = 27 := by norm_num [factor, weight]

private theorem exp_log_two : exp (Real.log 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

/-- On the real temperature axis every Gibbs factor is strictly positive. -/
theorem factor_positive_real (β : ℝ) : ∃ a : ℝ, 0 < a ∧ factor β = (a : ℂ) := by
  refine ⟨(1 + 2 * Real.exp (-β * gap)) * (1 + 8 * Real.exp (-β * gap)), by positivity, ?_⟩
  simp [factor, weight, Complex.ofReal_exp]

noncomputable def centering (s : ℂ) : ℂ := exp ((s - 1/2) * gap)

private theorem center_times_weight (s : ℂ) : centering s * weight s = 1 / 4 := by
  unfold centering weight
  rw [← Complex.exp_add, gap_eq_four_log_two]
  push_cast
  rw [show (s - 1 / 2) * (4 * (Real.log 2 : ℂ)) + -s * (4 * (Real.log 2 : ℂ))
      = -((2 : ℕ) * (Real.log 2 : ℂ)) by push_cast; ring]
  rw [Complex.exp_neg, Complex.exp_nat_mul, exp_log_two]
  norm_num

/-- Centering puts the positive exponential weights in a reciprocal pair. -/
theorem completed_factor (s : ℂ) :
    centering s * factor s =
      exp ((s - 1/2) * gap) + 5/2 + exp ((1/2 - s) * gap) := by
  have hc : centering s ≠ 0 := Complex.exp_ne_zero _
  have hw : weight s = 1 / (4 * centering s) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hc)).mpr
    linear_combination 4 * center_times_weight s
  rw [show (1 / 2 - s) * gap = -((s - 1 / 2) * gap) by ring, Complex.exp_neg]
  change centering s * factor s = centering s + 5/2 + (centering s)⁻¹
  rw [factor, hw]
  field_simp
  ring

theorem completed_factor_one_sub (s : ℂ) :
    centering (1-s) * factor (1-s) = centering s * factor s := by
  rw [completed_factor, completed_factor]
  rw [show 1 - s - 1 / 2 = 1 / 2 - s by ring,
      show 1 / 2 - (1 - s) = s - 1 / 2 by ring]
  ring

/-- Multiplying the completed zeta function preserves its exact reflection symmetry. -/
theorem completed_product_one_sub (s : ℂ) :
    (centering (1-s) * factor (1-s)) * completedRiemannZeta (1-s) =
      (centering s * factor s) * completedRiemannZeta s := by
  rw [completed_factor_one_sub, completedRiemannZeta_one_sub]

noncomputable def zeroAt (k : ℕ) : ℂ := (k : ℂ) / 4 + ((Real.pi : ℂ) / gap) * I

private theorem weight_zeroAt (k : ℕ) : weight (zeroAt k) = -((2 : ℂ)^k)⁻¹ := by
  have hL : (gap : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr gap_pos.ne'
  have he : -(zeroAt k) * gap = -((k : ℂ) * (Real.log 2 : ℂ)) + -((Real.pi : ℂ) * I) := by
    unfold zeroAt
    field_simp [hL]
    rw [gap_eq_four_log_two]
    push_cast
    ring
  rw [weight, he, Complex.exp_add, Complex.exp_neg_pi_mul_I, Complex.exp_neg,
      Complex.exp_nat_mul, exp_log_two]
  ring

theorem factor_explicit_zeros : factor (zeroAt 1) = 0 ∧ factor (zeroAt 3) = 0 := by
  norm_num [factor, weight_zeroAt]

theorem zero_locations : (zeroAt 1).re = 1 / 4 ∧ (zeroAt 3).re = 3 / 4 := by
  norm_num [zeroAt, ← Complex.ofReal_div, Complex.mul_I_re]

noncomputable def productZeta (s : ℂ) : ℂ := factor s * riemannZeta s

/-- Both exhibited zeros of the product are strictly off the critical line. -/
theorem product_off_line_zeros :
    (productZeta (zeroAt 1) = 0 ∧ (zeroAt 1).re ≠ 1 / 2) ∧
    (productZeta (zeroAt 3) = 0 ∧ (zeroAt 3).re ≠ 1 / 2) := by
  norm_num [productZeta, factor_explicit_zeros.1, factor_explicit_zeros.2,
    zero_locations.1, zero_locations.2]

/-- The size of the local weight `16⁻ˢ`: it depends on `s` only through `Re s`. -/
private theorem weight_norm (s : ℂ) : ‖weight s‖ = Real.exp (-s.re * gap) := by
  simp [weight, Complex.norm_exp, Complex.mul_re]

/-- A weight of a given positive size fixes the real part of `s`. -/
private theorem re_of_weight_norm {s : ℂ} {r : ℝ} (hr : 0 < r) (h : ‖weight s‖ = r) :
    s.re * gap = -Real.log r := by
  have hn : Real.exp (-s.re * gap) = r := by
    rwa [weight_norm s] at h
  have he := Real.exp_injective (hn.trans (Real.exp_log hr).symm)
  linarith

/-- Universal form of the two exhibited zeros. The control factor is
  `(1 + 2 · 16⁻ˢ)(1 + 8 · 16⁻ˢ)`, so at every zero of the factor the weight `16⁻ˢ`
  (which is `weight s = exp (-s · log 16)`) is `-1/2` or `-1/8`. -/
theorem factor_zero_weight {s : ℂ} (hs : factor s = 0) :
    weight s = -1 / 2 ∨ weight s = -1 / 8 := by
  unfold factor at hs
  rcases mul_eq_zero.mp hs with h | h
  · left
    linear_combination (1 / 2) * h
  · right
    linear_combination (1 / 8) * h

/-- Every zero of the control factor lies on one of the two vertical lines. Taking the
    modulus of `16⁻ˢ = -1/2` or `-1/8` fixes `Re s` at `1/4` or `3/4`. (The zero equation
    also forces `Im s` to be an odd multiple of `π / log 16`; that is not stated here.) This is the universal statement behind `zero_locations`, which exhibits
    one point on each line. -/
theorem factor_zero_re {s : ℂ} (hs : factor s = 0) : s.re = 1 / 4 ∨ s.re = 3 / 4 := by
  have hlog2 : Real.log 2 ≠ 0 := by positivity
  -- A weight of size `16^(-c/4)` forces `Re s = c / 4`.
  have key {r : ℝ} (hr : 0 < r) (hn : ‖weight s‖ = r) (c : ℝ)
      (hlog : Real.log r = -(c * Real.log 2)) : s.re = c / 4 := by
    have hk := re_of_weight_norm hr hn
    rw [hlog, gap_eq_four_log_two] at hk
    have h1 : s.re * (4 * Real.log 2) = (c / 4) * (4 * Real.log 2) := by
      rw [hk]
      ring
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hlog2) h1
  rcases factor_zero_weight hs with h | h
  · left
    have hn : ‖weight s‖ = 1 / 2 := by
      rw [h]
      simp
    refine key one_half_pos hn 1 ?_
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    ring
  · right
    have hn : ‖weight s‖ = 1 / 8 := by
      rw [h]
      simp
    refine key (by norm_num) hn 3 ?_
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    ring

theorem product_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    productZeta s = factor s * ∑' n : ℕ, 1 / (n + 1 : ℂ)^s := by
  rw [productZeta, zeta_eq_tsum_one_div_nat_add_one_cpow hs]

private theorem weight_one : weight 1 = 1 / 16 := by
  simp only [weight, neg_one_mul, Complex.exp_neg, gap, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 16)]
  norm_num

/-- The modified partition function remains zero-free on the original convergence half-plane. -/
theorem product_ne_zero {s : ℂ} (hs : 1 < s.re) : productZeta s ≠ 0 := by
  have hnorm : ‖weight s‖ < 1 / 16 := calc
    ‖weight s‖ = Real.exp (-s.re * gap) := by simp [weight, Complex.norm_exp, Complex.mul_re]
    _ < Real.exp (-gap) := Real.exp_lt_exp.mpr (by nlinarith [gap_pos])
    _ = 1 / 16 := by rw [gap, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have term {z : ℂ} (h : ‖z‖ < 1) : 1 + z ≠ 0 := by
    intro hz
    have hz' : z = -1 := by linear_combination hz
    simp [hz'] at h
  refine mul_ne_zero (mul_ne_zero (term ?_) (term ?_)) (riemannZeta_ne_zero_of_one_lt_re hs)
  · rw [norm_mul]
    norm_num
    linarith
  · rw [norm_mul]
    norm_num
    linarith

theorem factor_one : factor 1 = 27 / 16 := by norm_num [factor, weight_one]

/-- The simple pole at one survives, with nonzero residue `27/16`. -/
theorem product_residue_one :
    Tendsto (fun s ↦ (s-1) * productZeta s) (𝓝[≠] 1) (𝓝 (27/16)) := by
  have hcont : Continuous factor := by unfold factor weight; fun_prop
  have h := (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
    riemannZeta_residue_one
  simpa only [factor_one, mul_one, productZeta, mul_left_comm] using h

end Unification.PrimeGasControl


#print axioms Unification.PrimeGasControl.finite_gibbs_sum
#print axioms Unification.PrimeGasControl.factor_positive_real
#print axioms Unification.PrimeGasControl.completed_product_one_sub
#print axioms Unification.PrimeGasControl.product_off_line_zeros
#print axioms Unification.PrimeGasControl.product_ne_zero
#print axioms Unification.PrimeGasControl.product_residue_one
#print axioms Unification.PrimeGasControl.factor_zero_weight
#print axioms Unification.PrimeGasControl.factor_zero_re
