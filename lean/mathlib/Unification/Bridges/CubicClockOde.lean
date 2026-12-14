import Unification.CubicClockSelection
import Unification.ClockHarmonicSelection

/-! # Four-mode response to cubic forcing

The four coefficients in `CubicClockSelection.response` are the gains from
`ClockHarmonicSelection` weighted by the amplitudes of the cubic input.
Along the unit-frequency tone, their sum of harmonics gives an exact particular
solution of the resonator equation forced by the cube of the real quadrature.
-/

namespace Unification.Bridges.CubicClockOde

open ClockHarmonicSelection
open CubicClockSelection (coefficient cubic_expansion)

/-- At linewidth `1/4`, the cubic response coefficient for frequency `k` and
amplitude `a` is `a` times the unit-amplitude harmonic gain. -/
theorem coefficient_eq_mul_gain (Ω k a : ℝ) :
    coefficient Ω k a = (a : ℂ) * gain (1 / 4) Ω k := by
  simp [coefficient, gain, div_eq_mul_inv]

private theorem mode_ode (Ω k a t : ℝ) :
    HasDerivAt (fun s => coefficient Ω k a * tone k s)
      ((a : ℂ) * tone k t - rate (1 / 4) Ω * (coefficient Ω k a * tone k t)) t := by
  have h := (tone_hasDerivAt k t).const_mul (coefficient Ω k a)
  convert h using 1
  rw [coefficient_eq_mul_gain]
  linear_combination -((a : ℂ) * tone k t) * (gain_cancels (by norm_num : (0 : ℝ) < 1 / 4) Ω k)

private theorem tone_neg (k t : ℝ) : tone (-k) t = (tone k t)⁻¹ := by
  simp [tone, Complex.exp_neg]

/-- At every real tuning and time, the four-mode response along `w = tone 1`
has derivative `(w + w⁻¹)³` minus the linewidth-`1/4` decay rate times the response. -/
theorem response_ode (Ω t : ℝ) :
    HasDerivAt (fun s => CubicClockSelection.response Ω (tone 1 s))
      ((tone 1 t + (tone 1 t)⁻¹) ^ 3 -
        rate (1 / 4) Ω * CubicClockSelection.response Ω (tone 1 t)) t := by
  have h := (((mode_ode Ω 1 3 t).add (mode_ode Ω 3 1 t)).add
    (mode_ode Ω (-1) 3 t)).add (mode_ode Ω (-3) 1 t)
  simp only [tone_neg, third_tone, ← inv_pow, Complex.ofReal_ofNat, Complex.ofReal_one] at h
  rw [cubic_expansion (tone 1 t) (Complex.exp_ne_zero _)]
  unfold CubicClockSelection.response
  convert h using 1
  ring

end Unification.Bridges.CubicClockOde

#print axioms Unification.Bridges.CubicClockOde.coefficient_eq_mul_gain
#print axioms Unification.Bridges.CubicClockOde.response_ode
