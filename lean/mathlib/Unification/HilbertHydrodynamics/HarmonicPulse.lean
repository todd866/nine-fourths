import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A conservative two-amplitude pulse

The fundamental envelope is sech and the harmonic amplitude is tanh.
Their squared amplitudes sum to one throughout the transfer.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

def envelope (t : ℝ) := 1 / Real.cosh t

def harmonic (t : ℝ) := Real.sinh t / Real.cosh t

theorem envelope_deriv (t : ℝ) :
    HasDerivAt envelope (-(envelope t * harmonic t)) t := by
  unfold envelope harmonic
  rw [div_mul_div_comm, one_mul, ← sq, ← neg_div]
  simpa only [zero_mul, zero_sub, one_mul] using
    (hasDerivAt_const t (1 : ℝ)).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'

theorem harmonic_deriv (t : ℝ) :
    HasDerivAt harmonic (envelope t ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at h
  rw [envelope, div_pow, one_pow]
  exact h

theorem pulse_balance (t : ℝ) : envelope t ^ 2 + harmonic t ^ 2 = 1 := by
  rw [envelope, harmonic, div_pow, div_pow, one_pow, ← add_div, ← Real.cosh_sq' t,
    div_self (pow_ne_zero 2 (Real.cosh_pos t).ne')]

theorem envelope_limit : Tendsto envelope atTop (𝓝 0) := by
  have exp_half : Tendsto (fun t : ℝ => Real.exp t / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) Real.tendsto_exp_atTop
  have grow : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono ?_ exp_half
    intro t
    rw [Real.cosh_eq]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (by norm_num)
  exact grow.const_div_atTop 1

theorem harmonic_limit : Tendsto harmonic atTop (𝓝 1) := by
  have lim : Tendsto (fun t : ℝ => 1 - Real.exp (-t) * envelope t) atTop (𝓝 1) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul envelope_limit).const_sub 1
  refine lim.congr' (Eventually.of_forall fun t => ?_)
  rw [← Real.cosh_sub_sinh t, envelope, harmonic, sub_mul, mul_one_div, mul_one_div,
    div_self (Real.cosh_pos t).ne', sub_sub_cancel]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.envelope_deriv
#print axioms HilbertSpine.Harmonic.harmonic_deriv
#print axioms HilbertSpine.Harmonic.pulse_balance
#print axioms HilbertSpine.Harmonic.envelope_limit
#print axioms HilbertSpine.Harmonic.harmonic_limit
