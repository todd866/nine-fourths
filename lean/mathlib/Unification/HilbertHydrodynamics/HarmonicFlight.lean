import Unification.HilbertHydrodynamics.HarmonicPulse
import Unification.HilbertHydrodynamics.HarmonicPair
import Unification.HilbertHydrodynamics.HarmonicConserve
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# An exact flight between two real amplitudes

The pair follows the real slice of the complex quadratic law at unit
coupling. On each positive energy circle the sampling time depends
only on its radius. It need not be the same on different circles.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def denom (b r t : ℝ) := Real.cosh (r*t) + b / r * Real.sinh (r*t)

def numer (b r t : ℝ) := b * Real.cosh (r*t) + r * Real.sinh (r*t)

def fundamental (a b r t : ℝ) := a / denom b r t

def overtone (b r t : ℝ) := numer b r t / denom b r t

def flight (a b r t : ℝ) := (fundamental a b r t, overtone b r t)

def flightTime (r : ℝ) := Real.arsinh r / r

theorem real_law (x y : ℝ) :
    law 1 ((x : ℂ), (y : ℂ)) = (((-(x*y) : ℝ) : ℂ), ((x^2 : ℝ) : ℂ)) := by
  simp [law, neg_mul]

theorem flight_initial (a b r : ℝ) : flight a b r 0 = (a, b) := by
  simp [flight, fundamental, overtone, numer, denom]

theorem unit_flight (t : ℝ) : flight 1 0 1 t = (envelope t, harmonic t) := by
  simp [flight, fundamental, overtone, numer, denom, envelope, harmonic]

theorem flightTime_pos {r : ℝ} (hr : 0 < r) : 0 < flightTime r :=
  div_pos (Real.arsinh_pos_iff.mpr hr) hr

theorem denom_positive {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) (t : ℝ) :
    0 < denom b r t := by
  have q : (b/r)^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (pow_pos hr 2), one_mul, h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have s : (b/r * Real.sinh (r*t))^2 < Real.cosh (r*t)^2 := by
    rw [mul_pow, Real.cosh_sq']
    exact (mul_le_of_le_one_left (sq_nonneg _) q).trans_lt (lt_add_of_pos_left _ zero_lt_one)
  have hab := abs_lt_of_sq_lt_sq s (Real.cosh_pos _).le
  unfold denom
  linarith only [(abs_lt.mp hab).1]

theorem denom_mul {r : ℝ} (hr : 0 < r) (b t : ℝ) :
    r * denom b r t = r * Real.cosh (r*t) + b * Real.sinh (r*t) := by
  rw [denom, mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne']

theorem flight_identity {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) (t : ℝ) :
    r^2 * denom b r t ^ 2 - numer b r t ^ 2 = a^2 := by
  calc
    _ = (r^2 - b^2) * (Real.cosh (r*t)^2 - Real.sinh (r*t)^2) := by
      rw [← mul_pow, denom_mul hr, numer]
      ring
    _ = a^2 := by rw [h, Real.cosh_sq_sub_sinh_sq, mul_one, add_sub_cancel_right]

theorem flight_balance {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) (t : ℝ) :
    fundamental a b r t ^ 2 + overtone b r t ^ 2 = a^2 + b^2 := by
  rw [fundamental, overtone, div_pow, div_pow, ← add_div,
    div_eq_iff (pow_ne_zero 2 (denom_positive hr h t).ne'), ← h]
  linear_combination -flight_identity hr h t

theorem denom_deriv {r : ℝ} (hr : 0 < r) (b t : ℝ) :
    HasDerivAt (denom b r) (numer b r t) t := by
  have y : HasDerivAt (fun x : ℝ => r*x) r t := by simpa using (hasDerivAt_id' t).const_mul r
  refine (y.cosh.add (y.sinh.const_mul (b/r))).congr_deriv ?_
  rw [numer, mul_comm (Real.cosh (r*t)) r, ← mul_assoc (b/r), div_mul_cancel₀ _ hr.ne']
  ring

theorem numer_deriv {r : ℝ} (hr : 0 < r) (b t : ℝ) :
    HasDerivAt (numer b r) (r^2 * denom b r t) t := by
  have y : HasDerivAt (fun x : ℝ => r*x) r t := by simpa using (hasDerivAt_id' t).const_mul r
  refine ((y.cosh.const_mul b).add (y.sinh.const_mul r)).congr_deriv ?_
  rw [sq r, mul_assoc r r, denom_mul hr]
  ring

theorem fundamental_deriv {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) (t : ℝ) :
    HasDerivAt (fundamental a b r) (-(fundamental a b r t * overtone b r t)) t := by
  refine ((hasDerivAt_const t a).fun_div (denom_deriv hr b t)
    (denom_positive hr h t).ne').congr_deriv ?_
  rw [zero_mul, zero_sub, fundamental, overtone, div_mul_div_comm, ← sq, neg_div]

theorem overtone_deriv {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) (t : ℝ) :
    HasDerivAt (overtone b r) (fundamental a b r t ^ 2) t := by
  refine ((numer_deriv hr b t).fun_div (denom_deriv hr b t)
    (denom_positive hr h t).ne').congr_deriv ?_
  rw [mul_assoc (r^2), ← sq (denom b r t), ← sq (numer b r t), flight_identity hr h,
    fundamental, div_pow]

theorem flight_sample {a b r : ℝ} (hr : 0 < r) (h : r^2 = a^2 + b^2) :
    flight a b r (flightTime r) = gate (a, b) := by
  have ht : r * flightTime r = Real.arsinh r := mul_div_cancel₀ _ hr.ne'
  have hs : Real.sinh (r * flightTime r) = r := by rw [ht, Real.sinh_arsinh]
  have hc : Real.cosh (r * flightTime r) = size a b := by
    rw [ht, Real.cosh_arsinh, h, ← add_assoc, size]
  have hd : denom b r (flightTime r) = size a b + b := by
    rw [denom, hc, hs, div_mul_cancel₀ _ hr.ne']
  apply Prod.ext
  · change a / denom b r (flightTime r) = lower a b
    rw [hd, lower]
  · change numer b r (flightTime r) / denom b r (flightTime r) = upper a b
    rw [hd, div_eq_iff (denom_pos a b).ne', upper_mul, numer, hc, hs]
    linear_combination h

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.real_law
#print axioms HilbertSpine.Harmonic.flight_initial
#print axioms HilbertSpine.Harmonic.unit_flight
#print axioms HilbertSpine.Harmonic.flightTime_pos
#print axioms HilbertSpine.Harmonic.denom_positive
#print axioms HilbertSpine.Harmonic.denom_mul
#print axioms HilbertSpine.Harmonic.flight_identity
#print axioms HilbertSpine.Harmonic.flight_balance
#print axioms HilbertSpine.Harmonic.denom_deriv
#print axioms HilbertSpine.Harmonic.numer_deriv
#print axioms HilbertSpine.Harmonic.fundamental_deriv
#print axioms HilbertSpine.Harmonic.overtone_deriv
#print axioms HilbertSpine.Harmonic.flight_sample
