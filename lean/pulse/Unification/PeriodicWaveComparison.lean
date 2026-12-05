import Unification.ShearSpectralZeta
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Traveling waves on a ring of circumference (2π)

At speed one, signed Fourier mode `m` has temporal angular frequency `-m` and
returns after a traversal. On the nonzero harmonics up to magnitude `K`, the
frequency trace agrees with the normalized centered shear trace. The complex
variable `s` is the exponent of this transform. Physical time is `t`.
-/

namespace Unification.PeriodicWaveComparison

open Complex Filter
open scoped BigOperators Topology

noncomputable def wave (m : ℤ) (x t : ℝ) : ℂ := exp (I * m * ((x : ℂ) - t))

theorem space_derivative (m : ℤ) (x t : ℝ) :
    HasDerivAt (fun y ↦ wave m y t) (wave m x t * (I * m)) x := by
  apply HasDerivAt.comp_ofReal (e := fun y : ℂ ↦ exp (I * m * (y - t)))
  simpa [wave] using (((hasDerivAt_id (x : ℂ)).sub_const (t : ℂ)).const_mul (I*m)).cexp

theorem time_derivative (m : ℤ) (x t : ℝ) :
    HasDerivAt (wave m x) (wave m x t * -(I * m)) t := by
  apply HasDerivAt.comp_ofReal (e := fun y : ℂ ↦ exp (I * m * ((x : ℂ) - y)))
  simpa [wave] using (((hasDerivAt_id (t : ℂ)).const_sub (x : ℂ)).const_mul (I*m)).cexp

/-- A sensor at the origin distinguishes signed complex harmonics by their time derivative. -/
theorem waveform_injective : Function.Injective (fun m : ℤ ↦ wave m 0) := by
  intro m n h
  have e := congrArg (fun f : ℝ → ℂ ↦ deriv f 0) h
  change deriv (wave m 0) 0 = deriv (wave n 0) 0 at e
  rw [(time_derivative m 0 0).deriv, (time_derivative n 0 0).deriv] at e
  simpa [wave] using e

/-- The speed-one wave equation in physical space and time. -/
theorem wave_equation (m : ℤ) (x t : ℝ) :
    deriv (deriv (wave m x)) t = deriv (deriv (fun y ↦ wave m y t)) x := by
  rw [show deriv (wave m x) = (fun u ↦ wave m x u * -(I*m)) by
    funext u; exact (time_derivative m x u).deriv]
  rw [show deriv (fun y ↦ wave m y t) = (fun y ↦ wave m y t * (I*m)) by
    funext y; exact (space_derivative m y t).deriv]
  rw [((time_derivative m x t).mul_const _).deriv, ((space_derivative m x t).mul_const _).deriv]
  ring

theorem ring_periodic (m : ℤ) (t : ℝ) : Function.Periodic (fun x ↦ wave m x t) (2*Real.pi) := by
  intro x
  simp only [wave, ofReal_add, ofReal_mul, ofReal_ofNat]
  rw [show I * m * (x + 2 * (Real.pi : ℂ) - t) =
    I * m * (x - t) + m * (2 * (Real.pi : ℂ) * I) by ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem traversal_return (m : ℤ) (x : ℝ) : Function.Periodic (wave m x) (2*Real.pi) := by
  intro t
  simp only [wave, ofReal_add, ofReal_mul, ofReal_ofNat]
  rw [show I * m * (x - (t + 2 * (Real.pi : ℂ))) =
    I * m * (x - t) - m * (2 * (Real.pi : ℂ) * I) by ring,
    exp_sub, exp_int_mul_two_pi_mul_I, div_one]

/-- Signed harmonics in the frequency cutoff `1 ≤ |m| ≤ K`. -/
def harmonic {K : ℕ} : Fin K ⊕ Fin K → ℤ
  | .inl i => -((i.val + 1 : ℕ) : ℤ)
  | .inr i => ((i.val + 1 : ℕ) : ℤ)

/-- Spectral weight `|m|^(-s)` on the signed nonconstant harmonics. -/
noncomputable def frequencyPower (K : ℕ) (s : ℂ) : Matrix (Fin K ⊕ Fin K) (Fin K ⊕ Fin K) ℂ :=
  Matrix.diagonal (fun u ↦ 1 / ((harmonic u).natAbs : ℂ)^s)

theorem frequency_trace_eq_shear (K : ℕ) (s : ℂ) :
    (frequencyPower K s).trace / 2 = (ShearSpectralZeta.shearPower K s).trace / 2 := by
  rw [ShearSpectralZeta.half_shear_trace]
  simp only [frequencyPower, Matrix.trace_diagonal, Fintype.sum_sum_type, harmonic,
    Int.natAbs_neg, Int.natAbs_natCast]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / ((i : ℂ) + 1)^s)]
  ring

theorem frequency_trace_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun K ↦ (frequencyPower K s).trace / 2) atTop (𝓝 (riemannZeta s)) := by
  simp_rw [frequency_trace_eq_shear]
  exact ShearSpectralZeta.half_shear_trace_tendsto hs

end Unification.PeriodicWaveComparison

#print axioms Unification.PeriodicWaveComparison.space_derivative
#print axioms Unification.PeriodicWaveComparison.time_derivative
#print axioms Unification.PeriodicWaveComparison.waveform_injective
#print axioms Unification.PeriodicWaveComparison.wave_equation
#print axioms Unification.PeriodicWaveComparison.ring_periodic
#print axioms Unification.PeriodicWaveComparison.traversal_return
#print axioms Unification.PeriodicWaveComparison.frequency_trace_eq_shear
#print axioms Unification.PeriodicWaveComparison.frequency_trace_tendsto
