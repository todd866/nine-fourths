import Unification.HilbertHydrodynamics.HarmonicFlight

/-!
# Finite resolution and the inverse of one isolated bond

Two unit-energy initial states stay distinct under every finite iterate.
They eventually agree to any fixed positive precision. The exact inverse
can therefore have no common modulus of continuity over all horizons.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

theorem shift_pulse (s t : ℝ) :
    flight (envelope s) (harmonic s) 1 t = (envelope (s+t), harmonic (s+t)) := by
  have e : Real.cosh (s+t) = Real.cosh s * denom (harmonic s) 1 t := by
    rw [Real.cosh_add, denom, one_mul, div_one, harmonic]
    field_simp [(Real.cosh_pos s).ne']
  have f : Real.sinh (s+t) = Real.cosh s * numer (harmonic s) 1 t := by
    rw [Real.sinh_add, numer, one_mul, one_mul, harmonic]
    field_simp [(Real.cosh_pos s).ne']
  apply Prod.ext
  · change envelope s / denom (harmonic s) 1 t = 1 / Real.cosh (s+t)
    rw [e, envelope]
    ring
  · change numer (harmonic s) 1 t / denom (harmonic s) 1 t = Real.sinh (s+t) / Real.cosh (s+t)
    rw [f, e, mul_div_mul_left _ _ (Real.cosh_pos s).ne']

theorem pulse_iterate (n : ℕ) :
    gate^[n] (1,0) = (envelope (n * flightTime 1), harmonic (n * flightTime 1)) := by
  induction n with
  | zero => simp [envelope, harmonic]
  | succ n ih =>
    let s := (n : ℝ) * flightTime 1
    have h : (1:ℝ)^2 = envelope s ^ 2 + harmonic s ^ 2 := by rw [pulse_balance, one_pow]
    rw [Function.iterate_succ_apply', ih, ← flight_sample zero_lt_one h, shift_pulse,
      Nat.cast_succ, add_mul, one_mul]

theorem pulse_limit : Tendsto (fun n : ℕ => gate^[n] (1,0)) atTop (𝓝 (0,1)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * flightTime 1) atTop atTop :=
    Tendsto.atTop_mul_const (flightTime_pos zero_lt_one) tendsto_natCast_atTop_atTop
  simp_rw [pulse_iterate]
  exact (envelope_limit.comp h).prodMk_nhds (harmonic_limit.comp h)

theorem fixed_harmonic (n : ℕ) : gate^[n] (0,1) = (0,1) := by
  apply Function.iterate_fixed
  change (lower 0 1, upper 0 1) = _
  simp [lower, upper]

theorem inverse_resolution {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ x y : ℝ × ℝ,
      x.1^2 + x.2^2 = 1 ∧ y.1^2 + y.2^2 = 1 ∧
      0 < dist x y ∧ dist x y < δ ∧
      (gate.symm^[n] x).1 = 1 ∧ (gate.symm^[n] y).1 = 0 := by
  filter_upwards [Metric.tendsto_nhds.mp pulse_limit δ hd] with n hn
  have back (v : ℝ × ℝ) : gate.symm^[n] (gate^[n] v) = v :=
    (Function.LeftInverse.iterate gate.left_inv n) v
  refine ⟨gate^[n] (1,0), gate^[n] (0,1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pulse_iterate]
    exact pulse_balance _
  · rw [fixed_harmonic]
    norm_num
  · apply dist_pos.mpr
    intro eq
    have k := congrArg (fun v => (gate.symm^[n] v).1) eq
    simp only [back] at k
    exact one_ne_zero k
  · rwa [fixed_harmonic]
  · rw [back]
  · rw [back]

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.shift_pulse
#print axioms HilbertSpine.Harmonic.pulse_iterate
#print axioms HilbertSpine.Harmonic.pulse_limit
#print axioms HilbertSpine.Harmonic.fixed_harmonic
#print axioms HilbertSpine.Harmonic.inverse_resolution
