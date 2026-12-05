import Unification.PeriodicWaveComparison
import Unification.PrimePhaseCycles
import Mathlib.NumberTheory.Real.Irrational

/-!
# Integer and logarithmic clocks on the same shear modes

The speed-one ring uses the harmonic index as angular frequency. An alternative
linear evolution can be imposed on the fluid shear coordinates by taking half
the logarithm of their dimensionless Laplacian eigenvalue. This choice gives
frequency `log n` to wavenumber magnitude `n`. Euler stationarity for the diagonal
stream functions is established in `ShearSpectralZeta.diagonal_shear_stationary`.
-/

namespace Unification.ShearClockGenerator

open Complex ShearSpectralZeta CenteredKernel Primes PrimePhaseCycles

/-- Unit-amplitude physical evolution with angular frequency `ω`. -/
noncomputable def phase (ω t : ℝ) : ℂ := exp ((t : ℂ) * (-(ω : ℂ) * I))

theorem phase_derivative (ω t : ℝ) :
    HasDerivAt (phase ω) (phase ω t * (-(ω : ℂ) * I)) t := by
  apply HasDerivAt.comp_ofReal (e := fun z : ℂ ↦ exp (z * (-(ω : ℂ) * I)))
  simpa [phase] using ((hasDerivAt_id (t : ℂ)).mul_const (-(ω : ℂ) * I)).cexp

private theorem phase_injective : Function.Injective phase := by
  intro ω ν h
  have hd := congrArg (fun f : ℝ → ℂ ↦ deriv f 0) h
  change deriv (phase ω) 0 = deriv (phase ν) 0 at hd
  rw [(phase_derivative ω 0).deriv, (phase_derivative ν 0).deriv] at hd
  simpa [phase] using hd

/-- Changing the time scale by `c` in a positive ring harmonic multiplies its rate by `c`. -/
theorem rescaled_ring_wave (n : ℕ) (c t : ℝ) :
    PeriodicWaveComparison.wave n 0 (c*t) = phase (c*n) t := by
  unfold PeriodicWaveComparison.wave phase
  push_cast
  congr 1
  ring

/-- The angular frequency prescribed by the alternative log-Laplacian generator. -/
noncomputable def logRate {K : ℕ} (u : Mode K) : ℝ :=
  Real.log (centeredSymbol (row u) 0).re / 2

theorem logRate_eq {K : ℕ} (u : Mode K) : logRate u = Real.log (magnitude u) := by
  unfold logRate
  rw [shear_symbol]
  have h : (((magnitude u : ℂ)^2).re) = (magnitude u : ℝ)^2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h, Real.log_pow]
  ring

/-- Fourier-coordinate matrix for the imposed logarithmic evolution at time `t`. -/
noncomputable def logEvolution (K : ℕ) (t : ℝ) : Matrix (Mode K) (Mode K) ℂ :=
  Matrix.diagonal (fun u ↦ phase (logRate u) t)

theorem logEvolution_coordinate {K : ℕ} (u : Mode K) (t : ℝ) :
    HasDerivAt (fun t' ↦ logEvolution K t' u u)
      ((logEvolution K t u u) * (-(Real.log (magnitude u) : ℂ) * I)) t := by
  simpa only [logEvolution, Matrix.diagonal_apply_eq, logRate_eq, Complex.ofReal_neg]
    using phase_derivative (Real.log (magnitude u)) t

/-- Positive signed shear coordinate of a prime that fits below the cutoff. -/
def primeMode {K : ℕ} (p : Nat.Primes) (hp : p.val ≤ K) : Mode K :=
  .inr ⟨p.val - 1, by have := p.property.pos; omega⟩

theorem primeMode_rate {K : ℕ} (p : Nat.Primes) (hp : p.val ≤ K) :
    logRate (primeMode p hp) = modeEnergy p := by
  rw [logRate_eq]
  change Real.log ((p.val - 1 + 1 : ℕ) : ℝ) = Real.log p.val
  rw [Nat.sub_add_cancel p.property.pos]

/-- The alternative clock for a represented prime is its arithmetic phase factor. -/
theorem prime_evolution_factor {K : ℕ} (p : Nat.Primes) (hp : p.val ≤ K) (t : ℝ) :
    logEvolution K t (primeMode p hp) (primeMode p hp) =
      (p.val : ℂ) ^ (-(t : ℂ) * I) := by
  rw [logEvolution, Matrix.diagonal_apply_eq, primeMode_rate, phase, prime_phase_factor]
  push_cast
  congr 1
  ring

private theorem turn_of_phase_eq_one {ω t : ℝ} (h : phase ω t = 1) :
    ∃ n : ℤ, t * ω = 2 * Real.pi * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hi
  refine ⟨-n, ?_⟩
  push_cast
  nlinarith

/-- Two distinct prime coordinates of the alternative dynamics have no joint nonzero return. -/
theorem no_joint_log_return {K : ℕ} {p q : Nat.Primes} (hpq : p ≠ q)
    (hp : p.val ≤ K) (hq : q.val ≤ K) {t : ℝ} (ht : t ≠ 0) :
    ¬ (logEvolution K t (primeMode p hp) (primeMode p hp) = 1 ∧
       logEvolution K t (primeMode q hq) (primeMode q hq) = 1) := by
  simp only [logEvolution, Matrix.diagonal_apply_eq, primeMode_rate]
  rintro ⟨h₁, h₂⟩
  obtain ⟨a, ha⟩ := turn_of_phase_eq_one h₁
  obtain ⟨b, hb⟩ := turn_of_phase_eq_one h₂
  exact no_common_period hpq ht ⟨a, b, ha, hb⟩

/-- Even a free choice of both integer harmonics and of a common real time scale cannot
realize the angular frequencies of two distinct primes. -/
theorem no_common_harmonic_scale {p q : Nat.Primes} (hpq : p ≠ q) (c : ℝ) (a b : ℤ) :
    ¬ (c * a = modeEnergy p ∧ c * b = modeEnergy q) := by
  rintro ⟨ha, hb⟩
  have hc : c ≠ 0 := by
    rintro rfl
    exact (modeEnergy_pos p).ne' (by simpa using ha.symm)
  have ht : 2 * Real.pi / c ≠ 0 := div_ne_zero (by positivity) hc
  apply no_common_period hpq ht
  refine ⟨a,b,?_,?_⟩
  · rw [← ha]; field_simp
  · rw [← hb]; field_simp

/-- At a fixed sensor no common linear retiming of any two nonnegative ring harmonics
can reproduce the two prime waveforms of the imposed evolution for all times. -/
theorem no_common_ring_replay {K : ℕ} {p q : Nat.Primes} (hpq : p ≠ q)
    (hp : p.val ≤ K) (hq : q.val ≤ K) (a b : ℕ) (c : ℝ) :
    ¬ ((∀ t, PeriodicWaveComparison.wave a 0 (c*t) =
            logEvolution K t (primeMode p hp) (primeMode p hp)) ∧
       (∀ t, PeriodicWaveComparison.wave b 0 (c*t) =
            logEvolution K t (primeMode q hq) (primeMode q hq))) := by
  simp only [rescaled_ring_wave, logEvolution, Matrix.diagonal_apply_eq, primeMode_rate]
  rintro ⟨ha,hb⟩
  apply no_common_harmonic_scale hpq c a b
  simpa only [Int.cast_natCast] using
    And.intro (phase_injective (funext ha)) (phase_injective (funext hb))

theorem prime_rate_ratio_irrational {p q : Nat.Primes} (hpq : p ≠ q) :
    Irrational (modeEnergy q / modeEnergy p) := by
  rw [irrational_iff_ne_rational]
  intro a b hb h
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have cross := (div_eq_div_iff (modeEnergy_pos p).ne' hb').mp h
  apply no_common_harmonic_scale hpq (modeEnergy p / b) b a
  refine ⟨div_mul_cancel₀ _ hb', ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff hb']
  linarith only [cross, mul_comm (a : ℝ) (modeEnergy p)]

/-- The first two extracted prime clocks have frequency ratio log 3 / log 2. -/
theorem three_two_ratio_irrational : Irrational (Real.log 3 / Real.log 2) := by
  exact prime_rate_ratio_irrational (p := ⟨2, Nat.prime_two⟩) (q := ⟨3, Nat.prime_three⟩)
    (fun h ↦ (by decide : (2 : ℕ) ≠ 3) (congrArg Subtype.val h))

end Unification.ShearClockGenerator

#print axioms Unification.ShearClockGenerator.phase_derivative
#print axioms Unification.ShearClockGenerator.rescaled_ring_wave
#print axioms Unification.ShearClockGenerator.logRate_eq
#print axioms Unification.ShearClockGenerator.logEvolution_coordinate
#print axioms Unification.ShearClockGenerator.primeMode_rate
#print axioms Unification.ShearClockGenerator.prime_evolution_factor
#print axioms Unification.ShearClockGenerator.no_joint_log_return
#print axioms Unification.ShearClockGenerator.no_common_harmonic_scale
#print axioms Unification.ShearClockGenerator.no_common_ring_replay
#print axioms Unification.ShearClockGenerator.prime_rate_ratio_irrational
#print axioms Unification.ShearClockGenerator.three_two_ratio_irrational
