import Unification.HilbertHydrodynamics.ClockBeat
import Unification.HilbertHydrodynamics.ClockJet
import Unification.HilbertHydrodynamics.HarmonicLabels
import Unification.HilbertHydrodynamics.ShearVisibility

/-!
# Prime octaves and the shear stencil

The preparation phase doubles along the prime-power ladder. In detector
time the fluid couples adjacent indices instead. For an isolated input,
the first derivative below concerns mode amplitude, not squared energy.
The derivative at the octave site vanishes initially, which does not
exclude subsequent transfer through the intervening sites.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.PrimeOrbitStates PrimeFlow
open scoped ComplexConjugate

def octaveSite (p : Nat.Primes) (j : ℕ) := p.val ^ (2 ^ j : ℕ)

theorem octave_gt_one (p : Nat.Primes) (j : ℕ) : 1 < octaveSite p j :=
  one_lt_pow₀ p.property.one_lt (by positivity)

theorem octave_step (p : Nat.Primes) (j : ℕ) :
    octaveSite p (j + 1) = (octaveSite p j)^2 := by
  rw [octaveSite, pow_succ, pow_mul, octaveSite]

theorem octave_rate (p : Nat.Primes) (j : ℕ) :
    rate (R (octaveSite p j)) - rate (R 1) = Harmonic.freq p j := by
  rw [clock_relative_rate _ (octave_gt_one p j).le, octaveSite, Nat.cast_pow, Harmonic.freq]

theorem octave_rotor (p : Nat.Primes) (j : ℕ) (s : ℝ) :
    phase rate s (R (octaveSite p j)) * conj (phase rate s (R 1)) =
      Bath.rotor s (Harmonic.freq p j) := by
  rw [clock_relative_phase s _ (octave_gt_one p j).le, rotation, Bath.rotor,
    Harmonic.freq, octaveSite, Nat.cast_pow]

theorem octave_phase (p : Nat.Primes) (j : ℕ) (s : ℝ) :
    phase rate s (R ((octaveSite p j)^2 : ℕ)) * conj (phase rate s (R 1)) =
      (phase rate s (R (octaveSite p j)) * conj (phase rate s (R 1)))^2 := by
  rw [← octave_step, octave_rotor, octave_rotor, Harmonic.freq_rotor_square]

theorem octave_gap (p : Nat.Primes) (j : ℕ) :
    octaveSite p j + 1 < (octaveSite p j)^2 := by
  have h : 2 ≤ octaveSite p j := octave_gt_one p j
  nlinarith

def siteSpike (n : ℕ) (a : ℝ) : Band := lp.single 2 (n : ℤ) a

theorem siteSpike_at (n : ℕ) (a : ℝ) (i : ℤ) :
    siteSpike n a i = if i = (n : ℤ) then a else 0 := by
  simp [siteSpike, lp.single_apply, Pi.single_apply]

variable {b g ω γ : ℝ} {x : ℝ → Band} {q v : ℝ → ℝ}

/-- A single mode at n reaches the sensor position first at order n+1
when the displayed coefficient is nonzero. -/
theorem spike_jet (h : BandSolves b g ω γ x q v) (hq : q 0 = 0) (hv : v 0 = 0)
    (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (hx : x 0 = siteSpike n a) :
    (∀ k : ℕ, k ≤ n → iteratedDeriv k q 0 = 0) ∧
      iteratedDeriv (n + 1) q 0 = 2 * g * (-b)^(n - 1) * a := by
  have front (m : ℕ) (hm : m < n) :
      iteratedDeriv (m + 2) q 0 = 2 * g * (-b)^m * siteSpike n a ((m : ℤ) + 1) := by
    have hz (i : ℤ) (hi : i ≤ (m : ℤ)) : (x 0, q 0, v 0).1 i =
        (0 : Band × ℝ × ℝ).1 i := by
      simp [hx, siteSpike_at, show i ≠ (n : ℤ) by omega]
    have hh := clock_front b g ω γ m (x 0, q 0, v 0) 0 hq hv hz
    rw [clockRow_deriv h]
    simpa only [map_zero, Prod.fst_zero, lp.coeFn_zero, Pi.zero_apply, sub_zero, hx] using hh
  constructor
  · intro k hk
    match k with
    | 0 => rwa [iteratedDeriv_zero]
    | 1 => rw [iteratedDeriv_succ, iteratedDeriv_zero, (h 0).2.1.deriv, hv]
    | m + 2 =>
      rw [front m (by omega), siteSpike_at, ite_eq_right (by omega), mul_zero]
  · have hh := front (n - 1) (by omega)
    rw [show n - 1 + 2 = n + 1 by omega, siteSpike_at, ite_eq_left (by omega)] at hh
    exact hh

theorem octave_response (p : Nat.Primes) (j : ℕ) (a : ℝ)
    (h : BandSolves b g ω γ x q v) (hq : q 0 = 0) (hv : v 0 = 0)
    (hx : x 0 = siteSpike (octaveSite p j) a) :
    let n := octaveSite p j
    rate (R n) - rate (R 1) = Harmonic.freq p j ∧
    (∀ s : ℝ, phase rate s (R (n^2 : ℕ)) * conj (phase rate s (R 1)) =
      (phase rate s (R n) * conj (phase rate s (R 1)))^2) ∧
    n + 1 < n^2 ∧
    HasDerivAt (fun t => x t (↑(n^2 : ℕ) : ℤ)) 0 0 ∧
    HasDerivAt (fun t => x t ((n : ℤ) + 1)) (b * a) 0 ∧
    (∀ k : ℕ, k ≤ n → iteratedDeriv k q 0 = 0) ∧
    iteratedDeriv (n + 1) q 0 = 2 * g * (-b)^(n - 1) * a := by
  let n := octaveSite p j
  have gap : n + 1 < n^2 := octave_gap p j
  refine ⟨octave_rate p j, octave_phase p j, gap, ?_, ?_,
    spike_jet h hq hv n (octave_gt_one p j).le a hx⟩
  · have hd := band_component h (↑(n^2 : ℕ) : ℤ) 0
    rw [hx, hv, siteSpike_at, siteSpike_at, ite_eq_right (by omega), ite_eq_right (by omega)] at hd
    simpa using hd
  · have hd := band_component h ((n : ℤ) + 1) 0
    rw [hx, hv, siteSpike_at, siteSpike_at, ite_eq_left (by omega), ite_eq_right (by omega)] at hd
    simpa using hd

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.octave_gt_one
#print axioms HilbertSpine.ShearSector.octave_step
#print axioms HilbertSpine.ShearSector.octave_rate
#print axioms HilbertSpine.ShearSector.octave_rotor
#print axioms HilbertSpine.ShearSector.octave_phase
#print axioms HilbertSpine.ShearSector.octave_gap
#print axioms HilbertSpine.ShearSector.siteSpike_at
#print axioms HilbertSpine.ShearSector.spike_jet
#print axioms HilbertSpine.ShearSector.octave_response
