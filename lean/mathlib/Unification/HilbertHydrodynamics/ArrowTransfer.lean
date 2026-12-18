import Unification.PrimeBathArrow
import Unification.HilbertHydrodynamics.UniformReadout

/-!
# A fixed detector and the prime bath time average

The reference branch uses positive exponents. Conjugate both the
coefficients and the rotations to transfer its continuous time average.
The sampled recurrence is a separate statement on the very same trace.
-/

noncomputable section
namespace HilbertSpine.Observation
open Unification.PrimeBathArrow Unification.TimeLineHull Unification.Primes Bath
open Filter Topology
open scoped ComplexConjugate

def continuousRead (c : Nat.Primes → ℂ) (t : ℝ) :=
  ∑' p, (weight p : ℂ) * c p * rotor t (modeEnergy p)

theorem sampled (c : Nat.Primes → ℂ) (r : Nat.Primes) (k : ℕ) :
    continuousRead c (k * period r) = read r c k := rfl

theorem change_phase (p : Nat.Primes) (t : ℝ) :
    conj (rotor t (modeEnergy p)) = primeMode p t := by
  unfold rotor modeEnergy primeMode
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem observed_mean {c : Nat.Primes → ℂ} (hc : HasSum (fun p => ‖c p‖ ^ 2) 2) :
    Tendsto (fun T => timeAvg (fun t => ‖continuousRead c t‖ ^ 2) T)
      atTop (𝓝 (∑' p, (weight p * ‖c p‖) ^ 2)) := by
  let w (p : Nat.Primes) := conj ((weight p : ℂ) * c p)
  have norm (p : Nat.Primes) : ‖w p‖ = weight p * ‖c p‖ := by
    unfold w
    rw [Complex.norm_conj, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (weight_pos p).le]
  have hs : Summable (fun p => ‖w p‖) := by
    have ht := (readable (⟨2, Nat.prime_two⟩ : Nat.Primes) hc 0).norm
    simpa only [w, Complex.norm_conj, term, pow_zero, mul_one] using ht
  have h := tsum_cesaro_parseval hs
  have eq (t : ℝ) : ‖continuousRead c t‖ = ‖∑' p, w p * primeMode p t‖ := by
    rw [← Complex.norm_conj (continuousRead c t), continuousRead, Complex.conj_tsum]
    simp only [map_mul, change_phase, w]
  simp_rw [eq]
  simpa only [norm] using h

/-- The continuous-time mean and every late uniform approximation hold
together. No equality of a time mean with a pointwise limit is used. -/
theorem mean_and_return (r : Nat.Primes) {ε : ℝ} (he : 0 < ε) (start : ℕ) :
    ∃ L ≥ start, ∀ c : Nat.Primes → ℂ, HasSum (fun p => ‖c p‖ ^ 2) 2 →
      Tendsto (fun T => timeAvg (fun t => ‖continuousRead c t‖ ^ 2) T)
        atTop (𝓝 (∑' p, (weight p * ‖c p‖) ^ 2)) ∧
      ∀ k : ℕ, ‖continuousRead c ((↑(k+L) : ℝ) * period r) -
        continuousRead c (k * period r)‖ < ε := by
  obtain ⟨L, hL, good⟩ := uniform_delay r he start
  exact ⟨L, hL, fun c hc => ⟨observed_mean hc, good c hc⟩⟩

end HilbertSpine.Observation

#print axioms HilbertSpine.Observation.sampled
#print axioms HilbertSpine.Observation.change_phase
#print axioms HilbertSpine.Observation.observed_mean
#print axioms HilbertSpine.Observation.mean_and_return
