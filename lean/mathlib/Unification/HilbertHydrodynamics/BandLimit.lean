import Unification.HilbertHydrodynamics.BandMoments
import Unification.HilbertHydrodynamics.ResonantPorts

/-!
# The channel seen at fixed times

Match the initial port readings at each fixed nonnegative delay.
The exact return term from each past emission vanishes in the limit.
The conclusion concerns each fixed reading and cavity amplitude.
-/

noncomputable section
namespace HilbertSpine.Band
open Filter Topology Scattering
open scoped ComplexConjugate

/-- A freely propagated packet whose port reading peaks at delay a. -/
def pulse (B : Frame) (a : ℕ) (y : ℂ) : Field :=
  fun j => B.phase j ^ (-(a : ℤ)) * y

theorem pulse_power (B : Frame) (a : ℕ) (y : ℂ) :
    power B (pulse B a y) = ‖y‖ ^ 2 := by
  simp only [power, pulse, norm_mul, norm_zpow, B.unit, one_zpow, one_mul,
    ← Finset.sum_mul, B.total]

theorem pulse_observe (B : Frame) (a : ℕ) (y : ℂ) (k : ℤ) :
    observe B (pulse B a y) k = moment B (k - a) * y := by
  unfold observe moment mean pulse
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [sub_eq_add_neg, zpow_add₀ (phase_ne B j)]
  simp only [mul_assoc]

theorem pulse_limit (r : Nat.Primes) (a : ℕ) (y : ℂ) (k : ℕ) :
    Tendsto (fun m => observe (band r m) (pulse (band r m) a y) k) atTop
      (𝓝 (if k = a then y else 0)) := by
  simp_rw [pulse_observe]
  have h := (moments r ((k : ℤ) - a)).mul_const y
  simpa [sub_eq_zero, ite_mul] using h

/-- No dependence of the control schedule on the cutoff is needed. -/
theorem fixed_time (r : Nat.Primes) (z : ℕ → ℂ) (P : ℕ → Ports)
    (hp : ∀ t, P (t+1) = advance (z t) (P t)) (prep : ℕ → Field)
    (hi : ∀ k : ℕ, Tendsto (fun m => observe (band r m) (prep m) k)
      atTop (𝓝 ((P 0).incoming k))) (t : ℕ) :
    Tendsto (fun m => (run (band r m) z ((P 0).cavity, prep m) t).1)
      atTop (𝓝 ((P t).cavity)) ∧
    ∀ k : ℕ, Tendsto (fun m => observe (band r m)
      (run (band r m) z ((P 0).cavity, prep m) t).2 k) atTop (𝓝 ((P t).incoming k)) := by
  induction t with
  | zero => exact ⟨tendsto_const_nhds, hi⟩
  | succ t ih =>
    obtain ⟨hx, hs⟩ := ih
    have hy := hs 0
    simp only [Nat.cast_zero, observe_zero] at hy
    have hq := (((hx.const_mul (z t)).add hy).div_const (scale (z t) : ℂ)).sub hy
    rw [hp]
    constructor
    · exact (hx.sub (hy.const_mul (conj (z t)))).div_const (scale (z t) : ℂ)
    intro k
    have hm := moments r ((k : ℤ) + 1)
    rw [ite_eq_right (show (k : ℤ) + 1 ≠ 0 by omega)] at hm
    have h := (hs (k+1)).add (hm.mul hq)
    simp only [Nat.cast_add, Nat.cast_one, zero_mul, add_zero] at h
    simp only [run, observe_step]
    exact h

end HilbertSpine.Band

#print axioms HilbertSpine.Band.pulse_power
#print axioms HilbertSpine.Band.pulse_observe
#print axioms HilbertSpine.Band.pulse_limit
#print axioms HilbertSpine.Band.fixed_time
