import Unification.HilbertHydrodynamics.BandEnergy
import Unification.HilbertHydrodynamics.BandReturn
import Unification.HilbertHydrodynamics.HiddenArrival

/-!
# The prime-driven channel as a limit of closed bands

First enlarge and translate the occupation band, keeping the observation
time fixed. Then take late times on the resulting channel. At each fixed
cutoff the free return kernel still has arbitrarily late revivals.
-/

noncomputable section
namespace HilbertSpine.Band
open Filter Topology Scattering Observation Unification.Primes

/-- The wait for a free revival exceeds any preassigned finite horizon
at all sufficiently high cutoffs. Every individual band still revives. -/
theorem delayed_return (r : Nat.Primes) {ε : ℝ} (he : 0 < ε) (hlt : ε < 1) (T : ℕ) :
    ∀ᶠ m in atTop, (∀ k ∈ Finset.Icc 1 T, ε < ‖moment (band r m) k - 1‖) ∧
      (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ‖moment (band r m) k - 1‖ < ε) := by
  refine Eventually.and ?_ (Eventually.of_forall fun m => free_return (band r m) he)
  apply (eventually_all_finset _).mpr
  intro k hk
  have hk' : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  have h : Tendsto (fun m => ‖moment (band r m) k - 1‖) atTop (𝓝 1) := by
    simpa [hk'] using ((moments r (k : ℤ)).sub_const 1).norm
  exact h.eventually_const_lt hlt

def cavity (r : Nat.Primes) (c : Clock) (x : ℂ) (a : ℕ) (y : ℂ) (m t : ℕ) : ℂ :=
  (run (band r m) (read r c) (x, pulse (band r m) a y) t).1

theorem cavity_limit (r : Nat.Primes) (c : Clock) (x : ℂ) (a : ℕ) (y : ℂ) (t : ℕ) :
    Tendsto (fun m => cavity r c x a y m t) atTop
      (𝓝 (future r (packet c x a y) t).2.cavity) := by
  exact (fixed_time r (read r c) (fun k => (future r (packet c x a y) k).2)
    (future_step r (packet c x a y)) (fun m => pulse (band r m) a y)
    (pulse_limit r a y) t).1

/-- For any pulse, including blank input, the pointwise limiting energy
at the cavity eventually vanishes. The order of limits is part of the claim. -/
theorem iterated_escape (r : Nat.Primes) {c : Clock} (hc : HasSum (fun p => ‖c p‖ ^ 2) 2)
    (x : ℂ) (a : ℕ) (y : ℂ) :
    ∃ f : ℕ → ℝ, (∀ t, Tendsto (fun m => modeEnergy r * ‖cavity r c x a y m t‖ ^ 2)
      atTop (𝓝 (f t))) ∧ Tendsto f atTop (𝓝 0) := by
  have hi : FiniteStream (packet c x a y).2.incoming := by
    have point (k : ℕ) : ‖(packet c x a y).2.incoming k‖ ^ 2 =
        if k = a then ‖y‖ ^ 2 else 0 := by
      by_cases h : k = a <;> simp [packet, h]
    unfold FiniteStream
    simp_rw [point]
    exact (hasSum_ite_eq a (‖y‖ ^ 2)).summable
  refine ⟨fun t => modeEnergy r * ‖(future r (packet c x a y) t).2.cavity‖ ^ 2,
    fun t => ((cavity_limit r c x a y t).norm.pow 2).const_mul _, ?_⟩
  simpa only [mul_zero] using
    (forward_escape r (s := packet c x a y) hc hi).1.const_mul (modeEnergy r)

/-- At any prescribed precision the finite bands realize the prediction
gap of the infinite channel. Both incident packets have energy log r.
The preparation and required cutoff can depend on the horizon. -/
theorem finite_arrival (r : Nat.Primes) {c : Clock} (hc : HasSum (fun p => ‖c p‖ ^ 2) 2)
    (x : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ y : ℂ, ‖y‖ = 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
        (∀ k ∈ Finset.range (n+1), ‖cavity r c x (n+1) 1 m k - cavity r c x n y m k‖ < ε) ∧
        ‖cavity r c x (n+1) 1 m (n+1)‖ ^ 2 + δ < ‖cavity r c x n y m (n+1)‖ ^ 2 := by
  obtain ⟨d, hd, later⟩ := hidden_arrival r hc x
  refine ⟨d/2, by positivity, fun N => ?_⟩
  obtain ⟨n, hn, y, hy, past, gap⟩ := later N
  refine ⟨n, hn, y, hy, fun ε he => ?_⟩
  have h := cavity_limit r c x (n+1) 1
  have g := cavity_limit r c x n y
  refine Eventually.and ((eventually_all_finset _).mpr fun k hk => ?_) ?_
  · have u := ((h k).sub (g k)).norm
    rw [past k (by simpa using Finset.mem_range.mp hk), sub_self, norm_zero] at u
    exact u.eventually_lt_const he
  · exact (((h (n+1)).norm.pow 2).add_const (d/2)).eventually_lt
      ((g (n+1)).norm.pow 2) (by linarith)

end HilbertSpine.Band

#print axioms HilbertSpine.Band.delayed_return
#print axioms HilbertSpine.Band.cavity_limit
#print axioms HilbertSpine.Band.iterated_escape
#print axioms HilbertSpine.Band.finite_arrival
