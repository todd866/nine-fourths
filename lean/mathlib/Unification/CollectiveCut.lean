import Unification.CollectiveRegistration
import Unification.TimeFromReversibleWhole

/-!
# A one-bit cut of a reversible clock bank

The cut reads phase coordinates alone. Its current observation receives no
time argument. A fixed reference phase vector is part of the apparatus.
At sample `k + 1`, the recorded bit tests exactly whether the requested
relative travel has accumulated by `k` times the sampling interval (with
the initial sample at elapsed parameter `0`).
-/

namespace Unification.CollectiveCut

open Unification.CollectiveRegistration
open Unification.SlowCombinations
open Unification.TimeFromReversibleWhole

variable {N : ℕ}

/-- Sample free translation at an arbitrary interval `d`. -/
noncomputable def bank (f : Fin N → ℝ) (d : ℝ) : ReversibleWhole (Fin N → ℝ) :=
  ⟨flow f d⟩

/-- One bit of writable memory. The fixed reference `x` and required travel `r`
are parameters of the observation function. The test uses unwrapped phases. -/
noncomputable def detector (x : Fin N → ℝ) (r : ℝ) : FiniteCut (Fin N → ℝ) Bool Bool := by
  classical
  exact ⟨fun y => decide (∀ s u : Finset (Fin N), s ≠ u →
    r ≤ |(subsetSum y s - subsetSum y u) - (subsetSum x s - subsetSum x u)|),
    fun _ observed => observed⟩

theorem bank_iterate (f x : Fin N → ℝ) (d : ℝ) (k : ℕ) :
    (bank f d).T^[k] x = flow f ((k : ℝ) * d) x := by
  induction k with
  | zero =>
    change x = flow f ((0 : ℕ) * d) x
    funext i
    simp [flow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul, flow_add]
    rfl

/-- `TimeFromReversibleWhole.foldHistory` samples before stepping. Memory after
`k + 1` samples therefore reports on elapsed parameter `k * d` (with the first
sample at `0`). -/
theorem record_iff (f x : Fin N → ℝ) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) (r : ℝ) :
    recordAt (bank f d) (detector x r) false (k + 1) x = true ↔
      Ready f ((k : ℝ) * d) r := by
  have ht : 0 ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
  change (detector x r).obs ((bank f d).T^[k] x) = true ↔ _
  rw [bank_iterate]
  simp only [detector, decide_eq_true_eq, relative_travel f x _ _ ht, Ready]

/-- This lower bound on the first positive bit is derived from the phase
observation. It is not programmed into the detector. -/
theorem registered_delay (hN : 0 < N) (f x : Fin N → ℝ) {F d : ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ F) (hd : 0 ≤ d) (k : ℕ) (r : ℝ)
    (seen : recordAt (bank f d) (detector x r) false (k + 1) x = true) :
    r * ((2 : ℝ) ^ N - 1) ≤ ((k : ℝ) * d) * (N * F) :=
  full_delay hN (mul_nonneg (Nat.cast_nonneg _) hd) f hf ((record_iff f x hd k r).mp seen)

/-- Every positive sampling interval eventually detects the first turn
for a nonempty bank of scaled distinct log primes. -/
theorem prime_event (hN : 0 < N) (p : Fin N → ℕ) (hp : ∀ i, (p i).Prime)
    (inj : Function.Injective p) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x : Fin N → ℝ) :
    ∃ k : ℕ, recordAt (bank (fun i => c * Real.log (p i)) d)
      (detector x 1) false (k + 1) x = true := by
  obtain ⟨T, _, rule⟩ := first_write hN _ (prime_labels p hp inj hc)
  obtain ⟨k, hk⟩ := exists_nat_gt (T / d)
  refine ⟨k, (record_iff _ x hd.le k 1).mpr ?_⟩
  rw [rule _ _ (mul_nonneg (Nat.cast_nonneg _) hd.le), one_mul]
  exact ((div_lt_iff₀ hd).mp hk).le

#print axioms bank_iterate
#print axioms record_iff
#print axioms registered_delay
#print axioms prime_event

end Unification.CollectiveCut
