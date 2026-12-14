import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof

/-!
A Gaussian window in log frequency. The coefficients can include the
current rotor phases. The comparison holds at a common instant.
-/

noncomputable section
namespace PrimeJoins
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

def window (b v center : ℝ) (p : Nat.Primes) : ℝ :=
  weight b v (Real.log (p.val : ℝ) - center)

def readout (a : Nat.Primes → ℂ) (b v center : ℝ) : ℂ :=
  ∑' p, a p * (window b v center p : ℂ)

theorem window_unit {b v : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (p : Nat.Primes) :
    window b v x p ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨weight_nonneg hb _ _, ?_⟩
  simpa [window] using weight_periodic_sum hb hv (Real.log (p.val : ℝ) - x) {0}

theorem readout_summable {a : Nat.Primes → ℂ} (ha : Summable fun p => ‖a p‖)
    {b v : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) :
    Summable fun p => a p * (window b v x p : ℂ) := by
  apply Summable.of_norm_bounded ha
  intro p
  obtain ⟨hn, hu⟩ := window_unit hb hv x p
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

/-- Moving a window of variance at least one by δ changes the complex
readout by at most |δ| times the total coefficient mass. -/
theorem readout_change {a : Nat.Primes → ℂ} (ha : Summable fun p => ‖a p‖)
    {b v : ℝ} (hb : 0 ≤ b) (hv : 1 ≤ v) (x y : ℝ) :
    ‖readout a b v x - readout a b v y‖ ≤ (∑' p, ‖a p‖) * |x - y| := by
  have hp := zero_lt_one.trans_le hv
  have hx := readout_summable ha hb hp x
  have hy := readout_summable ha hb hp y
  rw [readout, readout, ← hx.tsum_sub hy, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (hx.sub hy).norm).trans
    (Summable.tsum_le_tsum (fun p => ?_) (hx.sub hy).norm (ha.mul_right _))
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold window
  convert weight_lipschitz hv b (Real.log (p.val : ℝ) - x) (Real.log (p.val : ℝ) - y) using 1
  rw [show Real.log (p.val : ℝ) - x - (Real.log (p.val : ℝ) - y) = y - x by ring,
    abs_sub_comm]

end PrimeJoins

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.explicit
#print axioms PrimeJoins.window_unit
#print axioms PrimeJoins.readout_summable
#print axioms PrimeJoins.readout_change
