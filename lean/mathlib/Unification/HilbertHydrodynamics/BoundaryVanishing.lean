import Unification.HilbertHydrodynamics.HarmonicEscape

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology

theorem squeeze_stripe {q M : ℝ} (hq : 0 ≤ q) (h : q < 1) (d : ℕ → ℝ)
    (hpos : ∀ n, 0 ≤ d n) (hbound : ∀ n, d n ≤ M)
    (hstep : ∀ n, d n ≤ q * d (n+1)) (t : ℕ) : d t = 0 := by
  have hiter : ∀ k : ℕ, d t ≤ q ^ k * d (t + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        d t ≤ q ^ k * d (t + k) := ih
        _ ≤ q ^ k * (q * d (t + k + 1)) := by
          exact mul_le_mul_of_nonneg_left (hstep (t + k)) (pow_nonneg hq k)
        _ = q ^ (k + 1) * d (t + (k + 1)) := by rw [pow_succ, mul_assoc, Nat.add_assoc]
  have hpow : ∀ k : ℕ, d t ≤ q ^ k * M := by
    intro k
    exact (hiter k).trans (mul_le_mul_of_nonneg_left (hbound (t + k)) (pow_nonneg hq k))
  have hlim : Tendsto (fun k : ℕ => q ^ k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq h).mul_const M
  have hle : d t ≤ 0 := ge_of_tendsto' hlim hpow
  exact le_antisymm hle (hpos t)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.squeeze_stripe
