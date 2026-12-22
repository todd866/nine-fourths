import Mathlib

/-!
# A bound on the sum of squared differences over an entire record

The readings lie between zero and 1/(n+1) and agree through tick k.
Allow the scalar detector to vary with time, with sensitivity at most one.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def signalGap (g : ℕ → ℝ → ℝ) (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (g n (u n) - g n (v n)) ^ 2

def reserve (k n : ℕ) : ℝ := 1 / ((max (k+1) n : ℕ) : ℝ)

theorem reserve_step {k n : ℕ} {g : ℕ → ℝ → ℝ} {u v : ℕ → ℝ}
    (hg : ∀ x y, |g n x - g n y| ≤ |x-y|)
    (hu : u n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)))
    (hv : v n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)))
    (he : n ≤ k → u n = v n) :
    signalGap g u v n ≤ reserve k n - reserve k (n+1) := by
  by_cases hn : n ≤ k
  · simp [signalGap, he hn, reserve, max_eq_left (Nat.le_succ_of_le hn),
      max_eq_left (Nat.succ_le_succ hn)]
  have h : k+1 ≤ n := Nat.lt_of_not_ge hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have diff : |u n - v n| ≤ 1 / (n+1 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]
  have hb := pow_le_pow_left₀ (abs_nonneg _) ((hg _ _).trans diff) 2
  rw [sq_abs] at hb
  refine hb.trans ?_
  simp only [reserve, max_eq_right h, max_eq_right (Nat.le_succ_of_le h), Nat.cast_succ]
  field_simp
  linarith

theorem signal_bound {k : ℕ} {g : ℕ → ℝ → ℝ} {u v : ℕ → ℝ}
    (hg : ∀ n x y, |g n x - g n y| ≤ |x-y|)
    (hu : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)))
    (hv : ∀ n : ℕ, v n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)))
    (he : ∀ n, n ≤ k → u n = v n) :
    Summable (signalGap g u v) ∧ (∑' n, signalGap g u v n) ≤ 1 / (k+1 : ℝ) := by
  have partialSum (m : ℕ) :
      ∑ n ∈ Finset.range m, signalGap g u v n ≤ 1 / (k+1 : ℝ) := by
    have hn : 0 ≤ reserve k m := by unfold reserve; positivity
    calc
      _ ≤ ∑ n ∈ Finset.range m, (reserve k n - reserve k (n+1)) :=
        Finset.sum_le_sum (fun n _ => reserve_step (hg n) (hu n) (hv n) (he n))
      _ = reserve k 0 - reserve k m := Finset.sum_range_sub' _ _
      _ ≤ reserve k 0 := sub_le_self _ hn
      _ = _ := by simp [reserve]
  have hp (n : ℕ) : 0 ≤ signalGap g u v n := sq_nonneg _
  exact ⟨summable_of_sum_range_le hp partialSum, Real.tsum_le_of_sum_range_le hp partialSum⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.reserve_step
#print axioms HilbertSpine.Harmonic.signal_bound
