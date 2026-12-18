import Unification.HilbertHydrodynamics.BoundaryCalibration
import Unification.HilbertHydrodynamics.BoundarySeries

/-!
# A distant unit pulse can have arbitrarily little signal over the entire future

For aligned states with unit fundamental, every reading at tick n lies
in [0, 1/(n+1)]. Agreement through tick k therefore bounds the full
sum of squared differences, even with a time-varying nonexpanding
scalar response. The preparations can differ by a unit in one mode.
-/

noncomputable section
namespace HilbertSpine.Harmonic

theorem lower_decay {a b : ℝ} (hb : 0 ≤ b) :
    lower a b ^ 2 ≤ a ^ 2 / (1 + a ^ 2) := by
  have hs : 0 ≤ size a b := Real.sqrt_nonneg _
  rw [lower, div_pow]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith only [size_sq a b, mul_nonneg hs hb, sq_nonneg b]

theorem read_envelope {x : Ladder} (ha : Aligned x) (h₀ : (x 0).1 = 1) (n : ℕ) :
    readEnergy x n ∈ Set.Icc (0 : ℝ) (1 / (n+1 : ℝ)) := by
  refine ⟨sq_nonneg _, ?_⟩
  induction n with
  | zero =>
    change (x 0).1 ^ 2 ≤ _
    simp [h₀]
  | succ n ih =>
    have h : readEnergy x (n+1) ≤ readEnergy x n / (1+readEnergy x n) := by
      rw [readEnergy, base_step]
      exact lower_decay ((stays ha n 0).2)
    have hr : 0 ≤ readEnergy x n := sq_nonneg _
    refine h.trans ?_
    rw [Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp ih]

theorem signal_after_agreement {x y : Ladder} (hx : Aligned x) (hy : Aligned y)
    (hx₀ : (x 0).1 = 1) (hy₀ : (y 0).1 = 1) {k : ℕ} (he : RecordEq x y k)
    {g : ℕ → ℝ → ℝ} (hg : ∀ n u v, |g n u - g n v| ≤ |u-v|) :
    Summable (signalGap g (readEnergy x) (readEnergy y)) ∧
    (∑' n, signalGap g (readEnergy x) (readEnergy y) n) ≤ 1 / (k+1 : ℝ) :=
  signal_bound hg (read_envelope hx hx₀) (read_envelope hy hy₀) he

theorem weak_signal {k r s : ℕ} (hr : k < r) (hs : k < s) (hrs : r ≠ s) :
    (twoPulse r r).2 - (twoPulse s r).2 = 1 ∧
    RecordEq (twoPulse r) (twoPulse s) k ∧
    (∃ n, readEnergy (twoPulse r) n ≠ readEnergy (twoPulse s) n) ∧
    ∀ g : ℕ → ℝ → ℝ, (∀ n u v, |g n u - g n v| ≤ |u-v|) →
      Summable (signalGap g (readEnergy (twoPulse r)) (readEnergy (twoPulse s))) ∧
      (∑' n, signalGap g (readEnergy (twoPulse r)) (readEnergy (twoPulse s)) n)
        ≤ 1 / (k+1 : ℝ) := by
  obtain ⟨er,ar,ur⟩ := two_ready r
  obtain ⟨es,as',us⟩ := two_ready s
  have diff : (twoPulse r r).2 - (twoPulse s r).2 = 1 := by simp [twoPulse, hrs]
  have eq : RecordEq (twoPulse r) (twoPulse s) k := fun n hn =>
    (before_arrival hr n hn).trans (before_arrival hs n hn).symm
  refine ⟨diff, eq, ?_, fun _ hg => signal_after_agreement ar as' ur us eq hg⟩
  by_contra! hall
  have e := identify er es ar (by rw [ur]; norm_num) (by rw [us]; norm_num) hall
  rw [e, sub_self] at diff
  exact zero_ne_one diff

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.lower_decay
#print axioms HilbertSpine.Harmonic.read_envelope
#print axioms HilbertSpine.Harmonic.signal_after_agreement
#print axioms HilbertSpine.Harmonic.weak_signal
