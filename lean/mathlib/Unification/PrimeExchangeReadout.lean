import Unification.PrimeExchange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Reading a lifted partner angle through the first port

With known baseline, initial angle and positive coupling, one action
reading at a quarter period recovers the partner's cosine. The two
endpoint actions carry no such information. For a binary choice of
partner angle the exact noise threshold follows from the two possible
quarter-period readings and their common midpoint.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real

def decode (A c θ M : ℝ) : ℝ := cos (θ + (M-A)/c)

theorem decode_exact (A c θ φ : ℝ) (hc : 0 < c) :
    decode A c θ (action A c θ φ (π/2)) = cos φ := by
  unfold decode action impulse
  rw [sin_pi_div_two]
  congr 1
  field_simp
  ring

theorem decode_error (A c θ φ : ℝ) (hc : 0 < c) {m ε : ℝ}
    (hm : |m - action A c θ φ (π/2)| ≤ ε) :
    |decode A c θ m - cos φ| ≤ ε/c := by
  let M := action A c θ φ (π/2)
  calc
    |decode A c θ m - cos φ| = |decode A c θ m - decode A c θ M| := by
      rw [show decode A c θ M = cos φ from decode_exact A c θ φ hc]
    _ ≤ |(θ + (m-A)/c) - (θ + (M-A)/c)| := abs_cos_sub_cos_le _ _
    _ = |m-M|/c := by
      rw [add_sub_add_left_eq_sub, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hc]
    _ ≤ ε/c := div_le_div_of_nonneg_right hm hc.le

/-- Even observing both actions at the endpoints leaves every pair
of possible partner angles indistinguishable. -/
theorem endpoint_alias (A B c θ φ ψ t : ℝ) (ht : t = 0 ∨ t = π) :
    (action A c θ φ t, action B c φ θ t) = (action A c θ ψ t, action B c ψ θ t) := by
  rcases ht with rfl | rfl <;> simp only [action_zero, action_pi]

def midpoint (A c θ : ℝ) : ℝ :=
  (action A c θ 0 (π/2) + action A c θ (π/2) (π/2)) / 2

theorem midpoint_gaps (A c θ : ℝ) :
    midpoint A c θ - action A c θ 0 (π/2) = c*π/4 ∧
      action A c θ (π/2) (π/2) - midpoint A c θ = c*π/4 := by
  unfold midpoint action impulse
  rw [sin_pi_div_two]
  constructor <;> ring

/-- A single corrupted reading is compatible with targets one unit apart.
The lower bound holds for every estimator, including discontinuous ones. -/
theorem midpoint_obstruction (A c θ : ℝ) (hc : 0 < c) (predict : ℝ → ℝ) :
    ∃ φ : ℝ, (φ = 0 ∨ φ = π/2) ∧
      |midpoint A c θ - action A c θ φ (π/2)| = c*π/4 ∧
      1/2 ≤ |predict (midpoint A c θ) - cos φ| := by
  obtain ⟨h0,h1⟩ := midpoint_gaps A c θ
  have hp : 0 < c*π/4 := by positivity
  by_cases h : 1/2 ≤ predict (midpoint A c θ)
  · refine ⟨π/2, Or.inr rfl, ?_, ?_⟩
    · rw [abs_sub_comm, h1, abs_of_pos hp]
    · rw [cos_pi_div_two, sub_zero]
      exact h.trans (le_abs_self _)
  · refine ⟨0, Or.inl rfl, ?_, ?_⟩
    · rw [h0, abs_of_pos hp]
    · rw [cos_zero]
      exact le_trans (by linarith : 1/2 ≤ -(predict (midpoint A c θ) - 1)) (neg_le_abs _)

/-- For these two possible angles the midpoint threshold is exact. -/
theorem binary_resolution_iff (A c θ : ℝ) (hc : 0 < c) {ε : ℝ} :
    (∃ predict : ℝ → ℝ, ∀ φ : ℝ, (φ = 0 ∨ φ = π/2) → ∀ m : ℝ,
      |m - action A c θ φ (π/2)| ≤ ε → |predict m - cos φ| < 1/2) ↔
    ε < c*π/4 := by
  constructor
  · rintro ⟨predict,hp⟩
    obtain ⟨φ,hφ,hm,herr⟩ := midpoint_obstruction A c θ hc predict
    exact lt_of_not_ge fun he => herr.not_gt (hp φ hφ _ (hm.le.trans he))
  · intro he
    refine ⟨fun m => if m < midpoint A c θ then 1 else 0, ?_⟩
    intro φ hφ m hm
    dsimp only
    obtain ⟨h0,h1⟩ := midpoint_gaps A c θ
    rcases hφ with rfl | rfl
    · have hlt : m < midpoint A c θ := by linarith only [(abs_le.mp hm).2, h0, he]
      rw [ite_eq_left hlt, cos_zero, sub_self, abs_zero]
      norm_num
    · have hgt : midpoint A c θ < m := by linarith only [(abs_le.mp hm).1, h1, he]
      rw [ite_eq_right hgt.not_gt, cos_pi_div_two, sub_self, abs_zero]
      norm_num

/-- Frequency weighting changes the sum by the frequency gap times
the signed transfer. The unweighted sum is constant by action_sum. -/
theorem weighted_change (ω ν A B c θ φ t : ℝ) :
    (ω * action A c θ φ t + ν * action B c φ θ t) - (ω*A + ν*B) =
      (ω-ν) * impulse c θ φ t := by
  unfold action
  rw [impulse_swap c θ φ]
  ring

theorem weighted_unchanged_iff (ω ν A B c θ φ t : ℝ) :
    ω * action A c θ φ t + ν * action B c φ θ t = ω*A + ν*B ↔
      ω = ν ∨ impulse c θ φ t = 0 := by
  rw [← sub_eq_zero, weighted_change, mul_eq_zero, sub_eq_zero]

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.decode_exact
#print axioms Unification.PrimeTransport.Exchange.decode_error
#print axioms Unification.PrimeTransport.Exchange.endpoint_alias
#print axioms Unification.PrimeTransport.Exchange.midpoint_gaps
#print axioms Unification.PrimeTransport.Exchange.midpoint_obstruction
#print axioms Unification.PrimeTransport.Exchange.binary_resolution_iff
#print axioms Unification.PrimeTransport.Exchange.weighted_change
#print axioms Unification.PrimeTransport.Exchange.weighted_unchanged_iff
