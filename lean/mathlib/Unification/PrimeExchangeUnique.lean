import Unification.PrimeExchange
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniqueness and the instant of alignment

For the stated Hamilton equations, the squared error in scaled relative
angle and impulse has zero derivative. Its initial value is zero, which
fixes the entire path. At alignment the transferred action has maximum
magnitude and its instantaneous rate is zero.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real

/-- The equations and the two initial data determine both relative variables. -/
theorem exchange_unique (c θ φ : ℝ) (hc : 0 < c) (q J : ℝ → ℝ)
    (hq0 : q 0 = θ - φ) (hJ0 : J 0 = 0)
    (hq : ∀ t, HasDerivAt q (J t / c) t) (hJ : ∀ t, HasDerivAt J (-c * q t) t) :
    q = relative θ φ ∧ J = impulse c θ φ := by
  let e (t : ℝ) := c * (q t - relative θ φ t)
  let p (t : ℝ) := J t - impulse c θ φ t
  have he (t : ℝ) : HasDerivAt e (p t) t := by
    refine (((hq t).sub (relative_deriv c θ φ t hc)).const_mul c).congr_deriv ?_
    unfold p
    field_simp
  have hp (t : ℝ) : HasDerivAt p (-e t) t := by
    refine ((hJ t).sub (impulse_deriv c θ φ t)).congr_deriv ?_
    unfold e
    ring
  let E (t : ℝ) := e t ^ 2 + p t ^ 2
  have hd (t : ℝ) : HasDerivAt E 0 t := by
    refine (((he t).pow 2).add ((hp t).pow 2)).congr_deriv ?_
    ring
  have hz (t : ℝ) : e t = 0 ∧ p t = 0 := by
    have hn : E t = E 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    have h0 : E 0 = 0 := by simp [E, e, p, hq0, hJ0, relative, impulse]
    exact sq_add_sq_eq_zero.mp (hn.trans h0)
  exact ⟨funext fun t => sub_eq_zero.mp ((mul_eq_zero.mp (hz t).1).resolve_left hc.ne'),
    funext fun t => sub_eq_zero.mp (hz t).2⟩

/-- With the mean angle fixed and the impulses opposite, the solution
swaps the two port angles at π and restores both baseline actions. -/
theorem exchange_endpoints (c θ φ : ℝ) (hc : 0 < c) (q J : ℝ → ℝ)
    (hq0 : q 0 = θ - φ) (hJ0 : J 0 = 0)
    (hq : ∀ t, HasDerivAt q (J t / c) t) (hJ : ∀ t, HasDerivAt J (-c * q t) t) :
    (θ + φ) / 2 + q π / 2 = φ ∧ (θ + φ) / 2 - q π / 2 = θ ∧
      J π = 0 ∧ ∀ A B : ℝ, A + J π = A ∧ B - J π = B := by
  obtain ⟨h₁, h₂⟩ := exchange_unique c θ φ hc q J hq0 hJ0 hq hJ
  rw [h₁, h₂]
  refine ⟨angle_pi θ φ, ?_, ?_, ?_⟩
  · rw [relative, cos_pi]
    ring
  · simp [impulse]
  · simp [impulse]

/-- Alignment maximizes the transferred amount. Its rate vanishes there. -/
theorem alignment_peak (c θ φ : ℝ) :
    relative θ φ (π / 2) = 0 ∧ HasDerivAt (impulse c θ φ) 0 (π / 2) ∧
      ∀ t, |impulse c θ φ t| ≤ |impulse c θ φ (π / 2)| := by
  have hz : relative θ φ (π / 2) = 0 := by simp [relative]
  refine ⟨hz, ?_, ?_⟩
  · simpa only [hz, mul_zero] using impulse_deriv c θ φ (π / 2)
  · intro t
    unfold impulse
    rw [sin_pi_div_two, mul_one, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one t)

/-- For a positive initial difference the first port loses action before
alignment and regains it afterwards, throughout the exchange half-cycle. -/
theorem impulse_rate_sign {c θ φ : ℝ} (hc : 0 < c) (hθ : φ < θ) :
    (∀ t : ℝ, 0 ≤ t → t < π / 2 → deriv (impulse c θ φ) t < 0) ∧
    (∀ t : ℝ, π / 2 < t → t ≤ π → 0 < deriv (impulse c θ φ) t) := by
  constructor
  · intro t hl hu
    rw [(impulse_deriv c θ φ t).deriv, relative]
    have ht := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [pi_pos], hu⟩
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos (sub_pos.mpr hθ) ht)
  · intro t hl hu
    rw [(impulse_deriv c θ φ t).deriv, relative]
    have ht := cos_neg_of_pi_div_two_lt_of_lt hl (by linarith [pi_pos])
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hc) (mul_neg_of_pos_of_neg (sub_pos.mpr hθ) ht)

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.exchange_unique
#print axioms Unification.PrimeTransport.Exchange.exchange_endpoints
#print axioms Unification.PrimeTransport.Exchange.alignment_peak
#print axioms Unification.PrimeTransport.Exchange.impulse_rate_sign
