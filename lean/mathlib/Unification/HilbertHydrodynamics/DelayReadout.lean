import Unification.HilbertHydrodynamics.ParityClock

/-!
# Two intensities on a calibrated orbit

The detector receives a present intensity and one earlier reading from
a known displacement. No quadrature or future sample is an input.
The sign test uses only multiplication and addition.
-/

noncomputable section
namespace HilbertSpine.DelayReadout

open Filter Topology Bath Prospect

/-- The arguments are the signed displacement, present and earlier intensities. -/
def score (d s p : ℝ) := p - s + d^2 * p * s

def estimate (d s p : ℝ) := score d s p / (2 * d * p * s)

private theorem positive (t : ℝ) : 0 < signal t := by unfold signal; positivity

theorem identity (t d : ℝ) :
    score d (signal t) (signal (t-d)) = 2 * d * signal (t-d) * signal t * t := by
  unfold score signal
  field_simp
  ring

theorem recover (t : ℝ) {d : ℝ} (hd : d ≠ 0) :
    estimate d (signal t) (signal (t-d)) = t := by
  rw [estimate, identity, mul_div_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd)
    (positive _).ne') (positive _).ne'

theorem forecast (t h : ℝ) {d : ℝ} (hd : d ≠ 0) (b : Bool) :
    let s := signal t
    let p := signal (t-d)
    preview s (estimate d s p * s) h b = signal (move h b t) := by
  dsimp only
  rw [recover _ hd, ← quadrature_eq, exact_preview]

theorem ranks (t : ℝ) {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    signal (t+h) < signal (t-h) ↔ 0 < score d (signal t) (signal (t-d)) := by
  rw [identity, mul_pos_iff_of_pos_left (mul_pos (mul_pos (mul_pos two_pos hd)
    (positive _)) (positive _))]
  exact (better t hh).trans (by rw [quadrature_eq, mul_pos_iff_of_pos_right (positive t)])

theorem improves (t : ℝ) {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    signal t < signal (move h (decide (0 < score d (signal t) (signal (t-d)))) t)
      ↔ h < 2 * |t| := by
  have same : decide (0 < score d (signal t) (signal (t-d))) =
      decide (0 < quadrature t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (ranks t hd hh).symm.trans (better t hh)
  rw [same, improvement _ hh]

/-- Error in the sign test with clipped readings. Only the two indicated
unit bounds are used in the product difference. -/
theorem perturbation (d : ℝ) {s p s' p' ε : ℝ}
    (hs : |s| ≤ 1) (hp' : |p'| ≤ 1) (es : |s'-s| ≤ ε) (ep : |p'-p| ≤ ε) :
    |score d s' p' - score d s p| ≤ (2 + 2*d^2) * ε := by
  have prod : |p'*s'-p*s| ≤ ε+ε := by
    rw [show p'*s'-p*s = p'*(s'-s) + (p'-p)*s by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hp').trans es)
      ((mul_le_of_le_one_right (abs_nonneg _) hs).trans ep)
  rw [show score d s' p' - score d s p =
      ((p'-p) - (s'-s)) + d^2*(p'*s'-p*s) by unfold score; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
  refine (add_le_add ((abs_sub _ _).trans (add_le_add ep es))
    (mul_le_mul_of_nonneg_left prod (sq_nonneg d))).trans ?_
  exact le_of_eq (by ring)

/-- A measured margin above the error bound certifies the comparison.
At or below the bound the theorem makes no decision. -/
theorem certified (t : ℝ) {d h s p ε : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hp : |p| ≤ 1) (es : |s - signal t| ≤ ε) (ep : |p - signal (t-d)| ≤ ε)
    (margin : (2 + 2*d^2)*ε < |score d s p|) :
    signal (t+h) < signal (t-h) ↔ 0 < score d s p := by
  have hs : |signal t| ≤ 1 := by
    rw [abs_of_pos (positive t), signal]
    exact inv_le_one_of_one_le₀ (by simp [sq_nonneg])
  have e := abs_lt.mp ((perturbation d hs hp es ep).trans_lt margin)
  rw [ranks t hd hh]
  rcases le_or_gt (score d s p) 0 with ha | ha
  · rw [abs_of_nonpos ha] at e
    constructor <;> intro <;> linarith
  · rw [abs_of_pos ha] at e
    constructor <;> intro <;> linarith

/-- The finite grid includes composite occupation levels and the vacuum. -/
def reading (N : ℕ) (t : ℝ) := ‖occupied N t‖ ^ 2

theorem reading_limit {N : ℕ → ℕ} {u : ℕ → ℝ} {t : ℝ}
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => reading (N n) (u n)) atTop (𝓝 (signal t)) := by
  have h := (occupied_limit hN hu).norm.pow 2
  rw [evaluate, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply] at h
  simpa [reading, signal, sq] using h

/-- Convergent clock and detector errors are allowed. With a strict
limiting preference, the sign test eventually ranks the actual finite
readings at the two prospective settings correctly. -/
theorem finite_rank {N : ℕ → ℕ} {u delay step e f : ℕ → ℝ} {t d h : ℝ}
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hd : Tendsto delay atTop (𝓝 d)) (hh : Tendsto step atTop (𝓝 h))
    (he : Tendsto e atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0))
    (ht : t ≠ 0) (pd : 0 < d) (ph : 0 < h) :
    ∀ᶠ n in atTop,
      let s := reading (N n) (u n) + e n
      let p := reading (N n) (u n - delay n) + f n
      (0 < score (delay n) s p ↔
        reading (N n) (u n + step n) < reading (N n) (u n - step n)) ∧
      (score (delay n) s p < 0 ↔
        reading (N n) (u n - step n) < reading (N n) (u n + step n)) := by
  have hs := (reading_limit hN hu).add he
  have hp := (reading_limit hN (hu.sub hd)).add hf
  rw [add_zero] at hs hp
  have test := (hp.sub hs).add (((hd.pow 2).mul hp).mul hs)
  have plus := reading_limit hN (hu.add hh)
  have minus := reading_limit hN (hu.sub hh)
  have pos : 0 < 2 * d * signal (t-d) * signal t :=
    mul_pos (mul_pos (mul_pos two_pos pd) (positive _)) (positive _)
  rcases lt_or_gt_of_ne ht with ht | ht
  · have neg : score d (signal t) (signal (t-d)) < 0 := by
      rw [identity]; exact mul_neg_of_pos_of_neg pos ht
    have order : signal (t-h) < signal (t+h) := by
      rw [signal, signal, inv_lt_inv₀ (by positivity) (by positivity)]
      nlinarith [mul_neg_of_neg_of_pos ht ph]
    filter_upwards [test.eventually_lt tendsto_const_nhds neg,
        minus.eventually_lt plus order] with n hn ho
    exact ⟨iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge ho.le), iff_of_true hn ho⟩
  · have yes : 0 < score d (signal t) (signal (t-d)) := by
      rw [identity]; exact mul_pos pos ht
    filter_upwards [tendsto_const_nhds.eventually_lt test yes,
        plus.eventually_lt minus ((ranks t pd ph).mpr yes)] with n hn ho
    exact ⟨iff_of_true hn ho, iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge ho.le)⟩

end HilbertSpine.DelayReadout

#print axioms HilbertSpine.DelayReadout.identity
#print axioms HilbertSpine.DelayReadout.recover
#print axioms HilbertSpine.DelayReadout.forecast
#print axioms HilbertSpine.DelayReadout.ranks
#print axioms HilbertSpine.DelayReadout.improves
#print axioms HilbertSpine.DelayReadout.perturbation
#print axioms HilbertSpine.DelayReadout.certified
#print axioms HilbertSpine.DelayReadout.reading_limit
#print axioms HilbertSpine.DelayReadout.finite_rank
