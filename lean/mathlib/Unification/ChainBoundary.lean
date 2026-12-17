import Unification.ChainMemory

/-!
# When does a record of the surroundings become a liability?

Fix the chain shape and a finite set of messages about the environment.
Let f be the conditional probability of a later event given each message.
After the message is written, either keep the original environment (weight r)
or make a fresh independent draw conditional on the same shape (weight 1-r).
The reader still has the original message. The event can concern a whole
future path. The refresh occurs once, before that path begins.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset Anthro.Price

/-- Expected squared error of a binary forecast x at event probability p. -/
def eventLoss (p x : ℝ) := p * (1 - x)^2 + (1 - p) * x^2

variable {I : Type*} (s : Finset I) (q f : I → ℝ)

/-- The reference uses the shape alone. The second reader adds a correction d
based on the original message. Algebra also covers scores outside [0,1]. -/
def boundaryGain (r : ℝ) (d : I → ℝ) : ℝ :=
  let m := wMean s q f
  ∑ i ∈ s, q i * (eventLoss (r * f i + (1-r) * m) m -
    eventLoss (r * f i + (1-r) * m) (m + d i))

/-- A transferred correction need not be calibrated. Only its cross moment
with the true deviation and its own second moment enter its gain. -/
theorem boundary_gain_split (r : ℝ) (d : I → ℝ) :
    boundaryGain s q f r d =
      2 * r * wMean s q (fun i => (f i - wMean s q f) * d i) -
        wMean s q (fun i => d i ^ 2) := by
  simp only [boundaryGain, eventLoss, wMean]
  generalize (∑ i ∈ s, q i * f i) = m
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- A reader calibrated before the intervention can scale its displacement
from the conditional mean by a. The best scale is the retention r. -/
theorem boundary_calibrated (r a : ℝ) :
    boundaryGain s q f r (fun i => a * (f i - wMean s q f)) =
      (r ^ 2 - (a - r)^2) * wVar s q f := by
  rw [wVar_eq_wMean_sq]
  simp only [boundaryGain, eventLoss, wMean]
  generalize (∑ i ∈ s, q i * f i) = m
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- For any informative calibrated message, trusting the old forecast in
full beats ignoring it precisely above half retention. -/
theorem boundary_trust_iff (positive : 0 < wVar s q f) (r : ℝ) :
    0 < boundaryGain s q f r (fun i => f i - wMean s q f) ↔ 1 / 2 < r := by
  have h := boundary_calibrated s q f r 1
  simp only [one_mul] at h
  rw [h, mul_pos_iff_of_pos_right positive]
  constructor <;> intro h' <;> nlinarith

/-- The calibrated gain is the variance remaining after the refresh.
The penalty for using scale a is the squared error in the retention
estimate times the original variance. -/
theorem boundary_regret [Fintype I] [DecidableEq I] (hq : ∑ i ∈ s, q i = 1) (r a : ℝ) :
    wVar s q (fun i => r * f i + (1-r) * wMean s q f) -
      boundaryGain s q f r (fun i => a * (f i - wMean s q f)) =
        (a - r)^2 * wVar s q f := by
  have h := refresh_variance hq f (wMean s q f) (1-r)
  rw [sub_sub_cancel] at h
  rw [h, boundary_calibrated]
  ring

/-- A different readout cannot improve on the calibrated score on that
same message space. The loss gap is exactly the weighted prediction error. -/
theorem boundary_ceiling (r : ℝ) (d : I → ℝ) :
    r^2 * wVar s q f - boundaryGain s q f r d =
      wMean s q (fun i => (d i - r * (f i - wMean s q f)) ^ 2) := by
  rw [wVar_eq_wMean_sq]
  simp only [boundaryGain, eventLoss, wMean]
  generalize (∑ i ∈ s, q i * f i) = m
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

end
end Unification.CellBio.Folding
