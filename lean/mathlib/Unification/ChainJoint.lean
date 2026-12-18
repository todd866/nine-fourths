import Unification.ChainRequest

/-!
# Two contacts exposed, one tested

A partner presents a cue. A binary writer recruits one of two responses.
The payoff is observed after the choice. The signed difference in returns
can be measured without telling the writer which contact was tested.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset Anthro.Price

variable {I J K : Type*}

/-- Breaking the association with the cue while keeping both reader
frequencies fixed loses exactly a covariance with the response contrast. -/
theorem pairing_return (s : Finset I) (q b x y : I → ℝ)
    (mass : ∑ i ∈ s, q i = 1) :
    wMean s q (fun i => b i * x i + (1 - b i) * y i) -
      (wMean s q b * wMean s q x + (1 - wMean s q b) * wMean s q y) =
    wCov s q b (fun i => x i - y i) := by
  rw [wCov_eq_mean_mul_sub mass]
  have h : wMean s q (fun i => b i * x i + (1 - b i) * y i) =
      wMean s q (fun i => b i * (x i - y i)) + wMean s q y := by
    unfold wMean
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [h]
  have sub : wMean s q (fun i => x i - y i) = wMean s q x - wMean s q y := by
    simp only [wMean, mul_sub, sum_sub_distrib]
  rw [sub]
  ring

/-- In the difference of two triple laws, an additive response to the
exposed contacts cancels when both margins with the hidden contact agree.
The last factor is the contrast between the two readers at that contact. -/
theorem joint_residual (s : Finset I) (t : Finset J) (u : Finset K)
    (d : I → J → K → ℝ) (b : I → J → ℝ) (x : K → ℝ)
    (a : I → ℝ) (c : J → ℝ)
    (first : ∀ i ∈ s, ∀ k ∈ u, ∑ j ∈ t, d i j k = 0)
    (second : ∀ j ∈ t, ∀ k ∈ u, ∑ i ∈ s, d i j k = 0) :
    (∑ k ∈ u, (∑ i ∈ s, ∑ j ∈ t, d i j k * b i j) * x k) =
    ∑ k ∈ u, (∑ i ∈ s, ∑ j ∈ t, d i j k * (b i j - a i - c j)) * x k := by
  refine sum_congr rfl (fun k hk => ?_)
  have one : (∑ i ∈ s, ∑ j ∈ t, d i j k * a i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [← sum_mul, first i hi k hk, zero_mul]
  have two : (∑ i ∈ s, ∑ j ∈ t, d i j k * c j) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [← sum_mul, second j hj k hk, zero_mul]
  simp only [mul_sub, sum_sub_distrib, one, two, sub_zero]

/-- The first response wins a tie. The fitted score is allowed to differ
from the payoff difference in the environment of evaluation. -/
def cueReturn (score x y : ℝ) := if 0 ≤ score then x else y

/-- When a group is removed from training and that changes the preferred
response, the group itself must have favoured the original decision. -/
theorem held_loss (d x y : ℝ) :
    cueReturn d x y - cueReturn (d - (x-y)) x y =
    if (0 ≤ d ↔ 0 ≤ d - (x-y)) then 0 else |x-y| := by
  unfold cueReturn
  by_cases h : 0 ≤ d <;> by_cases k : 0 ≤ d - (x-y) <;>
    simp [h,k]
  · exact (abs_of_pos (by linarith : 0 < x-y)).symm
  · rw [abs_of_neg (by linarith : x-y < 0)]
    ring

/-- Full-information benefit minus the exact price of leaving out each
starting group. Scores include the masses of both the cue and group.
The two candidate responses stay fixed. -/
theorem held_return (s : Finset I) (t : Finset J) (x y : I → J → ℝ)
    (f g : I → ℝ) (hx : ∀ i, f i = ∑ j ∈ t, x i j)
    (hy : ∀ i, g i = ∑ j ∈ t, y i j) :
    (∑ i ∈ s, ∑ j ∈ t, cueReturn (f i - g i - (x i j - y i j)) (x i j) (y i j)) -
      max (∑ i ∈ s, f i) (∑ i ∈ s, g i) =
    min (positivePartSum s f g) (positivePartSum s g f) -
      ∑ i ∈ s, ∑ j ∈ t,
        if (0 ≤ f i - g i ↔ 0 ≤ f i - g i - (x i j - y i j)) then 0 else |x i j - y i j| := by
  have byCue (i : I) :
      max (f i) (g i) = ∑ j ∈ t, cueReturn (f i - g i) (x i j) (y i j) := by
    by_cases h : 0 ≤ f i - g i
    · simp only [cueReturn, ite_eq_left h, max_eq_left (sub_nonneg.mp h), ← hx i]
    · simp only [cueReturn, ite_eq_right h, max_eq_right (le_of_not_ge (mt sub_nonneg.mpr h)), ← hy i]
  rw [← request_gap]
  simp only [← held_loss, sum_sub_distrib, ← byCue]
  ring

/-- If a catalogue admits a left inverse for pair counts, a whole
population is identified within that catalogue. The inverse can have
negative entries. This statement concerns exact counts, with no noise. -/
theorem recover_population (s : Finset I) (t : Finset J) [DecidableEq I]
    (m : J → I → ℝ) (r : I → J → ℝ)
    (left : ∀ i ∈ s, ∀ k ∈ s, ∑ j ∈ t, r i j * m j k = if k = i then 1 else 0)
    (p : I → ℝ) (i : I) (hi : i ∈ s) :
    (∑ j ∈ t, r i j * ∑ k ∈ s, m j k * p k) = p i := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ s, (if k = i then (1:ℝ) else 0) * p k := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [← sum_mul, left i hi k hk]
    _ = p i := by simp [ite_mul, hi]

/-- Two indistinguishable environments require a common action at a
given cue. With equal prior weights, twice the loss is the smaller
absolute contrast when the two actions have opposing advantages. -/
theorem two_worlds (x y : ℝ) :
    max x 0 + max y 0 - max (x + y) 0 =
      if x * y < 0 then min |x| |y| else 0 := by
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg a b)), max_eq_left a, max_eq_left b,
      max_eq_left (add_nonneg a b), sub_self]
  · rw [max_eq_left a, max_eq_right b, abs_of_nonneg a, abs_of_nonpos b]
    by_cases t : x*y < 0
    · rw [ite_eq_left t]
      rcases le_total 0 (x+y) with c|c
      · rw [max_eq_left c, min_eq_right (by linarith)]
        ring
      · rw [max_eq_right c, min_eq_left (by linarith)]
        ring
    · rw [ite_eq_right t]
      have z : x*y = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos a b) (not_lt.mp t)
      rcases mul_eq_zero.mp z with h|h
      · simp [h,max_eq_right b]
      · simp [h,max_eq_left a]
  · rw [max_eq_right a, max_eq_left b, abs_of_nonpos a, abs_of_nonneg b]
    by_cases t : x*y < 0
    · rw [ite_eq_left t]
      rcases le_total 0 (x+y) with c|c
      · rw [max_eq_left c, min_eq_left (by linarith)]
        ring
      · rw [max_eq_right c, min_eq_right (by linarith)]
        ring
    · rw [ite_eq_right t]
      have z : x*y = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg a b) (not_lt.mp t)
      rcases mul_eq_zero.mp z with h|h
      · simp [h,max_eq_left b]
      · simp [h,max_eq_right a]
  · rw [ite_eq_right (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos a b)),
      max_eq_right a, max_eq_right b, max_eq_right (add_nonpos a b)]
    ring

end
end Unification.CellBio.Folding
