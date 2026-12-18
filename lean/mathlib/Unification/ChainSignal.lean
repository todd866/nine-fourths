import Unification.ChainRevaluation

/-!
# Choosing whether to keep the present surroundings

A reader can retain the present direction or accept a fresh draw at
the same shape. In the first calculation it acts just once. The second
calculation allows repeated decisions and accounts for the places the
reader now visits. The distribution of those visits may change.
-/

namespace Unification.CellBio.Folding
noncomputable section
open Finset Anthro.Price
variable {I : Type*} (s : Finset I) (q : I → ℝ)

/-- Conditional expected outcome after a single choice. A chance b of
keeping the present direction gives the remaining mass to a fresh draw. -/
def keepValue (f b : I → ℝ) (i : I) :=
  b i * f i + (1 - b i) * wMean s q f

/-- Selection for keeping a direction is exactly a within-shape covariance.
A constant retention rate has no advantage under this initial law. -/
theorem keep_gain (f b : I → ℝ) (mass : ∑ i ∈ s, q i = 1) :
    wMean s q (keepValue s q f b) - wMean s q f = wCov s q b f := by
  rw [wCov_eq_mean_mul_sub mass]
  let m := wMean s q f
  have hm : wMean s q (fun _ => m) = m := wMean_const mass m
  change wMean s q (fun i => b i * f i + (1-b i) * m) - m =
    wMean s q (fun i => b i * f i) - wMean s q b * m
  calc
    _ = wMean s q (fun i => b i * f i + (1-b i) * m) -
        wMean s q (fun _ => m) := by rw [hm]
    _ = _ := by
      unfold wMean
      rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring

/-- A sign and its complement give opposite gains. For a ±1 signal
the two possible meanings of a single bit are the cases a = ±1. -/
theorem signed_keep_gain (f z : I → ℝ) (a : ℝ) (mass : ∑ i ∈ s, q i = 1) :
    wMean s q (keepValue s q f (fun i => 1/2 + (a/2)*z i)) - wMean s q f =
      a/2 * wCov s q z f := by
  rw [keep_gain s q _ _ mass, wCov_add_left mass (fun _ => 1/2) (fun i => a/2*z i),
    wCov_const_left mass, wCov_const_mul_left mass, zero_add]

/-- The best informed action has mean gain half the mean absolute
deviation from the shape mean. It can use a different decision at
each direction. -/
theorem keep_ceiling (f : I → ℝ) (mass : ∑ i ∈ s, q i = 1) :
    wMean s q (fun i => max (f i) (wMean s q f)) - wMean s q f =
      wMean s q (fun i => |f i - wMean s q f|) / 2 := by
  let m := wMean s q f
  have eq : 2 * wMean s q (fun i => max (f i) m) =
      wMean s q (fun i => |f i-m|) + wMean s q f + (∑ i ∈ s, q i) * m := by
    unfold wMean
    rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change 2 * (q i * max (f i) m) = q i * |f i-m| + q i * f i + q i * m
    rcases le_total (f i) m with h|h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [mass, one_mul] at eq
  dsimp [m] at eq
  linarith

/-- At every direction the loss from choosing the wrong action is
the probability of that mistake times its consequence. -/
theorem keep_regret (f b : I → ℝ) (i : I) :
    max (f i) (wMean s q f) - keepValue s q f b i =
      |f i - wMean s q f| * (if wMean s q f ≤ f i then 1 - b i else b i) := by
  unfold keepValue
  split
  next h => rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  next h =>
    rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    ring

/-- With pointwise gain errors at most ε on the candidate family, the
empirical winner loses at most 2ε to any other member. The uniform
error is a separate hypothesis, not a sampling or transfer guarantee. -/
theorem keep_selection {J : Type*} (truth observed : J → ℝ) (ε : ℝ)
    (close : ∀ j, |observed j - truth j| ≤ ε)
    (winner : J) (fit : ∀ j, observed j ≤ observed winner) (j : J) :
    truth j - truth winner ≤ 2*ε := by
  linarith [(abs_le.mp (close winner)).2, (abs_le.mp (close j)).1, fit j]

/-- Repeated choices before each proposal. The value difference from
a reference policy D is a sum of action differences evaluated with D's
continuation values, weighted by the visits of the new policy C. -/
theorem repeated_advantage
    (K C D : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (g v u : I → ℝ)
    (start visits : (I → ℝ) →ₗ[ℝ] ℝ)
    (newLaw : C (revalue K g v) = v) (oldLaw : D (revalue K g u) = u)
    (flow : ∀ x, visits x = start x + visits (C (K x))) :
    start v - start u = visits (C (revalue K g u) - D (revalue K g u)) := by
  have recur : C (K (v-u)) = v - C (revalue K g u) := by
    have h : K (v-u) = revalue K g v - revalue K g u := by
      simp only [revalue, map_sub, add_sub_add_left_eq_sub]
    rw [h, map_sub, newLaw]
  have h := flow (v-u)
  rw [recur, map_sub, map_sub, map_sub] at h
  rw [oldLaw, map_sub]
  linarith

end
end Unification.CellBio.Folding
