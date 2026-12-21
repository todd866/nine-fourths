import Unification.OrderParameter
import Mathlib.Tactic.Linarith

/-!
# Phase coherence when the tracked population changes

Use unnormalised sums of unit phasors. Their lengths equal cell count
times mean phase coherence. Leaving and entering tracks can each change
that length by at most one per track. A larger drop forces a decline
among the shared tracks even without matching their individual phases.
This interpretation requires a correct partition into shared and unique
tracks at each observation.
-/

namespace CellBio.Fungi.TrackTurnover

theorem count_times_coherence {N : ℕ} (hn : 0 < N) (θ : Fin N → ℝ) :
    (N : ℝ) * Unification.OrderParameter.orderParameter θ =
      ‖∑ i, Complex.exp (Complex.I * (θ i : ℂ))‖ := by
  unfold Unification.OrderParameter.orderParameter
  rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

variable {ι : Type*}

theorem unit_budget (s : Finset ι) (z : ι → ℂ) (hu : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∑ i ∈ s, z i‖ ≤ (s.card : ℝ) := by
  refine (norm_sum_le s z).trans_eq ?_
  rw [Finset.sum_congr rfl hu]
  simp

/-- C is the common cohort, L and E the lost and entering labels.
The two frames use C with L and C with E respectively. The inequality
also holds for lists of contributions represented with repeated labels
across these sets, since it only uses the additive decomposition. -/
theorem decline_bound (C L E : Finset ι) (z w : ι → ℂ)
    (hl : ∀ i ∈ L, ‖z i‖ = 1) (he : ∀ i ∈ E, ‖w i‖ = 1) :
    ‖(∑ i ∈ C, z i) + ∑ i ∈ L, z i‖ - ‖(∑ i ∈ C, w i) + ∑ i ∈ E, w i‖ -
      ((L.card : ℝ) + E.card) ≤ ‖∑ i ∈ C, z i‖ - ‖∑ i ∈ C, w i‖ := by
  have h := norm_add_le (∑ i ∈ C, z i) (∑ i ∈ L, z i)
  have g := norm_sub_le ((∑ i ∈ C, w i) + ∑ i ∈ E, w i) (∑ i ∈ E, w i)
  rw [add_sub_cancel_right] at g
  linarith only [h, g, unit_budget L z hl, unit_budget E w he]

/-- Whatever the change of membership, the excess drop is a lower
bound on total chordal displacement of the shared tracks. -/
theorem movement_bound (C L E : Finset ι) (z w : ι → ℂ)
    (hl : ∀ i ∈ L, ‖z i‖ = 1) (he : ∀ i ∈ E, ‖w i‖ = 1) :
    ‖(∑ i ∈ C, z i) + ∑ i ∈ L, z i‖ - ‖(∑ i ∈ C, w i) + ∑ i ∈ E, w i‖ -
      ((L.card : ℝ) + E.card) ≤ ∑ i ∈ C, ‖z i - w i‖ := by
  refine (decline_bound C L E z w hl he).trans ?_
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

#print axioms count_times_coherence
#print axioms unit_budget
#print axioms decline_bound
#print axioms movement_bound
end CellBio.Fungi.TrackTurnover
