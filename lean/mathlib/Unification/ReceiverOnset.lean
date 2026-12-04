import Unification.CodeShadow
import Unification.ReceiverOnset.Asynchronous
import Unification.ReceiverOnset.Controls
import Unification.ReceiverOnset.Directional

/-!
# A receiver that forms under reciprocal interactions

The signal and its receiving direction share a symmetric local law. Directional
formation, turnover, readout after a neutral interval, descent along a lineage
and ablations use this same law or stated interventions. The resulting rank-one
input channel fits the code-layer interface. See `docs/RECEIVER_ONSET.md`.
-/

namespace Unification.ReceiverOnset.Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual influence of the remote mode on the local carrier, before clipping. -/
noncomputable def influence (r : E) : E →ₗ[ℝ] ℝ := (4 : ℝ) • (innerₛₗ ℝ r)

theorem influence_apply (r q : E) : influence r q = 4 * inner ℝ r q := rfl

theorem evolve_uses_influence (s : Field E) :
    (evolve s).x = clip (s.x / 2 + influence s.r s.y) := by
  rw [influence_apply, real_inner_comm]
  rfl

theorem acquired_influence_onto {u : E} (hu : ‖u‖ = 1) :
    Function.Surjective (influence u) := by
  intro z
  refine ⟨(z / 4) • u, ?_⟩
  rw [influence_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

/-- A formed unit receiver supplies a scalar code layer in the existing proof spine. -/
noncomputable def modeLayer {u : E} (hu : ‖u‖ = 1) : CodeShadow.CodeLayer E ℝ 1 :=
  .ofLinearSurjection (influence u) (acquired_influence_onto hu) (by simp)

theorem influence_zero : influence (0 : E) = 0 := by
  ext q
  simp [influence_apply]

/-- From a neutral contact the formed field acquires a one-dimensional linear
input channel. The full bounded response clips this channel after adding local activity. -/
theorem formed_channel_cells (u : E) (hu : ‖u‖ = 1) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hx' : x ≤ 1) (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) :
    CodeShadow.cellsWritten (influence (liftState u (blank x y)).r) = 0 ∧
    CodeShadow.cellsWritten (influence (evolve (evolve (liftState u (blank x y)))).r) = 1 := by
  constructor
  · have hr : (liftState u (blank x y)).r = 0 := zero_smul ℝ u
    rw [hr, influence_zero]
    simp [CodeShadow.cellsWritten]
  · rw [form_direction u hu hx hx' hy hy']
    have hr : (liftState u trained).r = u := one_smul ℝ u
    rw [hr]
    exact CodeShadow.shadow_direct_cells (modeLayer hu)

end Unification.ReceiverOnset.Directional

#print axioms Unification.ReceiverOnset.Directional.acquired_influence_onto
#print axioms Unification.ReceiverOnset.Directional.formed_channel_cells
