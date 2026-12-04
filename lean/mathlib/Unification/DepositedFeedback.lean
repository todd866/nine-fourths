import Unification.DepositedFeedback.Budget
import Unification.DepositedFeedback.Capacity
import Unification.DepositedFeedback.Capture
import Unification.DepositedFeedback.Cooling
import Unification.DepositedFeedback.Enrichment
import Unification.DepositedFeedback.Horizon
import Unification.DepositedFeedback.Jeans
import Unification.DepositedFeedback.Modes
import Unification.DepositedFeedback.Phases
import Unification.DepositedFeedback.Renewal
import Unification.DepositedFeedback.Resolution
import Unification.DepositedFeedback.Seeds

/-! A scalar produced by an organised donor supports an independently phased
recipient. The recipient supplies its own initial activity and rotation law.
The cosmology modules give separate physical results about gravitational
growth and the dependence of its unstable band on sound speed. -/

namespace Unification.DepositedFeedback

open Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The donor shares half its deposit. Two ticks later the recipient supports
each of its own phases at the rotations selected at that site, for all time. -/
theorem shared_deposit_supports_phase_family (U : E ≃ₗᵢ[ℝ] E)
    (u : E) (hu : ‖u‖ = 1) {n : ℕ} (ω p : PhaseTuple n) (t : ℕ) :
    let V := phaseRotation ω
    let recipient := (distribute (org u) (phasePoint p)).2
    (advance V)^[t] (advance V (advance V recipient)) =
      org (phasePoint (ω ^ (t+2) * p)) := by
  dsimp only
  rw [(shared_deposit_recruits U (phaseRotation ω) u (phasePoint p) hu (phasePoint_norm p)).2,
    phaseRotation_phasePoint, phaseRotation_phasePoint, maintained_phase_orbit]
  congr 2
  rw [pow_add]
  simp [pow_two, mul_assoc]

#print axioms shared_deposit_supports_phase_family

end Unification.DepositedFeedback
