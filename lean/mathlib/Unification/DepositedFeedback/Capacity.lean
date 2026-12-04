import Unification.Coherence
import Unification.DepositedFeedback.Resolution

namespace Unification.DepositedFeedback

/-- A code for a signed preparation can use its entire exterior trace and an arbitrary
finite interior label. Under a common rotation the trace is fixed, so any shortfall
of labels forces a collision between preparations whose carriers stay separated. -/
theorem signed_coherence_overflow {n : ℕ} (ω : PhaseTuple n) {Label : Type*} [Fintype Label]
    (encode : (Fin (n+1) → Bool) → Label) (shortfall : Fintype.card Label < 2^(n+1)) :
    let record := fun s : Fin (n+1) → Bool =>
      ((fun t : ℕ => ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases s)))).x),
       encode s)
    (2^(n+1) - Fintype.card Label ≤ 2^(n+1) - (Set.range record).ncard) ∧
    ∃ s q, s ≠ q ∧ record s = record q ∧
      ∀ t : ℕ, 2 / Real.sqrt (n+1 : ℝ) ≤
        dist ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases s)))).y
          ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases q)))).y := by
  intro record
  have fixed (s : Fin (n+1) → Bool) : (record s).1 = fun _ => (1 : ℝ) :=
    signed_scalar_trace ω s
  have cardBound : Fintype.card Label < Fintype.card Bool ^ (n+1) := by simpa using shortfall
  obtain ⟨collision, deficit⟩ :=
    Coherence.coherence_overflow (result := record) (K := Bool) (T := n+1) fixed cardBound
  refine ⟨by simpa using deficit, ?_⟩
  classical
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨s, q, hcode, hne⟩ := collision
  exact ⟨s, q, hne, hcode, signed_bulk_separation ω s q hne⟩

end Unification.DepositedFeedback
