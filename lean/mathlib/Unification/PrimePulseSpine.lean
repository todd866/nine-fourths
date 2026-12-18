import Unification.PrimePulseEnergy
import Unification.PrimePulseRisk
import Unification.PrimePulseBudget

/-!
# What positive rate requires in the exchange model

Suppose a surjective dynamical system is represented faithfully by
completed pulse cycles. If the two original log-frequency energies at
the detector sum to their baseline at every alignment, the system is
the identity. Only the observed pair on each channel needs to satisfy
this condition. The implication is specific to this exchange law.
-/

noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real MeanDimension

variable {d : ℕ} [NeZero d] (σ : ℝ) (h : 1 < σ) (a : ℝ)
variable {X : Type} (T : X → X) (u : X → ↥(carrier σ h a d))

def balanced (z : ↥(carrier σ h a d)) (i : Fin d) : Prop :=
  portEnergy i (cycle σ h a ((chart σ h a d).symm z) (π + π/2)) = portEnergy i z.val

/-- The equality at time zero propagates in both directions because it
holds at every represented state and every state has a predecessor. -/
theorem frozen_history (hs : Function.Surjective T)
    (he : Function.Semiconj u T (sampled σ h a))
    (hb : ∀ x i, balanced σ h a (u x) i) (j : ℤ) (x : X) :
    history σ h a (u (T x)) j = history σ h a (u x) j := by
  have hmove (k : ℤ) (y : X) :
      history σ h a (u (T y)) k = history σ h a (u y) (k+1) := by
    rw [he y, sampled_eq, history_step]
  induction j using Int.inductionOn' generalizing x with
  | b => exact 0
  | zero =>
    rw [history_zero, history_zero, he x]
    exact funext fun i => ((energy_iff_next σ h a (u x) i).mp (hb x i)).symm
  | succ k _ ih => rw [← hmove k (T x), ← hmove k x, ih (T x)]
  | pred k _ ih =>
    obtain ⟨y,rfl⟩ := hs x
    rw [hmove (k-1) (T y), hmove (k-1) y, sub_add_cancel]
    exact ih y

theorem balance_forces_identity (hs : Function.Surjective T) (hu : Function.Injective u)
    (he : Function.Semiconj u T (sampled σ h a))
    (hb : ∀ x i, balanced σ h a (u x) i) : T = id := by
  funext x
  apply hu
  apply (chart σ h a d).symm.injective
  funext j i
  exact Subtype.ext (congrFun (frozen_history σ h a T u hs he hb j x) i)

/-- Positive mean dimension forces a nonzero transient bare-energy
difference somewhere, even though every port resets at each full tick. -/
theorem positive_requires_excursion [MetricSpace X] [CompactSpace X]
    (hs : Function.Surjective T) (hu : Function.Injective u)
    (he : Function.Semiconj u T (sampled σ h a)) (hr : 0 < mdim T) :
    ∃ x i, ¬ balanced σ h a (u x) i := by
  by_contra! hn
  have h0 : Isometry T := by
    rw [balance_forces_identity σ h a T u hs hu he hn]
    exact isometry_id
  exact hr.ne' (isometry_zero h0)

theorem full_excursion (d : ℕ) [NeZero d] :
    ∃ z : ↥(carrier σ h a d), ∃ i, ¬ balanced σ h a z i := by
  let _ : CompactSpace ↥(carrier σ h a d) :=
    isCompact_iff_compactSpace.mp (carrier_compact σ h a d)
  refine positive_requires_excursion σ h a (sampled σ h a) id ?_ Function.injective_id
    (fun _ => rfl) ?_
  · rw [sampled_eq]
    exact (step σ h a d).surjective
  · rw [sampled_rate]
    exact Nat.cast_pos.mpr (NeZero.pos d)

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.frozen_history
#print axioms Unification.PrimeTransport.Exchange.balance_forces_identity
#print axioms Unification.PrimeTransport.Exchange.positive_requires_excursion
#print axioms Unification.PrimeTransport.Exchange.full_excursion
