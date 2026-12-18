import Unification.HilbertHydrodynamics.UnrecordedResponse
import Unification.DetectorReference

/-!
# Two ways a detector record can lose an oscillator response

Optional integration check for the observer and detector branches.
Compare two experiments on a partner with the same initial state.
Each detector receives the same partner coordinate plus its own offset.
The offsets may vary arbitrarily with time and are held fixed between
experiments. No statistical hypothesis enters the cancellation.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Filter Topology
open Unification.TripodElectrical

def partnerReadings {m : ℕ} (error : ℝ → Fin m → ℝ) (k : ℕ)
    (z : l2 × l2) (t : ℝ) (i : Fin m) : ℝ :=
  (coupled t z).2 k + error t i

/-- With every arm relative, even a directly monitored common change cancels.
If one arm keeps the absolute reading, its contrast tends to one. -/
theorem reference_response {m : ℕ} (hm : 1 ≤ m) (S : StarNetwork m)
    (error : ℝ → Fin m → ℝ) (w : l2) (k : ℕ) :
    let x := partnerReadings error k (encounter w k)
    let y := partnerReadings error k (encounter w (k+1))
    prefixTrace k (encounter w k) = prefixTrace k (encounter w (k+1)) ∧
    Tendsto (fun t => Unification.DetectorReference.reference S (x t) - Unification.DetectorReference.reference S (y t)) atTop (𝓝 1) ∧
    (∀ t, Unification.DetectorReference.encode S Finset.univ (x t) = Unification.DetectorReference.encode S Finset.univ (y t)) ∧
    ∀ (f : Finset (Fin m)) (i : Fin m), i ∉ f →
      Tendsto (fun t => Unification.DetectorReference.encode S f (x t) i - Unification.DetectorReference.encode S f (y t) i) atTop (𝓝 1) := by
  dsimp only
  refine ⟨identical_pair_trace w k, ?_, ?_, ?_⟩
  · apply (partner_difference w k).congr'
    filter_upwards with t
    unfold partnerReadings
    rw [Unification.DetectorReference.reference_shift S hm, Unification.DetectorReference.reference_shift S hm]
    ring
  · intro t
    apply (Unification.DetectorReference.all_relative_eq_iff S hm _ _).mpr
    refine ⟨(coupled t (encounter w k)).2 k - (coupled t (encounter w (k+1))).2 k, ?_⟩
    funext i
    simp only [partnerReadings]
    ring
  · intro f i hi
    apply (partner_difference w k).congr'
    filter_upwards with t
    simp only [Unification.DetectorReference.encode, ite_eq_right hi, partnerReadings]
    ring

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.reference_response
