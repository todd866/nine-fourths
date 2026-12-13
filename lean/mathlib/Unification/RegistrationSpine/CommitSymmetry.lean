import Unification.RegistrationSpine.CommitClock

/-!
# Reversing an entire preparation opportunity

The readout can remember a sign across bounded disturbances. This
static selection criterion still gives identical opportunities on a
history and the history with both initial phases and label reversed.
-/
namespace Unification.RegistrationSpine.CommitSymmetry
open PhaseBlind PowerWait RobustCommit CommitClock MemorySelection CommitInformation
  TimeInfiniteD PrimeBathArrow Set
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem same_power {m z : ℂ} (eq : Complex.normSq m = Complex.normSq z)
    (b : Bool) (g δ : ℝ) : Reliable m g δ b ↔ Reliable z g δ b := by
  simp only [Reliable,Prepared,interference,eq]

theorem back (P : ℕ) (θ : PrimeTorus) (t : ℝ) :
    signal P (-θ) (-t) = star (signal P θ t) := by
  unfold signal
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro p _
  have w : primeMode p (-t) = star (primeMode p t) := by
    rw [star_primeMode,primeMode,mul_neg,neg_mul]
  have flip : unitPhase (-θ p) = star (unitPhase (θ p)) := by
    simp only [unitPhase,AddCircle.toCircle_neg]
    exact Circle.coe_inv_eq_conj _
  rw [Pi.neg_apply,flip,w,star_mul',star_mul']
  simp

theorem reversal (P : ℕ) (θ : PrimeTorus) (g δ t : ℝ) :
    -t ∈ ready P (-θ) g δ ↔ t ∈ ready P θ g δ := by
  have e : Complex.normSq (signal P (-θ) (-t)) = Complex.normSq (signal P θ t) := by
    rw [back,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_star]
  exact forall_congr' (fun b => same_power e b g δ)

theorem reflected (P : ℕ) (θ : PrimeTorus) (g δ a t : ℝ) :
    a-t ∈ ready P θ g δ ↔ t ∈ ready P (-(θ + primeFlow a)) g δ := by
  have e : signal P θ (a-t) = signal P (θ + primeFlow a) (-t) := by
    rw [translate,sub_eq_add_neg]
  rw [show a-t ∈ ready P θ g δ ↔ -t ∈ ready P (θ + primeFlow a) g δ by
    simp only [ready,mem_ofPred,e]]
  simpa only [neg_neg] using (reversal P (θ + primeFlow a) g δ (-t)).symm

end
end Unification.RegistrationSpine.CommitSymmetry
#print axioms Unification.RegistrationSpine.CommitSymmetry.same_power
#print axioms Unification.RegistrationSpine.CommitSymmetry.back
#print axioms Unification.RegistrationSpine.CommitSymmetry.reversal
#print axioms Unification.RegistrationSpine.CommitSymmetry.reflected
