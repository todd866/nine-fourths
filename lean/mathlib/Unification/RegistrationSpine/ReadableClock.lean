import Unification.RegistrationSpine.ReadableMemory
import Unification.RegistrationSpine.CommitUpdate

/-!
# Quantitative cost of reporting the latest sample

The bound counts worst-case compatible-state mergers. Its heat
interpretation uses the spine's separate step experiment assumptions.
-/
namespace Unification.RegistrationSpine.ReadableClock
open TimeFromReversibleWhole ReadableMemory CommitHistory Filter
noncomputable section
variable {X O M : Type*} [Fintype M] (W : ReversibleWhole X) (C : FiniteCut X O M) (m : M)

def unitCost (M : Type*) [Fintype M] :=
  Real.logb 2 ((Fintype.card M : ℝ) / ((Fintype.card M : ℝ) - 1))

theorem interval (rich : RichHistory W C) (s : ℕ)
    (r : ∀ k, s ≤ k → k < s+Fintype.card M → Readable W C m k) :
    0 < unitCost M ∧
    updateCutTime W.toForwardWhole C m s + unitCost M ≤
      updateCutTime W.toForwardWhole C m (s+Fintype.card M) := by
  obtain ⟨k,lo,hi,o,ho,h⟩ := block W C m rich s r
  obtain ⟨_,pos,c⟩ := stepMergedBitsAt_ge_minMergeBit_of_not_injOn _ _ _ _ _ h
  have mono := updateCutTime_mono W.toForwardWhole C m
  refine ⟨pos,le_trans ?_ (mono (show k+1 ≤ s+Fintype.card M from hi))⟩
  rw [updateCutTime_succ]
  exact add_le_add (mono lo) (c.trans (stepMergedBitsAt_le_stepMergedBits _ _ _ _ ho))

theorem linear (rich : RichHistory W C) (r : ∀ k, Readable W C m k) (b : ℕ) :
    b * unitCost M ≤ updateCutTime W.toForwardWhole C m (b * Fintype.card M) := by
  induction b with
  | zero => simp [updateCutTime_zero]
  | succ b ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih (le_refl (unitCost M))).trans
      (interval W C m rich _ (fun k _ _ => r k)).2

theorem heat [DecidableEq M] (rich : RichHistory W C) (r : ∀ k, Readable W C m k)
    {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W.toForwardWhole C m bath) (b : ℕ) :
    bath.kT * Real.log 2 * (b * unitCost M) ≤ model.totalHeat (b * Fintype.card M) :=
  (mul_le_mul_of_nonneg_left (linear W C m rich r b)
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le).trans
      (model.landauer_heat_ge_updateCutTime _)

theorem prime (u : M → Bool → M)
    (r : ∀ k, Readable whole (detector u) m k) :
    PersistentMemoryMerges whole.toForwardWhole (detector u) m ∧
    Tendsto (updateCutTime whole.toForwardWhole (detector u) m) atTop atTop ∧
    ∀ b : ℕ, b * unitCost M ≤
      updateCutTime whole.toForwardWhole (detector u) m (b * Fintype.card M) := by
  have p := persistent whole (detector u) m (CommitHistory.rich u) r
  exact ⟨p,updateCutTime_tendsto_atTop _ _ _ p,linear _ _ _ (CommitHistory.rich u) r⟩

theorem parity_fails (a : Bool) (s : ℕ) :
    ∃ k, s ≤ k ∧ k < s+2 ∧ ¬ Readable whole CommitUpdate.parity a k := by
  by_contra! h
  obtain ⟨k,_,_,o,_,bad⟩ := block whole CommitUpdate.parity a (CommitHistory.rich _) s
    (fun k l u => h k l (by simpa using u))
  apply bad
  intro x _ y _ e
  change xor x o = xor y o at e
  cases o <;> cases x <;> cases y <;> simp at e ⊢

end
end Unification.RegistrationSpine.ReadableClock
#print axioms Unification.RegistrationSpine.ReadableClock.interval
#print axioms Unification.RegistrationSpine.ReadableClock.linear
#print axioms Unification.RegistrationSpine.ReadableClock.heat
#print axioms Unification.RegistrationSpine.ReadableClock.prime
#print axioms Unification.RegistrationSpine.ReadableClock.parity_fails
