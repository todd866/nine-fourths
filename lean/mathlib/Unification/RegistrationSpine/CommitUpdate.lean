import Unification.RegistrationSpine.CommitHistory

/-!
# Two updates of the same availability signal

The update clock uses a maximum over compatible preparations, not
a trajectory average. For a binary overwrite, any realized pair of
different old signs with the same new sign realizes the maximum.
Surjectivity of the whole makes this possible at every positive step.
-/
namespace Unification.RegistrationSpine.CommitUpdate
open TimeInfiniteD TimeFromReversibleWhole CommitRotation CommitHistory Filter
noncomputable section

theorem ambiguity :
    ∃ x y : PrimeTorus, available x ≠ available y ∧
      available (whole.T x) = available (whole.T y) := by
  by_contra! unique
  have back (x y : PrimeTorus) (h : available (whole.T x) = available (whole.T y)) :
      available x = available y := by
    by_contra ne
    exact unique x y ne h
  have periodic (x : PrimeTorus) : available (whole.T (whole.T x)) = available x := by
    by_contra ne
    have a := unique (whole.T (whole.T x)) x ne
    have b := back x (whole.T x)
    have c := back (whole.T x) (whole.T (whole.T x))
    revert ne a b c
    generalize available (whole.T (whole.T (whole.T x))) = d
    generalize available (whole.T (whole.T x)) = e
    generalize available (whole.T x) = f
    generalize available x = g
    decide +revert
  have always (n : ℕ) : available (whole.T^[n*2] 0) = false := by
    induction n with
    | zero => simpa using alignment
    | succ n ih =>
      rw [Nat.succ_mul,Function.iterate_succ_apply',Function.iterate_succ_apply',periodic,ih]
  obtain ⟨m,h⟩ := witness (by decide : 0 < 2)
  have e := always m
  rw [iterate,zero_add,h] at e
  contradiction

def overwrite := detector (fun _ o : Bool => o)
def parity := detector (fun m o : Bool => xor m o)

theorem last (m : Bool) (k : ℕ) (x : PrimeTorus) :
    recordAtF whole.toForwardWhole overwrite m (k+1) x = available (whole.T^[k] x) := by
  rfl

theorem compatible (m : Bool) (k : ℕ) (x : PrimeTorus) :
    available x ∈ compatibleMem whole.toForwardWhole overwrite m (k+1)
      (available (whole.T x)) := by
  obtain ⟨y,ey⟩ := whole.T.surjective.iterate k x
  apply (mem_compatibleMem ..).mpr
  refine ⟨y,by rw [last,ey],?_⟩
  change available (whole.T^[k+1] y) = _
  rw [Function.iterate_succ_apply',ey]

theorem merge (m : Bool) (k : ℕ) :
    stepMergedBits whole.toForwardWhole overwrite m (k+1) = 1 := by
  let W := whole.toForwardWhole
  obtain ⟨x,y,ne,same⟩ := ambiguity
  let o := available (whole.T x)
  have hx : available x ∈ compatibleMem W overwrite m (k+1) o := compatible m k x
  have hy := compatible m k y
  rw [← same] at hy
  have ho : o ∈ realizedObs W overwrite (k+1) := by
    obtain ⟨w,_,e⟩ := (mem_compatibleMem W overwrite m (k+1) o _).mp hx
    exact ⟨w,e⟩
  have lost : ¬ Set.InjOn (fun a => overwrite.u a o)
      (compatibleMem W overwrite m (k+1) o : Set Bool) :=
    fun inj => ne (inj hx hy rfl)
  have lower := (stepMergedBitsAt_ge_minMergeBit_of_not_injOn W overwrite m (k+1) o lost).2.2
  have upper := stepMergedBits_le_logb_card W overwrite m (k+1)
  have h : (2:ℝ)/(2-1) = 2 := by norm_num
  refine le_antisymm (by simpa using upper)
    (le_trans ?_ (stepMergedBitsAt_le_stepMergedBits W overwrite m (k+1) ho))
  simpa [h] using lower

theorem contrast (m : Bool) (k : ℕ) :
    updateCutTime whole.toForwardWhole overwrite m (k+1) = k ∧
    updateCutTime whole.toForwardWhole parity m (k+1) = 0 := by
  refine ⟨?_,xorCut_updateCutTime_eq_zero _ available _ _⟩
  have first : stepMergedBits whole.toForwardWhole overwrite m 0 = 0 := by
    rw [stepMergedBits_eq_zero_iff]
    intro o _ x hx y hy _
    obtain ⟨_,e,_⟩ := (mem_compatibleMem _ _ _ _ _ _).mp hx
    obtain ⟨_,f,_⟩ := (mem_compatibleMem _ _ _ _ _ _).mp hy
    simp only [recordAtF,foldHistory] at e f
    exact e.symm.trans f
  induction k with
  | zero => rw [updateCutTime_succ,first,updateCutTime_zero]; norm_num
  | succ k ih =>
    rw [updateCutTime_succ,merge,ih]
    simp

theorem same_history (m : Bool) :
    Tendsto (cutTime whole overwrite) atTop atTop ∧
    Tendsto (cutTime whole parity) atTop atTop ∧
    ∀ k : ℕ, updateCutTime whole.toForwardWhole overwrite m (k+1) = k ∧
      updateCutTime whole.toForwardWhole parity m (k+1) = 0 :=
  ⟨cutTime_tendsto_atTop _ _ (rich _),cutTime_tendsto_atTop _ _ (rich _),contrast m⟩

end
end Unification.RegistrationSpine.CommitUpdate
#print axioms Unification.RegistrationSpine.CommitUpdate.ambiguity
#print axioms Unification.RegistrationSpine.CommitUpdate.last
#print axioms Unification.RegistrationSpine.CommitUpdate.compatible
#print axioms Unification.RegistrationSpine.CommitUpdate.merge
#print axioms Unification.RegistrationSpine.CommitUpdate.contrast
#print axioms Unification.RegistrationSpine.CommitUpdate.same_history
