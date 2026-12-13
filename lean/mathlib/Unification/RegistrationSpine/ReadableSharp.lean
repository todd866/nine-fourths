import Unification.RegistrationSpine.ReadableMemory

/-!
# The universal block length cannot be reduced

A reversible integer shift has one marked site. Memory zero is blank,
and the other n states form a cycle recording age since the mark.
The updates are permutations. Readout is exact for n samples.
-/
namespace Unification.RegistrationSpine.ReadableSharp
open TimeFromReversibleWhole ReadableMemory Set
noncomputable section

def shift : ReversibleWhole ℤ := ⟨Equiv.addRight 1⟩

variable (n : ℕ)
def tick (a : Fin (n+2)) : Fin (n+2) :=
  if a = 0 then 0 else if h : a.val + 1 < n+2 then ⟨a.val+1,h⟩ else 1

def cut : FiniteCut ℤ Bool (Fin (n+2)) :=
  ⟨fun x => decide (x = 0), fun a b => if b then Equiv.swap 0 1 a else tick n a⟩

theorem at_step (k : ℕ) (x : ℤ) : shift.T^[k] x = x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    change x + k + 1 = _
    omega

theorem rich : RichHistory shift (cut n) := by
  refine ⟨finiteStepHistories_of_fintype _ _,fun N => ⟨N+1,?_⟩⟩
  let f (i : Fin (N+1)) := history shift (cut n) (N+1) (-(i.val : ℤ))
  have inj : Function.Injective f := by
    intro i j eq
    have e := congrFun eq i
    simp only [f, history,at_step,cut,neg_add_cancel] at e
    have h : -(j.val : ℤ) + i.val = 0 := of_decide_eq_true e.symm
    exact Fin.ext (by omega)
  have sub : range f ⊆ realizedHistories shift (cut n) (N+1) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  have b := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at b
  exact b

theorem injective (b : Bool) : Function.Injective (fun a => (cut n).u a b) := by
  cases b
  · intro a c eq
    change tick n a = tick n c at eq
    apply Fin.ext
    have e := congrArg Fin.val eq
    simp only [tick,Fin.ext_iff,Fin.val_zero] at e
    split_ifs at e <;> simp only [Fin.val_zero,Fin.val_one] at e <;> omega
  · exact (Equiv.swap 0 1).injective

theorem blank (k : ℕ) (x : ℤ) (hx : x+k ≤ 0) :
    recordAt shift (cut n) 0 k x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (cut n).u (recordAt shift (cut n) 0 k x) ((cut n).obs (shift.T^[k] x)) = 0
    rw [ih (by omega),at_step]
    simp [cut,show x + k ≠ 0 by omega,tick]

theorem bounded (k : ℕ) (x : ℤ) :
    (recordAt shift (cut n) 0 k x).val ≤ k := by
  induction k with
  | zero => exact le_refl 0
  | succ k ih =>
    change ((cut n).u (recordAt shift (cut n) 0 k x) ((cut n).obs (shift.T^[k] x))).val ≤ k+1
    rw [at_step]
    by_cases h : x + k = 0
    · rw [blank n k x h.le]
      simp [cut,h]
    rw [show (cut n).obs (x + k) = false from decide_eq_false h]
    change (tick n (recordAt shift (cut n) 0 k x)).val ≤ k+1
    generalize recordAt shift (cut n) 0 k x = a at *
    unfold tick
    split_ifs <;> simp only [Fin.val_zero,Fin.val_one] <;> omega

theorem decode (k : ℕ) (hk : k < n+1) (x : ℤ) :
    recordAt shift (cut n) 0 (k+1) x = 1 ↔ (cut n).obs (shift.T^[k] x) = true := by
  change (cut n).u (recordAt shift (cut n) 0 k x) ((cut n).obs (shift.T^[k] x)) = 1 ↔ _
  rw [at_step]
  by_cases h : x + k = 0
  · rw [blank n k x h.le]
    simp [cut,h]
  have b := bounded n k x
  rw [show (cut n).obs (x + k) = false from decide_eq_false h]
  change tick n (recordAt shift (cut n) 0 k x) = 1 ↔ false = true
  generalize recordAt shift (cut n) 0 k x = a at *
  simp only [tick,Fin.ext_iff,Fin.val_zero,Bool.false_eq_true,iff_false]
  split_ifs <;> simp only [Fin.val_zero,Fin.val_one] <;> omega

theorem sharp :
    RichHistory shift (cut n) ∧
    (∀ b, Function.Injective (fun a => (cut n).u a b)) ∧
    (∀ k < n+1, Readable shift (cut n) 0 k) ∧ ¬ Readable shift (cut n) 0 (n+1) := by
  have r : ∀ k < n+1, Readable shift (cut n) 0 k := by
    intro k hk x y e
    exact Bool.eq_iff_iff.mpr (by rw [← decode n k hk x,← decode n k hk y,e])
  refine ⟨rich n,injective n,r,fun last => ?_⟩
  obtain ⟨k,_,_,b,_,bad⟩ := block shift (cut n) 0 (rich n) 0 (by
    intro k _ a
    rw [Fintype.card_fin] at a
    by_cases h : k = n+1
    · exact h.symm ▸ last
    exact r k (by omega))
  exact bad (injective n b).injOn

end
end Unification.RegistrationSpine.ReadableSharp
#print axioms Unification.RegistrationSpine.ReadableSharp.at_step
#print axioms Unification.RegistrationSpine.ReadableSharp.rich
#print axioms Unification.RegistrationSpine.ReadableSharp.injective
#print axioms Unification.RegistrationSpine.ReadableSharp.blank
#print axioms Unification.RegistrationSpine.ReadableSharp.bounded
#print axioms Unification.RegistrationSpine.ReadableSharp.decode
#print axioms Unification.RegistrationSpine.ReadableSharp.sharp
