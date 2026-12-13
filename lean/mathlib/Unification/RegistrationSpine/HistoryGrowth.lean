import Unification.TimeFromReversibleWhole

/-!
# Strict growth of the finite history count

If one more observation never splits a prefix, each prefix determines
the shifted prefix. Iteration would bound the number of histories forever.
-/
namespace Unification.RegistrationSpine.HistoryGrowth
open TimeFromReversibleWhole Set
noncomputable section

variable {X O M : Type*} [Fintype M] (W : ReversibleWhole X) (C : FiniteCut X O M)

theorem factor_bound {A B : Type*} (f : X → A) (g : X → B)
    (finite : (range f).Finite) (determines : ∀ x y, f x = f y → g x = g y) :
    (range g).ncard ≤ (range f).ncard := by
  classical
  by_cases h : Nonempty X
  · let _ := h
    let r := Function.invFun g
    have right : ∀ b ∈ range g, g (r b) = b := fun _ hb => Function.invFun_eq hb
    refine Set.ncard_le_ncard_of_injOn (f ∘ r) (fun a _ => ⟨r a,rfl⟩) ?_ finite
    intro a ha b hb eq
    exact (right a ha).symm.trans ((determines _ _ eq).trans (right b hb))
  · have e : range g = ∅ := by rw [Set.eq_empty_iff_forall_notMem]; rintro _ ⟨x,_⟩; exact h ⟨x⟩
    simp [e]

theorem grows (rich : RichHistory W C) (n : ℕ) :
    histCount W C n < histCount W C (n+1) := by
  by_contra! le
  have proj : prefixHistory '' realizedHistories W C (n+1) = realizedHistories W C n := by
    ext a
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
  have inj : InjOn prefixHistory (realizedHistories W C (n+1)) := by
    apply Set.injOn_of_ncard_image_eq _ (rich.1 _)
    exact le_antisymm (Set.ncard_image_le (rich.1 _)) (by rw [proj]; exact le)
  have extend (x y : X) (e : history W C n x = history W C n y) :
      history W C (n+1) x = history W C (n+1) y :=
    inj ⟨x,rfl⟩ ⟨y,rfl⟩ e
  have all (k : ℕ) (x y : X) (e : history W C n x = history W C n y) :
      C.obs (W.T^[k] x) = C.obs (W.T^[k] y) := by
    induction k generalizing x y with
    | zero => exact congrFun (extend x y e) 0
    | succ k ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      apply ih
      funext i
      simpa only [history, Fin.val_succ, Function.iterate_succ_apply] using
        congrFun (extend x y e) i.succ
  obtain ⟨t,ht⟩ := rich.2 (histCount W C n)
  exact ht.not_ge (factor_bound (history W C n) (history W C t) (rich.1 n)
    (fun x y e => funext fun i => all i.val x y e))

theorem lower (rich : RichHistory W C) (n : ℕ) : n < histCount W C n := by
  induction n with
  | zero =>
    obtain ⟨t,ht⟩ := rich.2 0
    obtain ⟨_,x,_⟩ := (Set.ncard_pos (rich.1 t)).mp ht
    exact Set.ncard_pos (rich.1 0) |>.mpr ⟨_,x,rfl⟩
  | succ n ih => exact Nat.succ_lt_succ_iff.mpr ih |>.trans_le (grows W C rich n)

end
end Unification.RegistrationSpine.HistoryGrowth
#print axioms Unification.RegistrationSpine.HistoryGrowth.factor_bound
#print axioms Unification.RegistrationSpine.HistoryGrowth.grows
#print axioms Unification.RegistrationSpine.HistoryGrowth.lower
