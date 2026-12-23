import Unification.CellBio.Folding.WholeFold

/-!
# What it takes to lose a pattern

There is one whole `W`, and turns of it are reversible, so it never loses a pattern
(`whole_keeps`). A pattern can only be lost **to a part of it**. Here `self : W →+ S` is
the part of the whole that is some creature: its three-dimensional part, and as much
else as moves with it. The pattern is `fold : W →+ K`. Kept is `Carried self fold`, lost
is `Upstream self fold` (`WholeFold`).

* `kept_or_lost`: after any turn, a yes-or-no pattern is wholly kept or wholly lost.
* `closed_keeps`: if the part turns only within itself, it keeps the pattern.
* `loss_needs_entry`: a part with finitely many states loses a pattern only if something
  from the rest of the whole comes into it.
* `leaks`: a part with infinitely many modes can lose a pattern with nothing coming in.
* `stays_lost`: once lost, no turn within the part brings the pattern back.
* `comes_back`: a turn of the whole does.

**Not here.** How likely or how fast any of this is, and which part of the whole a real
cell or brain is. Only exact patterns and exact turns are treated.
-/

namespace Unification.CellBio.Folding.Lost

open WholeFold

variable {W S K : Type*} [AddCommGroup W] [AddCommGroup S] [AddCommGroup K]

/-- The whole never loses a pattern: after any turn it can still be read off the whole. -/
theorem whole_keeps (T : W ≃+ W) (fold : W →+ K) :
    Carried T.toAddMonoidHom fold :=
  ⟨fold.comp T.symm.toAddMonoidHom, fun w => by simp⟩

/-- **Kept or lost, nothing between**, after any turn. -/
theorem kept_or_lost [IsSimpleAddGroup K] {self : W →+ S} (hs : Function.Surjective self)
    (fold : W →+ K) (T : W ≃+ W) :
    Upstream (self.comp T.toAddMonoidHom) fold ∨ Carried (self.comp T.toAddMonoidHom) fold :=
  all_or_nothing (flat := self.comp T.toAddMonoidHom)
    (show Function.Surjective (self ∘ T) from hs.comp T.surjective) fold

/-- **A part that turns only within itself keeps its pattern.** -/
theorem closed_keeps {self : W →+ S} {fold : W →+ K} (h : Carried self fold)
    {T : W ≃+ W} (τ : S ≃+ S) (hT : ∀ w, self (T w) = τ (self w)) :
    Carried (self.comp T.toAddMonoidHom) fold := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.comp τ.symm.toAddMonoidHom, fun w => by simp [hT, hg]⟩

/-- **A finite part loses its pattern only when something comes in**: some state of the
whole that showed nothing in the part shows something there after the turn. -/
theorem loss_needs_entry [Finite S] {self : W →+ S} (hs : Function.Surjective self)
    {fold : W →+ K} (h : Carried self fold) {T : W ≃+ W}
    (hlost : ¬ Carried (self.comp T.toAddMonoidHom) fold) :
    ∃ u, self u = 0 ∧ self (T u) ≠ 0 := by
  by_contra hno
  push Not at hno
  let q : W →+ S := self.comp T.toAddMonoidHom
  have hq : Function.Surjective q := hs.comp T.surjective
  let h' : S →+ S := self.liftOfSurjective hs ⟨q, fun u hu => hno u hu⟩
  have hh : ∀ w, h' (self w) = q w := fun w =>
    AddMonoidHom.liftOfRightInverse_comp_apply self _ (Function.rightInverse_surjInv hs) _ w
  have hsurj : Function.Surjective h' := fun x => by
    obtain ⟨w, rfl⟩ := hq x
    exact ⟨self w, hh w⟩
  have hbij : Function.Bijective h' := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  exact hlost (closed_keeps h (AddEquiv.ofBijective h' hbij) fun w => (hh w).symm)

/-- **Once lost, no turn within the part brings it back.** -/
theorem stays_lost {self : W →+ S} {fold : W →+ K} (h : Upstream self fold)
    {T : W ≃+ W} (τ : S ≃+ S) (hT : ∀ w, self (T w) = τ (self w)) :
    Upstream (self.comp T.toAddMonoidHom) fold := by
  intro v
  obtain ⟨w, hw, hv⟩ := h (τ.symm v)
  exact ⟨w, hw, by simp [hT, hv]⟩

/-- **A turn of the whole can bring it back.** -/
theorem comes_back {self : W →+ S} {fold : W →+ K} (h : Carried self fold) (T : W ≃+ W) :
    Carried ((self.comp T.toAddMonoidHom).comp T.symm.toAddMonoidHom) fold := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun w => by simp [hg]⟩

/-- The whole with modes numbered by the integers, turned by one place. -/
def shift (K : Type*) [AddCommGroup K] : (ℤ → K) ≃+ (ℤ → K) where
  toFun w n := w (n + 1)
  invFun w n := w (n - 1)
  left_inv w := by funext n; simp
  right_inv w := by funext n; simp
  map_add' _ _ := rfl

/-- The part made of the modes `0, 1, 2, …`. -/
def half (K : Type*) [AddCommGroup K] : (ℤ → K) →+ (ℕ → K) where
  toFun w n := w n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **An infinite part can leak.** The turn brings nothing into the part, and the
pattern in its first mode, which it carried, is lost to it. -/
theorem leaks (K : Type*) [AddCommGroup K] :
    Carried (half K) (Pi.evalAddMonoidHom (fun _ : ℤ => K) 0) ∧
    (∀ u, half K u = 0 → half K (shift K u) = 0) ∧
    Upstream ((half K).comp (shift K).toAddMonoidHom)
      (Pi.evalAddMonoidHom (fun _ : ℤ => K) 0) := by
  refine ⟨⟨Pi.evalAddMonoidHom (fun _ : ℕ => K) 0, fun _ => rfl⟩, fun u hu => ?_, fun v => ?_⟩
  · funext n
    have := congrFun hu (n + 1)
    simpa [half, shift] using this
  · refine ⟨fun m => if 0 < m then v (m - 1).toNat else 0, by simp, ?_⟩
    funext n
    have : (0 : ℤ) < n + 1 := by omega
    simp [half, shift, this]

#print axioms kept_or_lost
#print axioms loss_needs_entry
#print axioms stays_lost
#print axioms leaks

end Unification.CellBio.Folding.Lost
