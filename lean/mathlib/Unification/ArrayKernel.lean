import Unification.ArrayCompete

/-!
# Blank surviving words

The cells after a burst are parities of the first arrivals, so two bursts
collide exactly when their difference is a change the surviving arrays cannot see.
-/

namespace Unification.ArrayKernel

open Unification.ArrayCompete ArrayCouple ArrayPersist Function Equiv.Perm

variable {M : ℕ}

noncomputable section

/-- The parity of a pointwise exclusive-or of two bursts is the exclusive-or of their parities. -/
theorem parity_xor (a b : Fin M → Bool) (l : List (Fin M)) :
    parity (fun k => a k ^^ b k) l = (parity a l ^^ parity b l) := by
  have cons_eq (c : Fin M → Bool) (head : Fin M) (tail : List (Fin M)) :
      parity c (head :: tail) = (c head ^^ parity c tail) := by
    unfold parity
    simp only [List.foldr_cons]
  induction l with
  | nil => simp [parity]
  | cons k t ih =>
    rw [cons_eq (fun j => a j ^^ b j) k t, cons_eq a k t, cons_eq b k t, ih]
    exact (show ∀ w x y z : Bool,
      ((w ^^ x) ^^ (y ^^ z)) = ((w ^^ y) ^^ (x ^^ z)) by decide)
      (a k) (b k) (parity a t) (parity b t)

/-- The word of a pointwise exclusive-or of two bursts is the cellwise exclusive-or of their words. -/
theorem word_add (d : Equiv.Perm (Fin M)) (s : ℕ) (a b : Fin M → Bool) (j : Fin M) :
    word d s (fun k => a k ^^ b k) j =
      ((word d s a j).1 ^^ (word d s b j).1,
        (word d s a j).2 ^^ (word d s b j).2) := by
  obtain ⟨l, r, _, e⟩ := word_parities d s j
  rw [e (fun k => a k ^^ b k), e a, e b]
  exact Prod.ext (parity_xor a b l) (parity_xor a b r)

/-- A change leaves every surviving word blank when every array other than `i` reads `(false, false)`. -/
def Unseen (d : Equiv.Perm (Fin M)) (i : Fin M) (s : ℕ) (v : Fin M → Bool) : Prop :=
  ∀ j, j ≠ i → word d s v j = (false, false)

/-- Two bursts collide exactly when their pointwise exclusive-or leaves every surviving word blank. -/
theorem collision_unseen (σ : Fin M → Fin M) (i : Fin M) (s : ℕ) (a b : Fin M → Bool) :
    Collision (coupling σ) i s a b ↔
      Unseen (coupling σ) i s (fun k => a k ^^ b k) := by
  have cell : ∀ x y z : Bool × Bool,
      z = (x.1 ^^ y.1, x.2 ^^ y.2) → (x = y ↔ z = (false, false)) := by
    decide
  constructor
  · intro h j hj
    exact (cell (word (coupling σ) s a j) (word (coupling σ) s b j)
      (word (coupling σ) s (fun k => a k ^^ b k) j)
      (word_add (coupling σ) s a b j)).mp
      ((collision_iff (coupling σ) i s a b).mp h j hj)
  · intro h
    refine (collision_iff (coupling σ) i s a b).mpr fun j hj =>
      (cell (word (coupling σ) s a j) (word (coupling σ) s b j)
        (word (coupling σ) s (fun k => a k ^^ b k) j)
        (word_add (coupling σ) s a b j)).mpr (h j hj)

/-- The reset array's own first arrival is recovered exactly when every blank-surviving change is false there. -/
theorem own_survives_iff (σ : Fin M → Fin M) (i : Fin M) (s : ℕ) :
    OwnSurvives σ i s ↔ ∀ v, Unseen (coupling σ) i s v → v i = false := by
  constructor
  · intro h v hv
    have same : (fun k => false ^^ v k) = v :=
      funext fun k => (show ∀ x : Bool, (false ^^ x) = x by decide) (v k)
    have hv' : Unseen (coupling σ) i s (fun k => false ^^ v k) := by
      intro j hj
      rw [same]
      exact hv j hj
    exact (h (fun _ => false) v
      ((collision_unseen σ i s (fun _ => false) v).mpr hv')).symm
  · intro h a b hab
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) (a i) (b i)
      (h (fun k => a k ^^ b k) ((collision_unseen σ i s a b).mp hab))

/-- Every first arrival is recovered exactly when the only blank-surviving change is the all-false burst. -/
theorem all_survive_iff (σ : Fin M → Fin M) (i : Fin M) (s : ℕ) :
    AllSurvive σ i s ↔ ∀ v, Unseen (coupling σ) i s v → v = fun _ => false := by
  constructor
  · intro h v hv
    have same : (fun k => false ^^ v k) = v :=
      funext fun k => (show ∀ x : Bool, (false ^^ x) = x by decide) (v k)
    have hv' : Unseen (coupling σ) i s (fun k => false ^^ v k) := by
      intro j hj
      rw [same]
      exact hv j hj
    exact (h (fun _ => false) v
      ((collision_unseen σ i s (fun _ => false) v).mpr hv')).symm
  · intro h a b hab
    have hz := h (fun k => a k ^^ b k) ((collision_unseen σ i s a b).mp hab)
    funext k
    exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) (a k) (b k)
      (congrFun hz k)

/-- Recovery of the reset bit holds for every burst exactly when it holds for one reference burst. -/
theorem own_survives_all_or_none (σ : Fin M → Fin M) (i : Fin M) (s : ℕ) :
    OwnSurvives σ i s ↔
      ∃ a, ∀ b, Collision (coupling σ) i s a b → b i = a i := by
  constructor
  · intro h
    exact ⟨fun _ => false, fun b hb => (h (fun _ => false) b hb).symm⟩
  · rintro ⟨a, ha⟩
    refine (own_survives_iff σ i s).mpr ?_
    intro v hv
    have same : (fun k => a k ^^ (a k ^^ v k)) = v :=
      funext fun k =>
        (show ∀ x y : Bool, (x ^^ (x ^^ y)) = y by decide) (a k) (v k)
    have hv' : Unseen (coupling σ) i s (fun k => a k ^^ (a k ^^ v k)) := by
      intro j hj
      rw [same]
      exact hv j hj
    exact (show ∀ x y : Bool, (x ^^ y) = x → y = false by decide) (a i) (v i)
      (ha (fun k => a k ^^ v k)
        ((collision_unseen σ i s a (fun k => a k ^^ v k)).mpr hv'))

end

end Unification.ArrayKernel
