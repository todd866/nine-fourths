import Mathlib

/-!
# The thesis: the joins between records are bigger than the records

"The measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
no physics unification can take place in low-dimensional space because the joins between things are high-dimensional."
(Ian Todd, 22 December 2026.)

One system `W` produces two records, `f : W → A` and `g : W → B`. Their **join** is the set of pairs of readings that occur
together. It is the smallest system that produces both (`join_le`).

* `translates_iff_join_card`: `g` can be read off from `f` exactly when the join is no bigger than the record `f`. So when one
  record does not translate into another, what joins them is bigger than the record, and no map between the records replaces it.
* `join_card_of_independent`: when every pair of readings occurs, sizes multiply, so dimensions add. Two records with
  `N ^ 3` readings each need a system with at least `N ^ 6` states (`two_records_need_six`).

This is counting, for a system with finitely many states. `Hangs/WholeJoin` proves it for the infinite whole of prime modes, where
that every pair of readings occurs is a theorem. That the records of physics are of this kind is the claim, and not something
proved here.
-/

namespace DimensionalUnification.Thesis

open Finset

variable {W A B : Type*} [Fintype W] [DecidableEq A] [DecidableEq B]

/-- The pairs of readings that occur together. -/
def join (f : W → A) (g : W → B) : Finset (A × B) := univ.image fun w => (f w, g w)

/-- Any system that produces both records has at least as many states as the join. -/
theorem join_le {S : Type*} [Fintype S] (f : W → A) (g : W → B) (f' : S → A) (g' : S → B)
    (h : ∀ w, ∃ s, f' s = f w ∧ g' s = g w) : (join f g).card ≤ Fintype.card S := by
  refine (card_le_card (t := univ.image fun s => (f' s, g' s)) fun p hp => ?_).trans card_image_le
  obtain ⟨w, -, rfl⟩ := mem_image.1 hp
  obtain ⟨s, h1, h2⟩ := h w
  exact mem_image.2 ⟨s, mem_univ _, by rw [h1, h2]⟩

/-- **One record translates into another exactly when their join is no bigger than the record.** -/
theorem translates_iff_join_card [Nonempty B] (f : W → A) (g : W → B) :
    (∃ τ : A → B, ∀ w, τ (f w) = g w) ↔ (join f g).card ≤ (univ.image f).card := by
  have hfst : (join f g).image Prod.fst = univ.image f := by
    simp only [join, image_image]; rfl
  constructor
  · rintro ⟨τ, h⟩
    refine (card_le_card (t := (univ.image f).image fun a => (a, τ a)) fun p hp => ?_).trans card_image_le
    obtain ⟨w, -, rfl⟩ := mem_image.1 hp
    exact mem_image.2 ⟨f w, mem_image_of_mem _ (mem_univ _), by rw [h]⟩
  · intro h
    have inj : Set.InjOn Prod.fst (join f g : Set (A × B)) :=
      card_image_iff.1 (le_antisymm card_image_le (by rw [hfst]; exact h))
    classical
    refine ⟨fun a => if ha : ∃ w, f w = a then g ha.choose else Classical.arbitrary B, fun w => ?_⟩
    have ha : ∃ w', f w' = f w := ⟨w, rfl⟩
    have mem : ∀ w, (f w, g w) ∈ (join f g : Set (A × B)) := fun w => mem_coe.2 (mem_image_of_mem _ (mem_univ w))
    refine (dite_eq_left ha).trans ?_
    exact congrArg Prod.snd (inj (mem ha.choose) (mem w) ha.choose_spec)

/-- When every pair of readings occurs, the size of the join is the product of the sizes of the records. -/
theorem join_card_of_independent [Fintype A] [Fintype B] (f : W → A) (g : W → B) (h : ∀ a b, ∃ w, f w = a ∧ g w = b) :
    (join f g).card = Fintype.card A * Fintype.card B := by
  rw [← Fintype.card_prod, ← card_univ]
  congr 1
  refine eq_univ_of_forall fun ⟨a, b⟩ => ?_
  obtain ⟨w, rfl, rfl⟩ := h a b
  exact mem_image_of_mem _ (mem_univ w)

/-- **Dimensions add.** Two independent three-dimensional records, with `N` readings a side, need a system with at least
`N ^ 6` states behind them. -/
theorem two_records_need_six {N : ℕ} (f g : W → Fin 3 → Fin N) (h : ∀ a b, ∃ w, f w = a ∧ g w = b) :
    N ^ 6 ≤ Fintype.card W := by
  have e := join_card_of_independent f g h
  have l := join_le f g f g fun w => ⟨w, rfl, rfl⟩
  rw [e] at l
  simpa [← pow_add] using l

end DimensionalUnification.Thesis

#print axioms DimensionalUnification.Thesis.translates_iff_join_card
#print axioms DimensionalUnification.Thesis.two_records_need_six
