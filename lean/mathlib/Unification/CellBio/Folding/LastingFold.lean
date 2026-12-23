import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# What makes a fold last

`WholeFold` puts a fold in the three-dimensional part of the whole by a reversible turn,
and a turn can be undone. Here the three-dimensional part has places `p i : W →+ V i`.
There is still one whole `W`; a place is a part of its three-dimensional part.
Premise 4 (docs/ONTOLOGY.md): the first fold is not durable until the second.

* `lasts`: if a fold is in many places, a turn that leaves one of them alone leaves the
  fold readable there. `lasts_of_infinite`: in infinitely many places, no turn that
  reaches only finitely many of them removes it.
* `undone`: in one place, a turn at that place removes it.
* `one_place`: **a fold of an otherwise free whole is in at most one of any two
  independent places.** No turn changes this (`one_place_turn`).
* `every_place`: once the whole is folded further, at `c i` in each place `i`, one turn
  puts the first fold in all of them, infinitely many included, and it stays where it was.

So a fold that lasts needs the whole to be folded further already. One further fold for
each further place is enough; that fewer would not do is not proved here.

**Not here.** Heat: each of those further folds is a settled value, which
`FoldHeat.cycle_heat_ge_price` charges for when it is cleared and used again. How many
places a real protein has, and how far a real turn reaches, are not derived.
-/

namespace Unification.CellBio.Folding.LastingFold

variable {ι W K : Type*} [AddCommGroup W] [AddCommGroup K]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)]

/-- **A fold in many places outlasts any turn that misses one of them.** `s` is the set
of states the whole can be in. -/
theorem lasts {s : Set W} {p : ∀ i, W → V i} {fold : W → K} {g : ∀ i, V i → K}
    (hg : ∀ i, ∀ w ∈ s, g i (p i w) = fold w) (T : W ≃ W) {i : ι}
    (hT : ∀ w, p i (T w) = p i w) : ∀ w ∈ s, g i (p i (T w)) = fold w :=
  fun w hw => by rw [hT, hg i w hw]

/-- In infinitely many places, a turn of finite reach always leaves it somewhere. -/
theorem lasts_of_infinite [Infinite ι] {s : Set W} {p : ∀ i, W → V i} {fold : W → K}
    {g : ∀ i, V i → K} (hg : ∀ i, ∀ w ∈ s, g i (p i w) = fold w) (T : W ≃ W)
    {reach : Set ι} (hr : reach.Finite) (hT : ∀ i ∉ reach, ∀ w, p i (T w) = p i w) :
    ∃ i, ∀ w ∈ s, g i (p i (T w)) = fold w := by
  obtain ⟨i, hi⟩ := hr.infinite_compl.nonempty
  exact ⟨i, lasts hg T (hT i hi)⟩

/-- **One place only.** In an otherwise free whole, a fold that is in two independent
places is no fold. -/
theorem one_place {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    {p₁ : W →+ V₁} {p₂ : W →+ V₂} (hind : ∀ v₁ v₂, ∃ w, p₁ w = v₁ ∧ p₂ w = v₂)
    {fold : W →+ K} {g₁ : V₁ → K} {g₂ : V₂ → K}
    (h₁ : ∀ w, g₁ (p₁ w) = fold w) (h₂ : ∀ w, g₂ (p₂ w) = fold w) : fold = 0 := by
  ext w
  obtain ⟨u, hu₁, hu₂⟩ := hind (p₁ w) 0
  rw [← h₁, ← hu₁, h₁, ← h₂, hu₂, ← map_zero p₂, h₂, map_zero]; rfl

/-- No turn of the whole puts it in both. -/
theorem one_place_turn {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    {p₁ : W →+ V₁} {p₂ : W →+ V₂} (hind : ∀ v₁ v₂, ∃ w, p₁ w = v₁ ∧ p₂ w = v₂)
    {fold : W →+ K} (hne : fold ≠ 0) (T : W ≃+ W) {g₁ : V₁ → K} {g₂ : V₂ → K} :
    ¬ ((∀ w, g₁ (p₁ (T w)) = fold w) ∧ ∀ w, g₂ (p₂ (T w)) = fold w) := by
  rintro ⟨h₁, h₂⟩
  refine hne (one_place (p₁ := p₁.comp T.toAddMonoidHom) (p₂ := p₂.comp T.toAddMonoidHom)
    (fun v₁ v₂ => ?_) h₁ h₂)
  obtain ⟨w, hw⟩ := hind v₁ v₂
  exact ⟨T.symm w, by simpa using hw⟩

/-- In one place, a turn at that place removes the fold: afterwards nothing read there
gives it. -/
theorem undone (hK : ∃ k : K, k ≠ 0) :
    ∃ T : K × K ≃+ K × K, ¬ ∃ g : K → K, ∀ w, g (T w).1 = w.1 := by
  refine ⟨AddEquiv.prodComm, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ := hK
  exact hk ((hg (k, 0)).symm.trans (hg (0, 0)))

/-- The turn that adds the fold to every place. -/
def spread (ι K : Type*) [AddCommGroup K] : (K × (ι → K)) ≃+ (K × (ι → K)) where
  toFun w := (w.1, fun i => w.2 i + w.1)
  invFun w := (w.1, fun i => w.2 i - w.1)
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' a b := by
    ext i
    · rfl
    · exact add_add_add_comm _ _ _ _

/-- **With one further fold at each place, the first fold is in all of them.** -/
theorem every_place (c : ι → K) :
    ∀ w ∈ {w : K × (ι → K) | w.2 = c}, ∀ i, (spread ι K w).2 i - c i = w.1 := by
  rintro w rfl i
  simp [spread]

#print axioms lasts_of_infinite
#print axioms one_place_turn
#print axioms undone
#print axioms every_place

end Unification.CellBio.Folding.LastingFold
