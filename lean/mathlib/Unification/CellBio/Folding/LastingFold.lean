import Unification.Landauer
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

* `fewest`: **one further fold for each further place is the fewest that will do.** To
  hold a fold with values `K` in `n` places besides the first, the further folds must have
  at least `|K| ^ n` values between them.
* `lasting_heat`: so writing and clearing them once exports at least
  `n k_B T log |K|`: `k_B T log 2` for each further place, for a yes-or-no fold.

So a fold that lasts needs the whole to be folded further already, and pays for it place
by place.

**Taken, not derived.** The heat law (`Unification.Landauer`), and that the further folds
start with every value equally likely (`WholeFold.whole_mass`), are written, and are
cleared to be used again. If they are never cleared, `lasting_heat` charges nothing.
How many places a real protein has, and how far a real turn reaches, are not here.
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

/-- **The fewest.** `further` is everything else the whole is folded in, and `p i` for
`i : Option (Fin n)` are independent places. If they all read the same fold whenever the
further folds are fixed, the further folds have at least `|K| ^ n` values. -/
theorem fewest [Fintype K] {n : ℕ} {L : Type*} [AddCommGroup L] [Fintype L]
    {V : Option (Fin n) → Type*} [∀ i, AddCommGroup (V i)] {p : ∀ i, W →+ V i}
    (hind : ∀ v : ∀ i, V i, ∃ w, ∀ i, p i w = v i)
    {g : ∀ i, V i →+ K} (hg : ∀ i, Function.Surjective (g i)) (further : W →+ L)
    (hsame : ∀ w, further w = 0 → ∀ i, g i (p i w) = g none (p none w)) :
    Fintype.card K ^ n ≤ Fintype.card L := by
  classical
  have key : ∀ k : Fin n → K, ∃ w, ∀ i, g (some i) (p (some i) w) - g none (p none w) = k i := by
    intro k
    choose v hv using fun i : Fin n => hg (some i) (k i)
    obtain ⟨w, hw⟩ := hind fun i => match i with
      | none => 0
      | some i => v i
    exact ⟨w, fun i => by rw [hw (some i), hw none]; simp [hv]⟩
  choose w hw using key
  have hinj : Function.Injective fun k => further (w k) := by
    intro k k' h
    have h0 : further (w k - w k') = 0 := by rw [map_sub, sub_eq_zero]; exact h
    funext i
    have := hsame _ h0 (some i)
    simp only [map_sub] at this
    rw [← hw k i, ← hw k' i, sub_eq_sub_iff_sub_eq_sub]
    exact this
  simpa using Fintype.card_le_of_injective _ hinj

open Unification.Landauer in
/-- Writing and clearing a register whose values start equally likely. -/
theorem clearing_heat {L : Type*} [Fintype L] [Nonempty L] [DecidableEq L] {bath : ThermalBath}
    (cycle : RegistrationCycle bath (ProbDist.uniform (Ω := L))) :
    bath.kT * Real.log (Fintype.card L) ≤ cycle.totalHeat := by
  have h := cycle.totalHeat_ge
  rwa [shannonEntropy_uniform] at h

open Unification.Landauer in
/-- **What a lasting fold costs.** Each time the further folds are written and cleared,
at least `k_B T log |K|` leaves for every place beyond the first. -/
theorem lasting_heat [Fintype K] {n : ℕ} {L : Type*} [AddCommGroup L] [Fintype L]
    [DecidableEq L] {V : Option (Fin n) → Type*} [∀ i, AddCommGroup (V i)]
    {p : ∀ i, W →+ V i} (hind : ∀ v : ∀ i, V i, ∃ w, ∀ i, p i w = v i)
    {g : ∀ i, V i →+ K} (hg : ∀ i, Function.Surjective (g i)) (further : W →+ L)
    (hsame : ∀ w, further w = 0 → ∀ i, g i (p i w) = g none (p none w))
    {bath : ThermalBath} (cycle : RegistrationCycle bath (ProbDist.uniform (Ω := L))) :
    n * (bath.kT * Real.log (Fintype.card K)) ≤ cycle.totalHeat := by
  have h := clearing_heat cycle
  have hc : ((Fintype.card K : ℝ)) ^ n ≤ Fintype.card L := by
    exact_mod_cast fewest hind hg further hsame
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hl := Real.log_le_log (pow_pos hK n) hc
  rw [Real.log_pow] at hl
  calc n * (bath.kT * Real.log (Fintype.card K))
      = bath.kT * (n * Real.log (Fintype.card K)) := by ring
    _ ≤ bath.kT * Real.log (Fintype.card L) :=
        mul_le_mul_of_nonneg_left hl bath.kT_pos.le
    _ ≤ _ := h

#print axioms fewest
#print axioms lasting_heat
#print axioms lasts_of_infinite
#print axioms one_place_turn
#print axioms undone
#print axioms every_place

end Unification.CellBio.Folding.LastingFold
