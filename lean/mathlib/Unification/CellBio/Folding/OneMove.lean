import Unification.CellBio.Folding.Best

/-!
# The best fold is one move away

One whole `W`, and folds `f i` of it, infinitely many if you like, each with a wanted
value `c i`. The folds are of the whole. They are made in the reversible part, upstream of
time (premise 39, docs/ONTOLOGY.md), so passing through patterns takes no time and
nothing here counts how many are passed. What counts is what is written.

* `one_move`: **from any state, a pattern that can be had is one motion of the whole
  away**, all its folds together, and the motion leaves alone every fold already as
  wanted. `ManyFolds.reachable_iff` says which patterns can be had.
* `GivesUp`, `exists_conflict`: if the wanted folds break a relation, the best state gives
  up some of them. That number is the **conflict** `d`.
* `reopen`: **a best state is then also one motion away, and it reopens at most `d` of the
  folds already as wanted.**
* `one_not_enough`: opening one fold at a time can gain nothing where one motion that
  opens two gets there. So **a trap belongs to going fold by fold. The whole has none.**
* `too_early`: a fold written before the rest have lined up can cost others for good. That
  is what writing at the edge avoids (`Best.edge_best`).

**Reading.** Counting the patterns of a chain and asking how it can try them all in time
(Levinthal's puzzle) treats the folds as three-dimensional and made one after another.
They are not. The whole moves once and one record is written, at the size
`ManyFolds.outcomes` gives. What a clock outside reads meanwhile is that clock's own
count.

**Taken, not derived.** That the whole makes this motion: `one_move` shows that it exists,
and that a high-dimensional attractor is where it is found is premise 27.
-/

namespace Unification.CellBio.Folding.OneMove

open Best

variable {ι W K : Type*} [AddCommGroup W] [AddCommGroup K]

/-- **One move.** Any pattern that can be had is reached from any state by one motion that
leaves alone every fold already as wanted. -/
theorem one_move {f : ι → W →+ K} {c : ι → K} (h : ∃ v, ∀ i, f i v = c i) (w : W) :
    ∃ u, (∀ i, f i (w + u) = c i) ∧ ∀ i, f i w = c i → f i u = 0 := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v - w, fun i => by simp [hv], fun i hi => by simp [hv, hi]⟩

variable [Fintype ι] [DecidableEq K]

/-- The best state of the whole gives up exactly `d` of the wanted folds. -/
def GivesUp (f : ι → W →+ K) (c : ι → K) (d : ℕ) : Prop :=
  (∃ v, aligned f c v + d = Fintype.card ι) ∧ ∀ v, aligned f c v + d ≤ Fintype.card ι

theorem aligned_add_off (f : ι → W →+ K) (c : ι → K) (v : W) :
    aligned f c v + (Finset.univ.filter fun i => f i v ≠ c i).card = Fintype.card ι :=
  Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => f i v = c i

/-- **Every pattern of wanted folds has a conflict**, a single number. -/
theorem exists_conflict (f : ι → W →+ K) (c : ι → K) : ∃ d, GivesUp f c d := by
  classical
  have hne : ∃ n, ∃ v, (Finset.univ.filter fun i => f i v ≠ c i).card = n := ⟨_, 0, rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hne
  refine ⟨Nat.find hne, ⟨v, by rw [← hv, aligned_add_off]⟩, fun u => ?_⟩
  have := Nat.find_min' hne ⟨u, rfl⟩
  have := aligned_add_off f c u
  omega

/-- **With conflict `d`, one motion reaches a best state and reopens at most `d`** of the
folds already as wanted. -/
theorem reopen {f : ι → W →+ K} {c : ι → K} {d : ℕ} (hd : GivesUp f c d) (w : W) :
    ∃ u, (∀ x, aligned f c x ≤ aligned f c (w + u)) ∧
      (Finset.univ.filter fun i => f i w = c i ∧ f i u ≠ 0).card ≤ d := by
  obtain ⟨⟨v, hv⟩, hmax⟩ := hd
  refine ⟨v - w, fun x => by have := hmax x; rw [add_sub_cancel]; omega, ?_⟩
  have h1 : (Finset.univ.filter fun i => f i w = c i ∧ f i (v - w) ≠ 0) ⊆
      Finset.univ.filter fun i => f i v ≠ c i := fun i hi => by
    obtain ⟨h, h'⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => h' (by rw [map_sub, e, h, sub_self])⟩
  have := Finset.card_le_card h1
  have := aligned_add_off f c v
  omega

/-- `n` folds that all read one mode. -/
def same (n : ℕ) : Fin n → ZMod 2 →+ ZMod 2 := fun _ => AddMonoidHom.id _

/-- **Fold by fold there is a trap.** Two folds are wanted 0 and three are wanted 1. The
conflict is 2. From the state 0 no motion that reopens at most one fold gains anything,
and one that reopens two does. -/
theorem one_not_enough : GivesUp (same 5) ![0, 0, 1, 1, 1] 2 ∧
    (∀ u, (Finset.univ.filter fun i => same 5 i 0 = (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) i ∧
      same 5 i u ≠ 0).card ≤ 1 →
        aligned (same 5) ![0, 0, 1, 1, 1] (0 + u) ≤ aligned (same 5) ![0, 0, 1, 1, 1] 0) ∧
    aligned (same 5) ![0, 0, 1, 1, 1] 0 < aligned (same 5) ![0, 0, 1, 1, 1] (0 + 1) :=
  ⟨⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩

/-- **Too early.** One fold is wanted 0 and two are wanted 1. Every state with the first as
wanted has only that one. Another state has two. -/
theorem too_early : (∀ w, same 3 0 w = 0 → aligned (same 3) ![0, 1, 1] w = 1) ∧
    aligned (same 3) ![0, 1, 1] 1 = 2 := by decide

#print axioms one_move
#print axioms exists_conflict
#print axioms reopen
#print axioms one_not_enough
#print axioms too_early

end Unification.CellBio.Folding.OneMove
