import Unification.CellBio.Folding.ManyFolds
import Mathlib.Algebra.BigOperators.Pi

/-!
# What picks the value of an open fold

`ManyFolds.decided_or_open`: given the folds in a list `l`, a further fold is decided or
completely open. That is relative to `l`. The whole may be folded in ways that are not in
`l`, because nothing has shown them. A fold can be open given what has been shown and
settled in the whole all the same. Premise 27 (docs/ONTOLOGY.md): what a hard fold syncs
to is never measured, but it changes how the fold comes out.

* `settled_unseen`: if a fold `b` is open given `l`, and settled once `u` is added, then
  `u` is open given `l` too. What picks the value does not show in `l`.
* `picks_back`: **and once `b` is made, `u` is settled.** The two are one relation of the
  whole, read from either end. Neither acts on the other.
* `needs_all`: let `b` be the sum of independent folds `u i`. **Given all but one of
  them, `b` is still completely open**; given all, it is settled (`settled_by_all`). So
  the more far-flung the pattern that settles a fold, the more of it can be known with
  the fold still looking like pure chance.

**Not here.** Whether every open fold of a real chain is settled somewhere in the whole:
some may be open in the whole itself. Nor how a chain comes to be in such a relation.
-/

namespace Unification.CellBio.Folding.Chosen

open ManyFolds

variable {ι W K : Type*} [AddCommGroup W] [AddCommGroup K]

/-- `b` is settled by the folds in `l`. -/
def Settled (f : ι → W →+ K) (l : List ι) (b : W →+ K) : Prop :=
  ∀ w, (∀ i ∈ l, f i w = 0) → b w = 0

/-- Settled means: the same value in every state that agrees on `l`. -/
theorem settled_iff {f : ι → W →+ K} {l : List ι} {b : W →+ K} :
    Settled f l b ↔ ∀ w w', (∀ i ∈ l, f i w = f i w') → b w = b w' := by
  constructor
  · intro h w w' hw
    have := h (w - w') fun i hi => by simp [hw i hi]
    rwa [map_sub, sub_eq_zero] at this
  · intro h w hw
    simpa using h w 0 fun i hi => by simp [hw i hi]

/-- **What picks the value does not show**: it is not settled by `l` either. -/
theorem settled_unseen {f : ι → W →+ K} {l : List ι} {b : W →+ K} {u : ι}
    (hopen : ¬ Settled f l b) (hset : Settled f (u :: l) b) : ¬ Settled f l (f u) := by
  intro hu
  refine hopen fun w hw => hset w fun i hi => ?_
  rcases List.mem_cons.1 hi with rfl | hi
  · exact hu w hw
  · exact hw i hi

/-- **Read from either end.** If `u` settles the open fold `b`, then `b` settles `u`. -/
theorem picks_back [IsSimpleAddGroup K] {f : ι → W →+ K} {l : List ι} {b u : ι}
    (hopen : ¬ Settled f l (f b)) (hset : Settled f (u :: l) (f b)) :
    Settled f (b :: l) (f u) := by
  rcases (inferInstance : ((left f (b :: l)).map (f u)).Normal).eq_bot_or_eq_top with h | h
  · intro w hw
    have : f u w ∈ (left f (b :: l)).map (f u) := ⟨w, mem_left.2 hw, rfl⟩
    rwa [h, AddSubgroup.mem_bot] at this
  · refine absurd (fun w hw => ?_) hopen
    obtain ⟨y, hy, hyu⟩ : f u w ∈ (left f (b :: l)).map (f u) := h ▸ AddSubgroup.mem_top _
    have hy' := mem_left.1 hy
    have h0 := hset (w - y) fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · simp [hyu]
      · simp [hw i hi, hy' i (List.mem_cons_of_mem _ hi)]
    rw [map_sub, hy' b List.mem_cons_self, sub_zero] at h0
    exact h0

/-- **All but one is not enough.** With every `u i` known except one, their sum can still
take any value. -/
theorem needs_all [Fintype ι] {u : ι → W →+ K}
    (hind : ∀ v : ι → K, ∃ w, ∀ i, u i w = v i) (j : ι) (w : W) (k : K) :
    ∃ w', (∀ i, i ≠ j → u i w' = u i w) ∧ ∑ i, u i w' = k := by
  classical
  obtain ⟨w', hw'⟩ := hind (Function.update (fun i => u i w) j
    (k - ∑ i ∈ Finset.univ.erase j, u i w))
  refine ⟨w', fun i hi => by rw [hw', Function.update_of_ne hi], ?_⟩
  have hrest : ∑ i ∈ Finset.univ.erase j, u i w' = ∑ i ∈ Finset.univ.erase j, u i w :=
    Finset.sum_congr rfl fun i hi => by
      rw [hw' i, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hrest, hw' j, Function.update_self]
  abel

/-- With all of them known, it is settled. -/
theorem settled_by_all [Fintype ι] {u : ι → W →+ K} {w w' : W} (h : ∀ i, u i w = u i w') :
    ∑ i, u i w = ∑ i, u i w' := Finset.sum_congr rfl fun i _ => h i

#print axioms settled_unseen
#print axioms picks_back
#print axioms needs_all

end Unification.CellBio.Folding.Chosen
