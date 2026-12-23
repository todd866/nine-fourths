import Unification.CellBio.Folding.InTime

/-!
# How a chain with some conflict finds its best fold

One whole `W`, and `m` folds of it with a wanted value each. If the wanted folds respect
every relation, `InTime` gets all of them. Suppose they do not. The **conflict** `d` is
how many of them the best state of the whole has to give up.

* `reopen`: **from any state, however badly stuck, a best one is reached by reopening at
  most `d` of the folds already as wanted.** All the others can be kept.
* `one_not_enough`: with conflict 2, reopening one at a time can gain nothing, though
  reopening two together does. So a chain can be trapped.
* `search`: a round gives up some of the folds and takes the rest as in `InTime`. If too
  few line up nothing is written, and the next round starts from where that one ended.
* `finds`, `search_steps`, `few_rounds`, `found`: **with the threshold at the edge, the
  best state is written after at most `(m + 1) ^ d` rounds of at most `(q - 1) * m` steps
  each.** The length of the chain enters as a power fixed by the conflict, not as an
  exponent.

**Reading.** A long chain need not be slow to fold; a conflicted one may be. A chain with
no conflict goes straight there. One with a little gets there by letting go of a
little and trying again, and only a chain at the edge does this: with a lower threshold
the first poor fold is written and kept (`Best.below_edge`). Cells have machines that
open a wrongly folded protein and let it try again (iterative annealing: Todd, Lorimer
and Thirumalai 1996). That is a comparison, not a derivation.

**Taken, not derived.** What `InTime` takes; that the threshold is at the edge (premise
27); and that the rounds go through every way of giving up at most `d` folds.

**Not here.** What reopens a fold in a real chain and what that costs. And `(m + 1) ^ d`
is a bound on this way of searching. It is not shown that no other way is quicker.
-/

namespace Unification.CellBio.Folding.Conflict

open InTime Best

variable {ι W : Type*} [AddCommGroup W] [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]

/-- The best state of the whole gives up exactly `d` of the wanted folds. -/
def GivesUp (f : ι → W →+ ZMod q) (c : ι → ZMod q) (d : ℕ) : Prop :=
  (∃ v, aligned f c v + d = Fintype.card ι) ∧ ∀ v, aligned f c v + d ≤ Fintype.card ι

/-- The folds that are not as wanted in the state `v`. -/
def off (f : ι → W →+ ZMod q) (c : ι → ZMod q) (v : W) : Finset ι :=
  Finset.univ.filter fun i => f i v ≠ c i

omit [DecidableEq ι] in
theorem aligned_add_off (f : ι → W →+ ZMod q) (c : ι → ZMod q) (v : W) :
    aligned f c v + (off f c v).card = Fintype.card ι :=
  Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => f i v = c i

omit [DecidableEq ι] in
/-- **Every pattern of wanted folds has a conflict**, a single number. -/
theorem exists_conflict (f : ι → W →+ ZMod q) (c : ι → ZMod q) : ∃ d, GivesUp f c d := by
  classical
  have hne : ∃ n, ∃ v, (off f c v).card = n := ⟨_, 0, rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hne
  refine ⟨Nat.find hne, ⟨v, by rw [← hv, aligned_add_off]⟩, fun u => ?_⟩
  have := Nat.find_min' hne ⟨u, rfl⟩
  have := aligned_add_off f c u
  omega

omit [DecidableEq ι] in
/-- **Reopen at most `d`.** From any state `w` there is a best state that keeps all but at
most `d` of the folds `w` has as wanted. -/
theorem reopen {f : ι → W →+ ZMod q} {c : ι → ZMod q} {d : ℕ} (hd : GivesUp f c d) (w : W) :
    ∃ v, (∀ u, aligned f c u ≤ aligned f c v) ∧
      (Finset.univ.filter fun i => f i w = c i ∧ f i v ≠ c i).card ≤ d := by
  obtain ⟨⟨v, hv⟩, hmax⟩ := hd
  refine ⟨v, fun u => by have := hmax u; omega, ?_⟩
  have h1 : (Finset.univ.filter fun i => f i w = c i ∧ f i v ≠ c i) ⊆ off f c v := fun i hi => by
    simp only [off, Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.2⟩
  have := Finset.card_le_card h1
  have := aligned_add_off f c v
  omega

/-- Five folds that all read one mode. Two are wanted 0 and three are wanted 1. -/
def five : Fin 5 → ZMod 2 →+ ZMod 2 := fun _ => AddMonoidHom.id _

/-- **One at a time is not enough.** The conflict is 2. From the state 0, no state that
loses at most one of its wanted folds is any better, yet a better one exists. -/
theorem one_not_enough : GivesUp five ![0, 0, 1, 1, 1] 2 ∧
    (∀ v, (Finset.univ.filter fun i => five i 0 = (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) i ∧
      five i v ≠ (![0, 0, 1, 1, 1] : Fin 5 → ZMod 2) i).card ≤ 1 →
        aligned five ![0, 0, 1, 1, 1] v ≤ aligned five ![0, 0, 1, 1, 1] 0) ∧
    aligned five ![0, 0, 1, 1, 1] 0 < aligned five ![0, 0, 1, 1, 1] 1 := by
  refine ⟨⟨⟨1, by decide⟩, by decide⟩, by decide, by decide⟩

/-- One round: give up the folds in `S` and take the others. -/
noncomputable def round (f : ι → W →+ ZMod q) (c : ι → ZMod q) (w : W) (S : Finset ι) : W :=
  go f c w Sᶜ.toList

/-- Round after round, until at least `θ` line up. -/
noncomputable def search (f : ι → W →+ ZMod q) (c : ι → ZMod q) (θ : ℕ) :
    W → List (Finset ι) → W
  | w, [] => w
  | w, S :: L => if θ ≤ aligned f c (round f c w S) then round f c w S
      else search f c θ (round f c w S) L

/-- The steps this takes. -/
noncomputable def cost (f : ι → W →+ ZMod q) (c : ι → ZMod q) (θ : ℕ) :
    W → List (Finset ι) → ℕ
  | _, [] => 0
  | w, S :: L => steps f c w Sᶜ.toList + if θ ≤ aligned f c (round f c w S) then 0
      else cost f c θ (round f c w S) L

variable {f : ι → W →+ ZMod q} {c : ι → ZMod q}

/-- A round that gives up the right folds gets all the others. -/
theorem round_gets (w v : W) (S : Finset ι) (hS : off f c v ⊆ S) :
    Fintype.card ι ≤ aligned f c (round f c w S) + S.card := by
  have hv : ∀ i ∈ Sᶜ.toList, f i v = c i := fun i hi => by
    by_contra h
    exact Finset.mem_compl.1 (Finset.mem_toList.1 hi) (hS (by simp [off, h]))
  have h := never_stuck f c w Sᶜ.toList ⟨v, hv⟩
  have h1 : Sᶜ ⊆ Finset.univ.filter fun i => f i (round f c w S) = c i := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h i (Finset.mem_toList.2 hi)⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_compl] at h2
  unfold aligned
  omega

/-- **Found**, if one of the rounds gives up the right folds and no more than allowed. -/
theorem finds {θ : ℕ} (v : W) (L : List (Finset ι)) (w : W)
    (hL : ∃ S ∈ L, off f c v ⊆ S ∧ θ + S.card ≤ Fintype.card ι) :
    θ ≤ aligned f c (search f c θ w L) := by
  induction L generalizing w with
  | nil => simp at hL
  | cons S L ih =>
    rw [search]
    split_ifs with h
    · exact h
    · obtain ⟨S', hS', h1, h2⟩ := hL
      rcases List.mem_cons.1 hS' with rfl | hS'
      · have := round_gets w v S' h1
        omega
      · exact ih _ ⟨S', hS', h1, h2⟩

omit [DecidableEq ι] [Fintype ι] in
theorem openSteps_le (f : ι → W →+ ZMod q) (l : List ι) :
    ManyFolds.openSteps f l ≤ l.length := by
  induction l with
  | nil => simp [ManyFolds.openSteps]
  | cons i l ih =>
    rw [ManyFolds.openSteps, List.length_cons]
    split_ifs <;> omega

theorem search_steps (θ : ℕ) (L : List (Finset ι)) (w : W) :
    cost f c θ w L ≤ L.length * ((q - 1) * Fintype.card ι) := by
  induction L generalizing w with
  | nil => simp [cost]
  | cons S L ih =>
    have h1 : steps f c w Sᶜ.toList ≤ (q - 1) * Fintype.card ι :=
      (in_time f c w _).trans (Nat.mul_le_mul_left _ ((openSteps_le f _).trans
        (by rw [Finset.length_toList]; exact Finset.card_le_univ _)))
    rw [cost, List.length_cons, Nat.succ_mul, Nat.add_comm (L.length * _)]
    refine Nat.add_le_add h1 ?_
    split_ifs
    · exact Nat.zero_le _
    · exact ih _

omit [Fintype ι] in
/-- Every set of at most `d` folds is named by `d` choices of a fold or none. -/
theorem named (d : ℕ) (S : Finset ι) (hS : S.card ≤ d) :
    ∃ g : Fin d → Option ι, Finset.univ.biUnion (fun k => (g k).toFinset) = S := by
  refine ⟨fun k => S.toList[(k : ℕ)]?, ?_⟩
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def]
  rw [← Finset.mem_toList, List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hk
    rw [Finset.length_toList] at hlt
    exact ⟨⟨k, hlt.trans_le hS⟩, hk⟩

variable (ι) in
/-- **Few rounds**: at most `(m + 1) ^ d` ways of giving up at most `d` folds. -/
theorem few_rounds (d : ℕ) : ∃ L : List (Finset ι), L.length ≤ (Fintype.card ι + 1) ^ d ∧
    ∀ S, S ∈ L ↔ S.card ≤ d := by
  refine ⟨(Finset.univ.filter fun S : Finset ι => S.card ≤ d).toList, ?_, by simp⟩
  rw [Finset.length_toList]
  calc _ ≤ ((Finset.univ : Finset (Fin d → Option ι)).image
        fun g => Finset.univ.biUnion fun k => (g k).toFinset).card :=
        Finset.card_le_card fun S hS => by
          obtain ⟨g, hg⟩ := named d S (Finset.mem_filter.1 hS).2
          exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, hg⟩
    _ ≤ _ := Finset.card_image_le
    _ = _ := by simp

/-- **The best fold, in time.** With conflict `d` there is a list of rounds, the same from
every start, after which the whole is in a best state, in at most
`(m + 1) ^ d * ((q - 1) * m)` steps. -/
theorem found {d : ℕ} (hd : GivesUp f c d) : ∃ L : List (Finset ι), ∀ w,
    (∀ u, aligned f c u ≤ aligned f c (search f c (Fintype.card ι - d) w L)) ∧
    cost f c (Fintype.card ι - d) w L ≤
      (Fintype.card ι + 1) ^ d * ((q - 1) * Fintype.card ι) := by
  obtain ⟨L, hlen, hL⟩ := few_rounds ι d
  obtain ⟨⟨v, hv⟩, hmax⟩ := hd
  refine ⟨L, fun w => ⟨fun u => ?_, (search_steps _ L w).trans (Nat.mul_le_mul_right _ hlen)⟩⟩
  have ho := aligned_add_off f c v
  have := finds (θ := Fintype.card ι - d) v L w
    ⟨off f c v, (hL _).2 (by omega), subset_rfl, by omega⟩
  have := hmax u
  omega

#print axioms exists_conflict
#print axioms reopen
#print axioms one_not_enough
#print axioms found

end Unification.CellBio.Folding.Conflict
