import Unification.CellBio.Folding.Best

/-!
# Why the best fold is reached in time

One whole `W`, and folds `f i : W →+ ZMod q` of it with a wanted value `c i` each. Going
through every pattern takes up to `q ^ m` steps for `m` open folds. The whole does not
have to, if a fold once made is kept while the rest of the whole goes on moving.

Take the folds one after another. While fold `i` is open there is a motion of the whole
that leaves every fold already made alone and carries fold `i` through all its values
(`hold`). The whole repeats that motion until the wanted value shows, and the fold is
made there. The motion does not depend on which value is wanted (`hold` is given no `c`).

* `keeps`: making a fold disturbs none made before it.
* `not_before`: fold `i` is made the first time its wanted value shows, so nothing has to
  know in advance how far to go.
* `never_stuck`: **if the wanted pattern can be had at all, every fold comes out as
  wanted, in any order, and none is ever undone.** A fold already decided by earlier ones
  is decided the right way.
* `in_time`: **this takes at most `(q - 1) * openSteps` steps**, one step per open fold
  when folds are yes or no. Decided folds take none.
* `best`: the end state has all the wanted folds together, so it is a best one in the
  sense of `Best`.
* `stuck`: when the wanted pattern breaks a relation, the order matters. The same three
  folds taken in one order end with one as wanted, and in another with two.

**Reading.** `ManyFolds.reachable_iff` says which patterns can be had: those that respect
every relation among the folds. So that one condition says both that a chain has a
complete fold and that it gets there quickly by any route. A chain that breaks a relation
can keep an early fold that costs it later ones, and must reopen it to do better. That
folding chains are ones with little such conflict is Bryngelson and Wolynes's principle
of minimal frustration (1987); here it is a statement about folds of one whole.

**Taken, not derived.** That a made fold is kept while the others are open
(`LastingFold`, `Anchor` say what that costs), and that the whole does make the motion
`hold`, which is shown to exist.

**Not here.** How many modes `hold` moves at once, how long a step lasts, and how a chain
with some conflict finds its best fold.
-/

namespace Unification.CellBio.Folding.InTime

open ManyFolds

variable {ι W : Type*} [AddCommGroup W] {q : ℕ} [Fact q.Prime]

/-- Fold `i` is open once the folds in `l` are made. -/
def Open (f : ι → W →+ ZMod q) (l : List ι) (i : ι) : Prop :=
  (left f l).map (f i) ≠ ⊥

theorem exists_hold (f : ι → W →+ ZMod q) (l : List ι) (i : ι) :
    ∃ u ∈ left f l, Open f l i → f i u = 1 := by
  by_cases h : Open f l i
  · have ht := (inferInstance : ((left f l).map (f i)).Normal).eq_bot_or_eq_top.resolve_left h
    obtain ⟨u, hu, h1⟩ : (1 : ZMod q) ∈ (left f l).map (f i) := ht ▸ AddSubgroup.mem_top _
    exact ⟨u, hu, fun _ => h1⟩
  · exact ⟨0, zero_mem _, fun h' => absurd h' h⟩

/-- A motion that leaves the folds in `l` alone and, if fold `i` is open, moves it on by
one value. -/
noncomputable def hold (f : ι → W →+ ZMod q) (l : List ι) (i : ι) : W :=
  (exists_hold f l i).choose

theorem hold_left (f : ι → W →+ ZMod q) (l : List ι) (i : ι) : hold f l i ∈ left f l :=
  (exists_hold f l i).choose_spec.1

theorem hold_open {f : ι → W →+ ZMod q} {l : List ι} {i : ι} (h : Open f l i) :
    f i (hold f l i) = 1 := (exists_hold f l i).choose_spec.2 h

open Classical in
/-- How many times the motion is repeated for fold `i`, from the state `w`. -/
noncomputable def wait (f : ι → W →+ ZMod q) (c : ι → ZMod q) (l : List ι) (i : ι) (w : W) :
    ℕ := if Open f l i then (c i - f i w).val else 0

/-- The whole after the folds in the list have been taken (the last in the list first). -/
noncomputable def go (f : ι → W →+ ZMod q) (c : ι → ZMod q) (w : W) : List ι → W
  | [] => w
  | i :: l => go f c w l + wait f c l i (go f c w l) • hold f l i

/-- The steps this took. -/
noncomputable def steps (f : ι → W →+ ZMod q) (c : ι → ZMod q) (w : W) : List ι → ℕ
  | [] => 0
  | i :: l => steps f c w l + wait f c l i (go f c w l)

variable (f : ι → W →+ ZMod q) (c : ι → ZMod q) (w : W)

/-- **Kept.** However often the motion is repeated, the folds already made stay. -/
theorem keeps (l : List ι) (i : ι) (n : ℕ) (v : W) {j : ι} (hj : j ∈ l) :
    f j (v + n • hold f l i) = f j v := by
  simp [mem_left.1 (hold_left f l i) j hj]

/-- **Made at the first showing**: before that the open fold has some other value. -/
theorem not_before {l : List ι} {i : ι} (h : Open f l i) (v : W) {n : ℕ}
    (hn : n < wait f c l i v) : f i (v + n • hold f l i) ≠ c i := by
  rw [wait, ite_eq_left h] at hn
  intro he
  have h2 : (n : ZMod q) = c i - f i v := by
    rw [← he]; simp [hold_open h]
  rw [← h2, ZMod.val_natCast] at hn
  exact absurd (Nat.mod_le n q) (not_le.2 hn)

/-- **Never stuck.** If some state of the whole has the wanted values, every fold comes
out as wanted. -/
theorem never_stuck (l : List ι) (hc : ∃ v, ∀ i ∈ l, f i v = c i) :
    ∀ i ∈ l, f i (go f c w l) = c i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨v, hv⟩ := hc
    have ih' := ih ⟨v, fun j hj => hv j (List.mem_cons_of_mem _ hj)⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · by_cases h : Open f l j
      · simp [go, wait, h, hold_open h]
      · have hm : v - go f c w l ∈ left f l := mem_left.2 fun k hk => by
          rw [map_sub, ih' k hk, hv k (List.mem_cons_of_mem _ hk), sub_self]
        have h0 : f j (v - go f c w l) ∈ (left f l).map (f j) := ⟨_, hm, rfl⟩
        rw [not_not.1 h, AddSubgroup.mem_bot, map_sub, sub_eq_zero] at h0
        simp [go, wait, h, ← h0, hv j List.mem_cons_self]
    · rw [go, keeps f l i _ _ hj, ih' j hj]

/-- **In time.** At most `q - 1` steps for each fold still open at its turn. -/
theorem in_time (l : List ι) : steps f c w l ≤ (q - 1) * openSteps f l := by
  induction l with
  | nil => simp [steps]
  | cons i l ih =>
    have hq := (Fact.out : q.Prime).pos
    rw [steps, openSteps, Nat.mul_add]
    refine Nat.add_le_add ih ?_
    by_cases h : (left f l).map (f i) = ⊥
    · simp [wait, Open, h]
    · have := ZMod.val_lt (c i - f i (go f c w l))
      simp only [wait, Open, h, ne_eq, not_false_eq_true, ite_true, ite_false, mul_one]
      omega

/-- **And it is a best one**: no state of the whole has more of the wanted folds. -/
theorem best [Fintype ι] (l : List ι) (hl : ∀ i, i ∈ l) (hc : ∃ v, ∀ i, f i v = c i) (v : W) :
    Best.aligned f c v ≤ Best.aligned f c (go f c w l) := by
  have h := never_stuck f c w l (hc.imp fun _ h i _ => h i)
  have h' : Best.aligned f c (go f c w l) = Fintype.card ι := by
    simp [Best.aligned, fun i => h i (hl i)]
  exact h' ▸ Finset.card_filter_le _ _

/-- Three folds that all read the one mode; the first is wanted 0, the others 1. -/
def three : Fin 3 → ZMod 2 →+ ZMod 2 := fun _ => AddMonoidHom.id _

/-- **Stuck.** The wanted pattern breaks a relation. Taking fold 0 first leaves one fold as
wanted, taking it last leaves two. -/
theorem stuck : Best.aligned three ![0, 1, 1] (go three ![0, 1, 1] 0 [2, 1, 0]) = 1 ∧
    Best.aligned three ![0, 1, 1] (go three ![0, 1, 1] 0 [0, 2, 1]) = 2 := by
  have shut : ∀ (l : List (Fin 3)) (i j : Fin 3), i ∈ l → ¬ Open three l j := fun l i j hi => by
    rw [Open, not_not, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_left.1 hx i hi
  have op : ∀ j, Open three [] j := fun j h => by
    have : (1 : ZMod 2) ∈ (left three []).map (three j) := ⟨1, trivial, rfl⟩
    rw [h, AddSubgroup.mem_bot] at this
    exact one_ne_zero this
  have h1 : hold three [] 1 = 1 := hold_open (op 1)
  have a : go three ![0, 1, 1] 0 [2, 1, 0] = 0 := by
    simp [go, wait, shut [1, 0] 0 2, shut [0] 0 1]
  have b : go three ![0, 1, 1] 0 [0, 2, 1] = 1 := by
    simp [go, wait, shut [2, 1] 1 0, shut [1] 1 2, op 1, h1, ZMod.val_one]
  rw [a, b]
  decide

#print axioms not_before
#print axioms never_stuck
#print axioms in_time
#print axioms best
#print axioms stuck

end Unification.CellBio.Folding.InTime
