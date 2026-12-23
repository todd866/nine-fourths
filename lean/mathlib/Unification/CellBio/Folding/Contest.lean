import Unification.CellBio.Folding.ManyFolds

/-!
# A contest inside one whole

Two parts of one whole `W` are in a contest: two fighters, or a folding protein and the
water around it. Each has folds the other would like to read. A **probe** is a fold of the
whole that shows. What can be known of a hidden fold `b` from the probes `f i`?

The premises are 31 and 42 (docs/ONTOLOGY.md): find out what is inside the other without giving
away what is inside you, with no clock in it.

* `model_iff`: a hidden fold can be worked out from the probes by some model of the other
  exactly when the probes settle it (`Known`).
* `known_or_chance`: **there is nothing in between.** If they do not settle it, then
  whatever the probes showed, it can still have any value, and every model is wrong in
  some state that fits all the evidence.
* `after_a_turn`: when the whole turns by `T`, a model made before is still good for `b`
  exactly when the probes settle `b` after the turn. So **being in contact with the other
  and carrying a model of them are the same as far as the probes reach, and differ
  exactly beyond that.**
* `no_order`: what is known does not depend on the order of the probes. `turn_hides`: a
  turn between two probes can take back what was known. So the contest is a fixed
  geometry, and what changes it is order among turns and probes, not time.
* `both_ways`: if a probe joins one of my folds to one of yours, then what I learn is your
  side of it and what you learn is my side.
* `one_face`: **that need not be even.** By always showing the same fold of mine I can read
  every one of yours and give away only that one.

**Reading.** An intelligence, in Todd (BioSystems 260, 105704, 2026), is what maintains and
defends coherent high-dimensional dynamics, and is protected by what others cannot read of
it. In these terms a part defends itself by keeping its folds beyond the other's probes. For
a folding protein the other is its surroundings, and losing coherence is being read before
the fold is done. A fold settled by many modes is the well-defended one: to someone who has
all but one of them it is still chance (`Chosen.needs_all`). The theorems do not say which
parts they are about, so they hold for the protein and for the fighters alike.

**Not here.** What either side wants, what a probe costs, and whether two people are ever
in contact in this sense. That a real protein is defended in this way is the reading.
-/

namespace Unification.CellBio.Folding.Contest

open ManyFolds

variable {ι W K : Type*} [AddCommGroup W] [AddCommGroup K]

/-- The probes settle `b`: states that look alike to them all agree on it. -/
def Known (f : ι → W → K) (b : W → K) : Prop :=
  ∀ w w', (∀ i, f i w = f i w') → b w = b w'

omit [AddCommGroup W] [AddCommGroup K] in
/-- **A model of the other** is good exactly when the probes settle the matter. -/
theorem model_iff [Nonempty K] (f : ι → W → K) (b : W → K) :
    (∃ m : (ι → K) → K, ∀ w, b w = m fun i => f i w) ↔ Known f b := by
  classical
  constructor
  · rintro ⟨m, hm⟩ w w' h
    rw [hm, hm]; exact congrArg m (funext h)
  · intro h
    refine ⟨fun r => if hr : ∃ w, (fun i => f i w) = r then b hr.choose
      else Classical.arbitrary K, fun w => ?_⟩
    have hr : ∃ w', (fun i => f i w') = fun i => f i w := ⟨w, rfl⟩
    change b w = dite _ _ _
    rw [dite_eq_left hr]
    exact h _ _ fun i => (congrFun hr.choose_spec i).symm

/-- **Known, or chance.** Either the probes settle a simple hidden fold, or in every state
it could as well have had any other value with the probes just the same. -/
theorem known_or_chance [IsSimpleAddGroup K] [Fintype ι] (f : ι → W →+ K) (b : W →+ K) :
    Known (fun i => f i) b ∨ ∀ w k, ∃ w', (∀ i, f i w' = f i w) ∧ b w' = k := by
  rcases decided_or_open f Finset.univ.toList b with h | h
  · exact .inl fun w w' hw => h w w' fun i _ => hw i
  · exact .inr fun w k => by
      obtain ⟨w', h1, h2⟩ := h w k
      exact ⟨w', fun i => h1 i (by simp), h2⟩

/-- So where the probes do not reach, every model fails somewhere, whatever they showed. -/
theorem model_fails [IsSimpleAddGroup K] [Fintype ι] {f : ι → W →+ K} {b : W →+ K}
    (h : ¬ Known (fun i => f i) b) (m : (ι → K) → K) (w : W) :
    ∃ w', (∀ i, f i w' = f i w) ∧ b w' ≠ m fun i => f i w' := by
  obtain ⟨k, hk⟩ := exists_ne (m fun i => f i w)
  obtain ⟨w', h1, h2⟩ := (known_or_chance f b).resolve_left h w k
  exact ⟨w', h1, by rw [h2, funext h1]; exact hk⟩

omit [AddCommGroup W] [AddCommGroup K] in
/-- **Contact or a model.** After the whole turns, the old probes still give `b` exactly
when they settle what `b` has become. -/
theorem after_a_turn [Nonempty K] (f : ι → W → K) (b : W → K) (T : W ≃ W) :
    (∃ m : (ι → K) → K, ∀ w, b (T w) = m fun i => f i w) ↔ Known f (b ∘ T) :=
  model_iff f (b ∘ T)

omit [AddCommGroup W] [AddCommGroup K] in
/-- **No order among the probes.** -/
theorem no_order (f : ι → W → K) (b : W → K) (σ : Equiv.Perm ι) :
    Known (fun i => f (σ i)) b ↔ Known f b :=
  forall₂_congr fun _ _ => imp_congr_left (σ.forall_congr_left (p := fun i => _) |>.trans
    (by simp))

/-- **A turn hides again** what was known. -/
theorem turn_hides [Nontrivial K] : ∃ (b : K × K →+ K) (T : K × K ≃+ K × K),
    Known (fun _ : Unit => b) b ∧ ¬ Known (fun _ : Unit => b) (b ∘ T) := by
  obtain ⟨k, hk⟩ := exists_ne (0 : K)
  exact ⟨AddMonoidHom.fst K K, AddEquiv.prodComm, fun w w' h => h (), fun h =>
    hk (h (0, k) (0, 0) fun _ => rfl)⟩

section Exchange

variable {A B : Type*}

/-- **Both ways.** Probe `i` shows `g i a + h i b`. Knowing my own state `a`, what I learn is
your `h i b`. Knowing yours, what you learn is my `g i a`. -/
theorem both_ways (g : ι → A → K) (h : ι → B → K) (a a' : A) (b b' : B) :
    ((∀ i, g i a + h i b = g i a + h i b') ↔ ∀ i, h i b = h i b') ∧
    ((∀ i, g i a + h i b = g i a' + h i b) ↔ ∀ i, g i a = g i a') := by
  constructor <;> simp

/-- **One face.** Showing the same fold `g` of mine in every probe, I read all of yours, and
you read `g` and nothing else of me. -/
theorem one_face [Nonempty ι] (g : A → K) :
    (∀ (a : A) (b b' : ι → K), (∀ i, g a + b i = g a + b' i) → b = b') ∧
    ∀ (b : ι → K) (a a' : A), (∀ i, g a + b i = g a' + b i) ↔ g a = g a' := by
  constructor
  · exact fun a b b' h => funext fun i => add_left_cancel (h i)
  · simp

end Exchange

#print axioms model_iff
#print axioms known_or_chance
#print axioms model_fails
#print axioms no_order
#print axioms turn_hides
#print axioms one_face

end Unification.CellBio.Folding.Contest
