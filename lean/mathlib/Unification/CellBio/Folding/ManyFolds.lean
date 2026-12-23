import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# Many folds in one whole

One whole `W`, which may have infinitely many modes, and many folds of it,
`f i : W →+ K`. Making some of them leaves the whole in the states that agree with what
was made. What does that leave for the others?

* `decided_or_open`: **after any folds have been made, each further yes-or-no fold is
  either already decided or still completely open.** Nothing is made merely likely.
* `outcomes`: folds are made one after another. Only the ones still open at their turn
  divide the whole; `openSteps` counts them, and the whole has exactly
  `|K| ^ openSteps` ways to come out. So one of `|K| ^ m` ways is reached in `m` steps.
* `same_steps`: **the order does not matter to the count.** Two routes through the same
  folds have the same number of open steps, and the rest are decided on the way.
* `reachable_iff`: a wanted pattern of folds can be had **exactly when it respects every
  relation among them**. `frustrated` is the easy half: break one relation, and no state
  of the whole has the pattern. Some wanted fold must then be given up.
* `turn_reopens`: if the whole turns after a fold is made, reading the same fold again
  can be completely open. A fold read after a turn `T` is `f i ∘ T`, which is again a fold
  of the one whole, so everything above holds of a history too. Order matters in a
  history because changing it changes which folds are made.

**Reading.** For a protein, a contact is a fold and a loop of contacts is a relation.
Early contacts decide later ones, by many routes and to one end; a sequence whose wanted
contacts break a relation cannot have them all. For a cell, a choice does not make the
next one more likely. It decides it or leaves it open.

**Not here.** Which folds a real chain wants, what picks the value of an open fold, and
how fast. Only exact folds and turns are treated.
-/

namespace Unification.CellBio.Folding.ManyFolds

variable {ι W K : Type*} [AddCommGroup W] [AddCommGroup K]

/-- The motions that leave every fold in the list alone. -/
def left (f : ι → W →+ K) : List ι → AddSubgroup W
  | [] => ⊤
  | i :: l => (f i).ker ⊓ left f l

theorem mem_left {f : ι → W →+ K} {l : List ι} {w : W} :
    w ∈ left f l ↔ ∀ i ∈ l, f i w = 0 := by
  induction l with
  | nil => simp [left]
  | cons i l ih => simp [left, ih, AddMonoidHom.mem_ker]

/-- **Decided or open.** Once the folds in `l` are made, a further simple fold `b` has
the same value in every state that agrees with them, or can still take any value. -/
theorem decided_or_open [IsSimpleAddGroup K] (f : ι → W →+ K) (l : List ι) (b : W →+ K) :
    (∀ w w', (∀ i ∈ l, f i w = f i w') → b w = b w') ∨
    (∀ w k, ∃ w', (∀ i ∈ l, f i w' = f i w) ∧ b w' = k) := by
  rcases (inferInstance : ((left f l).map b).Normal).eq_bot_or_eq_top with h | h
  · left
    intro w w' hw
    have hm : w - w' ∈ left f l := mem_left.2 fun i hi => by simp [hw i hi]
    have : b (w - w') ∈ (left f l).map b := ⟨_, hm, rfl⟩
    rw [h, AddSubgroup.mem_bot, map_sub, sub_eq_zero] at this
    exact this
  · right
    intro w k
    obtain ⟨u, hu, hk⟩ : k - b w ∈ (left f l).map b := h ▸ AddSubgroup.mem_top _
    exact ⟨w + u, fun i hi => by simp [mem_left.1 hu i hi], by simp [hk]⟩

open Classical in
/-- How many folds were still open when their turn came (the last in the list is made
first). -/
noncomputable def openSteps (f : ι → W →+ K) : List ι → ℕ
  | [] => 0
  | i :: l => openSteps f l + if (left f l).map (f i) = ⊥ then 0 else 1

/-- **How many ways the whole can come out**: `|K|` for each open step. -/
theorem outcomes [IsSimpleAddGroup K] (f : ι → W →+ K) (l : List ι) :
    (left f l).index = Nat.card K ^ openSteps f l := by
  induction l with
  | nil => simp [left, openSteps]
  | cons i l ih =>
    have h1 : ((f i).ker ⊓ left f l).relIndex (left f l) * (left f l).index
        = ((f i).ker ⊓ left f l).index := AddSubgroup.relIndex_mul_index inf_le_right
    rw [AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_ker] at h1
    rw [left, ← h1, ih, openSteps]
    rcases (inferInstance : ((left f l).map (f i)).Normal).eq_bot_or_eq_top with h | h
    · simp [h]
    · have hne : ((⊤ : AddSubgroup K)) ≠ ⊥ := top_ne_bot
      rw [h, ite_eq_right hne, pow_succ, mul_comm]
      simp

/-- **Any order, the same number of open steps.** -/
theorem same_steps [IsSimpleAddGroup K] [Finite K] (f : ι → W →+ K) {l l' : List ι}
    (h : ∀ i, i ∈ l ↔ i ∈ l') : openSteps f l = openSteps f l' := by
  have hl : left f l = left f l' := by
    ext w; simp only [mem_left, h]
  have hk : 1 < Nat.card K := Finite.one_lt_card
  exact Nat.pow_right_injective hk (by simpa only [← outcomes] using congrArg _ hl)

/-- **Frustrated.** A pattern that breaks a relation among the folds is not had by any
state of the whole. -/
theorem frustrated {R : Type*} [CommRing R] [Fintype ι] (f : ι → W →+ R) (a c : ι → R)
    (hrel : ∀ w, ∑ i, a i * f i w = 0) (hc : ∑ i, a i * c i ≠ 0) :
    ¬ ∃ w, ∀ i, f i w = c i := by
  rintro ⟨w, hw⟩
  exact hc (by simpa only [hw] using hrel w)

/-- **A pattern of folds can be had exactly when it respects every relation.** -/
theorem reachable_iff {q : ℕ} [Fact q.Prime] [Fintype ι] (f : ι → W →+ ZMod q)
    (c : ι → ZMod q) :
    (∃ w, ∀ i, f i w = c i) ↔
      ∀ a : ι → ZMod q, (∀ w, ∑ i, a i * f i w = 0) → ∑ i, a i * c i = 0 := by
  classical
  constructor
  · rintro ⟨w, hw⟩ a ha
    simpa only [hw] using ha w
  · intro h
    let R : Submodule (ZMod q) (ι → ZMod q) :=
      AddSubgroup.toZModSubmodule q (AddMonoidHom.pi f).range
    by_contra hno
    have hc : c ∉ R := by
      rintro ⟨w, hw⟩
      exact hno ⟨w, fun i => congrFun hw i⟩
    obtain ⟨φ, hφ, hR⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod q) (V := ι → ZMod q)
      (p := R) (v := c) hc
    have hsum : ∀ x : ι → ZMod q, φ x = ∑ i, φ (Pi.single i 1) * x i := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (x i) : ι → ZMod q) = x i • Pi.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    refine hφ ?_
    rw [hsum]
    refine h _ fun w => ?_
    have : (fun i => f i w) ∈ R := ⟨w, rfl⟩
    exact (hsum _).symm.trans (hR this)

/-- **A turn can reopen a fold.** Every state of the whole agrees with one that has the
same first fold and, after the turn, any value at all of it. -/
theorem turn_reopens (K : Type*) [AddCommGroup K] :
    ∃ T : K × K ≃+ K × K, ∀ w k, ∃ w', AddMonoidHom.fst K K w' = AddMonoidHom.fst K K w ∧
      (AddMonoidHom.fst K K).comp T.toAddMonoidHom w' = k :=
  ⟨AddEquiv.prodComm, fun w k => ⟨(w.1, k), rfl, rfl⟩⟩

#print axioms decided_or_open
#print axioms turn_reopens
#print axioms outcomes
#print axioms same_steps
#print axioms reachable_iff

end Unification.CellBio.Folding.ManyFolds
