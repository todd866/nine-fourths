import Unification.CellBio.Folding.Chosen
import Mathlib.Logic.Function.DependsOn

/-!
# What holding a fold open does

Premise 27 (docs/ONTOLOGY.md): held at a phase change for a long time, a system can sync
up to far-flung complexity and then collapse onto it.

The whole has modes `ι`, infinitely many if you like, and its state gives each a value.
It changes in steps. In one step the new value of each mode depends on at most `r` modes
(`Local r`): nothing is in relation with everything at once. A fold is held open for `n`
steps and then made, by reading mode `i`.

* `reach`: what is read then depends on at most `r ^ n` modes of the whole at the start.
* `dwell`: **so a fold settled by `N` modes, each of which matters, has to be held open
  for `n` steps with `N ≤ r ^ n`**: the hold grows at least as the logarithm of `N`.
* `gather`, `gathered`: holding does bring this about. Here is a reversible turn that
  brings one more far mode into the fold at each step.
* `too_soon`: made before the last of them is in, the fold can differ from what the full
  hold would give, by any amount.

With `Chosen.needs_all`, someone who knows all but one of those modes sees chance.

**Reading.** A hard fold is one that has to be settled by much of the whole. The count `n`
is how many relations deep that goes, and it is short, a logarithm, if relations can
branch. Made at a lesser depth the fold can come out wrong.

**Steps are not time.** The turns happen in the reversible part, upstream of time (premise
39). What a clock outside reads while the fold is open is that clock's own count.

**Not here.** That a real chain is held in this way, or what holds it. And not that what
is reached is the best fold; only that a short hold cannot have reached it.
-/

namespace Unification.CellBio.Folding.Dwell

variable {ι A : Type*}

/-- In this step each mode's new value depends on at most `r` modes. -/
def Local (r : ℕ) (T : (ι → A) → ι → A) : Prop :=
  ∀ i, ∃ s : Finset ι, s.card ≤ r ∧ DependsOn (fun x => T x i) (s : Set ι)

/-- The whole after `n` steps. -/
def run (T : ℕ → (ι → A) → ι → A) : ℕ → (ι → A) → ι → A
  | 0, x => x
  | n + 1, x => T n (run T n x)

/-- After `n` steps a mode depends on at most `r ^ n` modes of the start. -/
theorem reach {r : ℕ} {T : ℕ → (ι → A) → ι → A} (hT : ∀ t, Local r (T t)) (n : ℕ) (i : ι) :
    ∃ s : Finset ι, s.card ≤ r ^ n ∧ DependsOn (fun x => run T n x i) (s : Set ι) := by
  classical
  induction n generalizing i with
  | zero => exact ⟨{i}, by simp, fun x y h => h i (by simp)⟩
  | succ n ih =>
    obtain ⟨s, hs, hd⟩ := hT n i
    choose u hu hud using ih
    refine ⟨s.biUnion u, ?_, fun x y h => hd fun j hj => hud j fun k hk => h k ?_⟩
    · calc (s.biUnion u).card ≤ s.card * r ^ n := Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hu j
        _ ≤ r * r ^ n := Nat.mul_le_mul_right _ hs
        _ = r ^ (n + 1) := by rw [pow_succ, mul_comm]
    · exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_coe.1 hj, Finset.mem_coe.1 hk⟩)

/-- Mode `j` of the start matters to what is read: changing it alone can change it. -/
def Matters (R : (ι → A) → A) (j : ι) : Prop :=
  ∃ x y, (∀ k, k ≠ j → x k = y k) ∧ R x ≠ R y

/-- **How long the hold must be.** If every mode in `N` matters to what is read after `n`
steps, then `N` has at most `r ^ n` modes. -/
theorem dwell {r : ℕ} {T : ℕ → (ι → A) → ι → A} (hT : ∀ t, Local r (T t)) {n : ℕ} {i : ι}
    {N : Finset ι} (hN : ∀ j ∈ N, Matters (fun x => run T n x i) j) : N.card ≤ r ^ n := by
  obtain ⟨s, hs, hd⟩ := reach hT n i
  refine (Finset.card_le_card fun j hj => ?_).trans hs
  by_contra hjs
  obtain ⟨x, y, hxy, hne⟩ := hN j hj
  exact hne (hd fun k hk => hxy k fun h => hjs (h ▸ Finset.mem_coe.1 hk))

variable {K : Type*} [AddCommGroup K]

/-- One step of holding: far mode `t` is brought into the fold (the mode `none`). -/
def gather (t : ℕ) : (Option ℕ → K) ≃ (Option ℕ → K) where
  toFun x := Function.update x none (x none + x (some t))
  invFun x := Function.update x none (x none - x (some t))
  left_inv x := by funext i; cases i <;> simp
  right_inv x := by funext i; cases i <;> simp

theorem run_some (n j : ℕ) (x : Option ℕ → K) :
    run (fun t => gather t) n x (some j) = x (some j) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [run, gather] using ih

/-- **After `n` steps of holding the fold is settled by `n` far modes together.** -/
theorem gathered (n : ℕ) (x : Option ℕ → K) :
    run (fun t => gather t) n x none = x none + ∑ t ∈ Finset.range n, x (some t) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have : run (fun t => gather t) (n + 1) x none
        = run (fun t => gather t) n x none + run (fun t => gather t) n x (some n) := by
      simp [run, gather]
    rw [this, ih, run_some, Finset.sum_range_succ, add_assoc]

/-- **Too soon.** Stopped at `m < n` the fold can be off from the full hold by any `k`. -/
theorem too_soon {m n : ℕ} (h : m < n) (k : K) : ∃ x : Option ℕ → K,
    run (fun t => gather t) n x none - run (fun t => gather t) m x none = k := by
  refine ⟨Function.update 0 (some m) k, ?_⟩
  have hs : ∀ l, ∑ t ∈ Finset.range l, (Function.update (0 : Option ℕ → K) (some m) k) (some t)
      = if m < l then k else 0 := fun l => by
    simp [Function.update_apply, Finset.sum_ite_eq']
  rw [gathered, gathered, hs, hs]
  simp [h]

#print axioms reach
#print axioms dwell
#print axioms gathered
#print axioms too_soon

end Unification.CellBio.Folding.Dwell
