import Unification.CellBio.Folding.Budget
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Could a fold be a search in time after all?

Premise 39 (docs/ONTOLOGY.md) says a fold is made upstream of time. Here are the ways it
could be otherwise, and what the thermodynamics does to each. Suppose the whole goes
through its patterns one after another, and that this takes time. Then the time is
written, or it is counted inside without being written, or it is neither.

**1. It is written.** Each try leaves a record. `Budget.one_record`: it cannot be paid for.

**2. It is counted inside.** Nothing is written, but some feature of the whole, chain and
water together, goes up by one at each step. The whole turns reversibly (`T`) and has a
thermal state that the turning leaves alone (`μ`).
* `no_clock`: **in a thermal whole there is no such feature.** Everything moves and
  nothing in it keeps count.
* `count_le`: started away from equilibrium, in a set of states of thermal weight `p`, it
  can keep count for at most `1 / p` steps. `count_price`: so counting to `N` takes a
  start that costs at least `k_B T log N` of free energy.
* `cannot_count_search`: a start with 36 bits of free energy cannot count its way through
  a hundred places with three shapes each.

**3. It is neither.** Then it is a number attached to the history that nothing shows.
* `no_length`: the motion that was made does not say how many steps it was made in.
* `any_length`: every motion is made by a history of any length from one up, with the same
  end, and so with the same record and the same heat.

**What is left is order.** `order_shows`: the same turns in another order can end
elsewhere. So upstream of what is written there is a before and an after, without a
length. That is metatime (Folds, step 1).

**What this shows and does not.** The third rival is not contradicted. It is empty: its
time is not written, not counted by the thing itself, not paid for, and makes no
difference to where the whole ends up. Calling such a number time is a choice, and
premise 1 declines it. The second survives for short counts, up to `1 / p`, and a count
that is kept is a clock and is paid for. What a clock outside reads between two records is
its own count and is not treated here.

**Taken, not derived.** The heat law, a reversible whole, and a thermal state.
-/

namespace Unification.CellBio.Folding.Rivals

open MeasureTheory

section Counted

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}

/-- **How far a whole can count.** If every state in `A` starts a count `c` that is right
for `N` steps, then `N` times the thermal weight of `A` is at most one. -/
theorem count_le [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {A : Set X}
    (hA : MeasurableSet A) (c : X → ℤ) {N : ℕ}
    (hc : ∀ x ∈ A, ∀ n < N, c (T^[n] x) = n) : N * μ A ≤ 1 := by
  have hS : MeasurePreserving T.symm μ μ := hT.symm T
  have hinv : ∀ (n : ℕ) (y : X), T^[n] (T.symm^[n] y) = y := fun n =>
    Function.LeftInverse.iterate (g := T) (f := T.symm) T.apply_symm_apply n
  have hd : Set.PairwiseDisjoint (↑(Finset.range N)) fun n => T.symm^[n] ⁻¹' A := by
    intro m hm n hn hmn
    refine Set.disjoint_left.2 fun y h1 h2 => hmn ?_
    have e1 := hc _ h1 m (Finset.mem_range.1 hm)
    have e2 := hc _ h2 n (Finset.mem_range.1 hn)
    rw [hinv] at e1 e2
    exact_mod_cast e1.symm.trans e2
  have hs : ∀ n, μ (T.symm^[n] ⁻¹' A) = μ A := fun n =>
    (hS.iterate n).measure_preimage hA.nullMeasurableSet
  calc N * μ A = ∑ n ∈ Finset.range N, μ (T.symm^[n] ⁻¹' A) := by simp [hs]
    _ = μ (⋃ n ∈ Finset.range N, T.symm^[n] ⁻¹' A) :=
        (measure_biUnion_finset hd fun n _ => (hS.iterate n).measurable hA).symm
    _ ≤ 1 := prob_le_one

/-- **No clock in a thermal whole.** No feature goes up by one at every step. -/
theorem no_clock [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) :
    ¬ ∃ c : X → ℤ, Measurable c ∧ ∀ x, c (T x) = c x + 1 := by
  rintro ⟨c, hm, hc⟩
  have hn : ∀ (n : ℕ) x, c (T^[n] x) = c x + n := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hc, ih]; push_cast; ring
  have h0 : ∀ k : ℤ, μ (c ⁻¹' {k}) = 0 := fun k => by
    by_contra hne
    have hb : ∀ N : ℕ, (N : ENNReal) * μ (c ⁻¹' {k}) ≤ 1 := fun N =>
      count_le hT (hm (measurableSet_singleton k)) (fun x => c x - k) fun x hx n _ => by
        have : c x = k := hx
        simp only [hn, this]; ring
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hne ENNReal.one_ne_top
    exact absurd (hb N) (not_le.2 hN)
  have hu : (⋃ k : ℤ, c ⁻¹' {k}) = Set.univ := by ext x; simp
  have : μ Set.univ = 0 := by rw [← hu]; exact measure_iUnion_null h0
  simp at this

/-- **What a count costs.** A start of thermal weight `p` has free energy `k_B T log (1/p)`,
and to count to `N` that has to be at least `k_B T log N`. -/
theorem count_price [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {A : Set X}
    (hA : MeasurableSet A) (h0 : μ A ≠ 0) (c : X → ℤ) {N : ℕ} (hN : 0 < N)
    (hc : ∀ x ∈ A, ∀ n < N, c (T^[n] x) = n) {kT : ℝ} (hk : 0 ≤ kT) :
    kT * Real.log N ≤ kT * Real.log (1 / μ.real A) := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (count_le hT hA c hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h
  have hp : 0 < μ.real A := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hN) ?_) hk
  rwa [le_div_iff₀ hp]

/-- **It cannot count its way through the patterns.** A start of weight at least `2 ^ (-36)`
does not keep count for as many steps as a hundred places with three shapes have patterns. -/
theorem cannot_count_search [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hp : 1 ≤ 2 ^ 36 * μ A) (c : X → ℤ) {N : ℕ}
    (hc : ∀ x ∈ A, ∀ n < N, c (T^[n] x) = n) : N < 3 ^ 100 := by
  have h0 : μ A ≠ 0 := fun h => by simp [h] at hp
  have h := (count_le hT hA c hc).trans hp
  rw [ENNReal.mul_le_mul_iff_left h0 (measure_ne_top _ _)] at h
  have : N ≤ 2 ^ 36 := by exact_mod_cast h
  exact this.trans_lt (by norm_num)

end Counted

section Neither

variable {W : Type*}

/-- **The motion does not say how long it took.** No function of it gives the number of
steps. -/
theorem no_length : ¬ ∃ F : Equiv.Perm W → ℕ, ∀ l : List (Equiv.Perm W), F l.prod = l.length := by
  rintro ⟨F, h⟩
  have h0 := h []
  have h1 := h [1]
  simp only [List.prod_nil, List.prod_cons, mul_one, List.length_nil, List.length_cons] at h0 h1
  omega

/-- **Any length will do.** Every motion is made by a history of every length from one up. -/
theorem any_length (g : Equiv.Perm W) (n : ℕ) :
    ∃ l : List (Equiv.Perm W), l.length = n + 1 ∧ l.prod = g :=
  ⟨g :: List.replicate n 1, by simp, by simp⟩

/-- **Order shows.** The same two turns in the other order can end elsewhere. -/
theorem order_shows : ∃ (a b : Equiv.Perm (Fin 3)) (w : Fin 3), (a * b) w ≠ (b * a) w :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, 0, by decide⟩

end Neither

#print axioms count_le
#print axioms no_clock
#print axioms count_price
#print axioms cannot_count_search
#print axioms no_length
#print axioms order_shows

end Unification.CellBio.Folding.Rivals
