import DimensionalUnification.Whole

/-!
# The joins between records are in the whole

"The joins between things are high-dimensional." (Ian Todd, 22 December 2026.) `Thesis` counts: if every pair of readings occurs,
the join of two records is the product. Here that is not assumed. It is what the whole does (`Whole.visits_after`): one
reversible history of all the prime modes, read by records that each see a few modes, `N` windows to a turn.

* `every_pair`: two records with no mode in common see every pair of readings, after any label.
* `never_translates`: so neither can be read off from the other, by any rule, however late in the history.
* `join_needs`: what produces both, whatever it is, has at least `N ^ (d + e)` states. For two three-dimensional records that is
  `N ^ 6` (`two_records_need_six`).
* `no_finite_stand_in`: no finite system produces what every finite record sees. The whole is not replaced by a large enough
  record, or by any finite number of them.

**What this is about.** Records read different modes of the prime whole (premise 4). That the records of this world do is the
programme's premise, and is not shown. A record here is a reading. When a reading is written down is a separate question
(premise 20).
-/

namespace DimensionalUnification.WholeJoin

open DimensionalUnification.Whole Function

noncomputable section

/-- The window of a turn, out of `N`, that a phase is in. On the edge of a window it is taken to be `0`. -/
def windowOf (N : ℕ) (θ : ModePhase) : ZMod N :=
  open Classical in if h : ∃ k, θ ∈ arc N k then h.choose else 0

theorem windowOf_eq {N : ℕ} [NeZero N] {θ : ModePhase} {k : ZMod N} (h : θ ∈ arc N k) : windowOf N θ = k := by
  have h' : ∃ k, θ ∈ arc N k := ⟨k, h⟩
  rw [windowOf, dite_eq_left h']
  exact arc_inj h'.choose_spec h

/-- What a record that sees the modes `p` reads of the whole at label `t`. -/
def sees {d : ℕ} (N : ℕ) (p : Fin d → Nat.Primes) (t : ℝ) : Fin d → ZMod N := fun X => windowOf N (flow t (p X))

variable {d e N : ℕ} [NeZero N] {p : Fin d → Nat.Primes} {q : Fin e → Nat.Primes}

/-- A record of distinct modes sees every reading, after any label. -/
theorem every_reading (hp : Injective p) (a : Fin d → ZMod N) (s : ℝ) : ∃ t > s, sees N p t = a := by
  obtain ⟨t, ht, h⟩ := visits_after p hp (fun _ => N) a s
  exact ⟨t, ht, funext fun X => windowOf_eq (h X (Set.mem_univ X))⟩

/-- **THEOREM** (every pair). Two records with no mode in common see every pair of readings, after any label. -/
theorem every_pair (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (a : Fin d → ZMod N) (b : Fin e → ZMod N)
    (s : ℝ) : ∃ t > s, sees N p t = a ∧ sees N q t = b := by
  obtain ⟨t, ht, h⟩ := every_reading (N := N) (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩) (Fin.append a b) s
  refine ⟨t, ht, funext fun X => ?_, funext fun Y => ?_⟩
  · simpa [sees] using congrFun h (Fin.castAdd e X)
  · simpa [sees] using congrFun h (Fin.natAdd d Y)

/-- **THEOREM** (no translation). Let two records have no mode in common, and let the second see at least one mode in at least two
windows. Then after no label is there a rule that gives the second from the first. -/
theorem never_translates (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y) (he : 0 < e) (hN : 2 ≤ N) (s : ℝ) :
    ¬ ∃ τ : (Fin d → ZMod N) → (Fin e → ZMod N), ∀ t > s, τ (sees N p t) = sees N q t := by
  rintro ⟨τ, h⟩
  have : Fact (1 < N) := ⟨hN⟩
  obtain ⟨t, ht, h1, h2⟩ := every_pair (N := N) hp hq hpq 0 0 s
  obtain ⟨t', ht', h1', h2'⟩ := every_pair (N := N) hp hq hpq 0 1 s
  have e1 := h t ht
  have e2 := h t' ht'
  rw [h1, h2] at e1
  rw [h1', h2'] at e2
  exact zero_ne_one (congrFun (e1.symm.trans e2) ⟨0, he⟩)

/-- **THEOREM** (the size of the join). Whatever produces both records has at least `N ^ (d + e)` states. -/
theorem join_needs {S : Type*} [Fintype S] (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y)
    (f : S → Fin d → ZMod N) (g : S → Fin e → ZMod N) (h : ∀ t, ∃ s, f s = sees N p t ∧ g s = sees N q t) :
    N ^ (d + e) ≤ Fintype.card S := by
  have hs : Surjective fun s => (f s, g s) := fun ⟨a, b⟩ => by
    obtain ⟨t, -, h1, h2⟩ := every_pair hp hq hpq a b 0
    obtain ⟨s, h3, h4⟩ := h t
    exact ⟨s, Prod.ext (h3.trans h1) (h4.trans h2)⟩
  simpa [ZMod.card, pow_add] using Fintype.card_le_of_surjective _ hs

/-- Two three-dimensional records of different modes need at least `N ^ 6` states behind them. -/
theorem two_records_need_six {S : Type*} [Fintype S] {p q : Fin 3 → Nat.Primes} (hp : Injective p) (hq : Injective q)
    (hpq : ∀ X Y, p X ≠ q Y) (f g : S → Fin 3 → ZMod N) (h : ∀ t, ∃ s, f s = sees N p t ∧ g s = sees N q t) :
    N ^ 6 ≤ Fintype.card S := join_needs hp hq hpq f g h

/-- **THEOREM** (no finite stand-in for the whole). For every finite system there is a finite record of the whole, with two
windows to a turn, whose readings the system does not produce. -/
theorem no_finite_stand_in (S : Type*) [Fintype S] :
    ∃ (d : ℕ) (p : Fin d → Nat.Primes), Injective p ∧ ¬ ∃ f : S → Fin d → ZMod 2, ∀ t, ∃ s, f s = sees 2 p t := by
  let p : Fin (Fintype.card S) → Nat.Primes := fun X => (Infinite.natEmbedding Nat.Primes) X
  have hp : Injective p := fun X Y h => Fin.ext ((Infinite.natEmbedding Nat.Primes).injective h)
  refine ⟨_, p, hp, fun ⟨f, h⟩ => ?_⟩
  have hs : Surjective f := fun a => by
    obtain ⟨t, -, ht⟩ := every_reading hp a 0
    obtain ⟨s, hs⟩ := h t
    exact ⟨s, hs.trans ht⟩
  have := Fintype.card_le_of_surjective f hs
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
  exact absurd this (not_le.2 Nat.lt_two_pow_self)

end

end DimensionalUnification.WholeJoin

#print axioms DimensionalUnification.WholeJoin.every_pair
#print axioms DimensionalUnification.WholeJoin.never_translates
#print axioms DimensionalUnification.WholeJoin.join_needs
#print axioms DimensionalUnification.WholeJoin.no_finite_stand_in
