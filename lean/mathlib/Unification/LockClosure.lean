import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Lock closure: the origin as a fixed point

A pattern of locked clocks and the molecular layer beneath it can select each other. The lock
set favours the molecules whose modes match its locks. Those molecules, in turn, maintain a lock
set. The pattern closes on itself when the lock set the molecules maintain is the one that
selected them. That is a fixed point of the round trip. Closure is the formal sense of a
hierarchy that loops back on itself.

Take two complete lattices: `L` for lock sets and `M` for molecular repertoires, each ordered by
inclusion. A `LockSystem L M` carries two monotone maps, `select : L → M` and
`maintain : M → L`. More locks select at least as much, and more molecules maintain at least as
many locks. The round trip `maintain ∘ select` maps lock sets to lock sets.

* Closure exists. The round trip is monotone, so it has a least and a greatest fixed point, and
  every fixed point lies between them.
* Closed pairs correspond. A closed pair is a lock set and the repertoire it selects, with the
  repertoire maintaining that lock set. The closed pairs with a fixed lock set correspond to the
  pairs with a fixed repertoire, and the least ones map to each other under `select` and
  `maintain`.
* Growth from below reaches closure. Starting from `⊥` (no locks), the iterates of the round trip
  increase and stay below the least fixed point. If the chain stabilises, it has reached it. For
  a finite lattice it stabilises within the height of the lattice. Starting from `⊤` the iterates
  decrease and stay above the greatest fixed point.
* Strictly more than its parts. On two locks and two molecules, neither map takes `⊥` to its half
  of the closed pair. The round trip reaches a nonempty closed pair in two steps.

**BRIDGE** (Pattee). Symbols and life co-originate: a symbol only means something in a system
that interprets it, and the interpreting machinery only persists because of what its symbols
record. Closure is read here as the formal shadow of that circle.

**BRIDGE** (autocatalytic closure, Kauffman; Hordijk and Steel). A set of molecules is
collectively autocatalytic when each reaction in it is catalysed by a molecule of the set, and
food-driven when every molecule can be built from a basic food set by its own reactions. Such a
set is called an RAF set. It is a fixed point of "catalysed by, and reachable from, what is
already present". The lock sets and repertoires below stand in for reactions and molecules. The
RAF theory itself is not proved here.

**THESIS**. The origin of life is the first nonempty closed pair reached from an array of simple
parts under energy flow.

The thesis is not a theorem. What is proved is that closure exists for every monotone pair of
maps, that it is reached from below on a finite lattice, and that in a small example it needs
both maps. Nothing here says that a prebiotic chemistry realises such a pair, or which one it
would reach first.

## REPORT

**THEOREM**. For every `LockSystem L M` the round trip is monotone. Its least fixed point is the
least element of the set of fixed points and its greatest fixed point is the greatest. Every fixed
point `L₀` satisfies `lfp ≤ L₀ ≤ gfp`.

**THEOREM**. If `L₀` is a fixed point of the round trip then `select L₀` is a fixed point of the
reverse trip `select ∘ maintain`. In the other direction, if `M₀` is a fixed point of the reverse
trip then `maintain M₀` is a fixed point of the round trip. The converse is stated for the
maintained set, not for an arbitrary preimage: with a constant `select`, every repertoire is
fixed under the reverse trip while only the maintained set is fixed under the round trip.
Applying `select` to the least fixed point gives the least fixed point of the reverse trip, and
applying `maintain` to that returns the least fixed point of the round trip. The same holds for
the greatest fixed points. So `(lfp, select lfp)` is the least closed pair: every other closed
pair contains it in both coordinates, and every closed pair lies below the greatest fixed point
in its lock set.

**THEOREM**. For every `k`, the `k`-th iterate of the round trip from `⊥` is at most the next one
and at most the least fixed point. If two consecutive iterates from `⊥` coincide, that iterate is
the least fixed point. If `L` is finite, then the least fixed point is the `k`-th iterate from `⊥`
for some `k` with `k + 1 ≤ Fintype.card L`. From `⊤` the iterates decrease and stay above the
greatest fixed point, and two consecutive equal iterates from `⊤` give the greatest fixed point.

**THEOREM**. On `Set (Fin 2)` for both lattices, take the system `seed`: molecule `0` needs no
lock and holds lock `0`, lock `0` selects molecule `1`, and molecule `1` holds both locks. Neither
map alone reaches its half of the closed pair: `select ⊥ = {0}` is not the closed repertoire
`{0, 1}`, and `maintain ⊥ = ⊥` is not the closed lock set `{0, 1}`. Selection gives the closed
repertoire only from a lock set that already holds lock `0`, and maintenance gives the closed
lock set only from a repertoire that already holds molecule `1`. The round trip from `⊥` gives
`{0}` after one step, which is not closed, and `{0, 1}` after two steps, which is the least
fixed point. The empty lock set is not closed, so this closure is the first nonempty one.

The proofs use `OrderHom.isLeast_lfp`, `OrderHom.isGreatest_gfp`, `OrderHom.lfp_le_fixed`,
`OrderHom.le_gfp`, `OrderHom.map_le_lfp`, `OrderHom.gfp_le_map`, `OrderHom.map_lfp_comp`,
`OrderHom.map_gfp_comp`, `OrderHom.isFixedPt_lfp`, `OrderHom.isFixedPt_gfp`,
`Function.iterate_succ_apply'` and `Fintype.card_le_of_injective`. Stabilisation on a finite
lattice is proved from the pigeonhole principle, not assumed. Pattee's co-origination and RAF
sets are **BRIDGE**. The origin of life as the first nonempty closed pair is **THESIS**.

**STATUS.** `lake build Unification.LockClosure` succeeds, with no errors and no linter
warnings; `lake` prints its module-system notice for the three Mathlib imports. The import line
was added to `Unification.lean`; that root module was not rebuilt here, because the worktree
holds no compiled project modules. The finite-lattice bound counts elements of `L`, not strict
chains: `k + 1 ≤ Fintype.card L` holds for the least stabilising `k` because the iterates
`0, …, k` are then distinct. No step count is stated for the descent from `⊤`. The example is
an order-theoretic model, not a chemical one.
-/

namespace Unification.LockClosure

open Function

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-! ### Closure exists -/

/-- **DEFINITION**. A molecular layer beneath a pattern of locks. `select` gives the molecules a
lock set favours. `maintain` gives the lock set a molecular repertoire maintains. Both are
monotone: more locks select at least as much, and more molecules maintain at least as many locks. -/
structure LockSystem (L M : Type*) [CompleteLattice L] [CompleteLattice M] where
  /-- The molecules a lock set favours. -/
  select : OrderHom L M
  /-- The lock set a molecular repertoire maintains. -/
  maintain : OrderHom M L

/-- **DEFINITION**. The round trip: select the molecules, then maintain the locks. -/
def LockSystem.roundTrip (S : LockSystem L M) : L →o L :=
  S.maintain.comp S.select

/-- **DEFINITION**. The reverse trip: maintain the locks, then select the molecules. -/
def LockSystem.reverseTrip (S : LockSystem L M) : M →o M :=
  S.select.comp S.maintain

/-- **THEOREM**. The round trip is select, then maintain. -/
theorem LockSystem.roundTrip_apply (S : LockSystem L M) (x : L) :
    S.roundTrip x = S.maintain (S.select x) :=
  rfl

/-- **THEOREM**. The reverse trip is maintain, then select. -/
theorem LockSystem.reverseTrip_apply (S : LockSystem L M) (y : M) :
    S.reverseTrip y = S.select (S.maintain y) :=
  rfl

/-- **DEFINITION**. A closed pair: the lock set selects the repertoire, and the repertoire
maintains the lock set. -/
structure LockSystem.ClosedPair (S : LockSystem L M) where
  /-- The lock set. -/
  locks : L
  /-- The molecular repertoire. -/
  molecules : M
  /-- The lock set selects the repertoire. -/
  select_eq : S.select locks = molecules
  /-- The repertoire maintains the lock set. -/
  maintain_eq : S.maintain molecules = locks

/-- **THEOREM**. The round trip is monotone. -/
theorem LockSystem.roundTrip_monotone (S : LockSystem L M) : Monotone S.roundTrip :=
  S.roundTrip.monotone

/-- **THEOREM**. Closure exists: the round trip has a least fixed point. -/
theorem LockSystem.least_closure (S : LockSystem L M) :
    IsLeast (fixedPoints S.roundTrip) S.roundTrip.lfp :=
  OrderHom.isLeast_lfp S.roundTrip

/-- **THEOREM**. Closure exists: the round trip has a greatest fixed point. -/
theorem LockSystem.greatest_closure (S : LockSystem L M) :
    IsGreatest (fixedPoints S.roundTrip) S.roundTrip.gfp :=
  OrderHom.isGreatest_gfp S.roundTrip

/-- **THEOREM**. Every fixed point of the round trip lies between the least and the greatest. -/
theorem LockSystem.lfp_le_fixed_le_gfp (S : LockSystem L M) {x : L}
    (hx : S.maintain (S.select x) = x) :
    S.roundTrip.lfp ≤ x ∧ x ≤ S.roundTrip.gfp :=
  ⟨OrderHom.lfp_le_fixed S.roundTrip hx, OrderHom.le_gfp S.roundTrip hx.ge⟩

/-! ### Closed pairs correspond -/

/-- **THEOREM**. A fixed lock set selects a fixed repertoire. -/
theorem LockSystem.select_fixed_of_fixed (S : LockSystem L M) {x : L}
    (hx : IsFixedPt S.roundTrip x) : IsFixedPt S.reverseTrip (S.select x) :=
  congrArg S.select hx

/-- **THEOREM**. A fixed repertoire maintains a fixed lock set. -/
theorem LockSystem.maintain_fixed_of_fixed (S : LockSystem L M) {y : M}
    (hy : IsFixedPt S.reverseTrip y) : IsFixedPt S.roundTrip (S.maintain y) :=
  congrArg S.maintain hy

/-- **THEOREM**. Applying `select` to the least fixed point gives the least fixed point of the
reverse trip. -/
theorem LockSystem.select_lfp (S : LockSystem L M) :
    S.select S.roundTrip.lfp = S.reverseTrip.lfp :=
  OrderHom.map_lfp_comp S.select S.maintain

/-- **THEOREM**. Applying `maintain` to the least fixed point of the reverse trip returns the
least fixed point of the round trip. -/
theorem LockSystem.maintain_lfp (S : LockSystem L M) :
    S.maintain S.reverseTrip.lfp = S.roundTrip.lfp := by
  rw [← S.select_lfp]
  exact S.roundTrip.isFixedPt_lfp

/-- **THEOREM**. Applying `select` to the greatest fixed point gives the greatest fixed point of
the reverse trip. -/
theorem LockSystem.select_gfp (S : LockSystem L M) :
    S.select S.roundTrip.gfp = S.reverseTrip.gfp :=
  OrderHom.map_gfp_comp S.select S.maintain

/-- **THEOREM**. Applying `maintain` to the greatest fixed point of the reverse trip returns the
greatest fixed point of the round trip. -/
theorem LockSystem.maintain_gfp (S : LockSystem L M) :
    S.maintain S.reverseTrip.gfp = S.roundTrip.gfp := by
  rw [← S.select_gfp]
  exact S.roundTrip.isFixedPt_gfp

/-- **DEFINITION**. The least closed pair. -/
def LockSystem.leastClosedPair (S : LockSystem L M) : S.ClosedPair where
  locks := S.roundTrip.lfp
  molecules := S.select S.roundTrip.lfp
  select_eq := rfl
  maintain_eq := show S.maintain (S.select S.roundTrip.lfp) = S.roundTrip.lfp from
    S.roundTrip.isFixedPt_lfp

/-- **THEOREM**. The least closed pair lies inside every closed pair in both coordinates. -/
theorem LockSystem.leastClosedPair_le (S : LockSystem L M) (p : S.ClosedPair) :
    S.leastClosedPair.locks ≤ p.locks ∧ S.leastClosedPair.molecules ≤ p.molecules := by
  have hfix : S.maintain (S.select p.locks) = p.locks := by
    rw [p.select_eq, p.maintain_eq]
  refine ⟨OrderHom.lfp_le_fixed S.roundTrip hfix, ?_⟩
  show S.select S.roundTrip.lfp ≤ p.molecules
  rw [← p.select_eq]
  exact S.select.mono (OrderHom.lfp_le_fixed S.roundTrip hfix)

/-- **THEOREM**. The lock set of every closed pair lies below the greatest fixed point. -/
theorem LockSystem.le_gfp_of_closedPair (S : LockSystem L M) (p : S.ClosedPair) :
    p.locks ≤ S.roundTrip.gfp := by
  refine OrderHom.le_gfp S.roundTrip ?_
  show p.locks ≤ S.maintain (S.select p.locks)
  rw [p.select_eq, p.maintain_eq]

/-! ### Growth from below reaches closure -/

/-- **THEOREM**. For a monotone self-map the iterates from `⊥` increase. -/
theorem LockSystem.iterate_bot_mono {L : Type*} [CompleteLattice L] (f : L →o L) (k : ℕ) :
    f^[k] ⊥ ≤ f^[k + 1] ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : f^[k + 1] ⊥ = f (f^[k] ⊥) := Function.iterate_succ_apply' f k ⊥
    have e2 : f^[k + 1 + 1] ⊥ = f (f^[k + 1] ⊥) := Function.iterate_succ_apply' f (k + 1) ⊥
    rw [e2, e1]
    rw [e1] at ih
    exact f.monotone ih

/-- **THEOREM**. For a monotone self-map the iterates from `⊥` stay below the least fixed point. -/
theorem LockSystem.iterate_bot_le_lfp {L : Type*} [CompleteLattice L] (f : L →o L) (k : ℕ) :
    f^[k] ⊥ ≤ f.lfp := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact OrderHom.map_le_lfp f ih

/-- **THEOREM**. The iterates from `⊤` decrease and stay above the greatest fixed point. -/
theorem LockSystem.gfp_le_iterate_top {L : Type*} [CompleteLattice L] (f : L →o L) (k : ℕ) :
    f.gfp ≤ f^[k] ⊤ ∧ f^[k + 1] ⊤ ≤ f^[k] ⊤ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : f^[k + 1] ⊤ = f (f^[k] ⊤) := Function.iterate_succ_apply' f k ⊤
    have e2 : f^[k + 1 + 1] ⊤ = f (f^[k + 1] ⊤) := Function.iterate_succ_apply' f (k + 1) ⊤
    have h1 : f.gfp ≤ f (f^[k] ⊤) := OrderHom.gfp_le_map f ih.1
    have h2 : f (f^[k] ⊤) ≤ f^[k] ⊤ := by
      rw [← e1]
      exact ih.2
    rw [e2, e1]
    exact ⟨h1, f.monotone h2⟩

/-- **THEOREM**. If two consecutive iterates from `⊥` coincide, the least fixed point is reached. -/
theorem LockSystem.lfp_eq_of_iterate_bot_eq {L : Type*} [CompleteLattice L] (f : L →o L) {k : ℕ}
    (h : f^[k] ⊥ = f^[k + 1] ⊥) : f.lfp = f^[k] ⊥ := by
  apply le_antisymm
  · refine OrderHom.lfp_le_fixed f ?_
    simpa only [Function.iterate_succ_apply'] using h.symm
  · exact LockSystem.iterate_bot_le_lfp f k

/-- **THEOREM**. If two consecutive iterates from `⊤` coincide, the greatest fixed point is
reached. -/
theorem LockSystem.gfp_eq_of_iterate_top_eq {L : Type*} [CompleteLattice L] (f : L →o L) {k : ℕ}
    (h : f^[k] ⊤ = f^[k + 1] ⊤) : f.gfp = f^[k] ⊤ :=
  le_antisymm (LockSystem.gfp_le_iterate_top f k).1
    (OrderHom.le_gfp f (by simpa only [Function.iterate_succ_apply'] using h.le))

private theorem iterate_bot_lt_of_not_yet {L : Type*} [CompleteLattice L] (f : L →o L) {k : ℕ}
    (h : ∀ m < k, f.lfp ≠ f^[m] ⊥) {i j : ℕ} (hij : i < j) (hjk : j ≤ k) : f^[i] ⊥ < f^[j] ⊥ := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep : f^[j] ⊥ < f^[j + 1] ⊥ := by
      refine lt_of_le_of_ne (LockSystem.iterate_bot_mono f j) ?_
      intro heq
      exact h j (by omega) (LockSystem.lfp_eq_of_iterate_bot_eq f heq)
    rw [Function.iterate_succ_apply'] at hstep ⊢
    rcases Nat.lt_or_ge j i with hji | hji
    · omega
    · rcases eq_or_lt_of_le hji with rfl | hlt
      · exact hstep
      · exact lt_of_lt_of_le (ih hlt (by omega)) (le_of_lt hstep)

private theorem card_le_of_iterate_bot_lt {L : Type*} [CompleteLattice L] [Fintype L]
    (f : L →o L) (n : ℕ) (h : ∀ i j, i < j → j ≤ n → f^[i] ⊥ < f^[j] ⊥) :
    n + 1 ≤ Fintype.card L := by
  have hinj : Function.Injective (fun i : Fin (n + 1) => f^[↑i] ⊥) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (h i j hlt (by omega)).ne hij
    · exact (h j i hlt (by omega)).ne' hij
  simpa using Fintype.card_le_of_injective _ hinj

/-- **THEOREM**. On a finite lattice the iterates from `⊥` reach the least fixed point. The step
count is below the number of elements. -/
theorem LockSystem.exists_lfp_eq_iterate_bot {L : Type*} [CompleteLattice L] [Fintype L]
    (f : L →o L) : ∃ k, k + 1 ≤ Fintype.card L ∧ f.lfp = f^[k] ⊥ := by
  classical
  have hstab : ∃ k, f^[k] ⊥ = f^[k + 1] ⊥ := by
    by_contra hnone
    have hlt : ∀ i j, i < j → j ≤ Fintype.card L + 1 → f^[i] ⊥ < f^[j] ⊥ := by
      apply iterate_bot_lt_of_not_yet f
      intro m _ hm
      apply hnone
      refine ⟨m, ?_⟩
      rw [Function.iterate_succ_apply' f m ⊥, ← hm]
      exact f.isFixedPt_lfp.symm
    have := card_le_of_iterate_bot_lt f (Fintype.card L + 1) hlt
    omega
  obtain ⟨k, hk⟩ := hstab
  have hex : ∃ m, f.lfp = f^[m] ⊥ := ⟨k, LockSystem.lfp_eq_of_iterate_bot_eq f hk⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  apply card_le_of_iterate_bot_lt f (Nat.find hex)
  apply iterate_bot_lt_of_not_yet f
  intro m _ hm
  exact absurd (by assumption) (not_lt_of_ge (Nat.find_le (h := hex) hm))

/-- **THEOREM**. For a lock system on a finite lattice of lock sets, the iterates of the round
trip from `⊥` reach the least closed lock set within `Fintype.card L` steps. -/
theorem LockSystem.lfp_eq_iterate_bot_of_fintype (S : LockSystem L M) [Fintype L] :
    ∃ k, k + 1 ≤ Fintype.card L ∧ S.roundTrip.lfp = S.roundTrip^[k] ⊥ :=
  LockSystem.exists_lfp_eq_iterate_bot S.roundTrip

/-! ### Strictly more than its parts -/

/-- **DEFINITION**. Two locks and two molecules. Molecule `0` needs no lock. Lock `0` selects
molecule `1`. -/
def seedSelect : OrderHom (Set (Fin 2)) (Set (Fin 2)) where
  toFun X := {m | m = 0 ∨ m = 1 ∧ (0 : Fin 2) ∈ X}
  monotone' a b h x hx := by
    rcases hx with rfl | ⟨rfl, h0⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, h h0⟩

/-- **DEFINITION**. Molecule `0` holds lock `0`. Molecule `1` holds both locks. -/
def seedMaintain : OrderHom (Set (Fin 2)) (Set (Fin 2)) where
  toFun S := {ℓ | (ℓ = 0 ∧ S.Nonempty) ∨ ℓ = 1 ∧ (1 : Fin 2) ∈ S}
  monotone' a b h x hx := by
    rcases hx with ⟨rfl, ⟨m, hm⟩⟩ | ⟨rfl, h1⟩
    · exact Or.inl ⟨rfl, ⟨m, h hm⟩⟩
    · exact Or.inr ⟨rfl, h h1⟩

/-- **DEFINITION**. The two-lock, two-molecule system. -/
def seed : LockSystem (Set (Fin 2)) (Set (Fin 2)) where
  select := seedSelect
  maintain := seedMaintain

/-- **THEOREM**. The seed system selects by `seedSelect`. -/
theorem seed_select (X : Set (Fin 2)) : seed.select X = seedSelect X :=
  rfl

/-- **THEOREM**. The seed system maintains by `seedMaintain`. -/
theorem seed_maintain (S : Set (Fin 2)) : seed.maintain S = seedMaintain S :=
  rfl

/-- **THEOREM**. A molecule is selected exactly when it needs no lock, or when it is molecule `1`
and lock `0` is held. -/
theorem mem_seedSelect (X : Set (Fin 2)) (m : Fin 2) :
    m ∈ seedSelect X ↔ m = 0 ∨ (m = 1 ∧ (0 : Fin 2) ∈ X) :=
  Iff.rfl

/-- **THEOREM**. A lock is maintained exactly when some molecule is present, or when it is lock
`1` and molecule `1` is present. -/
theorem mem_seedMaintain (S : Set (Fin 2)) (ℓ : Fin 2) :
    ℓ ∈ seedMaintain S ↔ (ℓ = 0 ∧ S.Nonempty) ∨ (ℓ = 1 ∧ (1 : Fin 2) ∈ S) :=
  Iff.rfl

/-- **THEOREM**. With no lock, selection still gives molecule `0`. -/
theorem seedSelect_bot : seedSelect ⊥ = {0} := by
  ext m
  fin_cases m <;> simp [mem_seedSelect]

/-- **THEOREM**. With no molecule, maintenance holds no lock. -/
theorem seedMaintain_bot : seedMaintain ⊥ = ⊥ := by
  ext ℓ
  fin_cases ℓ <;> simp [mem_seedMaintain]

/-- **THEOREM**. Selection gives the closed repertoire `{0, 1}` exactly from a lock set that
already holds lock `0`. -/
theorem seedSelect_eq_full (X : Set (Fin 2)) : seedSelect X = {0, 1} ↔ (0 : Fin 2) ∈ X := by
  constructor
  · intro h
    have h1 : (1 : Fin 2) ∈ seedSelect X := by
      rw [h]
      simp
    rcases (mem_seedSelect X 1).mp h1 with h10 | ⟨_, h0⟩
    · simp at h10
    · exact h0
  · intro h0
    ext m
    fin_cases m <;> simp [mem_seedSelect, h0]

/-- **THEOREM**. Maintenance gives the closed lock set `{0, 1}` exactly from a repertoire that
already holds molecule `1`. -/
theorem seedMaintain_eq_full (S : Set (Fin 2)) : seedMaintain S = {0, 1} ↔ (1 : Fin 2) ∈ S := by
  constructor
  · intro h
    have h1 : (1 : Fin 2) ∈ seedMaintain S := by
      rw [h]
      simp
    simpa [mem_seedMaintain] using h1
  · intro h1
    have hne : S.Nonempty := ⟨1, h1⟩
    ext ℓ
    fin_cases ℓ <;> simp [mem_seedMaintain, hne, h1]

/-- **THEOREM**. One round trip from no locks holds lock `0`. -/
theorem seed_roundTrip_bot : seed.roundTrip ⊥ = {0} := by
  rw [LockSystem.roundTrip_apply, seed_select, seedSelect_bot, seed_maintain]
  ext ℓ
  fin_cases ℓ <;> simp [mem_seedMaintain]

/-- **THEOREM**. A second round trip holds both locks. -/
theorem seed_roundTrip_zero : seed.roundTrip {0} = {0, 1} := by
  rw [LockSystem.roundTrip_apply, seed_select, seed_maintain, (seedSelect_eq_full _).mpr (by simp),
    (seedMaintain_eq_full _).mpr (by simp)]

/-- **THEOREM**. Both locks together are closed. -/
theorem seed_roundTrip_full : seed.roundTrip {0, 1} = {0, 1} := by
  rw [LockSystem.roundTrip_apply, seed_select, seed_maintain, (seedSelect_eq_full _).mpr (by simp),
    (seedMaintain_eq_full _).mpr (by simp)]

/-- **THEOREM**. Two round trips from no locks give both locks. -/
theorem seed_roundTrip_two : seed.roundTrip^[2] ⊥ = {0, 1} := by
  show seed.roundTrip (seed.roundTrip ⊥) = {0, 1}
  rw [seed_roundTrip_bot, seed_roundTrip_zero]

/-- **THEOREM**. The closed lock set is the least fixed point of the round trip. -/
theorem seed_lfp : seed.roundTrip.lfp = {0, 1} := by
  have h3 : seed.roundTrip^[3] ⊥ = {0, 1} := by
    rw [Function.iterate_succ_apply']
    rw [seed_roundTrip_two, seed_roundTrip_full]
  have h := LockSystem.lfp_eq_of_iterate_bot_eq seed.roundTrip (k := 2)
    (seed_roundTrip_two.trans h3.symm)
  rw [h, seed_roundTrip_two]

/-- **THEOREM**. `({0, 1}, {0, 1})` is a closed pair. -/
theorem seed_closedPair : seed.select {0, 1} = {0, 1} ∧ seed.maintain {0, 1} = {0, 1} :=
  ⟨(seedSelect_eq_full _).mpr (by simp), (seedMaintain_eq_full _).mpr (by simp)⟩

/-- **THEOREM**. `{0, 1}` and `{0}` differ, and `{0}` is not empty. -/
private theorem full_ne_singleton_zero : ({0, 1} : Set (Fin 2)) ≠ {0} := by
  intro h
  have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
  rw [h] at h1
  simp at h1

private theorem singleton_zero_ne_bot : ({0} : Set (Fin 2)) ≠ ⊥ := by
  intro h
  have h0 : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := by simp
  rw [h] at h0
  simp at h0

/-- **THEOREM**. Strictly more than its parts. Neither map alone takes `⊥` to its half of the
closed pair. The empty lock set and the single lock `0` are not closed. The round trip from `⊥`
reaches the closed lock set in two steps, and it is the least fixed point. -/
theorem seed_more_than_its_parts :
    seed.select ⊥ ≠ seed.select seed.roundTrip.lfp ∧
      seed.maintain ⊥ ≠ seed.roundTrip.lfp ∧
      seed.roundTrip.lfp ≠ ⊥ ∧
      ¬ IsFixedPt seed.roundTrip ⊥ ∧
      ¬ IsFixedPt seed.roundTrip {0} ∧
      seed.roundTrip^[2] ⊥ = seed.roundTrip.lfp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [seed_select, seedSelect_bot, seed_lfp, seed_select, (seedSelect_eq_full _).mpr (by simp)]
    exact full_ne_singleton_zero.symm
  · rw [seed_maintain, seedMaintain_bot, seed_lfp]
    intro h
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
    rw [← h] at h1
    simp at h1
  · rw [seed_lfp]
    intro h
    have h1 : (1 : Fin 2) ∈ ({0, 1} : Set (Fin 2)) := by simp
    rw [h] at h1
    simp at h1
  · rw [IsFixedPt, seed_roundTrip_bot]
    exact singleton_zero_ne_bot
  · rw [IsFixedPt, seed_roundTrip_zero]
    intro h
    exact full_ne_singleton_zero h
  · rw [seed_lfp]
    exact seed_roundTrip_two

end Unification.LockClosure
