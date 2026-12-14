import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Order.Preorder.Chain
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.PiNat
import Unification.CodesFromCollisions

/-!
# Code-Layer Geometry: Discarded vs. Inherited Codes and Tree Structure

Two systems can both carry an unrecorded state too large for any finite record and still differ in
what the record does next: discarding each cycle's code caps the number of distinguishable
histories at the alphabet size, whereas inheriting and appending codes yields exponential growth
and a tree geometry of code words and infinite code sequences.

## Main results

For finite types `Omega` (states) and `M` (codes) with observation map `obs : Omega → M`:

1. **Discarded code (`discardedRecords_eq_codeImage`, `card_discardedRecords_le`):**
   for a length-`(n + 1)` state history `s : Fin (n + 1) → Omega`, keeping only the final code
   `obs (s (Fin.last n))` produces the realized image `codeImage obs`, so the number of distinct
   records over all histories is at most `Fintype.card M` for every `n`.
2. **Inherited code (`card_inheritedRecords_eq`, `card_inheritedRecords_eq_pow_of_surjective`):**
   keeping and appending every cycle's code (`fun i => obs (s i) : Fin (n + 1) → M`) yields
   `(codeImage obs).card ^ (n + 1)` distinct records, and exactly `(Fintype.card M) ^ (n + 1)`
   when `obs` is surjective.
3. **Growth (`card_inheritedRecords_lt_succ`, `card_inheritedRecords_strictMono`,
   `card_discardedRecords_lt_inheritedRecords`):**
   when `2 ≤ Fintype.card M` and `obs` is surjective, the inherited record count grows strictly at
   every additional cycle (`n` to `n + 1`), and for every `1 ≤ n` it strictly exceeds the
   discarded-code record count.
4. **Counting form of the split of uncertainty (`card_omega_eq_sum_collisionClass`,
   `card_omega_eq_card_codeImage_mul`, `card_omega_eq_card_codePartition_mul`):**
   `Fintype.card Omega` equals the sum over `m ∈ codeImage obs` of `(collisionClass obs m).card`;
   consequently, if every nonempty collision class has the same size `c`, then
   `Fintype.card Omega = (codeImage obs).card * c`.
5. **Tree geometry of codes (`codeSeqMetricSpace`, `codeSeq_dist_triangle_nonarch`,
   `codeSeq_dist_le_iff_agree`, `codeSeq_cylinder_eq_or_disjoint`,
   `codeSeq_totallyDisconnectedSpace`):**
   on infinite code sequences `ℕ → M` over a discrete alphabet `M`, the `PiNat` distance satisfies
   the strong triangle inequality `dist a c ≤ max (dist a b) (dist b c)`, two sequences lie within
   `(1 / 2) ^ n` if and only if their first `n` codes agree, and `ℕ → M` is a totally disconnected
   space.
6. **Prefix order (`prefixPartialOrder`, `isPrefix_isPartialOrder`,
   `isPrefix_comparable_of_isPrefix`, `isChain_prefixes`):**
   on finite code words `List M`, `List.IsPrefix` is a partial order in which the prefixes of any
   word form a chain (any two prefixes of the same word are comparable).

**THESIS.** A stirred fluid is read by nothing, so it is the discarded-code case: each cycle leaves
no cumulative record, and the count of distinguishable outcomes stays bounded by the single-step
alphabet. A living system reads and re-uses its marks, so it is the inherited-code case: each cycle
appends to prior marks, the count of distinguishable histories grows with every cycle, and the
code layer carries the tree geometry of item 5. Both systems share the same unrecorded state; the
difference lies in that tree of inherited codes, and nothing here proves that either system is
infinite-dimensional. When a system uses a code to steer, the thermodynamic gain is bounded by the
information the code holds about the state (see `FeedbackBound.lean`).
-/

namespace Unification.CodeLayerGeometry

open Finset
open Unification.CodesFromCollisions
open scoped BigOperators

/-! ## Part 1: Discarded Code vs. Inherited Code and Cycle Growth -/

section RecordCounting

variable {Omega M : Type*} [Fintype Omega] [DecidableEq Omega] [Fintype M] [DecidableEq M]

/-- Discarded-code record of a length-`(n + 1)` state history `s : Fin (n + 1) → Omega`:
only the code symbol produced at the final step `Fin.last n` is retained. -/
def discardedRecord (obs : Omega → M) (n : ℕ) (s : Fin (n + 1) → Omega) : M :=
  obs (s (Fin.last n))

/-- The finite set of distinct discarded-code records attained over all histories of length
`n + 1`. -/
def discardedRecords (obs : Omega → M) (n : ℕ) : Finset M :=
  Finset.univ.image (discardedRecord obs n)

omit [DecidableEq Omega] [Fintype M] in
/-- For every `n`, the set of attained discarded-code records equals the single-step code image
`codeImage obs`. -/
theorem discardedRecords_eq_codeImage (obs : Omega → M) (n : ℕ) :
    discardedRecords obs n = codeImage obs := by
  ext m
  simp only [discardedRecords, discardedRecord, Finset.mem_image, Finset.mem_univ, true_and,
    mem_codeImage]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s (Fin.last n), hs⟩
  · rintro ⟨w, hw⟩
    exact ⟨fun _ => w, hw⟩

omit [DecidableEq Omega] [Fintype M] in
/-- For every `n`, the number of distinct discarded-code records equals `(codeImage obs).card`. -/
theorem card_discardedRecords_eq (obs : Omega → M) (n : ℕ) :
    (discardedRecords obs n).card = (codeImage obs).card := by
  rw [discardedRecords_eq_codeImage]

omit [DecidableEq Omega] in
/-- **Item 1 (Discarded code):** for every `n`, the number of distinct discarded-code records
over all histories `s : Fin (n + 1) → Omega` is at most `Fintype.card M`. -/
theorem card_discardedRecords_le (obs : Omega → M) (n : ℕ) :
    (discardedRecords obs n).card ≤ Fintype.card M := by
  rw [card_discardedRecords_eq]
  exact Finset.card_le_univ _

/-- Inherited-code record of a length-`(n + 1)` state history `s : Fin (n + 1) → Omega`:
every cycle's code symbol is kept and appended to the previous codes. -/
def inheritedRecord (obs : Omega → M) (n : ℕ) (s : Fin (n + 1) → Omega) : Fin (n + 1) → M :=
  fun i => obs (s i)

/-- The finite set of distinct inherited-code records attained over all histories of length
`n + 1`. -/
def inheritedRecords (obs : Omega → M) (n : ℕ) : Finset (Fin (n + 1) → M) :=
  Finset.univ.image (inheritedRecord obs n)

omit [Fintype Omega] [DecidableEq Omega] [Fintype M] [DecidableEq M] in
/-- If `obs : Omega → M` is surjective, then `inheritedRecord obs n` is surjective onto
`Fin (n + 1) → M`. -/
theorem inheritedRecord_surjective {obs : Omega → M} (hSurj : Function.Surjective obs) (n : ℕ) :
    Function.Surjective (inheritedRecord obs n) := by
  intro w
  refine ⟨fun i => Classical.choose (hSurj (w i)), ?_⟩
  funext i
  exact Classical.choose_spec (hSurj (w i))

omit [DecidableEq Omega] [Fintype M] in
/-- The set of distinct inherited-code records of length `n + 1` consists precisely of all
length-`(n + 1)` sequences taking values in `codeImage obs`. -/
theorem inheritedRecords_eq_piFinset (obs : Omega → M) (n : ℕ) :
    inheritedRecords obs n = Fintype.piFinset (fun _ : Fin (n + 1) => codeImage obs) := by
  ext w
  simp only [inheritedRecords, Finset.mem_image, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, mem_codeImage]
  constructor
  · rintro ⟨s, rfl⟩ i
    exact ⟨s i, rfl⟩
  · intro hw
    refine ⟨fun i => Classical.choose (hw i), ?_⟩
    funext i
    exact Classical.choose_spec (hw i)

omit [DecidableEq Omega] [Fintype M] in
/-- For any observation map `obs : Omega → M`, the number of distinct inherited-code records
of length `n + 1` is `(codeImage obs).card ^ (n + 1)`. -/
theorem card_inheritedRecords_eq (obs : Omega → M) (n : ℕ) :
    (inheritedRecords obs n).card = (codeImage obs).card ^ (n + 1) := by
  rw [inheritedRecords_eq_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

omit [DecidableEq Omega] in
/-- **Item 2 (Inherited code):** if `obs : Omega → M` is surjective, the number of distinct
inherited-code records over all histories `s : Fin (n + 1) → Omega` is exactly
`(Fintype.card M) ^ (n + 1)`. -/
theorem card_inheritedRecords_eq_pow_of_surjective {obs : Omega → M}
    (hSurj : Function.Surjective obs) (n : ℕ) :
    (inheritedRecords obs n).card = Fintype.card M ^ (n + 1) := by
  have hImg : codeImage obs = Finset.univ := by
    ext m
    simp only [mem_codeImage, Finset.mem_univ, iff_true]
    exact hSurj m
  rw [card_inheritedRecords_eq, hImg, Finset.card_univ]

omit [DecidableEq Omega] in
/-- **Item 3a (Cycle-to-cycle growth):** if `2 ≤ Fintype.card M` and `obs` is surjective, the
inherited-code record count strictly increases with each additional cycle. -/
theorem card_inheritedRecords_lt_succ {obs : Omega → M}
    (hM : 2 ≤ Fintype.card M) (hSurj : Function.Surjective obs) (n : ℕ) :
    (inheritedRecords obs n).card < (inheritedRecords obs (n + 1)).card := by
  rw [card_inheritedRecords_eq_pow_of_surjective hSurj n,
    card_inheritedRecords_eq_pow_of_surjective hSurj (n + 1)]
  exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self (n + 1))

omit [DecidableEq Omega] in
/-- If `2 ≤ Fintype.card M` and `obs` is surjective, the inherited-code record count is strictly
increasing as a function of the cycle index `n`. -/
theorem card_inheritedRecords_strictMono {obs : Omega → M}
    (hM : 2 ≤ Fintype.card M) (hSurj : Function.Surjective obs) :
    StrictMono (fun n => (inheritedRecords obs n).card) :=
  strictMono_nat_of_lt_succ (card_inheritedRecords_lt_succ hM hSurj)

omit [DecidableEq Omega] in
/-- **Item 3b (Inherited strictly exceeds discarded for `1 ≤ n`):** if `2 ≤ Fintype.card M`
and `obs` is surjective, then for every `1 ≤ n`, the inherited-code record count strictly exceeds
the discarded-code record count. -/
theorem card_discardedRecords_lt_inheritedRecords {obs : Omega → M}
    (hM : 2 ≤ Fintype.card M) (hSurj : Function.Surjective obs) {n : ℕ} (hn : 1 ≤ n) :
    (discardedRecords obs n).card < (inheritedRecords obs n).card := by
  have hDisc : (discardedRecords obs n).card ≤ Fintype.card M :=
    card_discardedRecords_le obs n
  have hPow : Fintype.card M < Fintype.card M ^ (n + 1) := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < Fintype.card M) (by omega : 1 < n + 1)
  rw [card_inheritedRecords_eq_pow_of_surjective hSurj n]
  exact lt_of_le_of_lt hDisc hPow

end RecordCounting

/-! ## Part 2: Counting Form of the Split of Uncertainty -/

section UncertaintySplitCounting

variable {Omega M : Type*} [Fintype Omega] [DecidableEq Omega] [Fintype M] [DecidableEq M]

omit [Fintype M] in
/-- **Item 4a (Counting form of the split of uncertainty):** `Fintype.card Omega` equals the sum
over realized code symbols `m ∈ codeImage obs` of the cardinality of `collisionClass obs m`. -/
theorem card_omega_eq_sum_collisionClass (obs : Omega → M) :
    Fintype.card Omega = ∑ m ∈ codeImage obs, (collisionClass obs m).card :=
  (codePartition_isPartition obs).2.2.2.symm

omit [Fintype M] in
/-- **Item 4b (Uniform-fiber consequence):** if every nonempty collision class of `obs` has the
same cardinality `c`, then `Fintype.card Omega = (codeImage obs).card * c`. -/
theorem card_omega_eq_card_codeImage_mul (obs : Omega → M) (c : ℕ)
    (hConst : ∀ m : M, (collisionClass obs m).Nonempty → (collisionClass obs m).card = c) :
    Fintype.card Omega = (codeImage obs).card * c := by
  rw [card_omega_eq_sum_collisionClass obs]
  have hEq : ∀ m ∈ codeImage obs, (collisionClass obs m).card = c := fun m hm =>
    hConst m ((collisionClass_nonempty_iff obs m).mpr hm)
  rw [Finset.sum_congr rfl hEq, Finset.sum_const, smul_eq_mul]

omit [Fintype M] in
/-- Partition form of `card_omega_eq_card_codeImage_mul`: if every class in `codePartition obs`
has size `c`, then `Fintype.card Omega = (codePartition obs).card * c`. -/
theorem card_omega_eq_card_codePartition_mul (obs : Omega → M) (c : ℕ)
    (hConst : ∀ s ∈ codePartition obs, s.card = c) :
    Fintype.card Omega = (codePartition obs).card * c := by
  have hPartCard : (codePartition obs).card = (codeImage obs).card :=
    Finset.card_image_of_injOn (collisionClass_injOn_codeImage obs)
  rw [hPartCard]
  refine card_omega_eq_card_codeImage_mul obs c fun m hm => ?_
  exact hConst (collisionClass obs m)
    (Finset.mem_image_of_mem (collisionClass obs) ((collisionClass_nonempty_iff obs m).mp hm))

end UncertaintySplitCounting

/-! ## Part 3: Tree Geometry of Infinite Code Sequences -/

section CodeTreeGeometry

variable {M : Type*}

/-- The `PiNat` metric space structure on infinite code sequences `ℕ → M` over a discrete
alphabet `M`, compatible with the product topology. -/
@[instance_reducible]
noncomputable def codeSeqMetricSpace [TopologicalSpace M] [DiscreteTopology M] :
    MetricSpace (ℕ → M) :=
  PiNat.metricSpace (E := fun _ : ℕ => M)

attribute [local instance] PiNat.dist

/-- **Item 5a (Strong triangle inequality):** on infinite code sequences `ℕ → M`, the `PiNat`
distance satisfies the ultrametric inequality `dist a c ≤ max (dist a b) (dist b c)`. -/
theorem codeSeq_dist_triangle_nonarch (a b c : ℕ → M) :
    dist a c ≤ max (dist a b) (dist b c) :=
  PiNat.dist_triangle_nonarch a b c

/-- **Item 5b (Cylinder-distance characterization):** two infinite code sequences lie within
`PiNat` distance `(1 / 2) ^ n` if and only if their first `n` codes agree. -/
theorem codeSeq_dist_le_iff_agree (a b : ℕ → M) (n : ℕ) :
    dist a b ≤ (1 / 2 : ℝ) ^ n ↔ ∀ i < n, a i = b i := by
  rw [← PiNat.mem_cylinder_iff_dist_le, PiNat.mem_cylinder_iff]

/-- Any two length-`n` cylinders (closed balls of radius `(1 / 2) ^ n`) in `ℕ → M` are either
identical or disjoint. -/
theorem codeSeq_cylinder_eq_or_disjoint (a b : ℕ → M) (n : ℕ) :
    PiNat.cylinder a n = PiNat.cylinder b n ∨ Disjoint (PiNat.cylinder a n) (PiNat.cylinder b n) := by
  by_cases h : a ∈ PiNat.cylinder b n
  · exact Or.inl (PiNat.mem_cylinder_iff_eq.mp h)
  · refine Or.inr (Set.disjoint_left.mpr fun z hza hzb => h ?_)
    intro i hi
    exact (hza i hi).symm.trans (hzb i hi)

/-- **Item 5c (Total disconnectedness):** for any discrete alphabet `M`, the product space
`ℕ → M` of infinite code sequences is totally disconnected. -/
theorem codeSeq_totallyDisconnectedSpace [TopologicalSpace M] [DiscreteTopology M] :
    TotallyDisconnectedSpace (ℕ → M) :=
  inferInstance

end CodeTreeGeometry

/-! ## Part 4: Prefix Partial Order on Finite Code Words -/

section PrefixOrder

variable {M : Type*}

/-- **Item 6a (`PartialOrder` on finite code words):** `List.IsPrefix` (`<+:`) defines a partial
order on `List M` (kept as an explicit definition rather than a global instance so it does not
conflict with other orders on lists). -/
@[instance_reducible]
def prefixPartialOrder (M : Type*) : PartialOrder (List M) where
  le := List.IsPrefix
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ h₁ h₂ := h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

/-- `List.IsPrefix` is a partial order relation (`IsPartialOrder`) on `List M`. -/
theorem isPrefix_isPartialOrder (M : Type*) : IsPartialOrder (List M) List.IsPrefix :=
  inferInstance

/-- **Item 6b (Comparability of prefixes of a word):** any two prefixes of the same finite code
word `w : List M` are comparable under `List.IsPrefix`. -/
theorem isPrefix_comparable_of_isPrefix {u v w : List M}
    (hu : u <+: w) (hv : v <+: w) : u <+: v ∨ v <+: u := by
  induction u generalizing v w with
  | nil => exact Or.inl List.nil_prefix
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr List.nil_prefix
    | cons b v =>
      cases w with
      | nil =>
        rcases hu with ⟨r, hr⟩
        cases hr
      | cons c w =>
        rcases hu with ⟨ru, hru⟩
        rcases hv with ⟨rv, hrv⟩
        simp only [List.cons_append, List.cons.injEq] at hru hrv
        rcases hru with ⟨rfl, hru'⟩
        rcases hrv with ⟨rfl, hrv'⟩
        rcases ih ⟨ru, hru'⟩ ⟨rv, hrv'⟩ with h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

/-- **Item 6c (Prefix chains):** the set of prefixes of any finite code word `w : List M` forms
a chain under `List.IsPrefix`. -/
theorem isChain_prefixes (w : List M) :
    IsChain List.IsPrefix { u : List M | u <+: w } :=
  fun _ hu _ hv _ => isPrefix_comparable_of_isPrefix hu hv

end PrefixOrder

end Unification.CodeLayerGeometry
