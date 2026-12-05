import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.NatCard
import Unification.CollisionDimension
import Unification.DataProcessingCount
import Unification.DimensionalPulse
import Unification.FixedSector
import Unification.NoReentry
import Unification.PulseSectors

/-!
# Structure before the clock

In the pulse ontology, the bulk's fixed structure does not depend on the tick count;
the clock is made by records, and what a record can hold after `n` ticks is capped by a
record budget. Consequently, an "age" inferred from how much structure a record displays
at tick `n` is a lower bound on record lag, not a measure of how long the structure took
to build.

1. **Record budget (`record_capacity_bound`)**: a record channel with finite per-tick
   alphabets `Alphabet i` bounded by `b i` (constant `b₀ ≥ 2`, or a monotone per-tick
   budget `b i` growing with horizon area) distinguishes at most `capacity b n = ∏ i < n, b i`
   classes after `n` ticks (`b₀ ^ n` in the constant case). Reuses `DimensionalPulse.Pulse`.
2. **Fixed upstream structure and record lag (`first_full_record_lag`,
   `first_full_record_lag_const`, `exists_full_record_at_lag`)**: an upstream law
   `struct : S → C` of a bulk (`FixedSector.Bulk.IsLaw`) with `K` distinguishable classes
   is invariant across all bulk changes and independent of tick `n`. It can be fully
   registered only once `capacity b n ≥ K` (at or after `recordLag b hb K`, which equals
   `CollisionDimension.minDim K b₀ hb₀ = ⌈log K / log b₀⌉₊` in the constant-budget case);
   before that tick every record merges distinct classes and every readout of `struct` is a
   strict coarse-graining. The bound is sharp (`exists_full_record_at_lag`).
3. **Monotonic refinement and schedule-independent stabilisation
   (`records_refine_to_fixed`, `exists_stabilization_tick_of_pointwise_sep`)**: cumulative
   records form a `NoReentry.ScaleFiltration` over `OrderDual ℕ` whose collision codes
   refine monotonically and whose class counts grow monotonically. Any two schedules reading
   the same fixed upstream structure that eventually separate its classes stabilise on the
   exact same equivalence relation (`Setoid.ker struct`) and canonically equivalent quotients,
   regardless of schedule order or per-tick budget.
4. **Contrast model: tick-built structure (`GrownStructure`, `records_do_not_date_structure`,
   `inferred_age_is_record_lag`)**: in a grown model where the structure itself starts with
   at most `1` class and adds at most `g` classes per tick, `n` ticks produce at most
   `1 + n * g` classes. Yet any upstream structure with a finite-budget readout admits a
   grown model yielding the exact same record sequence up to the lag `L`, so records alone
   do not date when the structure formed. Inferring "built in `n` ticks" from a record at
   tick `n` is unsound when structure is upstream: observed complexity bounds the record
   lag, whereas a slow grown model (`1 + n * g < K`) cannot match full registration at the
   lag at all.
5. **Maturity at first record (`mature_at_first_record`,
   `example_mature_vs_evolving_relations`)**: in the upstream model, at the first tick `N`
   that fully registers `struct`, every relation among the `K` classes (every law on them)
   descends uniquely and is already isomorphic to its form at every later tick `m ≥ N`.
   In a grown model, relations among the `K` classes can still change after first full
   registration (even up to arbitrary relabelling).

Concrete small examples on `Fin 4 × Bool` (reusing `FixedSector.prodBulk` and
`FixedSector.Flip`) and `Fin 6` witness every claim in sections 2–5 so nothing is vacuous.
-/

namespace Unification.StructureBeforeClock

open Unification.CollisionDimension
open Unification.DimensionalPulse
open Unification.FixedSector
open Unification.NoReentry
open Unification.PulseSectors
open scoped BigOperators

/-! ## 1. Record budget and cumulative channel capacity -/

section RecordBudget

/-- Cumulative record capacity after `n` ticks when tick `i` has budget `b i`:
the product `∏ i ∈ Finset.range n, b i`. At `n = 0` (before any tick), capacity is `1`. -/
def capacity (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, b i

@[simp] theorem capacity_zero (b : ℕ → ℕ) : capacity b 0 = 1 := by
  simp [capacity]

@[simp] theorem capacity_succ (b : ℕ → ℕ) (n : ℕ) :
    capacity b (n + 1) = capacity b n * b n := by
  simp [capacity, Finset.prod_range_succ]

/-- For a constant per-tick budget `b₀`, cumulative capacity after `n` ticks is `b₀ ^ n`. -/
theorem capacity_const (b₀ n : ℕ) : capacity (fun _ => b₀) n = b₀ ^ n := by
  simp [capacity]

/-- Whenever every tick admits at least one reading (`1 ≤ b i`), capacity is positive. -/
theorem capacity_pos {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i) (n : ℕ) : 0 < capacity b n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [capacity_succ]
    exact Nat.mul_pos ih (hb k)

/-- Whenever `1 ≤ b i` for all `i`, cumulative capacity is monotone non-decreasing in `n`. -/
theorem capacity_mono {b : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i) : Monotone (capacity b) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [capacity_succ]
  exact Nat.le_mul_of_pos_right (capacity b n) (hb n)

/-- Whenever every tick offers at least two readings (`2 ≤ b i`), cumulative capacity is
strictly increasing in `n`. -/
theorem capacity_strictMono {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) : StrictMono (capacity b) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [capacity_succ]
  have hpos : 0 < capacity b n := capacity_pos (fun i => le_trans (by decide) (hb i)) n
  have hlt : 1 < b n := lt_of_lt_of_le (by decide) (hb n)
  exact lt_mul_of_one_lt_right hpos hlt

/-- Lower-bounding per-tick budgets lower-bounds cumulative capacity. -/
theorem capacity_le_capacity {b₁ b₂ : ℕ → ℕ} (h : ∀ i, b₁ i ≤ b₂ i) (n : ℕ) :
    capacity b₁ n ≤ capacity b₂ n :=
  Finset.prod_le_prod fun i _ => h i

/-- A uniform lower bound `b₀ ≤ b i` implies `b₀ ^ n ≤ capacity b n`. -/
theorem pow_le_capacity {b : ℕ → ℕ} {b₀ : ℕ} (h : ∀ i, b₀ ≤ b i) (n : ℕ) :
    b₀ ^ n ≤ capacity b n := by
  rw [← capacity_const]
  exact capacity_le_capacity h n

/-- For a monotone budget `b` (for example, growing with horizon area), the cumulative
capacity after `n` ticks is bracketed between `(b 0) ^ n` and `(b n) ^ n`. -/
theorem capacity_bounds_of_mono {b : ℕ → ℕ} (hmono : Monotone b) (n : ℕ) :
    (b 0) ^ n ≤ capacity b n ∧ capacity b n ≤ (b n) ^ n := by
  refine ⟨pow_le_capacity (fun i => hmono (Nat.zero_le i)) n, ?_⟩
  rw [← capacity_const]
  exact Finset.prod_le_prod fun i hi => hmono (le_of_lt (Finset.mem_range.mp hi))

/-- When every tick has budget `b i ≥ 2`, cumulative capacity grows at least as fast as `2 ^ n`
and therefore eventually reaches any finite target `K`. -/
theorem exists_capacity_ge {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) (K : ℕ) :
    ∃ n : ℕ, K ≤ capacity b n := by
  refine ⟨K, ?_⟩
  exact le_trans (Nat.lt_pow_self (by decide : 1 < 2)).le (pow_le_capacity hb K)

/-- The cumulative record after `n` ticks of a per-tick readout `read`: the tuple of readings
collected on ticks `0, 1, ..., n - 1`. -/
def prefixRecord {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) (n : ℕ) (s : S) : (i : Fin n) → Alphabet i.val :=
  fun i => read i.val s

/-- View the `n`-tick cumulative record as a `DimensionalPulse.Pulse` via `Pulse.ofCollapse`. -/
def recordPulse {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) (n : ℕ) :
    Pulse S S ((i : Fin n) → Alphabet i.val) :=
  Pulse.ofCollapse (prefixRecord read n)

/-- The collision code (equivalence relation on states) induced by the `n`-tick cumulative record:
two states belong to the same class iff their first `n` readings agree. -/
def recordCode {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) (n : ℕ) : Setoid S :=
  (recordPulse read n).code

theorem recordCode_iff {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) (n : ℕ) {s₁ s₂ : S} :
    recordCode read n s₁ s₂ ↔ ∀ i : Fin n, read i.val s₁ = read i.val s₂ := by
  change prefixRecord read n s₁ = prefixRecord read n s₂ ↔ _
  exact funext_iff

/-- Exact cardinality of the `n`-tick record space `(i : Fin n) → Alphabet i.val`. -/
theorem card_prefixSpace {Alphabet : ℕ → Type*} [∀ i, Finite (Alphabet i)] (n : ℕ) :
    Nat.card ((i : Fin n) → Alphabet i.val) = capacity (fun i => Nat.card (Alphabet i)) n := by
  classical
  have : ∀ i, Fintype (Alphabet i) := fun i => Fintype.ofFinite (Alphabet i)
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [capacity, Nat.card_eq_fintype_card]
  exact Fin.prod_univ_eq_prod_range (fun i => Fintype.card (Alphabet i)) n

/-- **Record capacity bound (`record_capacity_bound`)**: if tick `i` has at most `b i`
distinguishable readings (`Nat.card (Alphabet i) ≤ b i`), then after `n` ticks the cumulative
record distinguishes at most `capacity b n = ∏ i < n, b i` classes (both as quotient classes of
`recordCode` and as attained records in `Set.range (prefixRecord read n)`). -/
theorem record_capacity_bound {S : Type*} {Alphabet : ℕ → Type*} [∀ i, Finite (Alphabet i)]
    (b : ℕ → ℕ) (hcap : ∀ i, Nat.card (Alphabet i) ≤ b i)
    (read : (i : ℕ) → S → Alphabet i) (n : ℕ) :
    Nat.card (Quotient (recordCode read n)) ≤ capacity b n ∧
      Nat.card (Set.range (prefixRecord read n)) ≤ capacity b n := by
  have hcod : Nat.card ((i : Fin n) → Alphabet i.val) ≤ capacity b n := by
    rw [card_prefixSpace]
    exact capacity_le_capacity hcap n
  have hquot : Nat.card (Quotient (recordCode read n)) ≤ capacity b n :=
    le_trans (recordPulse read n).code_card_le hcod
  have hrange : Nat.card (Set.range (prefixRecord read n)) =
      Nat.card (Quotient (recordCode read n)) :=
    (Nat.card_congr (recordPulse read n).code_of_collapse).symm
  exact ⟨hquot, hrange.le.trans hquot⟩

/-- Constant-budget specialization of `record_capacity_bound`: with at most `b₀` readings per
tick, `n` ticks distinguish at most `b₀ ^ n` classes. -/
theorem record_capacity_bound_const {S : Type*} {Alphabet : ℕ → Type*} [∀ i, Finite (Alphabet i)]
    (b₀ : ℕ) (hcap : ∀ i, Nat.card (Alphabet i) ≤ b₀)
    (read : (i : ℕ) → S → Alphabet i) (n : ℕ) :
    Nat.card (Quotient (recordCode read n)) ≤ b₀ ^ n ∧
      Nat.card (Set.range (prefixRecord read n)) ≤ b₀ ^ n := by
  simpa only [capacity_const] using record_capacity_bound (fun _ => b₀) hcap read n

end RecordBudget

/-! ## 2. Fixed upstream structure and `first_full_record_lag` -/

section FirstFullRecordLag

/-- A record map `r : S → R` fully registers (resolves) an upstream structure `struct : S → C`
when equal records force equal upstream classes. -/
def Resolves {S C R : Type*} (r : S → R) (struct : S → C) : Prop :=
  ∀ s₁ s₂ : S, r s₁ = r s₂ → struct s₁ = struct s₂

/-- Resolving `struct` is equivalent to `Setoid.ker r` refining `Setoid.ker struct`. -/
theorem resolves_iff_ker_le {S C R : Type*} (r : S → R) (struct : S → C) :
    Resolves r struct ↔ Setoid.ker r ≤ Setoid.ker struct :=
  Iff.rfl

/-- Resolving `struct` is equivalent to the existence of a decoder on attained records that
recovers `struct` on every state. -/
theorem resolves_iff_exists_decode {S C R : Type*} (r : S → R) (struct : S → C) :
    Resolves r struct ↔ ∃ decode : Set.range r → C, ∀ s : S, decode ⟨r s, s, rfl⟩ = struct s := by
  constructor
  · intro hres
    classical
    refine ⟨fun y => struct (Classical.choose y.property), fun s => ?_⟩
    exact hres _ s (Classical.choose_spec (⟨s, rfl⟩ : ∃ x, r x = r s))
  · rintro ⟨decode, hdec⟩ s₁ s₂ heq
    have hsub : (⟨r s₁, s₁, rfl⟩ : Set.range r) = ⟨r s₂, s₂, rfl⟩ := Subtype.ext heq
    rw [← hdec s₁, ← hdec s₂, hsub]

/-- A per-tick readout `read` reads an upstream structure `struct : S → C` when every tick
reading factors through `struct` (states in the same upstream class yield identical readings
at every tick). -/
def ReadsStructure {S C : Type*} {Alphabet : ℕ → Type*}
    (struct : S → C) (read : (i : ℕ) → S → Alphabet i) : Prop :=
  ∀ (i : ℕ) (s₁ s₂ : S), struct s₁ = struct s₂ → read i s₁ = read i s₂

/-- If `read` reads `struct`, then every `n`-tick cumulative record is a coarse-graining of
`Setoid.ker struct`. -/
theorem ker_le_recordCode_of_reads {S C : Type*} {Alphabet : ℕ → Type*}
    {struct : S → C} {read : (i : ℕ) → S → Alphabet i}
    (hreads : ReadsStructure struct read) (n : ℕ) :
    Setoid.ker struct ≤ recordCode read n := by
  intro s₁ s₂ hst
  exact (recordCode_iff read n).mpr fun i => hreads i.val s₁ s₂ hst

/-- If `struct` is a law of a bulk `bulk` and `read` reads `struct`, then every `n`-tick
cumulative record is itself a law of `bulk`. -/
theorem prefixRecord_isLaw_of_reads {M S C : Type*} [Monoid M] {Alphabet : ℕ → Type*}
    (bulk : Bulk M S) {struct : S → C} (hstruct : bulk.IsLaw struct)
    {read : (i : ℕ) → S → Alphabet i} (hreads : ReadsStructure struct read) (n : ℕ) :
    bulk.IsLaw (prefixRecord read n) := by
  intro m s
  funext i
  exact hreads i.val (bulk.act m s) s (hstruct m s)

/-- If a record `r : S → R` resolves `struct : S → C`, then its quotient has at least as many
classes as `Set.range struct`. -/
theorem card_range_le_of_resolves {S C R : Type*} [Finite R]
    {r : S → R} {struct : S → C} (hres : Resolves r struct) :
    Nat.card (Set.range struct) ≤ Nat.card (Quotient (Setoid.ker r)) := by
  classical
  let f : Set.range struct → Quotient (Setoid.ker r) :=
    fun y => Quotient.mk (Setoid.ker r) (Classical.choose y.property)
  have hf : Function.Injective f := by
    intro y₁ y₂ heq
    have hr : r (Classical.choose y₁.property) = r (Classical.choose y₂.property) :=
      Quotient.exact heq
    have hs := hres _ _ hr
    rw [Classical.choose_spec y₁.property, Classical.choose_spec y₂.property] at hs
    exact Subtype.ext hs
  have : Finite (Quotient (Setoid.ker r)) :=
    Finite.of_injective (Setoid.kerLift r) (Setoid.kerLift_injective r)
  exact Nat.card_le_card_of_injective f hf

/-- If `read` reads `struct`, then the number of classes distinguished by `prefixRecord read n`
never exceeds the number of upstream classes `Nat.card (Set.range struct)`. -/
theorem recordClassCount_le_structure {S C : Type*} {Alphabet : ℕ → Type*}
    {struct : S → C} [Finite (Set.range struct)] {read : (i : ℕ) → S → Alphabet i}
    (hreads : ReadsStructure struct read) (n : ℕ) :
    Nat.card (Quotient (recordCode read n)) ≤ Nat.card (Set.range struct) := by
  classical
  let g : Set.range struct → Quotient (recordCode read n) :=
    fun y => Quotient.mk (recordCode read n) (Classical.choose y.property)
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨s, rfl⟩ := Quotient.exists_rep q
    refine ⟨⟨struct s, s, rfl⟩, ?_⟩
    apply Quotient.sound
    exact ker_le_recordCode_of_reads hreads n (Classical.choose_spec (⟨s, rfl⟩ : ∃ x, struct x = struct s))
  exact Nat.card_le_card_of_surjective g hg

/-- The record lag for `K` distinguishable classes under per-tick budget `b` (`∀ i, 2 ≤ b i`):
the first tick `n` at which cumulative capacity reaches `K`. -/
def recordLag (b : ℕ → ℕ) (hb : ∀ i, 2 ≤ b i) (K : ℕ) : ℕ :=
  Nat.find (exists_capacity_ge hb K)

/-- At `recordLag b hb K`, cumulative capacity is at least `K`. -/
theorem le_capacity_recordLag {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) (K : ℕ) :
    K ≤ capacity b (recordLag b hb K) :=
  Nat.find_spec (exists_capacity_ge hb K)

/-- Strictly before `recordLag b hb K`, cumulative capacity is strictly less than `K`. -/
theorem capacity_lt_of_lt_recordLag {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) {K n : ℕ}
    (hn : n < recordLag b hb K) :
    capacity b n < K :=
  lt_of_not_ge (Nat.find_min (exists_capacity_ge hb K) hn)

/-- A tick count `n` is at least `recordLag b hb K` if and only if cumulative capacity at `n`
reaches `K`. -/
theorem recordLag_le_iff {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) {K n : ℕ} :
    recordLag b hb K ≤ n ↔ K ≤ capacity b n := by
  constructor
  · intro hle
    exact le_trans (le_capacity_recordLag hb K)
      (capacity_mono (fun i => le_trans (by decide) (hb i)) hle)
  · intro hcap
    exact Nat.find_min' (exists_capacity_ge hb K) hcap

/-- More upstream classes can only increase the record lag. -/
theorem recordLag_mono {b : ℕ → ℕ} (hb : ∀ i, 2 ≤ b i) : Monotone (recordLag b hb) := by
  intro K₁ K₂ hK
  exact (recordLag_le_iff hb).mpr (le_trans hK (le_capacity_recordLag hb K₂))

/-- Higher per-tick budget can only decrease the record lag. -/
theorem recordLag_antitone_budget {b₁ b₂ : ℕ → ℕ}
    (hb₁ : ∀ i, 2 ≤ b₁ i) (hb₂ : ∀ i, 2 ≤ b₂ i) (h : ∀ i, b₁ i ≤ b₂ i) (K : ℕ) :
    recordLag b₂ hb₂ K ≤ recordLag b₁ hb₁ K :=
  (recordLag_le_iff hb₂).mpr (le_trans (le_capacity_recordLag hb₁ K) (capacity_le_capacity h _))

/-- In the constant-budget case `b₀ ≥ 2`, `recordLag` coincides with
`CollisionDimension.minDim`. -/
theorem recordLag_const_eq_minDim (K b₀ : ℕ) (hb₀ : 2 ≤ b₀) :
    recordLag (fun _ => b₀) (fun _ => hb₀) K = minDim K b₀ hb₀ := by
  apply le_antisymm
  · rw [recordLag_le_iff, capacity_const]
    exact le_pow_minDim K hb₀
  · rw [minDim_le_iff hb₀, ← capacity_const]
    exact le_capacity_recordLag (fun _ => hb₀) K

/-- In the constant-budget case `b₀ ≥ 2`, `recordLag` equals `⌈log K / log b₀⌉₊`
(reusing `CollisionDimension.minDim_eq_ceil_log`). -/
theorem recordLag_const_eq_ceil_log (K b₀ : ℕ) (hb₀ : 2 ≤ b₀) :
    recordLag (fun _ => b₀) (fun _ => hb₀) K = ⌈Real.log (K : ℝ) / Real.log (b₀ : ℝ)⌉₊ :=
  (recordLag_const_eq_minDim K b₀ hb₀).trans (minDim_eq_ceil_log K hb₀)

/-- Logarithmic lower bound in the constant-budget case: if `1 ≤ K ≤ b₀ ^ n` with `2 ≤ b₀`,
then `Real.log K / Real.log b₀ ≤ n`. -/
theorem log_div_log_le_of_le_pow {K b₀ n : ℕ} (hb₀ : 2 ≤ b₀) (hK : 1 ≤ K) (h : K ≤ b₀ ^ n) :
    Real.log (K : ℝ) / Real.log (b₀ : ℝ) ≤ (n : ℝ) := by
  have hb₀_gt : (1 : ℝ) < (b₀ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hb₀)
  have hlogb_pos : 0 < Real.log (b₀ : ℝ) := Real.log_pos hb₀_gt
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcast : (K : ℝ) ≤ (b₀ : ℝ) ^ n := by exact_mod_cast h
  have hlog : Real.log (K : ℝ) ≤ (n : ℝ) * Real.log (b₀ : ℝ) := by
    have h1 := Real.log_le_log hK_pos hcast
    rwa [Real.log_pow] at h1
  exact (div_le_iff₀ hlogb_pos).mpr hlog

/-- **First full record lag (`first_full_record_lag`)**:
Let `struct : S → C` be a fixed upstream law of a bulk `bulk : Bulk M S` with `K`
distinguishable classes (`K = Nat.card (Set.range struct)`), observed through a channel with
per-tick alphabets bounded by `b i ≥ 2`. Then:
1. **Upstream tick-independence**: `struct` is invariant along every finite sequence of
   allowed bulk changes (it does not depend on tick `n`).
2. **Lag lower bound at full registration**: if `prefixRecord read n` resolves `struct`,
   then `K ≤ capacity b n` and `recordLag b hb K ≤ n`.
3. **Strict coarse-graining before the lag**: for every tick `n < recordLag b hb K`:
   - `capacity b n < K`,
   - `prefixRecord read n` fails to resolve `struct` (two states in different upstream classes
     share the exact same `n`-tick record),
   - the record distinguishes strictly fewer than `K` classes, and
   - whenever `read` reads `struct`, `recordCode read n` is strictly coarser than
     `Setoid.ker struct`. -/
theorem first_full_record_lag {M S C : Type*} [Monoid M] {Alphabet : ℕ → Type*}
    [∀ i, Finite (Alphabet i)]
    (bulk : Bulk M S) (struct : S → C) (hstruct : bulk.IsLaw struct)
    (b : ℕ → ℕ) (hb : ∀ i, 2 ≤ b i) (hcap : ∀ i, Nat.card (Alphabet i) ≤ b i)
    (read : (i : ℕ) → S → Alphabet i) :
    let K := Nat.card (Set.range struct)
    (∀ (w : List M) (s : S), struct (applySeq bulk w s) = struct s) ∧
    (∀ n : ℕ, Resolves (prefixRecord read n) struct →
      K ≤ capacity b n ∧ recordLag b hb K ≤ n) ∧
    (∀ n : ℕ, n < recordLag b hb K →
      capacity b n < K ∧
      (∃ s₁ s₂ : S, struct s₁ ≠ struct s₂ ∧ prefixRecord read n s₁ = prefixRecord read n s₂) ∧
      Nat.card (Quotient (recordCode read n)) < K ∧
      (ReadsStructure struct read → Setoid.ker struct < recordCode read n)) := by
  dsimp only
  set K := Nat.card (Set.range struct) with hKdef
  refine ⟨fun w s => laws_invariant_within_pulse bulk hstruct w s, ?_, ?_⟩
  · intro n hres
    have hK_le : K ≤ capacity b n :=
      le_trans (card_range_le_of_resolves hres) (record_capacity_bound b hcap read n).1
    exact ⟨hK_le, (recordLag_le_iff hb).mpr hK_le⟩
  · intro n hn
    have hlt : capacity b n < K := capacity_lt_of_lt_recordLag hb hn
    have hcard_lt : Nat.card (Quotient (recordCode read n)) < K :=
      lt_of_le_of_lt (record_capacity_bound b hcap read n).1 hlt
    have hcod_lt : Nat.card ((i : Fin n) → Alphabet i.val) < K := by
      rw [card_prefixSpace]
      exact lt_of_le_of_lt (capacity_le_capacity hcap n) hlt
    classical
    let witness : Set.range struct → S := fun y => Classical.choose y.property
    have hwitness (y : Set.range struct) : struct (witness y) = y.val :=
      Classical.choose_spec y.property
    obtain ⟨y₁, y₂, hne, heq⟩ :=
      Pulse.direct_collapse_merges (fun y : Set.range struct => prefixRecord read n (witness y)) hcod_lt
    have hstruct_ne : struct (witness y₁) ≠ struct (witness y₂) := by
      rw [hwitness y₁, hwitness y₂]
      exact fun h => hne (Subtype.ext h)
    refine ⟨hlt, ⟨witness y₁, witness y₂, hstruct_ne, heq⟩, hcard_lt, ?_⟩
    intro hreads
    refine lt_of_le_of_ne (ker_le_recordCode_of_reads hreads n) ?_
    intro hker_eq
    have hsame : (Setoid.ker struct).r (witness y₁) (witness y₂) := by
      rw [hker_eq]
      exact heq
    exact hstruct_ne hsame

/-- Constant-budget specialization of `first_full_record_lag`: full registration of `K`
upstream classes with constant per-tick budget `b₀ ≥ 2` requires
`n ≥ minDim K b₀ hb₀ = ⌈log K / log b₀⌉₊` (and `n ≥ log K / log b₀` whenever `1 ≤ K`). -/
theorem first_full_record_lag_const {M S C : Type*} [Monoid M] {Alphabet : ℕ → Type*}
    [∀ i, Finite (Alphabet i)]
    (bulk : Bulk M S) (struct : S → C) (hstruct : bulk.IsLaw struct)
    (b₀ : ℕ) (hb₀ : 2 ≤ b₀) (hcap : ∀ i, Nat.card (Alphabet i) ≤ b₀)
    (read : (i : ℕ) → S → Alphabet i) {n : ℕ}
    (hres : Resolves (prefixRecord read n) struct) :
    let K := Nat.card (Set.range struct)
    minDim K b₀ hb₀ ≤ n ∧
      ⌈Real.log (K : ℝ) / Real.log (b₀ : ℝ)⌉₊ ≤ n ∧
      (1 ≤ K → Real.log (K : ℝ) / Real.log (b₀ : ℝ) ≤ (n : ℝ)) := by
  dsimp only
  set K := Nat.card (Set.range struct)
  have hmain := (first_full_record_lag bulk struct hstruct (fun _ => b₀) (fun _ => hb₀) hcap read).2.1 n hres
  have hpow : K ≤ b₀ ^ n := by simpa only [capacity_const] using hmain.1
  have hlag : recordLag (fun _ => b₀) (fun _ => hb₀) K ≤ n := hmain.2
  refine ⟨?_, ?_, fun hK => log_div_log_le_of_le_pow hb₀ hK hpow⟩
  · rwa [recordLag_const_eq_minDim] at hlag
  · rwa [recordLag_const_eq_ceil_log] at hlag

/-- Sharpness of the lag bound: for any upstream structure `struct : S → C` with finitely
many classes (`K = Nat.card (Set.range struct)`) and any budget `b` (`∀ i, 2 ≤ b i`), there
exists a per-tick readout `read : (i : ℕ) → S → Fin (b i)` reading `struct` that achieves
full registration at the exact lag tick `L = recordLag b hb K`. -/
theorem exists_full_record_at_lag {S C : Type*} (struct : S → C) [Finite (Set.range struct)]
    (b : ℕ → ℕ) (hb : ∀ i, 2 ≤ b i) :
    let L := recordLag b hb (Nat.card (Set.range struct))
    ∃ read : (i : ℕ) → S → Fin (b i),
      ReadsStructure struct read ∧
      Resolves (prefixRecord read L) struct := by
  classical
  dsimp only
  set L := recordLag b hb (Nat.card (Set.range struct))
  have : Fintype (Set.range struct) := Fintype.ofFinite (Set.range struct)
  have hcard : Fintype.card (Set.range struct) ≤ Fintype.card ((i : Fin L) → Fin (b i.val)) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range b L, ← Nat.card_eq_fintype_card]
    exact le_capacity_recordLag hb (Nat.card (Set.range struct))
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let zeroFin (i : ℕ) : Fin (b i) := ⟨0, lt_of_lt_of_le (by decide) (hb i)⟩
  let read : (i : ℕ) → S → Fin (b i) := fun i s =>
    if hi : i < L then emb ⟨struct s, s, rfl⟩ ⟨i, hi⟩ else zeroFin i
  refine ⟨read, ?_, ?_⟩
  · intro i s₁ s₂ hst
    dsimp [read]
    split_ifs with hi
    · have hsub : (⟨struct s₁, s₁, rfl⟩ : Set.range struct) = ⟨struct s₂, s₂, rfl⟩ :=
        Subtype.ext hst
      rw [hsub]
    · rfl
  · intro s₁ s₂ heq
    have hemb : emb ⟨struct s₁, s₁, rfl⟩ = emb ⟨struct s₂, s₂, rfl⟩ := by
      funext i
      have hi := congrFun heq i
      simpa [prefixRecord, read, i.isLt] using hi
    exact congrArg Subtype.val (emb.injective hemb)

end FirstFullRecordLag

/-! ## 3. Monotonic refinement and schedule-independent stabilisation -/

section MonotonicRefinement

/-- Prefix restriction from `n` ticks down to `m ≤ n` ticks. -/
def prefixCoarsen {Alphabet : ℕ → Type*} {m n : ℕ} (h : m ≤ n)
    (f : (i : Fin n) → Alphabet i.val) : (i : Fin m) → Alphabet i.val :=
  fun i => f (Fin.castLE h i)

theorem prefixCoarsen_prefixRecord {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) {m n : ℕ} (h : m ≤ n) (s : S) :
    prefixCoarsen h (prefixRecord read n s) = prefixRecord read m s :=
  rfl

/-- View a per-tick readout as a `NoReentry.ScaleFiltration` over `OrderDual ℕ`:
larger `n` is a strictly finer (shorter-wavelength / higher-resolution) scale, and coarser
prefixes factor through finer ones by `prefixCoarsen`. -/
def recordFiltration {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) : ScaleFiltration (OrderDual ℕ) S where
  Q ℓ := (i : Fin (OrderDual.ofDual ℓ)) → Alphabet i.val
  q ℓ := prefixRecord read (OrderDual.ofDual ℓ)
  coarsen h := prefixCoarsen h
  factor _ _ := rfl

/-- Cumulative record codes refine monotonically with tick count (`m ≤ n` implies the
tick-`n` equivalence relation refines the tick-`m` equivalence relation). -/
theorem recordCode_antitone {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) :
    Antitone (recordCode read) := by
  intro m n hmn s₁ s₂ heq
  change prefixRecord read m s₁ = prefixRecord read m s₂
  rw [← prefixCoarsen_prefixRecord read hmn s₁, ← prefixCoarsen_prefixRecord read hmn s₂]
  exact congrArg (prefixCoarsen hmn) heq

/-- Canonical coarsening map between record quotients for `m ≤ n`: sends the tick-`n` class
of `s` to its tick-`m` class. -/
def coarsenQuotient {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) {m n : ℕ} (h : m ≤ n) :
    Quotient (recordCode read n) → Quotient (recordCode read m) :=
  Quotient.lift (Quotient.mk (recordCode read m))
    (fun _ _ heq => Quotient.sound (recordCode_antitone read h heq))

@[simp] theorem coarsenQuotient_mk {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) {m n : ℕ} (h : m ≤ n) (s : S) :
    coarsenQuotient read h (Quotient.mk (recordCode read n) s) =
      Quotient.mk (recordCode read m) s :=
  rfl

theorem coarsenQuotient_surjective {S : Type*} {Alphabet : ℕ → Type*}
    (read : (i : ℕ) → S → Alphabet i) {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (coarsenQuotient read h) := by
  intro q
  obtain ⟨s, rfl⟩ := Quotient.exists_rep q
  exact ⟨Quotient.mk (recordCode read n) s, rfl⟩

/-- The number of distinguished record classes is monotone non-decreasing in tick count `n`. -/
theorem recordClassCount_mono {S : Type*} {Alphabet : ℕ → Type*}
    [∀ i, Finite (Alphabet i)] (read : (i : ℕ) → S → Alphabet i) :
    Monotone (fun n => Nat.card (Quotient (recordCode read n))) := by
  intro m n hmn
  have : Finite (Quotient (recordCode read n)) :=
    Finite.of_injective (Setoid.kerLift (prefixRecord read n))
      (Setoid.kerLift_injective (prefixRecord read n))
  exact Nat.card_le_card_of_surjective (coarsenQuotient read hmn)
    (coarsenQuotient_surjective read hmn)

/-- Once a readout of `struct` resolves `struct` at tick `N`, its collision code equals
`Setoid.ker struct` at every tick `n ≥ N`. -/
theorem recordCode_eq_ker_of_resolves {S C : Type*} {Alphabet : ℕ → Type*}
    {struct : S → C} {read : (i : ℕ) → S → Alphabet i}
    (hreads : ReadsStructure struct read) {N : ℕ}
    (hres : Resolves (prefixRecord read N) struct) {n : ℕ} (hn : N ≤ n) :
    recordCode read n = Setoid.ker struct := by
  apply le_antisymm
  · exact le_trans (recordCode_antitone read hn) ((resolves_iff_ker_le _ _).mp hres)
  · exact ker_le_recordCode_of_reads hreads n

/-- Finite-pair completeness implies a finite stabilisation tick: if `Set.range struct` is
finite, `read` reads `struct`, and every pair of distinct upstream classes is separated at
some tick, then there is a single finite tick `N` by which all classes are resolved. -/
theorem exists_stabilization_tick_of_pointwise_sep {S C : Type*} {Alphabet : ℕ → Type*}
    {struct : S → C} [Finite (Set.range struct)]
    {read : (i : ℕ) → S → Alphabet i}
    (hreads : ReadsStructure struct read)
    (hsep : ∀ s₁ s₂ : S, struct s₁ ≠ struct s₂ → ∃ i : ℕ, read i s₁ ≠ read i s₂) :
    ∃ N : ℕ, Resolves (prefixRecord read N) struct ∧
      ∀ n : ℕ, N ≤ n → recordCode read n = Setoid.ker struct := by
  classical
  have : Fintype (Set.range struct) := Fintype.ofFinite (Set.range struct)
  let witness : Set.range struct → S := fun y => Classical.choose y.property
  have hwitness (y : Set.range struct) : struct (witness y) = y.val :=
    Classical.choose_spec y.property
  let sepTick : Set.range struct × Set.range struct → ℕ := fun p =>
    if h : p.1 = p.2 then 0
    else Nat.find (hsep (witness p.1) (witness p.2) (by
      rw [hwitness p.1, hwitness p.2]
      exact fun heq => h (Subtype.ext heq))) + 1
  let N : ℕ := Finset.univ.sup sepTick
  have hres : Resolves (prefixRecord read N) struct := by
    intro s₁ s₂ heq
    by_contra hne
    let y₁ : Set.range struct := ⟨struct s₁, s₁, rfl⟩
    let y₂ : Set.range struct := ⟨struct s₂, s₂, rfl⟩
    have hyne : y₁ ≠ y₂ := fun h => hne (congrArg Subtype.val h)
    have hex : ∃ i : ℕ, read i (witness y₁) ≠ read i (witness y₂) :=
      hsep (witness y₁) (witness y₂) (by
        rw [hwitness y₁, hwitness y₂]
        exact hne)
    let i₀ : ℕ := Nat.find hex
    have hi₀_ne : read i₀ (witness y₁) ≠ read i₀ (witness y₂) := Nat.find_spec hex
    have hsep_val : sepTick (y₁, y₂) = i₀ + 1 := by
      simp [sepTick, hyne, i₀]
    have hi₀_lt : i₀ < N := by
      have hle : sepTick (y₁, y₂) ≤ N := Finset.le_sup (Finset.mem_univ (y₁, y₂))
      rw [hsep_val] at hle
      exact hle
    have hread_eq : read i₀ s₁ = read i₀ s₂ := (recordCode_iff read N).mp heq ⟨i₀, hi₀_lt⟩
    have hw₁ : read i₀ (witness y₁) = read i₀ s₁ := hreads i₀ (witness y₁) s₁ (hwitness y₁)
    have hw₂ : read i₀ (witness y₂) = read i₀ s₂ := hreads i₀ (witness y₂) s₂ (hwitness y₂)
    exact hi₀_ne (hw₁.trans (hread_eq.trans hw₂.symm))
  exact ⟨N, hres, fun n hn => recordCode_eq_ker_of_resolves hreads hres hn⟩

/-- **Schedule-independent stabilisation (`records_refine_to_fixed`)**:
Given a fixed upstream structure `struct : S → C` and ANY two record schedules `read₁` and
`read₂` (with possibly different per-tick alphabets, budgets, and query orders) that both
read `struct` and resolve `struct` by ticks `N₁` and `N₂` respectively:
1. Each schedule's collision code refines monotonically and its class count is monotone
   non-decreasing (and bounded above by `Nat.card (Set.range struct)`).
2. Each schedule stabilises on `Setoid.ker struct` from its resolution tick onward.
3. **Schedule independence**: for all `n₁ ≥ N₁` and `n₂ ≥ N₂`, the two schedules induce the
   exact same equivalence relation on `S` (`recordCode read₁ n₁ = recordCode read₂ n₂`), and
   there is a canonical bijection between their quotients commuting with state projection. -/
theorem records_refine_to_fixed {S C : Type*} {A₁ A₂ : ℕ → Type*}
    [∀ i, Finite (A₁ i)] [∀ i, Finite (A₂ i)]
    (struct : S → C) [Finite (Set.range struct)]
    (read₁ : (i : ℕ) → S → A₁ i) (hreads₁ : ReadsStructure struct read₁)
    {N₁ : ℕ} (hres₁ : Resolves (prefixRecord read₁ N₁) struct)
    (read₂ : (i : ℕ) → S → A₂ i) (hreads₂ : ReadsStructure struct read₂)
    {N₂ : ℕ} (hres₂ : Resolves (prefixRecord read₂ N₂) struct) :
    (Antitone (recordCode read₁) ∧ Monotone (fun n => Nat.card (Quotient (recordCode read₁ n))) ∧
      ∀ n, Nat.card (Quotient (recordCode read₁ n)) ≤ Nat.card (Set.range struct)) ∧
    (Antitone (recordCode read₂) ∧ Monotone (fun n => Nat.card (Quotient (recordCode read₂ n))) ∧
      ∀ n, Nat.card (Quotient (recordCode read₂ n)) ≤ Nat.card (Set.range struct)) ∧
    (∀ n₁ n₂ : ℕ, N₁ ≤ n₁ → N₂ ≤ n₂ →
      recordCode read₁ n₁ = Setoid.ker struct ∧
      recordCode read₂ n₂ = Setoid.ker struct ∧
      recordCode read₁ n₁ = recordCode read₂ n₂ ∧
      ∃ e : Quotient (recordCode read₁ n₁) ≃ Quotient (recordCode read₂ n₂),
        ∀ s : S, e (Quotient.mk (recordCode read₁ n₁) s) =
          Quotient.mk (recordCode read₂ n₂) s) := by
  refine ⟨⟨recordCode_antitone read₁, recordClassCount_mono read₁,
      fun n => recordClassCount_le_structure hreads₁ n⟩,
    ⟨recordCode_antitone read₂, recordClassCount_mono read₂,
      fun n => recordClassCount_le_structure hreads₂ n⟩, ?_⟩
  intro n₁ n₂ hn₁ hn₂
  have h₁ : recordCode read₁ n₁ = Setoid.ker struct :=
    recordCode_eq_ker_of_resolves hreads₁ hres₁ hn₁
  have h₂ : recordCode read₂ n₂ = Setoid.ker struct :=
    recordCode_eq_ker_of_resolves hreads₂ hres₂ hn₂
  have h₁₂ : recordCode read₁ n₁ = recordCode read₂ n₂ := h₁.trans h₂.symm
  let e : Quotient (recordCode read₁ n₁) ≃ Quotient (recordCode read₂ n₂) :=
    { toFun := Quotient.lift (Quotient.mk (recordCode read₂ n₂))
        (fun _ _ h => Quotient.sound (h₁₂ ▸ h))
      invFun := Quotient.lift (Quotient.mk (recordCode read₁ n₁))
        (fun _ _ h => Quotient.sound (h₁₂.symm ▸ h))
      left_inv := fun q => Quotient.inductionOn q (fun _ => rfl)
      right_inv := fun q => Quotient.inductionOn q (fun _ => rfl) }
  exact ⟨h₁, h₂, h₁₂, e, fun _ => rfl⟩

end MonotonicRefinement

/-! ## 4. Contrast model: tick-built structure, `records_do_not_date_structure`, and
`inferred_age_is_record_lag` -/

section GrownContrast

universe u v w

/-- A tick-built (grown) structure on state space `S` with additive per-tick growth cap `g`:
the structure itself depends on the tick `n`, begins with at most `1` class at tick `0`,
and each tick adds at most `g` new classes to the structure. -/
structure GrownStructure (S : Type*) (g : ℕ) where
  Class : ℕ → Type*
  finiteClass : ∀ n, Finite (Class n)
  structAt : (n : ℕ) → S → Class n
  init_le_one : Nat.card (Set.range (structAt 0)) ≤ 1
  step_growth : ∀ n : ℕ,
    Nat.card (Set.range (structAt (n + 1))) ≤ Nat.card (Set.range (structAt n)) + g

attribute [instance] GrownStructure.finiteClass

/-- In a tick-built structure adding at most `g` classes per tick from at most `1` initial
class, the structure at tick `n` has at most `1 + n * g` classes. -/
theorem grown_class_count_le {S : Type*} {g : ℕ} (G : GrownStructure S g) (n : ℕ) :
    Nat.card (Set.range (G.structAt n)) ≤ 1 + n * g := by
  induction n with
  | zero =>
    simpa using G.init_le_one
  | succ k ih =>
    calc
      Nat.card (Set.range (G.structAt (k + 1)))
          ≤ Nat.card (Set.range (G.structAt k)) + g := G.step_growth k
      _ ≤ (1 + k * g) + g := Nat.add_le_add_right ih g
      _ = 1 + (k + 1) * g := by ring

/-- The minimum number of ticks needed for a tick-built structure with per-tick growth cap
`g ≥ 1` (starting from `1` class) to reach `M` classes: `⌈(M - 1) / g⌉`. -/
def inferredBuildTicks (M g : ℕ) : ℕ :=
  (M - 1 + (g - 1)) / g

/-- Exact characterization of `inferredBuildTicks`: for `g ≥ 1`, `n` ticks suffice to grow
`M` classes at rate `g` iff `inferredBuildTicks M g ≤ n`. -/
theorem inferredBuildTicks_le_iff {M g n : ℕ} (hg : 1 ≤ g) :
    inferredBuildTicks M g ≤ n ↔ M ≤ 1 + n * g := by
  unfold inferredBuildTicks
  have hg_pos : 0 < g := hg
  rw [Nat.div_le_iff_le_mul_add_pred hg_pos, mul_comm g n]
  omega

/-- Lower bound on build time for a genuinely tick-built structure: if `G.structAt n`
attains at least `K` classes with per-tick growth cap `g ≥ 1`, then
`inferredBuildTicks K g ≤ n`. -/
theorem grown_build_time_lower_bound {S : Type*} {g : ℕ} (hg : 1 ≤ g)
    (G : GrownStructure S g) {K n : ℕ} (hK : K ≤ Nat.card (Set.range (G.structAt n))) :
    inferredBuildTicks K g ≤ n :=
  (inferredBuildTicks_le_iff hg).mpr (le_trans hK (grown_class_count_le G n))

/-- **Records alone do not date when structure formed (`records_do_not_date_structure`)**:
Given ANY fixed upstream structure `struct : S → C`, ANY per-tick readout `read` with finite
alphabets bounded by `b` (`∀ i, 2 ≤ b i`), and ANY tick horizon `L` (in particular
`L = recordLag b hb (Nat.card (Set.range struct))`):
there exists a tick-built `GrownStructure S (capacity b L)` `G` whose record sequence up to
tick `L` is pointwise IDENTICAL to the upstream model's record sequence on every state
`s : S` (and factors through `G.structAt n` at every `n ≤ L`), yet `G` has at most `1` class
at tick `0` while `struct` already has all `Nat.card (Set.range struct)` classes before the
clock ticks. Consequently, no classifier depending only on the record sequence through tick
`L` can distinguish the upstream model from the grown model. -/
theorem records_do_not_date_structure {S : Type u} {C : Type*}
    {Alphabet : ℕ → Type v} [∀ i, Finite (Alphabet i)]
    (struct : S → C) (b : ℕ → ℕ) (hb : ∀ i, 1 ≤ b i)
    (hcap : ∀ i, Nat.card (Alphabet i) ≤ b i)
    (read : (i : ℕ) → S → Alphabet i) (L : ℕ) :
    ∃ (G : GrownStructure.{u, v} S (capacity b L))
      (grownRecord : (n : Fin (L + 1)) → S → ((i : Fin n.val) → Alphabet i.val)),
      (∀ n : Fin (L + 1), ∃ decode : G.Class n.val → ((i : Fin n.val) → Alphabet i.val),
        grownRecord n = decode ∘ G.structAt n.val) ∧
      (∀ (n : Fin (L + 1)) (s : S), grownRecord n s = prefixRecord read n.val s) ∧
      (Nat.card (Set.range (G.structAt 0)) ≤ 1 ∧
        (2 ≤ Nat.card (Set.range struct) →
          Nat.card (Set.range (G.structAt 0)) < Nat.card (Set.range struct))) ∧
      (∀ {D : Type w}
        (classifier : ((n : Fin (L + 1)) → S → ((i : Fin n.val) → Alphabet i.val)) → D),
        classifier grownRecord = classifier (fun n => prefixRecord read n.val)) := by
  let G : GrownStructure.{u, v} S (capacity b L) :=
    { Class := fun n => (i : Fin (min n L)) → Alphabet i.val
      finiteClass := fun _ => inferInstance
      structAt := fun n s => prefixRecord read (min n L) s
      init_le_one := by
        have h0 := (record_capacity_bound b hcap read 0).2
        rw [capacity_zero] at h0
        change Nat.card (Set.range (prefixRecord read (min 0 L))) ≤ 1
        rw [Nat.zero_min]
        exact h0
      step_growth := fun n => by
        have hle_cap : Nat.card (Set.range (prefixRecord read (min (n + 1) L))) ≤
            capacity b (min (n + 1) L) :=
          (record_capacity_bound b hcap read (min (n + 1) L)).2
        have hmono : capacity b (min (n + 1) L) ≤ capacity b L :=
          capacity_mono hb (Nat.min_le_right (n + 1) L)
        exact le_trans (le_trans hle_cap hmono) (Nat.le_add_left _ _) }
  let grownRecord : (n : Fin (L + 1)) → S → ((i : Fin n.val) → Alphabet i.val) :=
    fun n s => prefixRecord read n.val s
  refine ⟨G, grownRecord, ?_, fun _ _ => rfl,
    ⟨G.init_le_one, fun hK => lt_of_le_of_lt G.init_le_one hK⟩, fun _ => rfl⟩
  intro n
  have hle : n.val ≤ min n.val L := le_min (le_refl n.val) (Nat.lt_succ_iff.mp n.isLt)
  exact ⟨prefixCoarsen hle, rfl⟩

/-- **Inferred age is record lag (`inferred_age_is_record_lag`)**:
Let `struct : S → C` be an upstream law of `bulk : Bulk M S` with `K` classes
(`K = Nat.card (Set.range struct)`), observed through a readout `read` of `struct` with
per-tick budget `b` (`∀ i, 2 ≤ b i`). At any tick `n`, let
`M := Nat.card (Quotient (recordCode read n))` be the number of classes visible in the
tick-`n` record. Then:
1. **Capacity and upstream ceiling**: `M ≤ capacity b n` and `M ≤ K`.
2. **Lag lower bound**: `recordLag b hb M ≤ n` and `recordLag b hb M ≤ recordLag b hb K`.
3. **Inferred build time ≤ true record lag**: for any growth rate `g ≥ 1` fast enough to
   account for `M` classes within the true record lag (`M ≤ 1 + recordLag b hb K * g`),
   `inferredBuildTicks M g ≤ recordLag b hb K`; and for any grown model `G : GrownStructure S g`
   reaching `M` classes by tick `n`, `inferredBuildTicks M g ≤ n`.
4. **Slow growth is falsified while upstream structure succeeds**: for any growth cap `g`
   with `1 + n * g < K`, NO `GrownStructure S g` can possess `K` classes at tick `n`
   (`Nat.card (Set.range (G.structAt n)) < K`), whereas the upstream structure already has
   `K` classes independent of `n` and unchanged along every `applySeq bulk w s`. -/
theorem inferred_age_is_record_lag {M_act S C : Type*} [Monoid M_act] {Alphabet : ℕ → Type*}
    [∀ i, Finite (Alphabet i)]
    (bulk : Bulk M_act S) (struct : S → C) [Finite (Set.range struct)] (hstruct : bulk.IsLaw struct)
    (b : ℕ → ℕ) (hb : ∀ i, 2 ≤ b i) (hcap : ∀ i, Nat.card (Alphabet i) ≤ b i)
    (read : (i : ℕ) → S → Alphabet i) (hreads : ReadsStructure struct read) (n : ℕ) :
    let K := Nat.card (Set.range struct)
    let M := Nat.card (Quotient (recordCode read n))
    (M ≤ capacity b n ∧ M ≤ K) ∧
    (recordLag b hb M ≤ n ∧ recordLag b hb M ≤ recordLag b hb K) ∧
    (∀ g : ℕ, 1 ≤ g → M ≤ 1 + recordLag b hb K * g →
      inferredBuildTicks M g ≤ recordLag b hb K) ∧
    (∀ g : ℕ, 1 ≤ g → ∀ G : GrownStructure S g,
      M ≤ Nat.card (Set.range (G.structAt n)) → inferredBuildTicks M g ≤ n) ∧
    (∀ g : ℕ, 1 + n * g < K → ∀ G : GrownStructure S g,
      Nat.card (Set.range (G.structAt n)) < K) ∧
    (∀ (w : List M_act) (s : S), struct (applySeq bulk w s) = struct s) := by
  dsimp only
  set K := Nat.card (Set.range struct)
  set M := Nat.card (Quotient (recordCode read n))
  have hM_cap : M ≤ capacity b n := (record_capacity_bound b hcap read n).1
  have hM_K : M ≤ K := recordClassCount_le_structure hreads n
  have hlag_n : recordLag b hb M ≤ n := (recordLag_le_iff hb).mpr hM_cap
  have hlag_K : recordLag b hb M ≤ recordLag b hb K := recordLag_mono hb hM_K
  refine ⟨⟨hM_cap, hM_K⟩, ⟨hlag_n, hlag_K⟩, ?_, ?_, ?_,
    fun w s => laws_invariant_within_pulse bulk hstruct w s⟩
  · intro g hg hfast
    exact (inferredBuildTicks_le_iff hg).mpr hfast
  · intro g hg G hG
    exact grown_build_time_lower_bound hg G hG
  · intro g hslow G
    exact lt_of_le_of_lt (grown_class_count_le G n) hslow

end GrownContrast

/-! ## 5. Maturity at first record (`mature_at_first_record`) -/

section MaturityAtFirstRecord

/-- A binary relation `P : S → S → Prop` respects an upstream structure `struct : S → C`
(is a binary law of the `K` upstream classes) when its truth value depends only on the
upstream classes of its two arguments. -/
def RespectsStructure {S C : Type*} (struct : S → C) (P : S → S → Prop) : Prop :=
  ∀ s₁ s₂ t₁ t₂ : S, struct s₁ = struct t₁ → struct s₂ = struct t₂ → (P s₁ s₂ ↔ P t₁ t₂)

/-- Every binary relation on the upstream class space `C` pulls back to a relation on `S`
respecting `struct`. -/
theorem pullback_respectsStructure {S C : Type*} (struct : S → C) (R : C → C → Prop) :
    RespectsStructure struct (fun s₁ s₂ => R (struct s₁) (struct s₂)) := by
  intro s₁ s₂ t₁ t₂ h₁ h₂
  dsimp only
  rw [h₁, h₂]

/-- **Maturity at first record (`mature_at_first_record`)**:
In the upstream model, suppose `read` reads `struct : S → C` and first fully registers
`struct` at tick `N` (`Resolves (prefixRecord read N) struct`). Then for EVERY binary
relation `P : S → S → Prop` respecting `struct` (every relation among the upstream classes):
1. There is a unique induced relation `R_N` on `Quotient (recordCode read N)` representing `P`.
2. At every later tick `m ≥ N`, there is a unique induced relation `R_m` on
   `Quotient (recordCode read m)` representing `P`, AND the canonical coarsening map
   `coarsenQuotient read h : Quotient (recordCode read m) → Quotient (recordCode read N)` is
   a bijection and a relational isomorphism between `R_m` and `R_N`.

In other words, at first full registration every relation among the `K` classes is already
in its final form. -/
theorem mature_at_first_record {S C : Type*} {Alphabet : ℕ → Type*}
    (struct : S → C) (read : (i : ℕ) → S → Alphabet i)
    (hreads : ReadsStructure struct read)
    {N : ℕ} (hres : Resolves (prefixRecord read N) struct)
    (P : S → S → Prop) (hP : RespectsStructure struct P) :
    (∃! R_N : Quotient (recordCode read N) → Quotient (recordCode read N) → Prop,
      ∀ s₁ s₂ : S, R_N (Quotient.mk (recordCode read N) s₁)
        (Quotient.mk (recordCode read N) s₂) ↔ P s₁ s₂) ∧
    (∀ (m : ℕ) (h : N ≤ m),
      Function.Bijective (coarsenQuotient read h) ∧
      ∃! R_m : Quotient (recordCode read m) → Quotient (recordCode read m) → Prop,
        (∀ s₁ s₂ : S, R_m (Quotient.mk (recordCode read m) s₁)
          (Quotient.mk (recordCode read m) s₂) ↔ P s₁ s₂) ∧
        ∀ R_N : Quotient (recordCode read N) → Quotient (recordCode read N) → Prop,
          (∀ s₁ s₂ : S, R_N (Quotient.mk (recordCode read N) s₁)
            (Quotient.mk (recordCode read N) s₂) ↔ P s₁ s₂) →
          ∀ x y : Quotient (recordCode read m),
            R_m x y ↔ R_N (coarsenQuotient read h x) (coarsenQuotient read h y)) := by
  have hlift : ∀ (k : ℕ), N ≤ k →
      ∃! R_k : Quotient (recordCode read k) → Quotient (recordCode read k) → Prop,
        ∀ s₁ s₂ : S, R_k (Quotient.mk (recordCode read k) s₁)
          (Quotient.mk (recordCode read k) s₂) ↔ P s₁ s₂ := by
    intro k hk
    have hker : recordCode read k = Setoid.ker struct :=
      recordCode_eq_ker_of_resolves hreads hres hk
    let R_k : Quotient (recordCode read k) → Quotient (recordCode read k) → Prop :=
      Quotient.lift₂ P (fun s₁ s₂ t₁ t₂ h₁ h₂ => by
        have hs₁ : struct s₁ = struct t₁ := by
          have : (recordCode read k).r s₁ t₁ := h₁
          rw [hker] at this
          exact this
        have hs₂ : struct s₂ = struct t₂ := by
          have : (recordCode read k).r s₂ t₂ := h₂
          rw [hker] at this
          exact this
        exact propext (hP s₁ s₂ t₁ t₂ hs₁ hs₂))
    refine ⟨R_k, fun _ _ => Iff.rfl, fun R' hR' => ?_⟩
    funext x y
    refine Quotient.inductionOn₂ x y fun s₁ s₂ => ?_
    exact propext (hR' s₁ s₂)
  refine ⟨hlift N (le_refl N), ?_⟩
  intro m hm
  have hkerN : recordCode read N = Setoid.ker struct :=
    recordCode_eq_ker_of_resolves hreads hres (le_refl N)
  have hkerm : recordCode read m = Setoid.ker struct :=
    recordCode_eq_ker_of_resolves hreads hres hm
  have hbij : Function.Bijective (coarsenQuotient read hm) := by
    refine ⟨?_, coarsenQuotient_surjective read hm⟩
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun s₁ s₂ hxy' => ?_) hxy
    have hN : (recordCode read N).r s₁ s₂ := Quotient.exact hxy'
    have hstruct_eq : struct s₁ = struct s₂ := by
      rw [hkerN] at hN
      exact hN
    have hm_rel : (recordCode read m).r s₁ s₂ := by
      rw [hkerm]
      exact hstruct_eq
    exact Quotient.sound hm_rel
  obtain ⟨R_m, hRm_rep, hRm_uniq⟩ := hlift m hm
  refine ⟨hbij, R_m, ⟨hRm_rep, ?_⟩, fun R' hR' => hRm_uniq R' hR'.1⟩
  intro R_N hRN_rep x y
  refine Quotient.inductionOn₂ x y fun s₁ s₂ => ?_
  rw [coarsenQuotient_mk, coarsenQuotient_mk, hRm_rep s₁ s₂, hRN_rep s₁ s₂]

end MaturityAtFirstRecord

/-! ## 6. Concrete small examples (`Fin` / `Bool`) for items 2–5

We reuse `FixedSector.prodBulk` and `FixedSector.Flip` on `S = Fin 4 × Bool`:
- Fixed upstream structure `exStruct : Fin 4 × Bool → Fin 4 := Prod.fst` (`K = 4` classes).
- Mobile sector `Bool` toggled by `Flip` while `exStruct` stays fixed.
- Binary channel (`Alphabet _ = Bool`, budget `b₀ = 2`, lag `L = 2`).
- Two schedules `exReadLSB` (stabilises at tick `2`) and `exReadMSB` (stabilises at tick `3`).
- A concrete `GrownStructure (Fin 4 × Bool) 2` (`exGrown`) matching `exReadLSB` identically
  through tick `2` while starting from `1` class at tick `0`, plus a tick-dependent relation
  `exGrownRel` that changes after first full registration at tick `2`.
- A concrete monotone growing-budget example (`b(i) = i + 2`, `K = 6` classes, lag `2` vs `3`
  under constant binary budget).
-/

section ConcreteExamples

/-- Concrete product bulk on `Fin 4 × Bool`: four fixed upstream classes paired with a mobile
boolean coordinate toggled by `FixedSector.Flip`. -/
def exBulk : Bulk Flip (Fin 4 × Bool) :=
  prodBulk Flip (Fin 4) Bool

/-- Fixed upstream structure: projection onto the `4` fixed-sector classes. -/
def exStruct : Fin 4 × Bool → Fin 4 :=
  Prod.fst

theorem exStruct_isLaw : exBulk.IsLaw exStruct :=
  mobile_change_keeps_laws id

theorem exStruct_card : Nat.card (Set.range exStruct) = 4 := by
  have hsurj : Function.Surjective exStruct := fun c => ⟨(c, false), rfl⟩
  have hrange : Set.range exStruct = Set.univ := Set.range_eq_univ.mpr hsurj
  rw [hrange, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]

/-- Schedule A (binary channel): tick `0` reads the low bit, tick `1` reads the high bit,
and later ticks read `false`. -/
def exReadLSB : (i : ℕ) → (Fin 4 × Bool) → Bool
  | 0, s => decide (s.1.val % 2 = 1)
  | 1, s => decide (s.1.val / 2 = 1)
  | _ + 2, _ => false

/-- Schedule B (slower, reordered binary channel): tick `0` is redundant (`false`), tick `1`
reads the high bit, tick `2` reads the low bit, and later ticks read `false`. -/
def exReadMSB : (i : ℕ) → (Fin 4 × Bool) → Bool
  | 0, _ => false
  | 1, s => decide (s.1.val / 2 = 1)
  | 2, s => decide (s.1.val % 2 = 1)
  | _ + 3, _ => false

theorem exReadLSB_reads : ReadsStructure exStruct exReadLSB := by
  intro i s₁ s₂ hst
  cases i with
  | zero => simp [exReadLSB, exStruct] at hst ⊢; rw [hst]
  | succ i =>
    cases i with
    | zero => simp [exReadLSB, exStruct] at hst ⊢; rw [hst]
    | succ _ => rfl

theorem exReadMSB_reads : ReadsStructure exStruct exReadMSB := by
  intro i s₁ s₂ hst
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => simp [exReadMSB, exStruct] at hst ⊢; rw [hst]
    | succ i =>
      cases i with
      | zero => simp [exReadMSB, exStruct] at hst ⊢; rw [hst]
      | succ _ => rfl

private theorem fin4_eq_of_bits {a b : Fin 4}
    (h0 : decide (a.val % 2 = 1) = decide (b.val % 2 = 1))
    (h1 : decide (a.val / 2 = 1) = decide (b.val / 2 = 1)) :
    a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | simp at h0 h1

theorem exReadLSB_resolves_at_two : Resolves (prefixRecord exReadLSB 2) exStruct := by
  intro s₁ s₂ heq
  have h0 : exReadLSB 0 s₁ = exReadLSB 0 s₂ := congrFun heq ⟨0, by decide⟩
  have h1 : exReadLSB 1 s₁ = exReadLSB 1 s₂ := congrFun heq ⟨1, by decide⟩
  exact fin4_eq_of_bits h0 h1

theorem exReadMSB_resolves_at_three : Resolves (prefixRecord exReadMSB 3) exStruct := by
  intro s₁ s₂ heq
  have h1 : exReadMSB 1 s₁ = exReadMSB 1 s₂ := congrFun heq ⟨1, by decide⟩
  have h2 : exReadMSB 2 s₁ = exReadMSB 2 s₂ := congrFun heq ⟨2, by decide⟩
  exact fin4_eq_of_bits h2 h1

/-- Constant binary budget `b₀ = 2` has lag `2` for `K = 4` classes. -/
theorem exLag_four_binary : recordLag (fun _ => 2) (fun _ => le_refl 2) 4 = 2 := by
  apply le_antisymm
  · rw [recordLag_le_iff, capacity_const]
    decide
  · by_contra hlt
    have h1 : recordLag (fun _ => 2) (fun _ => le_refl 2) 4 ≤ 1 := by omega
    have hcap : 4 ≤ capacity (fun _ => 2) 1 := (recordLag_le_iff _).mp h1
    rw [capacity_const] at hcap
    omega

/-- **Concrete example for item 2 (`example_lag_four_classes`)**:
On `Fin 4 × Bool` with binary budget `b₀ = 2`:
- `exStruct` is a fixed law of `exBulk` with `4` classes (`exStruct_card`), while mobile
  toggle changes the state without changing `exStruct`;
- the exact record lag is `2` (`recordLag = minDim = 2`);
- at ticks `0` and `1` (before the lag), `exReadLSB` is a strict coarse-graining of
  `Setoid.ker exStruct` (explicitly merging `(0, false)` and `(2, false)` at tick `1`);
- at tick `2`, `exReadLSB` resolves `exStruct` completely. -/
theorem example_lag_four_classes :
    exBulk.IsLaw exStruct ∧
    Nat.card (Set.range exStruct) = 4 ∧
    exBulk.act Flip.toggle (0, false) ≠ (0, false) ∧
    recordLag (fun _ => 2) (fun _ => le_refl 2) 4 = 2 ∧
    Setoid.ker exStruct < recordCode exReadLSB 0 ∧
    Setoid.ker exStruct < recordCode exReadLSB 1 ∧
    (exStruct (0, false) ≠ exStruct (2, false) ∧
      prefixRecord exReadLSB 1 (0, false) = prefixRecord exReadLSB 1 (2, false)) ∧
    Resolves (prefixRecord exReadLSB 2) exStruct := by
  have hmain := first_full_record_lag exBulk exStruct exStruct_isLaw
    (fun _ => 2) (fun _ => le_refl 2) (fun _ => by simp [Nat.card_eq_fintype_card]) exReadLSB
  dsimp only at hmain
  rw [exStruct_card, exLag_four_binary] at hmain
  have hlt0 : Setoid.ker exStruct < recordCode exReadLSB 0 :=
    (hmain.2.2 0 (by decide)).2.2.2 exReadLSB_reads
  have hlt1 : Setoid.ker exStruct < recordCode exReadLSB 1 :=
    (hmain.2.2 1 (by decide)).2.2.2 exReadLSB_reads
  have hmerge1 : prefixRecord exReadLSB 1 (0, false) = prefixRecord exReadLSB 1 (2, false) := by
    funext i
    fin_cases i
    rfl
  refine ⟨exStruct_isLaw, exStruct_card, by decide, exLag_four_binary,
    hlt0, hlt1, ⟨by decide, hmerge1⟩, exReadLSB_resolves_at_two⟩

/-- **Concrete example for item 3 (`example_schedule_independent_stabilization`)**:
Schedule A (`exReadLSB`) and Schedule B (`exReadMSB`) have strictly different collision codes
at tick `1` (Schedule A separates `(0, false)` and `(1, false)`, whereas Schedule B merges
them), yet both refine monotonically and stabilise on the exact same partition
`Setoid.ker exStruct` for all `n₁ ≥ 2, n₂ ≥ 3`. -/
theorem example_schedule_independent_stabilization :
    recordCode exReadLSB 1 ≠ recordCode exReadMSB 1 ∧
    (∀ n₁ n₂ : ℕ, 2 ≤ n₁ → 3 ≤ n₂ →
      recordCode exReadLSB n₁ = Setoid.ker exStruct ∧
      recordCode exReadMSB n₂ = Setoid.ker exStruct ∧
      recordCode exReadLSB n₁ = recordCode exReadMSB n₂) := by
  have hne1 : recordCode exReadLSB 1 ≠ recordCode exReadMSB 1 := by
    intro heq
    have hmsb : (recordCode exReadMSB 1).r (0, false) (1, false) := by
      funext i
      fin_cases i
      rfl
    have hlsb : (recordCode exReadLSB 1).r (0, false) (1, false) := heq ▸ hmsb
    have hbit : exReadLSB 0 (0, false) = exReadLSB 0 (1, false) :=
      congrFun hlsb ⟨0, by decide⟩
    exact absurd hbit (by decide)
  have hstab := records_refine_to_fixed exStruct
    exReadLSB exReadLSB_reads exReadLSB_resolves_at_two
    exReadMSB exReadMSB_reads exReadMSB_resolves_at_three
  refine ⟨hne1, fun n₁ n₂ hn₁ hn₂ => ?_⟩
  have h := hstab.2.2 n₁ n₂ hn₁ hn₂
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Concrete tick-built structure on `Fin 4 × Bool` with growth cap `g = 2` classes per tick:
- tick `0`: `1` class (`Unit`),
- tick `1`: `2` classes (`Bool`, low bit),
- tick `n ≥ 2`: `4` classes (`Fin 4`). -/
def exGrownClass : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | _ + 2 => Fin 4

instance exGrownClass_finite : ∀ n, Finite (exGrownClass n)
  | 0 => inferInstanceAs (Finite Unit)
  | 1 => inferInstanceAs (Finite Bool)
  | _ + 2 => inferInstanceAs (Finite (Fin 4))

def exGrownStructAt : (n : ℕ) → (Fin 4 × Bool) → exGrownClass n
  | 0, _ => ()
  | 1, s => decide (s.1.val % 2 = 1)
  | _ + 2, s => s.1

theorem exGrownStructAt_card_0 : Nat.card (Set.range (exGrownStructAt 0)) = 1 := by
  have hsurj : Function.Surjective (exGrownStructAt 0) := fun u => ⟨(0, false), by cases u; rfl⟩
  rw [Set.range_eq_univ.mpr hsurj, Nat.card_coe_set_eq, Set.ncard_univ]
  change Nat.card Unit = 1
  exact Nat.card_unique

theorem exGrownStructAt_card_1 : Nat.card (Set.range (exGrownStructAt 1)) = 2 := by
  have hsurj : Function.Surjective (exGrownStructAt 1) := by
    intro b
    cases b
    · exact ⟨(0, false), rfl⟩
    · exact ⟨(1, false), rfl⟩
  rw [Set.range_eq_univ.mpr hsurj, Nat.card_coe_set_eq, Set.ncard_univ]
  change Nat.card Bool = 2
  simp [Nat.card_eq_fintype_card]

theorem exGrownStructAt_card_ge2 (k : ℕ) : Nat.card (Set.range (exGrownStructAt (k + 2))) = 4 := by
  have hsurj : Function.Surjective (exGrownStructAt (k + 2)) := fun c => ⟨(c, false), rfl⟩
  rw [Set.range_eq_univ.mpr hsurj, Nat.card_coe_set_eq, Set.ncard_univ]
  exact Nat.card_fin 4

/-- Concrete `GrownStructure (Fin 4 × Bool) 2` adding at most `2` classes per tick
(`1 → 2 → 4 → 4 → ...`). -/
def exGrown : GrownStructure (Fin 4 × Bool) 2 where
  Class := exGrownClass
  finiteClass := exGrownClass_finite
  structAt := exGrownStructAt
  init_le_one := by rw [exGrownStructAt_card_0]
  step_growth n := by
    cases n with
    | zero => rw [exGrownStructAt_card_0, exGrownStructAt_card_1]; decide
    | succ n =>
      cases n with
      | zero => rw [exGrownStructAt_card_1, exGrownStructAt_card_ge2]
      | succ k => rw [exGrownStructAt_card_ge2, exGrownStructAt_card_ge2]; decide

/-- Readout of `exGrown` at ticks `0, 1, 2` factoring through `exGrown.structAt n`. -/
def exGrownDecode : (n : Fin 3) → exGrown.Class n.val → (Fin n.val → Bool)
  | ⟨0, _⟩, _ => fun i => Fin.elim0 i
  | ⟨1, _⟩, b => fun _ => b
  | ⟨2, _⟩, c => fun i => if i.val = 0 then decide (c.val % 2 = 1) else decide (c.val / 2 = 1)

/-- **Concrete example for item 4 (`example_indistinguishable_grown_and_upstream`)**:
1. Through tick `2` (the full registration lag), the upstream model `(exStruct, exReadLSB)`
   and the tick-built model `exGrown` (`g = 2`) yield identical cumulative records on every
   state `s : Fin 4 × Bool`.
2. Yet at tick `0`, the upstream structure already has `4` classes while `exGrown` has `1`.
3. Under a slow growth cap `g = 1`, `inferredBuildTicks 4 1 = 3 > 2 = recordLag`: no
   `GrownStructure (Fin 4 × Bool) 1` can have `4` classes by tick `2`, whereas the upstream
   model is fully registered at tick `2`. -/
theorem example_indistinguishable_grown_and_upstream :
    (∀ (n : Fin 3) (s : Fin 4 × Bool),
      exGrownDecode n (exGrown.structAt n.val s) = prefixRecord exReadLSB n.val s) ∧
    (Nat.card (Set.range exStruct) = 4 ∧ Nat.card (Set.range (exGrown.structAt 0)) = 1) ∧
    (inferredBuildTicks 4 1 = 3 ∧
      ∀ G : GrownStructure (Fin 4 × Bool) 1, Nat.card (Set.range (G.structAt 2)) < 4) := by
  refine ⟨?_, ⟨exStruct_card, exGrownStructAt_card_0⟩, ⟨by decide, ?_⟩⟩
  · intro n s
    fin_cases n
    · funext i; exact Fin.elim0 i
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i <;> rfl
  · intro G
    have h := grown_class_count_le G 2
    omega

/-- Upstream binary relation on the `4` classes of `exStruct`: strict order `a < b`. -/
def exUpstreamRel (s₁ s₂ : Fin 4 × Bool) : Prop :=
  exStruct s₁ < exStruct s₂

/-- Tick-dependent binary relation on `exGrown`:
- through tick `2` (including first full registration at tick `2`, when all `4` classes are
  already present), no two classes are linked (`False`);
- from tick `3` onward, class `0` becomes linked to class `1`. -/
def exGrownRel : (n : ℕ) → exGrownClass n → exGrownClass n → Prop
  | 0, _, _ => False
  | 1, _, _ => False
  | 2, _, _ => False
  | _ + 3, x, y => x = (0 : Fin 4) ∧ y = (1 : Fin 4)

/-- **Concrete example for item 5 (`example_mature_vs_evolving_relations`)**:
1. **Upstream model (mature at first record)**: at first full registration `N = 2`, the
   upstream relation `exUpstreamRel` descends uniquely to `Quotient (recordCode exReadLSB 2)`,
   is nontrivial (`(0, false)` relates to `(1, false)`), and at every later tick `m ≥ 2` the
   coarsening map `coarsenQuotient exReadLSB h` is a bijection and a relational isomorphism
   preserving the induced relation.
2. **Grown model (immature at first full class count)**: `exGrown` already has all `4`
   classes at tick `2`, yet its relation `exGrownRel` changes between tick `2` and tick `3`
   so strongly that NO bijection `exGrown.Class 2 ≃ exGrown.Class 3` preserves `exGrownRel`. -/
theorem example_mature_vs_evolving_relations :
    (exUpstreamRel (0, false) (1, false) ∧ ¬ exUpstreamRel (1, false) (0, false)) ∧
    (∃! R₂ : Quotient (recordCode exReadLSB 2) → Quotient (recordCode exReadLSB 2) → Prop,
      ∀ s₁ s₂, R₂ (Quotient.mk (recordCode exReadLSB 2) s₁)
        (Quotient.mk (recordCode exReadLSB 2) s₂) ↔ exUpstreamRel s₁ s₂) ∧
    (∀ (m : ℕ) (h : 2 ≤ m),
      Function.Bijective (coarsenQuotient exReadLSB h) ∧
      ∃! R_m : Quotient (recordCode exReadLSB m) → Quotient (recordCode exReadLSB m) → Prop,
        (∀ s₁ s₂, R_m (Quotient.mk (recordCode exReadLSB m) s₁)
          (Quotient.mk (recordCode exReadLSB m) s₂) ↔ exUpstreamRel s₁ s₂) ∧
        ∀ R₂ : Quotient (recordCode exReadLSB 2) → Quotient (recordCode exReadLSB 2) → Prop,
          (∀ s₁ s₂, R₂ (Quotient.mk (recordCode exReadLSB 2) s₁)
            (Quotient.mk (recordCode exReadLSB 2) s₂) ↔ exUpstreamRel s₁ s₂) →
          ∀ x y, R_m x y ↔ R₂ (coarsenQuotient exReadLSB h x) (coarsenQuotient exReadLSB h y)) ∧
    (Nat.card (Set.range (exGrown.structAt 2)) = 4 ∧
      Nat.card (Set.range (exGrown.structAt 3)) = 4 ∧
      ¬ ∃ e : exGrown.Class 2 ≃ exGrown.Class 3,
        ∀ x y : exGrown.Class 2, exGrownRel 2 x y ↔ exGrownRel 3 (e x) (e y)) := by
  have hresp : RespectsStructure exStruct exUpstreamRel :=
    pullback_respectsStructure exStruct (fun a b : Fin 4 => a < b)
  have hmat := mature_at_first_record exStruct exReadLSB exReadLSB_reads
    exReadLSB_resolves_at_two exUpstreamRel hresp
  have hno_iso :
      ¬ ∃ e : exGrown.Class 2 ≃ exGrown.Class 3,
        ∀ x y : exGrown.Class 2, exGrownRel 2 x y ↔ exGrownRel 3 (e x) (e y) := by
    rintro ⟨e, he⟩
    let c0 : exGrown.Class 3 := (0 : Fin 4)
    let c1 : exGrown.Class 3 := (1 : Fin 4)
    have hpair : exGrownRel 3 c0 c1 := ⟨rfl, rfl⟩
    have hback := (he (e.symm c0) (e.symm c1)).mpr (by simpa using hpair)
    exact hback
  exact ⟨⟨by change (0 : Fin 4) < 1; decide, by change ¬ ((1 : Fin 4) < 0); decide⟩,
    hmat.1, hmat.2,
    ⟨exGrownStructAt_card_ge2 0, exGrownStructAt_card_ge2 1, hno_iso⟩⟩

/-- **Concrete variable-budget (monotone, area-like) example (`example_growing_budget_lag`)**:
With a monotone growing budget `b(i) = i + 2` (`2, 3, 4, ...`), cumulative capacity after `2`
ticks is `2 * 3 = 6`, so `6` upstream classes (`Fin 6`) have record lag `2`, strictly faster
than the lag `3` required under a constant binary budget `b₀ = 2` (`2^2 = 4 < 6 ≤ 8 = 2^3`). -/
theorem example_growing_budget_lag :
    let b : ℕ → ℕ := fun i => i + 2
    Monotone b ∧
    capacity b 2 = 6 ∧
    recordLag b (fun i => Nat.le_add_left 2 i) 6 = 2 ∧
    recordLag (fun _ => 2) (fun _ => le_refl 2) 6 = 3 := by
  dsimp only
  have hmono : Monotone (fun i : ℕ => i + 2) := fun _ _ h => Nat.add_le_add_right h 2
  have hcap2 : capacity (fun i => i + 2) 2 = 6 := by
    simp [capacity, Finset.prod_range_succ]
  have hlag_grow : recordLag (fun i => i + 2) (fun i => Nat.le_add_left 2 i) 6 = 2 := by
    apply le_antisymm
    · rw [recordLag_le_iff, hcap2]
    · by_contra hlt
      have h1 : recordLag (fun i => i + 2) (fun i => Nat.le_add_left 2 i) 6 ≤ 1 := by omega
      have hc : 6 ≤ capacity (fun i => i + 2) 1 := (recordLag_le_iff _).mp h1
      simp [capacity] at hc
  have hlag_const : recordLag (fun _ => 2) (fun _ => le_refl 2) 6 = 3 := by
    apply le_antisymm
    · rw [recordLag_le_iff, capacity_const]; decide
    · by_contra hlt
      have h2 : recordLag (fun _ => 2) (fun _ => le_refl 2) 6 ≤ 2 := by omega
      have hc : 6 ≤ capacity (fun _ => 2) 2 := (recordLag_le_iff _).mp h2
      rw [capacity_const] at hc
      omega
  exact ⟨hmono, hcap2, hlag_grow, hlag_const⟩

end ConcreteExamples

end Unification.StructureBeforeClock
