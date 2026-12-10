import Unification.NestedTorus
import Unification.ForcedRecurrence

/-!
# The cost of a global clock

A global clock forces every oscillator onto one shared phase. That is the largest lock set
there is: lock rank `n - 1`, orbit dimension `1`. The volume law makes the holding cost grow with
the codimension. So a clocked system pays the most and keeps the least dimension.

A system that holds only `r` locks pays for `r` and keeps `n - r` dimensions. Among many weakly
locked oscillators, coherence is kept without a shared phase reference.

The theorems count locks, dimensions and cost for `n` clocks with frequencies `ω : ι → ℝ`. The
frequency rank and the lock span are those of `Unification.NestedTorus`. The frequency rank
counts the directions the motion keeps. The dimension `r` of the lock span counts the independent
integer combinations of clocks whose phases stay in a fixed relation. The cost is the codimension
log-volume law of `Unification.ForcedRecurrence`: contracting `r` transverse directions by a
fixed factor `0 < c < 1` loses the log-volume `r * log (1 / c)` in one step.

* Global synchrony has maximal lock rank. If every frequency is equal and nonzero and `n ≥ 1`,
  the lock span has dimension `n - 1` and the frequency rank is `1`.
* No lock set without a zero frequency exceeds it. If some frequency is nonzero, the frequency
  rank is at least `1`, so the lock span has dimension at most `n - 1`.
* Fewer locks, more dimension, smaller cost. For two frequency vectors on the same `n` clocks,
  lock dimension `r₁ < r₂` holds exactly when the first keeps more dimensions
  (`n - r₁ > n - r₂`), and exactly when the per-step log-volume cost `r * log (1 / c)` is
  strictly smaller for a fixed `0 < c < 1`.
* Monotonicity. Enlarging the lock lattice never raises the frequency rank.

**NAMED PREMISE.** Holding a lock means contracting the direction normal to it. This is what
identifies the lock dimension of `NestedTorus` with the codimension of `ForcedRecurrence`. The
cost below is that law evaluated at the lock dimension; the identification itself is not proved.

**BRIDGE** (primon gas). In the primon gas (Julia 1990) the state `|n⟩` is a product state over
the prime occupations of `n`, with energy `log n`. In the Bost–Connes system (1995) the
equilibrium (KMS) states above inverse temperature `β = 1` are pure and symmetry broken. Below it
there is a unique mixed equilibrium state.

**THESIS**. A pure state is the synchronised limit. A living system is a large set of weakly
locked, entangled oscillators that keeps coherence without a global clock and pays only for the
locks it holds.

## REPORT

**THEOREM**. For `n ≥ 1` clocks with one common nonzero frequency, the lock span has dimension
`n - 1` and the frequency rank is `1`. For `n ≥ 1`, a frequency vector has lock dimension
`n - 1` exactly when its frequency rank is `1`, so global synchrony attains the bound and every
rank-one vector ties it. The case `n = 0` is false in `ℕ`, where `0 - 1 = 0` while the frequency
rank is `0`. If some frequency is nonzero, the frequency rank is positive and the lock span has dimension
at most `n - 1`. The bound is sharp: the lock span is the whole space exactly when every
frequency is zero. Every frequency vector keeps `n - r` directions, where `r` is its lock
dimension.

**THEOREM**. For two frequency vectors on the same `n` clocks, lock dimension `r₁ < r₂` holds
exactly when `n - r₁ > n - r₂`, and for a fixed `0 < c < 1` exactly when the per-step cost
`r * log (1 / c)` is strictly smaller. The cost equals the one-step log-volume loss
`-log (c ^ r)` of `ForcedRecurrence`. It is positive exactly when a lock is held, zero when no
lock is held, monotone in the lock dimension, and after `m` steps it is `-log (c ^ (r * m))`,
which grows without bound exactly when `r > 0`. A synchronised vector has the least frequency
rank, the largest lock dimension and the largest per-step cost among vectors with a nonzero
frequency.

**THEOREM**. Enlarging the lock lattice enlarges the lock span and never raises the frequency
rank. A larger lock span never raises it either. Adding a vector outside the old lock span raises
the lock dimension by exactly one when the new span contains that vector. If the new lock span
lies between the old one and the old one plus `ℚ ∙ q`, with `q` outside the old span and inside
the new one, the lock dimension gains one and the frequency rank loses one. The two inclusions
alone also hold when the span does not grow.
An independent layer has lock dimension `0` and zero cost.

The proofs use `Fintype.card_pos_iff`, `finrank_span_singleton`,
`Set.range_const`, `FiniteDimensional.span_of_finite`, `Module.finrank_pos_iff_exists_ne_zero`,
`Submodule.finrank_mono`, `Submodule.finrank_sup_add_finrank_inf_eq`,
`Submodule.disjoint_span_singleton_of_notMem`, `Submodule.disjoint_iff`, `Module.finrank_bot`,
`mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_right`, `lt_of_mul_lt_mul_right`,
`Real.log_pow`, `Filter.Tendsto.atTop_mul_const`,
`Unification.NestedTorus.frequencyRank_add_lockRank`,
`Unification.NestedTorus.independent_layer` and
`Unification.ForcedRecurrence.log_volume_loss_codim`. The identification of a held lock with a
contracted direction is a **NAMED PREMISE**. The primon gas and the Bost–Connes phase transition
are **BRIDGE**. The reading of a pure state as the synchronised limit, and of a living system as
weakly locked oscillators, is **THESIS**.

`NestedTorus` and `ForcedRecurrence` are carried into this branch verbatim from the
`nested-torus` and `forced-recurrence` branches, which were not on `main` when this was written
and should land first. A frequency vector with every entry zero holds every lock and has rank
`0`, so the comparisons against global synchrony assume a nonzero frequency.

**STATUS.** `lake build Unification.ClockCost` succeeds. `lockRank_maximal_iff_rank_one` assumes
`1 ≤ n`, because `n = 0` makes `n - 1 = 0` in `ℕ` while the frequency rank is `0`. `add_lock`
assumes the new span contains `q`; the two inclusions also hold when the span is unchanged.
`finrank_sup_span_singleton` coerces the join with `↑` so it elaborates as a submodule supremum.
-/

namespace Unification.ClockCost

open Filter Submodule
open scoped BigOperators
open NestedTorus (frequencyRank lockLattice lockSpan independent_layer frequencyRank_add_lockRank)
open ForcedRecurrence (log_volume_loss log_volume_loss_codim)

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ### Global synchrony -/

/-- **THEOREM**. One common nonzero frequency has rational rank `1`. -/
theorem frequencyRank_const (hn : 1 ≤ Fintype.card ι) {c : ℝ} (hc : c ≠ 0) {ω : ι → ℝ}
    (hω : ∀ i, ω i = c) : frequencyRank ω = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hn
  have hω' : ω = fun _ => c := funext hω
  rw [frequencyRank, hω', Set.range_const]
  exact finrank_span_singleton hc

/-- **THEOREM**. Global synchrony has maximal lock rank. If all frequencies are equal and nonzero
and `n ≥ 1`, the lock span has dimension `n - 1` and the frequency rank is `1`. -/
theorem global_synchrony_maximal_lock_rank {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0)
    {ω : Fin n → ℝ} (hω : ∀ i, ω i = c) :
    Module.finrank ℚ (lockSpan ω) = n - 1 ∧ frequencyRank ω = 1 := by
  have hr := frequencyRank_add_lockRank ω
  rw [Fintype.card_fin] at hr
  have h1 : frequencyRank ω = 1 :=
    frequencyRank_const (by rw [Fintype.card_fin]; exact hn) hc hω
  exact ⟨by omega, h1⟩

/-- **THEOREM**. For `n ≥ 1`, a frequency vector has the maximal lock dimension `n - 1` exactly
when its frequency rank is `1`. The hypothesis `1 ≤ n` is required: in `ℕ`, `0 - 1 = 0`, so the
zero-clock case has lock dimension `n - 1` and frequency rank `0`. -/
theorem lockRank_maximal_iff_rank_one {n : ℕ} (hn : 1 ≤ n) {ω : Fin n → ℝ} :
    Module.finrank ℚ (lockSpan ω) = n - 1 ↔ frequencyRank ω = 1 := by
  have h := frequencyRank_add_lockRank ω
  rw [Fintype.card_fin] at h
  constructor
  · intro hr
    rw [hr] at h
    exact Nat.add_left_cancel <| by
      rw [← Nat.add_comm (frequencyRank ω) (n - 1), h]
      exact (Nat.sub_add_cancel hn).symm
  · intro hf
    rw [hf] at h
    exact
      ((congrArg (fun k : ℕ => k - 1) h.symm).trans
          (Nat.add_sub_cancel_left 1 (Module.finrank ℚ (lockSpan ω)))).symm

/-! ### No lock set without a zero frequency exceeds it -/

/-- **THEOREM**. A nonzero frequency gives a positive frequency rank. -/
theorem frequencyRank_pos_of_ne_zero {ω : ι → ℝ} {i : ι} (h : ω i ≠ 0) : 0 < frequencyRank ω := by
  have : FiniteDimensional ℚ (span ℚ (Set.range ω)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range ω)
  rw [frequencyRank]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨ω i, Submodule.subset_span ⟨i, rfl⟩⟩, fun hz => h (by simpa using congrArg Subtype.val hz)⟩

/-- **THEOREM**. No lock set without a zero frequency exceeds global synchrony: the lock span
has dimension at most `n - 1`. -/
theorem lockSpan_finrank_le_of_ne_zero {ω : ι → ℝ} {i : ι} (h : ω i ≠ 0) :
    Module.finrank ℚ (lockSpan ω) ≤ Fintype.card ι - 1 := by
  have hr := frequencyRank_add_lockRank ω
  have hp := frequencyRank_pos_of_ne_zero h
  omega

/-- **THEOREM**. The frequency rank vanishes exactly for the zero frequency vector. -/
theorem frequencyRank_eq_zero_iff {ω : ι → ℝ} : frequencyRank ω = 0 ↔ ∀ i, ω i = 0 := by
  have : FiniteDimensional ℚ (span ℚ (Set.range ω)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range ω)
  constructor
  · intro h i
    by_contra hi
    have hp := frequencyRank_pos_of_ne_zero hi
    omega
  · intro h
    rw [frequencyRank]
    by_cases hι : Nonempty ι
    · have : Nonempty ι := hι
      rw [funext h, Set.range_const, span_zero_singleton, finrank_bot]
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      rw [Set.range_eq_empty ω, span_empty, finrank_bot]

/-- **THEOREM**. The bound is sharp. The lock span is the whole space exactly when every
frequency is zero. -/
theorem lockSpan_finrank_eq_card_iff {ω : ι → ℝ} :
    Module.finrank ℚ (lockSpan ω) = Fintype.card ι ↔ ∀ i, ω i = 0 := by
  have h := frequencyRank_add_lockRank ω
  constructor
  · intro hr
    apply (frequencyRank_eq_zero_iff (ω := ω)).mp
    omega
  · intro hz
    have h0 : frequencyRank ω = 0 := (frequencyRank_eq_zero_iff (ω := ω)).mpr hz
    omega

/-- **THEOREM**. Each lock removes one direction: the frequency rank is `n` minus the lock
dimension. -/
theorem frequencyRank_eq_card_sub_lockRank (ω : ι → ℝ) :
    frequencyRank ω = Fintype.card ι - Module.finrank ℚ (lockSpan ω) := by
  have h := frequencyRank_add_lockRank ω
  omega

/-! ### The cost of holding locks -/

/-- **DEFINITION**. Per-step log-volume cost of holding `r` locks under the contraction `c`. -/
def lockCost (c : ℝ) (r : ℕ) : ℝ := (r : ℝ) * Real.log (1 / c)

/-- **THEOREM**. By the codimension law, the cost is the log-volume lost in one step by
contracting `r` directions by `c`. -/
theorem lockCost_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (r : ℕ) :
    lockCost c r = -Real.log (c ^ r) := by
  simp only [lockCost]
  exact (log_volume_loss_codim hc0 hc1 r).symm

/-- **THEOREM**. A held lock costs a positive amount per step; no locks cost nothing. -/
theorem lockCost_pos_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {r : ℕ} :
    0 < lockCost c r ↔ 0 < r := by
  simp only [lockCost]
  rw [mul_pos_iff_of_pos_right (log_volume_loss hc0 hc1).2, Nat.cast_pos]

/-- **THEOREM**. The cost is monotone in the number of locks held. -/
theorem lockCost_mono {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    lockCost c r₁ ≤ lockCost c r₂ := by
  simp only [lockCost]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_volume_loss hc0 hc1).2.le

/-- **THEOREM**. For a fixed contraction `0 < c < 1`, the per-step log-volume cost
`r * log (1 / c)` is strictly smaller exactly for strictly fewer locks. -/
theorem lockCost_lt_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {r₁ r₂ : ℕ} :
    lockCost c r₁ < lockCost c r₂ ↔ r₁ < r₂ := by
  simp only [lockCost]
  constructor
  · intro h
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h (log_volume_loss hc0 hc1).2.le)
  · intro h
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (log_volume_loss hc0 hc1).2

/-- **THEOREM**. Holding `r` locks for `m` steps loses `m` times the per-step cost: the volume
factor is `c ^ (r * m)`. -/
theorem lockCost_steps {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (r m : ℕ) :
    (m : ℝ) * lockCost c r = -Real.log (c ^ (r * m)) := by
  simp only [lockCost, Real.log_pow]
  rw [← (log_volume_loss hc0 hc1).1]
  push_cast
  ring

/-- **THEOREM**. A held lock keeps costing: with `r > 0` the cumulative cost grows without
bound. -/
theorem lockCost_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun m : ℕ => (m : ℝ) * lockCost c r) atTop atTop :=
  Tendsto.atTop_mul_const ((lockCost_pos_iff hc0 hc1).mpr hr) tendsto_natCast_atTop_atTop

/-! ### Fewer locks: more dimension, smaller cost -/

/-- **THEOREM**. Fewer locks means more dimension. For two frequency vectors on the same `n`
clocks, lock dimension `r₁ < r₂` holds exactly when the first keeps more dimensions:
`n - r₁ > n - r₂`. -/
theorem fewer_locks_more_dimension {n : ℕ} {ω₁ ω₂ : Fin n → ℝ} :
    Module.finrank ℚ (lockSpan ω₁) < Module.finrank ℚ (lockSpan ω₂) ↔
      n - Module.finrank ℚ (lockSpan ω₂) < n - Module.finrank ℚ (lockSpan ω₁) := by
  have h₁ := frequencyRank_add_lockRank ω₁
  have h₂ := frequencyRank_add_lockRank ω₂
  rw [Fintype.card_fin] at h₁ h₂
  omega

/-- **THEOREM**. Fewer locks means a smaller cost. For a fixed `0 < c < 1`, lock dimension
`r₁ < r₂` holds exactly when the per-step log-volume cost of `r₁` is strictly smaller. -/
theorem fewer_locks_smaller_cost {n : ℕ} {ω₁ ω₂ : Fin n → ℝ} {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    Module.finrank ℚ (lockSpan ω₁) < Module.finrank ℚ (lockSpan ω₂) ↔
      lockCost c (Module.finrank ℚ (lockSpan ω₁)) <
        lockCost c (Module.finrank ℚ (lockSpan ω₂)) :=
  (lockCost_lt_iff hc0 hc1).symm

/-- **THEOREM**. Fewer locks, more dimension, smaller cost, as one chain for a fixed
`0 < c < 1`. -/
theorem fewer_locks_iff {n : ℕ} {ω₁ ω₂ : Fin n → ℝ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Module.finrank ℚ (lockSpan ω₁) < Module.finrank ℚ (lockSpan ω₂) ↔
      n - Module.finrank ℚ (lockSpan ω₂) < n - Module.finrank ℚ (lockSpan ω₁) ∧
        lockCost c (Module.finrank ℚ (lockSpan ω₁)) <
          lockCost c (Module.finrank ℚ (lockSpan ω₂)) :=
by
  constructor
  · intro h
    exact ⟨fewer_locks_more_dimension.mp h, (fewer_locks_smaller_cost hc0 hc1).mp h⟩
  · intro h
    exact fewer_locks_more_dimension.mpr h.1

/-- **THEOREM**. A clocked system pays the most and keeps the least dimension. For `n ≥ 1`
clocks a synchronised vector has the least frequency rank, the largest lock dimension and the
largest per-step cost among frequency vectors with a nonzero frequency. -/
theorem global_clock_pays_most_keeps_least {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) {a : ℝ} (ha : a ≠ 0) {ω ψ : Fin n → ℝ} (hω : ∀ i, ω i = a) {j : Fin n}
    (hψ : ψ j ≠ 0) :
    frequencyRank ω ≤ frequencyRank ψ ∧
      Module.finrank ℚ (lockSpan ψ) ≤ Module.finrank ℚ (lockSpan ω) ∧
      lockCost c (Module.finrank ℚ (lockSpan ψ)) ≤
        lockCost c (Module.finrank ℚ (lockSpan ω)) := by
  obtain ⟨hmax, hrank⟩ := global_synchrony_maximal_lock_rank hn ha hω
  have h2 := lockSpan_finrank_le_of_ne_zero hψ
  have h3 := frequencyRank_pos_of_ne_zero hψ
  rw [Fintype.card_fin] at h2
  exact ⟨by omega, by omega, lockCost_mono hc0 hc1 (by omega)⟩

/-! ### Monotonicity -/

/-- **THEOREM**. Enlarging the integer lock lattice enlarges its rational span. -/
theorem lockSpan_mono {ω₁ ω₂ : ι → ℝ} (h : lockLattice ω₁ ≤ lockLattice ω₂) :
    lockSpan ω₁ ≤ lockSpan ω₂ := by
  simp only [lockSpan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨⟨k.val, h k.property⟩, rfl⟩

/-- **THEOREM**, ℚ-span version. A larger lock span never raises the frequency rank. -/
theorem frequencyRank_anti_monotone_span {ω₁ ω₂ : ι → ℝ} (h : lockSpan ω₁ ≤ lockSpan ω₂) :
    frequencyRank ω₂ ≤ frequencyRank ω₁ := by
  have : FiniteDimensional ℚ (lockSpan ω₂) := FiniteDimensional.finiteDimensional_submodule _
  have hle := Submodule.finrank_mono h
  have h₁ := frequencyRank_add_lockRank ω₁
  have h₂ := frequencyRank_add_lockRank ω₂
  omega

/-- **THEOREM**. Adding a lock never raises the frequency rank. -/
theorem frequencyRank_anti_monotone {ω₁ ω₂ : ι → ℝ} (h : lockLattice ω₁ ≤ lockLattice ω₂) :
    frequencyRank ω₂ ≤ frequencyRank ω₁ :=
  frequencyRank_anti_monotone_span (lockSpan_mono h)

/-- **THEOREM**. A lock outside the lock span raises the lock dimension by exactly one.
The `↑` is the carrier of the submodule join. -/
theorem finrank_sup_span_singleton {ω : ι → ℝ} {q : ι → ℚ} (hq : q ∉ lockSpan ω) :
    Module.finrank ℚ ↑(lockSpan ω ⊔ ℚ ∙ q) = Module.finrank ℚ (lockSpan ω) + 1 := by
  have : FiniteDimensional ℚ (lockSpan ω) := FiniteDimensional.finiteDimensional_submodule _
  have : FiniteDimensional ℚ (ℚ ∙ q) := FiniteDimensional.finiteDimensional_submodule _
  have hd : Disjoint (lockSpan ω) (ℚ ∙ q) := Submodule.disjoint_span_singleton_of_notMem hq
  have hq0 : q ≠ 0 := fun h => hq (by rw [h]; exact Submodule.zero_mem _)
  have h0 : Module.finrank ℚ ↑(lockSpan ω ⊓ ℚ ∙ q) = 0 := by
    rw [disjoint_iff.mp hd]
    simp
  have h := Submodule.finrank_sup_add_finrank_inf_eq (lockSpan ω) (ℚ ∙ q)
  rw [h0, finrank_span_singleton hq0] at h
  omega

/-- **THEOREM**. Adding one lock. If the new lock span lies between the old one and the old one
plus `ℚ ∙ q`, with `q` outside the old span and inside the new one, the lock dimension gains
one and the frequency rank loses one. Between-ness alone is not enough: the old span also lies
between itself and the join. -/
theorem add_lock {ω₁ ω₂ : ι → ℝ} {q : ι → ℚ} (hq : q ∉ lockSpan ω₁) (hq₂ : q ∈ lockSpan ω₂)
    (hle : lockSpan ω₁ ≤ lockSpan ω₂) (hsup : lockSpan ω₂ ≤ lockSpan ω₁ ⊔ ℚ ∙ q) :
    Module.finrank ℚ (lockSpan ω₂) = Module.finrank ℚ (lockSpan ω₁) + 1 ∧
      frequencyRank ω₁ = frequencyRank ω₂ + 1 := by
  have hjoin : lockSpan ω₁ ⊔ ℚ ∙ q ≤ lockSpan ω₂ :=
    sup_le hle ((span_singleton_le_iff_mem q (lockSpan ω₂)).mpr hq₂)
  have heq : lockSpan ω₂ = lockSpan ω₁ ⊔ ℚ ∙ q := le_antisymm hsup hjoin
  have hdim : Module.finrank ℚ (lockSpan ω₂) = Module.finrank ℚ (lockSpan ω₁) + 1 := by
    rw [heq]
    exact finrank_sup_span_singleton hq
  have h₁ := frequencyRank_add_lockRank ω₁
  have h₂ := frequencyRank_add_lockRank ω₂
  rw [hdim] at h₂
  exact ⟨hdim, by omega⟩

/-- **THEOREM**. An independent layer holds no locks: lock dimension `0` and zero cost. -/
theorem independent_layer_free {u : ι → ℝ} (hu : LinearIndependent ℚ u) (c : ℝ) :
    Module.finrank ℚ (lockSpan u) = 0 ∧ lockCost c (Module.finrank ℚ (lockSpan u)) = 0 := by
  have h := frequencyRank_add_lockRank u
  rw [(independent_layer hu).2] at h
  have h0 : Module.finrank ℚ (lockSpan u) = 0 := by omega
  exact ⟨h0, by simp [h0, lockCost]⟩

#print axioms Unification.ClockCost.frequencyRank_const
#print axioms Unification.ClockCost.global_synchrony_maximal_lock_rank
#print axioms Unification.ClockCost.lockRank_maximal_iff_rank_one
#print axioms Unification.ClockCost.frequencyRank_pos_of_ne_zero
#print axioms Unification.ClockCost.lockSpan_finrank_le_of_ne_zero
#print axioms Unification.ClockCost.frequencyRank_eq_zero_iff
#print axioms Unification.ClockCost.lockSpan_finrank_eq_card_iff
#print axioms Unification.ClockCost.frequencyRank_eq_card_sub_lockRank
#print axioms Unification.ClockCost.lockCost_eq
#print axioms Unification.ClockCost.lockCost_pos_iff
#print axioms Unification.ClockCost.lockCost_mono
#print axioms Unification.ClockCost.lockCost_lt_iff
#print axioms Unification.ClockCost.lockCost_steps
#print axioms Unification.ClockCost.lockCost_tendsto
#print axioms Unification.ClockCost.fewer_locks_more_dimension
#print axioms Unification.ClockCost.fewer_locks_smaller_cost
#print axioms Unification.ClockCost.fewer_locks_iff
#print axioms Unification.ClockCost.global_clock_pays_most_keeps_least
#print axioms Unification.ClockCost.lockSpan_mono
#print axioms Unification.ClockCost.frequencyRank_anti_monotone_span
#print axioms Unification.ClockCost.frequencyRank_anti_monotone
#print axioms Unification.ClockCost.finrank_sup_span_singleton
#print axioms Unification.ClockCost.add_lock
#print axioms Unification.ClockCost.independent_layer_free

end

end Unification.ClockCost
