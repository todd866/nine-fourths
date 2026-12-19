import Unification.PhaseSlipPeriod
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Folding as locking: the dynamics under the count

`Folding/RuleRank.lean` says what a fold *costs* -- the rank of its contact rules --
and `CollapsePrice`, `FoldHeat` and `WaitTime` say what each registration is worth
and what pays for it. None of them contains any dynamics: a rule either holds or it
does not, and the chain's modes never move. The one dynamical model tried against
data (docs/FOLD_DEPTH.md, seventh attempt) was free rhythms *waiting* to come into
alignment, and it failed on magnitude in the same direction every time: a protein
pays about a fifth of a free rhythm's cost per clock. A fold is not an alignment
waited for. It is a relation driven below its locking threshold, after which there
is nothing to wait for.

This module is that threshold, from the ontology's side.

A chain's modes have frequencies `ω`. A contact is a rule `r`, an integer relation
among them (`RuleRank`); the relation's own phase runs at the **detuning**
`Δω(r) = Σ rᵢ ωᵢ`, and the contact couples the modes it joins with strength `K`.
The relative phase obeys Adler's equation `φ' = Δω − 2K sin φ`
(`WeakEntrainment.adlerRate`). Two regimes, and the boundary between them is
premise 5's boundary -- where classical determinism in the record gives out and
reversible high-dimensional change takes over:

* `|Δω| ≤ 2K`: the relation **locks**. There is a stationary relative phase
  (`exists_stationary_phase_of_locked`), the phase at it never turns
  a trajectory sitting at it follows the equation and never turns
  (`exists_followsAdler_no_turn`), so the two modes make **no registrations of each
  other at all**: between them there is change and no time.
* `|Δω| > 2K`: the relation **slips**, once per `slipPeriod`, and each slip is a
  registration. `PhaseSlipPeriod.slip_period` gives `2π/√(Δω² − 4K²)`, which
  `slipPeriod_strictAnti_of_gt` shows falls strictly as the detuning grows: the
  rate-limiting relation of a fold is the one **closest to its threshold from
  above**, not the one with the largest detuning.

`locks_iff` is the dichotomy itself, as an iff with no side conditions beyond
`0 ≤ K`.

**The part that is new rather than borrowed.** `RuleRank.cost_insert_of_mem` says
a contact the others already force costs no registration; that is a statement
about ranks, and it reads as a convention about what counts. Here it becomes a
fact about the motion. Once a set of relations is locked, the chain's remaining
motion has a frequency vector annihilating every one of them, so every relation in
their integer span has detuning *exactly zero*
(`detuning_eq_zero_of_mem_span`) and therefore locks at **zero coupling**
(`implied_locks_without_coupling`): an implied contact does not merely cost
nothing, it needs no interaction to hold and cannot slip. A relation outside the
span has no such protection, and `exists_detuning_ne_zero` exhibits the witness.

What is **not** claimed: that the chain's modes obey Adler's equation. That is the
standard two-oscillator reduction of a coupled pair, stated here and not derived
from a force field, exactly as `RuleRank` takes its rules as given. Nor is any
folding rate predicted here; the threshold margin this module defines is a
quantity to measure along the walk `tools/folding/rulerank.py` already does, and
the measurement has not been made.
-/

noncomputable section
namespace Unification.CellBio.PhaseLock

open Unification.WeakEntrainment Unification.PhaseSlipPeriod
open Filter Real Set
open scoped Interval Topology

variable {ι : Type*} [Fintype ι]

/-! ### The detuning of a rule -/

/-- **The detuning of a rule**: the rate at which the relation's own phase runs,
when the chain's modes run at frequencies `ω`. A rule is locked when this is small
enough against its coupling, and implied when it is zero. -/
def detuning (ω : ι → ℝ) (r : ι → ℤ) : ℝ := ∑ i, (r i : ℝ) * ω i

@[simp] theorem detuning_zero (ω : ι → ℝ) : detuning ω 0 = 0 := by
  simp [detuning]

theorem detuning_add (ω : ι → ℝ) (r r' : ι → ℤ) :
    detuning ω (r + r') = detuning ω r + detuning ω r' := by
  simp only [detuning, Pi.add_apply, Int.cast_add, add_mul]
  exact Finset.sum_add_distrib

theorem detuning_zsmul (ω : ι → ℝ) (c : ℤ) (r : ι → ℤ) :
    detuning ω (c • r) = (c : ℝ) * detuning ω r := by
  simp only [detuning, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Every relation implied by locked relations has detuning exactly zero.** The
chain's motion after a set of locks runs at a frequency vector annihilating each of
them, and the detuning is linear, so it annihilates their whole integer span. -/
theorem detuning_eq_zero_of_mem_span {ω : ι → ℝ} {S : Set (ι → ℤ)}
    (hS : ∀ r ∈ S, detuning ω r = 0) {r : ι → ℤ} (hr : r ∈ Submodule.span ℤ S) :
    detuning ω r = 0 := by
  induction hr using Submodule.span_induction with
  | mem r hr => exact hS r hr
  | zero => exact detuning_zero ω
  | add a b _ _ ha hb => rw [detuning_add, ha, hb, add_zero]
  | smul c a _ ha => rw [detuning_zsmul, ha, mul_zero]

/-! ### The locking threshold -/

/-- **A relation of detuning `Δω` locks at coupling `K`** when the coupling can
absorb the detuning. At the threshold the lock is marginal; past it the relation
slips. -/
def Locks (K Δω : ℝ) : Prop := |Δω| ≤ 2 * K

/-- The margin by which a relation misses its lock: negative or zero when locked,
and the quantity whose smallest positive value sets a fold's slowest step. -/
def margin (K Δω : ℝ) : ℝ := |Δω| - 2 * K

theorem locks_iff_margin_nonpos (K Δω : ℝ) : Locks K Δω ↔ margin K Δω ≤ 0 := by
  rw [Locks, margin, sub_nonpos]

/-- **A locked relation has a stationary relative phase.** The Adler rate vanishes
at `arcsin (Δω / 2K)`: the two modes hold a fixed angle to each other for good. -/
theorem exists_stationary_phase_of_locked {K Δω : ℝ} (hK : 0 < K) (h : Locks K Δω) :
    ∃ φ : ℝ, adlerRate Δω (2 * K) φ = 0 := by
  have h2K : (0:ℝ) < 2 * K := by linarith
  have habs : |Δω / (2 * K)| ≤ 1 := by
    rw [abs_div, abs_of_pos h2K, div_le_one h2K]
    exact h
  rcases abs_le.1 habs with ⟨hlo, hhi⟩
  refine ⟨arcsin (Δω / (2 * K)), ?_⟩
  rw [adlerRate, Real.sin_arcsin hlo hhi, mul_div_cancel₀ _ (ne_of_gt h2K), sub_self]

/-- **Locked, there is a trajectory that never turns.** Take the stationary phase a
lock provides: it follows Adler's equation on every interval, and never advances by
a full turn, so the two modes complete no slip and register each other never.
Between them there is change and no time. Above the threshold no such trajectory
exists, since `WeakEntrainment.adler_no_lock` leaves the rate nowhere zero. -/
theorem exists_followsAdler_no_turn {K Dw : ℝ} (hK : 0 < K) (h : Locks K Dw) :
    ∃ phase : ℝ → ℝ, (∀ t₀ t₁ : ℝ, FollowsAdler Dw K phase t₀ t₁) ∧
      ∀ t₀ t₁ : ℝ, phase t₁ ≠ phase t₀ + 2 * π := by
  obtain ⟨φ, hφ⟩ := exists_stationary_phase_of_locked hK h
  refine ⟨fun _ => φ, fun t₀ t₁ t _ => ?_, fun t₀ t₁ hturn => ?_⟩
  · simpa only [hφ] using (hasDerivAt_const t φ)
  · simp only at hturn
    exact (mul_ne_zero two_ne_zero pi_ne_zero) (by linarith)


/-- **The dichotomy.** A relation has a stationary phase exactly when its detuning
is within twice its coupling. Below the threshold it locks; above it, there is no
angle at which the drift stops and the phase slips for ever. -/
theorem locks_iff {K Δω : ℝ} (hK : 0 ≤ K) :
    (∃ φ : ℝ, adlerRate Δω (2 * K) φ = 0) ↔ Locks K Δω := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hsin : Δω = 2 * K * Real.sin φ := by
      rw [adlerRate, sub_eq_zero] at hφ
      exact hφ
    rw [Locks, hsin, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * K)]
    have := abs_sin_le_one φ
    nlinarith [abs_nonneg (Real.sin φ)]
  · intro h
    rcases eq_or_lt_of_le hK with hK0 | hK0
    · refine ⟨0, ?_⟩
      have hΔ : Δω = 0 := by
        have := h
        rw [Locks, ← hK0] at this
        simpa using abs_nonpos_iff.1 (by simpa using this)
      simp [adlerRate, hΔ]
    · exact exists_stationary_phase_of_locked hK0 h

/-- **An implied relation locks without any coupling at all.** Its detuning is zero
(`detuning_eq_zero_of_mem_span`), so no interaction is needed to hold it and it
cannot slip. This is `RuleRank.cost_insert_of_mem` as a fact about the motion
rather than about a rank. -/
theorem implied_locks_without_coupling {ω : ι → ℝ} {S : Set (ι → ℤ)}
    (hS : ∀ r ∈ S, detuning ω r = 0) {r : ι → ℤ} (hr : r ∈ Submodule.span ℤ S) :
    Locks 0 (detuning ω r) := by
  rw [Locks, detuning_eq_zero_of_mem_span hS hr]
  simp

/-- And the lock of an implied relation is the strongest kind: its stationary phase
is *every* phase, since the Adler rate vanishes identically. -/
theorem adlerRate_eq_zero_of_detuning_zero {Δω : ℝ} (hΔ : Δω = 0) (φ : ℝ) :
    adlerRate Δω 0 φ = 0 := by
  simp [adlerRate, hΔ]

/-- A relation outside the locked span has no such protection: on a chain with one
mode still running there is a rule of nonzero detuning, which therefore needs
coupling at least half of it to hold. -/
theorem exists_detuning_ne_zero {ω : ι → ℝ} {i : ι} (hω : ω i ≠ 0) :
    ∃ r : ι → ℤ, detuning ω r ≠ 0 := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  have : detuning ω (fun j => if j = i then (1:ℤ) else 0) = ω i := by
    simp only [detuning]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [this]
  exact hω

/-- **A relation needs coupling at least half its detuning**, and exactly that at
the threshold: the price of holding a rule is a coupling, read off the detuning. -/
theorem le_of_locks {K Δω : ℝ} (h : Locks K Δω) : |Δω| / 2 ≤ K := by
  rw [Locks] at h
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-! ### Which slipping relation is rate-limiting -/

/-- **The slip period falls as the detuning grows.** So among relations above
threshold the slowest is the one *nearest* its threshold, not the one furthest
from it: a fold's rate-limiting step is its marginal relation. -/
theorem slipPeriod_strictAnti_of_gt {K : ℝ} (hK : 0 ≤ K) {a b : ℝ}
    (ha : 2 * K < a) (hab : a < b) : slipPeriod b K < slipPeriod a K := by
  have hb : 2 * K < b := lt_trans ha hab
  have hpos : (0:ℝ) < a ^ 2 - 4 * K ^ 2 := by nlinarith
  have hlt : a ^ 2 - 4 * K ^ 2 < b ^ 2 - 4 * K ^ 2 := by nlinarith
  rw [slip_period hK ha, slip_period hK hb]
  have hsa : 0 < √(a ^ 2 - 4 * K ^ 2) := Real.sqrt_pos.2 hpos
  exact div_lt_div_of_pos_left (by positivity) hsa (Real.sqrt_lt_sqrt hpos.le hlt)

/-- As a relation is driven to its threshold from above, the time between its
registrations diverges: the last approach to a lock is the slow step, and past the
threshold there are no registrations left to make. This is
`PhaseSlipPeriod.slip_period_diverges` read as the fold's own statement. -/
theorem slipPeriod_diverges_at_threshold {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun Δω => slipPeriod Δω K) (𝓝[>] (2 * K)) atTop :=
  slip_period_diverges hK

end Unification.CellBio.PhaseLock
end

section Audit
#print axioms Unification.CellBio.PhaseLock.detuning_eq_zero_of_mem_span
#print axioms Unification.CellBio.PhaseLock.exists_stationary_phase_of_locked
#print axioms Unification.CellBio.PhaseLock.locks_iff
#print axioms Unification.CellBio.PhaseLock.exists_followsAdler_no_turn
#print axioms Unification.CellBio.PhaseLock.implied_locks_without_coupling
#print axioms Unification.CellBio.PhaseLock.slipPeriod_strictAnti_of_gt
end Audit
