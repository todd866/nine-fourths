import Unification.FixedSector
import Unification.NoReentry
import Unification.PrimePulse
import Unification.PrimeRateForced
import Unification.PulseSectors

/-!
# Modelling Levin's "Ingressing Minds" inside the pulse ontology

This module models key structural claims from Michael Levin's "Ingressing Minds"
(*Philosophies* 11(5):161, 2026) inside the pulse ontology of
`Unification.FixedSector`, `Unification.PulseSectors`, `Unification.NoReentry`,
`Unification.PrimeRateForced`, and `Unification.PrimePulse`.

Each theorem below is a formal model of a structural relation inside our framework,
not empirical evidence about living organisms.

1. **Pointers and free lunches** (`flat_triangle_third_angle_forced`,
   `pointer_free_lunch`): a small finite datum (two angles of a flat triangle, or one
   calibrated value at a single winding count `k ≥ 2`) combines with a forced law to
   determine infinitely many values without separate search for each one.
2. **History independence of forced patterns** (`forced_pattern_history_independent`,
   `pulse_law_history_independent`): once the constraints and calibration match, the
   forced pattern is identical regardless of construction history; within a pulse,
   every law is identical along every finite sequence of allowed changes.
3. **Pointers underdetermine patterns** (`pointer_underdetermines_pattern`,
   `probe_record_underdetermines_hidden`, `prime_finite_pointer_underdetermines`):
   finite pointer spaces and finite-resolution records cannot uniquely identify richer
   upstream patterns, so the pointer-to-pattern mapping must be investigated rather
   than read off the pointer alone.
4. **Spectrum of agency** (`FeedbackBulk`, `IsStaticPattern`, `IsActivePattern`,
   `IsAgentialPattern`, `agency_spectrum_strict`): static (fixed-sector laws), active
   (changed by some allowed change), and agential (active, self-maintaining under the
   record-to-bulk feedback loop, with changing code) form a strict hierarchy, with
   all three grades inhabited in a concrete six-state `Bool × Fin 3` model.
5. **Pinched-off individuals** (`pinched_off_individual`,
   `pinched_off_individual_example`): a forward-closed, non-law subset `I` persists
   under every finite pulse sequence and every mobile feedback trajectory, separates
   from the generative substrate `Iᶜ` via `NoReentry.ExitWithoutReturn`, and strictly
   requires an irreversible (non-invertible) step.
6. **Forms fixed within a pulse, varying across pulses**
   (`forms_fixed_within_pulse_vary_across`, `forms_vary_across_example`): formalizes
   the Peircean option that the available laws are stable within one pulse yet differ
   across pulses with different allowed changes.
7. **Lawful exploration of the adjacent possible** (`lawClass`, `adjacentPossible`,
   `adjacent_possible_lawful`, `adjacent_possible_twoState_example`): finite
   exploration stays inside a law class (`forwardClosed_of_isLaw`) while genuinely
   moving mobile observables and sub-pulse codes.
-/

namespace Unification.Ingression

open Unification.DimensionalPulse
open Unification.FixedSector
open Unification.NoReentry
open Unification.PrimePulse
open Unification.PrimeRateForced
open Unification.PulseSectors

/-! ## 1. Pointers and free lunches -/

section FreeLunch

/-- Three interior angles of a flat Euclidean triangle summing to `π`. -/
structure FlatTriangle where
  a : ℝ
  b : ℝ
  c : ℝ
  sum_eq : a + b + c = Real.pi

/-- Flat-triangle warm-up (Levin §5): in flat space, specifying two angles determines
the third without any separate search for it. -/
theorem flat_triangle_third_angle_forced (t₁ t₂ : FlatTriangle)
    (ha : t₁.a = t₂.a) (hb : t₁.b = t₂.b) :
    t₁.c = t₂.c := by
  linarith [t₁.sum_eq, t₂.sum_eq]

/-- A real-valued record on positive winding counts obeying Erdős's minimal law
constraints: additivity on coprime windings and order monotonicity. -/
def IsForcedRateLaw (E : ℕ → ℝ) : Prop :=
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m.Coprime n → E (m * n) = E m + E n) ∧
  MonotoneOn E (Set.Ici 1)

/-- Pointer free lunch: under `IsForcedRateLaw`, a single finite calibration pointer
`(k, E k)` at any anchor `k ≥ 2` fixes the entire infinite family `n ↦ E n` for all
positive integers `n ≥ 1`. When the single calibration value is positive, it also
fixes the exact collision code of `primePulse` across all of `ℕ+`. -/
theorem pointer_free_lunch {E : ℕ → ℝ} (hE : IsForcedRateLaw E) {k : ℕ} (hk : 2 ≤ k) :
    (∀ n : ℕ, 1 ≤ n → E n = E k * Real.log n / Real.log k) ∧
    (0 < E k → ∀ m n : ℕ+, E m = E n ↔ primePulse.code m n) := by
  obtain ⟨c, hc_nonneg, hc⟩ := record_forced_log_of_coprime hE.1 hE.2
  have hk_pos : 1 ≤ k := le_trans (by decide) hk
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hk)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt
  have hlogk_ne : Real.log (k : ℝ) ≠ 0 := hlogk_pos.ne'
  have hc_eq : c = E k / Real.log k := by
    rw [hc k hk_pos]
    field_simp [hlogk_ne]
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [hc n hn, hc_eq]
    ring
  · intro hEk_pos m n
    have hc_pos : 0 < c := by
      rw [hc_eq]
      exact div_pos hEk_pos hlogk_pos
    have hscale : ∀ p : ℕ+, E p = c * primePulse.record p := by
      intro p
      rw [primePulse_record_eq_log]
      exact hc p p.pos
    exact primePulse_record_code_of_pos_scale hc_pos hscale m n

end FreeLunch

/-! ## 2. History independence of forced patterns -/

section HistoryIndependence

/-- Two constructions satisfying the forced rate-law constraints and sharing one
calibration anchor `k ≥ 2` yield the exact same infinite pattern on all `n ≥ 1`,
regardless of how each construction was produced. -/
theorem forced_pattern_history_independent {E₁ E₂ : ℕ → ℝ}
    (h₁ : IsForcedRateLaw E₁) (h₂ : IsForcedRateLaw E₂)
    {k : ℕ} (hk : 2 ≤ k) (hcal : E₁ k = E₂ k) :
    ∀ n : ℕ, 1 ≤ n → E₁ n = E₂ n := by
  intro n hn
  rw [(pointer_free_lunch h₁ hk).1 n hn, (pointer_free_lunch h₂ hk).1 n hn, hcal]

/-- Within a pulse bulk `b`, any law takes the exact same value after arbitrary finite
pulse histories starting from any two states in the same fixed-sector class. -/
theorem pulse_law_history_independent {M S V : Type*} [Monoid M]
    (b : Bulk M S) {L : S → V} (hL : b.IsLaw L)
    {s₁ s₂ : S} (hfixed : b.toFixed s₁ = b.toFixed s₂) (w₁ w₂ : List M) :
    L (applySeq b w₁ s₁) = L (applySeq b w₂ s₂) := by
  rw [laws_invariant_within_pulse b hL w₁ s₁, laws_invariant_within_pulse b hL w₂ s₂]
  exact b.isLaw_respects_orbitRel hL (Quotient.exact hfixed)

end HistoryIndependence

/-! ## 3. Pointers underdetermine patterns -/

section Underdetermination

/-- Finite-pointer underdetermination: whenever a finite pointer space `P` has
strictly fewer states than the range of realized patterns, two states share the same
pointer while carrying different patterns, so no decoding map `P → Pattern` can read
the pattern off the pointer alone. Reuses `DimensionalPulse.Pulse.direct_collapse_merges`. -/
theorem pointer_underdetermines_pattern {S P Pattern : Type*} [Finite P]
    (ptr : S → P) (pattern : S → Pattern)
    (hcard : Nat.card P < Nat.card (Set.range pattern)) :
    (∃ s₁ s₂ : S, ptr s₁ = ptr s₂ ∧ pattern s₁ ≠ pattern s₂) ∧
    ¬ ∃ decode : P → Pattern, ∀ s : S, decode (ptr s) = pattern s := by
  classical
  let witness : Set.range pattern → S := fun y => Classical.choose y.property
  have hwitness (y : Set.range pattern) : pattern (witness y) = y.val :=
    Classical.choose_spec y.property
  obtain ⟨y₁, y₂, hne, heq⟩ :=
    Pulse.direct_collapse_merges (fun y : Set.range pattern => ptr (witness y)) hcard
  have hpat_ne : pattern (witness y₁) ≠ pattern (witness y₂) := by
    rw [hwitness y₁, hwitness y₂]
    exact fun h => hne (Subtype.ext h)
  refine ⟨⟨witness y₁, witness y₂, heq, hpat_ne⟩, ?_⟩
  rintro ⟨decode, hdec⟩
  apply hpat_ne
  rw [← hdec (witness y₁), ← hdec (witness y₂), heq]

/-- Probe-boundary underdetermination (reusing `FixedSector.ProbeSystem.label_identifiable_iff`):
if two states produce identical readings on every finite probe sequence while differing
on a hidden pattern, no function of the reconstructed predictive state recovers the pattern. -/
theorem probe_record_underdetermines_hidden {State Probe Reading Pattern : Type*}
    (sys : ProbeSystem State Probe Reading) (pattern : State → Pattern)
    (hblind : ∃ s₁ s₂ : State, sys.profile s₁ = sys.profile s₂ ∧ pattern s₁ ≠ pattern s₂) :
    ¬ ∃ recover : sys.PredictiveState → Pattern, ∀ s : State, recover (sys.recordState s) = pattern s := by
  intro hrec
  have hident := (sys.label_identifiable_iff pattern).mp hrec
  obtain ⟨s₁, s₂, hprof, hne⟩ := hblind
  exact hne (hident s₁ s₂ hprof)

/-- Concrete prime-pulse underdetermination (reusing `PrimePulse.prime_finite_readout_collides`):
for any positive readout grain `δ > 0`, the quantized pointer `n ↦ ⌊log n / δ⌋₊ * δ`
collides on two distinct positive integers, so no decoder from the quantized pointer
can recover either the exact prime factorization (`primePulse.lift`) or the exact
prime-pulse record. -/
theorem prime_finite_pointer_underdetermines {δ : ℝ} (hδ : 0 < δ) :
    let qPtr : ℕ+ → ℝ := fun n => (⌊primePulse.record n / δ⌋₊ : ℝ) * δ
    (∃ m n : ℕ+, m ≠ n ∧ qPtr m = qPtr n ∧
      primePulse.lift m ≠ primePulse.lift n ∧ primePulse.record m ≠ primePulse.record n) ∧
    (¬ ∃ decode : ℝ → Primes.PrimeSpace, ∀ n : ℕ+, decode (qPtr n) = primePulse.lift n) := by
  dsimp only
  let k : ℕ := ⌈2 / δ⌉₊ + 2
  have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by
    have : 2 ≤ k := Nat.le_add_left 2 ⌈2 / δ⌉₊
    exact_mod_cast this
  have hk_gt : 2 / δ < (k : ℝ) := by
    have hceil : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil (2 / δ)
    have hcast : (k : ℝ) = (⌈2 / δ⌉₊ : ℝ) + 2 := by
      dsimp [k]
      push_cast
      ring
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  let N : ℕ := k * k
  have hN_cast : (N : ℝ) = (k : ℝ) ^ 2 := by
    dsimp [N]
    push_cast
    ring
  have hlogN : Real.log (N : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
    rw [hN_cast, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hk_pos]
  have hN_bound : Real.log (N : ℝ) / δ + 1 < (N : ℝ) := by
    have hdiv : Real.log (N : ℝ) / δ ≤ (2 / δ) * ((k : ℝ) - 1) := by
      have h1 := div_le_div_of_nonneg_right hlogN hδ.le
      calc
        Real.log (N : ℝ) / δ ≤ (2 * ((k : ℝ) - 1)) / δ := h1
        _ = (2 / δ) * ((k : ℝ) - 1) := by ring
    have hmul : (2 / δ) * ((k : ℝ) - 1) < (k : ℝ) * ((k : ℝ) - 1) :=
      mul_lt_mul_of_pos_right hk_gt hkm1_pos
    rw [hN_cast] at hdiv ⊢
    nlinarith
  obtain ⟨m, n, _, _, hmn, hcol⟩ := prime_finite_readout_collides hδ hN_bound
  have hlift_ne : primePulse.lift m ≠ primePulse.lift n :=
    fun h => hmn (primePulse.lift_injective h)
  have hrec_ne : primePulse.record m ≠ primePulse.record n :=
    fun h => hmn ((primePulse_code_trivial m n).mp h)
  refine ⟨⟨m, n, hmn, hcol, hlift_ne, hrec_ne⟩, ?_⟩
  rintro ⟨decode, hdec⟩
  apply hlift_ne
  rw [← hdec m, ← hdec n, hcol]

end Underdetermination

/-! ## 4. Spectrum of agency: static, active, and agential patterns -/

section AgencySpectrum

/-- A pulse bulk equipped with a record-driven feedback loop `s ↦ next s (record s)`
whose closed-loop updates are realized by allowed changes of the bulk (so they preserve
the fixed sector and every law). -/
structure FeedbackBulk (M S R : Type*) [Monoid M] where
  bulk : Bulk M S
  record : S → R
  next : S → R → S
  mobile_only : ∀ s : S, ∃ m : M, next s (record s) = bulk.act m s

namespace FeedbackBulk

variable {M S R : Type*} [Monoid M]

/-- One closed-loop feedback step. -/
def step (fb : FeedbackBulk M S R) (s : S) : S :=
  feedbackStep fb.record fb.next s

/-- `n` iterations of the closed-loop feedback step. -/
def iter (fb : FeedbackBulk M S R) (n : ℕ) (s : S) : S :=
  feedbackIter fb.record fb.next n s

/-- Every closed-loop trajectory preserves the bulk's fixed sector and every law. -/
theorem preserves_fixedSector (fb : FeedbackBulk M S R) (n : ℕ) (s : S) :
    fb.bulk.toFixed (fb.iter n s) = fb.bulk.toFixed s ∧
      ∀ {V : Type*} (L : S → V), fb.bulk.IsLaw L → L (fb.iter n s) = L s :=
  feedback_preserves_fixedSector fb.bulk fb.record fb.next fb.mobile_only n s

end FeedbackBulk

/-- **Static grade**: a pattern `P ⊆ S` whose membership is invariant under every
allowed change of the bulk (belongs to the fixed sector). -/
def IsStaticPattern {M S : Type*} [Monoid M] (b : Bulk M S) (P : Set S) : Prop :=
  b.IsLaw (fun s => s ∈ P)

/-- **Active grade**: a pattern `P ⊆ S` whose membership is altered by at least one
allowed change of the bulk (resolves part of the mobile sector). -/
def IsActivePattern {M S : Type*} [Monoid M] (b : Bulk M S) (P : Set S) : Prop :=
  ¬ b.IsLaw (fun s => s ∈ P)

/-- Self-maintenance under the record-to-bulk feedback loop: every feedback step maps
`P` into `P`. -/
def FeedbackForwardClosed {M S R : Type*} [Monoid M]
    (fb : FeedbackBulk M S R) (P : Set S) : Prop :=
  ∀ s : S, s ∈ P → fb.step s ∈ P

/-- **Agential grade**: a pattern `P ⊆ S` that is active (not a static law of the
bulk), self-maintaining under the record-to-bulk feedback loop, and dynamic in its
code inside `P` (some state in `P` changes its code under feedback while remaining in `P`). -/
def IsAgentialPattern {M S R Code : Type*} [Monoid M]
    (fb : FeedbackBulk M S R) (code : S → Code) (P : Set S) : Prop :=
  IsActivePattern fb.bulk P ∧
  FeedbackForwardClosed fb P ∧
  ∃ s ∈ P, code (fb.step s) ≠ code s

theorem static_iff_compatible {M S : Type*} [Monoid M] (b : Bulk M S) (P : Set S) :
    IsStaticPattern b P ↔ CompatibleRecord b (fun s => s ∈ P) :=
  (compatibleRecord_iff_isLaw b (fun s => s ∈ P)).symm

theorem static_disjoint_active {M S : Type*} [Monoid M] (b : Bulk M S) (P : Set S) :
    IsStaticPattern b P → ¬ IsActivePattern b P :=
  fun hstatic hactive => hactive hstatic

theorem active_splits_fixedSector {M S : Type*} [Monoid M] (b : Bulk M S) (P : Set S)
    (hactive : IsActivePattern b P) :
    ∃ s t : S, b.toFixed s = b.toFixed t ∧ (s ∈ P) ≠ (t ∈ P) :=
  b.non_law_splits_fixedSector (fun s => s ∈ P) hactive

theorem feedbackForwardClosed_iter {M S R : Type*} [Monoid M]
    (fb : FeedbackBulk M S R) {P : Set S} (hclosed : FeedbackForwardClosed fb P)
    (n : ℕ) {s : S} (hs : s ∈ P) :
    fb.iter n s ∈ P := by
  induction n with
  | zero => exact hs
  | succ k ih =>
    change feedbackIter fb.record fb.next (k + 1) s ∈ P
    rw [feedbackIter_succ]
    exact hclosed (fb.iter k s) ih

theorem agential_imp_active {M S R Code : Type*} [Monoid M]
    (fb : FeedbackBulk M S R) (code : S → Code) (P : Set S)
    (hag : IsAgentialPattern fb code P) :
    IsActivePattern fb.bulk P :=
  hag.1

theorem agential_disjoint_static {M S R Code : Type*} [Monoid M]
    (fb : FeedbackBulk M S R) (code : S → Code) (P : Set S)
    (hag : IsAgentialPattern fb code P) :
    ¬ IsStaticPattern fb.bulk P :=
  fun hstatic => hag.1 hstatic

theorem agential_persists_iter {M S R Code : Type*} [Monoid M]
    (fb : FeedbackBulk M S R) (code : S → Code) (P : Set S)
    (hag : IsAgentialPattern fb code P) (n : ℕ) {s : S} (hs : s ∈ P) :
    fb.iter n s ∈ P :=
  feedbackForwardClosed_iter fb hag.2.1 n hs

/-! ### Concrete six-state agency spectrum (`Bool × Fin 3`) -/

/-- Forward 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
def cycle3Fwd : Equiv.Perm (Fin 3) :=
  Equiv.addRight (1 : Fin 3)

/-- Backward 3-cycle `0 ↦ 2 ↦ 1 ↦ 0` on `Fin 3`. -/
def cycle3Bwd : Equiv.Perm (Fin 3) :=
  Equiv.addRight (2 : Fin 3)

/-- Concrete product bulk on `Bool × Fin 3`: bootstrap coordinate `Bool` is fixed while
permutations `Equiv.Perm (Fin 3)` move the three-state mobile sector. -/
def agencyBulk : Bulk (Equiv.Perm (Fin 3)) (Bool × Fin 3) :=
  prodBulk (Equiv.Perm (Fin 3)) Bool (Fin 3)

/-- Sub-pulse hosted in `agencyBulk`, reusing `FixedSector.twoStateSubPulse`:
* mobile states `0` and `1` have the collapsed 1-class code (`twoStateSubPulse (f, false)`);
* mobile state `2` has the separated 2-class code (`twoStateSubPulse (f, true)`). -/
def agencySubPulse (s : Bool × Fin 3) : Pulse Bool Bool Bool :=
  twoStateSubPulse (s.1, decide (s.2 = 2))

/-- Two-input record of `agencySubPulse`: `(f, f)` when collapsed (`x = 0, 1`) and
`(f, !f)` when separated (`x = 2`). -/
def agencyRecord (s : Bool × Fin 3) : Bool × Bool :=
  ((agencySubPulse s).record false, (agencySubPulse s).record true)

/-- Record-driven mobile controller: a collapsed record (`rec.1 == rec.2`) advances
by `cycle3Fwd`; a separated record (`rec.1 != rec.2`) steps back by `cycle3Bwd`. -/
def agencyCtrl (rec : Bool × Bool) : Equiv.Perm (Fin 3) :=
  if rec.1 == rec.2 then cycle3Fwd else cycle3Bwd

/-- Concrete `FeedbackBulk` on `Bool × Fin 3`:
* `(f, 0) ↦ (f, 1)` (enters the agential basin);
* `(f, 1) ↦ (f, 2)` and `(f, 2) ↦ (f, 1)` (self-maintaining oscillation with changing code). -/
def agencyFeedbackBulk : FeedbackBulk (Equiv.Perm (Fin 3)) (Bool × Fin 3) (Bool × Bool) where
  bulk := agencyBulk
  record := agencyRecord
  next s rec := agencyBulk.act (agencyCtrl rec) s
  mobile_only s := ⟨agencyCtrl (agencyRecord s), rfl⟩

/-- Static pattern: the fixed bootstrap bit equals `true`. -/
def staticExamplePattern : Set (Bool × Fin 3) :=
  { s | s.1 = true }

/-- Active but non-agential pattern: the mobile sector is in the transient state `0`
(feedback immediately exits it to `1`). -/
def activeNonAgentialPattern : Set (Bool × Fin 3) :=
  { s | s.2 = 0 }

/-- Agential pattern: the self-maintaining mobile cycle `{1, 2}` (can be disrupted by
an external allowed change into `0`, yet maintains itself indefinitely under feedback
while oscillating its sub-pulse collision code at every step). -/
def agentialExamplePattern : Set (Bool × Fin 3) :=
  { s | s.2 = 1 ∨ s.2 = 2 }

private theorem agency_step_at (f : Bool) :
    agencyFeedbackBulk.step (f, 0) = (f, 1) ∧
    agencyFeedbackBulk.step (f, 1) = (f, 2) ∧
    agencyFeedbackBulk.step (f, 2) = (f, 1) := by
  cases f <;> refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- Strict separation and inhabitation of all three agency grades in the concrete
six-state `Bool × Fin 3` feedback bulk:
1. `staticExamplePattern` is static (and neither active nor agential, and nontrivial);
2. `activeNonAgentialPattern` is active, NOT static, and NOT agential;
3. `agentialExamplePattern` is agential (hence active and NOT static), persists along
   every `n`-step feedback trajectory, and changes its sub-pulse collision code on
   every step inside the pattern;
4. the feedback update genuinely depends on the record. -/
theorem agency_spectrum_strict :
    (IsStaticPattern agencyFeedbackBulk.bulk staticExamplePattern ∧
      ¬ IsActivePattern agencyFeedbackBulk.bulk staticExamplePattern ∧
      ¬ IsAgentialPattern agencyFeedbackBulk (fun s => (agencySubPulse s).code) staticExamplePattern ∧
      (true, (0 : Fin 3)) ∈ staticExamplePattern ∧ (false, (0 : Fin 3)) ∉ staticExamplePattern) ∧
    (IsActivePattern agencyFeedbackBulk.bulk activeNonAgentialPattern ∧
      ¬ IsStaticPattern agencyFeedbackBulk.bulk activeNonAgentialPattern ∧
      ¬ IsAgentialPattern agencyFeedbackBulk (fun s => (agencySubPulse s).code)
          activeNonAgentialPattern) ∧
    (IsAgentialPattern agencyFeedbackBulk (fun s => (agencySubPulse s).code) agentialExamplePattern ∧
      ¬ IsStaticPattern agencyFeedbackBulk.bulk agentialExamplePattern ∧
      (∀ s ∈ agentialExamplePattern, ∀ n : ℕ, agencyFeedbackBulk.iter n s ∈ agentialExamplePattern) ∧
      (∀ s ∈ agentialExamplePattern,
        (agencySubPulse (agencyFeedbackBulk.step s)).code ≠ (agencySubPulse s).code)) ∧
    (agencyFeedbackBulk.next (false, 1) (false, false) ≠
      agencyFeedbackBulk.next (false, 1) (false, true)) := by
  have hstat : IsStaticPattern agencyFeedbackBulk.bulk staticExamplePattern :=
    fun _ _ => rfl
  have hact_active : IsActivePattern agencyFeedbackBulk.bulk activeNonAgentialPattern := by
    intro hlaw
    have h0 := hlaw cycle3Fwd (false, 0)
    have hmem : (false, (0 : Fin 3)) ∈ activeNonAgentialPattern := rfl
    have h1 : agencyBulk.act cycle3Fwd (false, 0) ∈ activeNonAgentialPattern := Eq.mp h0.symm hmem
    change (1 : Fin 3) = 0 at h1
    exact absurd h1 (by decide)
  have hact_not_ag :
      ¬ IsAgentialPattern agencyFeedbackBulk (fun s => (agencySubPulse s).code)
          activeNonAgentialPattern := by
    rintro ⟨_, hfc, _⟩
    have h1 := hfc (false, 0) rfl
    rw [(agency_step_at false).1] at h1
    change (1 : Fin 3) = 0 at h1
    exact absurd h1 (by decide)
  have hag_active : IsActivePattern agencyFeedbackBulk.bulk agentialExamplePattern := by
    intro hlaw
    have h2 := hlaw cycle3Fwd (false, 2)
    have hmem : (false, (2 : Fin 3)) ∈ agentialExamplePattern := Or.inr rfl
    have h0 : agencyBulk.act cycle3Fwd (false, 2) ∈ agentialExamplePattern := Eq.mp h2.symm hmem
    change (0 : Fin 3) = 1 ∨ (0 : Fin 3) = 2 at h0
    rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)
  have hag_fc : FeedbackForwardClosed agencyFeedbackBulk agentialExamplePattern := by
    rintro ⟨f, x⟩ hx
    rcases hx with rfl | rfl
    · rw [(agency_step_at f).2.1]
      exact Or.inr rfl
    · rw [(agency_step_at f).2.2]
      exact Or.inl rfl
  have hcode_ne : ∀ s ∈ agentialExamplePattern,
      (agencySubPulse (agencyFeedbackBulk.step s)).code ≠ (agencySubPulse s).code := by
    rintro ⟨f, x⟩ hx
    have hbase := (twoState_code_changes_laws_fixed.{0} f).2.1
    rcases hx with rfl | rfl
    · rw [(agency_step_at f).2.1]
      exact hbase
    · rw [(agency_step_at f).2.2]
      exact hbase.symm
  have hag : IsAgentialPattern agencyFeedbackBulk (fun s => (agencySubPulse s).code)
      agentialExamplePattern :=
    ⟨hag_active, hag_fc, (false, 1), Or.inl rfl, hcode_ne (false, 1) (Or.inl rfl)⟩
  have hdep : agencyFeedbackBulk.next (false, 1) (false, false) ≠
      agencyFeedbackBulk.next (false, 1) (false, true) := by
    change ((false, (2 : Fin 3)) : Bool × Fin 3) ≠ (false, 0)
    decide
  refine ⟨⟨hstat, static_disjoint_active _ _ hstat,
      fun h => agential_disjoint_static _ _ _ h hstat, rfl, by change (false : Bool) ≠ true; decide⟩,
    ⟨hact_active, hact_active, hact_not_ag⟩,
    ⟨hag, agential_disjoint_static _ _ _ hag,
      fun s hs n => agential_persists_iter _ _ _ hag n hs, hcode_ne⟩,
    hdep⟩

end AgencySpectrum

/-! ## 5. Pinched-off individuals and irreversibility -/

section PinchedOff

/-- **Pinched-off individual**: a forward-closed, non-law subset `I ⊆ S` of a bulk `b`
persists along every finite pulse sequence, persists under every mobile feedback loop
on `b`, is not a law of `b`, separates from the generative substrate `Iᶜ` as an
`ExitWithoutReturn` transition, and strictly forces the existence of an irreversible
(non-invertible) allowed change in `M` (with every pinching-off step lacking a left inverse). -/
theorem pinched_off_individual {M S : Type*} [Monoid M] (b : Bulk M S) (I : Set S)
    (hclosed : ForwardClosed b I) (hnonlaw : ¬ b.IsLaw (fun s => s ∈ I)) :
    (∀ s ∈ I, ∀ w : List M, applySeq b w s ∈ I) ∧
    (∀ {R : Type*} (fb : FeedbackBulk M S R), fb.bulk = b →
      FeedbackForwardClosed fb I ∧ ∀ s ∈ I, ∀ n : ℕ, fb.iter n s ∈ I) ∧
    (¬ b.IsLaw (fun s => s ∈ I)) ∧
    ExitWithoutReturn b Iᶜ ∧
    (∃ m : M, ¬ IsUnit m) ∧
    (∀ s ∉ I, ∀ m : M, b.act m s ∈ I → ∀ m' : M, m' * m ≠ 1) := by
  have hcompl_closed : ForwardClosed b (Iᶜ)ᶜ := by
    simpa only [compl_compl] using hclosed
  have hexit : ∃ s ∈ Iᶜ, ∃ m : M, b.act m s ∉ Iᶜ := by
    obtain ⟨m, s, hne⟩ := b.non_law_record_changes (fun x => x ∈ I) hnonlaw
    by_cases hs : s ∈ I
    · have hms : b.act m s ∈ I := hclosed m s hs
      exact absurd (propext ⟨fun _ => hs, fun _ => hms⟩) hne
    · have hms : b.act m s ∈ I := by
        by_contra hnot
        exact hne (propext ⟨fun h => (hnot h).elim, fun h => (hs h).elim⟩)
      exact ⟨s, hs, m, fun h => h hms⟩
  have hewr : ExitWithoutReturn b Iᶜ :=
    (exitWithoutReturn_iff_compl_forwardClosed b Iᶜ).mpr ⟨hexit, hcompl_closed⟩
  refine ⟨fun s hs w => forwardClosed_applySeq b hclosed w hs, ?_, hnonlaw, hewr,
    exists_irreversible_of_exitWithoutReturn b Iᶜ hewr, ?_⟩
  · intro R fb hfb
    have hfc : FeedbackForwardClosed fb I := by
      intro s hs
      obtain ⟨m, hm⟩ := fb.mobile_only s
      change fb.next s (fb.record s) ∈ I
      rw [hm, hfb]
      exact hclosed m s hs
    exact ⟨hfc, fun s hs n => feedbackForwardClosed_iter fb hfc n hs⟩
  · intro s hs m hms
    exact exit_step_not_left_invertible b Iᶜ hcompl_closed hs (fun h => h hms)

/-- Feedback loop on `NoReentry.exitBulk`: states in the generative substrate (`c = r`)
irreversibly pinch off via `ExitMonoid.shedOp`, while pinched-off states (`c ≠ r`)
oscillate via `ExitMonoid.mobileToggle`. -/
def pinchFeedbackBulk : FeedbackBulk ExitMonoid (Bool × Bool) (Bool × Bool) where
  bulk := exitBulk
  record := id
  next s rec :=
    exitBulk.act (if rec.1 == rec.2 then ExitMonoid.shedOp else ExitMonoid.mobileToggle) s
  mobile_only s :=
    ⟨if s.1 == s.2 then ExitMonoid.shedOp else ExitMonoid.mobileToggle, rfl⟩

/-- Concrete pinched-off agential individual reusing `NoReentry.exitBulk`,
`NoReentry.exitCodeLayer`, and `FixedSector.twoStateSubPulse`:
the separated set `I = exitCodeLayer.compatibleSetᶜ` is forward-closed, not a law,
exhibits `ExitWithoutReturn` from the substrate, requires the irreversible step
`ExitMonoid.shedOp`, and is itself an agential pattern whose sub-pulse collision code
oscillates on every feedback step. -/
theorem pinched_off_individual_example :
    let I : Set (Bool × Bool) := exitCodeLayer.compatibleSetᶜ
    (∀ s ∈ I, ∀ w : List ExitMonoid, applySeq exitBulk w s ∈ I) ∧
    (¬ exitBulk.IsLaw (fun s => s ∈ I)) ∧
    ExitWithoutReturn exitBulk Iᶜ ∧
    (¬ IsUnit ExitMonoid.shedOp) ∧
    IsAgentialPattern pinchFeedbackBulk (fun s => (twoStateSubPulse s).code) I := by
  dsimp only
  let I : Set (Bool × Bool) := exitCodeLayer.compatibleSetᶜ
  have hclosed : ForwardClosed exitBulk I := exitBulk_compl_forwardClosed
  have hnonlaw : ¬ exitBulk.IsLaw (fun s => s ∈ I) := by
    intro hlaw
    have h0 := hlaw ExitMonoid.shedOp (false, false)
    have hmem : exitBulk.act ExitMonoid.shedOp (false, false) ∈ I :=
      exitBulk_exit_without_return.2.1
    have h0mem : (false, false) ∈ I := Eq.mp h0 hmem
    exact h0mem rfl
  have hmain := pinched_off_individual exitBulk I hclosed hnonlaw
  have hnot_unit : ¬ IsUnit ExitMonoid.shedOp := by
    rintro ⟨u, hu⟩
    have hinv : (u⁻¹ : ExitMonoidˣ).val * ExitMonoid.shedOp = 1 := by
      rw [← hu]
      exact u.inv_mul
    exact hmain.2.2.2.2.2 (false, false) (fun h => h rfl) ExitMonoid.shedOp
      exitBulk_exit_without_return.2.1 (u⁻¹ : ExitMonoidˣ).val hinv
  have hstep_ft : pinchFeedbackBulk.step (false, true) = (true, false) := rfl
  have hcode_ne :
      (twoStateSubPulse (pinchFeedbackBulk.step (false, true))).code ≠
        (twoStateSubPulse (false, true)).code := by
    rw [hstep_ft]
    intro heq
    have hcoll : (twoStateSubPulse (true, false)).code false true := rfl
    have hcoll' : (twoStateSubPulse (false, true)).code false true := by
      rw [← heq]
      exact hcoll
    change (twoStateSubPulse (false, true)).record false =
      (twoStateSubPulse (false, true)).record true at hcoll'
    exact absurd hcoll' (by decide)
  have hag : IsAgentialPattern pinchFeedbackBulk (fun s => (twoStateSubPulse s).code) I :=
    ⟨hnonlaw, (hmain.2.1 pinchFeedbackBulk rfl).1,
      (false, true), by change (true : Bool) ≠ false; decide, hcode_ne⟩
  exact ⟨hmain.1, hnonlaw, hmain.2.2.2.1, hnot_unit, hag⟩

end PinchedOff

/-! ## 6. Peirce: forms are fixed within a pulse but vary across pulses -/

section PeirceanForms

universe u

/-- Forms (laws) are fixed along every finite sequence within a pulse, yet the set of
available forms strictly depends on which pulse acts on the bulk (reusing
`PulseSectors.laws_invariant_within_pulse` and `PulseSectors.laws_ssubset_of_extra_change`). -/
theorem forms_fixed_within_pulse_vary_across {M₁ M₂ S : Type*} [Monoid M₁] [Monoid M₂]
    (b₁ : Bulk M₁ S) (b₂ : Bulk M₂ S)
    (horb : ∀ (m₂ : M₂) (s : S), b₁.orbitRel s (b₂.act m₂ s))
    (hextra : ∃ (m₁ : M₁) (s : S), ¬ b₂.orbitRel s (b₁.act m₁ s)) :
    (∀ {V : Type u} (f : S → V), f ∈ b₁.laws V → ∀ (w : List M₁) (s : S), f (applySeq b₁ w s) = f s) ∧
    (∀ {V : Type u} (f : S → V), f ∈ b₂.laws V → ∀ (w : List M₂) (s : S), f (applySeq b₂ w s) = f s) ∧
    (b₁.laws b₂.OrbitQuotient ⊂ b₂.laws b₂.OrbitQuotient) ∧
    (b₂.toFixed ∈ b₂.laws b₂.OrbitQuotient ∧ b₂.toFixed ∉ b₁.laws b₂.OrbitQuotient) := by
  have hss := laws_ssubset_of_extra_change b₁ b₂ horb hextra
  have hnot : b₂.toFixed ∉ b₁.laws b₂.OrbitQuotient := by
    intro hlaw
    obtain ⟨m₁, s, hnot⟩ := hextra
    exact hnot (Quotient.exact (hlaw m₁ s).symm)
  exact ⟨fun _ hf w s => laws_invariant_within_pulse b₁ hf w s,
    fun _ hf w s => laws_invariant_within_pulse b₂ hf w s,
    hss, b₂.toFixed_isLaw, hnot⟩

/-- Concrete instance of `forms_fixed_within_pulse_vary_across` on `Bool × Bool`:
a freer pulse (`Flip × Flip` moving both coordinates) has strictly fewer forms than
`twoStateBulk` (which moves only the mobile coordinate while holding the bootstrap bit fixed). -/
def freeTwoStateBulk : Bulk (Flip × Flip) (Bool × Bool) where
  action := flipPairAction

theorem forms_vary_across_example :
    freeTwoStateBulk.laws twoStateBulk.OrbitQuotient ⊂
      twoStateBulk.laws twoStateBulk.OrbitQuotient := by
  refine (forms_fixed_within_pulse_vary_across.{0} freeTwoStateBulk twoStateBulk ?_ ?_).2.2.1
  · intro m₂ s
    exact Relation.EqvGen.rel s (twoStateBulk.act m₂ s) ⟨(Flip.keep, m₂), rfl⟩
  · refine ⟨(Flip.toggle, Flip.keep), (false, false), ?_⟩
    intro hrel
    have hfst : Prod.fst (false, false) = Prod.fst (true, false) :=
      twoStateBulk.isLaw_respects_orbitRel (mobile_change_keeps_laws id) hrel
    exact absurd hfst (by decide)

end PeirceanForms

/-! ## 7. Structured latent space and lawful exploration of the adjacent possible -/

section AdjacentPossible

universe u v

variable {M S : Type*} [Monoid M]

/-- The law class (fixed-sector fibre) of a state `s₀`: all states sharing the same
fixed-sector projection as `s₀`. -/
def lawClass (b : Bulk M S) (s₀ : S) : Set S :=
  { s : S | b.toFixed s = b.toFixed s₀ }

/-- The adjacent possible reachable from `s₀` by finite sequences of allowed changes. -/
def adjacentPossible (b : Bulk M S) (s₀ : S) : Set S :=
  { t : S | ∃ w : List M, applySeq b w s₀ = t }

theorem mem_lawClass_isLaw (b : Bulk M S) (s₀ : S) :
    b.IsLaw (fun s => s ∈ lawClass b s₀) := by
  intro m s
  change (b.toFixed (b.act m s) = b.toFixed s₀) = (b.toFixed s = b.toFixed s₀)
  rw [b.toFixed_isLaw m s]

/-- **Lawful adjacent possible**:
1. Every law class and its complement are forward-closed (`forwardClosed_of_isLaw`).
2. Finite exploration (`adjacentPossible b s₀`) never leaves `lawClass b s₀` and
   preserves every law of the bulk.
3. For every mobile (non-law) observable `mob : S → A`, there exist a state `s` and
   an adjacent state `t ∈ adjacentPossible b s` that stays inside `lawClass b s`
   (preserving every law) while genuinely moving `mob` (`mob t ≠ mob s`). -/
theorem adjacent_possible_lawful {M S : Type*} [Monoid M] (b : Bulk M S) (s₀ : S) :
    (ForwardClosed b (lawClass b s₀) ∧ ForwardClosed b (lawClass b s₀)ᶜ) ∧
    (adjacentPossible b s₀ ⊆ lawClass b s₀) ∧
    (∀ t ∈ adjacentPossible b s₀, ∀ {V : Type u} (L : S → V), b.IsLaw L → L t = L s₀) ∧
    (∀ {A : Type v} (mob : S → A), ¬ b.IsLaw mob →
      ∃ s : S, ∃ t ∈ adjacentPossible b s,
        t ∈ lawClass b s ∧ mob t ≠ mob s) := by
  have hfc := forwardClosed_of_isLaw b (lawClass b s₀) (mem_lawClass_isLaw b s₀)
  refine ⟨hfc, ?_, ?_, ?_⟩
  · rintro t ⟨w, rfl⟩
    exact forwardClosed_applySeq b hfc.1 w rfl
  · rintro t ⟨w, rfl⟩ V L hL
    exact laws_invariant_within_pulse b hL w s₀
  · intro A mob hmob
    obtain ⟨m, s, hne⟩ := b.non_law_record_changes mob hmob
    refine ⟨s, b.act m s, ⟨[m], rfl⟩, b.toFixed_isLaw m s, hne⟩

/-- Concrete lawful-exploration witness on `twoStateBulk`: every state in the adjacent
possible of `(f, false)` preserves every law, while `(f, true)` lies in the adjacent
possible with a strictly different sub-pulse collision code (2 classes vs 1). -/
theorem adjacent_possible_twoState_example (f : Bool) :
    adjacentPossible twoStateBulk (f, false) ⊆ lawClass twoStateBulk (f, false) ∧
    (f, true) ∈ adjacentPossible twoStateBulk (f, false) ∧
    (twoStateSubPulse (f, true)).code ≠ (twoStateSubPulse (f, false)).code := by
  have hmain := adjacent_possible_lawful.{0, 0} twoStateBulk (f, false)
  have hmem : (f, true) ∈ adjacentPossible twoStateBulk (f, false) :=
    ⟨[Flip.toggle], rfl⟩
  have hbase := (twoState_code_changes_laws_fixed.{0} f).2.1
  exact ⟨hmain.2.1, hmem, hbase⟩

end AdjacentPossible

end Unification.Ingression
