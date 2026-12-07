import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Metatime
import Unification.RecordPrice

/-!
# Time at a Finite Cut over Forward, Injective, and Reversible Wholes

This module formalizes cut-side logical irreversibility, update-sensitive merged-bit time,
export of erased distinctions into the unread whole, and Landauer heat per merged bit.

## Whole-Dynamics Hierarchy (Metatime Compatibility)

The theorems in this module are stated at the **weakest hypothesis on the whole `W`** that
their proofs actually require (`Unification.Metatime.ForwardWhole`, `InjectiveWhole`, and
`ReversibleWhole`):

| Whole tier | Structure | Theorems requiring at most this tier |
| :--- | :--- | :--- |
| **Tier 1: Forward map only** (`T : Omega → Omega`) | `Metatime.ForwardWhole` | `historyF`, `realizedHistoriesF`, `histCountF`, `RichHistoryF`, `forced_erasure_forward`, `compatibleMem`, `stepMergedBits`, `updateCutTime`, `passiveCut_updateCutTime_eq_zero`, `xorCut_updateCutTime_eq_zero`, `sliceInjective_updateCutTime_eq_zero`, `overwriteCut_updateCutTime_eq`, `updateCutTime_tendsto_atTop`, `CutStepThermodynamicModel` (derived `updateCutTime ≤ erasedBits` & Landauer heat floor), `arrow_at_the_cut_forward`, plus `jointStepF_not_injective_of_mem_merge` and legacy `historyOverflowBits` / `cutTime`. |
| **Tier 2: Forward-only injective** (`T` injective, non-surjective allowed) | `Metatime.InjectiveWhole` | `erased_goes_to_whole_inj`, `erased_pair_goes_to_whole_inj`, `erased_fiber_injects_into_whole_inj`, `erased_history_distinguished_in_whole_inj`, `jointStepF_injective_of_slice_injective`, `arrow_at_the_cut_injective`, `injective_cut_extension_implements_update`. When `¬ Surjective T` (`HasIntrinsicForwardArrow`), `W.T` has no preimage outside its range. Export under an arbitrary injective `F` is a separate fact: `jointStepF` itself is non-injective when `C.u` merges. The extension tied to `W.T` and `C.u` is `cutExportExtension`. |
| **Tier 3: Bijective** (`T : Omega ≃ Omega`) | `ReversibleWhole` | `whole_has_two_sided_inverse` (and the bijective legacy specializations `arrow_at_the_cut`, `erased_goes_to_whole`, `slice_injective_rich_witness`). |

## Update-Sensitive Cut Time (`updateCutTime`) vs. Legacy History-Overflow Bound (`cutTime`)

- **`updateCutTime W C m₀ t`** counts **actual memory-state merges performed by the cut's update
  rule `C.u`**: at each step `k`, for every realized observation `o`, `stepMergedBitsAt W C m₀ k o`
  measures `log₂ |compatibleMem W C m₀ k o| - log₂ |postUpdateMem W C m₀ k o|` (the bit compression
  of the realized memory states compatible with `o` under `m ↦ C.u m o`), and
  `updateCutTime W C m₀ t := ∑ k ∈ Finset.range t, stepMergedBits W C m₀ k`.
  - **Passive cuts (`u m _ = m`) and reversible XOR/CNOT cuts (`u m o = xor m o`):** every fixed-`o`
    slice is injective, so `updateCutTime = 0` for all `t` (`passiveCut_updateCutTime_eq_zero`,
    `xorCut_updateCutTime_eq_zero`, `sliceInjective_updateCutTime_eq_zero`), and `jointStepF` is
    globally injective on any `InjectiveWhole` (zero back-reaction needed).
  - **Overwrite cuts (`u _ o = o`) on a Bernoulli shift or `growingHistoryWhole`:** writing onto
    the initial blank `m₀` at `k = 0` merges `0` bits (`updateCutTime 1 = 0`), while every
    subsequent tick merges `1` full bit (`updateCutTime t = t - 1 → +∞`).
  - **Derived thermodynamic bound (`CutStepThermodynamicModel`):** each step selects its own
    maximizing observation, starts from the uniform law on `compatibleMem`, and ends in any
    distribution supported on `postUpdateMem`. There is no single trajectory law and no
    requirement that the final law is the pushforward under `C.u`. The proved bounds are sums
    of heats of these selected experiments: `updateCutTime W C m₀ t ≤ model.erasedBits t` and
    `k_B T ln 2 * updateCutTime W C m₀ t ≤ model.totalHeat t`, from
    `Landauer.heat_ge_of_second_law` and `shannonEntropy_le_log_support`. For 1-bit point-mass
    updates (`M = Bool`),
    `CutStepThermodynamicModel.toUpdateCutThermodynamicBridge` constructs a theorem-backed
    `UpdateCutThermodynamicBridge` to `RecordPrice.FiniteRegistrarRun`.
- **Legacy `cutTime` / `mergedBitsLower` (`historyOverflowBits` / `historyOverflowRaw`):**
  `max 0 (log₂(#histories_t) - log₂ |M|)` depends only on `C.obs` and `|M|`, NOT on `C.u` (so
  passive and XOR cuts still get `cutTime = max 0 (t - 1) → +∞` on a Bernoulli shift, proved in
  `xorCut_vs_historyOverflow_separation`). It measures *history-representation capacity overflow*
  rather than actual memory erasure, and is retained under its original name solely for downstream
  compatibility; `CutThermodynamicBridge` is an explicit coupling assumption on this legacy bound.
-/

namespace Unification.TimeFromReversibleWhole

open Finset Filter
open scoped BigOperators Topology
/-- Alias of `Unification.Metatime.ForwardWhole` preserved in this namespace. -/
abbrev ForwardWhole := Unification.Metatime.ForwardWhole

/-- Alias of `Unification.Metatime.InjectiveWhole` preserved in this namespace. -/
abbrev InjectiveWhole := Unification.Metatime.InjectiveWhole

/-- Alias of `Unification.Metatime.InjectiveWhole.injective` preserved for compatibility. -/
abbrev InjectiveWhole.T_inj {Omega : Type*} (W : InjectiveWhole Omega) :
    Function.Injective W.T :=
  W.injective

/-! ### Section 1: Wholes (Forward, Injective, Reversible), Finite Cuts, and Realized Histories -/

/-- A reversible whole: an arbitrary state type `Omega` (no finiteness or countability
assumed) together with a bijection `T : Omega ≃ Omega`. This is the Tier 3 bijective special
case of `Metatime.InjectiveWhole` and `Metatime.ForwardWhole`. -/
structure ReversibleWhole (Omega : Type*) where
  /-- Reversible one-step evolution on the whole. -/
  T : Omega ≃ Omega

/-- View a bijective `ReversibleWhole` as a Tier 2 `Metatime.InjectiveWhole`. -/
def ReversibleWhole.toInjectiveWhole {Omega : Type*} (W : ReversibleWhole Omega) :
    InjectiveWhole Omega where
  T := W.T
  injective := W.T.injective

/-- View a bijective `ReversibleWhole` as a Tier 1 `Metatime.ForwardWhole`. -/
def ReversibleWhole.toForwardWhole {Omega : Type*} (W : ReversibleWhole Omega) :
    ForwardWhole Omega :=
  ⟨W.T⟩

/-- A finite cut of a whole: a finite memory `M`, an observation map `obs : Omega → O`,
and a record update `u : M → O → M`. -/
structure FiniteCut (Omega O M : Type*) [Fintype M] where
  /-- Observation extracted by the cut from a state of the whole. -/
  obs : Omega → O
  /-- Record update folding a new observation into the cut's finite memory. -/
  u : M → O → M

section Setting

variable {Omega O M : Type*} [Fintype M]

/-- Tier 1 (`ForwardWhole`) joint one-step evolution `(w, m) ↦ (T w, u m (obs w))`. -/
def jointStepF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) :
    Omega × M → Omega × M :=
  fun p => (W.T p.1, C.u p.2 (C.obs p.1))

/-- Joint one-step evolution `(w, m) ↦ (T w, u m (obs w))` on `Omega × M`
(bijective specialization of `jointStepF`). -/
def jointStep (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    Omega × M → Omega × M :=
  fun p => (W.T p.1, C.u p.2 (C.obs p.1))

/-- Tier 1 (`ForwardWhole`) length-`t` observation history realized starting from `w : Omega`. -/
def historyF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) (w : Omega) :
    Fin t → O :=
  fun i => C.obs (W.T^[i.val] w)

/-- Length-`t` observation history realized by a `ReversibleWhole` starting from `w : Omega`:
at index `i : Fin t`, the cut observes `C.obs (W.T^[i] w)`. -/
def history (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) (w : Omega) :
    Fin t → O :=
  fun i => C.obs (W.T^[i.val] w)

theorem history_eq_historyF (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) :
    history W C t w = historyF W.toForwardWhole C t w := rfl

/-- Drop the final entry of a length-`(t + 1)` observation history. -/
def prefixHistory {t : ℕ} (h : Fin (t + 1) → O) : Fin t → O :=
  fun i => h i.castSucc

/-- Restrict a length-`t` observation history to its length-`s` prefix (`s ≤ t`). -/
def restrictHistory {s t : ℕ} (hst : s ≤ t) (h : Fin t → O) : Fin s → O :=
  fun i => h ⟨i.val, lt_of_lt_of_le i.isLt hst⟩

/-- Fold a length-`t` observation history into the cut's finite memory starting from `m₀`. -/
def foldHistory (C : FiniteCut Omega O M) (m₀ : M) : ∀ {t : ℕ}, (Fin t → O) → M
  | 0, _ => m₀
  | _ + 1, h => C.u (foldHistory C m₀ (prefixHistory h)) (h (Fin.last _))

/-- Tier 1 (`ForwardWhole`) cut memory state at step `t` starting from `(w, m₀)`. -/
def recordAtF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (t : ℕ) (w : Omega) :
    M :=
  foldHistory C m₀ (historyF W C t w)

/-- Cut memory state at step `t` along the trajectory of a `ReversibleWhole` from `(w, m₀)`. -/
def recordAt (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (t : ℕ) (w : Omega) :
    M :=
  foldHistory C m₀ (history W C t w)

theorem recordAt_eq_recordAtF (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (t : ℕ) (w : Omega) :
    recordAt W C m₀ t w = recordAtF W.toForwardWhole C m₀ t w := rfl

/-- Dropping the last observation of `historyF W C (t + 1) w` recovers `historyF W C t w`. -/
theorem prefixHistory_historyF (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) :
    prefixHistory (historyF W C (t + 1) w) = historyF W C t w :=
  rfl

/-- Dropping the last observation of `history W C (t + 1) w` recovers `history W C t w`. -/
theorem prefixHistory_history (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) :
    prefixHistory (history W C (t + 1) w) = history W C t w :=
  rfl

/-- Tier 1 (`ForwardWhole`): iterating `jointStepF` for `t` steps advances the whole by
`W.T^[t]` and folds the length-`t` observation history into the cut's memory. -/
theorem jointStepF_iterate_eq (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) (m₀ : M) :
    (jointStepF W C)^[t] (w, m₀) = (W.T^[t] w, recordAtF W C m₀ t w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [jointStepF, recordAtF, foldHistory, prefixHistory_historyF, historyF,
      Function.iterate_succ_apply', Fin.val_last]

/-- Iterating `jointStep` for `t` steps advances the whole by `W.T^[t]` and folds the
length-`t` observation history into the cut's memory. -/
theorem jointStep_iterate_eq (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) (m₀ : M) :
    (jointStep W C)^[t] (w, m₀) = (W.T^[t] w, recordAt W C m₀ t w) :=
  jointStepF_iterate_eq W.toForwardWhole C t w m₀

/-- Tier 1 (`ForwardWhole`): the set of length-`t` observation histories realized by `W`. -/
def realizedHistoriesF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    Set (Fin t → O) :=
  Set.range (historyF W C t)

/-- The set of length-`t` observation histories realized by a `ReversibleWhole` under `C`. -/
def realizedHistories (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    Set (Fin t → O) :=
  Set.range (history W C t)

theorem realizedHistories_eq_F (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    realizedHistories W C t = realizedHistoriesF W.toForwardWhole C t := rfl

/-- Tier 1 (`ForwardWhole`): at each finite horizon `t`, only finitely many length-`t`
observation histories are realized. -/
def FiniteStepHistoriesF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) : Prop :=
  ∀ t : ℕ, (realizedHistoriesF W C t).Finite

/-- At each finite horizon `t`, only finitely many length-`t` observation histories are realized.
This holds automatically whenever `O` is finite (`finiteStepHistories_of_fintype`) or whenever
`obs` has finite range (`finiteStepHistories_of_finite_range`), with no finiteness or
countability assumption on `Omega`. -/
def FiniteStepHistories (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) : Prop :=
  ∀ t : ℕ, (realizedHistories W C t).Finite

theorem finiteStepHistoriesF_of_fintype [Fintype O]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) :
    FiniteStepHistoriesF W C :=
  fun _ => Set.toFinite _

/-- Any finite observation alphabet `O` yields finite realized history sets at every step `t`,
regardless of the cardinality of `Omega`. -/
theorem finiteStepHistories_of_fintype [Fintype O]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    FiniteStepHistories W C :=
  finiteStepHistoriesF_of_fintype W.toForwardWhole C

theorem finiteStepHistoriesF_of_finite_range
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hRange : (Set.range C.obs).Finite) :
    FiniteStepHistoriesF W C := by
  intro t
  have hpi : {f : Fin t → O | ∀ i, f i ∈ Set.range C.obs}.Finite :=
    Set.Finite.pi' fun _ => hRange
  refine hpi.subset ?_
  rintro h ⟨w, rfl⟩ i
  exact ⟨W.T^[i.val] w, rfl⟩

/-- Any observation map `obs` with finite range yields finite realized history sets at every
step `t`, regardless of the cardinality of `Omega` or `O`. -/
theorem finiteStepHistories_of_finite_range
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hRange : (Set.range C.obs).Finite) :
    FiniteStepHistories W C :=
  finiteStepHistoriesF_of_finite_range W.toForwardWhole C hRange

/-- Tier 1 (`ForwardWhole`): number of distinct length-`t` observation histories realized. -/
noncomputable def histCountF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℕ :=
  (realizedHistoriesF W C t).ncard

/-- Number of distinct length-`t` observation histories realized by the whole. -/
noncomputable def histCount (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℕ :=
  (realizedHistories W C t).ncard

theorem histCount_eq_F (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    histCount W C t = histCountF W.toForwardWhole C t := rfl

/-- Tier 1 (`ForwardWhole`) richness hypothesis: at every step `t` the realized history set is
finite, and its cardinality grows without bound as `t` increases. -/
def RichHistoryF (W : ForwardWhole Omega) (C : FiniteCut Omega O M) : Prop :=
  FiniteStepHistoriesF W C ∧ ∀ N : ℕ, ∃ t : ℕ, N < histCountF W C t

/-- Richness hypothesis for a `ReversibleWhole`: at every step `t` the realized history set is
finite, and its cardinality grows without bound as `t` increases. -/
def RichHistory (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) : Prop :=
  FiniteStepHistories W C ∧ ∀ N : ℕ, ∃ t : ℕ, N < histCount W C t

theorem restrictHistory_image_realizedHistoriesF (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) {s t : ℕ} (hst : s ≤ t) :
    restrictHistory hst '' realizedHistoriesF W C t = realizedHistoriesF W C s := by
  ext h
  constructor
  · rintro ⟨h', ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨historyF W C t w, ⟨w, rfl⟩, rfl⟩

/-- Restricting length-`t` realized histories to length `s ≤ t` maps `realizedHistories t`
surjectively onto `realizedHistories s`. -/
theorem restrictHistory_image_realizedHistories (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) {s t : ℕ} (hst : s ≤ t) :
    restrictHistory hst '' realizedHistories W C t = realizedHistories W C s :=
  restrictHistory_image_realizedHistoriesF W.toForwardWhole C hst

theorem prefixHistory_image_realizedHistoriesF (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    prefixHistory '' realizedHistoriesF W C (t + 1) = realizedHistoriesF W C t := by
  ext h
  constructor
  · rintro ⟨h', ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨historyF W C (t + 1) w, ⟨w, rfl⟩, rfl⟩

/-- Dropping the final observation maps `realizedHistories (t + 1)` onto `realizedHistories t`. -/
theorem prefixHistory_image_realizedHistories (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    prefixHistory '' realizedHistories W C (t + 1) = realizedHistories W C t :=
  prefixHistory_image_realizedHistoriesF W.toForwardWhole C t

/-- Tier 1 (`ForwardWhole`): realized history count is monotone nondecreasing in `t`. -/
theorem histCountF_mono (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistoriesF W C) :
    Monotone (histCountF W C) := by
  intro s t hst
  unfold histCountF
  rw [← restrictHistory_image_realizedHistoriesF W C hst]
  exact Set.ncard_image_le (hFin t)

/-- Realized history count is monotone nondecreasing in the horizon `t`. -/
theorem histCount_mono (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C) :
    Monotone (histCount W C) :=
  histCountF_mono W.toForwardWhole C hFin

/-- Tier 1 (`ForwardWhole`): at `t = 0`, there is at most one length-`0` history. -/
theorem histCountF_zero_le_one (W : ForwardWhole Omega) (C : FiniteCut Omega O M) :
    histCountF W C 0 ≤ 1 := by
  unfold histCountF
  calc
    (realizedHistoriesF W C 0).ncard ≤ (Set.univ : Set (Fin 0 → O)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 1 := by simp

/-- At `t = 0`, there is at most one length-`0` history (the empty tuple). -/
theorem histCount_zero_le_one (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    histCount W C 0 ≤ 1 :=
  histCountF_zero_le_one W.toForwardWhole C

end Setting

/-! ### Section 2: Update-Sensitive Cut Time (`updateCutTime`) — Fixing Defect 1 -/

section UpdateCutTime

variable {Omega O M : Type*} [Fintype M]

/-- Set of observations realized by `W` under `C` at step `k`. -/
def realizedObs (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (k : ℕ) : Set O :=
  Set.range (fun w => C.obs (W.T^[k] w))

/-- Finite set of cut memory states realized at step `k` (starting from `m₀`) along trajectories
whose step-`k` observation is `o`. -/
noncomputable def compatibleMem (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) : Finset M := by
  classical
  exact Finset.univ.filter fun m =>
    ∃ w : Omega, recordAtF W C m₀ k w = m ∧ C.obs (W.T^[k] w) = o

/-- Image of `compatibleMem W C m₀ k o` under the cut's update slice `m ↦ C.u m o`. -/
noncomputable def postUpdateMem (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) : Finset M := by
  classical
  exact (compatibleMem W C m₀ k o).image (fun m => C.u m o)

/-- Membership characterization for `compatibleMem`. -/
theorem mem_compatibleMem (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) (m : M) :
    m ∈ compatibleMem W C m₀ k o ↔
      ∃ w : Omega, recordAtF W C m₀ k w = m ∧ C.obs (W.T^[k] w) = o := by
  classical
  unfold compatibleMem
  simp

/-- Membership characterization for `postUpdateMem`. -/
theorem mem_postUpdateMem (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) (m' : M) :
    m' ∈ postUpdateMem W C m₀ k o ↔
      ∃ m ∈ compatibleMem W C m₀ k o, C.u m o = m' := by
  classical
  unfold postUpdateMem
  simp

/-- Whenever `o ∈ realizedObs W C k`, `compatibleMem W C m₀ k o` is nonempty. -/
theorem compatibleMem_nonempty_of_mem_realizedObs (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) {o : O} (ho : o ∈ realizedObs W C k) :
    (compatibleMem W C m₀ k o).Nonempty := by
  obtain ⟨w, rfl⟩ := ho
  exact ⟨recordAtF W C m₀ k w, (mem_compatibleMem W C m₀ k _ _).mpr ⟨w, rfl, rfl⟩⟩

/-- Bits of cut memory actually merged by `C.u · o` at step `k` conditioned on observation `o`:
`log₂ |compatibleMem| - log₂ |postUpdateMem|`. -/
noncomputable def stepMergedBitsAt (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) : ℝ :=
  Real.logb 2 ((compatibleMem W C m₀ k o).card : ℝ) -
    Real.logb 2 ((postUpdateMem W C m₀ k o).card : ℝ)

/-- `stepMergedBitsAt` is always nonnegative. -/
theorem stepMergedBitsAt_nonneg (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) :
    0 ≤ stepMergedBitsAt W C m₀ k o := by
  classical
  unfold stepMergedBitsAt
  by_cases hEmpty : compatibleMem W C m₀ k o = ∅
  · have hPost : postUpdateMem W C m₀ k o = ∅ := by
      unfold postUpdateMem
      simp [hEmpty]
    rw [hEmpty, hPost]
    simp
  · have hNe : (compatibleMem W C m₀ k o).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hPostNe : (postUpdateMem W C m₀ k o).Nonempty := by
      unfold postUpdateMem
      exact hNe.image _
    have hPostPos : (0 : ℝ) < ((postUpdateMem W C m₀ k o).card : ℝ) :=
      Nat.cast_pos.mpr hPostNe.card_pos
    have hCardLe : ((postUpdateMem W C m₀ k o).card : ℝ) ≤
        ((compatibleMem W C m₀ k o).card : ℝ) := by
      exact_mod_cast Finset.card_image_le (f := fun m => C.u m o)
        (s := compatibleMem W C m₀ k o)
    have hLog := Real.logb_le_logb_of_le one_lt_two hPostPos hCardLe
    linarith

/-- `stepMergedBitsAt` is bounded above by `log₂ |M|`. -/
theorem stepMergedBitsAt_le_logb_card [Nonempty M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) (o : O) :
    stepMergedBitsAt W C m₀ k o ≤ Real.logb 2 (Fintype.card M : ℝ) := by
  classical
  unfold stepMergedBitsAt
  have hM1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have hLogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM1
  by_cases hEmpty : compatibleMem W C m₀ k o = ∅
  · have hPost : postUpdateMem W C m₀ k o = ∅ := by
      unfold postUpdateMem
      simp [hEmpty]
    rw [hEmpty, hPost]
    simpa using hLogM
  · have hNe : (compatibleMem W C m₀ k o).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hPostNe : (postUpdateMem W C m₀ k o).Nonempty := by
      unfold postUpdateMem
      exact hNe.image _
    have hPostGe1 : (1 : ℝ) ≤ ((postUpdateMem W C m₀ k o).card : ℝ) := by
      exact_mod_cast hPostNe.card_pos
    have hLogPost : 0 ≤ Real.logb 2 ((postUpdateMem W C m₀ k o).card : ℝ) :=
      Real.logb_nonneg one_lt_two hPostGe1
    have hPrePos : (0 : ℝ) < ((compatibleMem W C m₀ k o).card : ℝ) :=
      Nat.cast_pos.mpr hNe.card_pos
    have hPreLe : ((compatibleMem W C m₀ k o).card : ℝ) ≤ (Fintype.card M : ℝ) := by
      exact_mod_cast Finset.card_le_univ (compatibleMem W C m₀ k o)
    have hLogPre : Real.logb 2 ((compatibleMem W C m₀ k o).card : ℝ) ≤
        Real.logb 2 (Fintype.card M : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hPrePos hPreLe
    linarith

/-- Exact characterization of zero merged bits at `(k, o)`: `stepMergedBitsAt = 0` iff the
update slice `m ↦ C.u m o` is injective on `compatibleMem W C m₀ k o`. -/
theorem stepMergedBitsAt_eq_zero_iff_injOn (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) :
    stepMergedBitsAt W C m₀ k o = 0 ↔
      Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) := by
  classical
  unfold stepMergedBitsAt
  constructor
  · intro h0
    by_cases hEmpty : compatibleMem W C m₀ k o = ∅
    · simp [hEmpty]
    · have hNe : (compatibleMem W C m₀ k o).Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hPostNe : (postUpdateMem W C m₀ k o).Nonempty := by
        unfold postUpdateMem
        exact hNe.image _
      have hPostPos : (0 : ℝ) < ((postUpdateMem W C m₀ k o).card : ℝ) :=
        Nat.cast_pos.mpr hPostNe.card_pos
      have hPrePos : (0 : ℝ) < ((compatibleMem W C m₀ k o).card : ℝ) :=
        Nat.cast_pos.mpr hNe.card_pos
      have hLogEq : Real.logb 2 ((compatibleMem W C m₀ k o).card : ℝ) =
          Real.logb 2 ((postUpdateMem W C m₀ k o).card : ℝ) := by linarith
      have hCardEqR : ((compatibleMem W C m₀ k o).card : ℝ) =
          ((postUpdateMem W C m₀ k o).card : ℝ) :=
        Real.logb_injOn_pos one_lt_two hPrePos hPostPos hLogEq
      have hCardEq : (postUpdateMem W C m₀ k o).card = (compatibleMem W C m₀ k o).card := by
        exact_mod_cast hCardEqR.symm
      exact Finset.injOn_of_card_image_eq hCardEq
  · intro hInj
    have hCardEq : (postUpdateMem W C m₀ k o).card = (compatibleMem W C m₀ k o).card :=
      Finset.card_image_of_injOn hInj
    rw [hCardEq, sub_self]

/-- Any injective fixed-`o` update slice `m ↦ C.u m o` merges zero bits at `(k, o)`. -/
theorem stepMergedBitsAt_eq_zero_of_slice_injective (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) (o : O)
    (hInj : Function.Injective (fun m => C.u m o)) :
    stepMergedBitsAt W C m₀ k o = 0 :=
  (stepMergedBitsAt_eq_zero_iff_injOn W C m₀ k o).mpr hInj.injOn

/-- Uniform positive lower bound whenever a realized merge occurs at `(k, o)`: if `C.u · o`
fails to be injective on `compatibleMem W C m₀ k o`, then `2 ≤ |M|` and at least
`log₂(|M| / (|M| - 1)) > 0` bits are merged. -/
theorem stepMergedBitsAt_ge_minMergeBit_of_not_injOn (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) (o : O)
    (hNotInj : ¬ Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M)) :
    2 ≤ Fintype.card M ∧
    0 < Real.logb 2 ((Fintype.card M : ℝ) / ((Fintype.card M : ℝ) - 1)) ∧
    Real.logb 2 ((Fintype.card M : ℝ) / ((Fintype.card M : ℝ) - 1)) ≤
      stepMergedBitsAt W C m₀ k o := by
  classical
  have hEx : ∃ m₁ ∈ compatibleMem W C m₀ k o, ∃ m₂ ∈ compatibleMem W C m₀ k o,
      C.u m₁ o = C.u m₂ o ∧ m₁ ≠ m₂ := by
    by_contra hAll
    push Not at hAll
    exact hNotInj fun m₁ hm₁ m₂ hm₂ heq => hAll m₁ hm₁ m₂ hm₂ heq
  obtain ⟨m₁, hm₁, m₂, hm₂, heq, hne⟩ := hEx
  have hr_ge2 : 2 ≤ (compatibleMem W C m₀ k o).card := by
    have hsub : ({m₁, m₂} : Finset M) ⊆ compatibleMem W C m₀ k o := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : ({m₁, m₂} : Finset M).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  have hr_le_M : (compatibleMem W C m₀ k o).card ≤ Fintype.card M := Finset.card_le_univ _
  have hM_ge2 : 2 ≤ Fintype.card M := hr_ge2.trans hr_le_M
  have hPost_pos : 0 < (postUpdateMem W C m₀ k o).card := by
    unfold postUpdateMem
    exact (Finset.Nonempty.image ⟨m₁, hm₁⟩ _).card_pos
  have hPost_lt : (postUpdateMem W C m₀ k o).card < (compatibleMem W C m₀ k o).card := by
    have hle : (postUpdateMem W C m₀ k o).card ≤ (compatibleMem W C m₀ k o).card :=
      Finset.card_image_le
    refine lt_of_le_of_ne hle ?_
    intro hCardEq
    exact hNotInj (Finset.injOn_of_card_image_eq hCardEq)
  have hPost_le : (postUpdateMem W C m₀ k o).card ≤ (compatibleMem W C m₀ k o).card - 1 := by
    omega
  set r : ℝ := ((compatibleMem W C m₀ k o).card : ℝ)
  set r' : ℝ := ((postUpdateMem W C m₀ k o).card : ℝ)
  set cardM : ℝ := (Fintype.card M : ℝ)
  have hr_ge2R : (2 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hr_ge2
  have hr_le_MR : r ≤ cardM := by dsimp only [r, cardM]; exact_mod_cast hr_le_M
  have hM_ge2R : (2 : ℝ) ≤ cardM := by dsimp only [cardM]; exact_mod_cast hM_ge2
  have hr'_pos : 0 < r' := Nat.cast_pos.mpr hPost_pos
  have hr'_le : r' ≤ r - 1 := by
    have : ((postUpdateMem W C m₀ k o).card : ℝ) ≤
        (((compatibleMem W C m₀ k o).card - 1 : ℕ) : ℝ) := by exact_mod_cast hPost_le
    rwa [Nat.cast_sub (by omega : 1 ≤ (compatibleMem W C m₀ k o).card), Nat.cast_one] at this
  have hM1_pos : 0 < cardM - 1 := by linarith
  have hr1_pos : 0 < r - 1 := by linarith
  have hFracGt1 : 1 < cardM / (cardM - 1) := by
    rw [one_lt_div hM1_pos]
    linarith
  have hLogPos : 0 < Real.logb 2 (cardM / (cardM - 1)) :=
    Real.logb_pos one_lt_two hFracGt1
  have hRatio1 : cardM / (cardM - 1) ≤ r / (r - 1) := by
    rw [div_le_div_iff₀ hM1_pos hr1_pos]
    nlinarith
  have hRatio2 : r / (r - 1) ≤ r / r' :=
    div_le_div_of_nonneg_left (by linarith) hr'_pos hr'_le
  have hRatio : cardM / (cardM - 1) ≤ r / r' := hRatio1.trans hRatio2
  have hLogLe : Real.logb 2 (cardM / (cardM - 1)) ≤ Real.logb 2 (r / r') :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hRatio
  refine ⟨hM_ge2, hLogPos, ?_⟩
  unfold stepMergedBitsAt
  rwa [Real.logb_div (by linarith : r ≠ 0) hr'_pos.ne'] at hLogLe

/-- The set of realized step-`k` merged-bit values is always finite (for arbitrary `Omega, O`),
because `compatibleMem` and `postUpdateMem` are subsets of the finite type `M`. -/
theorem stepMergedBits_image_finite (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) :
    ((fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k).Finite := by
  let vals : Finset ℝ :=
    ((Finset.range (Fintype.card M + 1)) ×ˢ (Finset.range (Fintype.card M + 1))).image
      (fun p : ℕ × ℕ => Real.logb 2 (p.1 : ℝ) - Real.logb 2 (p.2 : ℝ))
  refine vals.finite_toSet.subset ?_
  rintro _ ⟨o, _, rfl⟩
  simp only [Finset.mem_coe, vals, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨((compatibleMem W C m₀ k o).card, (postUpdateMem W C m₀ k o).card),
    ⟨Nat.lt_succ_of_le (Finset.card_le_univ _), Nat.lt_succ_of_le (Finset.card_le_univ _)⟩,
    rfl⟩

/-- Maximum bits of cut memory merged at step `k` across all observations realized by `W`. -/
noncomputable def stepMergedBits (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) : ℝ :=
  sSup ((fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k)

theorem stepMergedBits_bddAbove (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) :
    BddAbove ((fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k) :=
  (stepMergedBits_image_finite W C m₀ k).bddAbove

/-- Every realized observation's merged bits bound `stepMergedBits` from below. -/
theorem stepMergedBitsAt_le_stepMergedBits (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) {o : O} (ho : o ∈ realizedObs W C k) :
    stepMergedBitsAt W C m₀ k o ≤ stepMergedBits W C m₀ k :=
  le_csSup (stepMergedBits_bddAbove W C m₀ k) ⟨o, ho, rfl⟩

/-- `stepMergedBits` is always nonnegative. -/
theorem stepMergedBits_nonneg (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) :
    0 ≤ stepMergedBits W C m₀ k := by
  by_cases hNe : ((fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k).Nonempty
  · obtain ⟨_, ⟨o, ho, rfl⟩⟩ := hNe
    exact (stepMergedBitsAt_nonneg W C m₀ k o).trans (stepMergedBitsAt_le_stepMergedBits W C m₀ k ho)
  · unfold stepMergedBits
    rw [Set.not_nonempty_iff_eq_empty.mp hNe]
    simp

/-- `stepMergedBits` is at most any nonnegative upper bound on all realized observations. -/
theorem stepMergedBits_le_of_forall (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hAll : ∀ o ∈ realizedObs W C k, stepMergedBitsAt W C m₀ k o ≤ B) :
    stepMergedBits W C m₀ k ≤ B := by
  by_cases hNe : ((fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k).Nonempty
  · refine csSup_le hNe ?_
    rintro _ ⟨o, ho, rfl⟩
    exact hAll o ho
  · unfold stepMergedBits
    rw [Set.not_nonempty_iff_eq_empty.mp hNe]
    simpa using hB

/-- `stepMergedBits` is bounded above by `log₂ |M|`. -/
theorem stepMergedBits_le_logb_card [Nonempty M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) :
    stepMergedBits W C m₀ k ≤ Real.logb 2 (Fintype.card M : ℝ) := by
  have hM1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  exact stepMergedBits_le_of_forall W C m₀ k (Real.logb_nonneg one_lt_two hM1) fun o _ =>
    stepMergedBitsAt_le_logb_card W C m₀ k o

/-- Whenever `Omega` is nonempty, `stepMergedBits W C m₀ k` is attained at some realized
observation `o ∈ realizedObs W C k`. -/
theorem exists_realizedObs_eq_stepMergedBits [Nonempty Omega] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) :
    ∃ o ∈ realizedObs W C k, stepMergedBitsAt W C m₀ k o = stepMergedBits W C m₀ k := by
  have hFin := stepMergedBits_image_finite W C m₀ k
  have hNe : ((fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k).Nonempty := by
    obtain ⟨w⟩ := ‹Nonempty Omega›
    exact ⟨stepMergedBitsAt W C m₀ k (C.obs (W.T^[k] w)), ⟨C.obs (W.T^[k] w), ⟨w, rfl⟩, rfl⟩⟩
  have hMem : stepMergedBits W C m₀ k ∈
      (fun o => stepMergedBitsAt W C m₀ k o) '' realizedObs W C k :=
    Set.Nonempty.csSup_mem hNe hFin
  obtain ⟨o, ho, heq⟩ := hMem
  exact ⟨o, ho, heq⟩

/-- Exact characterization of zero merged bits at step `k`: `stepMergedBits = 0` iff for every
realized observation `o`, `C.u · o` is injective on `compatibleMem W C m₀ k o`. -/
theorem stepMergedBits_eq_zero_iff (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) :
    stepMergedBits W C m₀ k = 0 ↔
      ∀ o ∈ realizedObs W C k,
        Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) := by
  constructor
  · intro h0 o ho
    have hle : stepMergedBitsAt W C m₀ k o ≤ 0 :=
      (stepMergedBitsAt_le_stepMergedBits W C m₀ k ho).trans h0.le
    exact (stepMergedBitsAt_eq_zero_iff_injOn W C m₀ k o).mp
      (le_antisymm hle (stepMergedBitsAt_nonneg W C m₀ k o))
  · intro hAll
    refine le_antisymm ?_ (stepMergedBits_nonneg W C m₀ k)
    refine stepMergedBits_le_of_forall W C m₀ k le_rfl fun o ho => ?_
    rw [(stepMergedBitsAt_eq_zero_iff_injOn W C m₀ k o).mpr (hAll o ho)]

/-- **Update-sensitive cut time (`updateCutTime`):**
Cumulative bits of cut memory actually merged by the update rule `C.u` across steps
`0, 1, ..., t - 1` starting from initial memory `m₀`.

Unlike the legacy history-capacity bound `historyOverflowBits` (deprecated alias `cutTime`),
`updateCutTime` vanishes identically on passive cuts (`u m _ = m`) and reversible XOR/CNOT
cuts (`u m o = xor m o`), while growing without bound whenever `C.u` persistently merges
realized memory states. -/
noncomputable def updateCutTime (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, stepMergedBits W C m₀ k

theorem updateCutTime_zero (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) :
    updateCutTime W C m₀ 0 = 0 := by
  simp [updateCutTime]

theorem updateCutTime_nonneg (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (t : ℕ) :
    0 ≤ updateCutTime W C m₀ t :=
  Finset.sum_nonneg fun k _ => stepMergedBits_nonneg W C m₀ k

theorem updateCutTime_succ (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (t : ℕ) :
    updateCutTime W C m₀ (t + 1) = updateCutTime W C m₀ t + stepMergedBits W C m₀ t := by
  unfold updateCutTime
  rw [Finset.sum_range_succ]

theorem updateCutTime_mono (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) :
    Monotone (updateCutTime W C m₀) := by
  intro s t hst
  unfold updateCutTime
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hst) fun k _ _ =>
    stepMergedBits_nonneg W C m₀ k

/-- Step-rate bound on `updateCutTime`: each discrete step merges at most `log₂ |M|` bits. -/
theorem updateCutTime_sub_le_step_rate [Nonempty M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) {m n : ℕ} (hmn : m ≤ n) :
    updateCutTime W C m₀ n - updateCutTime W C m₀ m ≤
      Real.logb 2 (Fintype.card M : ℝ) * ((n : ℝ) - (m : ℝ)) := by
  have hDiff : updateCutTime W C m₀ n - updateCutTime W C m₀ m =
      ∑ k ∈ Finset.Ico m n, stepMergedBits W C m₀ k := by
    unfold updateCutTime
    have hsplit : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
    rw [← hsplit, Finset.sum_union hdisj]
    ring
  rw [hDiff]
  calc
    ∑ k ∈ Finset.Ico m n, stepMergedBits W C m₀ k
        ≤ ∑ _k ∈ Finset.Ico m n, Real.logb 2 (Fintype.card M : ℝ) :=
          Finset.sum_le_sum fun k _ => stepMergedBits_le_logb_card W C m₀ k
    _ = ((Finset.Ico m n).card : ℝ) * Real.logb 2 (Fintype.card M : ℝ) := by
          simp
    _ = Real.logb 2 (Fintype.card M : ℝ) * ((n : ℝ) - (m : ℝ)) := by
          rw [Nat.card_Ico, Nat.cast_sub hmn, mul_comm]

/-- **Any slice-injective cut has identically zero `updateCutTime`:**
whenever every fixed-observation slice `m ↦ C.u m o` is injective, the cut merges zero
memory bits at every step `t`. -/
theorem sliceInjective_updateCutTime_eq_zero (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o)) (m₀ : M) (t : ℕ) :
    updateCutTime W C m₀ t = 0 := by
  unfold updateCutTime
  refine Finset.sum_eq_zero fun k _ => ?_
  exact (stepMergedBits_eq_zero_iff W C m₀ k).mpr fun o _ => (hSlice o).injOn

/-- **Passive cut has zero merged bits (`updateCutTime = 0`):**
a cut `C.u m _ := m` that ignores observations never merges any memory states and accrues
identically zero `updateCutTime` at every step `t`, regardless of `W` and `C.obs`. -/
theorem passiveCut_updateCutTime_eq_zero (W : ForwardWhole Omega) (obs : Omega → O)
    (m₀ : M) (t : ℕ) :
    updateCutTime W ⟨obs, fun m _ => m⟩ m₀ t = 0 :=
  sliceInjective_updateCutTime_eq_zero W ⟨obs, fun m _ => m⟩ (fun _ _ _ h => h) m₀ t

/-- **Reversible XOR / CNOT cut has zero merged bits (`updateCutTime = 0`):**
the parity cut `C.u m o := xor m o` has bijective fixed-`o` slices, so it merges zero memory
states and accrues identically zero `updateCutTime` at every step `t`, even on a rich shift. -/
theorem xorCut_updateCutTime_eq_zero (W : ForwardWhole Omega) (obs : Omega → Bool)
    (m₀ : Bool) (t : ℕ) :
    updateCutTime W ⟨obs, fun m o => xor m o⟩ m₀ t = 0 := by
  refine sliceInjective_updateCutTime_eq_zero W ⟨obs, fun m o => xor m o⟩ ?_ m₀ t
  intro o m₁ m₂ heq
  cases o <;> cases m₁ <;> cases m₂ <;> simp_all

/-- Persistent realized memory-state merges: infinitely many steps `k` have a realized
observation `o` for which `C.u · o` fails to be injective on `compatibleMem W C m₀ k o`. -/
def PersistentMemoryMerges (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, ∃ o ∈ realizedObs W C k,
    ¬ Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M)

/-- Under `PersistentMemoryMerges`, `updateCutTime W C m₀ t` grows beyond every real bound `B`. -/
theorem updateCutTime_unbounded (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (hPers : PersistentMemoryMerges W C m₀) :
    ∀ B : ℝ, ∃ t : ℕ, B < updateCutTime W C m₀ t := by
  obtain ⟨k₀, _, o₀, _, hNotInj₀⟩ := hPers 0
  obtain ⟨_, hδPos, _⟩ := stepMergedBitsAt_ge_minMergeBit_of_not_injOn W C m₀ k₀ o₀ hNotInj₀
  set δ : ℝ := Real.logb 2 ((Fintype.card M : ℝ) / ((Fintype.card M : ℝ) - 1))
  have hMul : ∀ n : ℕ, ∃ t : ℕ, (n : ℝ) * δ ≤ updateCutTime W C m₀ t := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, by simp [updateCutTime_zero]⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨k, hkt, o, ho, hNotInj⟩ := hPers t
      have hStepGe : δ ≤ stepMergedBits W C m₀ k :=
        (stepMergedBitsAt_ge_minMergeBit_of_not_injOn W C m₀ k o hNotInj).2.2.trans
          (stepMergedBitsAt_le_stepMergedBits W C m₀ k ho)
      refine ⟨k + 1, ?_⟩
      rw [updateCutTime_succ]
      have hMono : updateCutTime W C m₀ t ≤ updateCutTime W C m₀ k :=
        updateCutTime_mono W C m₀ hkt
      push_cast
      linarith
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt (B / δ)
  obtain ⟨t, ht⟩ := hMul n
  refine ⟨t, ?_⟩
  have hB : B < (n : ℝ) * δ := (div_lt_iff₀ hδPos).mp hn
  exact hB.trans_le ht

/-- Under `PersistentMemoryMerges`, `updateCutTime W C m₀ t → +∞` as `t → ∞`. -/
theorem updateCutTime_tendsto_atTop (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (hPers : PersistentMemoryMerges W C m₀) :
    Tendsto (updateCutTime W C m₀) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨t₀, ht₀⟩ := updateCutTime_unbounded W C m₀ hPers B
  exact ⟨t₀, fun t ht => ht₀.le.trans (updateCutTime_mono W C m₀ ht)⟩

/-- **Intrinsic `Metatime.RegisteredClock` built from `updateCutTime`:**
works for any `ForwardWhole` with zero `FiniteStepHistories` assumption. -/
noncomputable def updateCutClock (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) :
    Metatime.RegisteredClock where
  work x := updateCutTime W C m₀ ⌊x⌋₊
  work_nonneg x := updateCutTime_nonneg W C m₀ ⌊x⌋₊
  work_mono := (updateCutTime_mono W C m₀).comp Nat.floor_mono
  ownTime x := updateCutTime W C m₀ ⌊x⌋₊ / ch.rate
  time_mono _ _ hst :=
    div_le_div_of_nonneg_right ((updateCutTime_mono W C m₀) (Nat.floor_mono hst)) ch.rate_pos.le
  channel := ch
  rate_bound s t _ := by
    have hr : ch.rate ≠ 0 := ch.rate_pos.ne'
    have heq :
        ch.rate * (updateCutTime W C m₀ ⌊t⌋₊ / ch.rate - updateCutTime W C m₀ ⌊s⌋₊ / ch.rate) =
          updateCutTime W C m₀ ⌊t⌋₊ - updateCutTime W C m₀ ⌊s⌋₊ := by
      field_simp [hr]
    exact heq.ge

theorem updateCutClock_work_nat (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) (t : ℕ) :
    (updateCutClock W C m₀ ch).work (t : ℝ) = updateCutTime W C m₀ t := by
  simp [updateCutClock]

theorem updateCutClock_count_unbounded (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (hPers : PersistentMemoryMerges W C m₀)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) :
    ∀ N : ℕ, ∃ t : ℕ, N < (updateCutClock W C m₀ ch).count (t : ℝ) := by
  intro N
  obtain ⟨t, ht⟩ := updateCutTime_unbounded W C m₀ hPers ((N : ℝ) + 1)
  refine ⟨t, ?_⟩
  unfold Metatime.RegisteredClock.count
  rw [updateCutClock_work_nat W C m₀ ch t]
  have hle : N + 1 ≤ ⌊updateCutTime W C m₀ t⌋₊ :=
    (Nat.le_floor_iff (updateCutTime_nonneg W C m₀ t)).mpr (by exact_mod_cast ht.le)
  omega

/-- Step-indexed `Metatime.RegisteredClock` for `updateCutTime` whenever `2 ≤ |M|`, with
channel bandwidth `log₂ |M| > 0` (requiring no `[Fintype O]`). -/
noncomputable def updateCutStepClock [Nonempty M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (hM : 2 ≤ Fintype.card M) :
    Metatime.RegisteredClock where
  work x := updateCutTime W C m₀ ⌊x⌋₊
  work_nonneg x := updateCutTime_nonneg W C m₀ ⌊x⌋₊
  work_mono := (updateCutTime_mono W C m₀).comp Nat.floor_mono
  ownTime x := (⌊x⌋₊ : ℝ)
  time_mono := Nat.mono_cast.comp Nat.floor_mono
  channel :=
    ⟨Real.logb 2 (Fintype.card M : ℝ),
      Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < Fintype.card M by omega))⟩
  rate_bound _ _ hst := updateCutTime_sub_le_step_rate W C m₀ (Nat.floor_mono hst)

end UpdateCutTime

/-! ### Section 3: History-Capacity Pigeonhole (`forced_erasure`) and Legacy Aliases -/

section ForcedErasure

variable {Omega O M : Type*} [Fintype M]

/-- Tier 1 (`ForwardWhole`) raw pigeonhole lower bound `log₂(#histories_t) - log₂ |M|` on
history-representation compression (independent of `C.u`). -/
noncomputable def historyOverflowRaw (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) : ℝ :=
  Real.logb 2 (histCountF W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ)

/-- Tier 1 (`ForwardWhole`) history-capacity overflow `max 0 (log₂(#histories_t) - log₂ |M|)`.
Measures how many bits of observation history exceed the static capacity `log₂ |M|` of `M`,
independently of `C.u`. For actual memory-state merges performed by `C.u`, use `updateCutTime`. -/
noncomputable def historyOverflowBits (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) : ℝ :=
  max 0 (historyOverflowRaw W C t)

/-- **Deprecated compatibility alias for `historyOverflowRaw`:**
raw pigeonhole history-overflow bound `log₂(#histories_t) - log₂ |M|`.
Does **not** depend on `C.u`; retained for downstream compatibility. -/
noncomputable def mergedBitsLower (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) : ℝ :=
  Real.logb 2 (histCount W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ)

/-- **Deprecated compatibility alias for `historyOverflowBits`:**
history-capacity overflow `max 0 (log₂(#histories_t) - log₂ |M|)`.
**Warning (Audit Defect 1):** this quantity ignores `C.u` (so passive cuts and reversible XOR
cuts still yield `cutTime → +∞` on a rich shift; see `xorCut_vs_historyOverflow_separation`).
Retained solely for downstream compatibility; for actual update-driven merged bits, use
`updateCutTime`. -/
noncomputable def cutTime (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℝ :=
  max 0 (mergedBitsLower W C t)

theorem mergedBitsLower_eq_historyOverflowRaw (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    mergedBitsLower W C t = historyOverflowRaw W.toForwardWhole C t := rfl

theorem cutTime_eq_historyOverflowBits (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    cutTime W C t = historyOverflowBits W.toForwardWhole C t := rfl

/-- Pigeonhole averaging: for any finite set `S` mapped into a nonempty finite memory `M`,
some memory state `m : M` receives a fiber of size at least `|S| / |M|`. -/
theorem exists_merged_fiber_ge {α : Type*} [DecidableEq M] (S : Finset α) (f : α → M)
    [Nonempty M] :
    ∃ m : M, S.card ≤ Fintype.card M * (S.filter (fun x => f x = m)).card := by
  classical
  by_contra h
  push Not at h
  have hsum :
      ∑ m : M, Fintype.card M * (S.filter (fun x => f x = m)).card <
        ∑ _m : M, S.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ => h m
  have hpart : ∑ m : M, (S.filter (fun x => f x = m)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro a _ b _ hab
      exact Finset.disjoint_filter.mpr fun _ _ ha hb => hab (ha.symm.trans hb)
  rw [← Finset.mul_sum, hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact lt_irrefl _ hsum

/-- Quantitative pigeonhole in bits: for any nonempty finite set `S` mapped into a nonempty
finite memory `M`, some memory state `m : M` has a nonempty fiber whose log₂-size is at least
`log₂ |S| - log₂ |M|`. -/
theorem exists_merged_fiber_logb_ge {α : Type*} [DecidableEq M] (S : Finset α) (hS : 0 < S.card)
    (f : α → M) [Nonempty M] :
    ∃ m : M,
      0 < (S.filter (fun x => f x = m)).card ∧
      Real.logb 2 (S.card : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
        Real.logb 2 ((S.filter (fun x => f x = m)).card : ℝ) := by
  obtain ⟨m, hm⟩ := exists_merged_fiber_ge S f
  have hMpos : 0 < Fintype.card M := Fintype.card_pos
  have hfib_pos : 0 < (S.filter (fun x => f x = m)).card := by
    by_contra h0
    have hz : (S.filter (fun x => f x = m)).card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hm
    omega
  have hMR : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr hMpos
  have hSR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hdiv : (S.card : ℝ) / (Fintype.card M : ℝ) ≤
      ((S.filter (fun x => f x = m)).card : ℝ) := by
    rw [div_le_iff₀ hMR]
    have hmR : (S.card : ℝ) ≤
        (Fintype.card M : ℝ) * ((S.filter (fun x => f x = m)).card : ℝ) := by
      exact_mod_cast hm
    linarith
  refine ⟨m, hfib_pos, ?_⟩
  rw [← Real.logb_div hSR.ne' hMR.ne']
  exact Real.logb_le_logb_of_le one_lt_two (div_pos hSR hMR) hdiv

/-- Tier 1 (`ForwardWhole`) pigeonhole non-injectivity: as soon as `|M| < histCountF W C t`,
`foldHistory C m₀` is not injective on `realizedHistoriesF W C t`. -/
theorem foldHistory_not_injOn_of_card_lt_forward (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) {t : ℕ} (hFin : (realizedHistoriesF W C t).Finite)
    (hLt : Fintype.card M < histCountF W C t) :
    ¬ Set.InjOn (foldHistory C m₀) (realizedHistoriesF W C t) := by
  classical
  intro hInj
  let S := hFin.toFinset
  have hScard : S.card = histCountF W C t := by
    simpa [S, histCountF] using (Set.ncard_eq_toFinset_card _ hFin).symm
  have hInjS : Set.InjOn (foldHistory C m₀) (S : Set (Fin t → O)) := by
    simpa [S] using hInj
  have hle : S.card ≤ Fintype.card M := by
    rw [← Finset.card_image_of_injOn hInjS]
    exact Finset.card_le_univ _
  omega

/-- Pigeonhole non-injectivity for a `ReversibleWhole`. -/
theorem foldHistory_not_injOn_of_card_lt (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) {t : ℕ} (hFin : (realizedHistories W C t).Finite)
    (hLt : Fintype.card M < histCount W C t) :
    ¬ Set.InjOn (foldHistory C m₀) (realizedHistories W C t) :=
  foldHistory_not_injOn_of_card_lt_forward W.toForwardWhole C m₀ hFin hLt

/-- Contrapositive of single-step irreversibility: if the full one-step update
`Function.uncurry C.u : M × O → M` were injective, then `foldHistory C m₀` would be
injective on all length-`t` histories for every `t`. -/
theorem foldHistory_injective_of_uncurry_injective (C : FiniteCut Omega O M) (m₀ : M)
    (hInj : Function.Injective (Function.uncurry C.u)) (t : ℕ) :
    Function.Injective (foldHistory C m₀ (t := t)) := by
  induction t with
  | zero =>
    intro h₁ h₂ _
    ext i
    exact Fin.elim0 i
  | succ t ih =>
    intro h₁ h₂ heq
    simp only [foldHistory] at heq
    have hpair :
        (foldHistory C m₀ (prefixHistory h₁), h₁ (Fin.last t)) =
          (foldHistory C m₀ (prefixHistory h₂), h₂ (Fin.last t)) :=
      hInj heq
    have hpre : prefixHistory h₁ = prefixHistory h₂ :=
      ih (congrArg Prod.fst hpair)
    have hlast : h₁ (Fin.last t) = h₂ (Fin.last t) :=
      congrArg Prod.snd hpair
    ext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun hpre j

/-- Tier 1 (`ForwardWhole`) first realized merge: if `foldHistory C m₀` fails to be injective on
`realizedHistoriesF W C t`, there is a step `k < t` and two trajectories `w₁, w₂` whose
`(memory, observation)` pairs at step `k` are distinct yet merge under `C.u`. -/
theorem exists_realized_step_merge_of_not_injOn_forward (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) {t : ℕ}
    (hNotInj : ¬ Set.InjOn (foldHistory C m₀) (realizedHistoriesF W C t)) :
    ∃ k < t, ∃ w₁ w₂ : Omega,
      (recordAtF W C m₀ k w₁, C.obs (W.T^[k] w₁)) ≠
        (recordAtF W C m₀ k w₂, C.obs (W.T^[k] w₂)) ∧
      C.u (recordAtF W C m₀ k w₁) (C.obs (W.T^[k] w₁)) =
        C.u (recordAtF W C m₀ k w₂) (C.obs (W.T^[k] w₂)) := by
  classical
  induction t with
  | zero =>
    exfalso
    apply hNotInj
    intro h₁ _ h₂ _ _
    ext i
    exact Fin.elim0 i
  | succ t ih =>
    by_cases hPrev : Set.InjOn (foldHistory C m₀) (realizedHistoriesF W C t)
    · have hEx : ∃ h₁ ∈ realizedHistoriesF W C (t + 1),
          ∃ h₂ ∈ realizedHistoriesF W C (t + 1),
            foldHistory C m₀ h₁ = foldHistory C m₀ h₂ ∧ h₁ ≠ h₂ := by
        by_contra hAll
        push Not at hAll
        exact hNotInj fun h₁ hh₁ h₂ hh₂ heq => hAll h₁ hh₁ h₂ hh₂ heq
      obtain ⟨h₁, ⟨w₁, rfl⟩, h₂, ⟨w₂, rfl⟩, hfold, hne⟩ := hEx
      refine ⟨t, Nat.lt_succ_self t, w₁, w₂, ?_, ?_⟩
      · intro hpair
        have hm : recordAtF W C m₀ t w₁ = recordAtF W C m₀ t w₂ := congrArg Prod.fst hpair
        have ho : C.obs (W.T^[t] w₁) = C.obs (W.T^[t] w₂) := congrArg Prod.snd hpair
        have hpre : historyF W C t w₁ = historyF W C t w₂ :=
          hPrev ⟨w₁, rfl⟩ ⟨w₂, rfl⟩ hm
        apply hne
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [historyF] using ho
        · simpa [historyF] using congrFun hpre j
      · simpa [recordAtF, foldHistory, prefixHistory_historyF, historyF] using hfold
    · obtain ⟨k, hk, w₁, w₂, hne, heq⟩ := ih hPrev
      exact ⟨k, Nat.lt_succ_of_lt hk, w₁, w₂, hne, heq⟩

/-- First realized merge for a `ReversibleWhole`. -/
theorem exists_realized_step_merge_of_not_injOn (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) {t : ℕ}
    (hNotInj : ¬ Set.InjOn (foldHistory C m₀) (realizedHistories W C t)) :
    ∃ k < t, ∃ w₁ w₂ : Omega,
      (recordAt W C m₀ k w₁, C.obs (W.T^[k] w₁)) ≠
        (recordAt W C m₀ k w₂, C.obs (W.T^[k] w₂)) ∧
      C.u (recordAt W C m₀ k w₁) (C.obs (W.T^[k] w₁)) =
        C.u (recordAt W C m₀ k w₂) (C.obs (W.T^[k] w₂)) :=
  exists_realized_step_merge_of_not_injOn_forward W.toForwardWhole C m₀ hNotInj

/-- Any non-injective function has no left inverse. -/
theorem no_leftInverse_of_not_injective {α β : Type*} {f : α → β} (h : ¬ Function.Injective f) :
    ¬ ∃ g : β → α, Function.LeftInverse g f := by
  rintro ⟨g, hg⟩
  exact h hg.injective

/-- **Theorem 1 (`forced_erasure_forward` — Tier 1 `ForwardWhole`):**
Under `RichHistoryF W C` (requiring only a forward map `T : Omega → Omega`):
1. **Eventual history-map non-injectivity:** there exists `t₀` such that for all `t ≥ t₀`,
   `foldHistory C m₀` is non-injective on `realizedHistoriesF W C t` (and `recordAtF W C m₀ t`
   is non-injective on `Omega`).
2. **Quantitative history-fiber pigeonhole:** at every step `t` with `0 < histCountF W C t`,
   some memory state `m : M` merges a fiber of at least `log₂(#histories_t) - log₂ |M|` bits of
   realized histories.
3. **Exact dichotomy on `C.u` (history compression vs. true memory-state erasure):**
   `Function.uncurry C.u : M × O → M` is non-injective (no left inverse), and either:
   - *(Branch 1 — genuine memory-state merge):* some realized step `k` and observation `o` has
     `¬ Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M)`, so `0 < stepMergedBits
     W C m₀ k` and `0 < updateCutTime W C m₀ (k + 1)` (true memory erasure); OR
   - *(Branch 2 — distinct-observation collision):* `C.u` merges two distinct observations
     `o₁ ≠ o₂` from realized memory states (which can happen with `updateCutTime = 0`, as in
     passive or XOR/CNOT cuts!). -/
theorem forced_erasure_forward (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    [Nonempty M] (m₀ : M) (hRich : RichHistoryF W C) :
    (∃ t₀ : ℕ, ∀ t ≥ t₀,
      ¬ Set.InjOn (foldHistory C m₀) (realizedHistoriesF W C t) ∧
      ¬ Function.Injective (recordAtF W C m₀ t)) ∧
    (∀ t : ℕ, 0 < histCountF W C t →
      letI : DecidableEq M := Classical.decEq M
      let S := (hRich.1 t).toFinset
      ∃ m : M,
        0 < (S.filter (fun h => foldHistory C m₀ h = m)).card ∧
        Real.logb 2 (histCountF W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
          Real.logb 2 ((S.filter (fun h => foldHistory C m₀ h = m)).card : ℝ)) ∧
    (¬ Function.Injective (Function.uncurry C.u) ∧
      (¬ ∃ inv : M → M × O, Function.LeftInverse inv (Function.uncurry C.u)) ∧
      ((∃ k : ℕ, ∃ o ∈ realizedObs W C k,
          ¬ Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) ∧
          0 < stepMergedBits W C m₀ k ∧
          0 < updateCutTime W C m₀ (k + 1) ∧
          ¬ Function.Injective (fun m => C.u m o) ∧
          ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m => C.u m o)) ∨
        ∃ m₁ m₂ : M, ∃ o₁ o₂ : O, o₁ ≠ o₂ ∧ C.u m₁ o₁ = C.u m₂ o₂)) := by
  classical
  obtain ⟨t₀, ht₀⟩ := hRich.2 (Fintype.card M)
  have hEventual : ∀ t ≥ t₀,
      ¬ Set.InjOn (foldHistory C m₀) (realizedHistoriesF W C t) ∧
      ¬ Function.Injective (recordAtF W C m₀ t) := by
    intro t ht
    have hLt : Fintype.card M < histCountF W C t :=
      lt_of_lt_of_le ht₀ (histCountF_mono W C hRich.1 ht)
    have hNotInj := foldHistory_not_injOn_of_card_lt_forward W C m₀ (hRich.1 t) hLt
    refine ⟨hNotInj, fun hRec => hNotInj ?_⟩
    rintro h₁ ⟨w₁, rfl⟩ h₂ ⟨w₂, rfl⟩ heq
    have hw : w₁ = w₂ := hRec heq
    rw [hw]
  have hQuant : ∀ t : ℕ, 0 < histCountF W C t →
      letI : DecidableEq M := Classical.decEq M
      let S := (hRich.1 t).toFinset
      ∃ m : M,
        0 < (S.filter (fun h => foldHistory C m₀ h = m)).card ∧
        Real.logb 2 (histCountF W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
          Real.logb 2 ((S.filter (fun h => foldHistory C m₀ h = m)).card : ℝ) := by
    intro t hpos
    let _ : DecidableEq M := Classical.decEq M
    let S := (hRich.1 t).toFinset
    have hScard : S.card = histCountF W C t := by
      simpa [S, histCountF] using (Set.ncard_eq_toFinset_card _ (hRich.1 t)).symm
    obtain ⟨m, hfibPos, hlog⟩ :=
      exists_merged_fiber_logb_ge S (hScard.symm ▸ hpos) (foldHistory C m₀)
    refine ⟨m, hfibPos, ?_⟩
    rwa [hScard] at hlog
  obtain ⟨k, _, w₁, w₂, hnePair, heqU⟩ :=
    exists_realized_step_merge_of_not_injOn_forward W C m₀ (hEventual t₀ le_rfl).1
  have hUncurryNotInj : ¬ Function.Injective (Function.uncurry C.u) :=
    fun hInj => hnePair (hInj heqU)
  have hDichotomy :
      (∃ k : ℕ, ∃ o ∈ realizedObs W C k,
          ¬ Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) ∧
          0 < stepMergedBits W C m₀ k ∧
          0 < updateCutTime W C m₀ (k + 1) ∧
          ¬ Function.Injective (fun m => C.u m o) ∧
          ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m => C.u m o)) ∨
        ∃ m₁ m₂ : M, ∃ o₁ o₂ : O, o₁ ≠ o₂ ∧ C.u m₁ o₁ = C.u m₂ o₂ := by
    by_cases ho : C.obs (W.T^[k] w₁) = C.obs (W.T^[k] w₂)
    · left
      set o : O := C.obs (W.T^[k] w₁)
      have hoMem : o ∈ realizedObs W C k := ⟨w₁, rfl⟩
      have hmNe : recordAtF W C m₀ k w₁ ≠ recordAtF W C m₀ k w₂ := fun hm =>
        hnePair (Prod.ext hm ho)
      have hm1Mem : recordAtF W C m₀ k w₁ ∈ compatibleMem W C m₀ k o :=
        (mem_compatibleMem W C m₀ k o _).mpr ⟨w₁, rfl, rfl⟩
      have hm2Mem : recordAtF W C m₀ k w₂ ∈ compatibleMem W C m₀ k o :=
        (mem_compatibleMem W C m₀ k o _).mpr ⟨w₂, rfl, ho.symm⟩
      have hNotInjOn : ¬ Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) := by
        intro hInjOn
        exact hmNe (hInjOn hm1Mem hm2Mem (by simpa [o, ho] using heqU))
      have hAtPos : 0 < stepMergedBitsAt W C m₀ k o :=
        lt_of_le_of_ne (stepMergedBitsAt_nonneg W C m₀ k o)
          (Ne.symm fun h0 => hNotInjOn ((stepMergedBitsAt_eq_zero_iff_injOn W C m₀ k o).mp h0))
      have hStepPos : 0 < stepMergedBits W C m₀ k :=
        hAtPos.trans_le (stepMergedBitsAt_le_stepMergedBits W C m₀ k hoMem)
      have hUpdPos : 0 < updateCutTime W C m₀ (k + 1) := by
        rw [updateCutTime_succ]
        linarith [updateCutTime_nonneg W C m₀ k]
      have hSliceNotInj : ¬ Function.Injective (fun m => C.u m o) :=
        fun hInj => hNotInjOn hInj.injOn
      exact ⟨k, o, hoMem, hNotInjOn, hStepPos, hUpdPos, hSliceNotInj,
        no_leftInverse_of_not_injective hSliceNotInj⟩
    · right
      exact ⟨recordAtF W C m₀ k w₁, recordAtF W C m₀ k w₂,
        C.obs (W.T^[k] w₁), C.obs (W.T^[k] w₂), ho, heqU⟩
  exact ⟨⟨t₀, hEventual⟩, hQuant,
    ⟨hUncurryNotInj, no_leftInverse_of_not_injective hUncurryNotInj, hDichotomy⟩⟩

/-- **Theorem 1 (`forced_erasure` — `ReversibleWhole` specialization):**
Specializes `forced_erasure_forward` to a `ReversibleWhole` (preserving the exact signature
used by downstream modules). -/
theorem forced_erasure (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    [Nonempty M] (m₀ : M) (hRich : RichHistory W C) :
    (∃ t₀ : ℕ, ∀ t ≥ t₀,
      ¬ Set.InjOn (foldHistory C m₀) (realizedHistories W C t) ∧
      ¬ Function.Injective (recordAt W C m₀ t)) ∧
    (∀ t : ℕ, 0 < histCount W C t →
      letI : DecidableEq M := Classical.decEq M
      let S := (hRich.1 t).toFinset
      ∃ m : M,
        0 < (S.filter (fun h => foldHistory C m₀ h = m)).card ∧
        Real.logb 2 (histCount W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
          Real.logb 2 ((S.filter (fun h => foldHistory C m₀ h = m)).card : ℝ)) ∧
    (¬ Function.Injective (Function.uncurry C.u) ∧
      (¬ ∃ inv : M → M × O, Function.LeftInverse inv (Function.uncurry C.u)) ∧
      ((∃ o : O, ¬ Function.Injective (fun m => C.u m o) ∧
          ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m => C.u m o)) ∨
        ∃ m₁ m₂ : M, ∃ o₁ o₂ : O, o₁ ≠ o₂ ∧ C.u m₁ o₁ = C.u m₂ o₂)) := by
  have hf := forced_erasure_forward W.toForwardWhole C m₀ hRich
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_⟩
  rcases hf.2.2.2.2 with ⟨_, o, _, _, _, _, hSlice, hNoInv⟩ | hRight
  · exact Or.inl ⟨o, hSlice, hNoInv⟩
  · exact Or.inr hRight

/-- Two-sided Bernoulli shift on `ℤ → Bool`, packaged as a `ReversibleWhole`. -/
def bernoulliShiftEquiv : (ℤ → Bool) ≃ (ℤ → Bool) where
  toFun f n := f (n + 1)
  invFun f n := f (n - 1)
  left_inv f := by ext n; simp
  right_inv f := by ext n; simp

def bernoulliReversibleWhole : ReversibleWhole (ℤ → Bool) := ⟨bernoulliShiftEquiv⟩

theorem bernoulliShiftEquiv_iterate (k : ℕ) (f : ℤ → Bool) (n : ℤ) :
    (bernoulliShiftEquiv^[k] f) n = f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show bernoulliShiftEquiv (bernoulliShiftEquiv^[k] f) n =
        (bernoulliShiftEquiv^[k] f) (n + 1) from rfl, ih (n + 1)]
    congr 1
    push_cast
    ring

theorem bernoulli_realizedHistories_univ (u : Bool → Bool → Bool) (t : ℕ) :
    realizedHistoriesF bernoulliReversibleWhole.toForwardWhole
      ⟨fun f => f 0, u⟩ t = Set.univ := by
  ext h
  simp only [Set.mem_univ, iff_true, realizedHistoriesF, Set.mem_range]
  refine ⟨fun n => if hn : 0 ≤ n ∧ n < (t : ℤ) then h ⟨n.toNat, by omega⟩ else false, ?_⟩
  ext i
  simp only [historyF, bernoulliReversibleWhole, ReversibleWhole.toForwardWhole,
    bernoulliShiftEquiv_iterate, zero_add]
  have hi1 : (0 : ℤ) ≤ (i.val : ℤ) := Nat.cast_nonneg _
  have hi2 : (i.val : ℤ) < (t : ℤ) := Nat.cast_lt.mpr i.isLt
  simp [hi1, hi2]

/-- **Scope boundary witness (`slice_injective_rich_witness`):**
The two-sided Bernoulli shift on `Omega = ℤ → Bool` is a reversible whole (`T : Omega ≃ Omega`),
and the 1-bit parity cut (`M = Bool`, `O = Bool`, `obs w = w 0`, `u m o = xor m o`) realizes
all `2^t` length-`t` histories (`RichHistory` holds), yet EVERY fixed-observation slice
`fun m => u m o` is injective (indeed bijective), so `updateCutTime = 0` for all `t`. -/
theorem slice_injective_rich_witness :
    ∃ (W : ReversibleWhole (ℤ → Bool)) (C : FiniteCut (ℤ → Bool) Bool Bool),
      RichHistory W C ∧
      (∀ o : Bool, Function.Injective (fun m => C.u m o)) ∧
      ¬ Function.Injective (Function.uncurry C.u) := by
  let W := bernoulliReversibleWhole
  let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m o => xor m o⟩
  have hRich : RichHistory W C := by
    refine ⟨finiteStepHistories_of_fintype W C, fun N => ⟨N + 1, ?_⟩⟩
    unfold histCount
    rw [realizedHistories_eq_F, bernoulli_realizedHistories_univ]
    have hcard : (Set.univ : Set (Fin (N + 1) → Bool)).ncard = 2 ^ (N + 1) := by simp
    rw [hcard]
    exact lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)
  refine ⟨W, C, hRich, ?_, ?_⟩
  · intro o m₁ m₂ heq
    cases o <;> cases m₁ <;> cases m₂ <;> simp_all [C]
  · intro hInj
    have heq : Function.uncurry C.u (false, false) = Function.uncurry C.u (true, true) := by
      simp [C]
    have hpair := hInj heq
    simp at hpair

/-- **Exact 1-bit overwrite clock on the Bernoulli shift (`overwriteCut_updateCutTime_eq`):**
For the clean-overwrite cut `C_ow = ⟨fun f => f 0, fun _ o => o⟩` on `bernoulliReversibleWhole`:
- At `k = 0`, writing onto the initial blank `m₀` merges `0` bits (`stepMergedBits = 0`);
- At every step `k ≥ 1`, both previous memory states `{false, true}` are compatible with each
  incoming bit `o` and merge to `{o}`, so `stepMergedBits = 1` bit per tick;
- Consequently `updateCutTime 0 = 0`, `updateCutTime 1 = 0`, and `updateCutTime t = t - 1`
  for all `t ≥ 1`, so `updateCutTime → +∞`. -/
theorem overwriteCut_updateCutTime_eq (m₀ : Bool) :
    let W := bernoulliReversibleWhole.toForwardWhole
    let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun _ o => o⟩
    stepMergedBits W C m₀ 0 = 0 ∧
    (∀ k : ℕ, 1 ≤ k → stepMergedBits W C m₀ k = 1) ∧
    updateCutTime W C m₀ 0 = 0 ∧
    updateCutTime W C m₀ 1 = 0 ∧
    (∀ t : ℕ, 1 ≤ t → updateCutTime W C m₀ t = (t : ℝ) - 1) ∧
    PersistentMemoryMerges W C m₀ ∧
    Tendsto (updateCutTime W C m₀) atTop atTop := by
  classical
  intro W C
  have hStep0 : stepMergedBits W C m₀ 0 = 0 := by
    rw [stepMergedBits_eq_zero_iff]
    intro o _ m₁ hm₁ m₂ hm₂ _
    obtain ⟨w₁, hw₁, _⟩ := (mem_compatibleMem W C m₀ 0 o m₁).mp hm₁
    obtain ⟨w₂, hw₂, _⟩ := (mem_compatibleMem W C m₀ 0 o m₂).mp hm₂
    have h1 : m₁ = m₀ := by simpa [recordAtF, foldHistory] using hw₁.symm
    have h2 : m₂ = m₀ := by simpa [recordAtF, foldHistory] using hw₂.symm
    exact h1.trans h2.symm
  have hCompK : ∀ k : ℕ, 1 ≤ k → ∀ o : Bool, compatibleMem W C m₀ k o = Finset.univ := by
    intro k hk o
    ext m
    simp only [Finset.mem_univ, iff_true, mem_compatibleMem]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let w : ℤ → Bool := fun n => if n = (j : ℤ) then m else o
    refine ⟨w, ?_, ?_⟩
    · simp only [recordAtF, foldHistory, historyF, C, W, bernoulliReversibleWhole,
        ReversibleWhole.toForwardWhole, bernoulliShiftEquiv_iterate, Fin.val_last, zero_add]
      simp [w]
    · simp only [C, W, bernoulliReversibleWhole, ReversibleWhole.toForwardWhole,
        bernoulliShiftEquiv_iterate, zero_add]
      simp [w]
  have hPostK : ∀ k : ℕ, 1 ≤ k → ∀ o : Bool, postUpdateMem W C m₀ k o = {o} := by
    intro k hk o
    unfold postUpdateMem
    rw [hCompK k hk o]
    ext x
    simp [C, eq_comm]
  have hAtK : ∀ k : ℕ, 1 ≤ k → ∀ o : Bool, stepMergedBitsAt W C m₀ k o = 1 := by
    intro k hk o
    unfold stepMergedBitsAt
    rw [hCompK k hk o, hPostK k hk o]
    simp
  have hObsReal : ∀ k : ℕ, ∀ o : Bool, o ∈ realizedObs W C k := by
    intro k o
    exact ⟨fun _ => o, by simp [C, W, bernoulliReversibleWhole, ReversibleWhole.toForwardWhole,
      bernoulliShiftEquiv_iterate]⟩
  have hStepK : ∀ k : ℕ, 1 ≤ k → stepMergedBits W C m₀ k = 1 := by
    intro k hk
    refine le_antisymm ?_ ?_
    · exact stepMergedBits_le_of_forall W C m₀ k zero_le_one fun o _ => (hAtK k hk o).le
    · rw [← hAtK k hk false]
      exact stepMergedBitsAt_le_stepMergedBits W C m₀ k (hObsReal k false)
  have hUpd1 : updateCutTime W C m₀ 1 = 0 := by
    rw [updateCutTime_succ, updateCutTime_zero, hStep0, add_zero]
  have hUpdGe1 : ∀ t : ℕ, 1 ≤ t → updateCutTime W C m₀ t = (t : ℝ) - 1 := by
    intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction n with
    | zero => simpa using hUpd1
    | succ n ih =>
      have h1 : 1 ≤ n + 1 := by omega
      rw [show n + 1 + 1 = (n + 1) + 1 from rfl, updateCutTime_succ, ih h1,
        hStepK (n + 1) h1]
      push_cast
      ring
  have hPers : PersistentMemoryMerges W C m₀ := by
    intro N
    refine ⟨max N 1, le_max_left N 1, false, hObsReal (max N 1) false, ?_⟩
    intro hInj
    have h0 := (stepMergedBitsAt_eq_zero_iff_injOn W C m₀ (max N 1) false).mpr hInj
    rw [hAtK (max N 1) (le_max_right N 1) false] at h0
    norm_num at h0
  exact ⟨hStep0, hStepK, updateCutTime_zero W C m₀, hUpd1, hUpdGe1, hPers,
    updateCutTime_tendsto_atTop W C m₀ hPers⟩

/-- **Separation witness (Audit Defect 1):**
On the exact same Bernoulli shift `bernoulliReversibleWhole`:
- The **passive cut** `u m _ = m` and **XOR/CNOT cut** `u m o = xor m o` BOTH have
  `historyOverflowBits = max 0 (t - 1) → +∞` (the legacy `C.u`-blind bound), YET their genuine
  update-sensitive cut time is identically zero (`updateCutTime = 0` for all `t`);
- The **clean-overwrite cut** `u _ o = o` has `updateCutTime t = t - 1 → +∞`. -/
theorem xorCut_vs_historyOverflow_separation (m₀ : Bool) :
    let W := bernoulliReversibleWhole.toForwardWhole
    let C_pass : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m _ => m⟩
    let C_xor : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m o => xor m o⟩
    let C_ow : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun _ o => o⟩
    (∀ t : ℕ, updateCutTime W C_pass m₀ t = 0) ∧
    (∀ t : ℕ, updateCutTime W C_xor m₀ t = 0) ∧
    (∀ t : ℕ, 1 ≤ t → historyOverflowBits W C_xor t = (t : ℝ) - 1) ∧
    (∀ t : ℕ, 1 ≤ t → updateCutTime W C_ow m₀ t = (t : ℝ) - 1) := by
  intro W C_pass C_xor C_ow
  refine ⟨fun t => passiveCut_updateCutTime_eq_zero W (fun f => f 0) m₀ t,
    fun t => xorCut_updateCutTime_eq_zero W (fun f => f 0) m₀ t, ?_,
    (overwriteCut_updateCutTime_eq m₀).2.2.2.2.1⟩
  intro t ht
  unfold historyOverflowBits historyOverflowRaw histCountF
  rw [bernoulli_realizedHistories_univ]
  have hcard : (Set.univ : Set (Fin t → Bool)).ncard = 2 ^ t := by simp
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one]
  simp only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact max_eq_right (by linarith)

/-- **Metatime separation witness:** on the non-surjective `Metatime.growingHistoryWhole`
(which carries an intrinsic forward arrow upstream of measurement), the passive cut and XOR
cut have `updateCutTime = 0` for all `t`, while the 1-bit clean-overwrite cut has
`updateCutTime t = t - 1 → +∞`. -/
theorem growingHistory_overwrite_vs_passive_and_xor (m₀ : Bool) :
    let W := Metatime.growingHistoryWhole.toForwardWhole
    let obs : List Bool × (ℕ → Bool) → Bool := fun p => p.2 0
    let C_pass : FiniteCut (List Bool × (ℕ → Bool)) Bool Bool := ⟨obs, fun m _ => m⟩
    let C_xor : FiniteCut (List Bool × (ℕ → Bool)) Bool Bool := ⟨obs, fun m o => xor m o⟩
    let C_ow : FiniteCut (List Bool × (ℕ → Bool)) Bool Bool := ⟨obs, fun _ o => o⟩
    Metatime.growingHistoryWhole.HasIntrinsicForwardArrow ∧
    (∀ t : ℕ, updateCutTime W C_pass m₀ t = 0) ∧
    (∀ t : ℕ, updateCutTime W C_xor m₀ t = 0) ∧
    (∀ t : ℕ, 1 ≤ t → updateCutTime W C_ow m₀ t = (t : ℝ) - 1) ∧
    Tendsto (updateCutTime W C_ow m₀) atTop atTop := by
  classical
  intro W obs C_pass C_xor C_ow
  have hIterSnd : ∀ (k : ℕ) (h : List Bool) (f : ℕ → Bool) (n : ℕ),
      (W.T^[k] (h, f)).2 n = f (n + k) := by
    intro k
    induction k with
    | zero => intro h f n; simp
    | succ k ih =>
      intro h f n
      rw [Function.iterate_succ_apply']
      change (W.T^[k] (h, f)).2 (n + 1) = f (n + (k + 1))
      rw [ih h f (n + 1)]
      congr 1
      omega
  have hObsIter : ∀ (k : ℕ) (h : List Bool) (f : ℕ → Bool),
      obs (W.T^[k] (h, f)) = f k := by
    intro k h f
    simpa [obs] using hIterSnd k h f 0
  have hStep0 : stepMergedBits W C_ow m₀ 0 = 0 := by
    rw [stepMergedBits_eq_zero_iff]
    intro o _ m₁ hm₁ m₂ hm₂ _
    obtain ⟨w₁, hw₁, _⟩ := (mem_compatibleMem W C_ow m₀ 0 o m₁).mp hm₁
    obtain ⟨w₂, hw₂, _⟩ := (mem_compatibleMem W C_ow m₀ 0 o m₂).mp hm₂
    have h1 : m₁ = m₀ := by simpa [recordAtF, foldHistory] using hw₁.symm
    have h2 : m₂ = m₀ := by simpa [recordAtF, foldHistory] using hw₂.symm
    exact h1.trans h2.symm
  have hCompK : ∀ k : ℕ, 1 ≤ k → ∀ o : Bool, compatibleMem W C_ow m₀ k o = Finset.univ := by
    intro k hk o
    ext m
    simp only [Finset.mem_univ, iff_true, mem_compatibleMem]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let f : ℕ → Bool := fun n => if n = j then m else o
    refine ⟨([], f), ?_, ?_⟩
    · simp only [recordAtF, foldHistory, historyF, C_ow, Fin.val_last, hObsIter]
      simp [f]
    · simp only [C_ow, hObsIter]
      simp [f]
  have hPostK : ∀ k : ℕ, 1 ≤ k → ∀ o : Bool, postUpdateMem W C_ow m₀ k o = {o} := by
    intro k hk o
    unfold postUpdateMem
    rw [hCompK k hk o]
    ext x
    simp [C_ow, eq_comm]
  have hAtK : ∀ k : ℕ, 1 ≤ k → ∀ o : Bool, stepMergedBitsAt W C_ow m₀ k o = 1 := by
    intro k hk o
    unfold stepMergedBitsAt
    rw [hCompK k hk o, hPostK k hk o]
    simp
  have hObsReal : ∀ k : ℕ, ∀ o : Bool, o ∈ realizedObs W C_ow k := by
    intro k o
    exact ⟨([], fun _ => o), by simp [C_ow, hObsIter]⟩
  have hStepK : ∀ k : ℕ, 1 ≤ k → stepMergedBits W C_ow m₀ k = 1 := by
    intro k hk
    refine le_antisymm ?_ ?_
    · exact stepMergedBits_le_of_forall W C_ow m₀ k zero_le_one fun o _ => (hAtK k hk o).le
    · rw [← hAtK k hk false]
      exact stepMergedBitsAt_le_stepMergedBits W C_ow m₀ k (hObsReal k false)
  have hUpd1 : updateCutTime W C_ow m₀ 1 = 0 := by
    rw [updateCutTime_succ, updateCutTime_zero, hStep0, add_zero]
  have hUpdGe1 : ∀ t : ℕ, 1 ≤ t → updateCutTime W C_ow m₀ t = (t : ℝ) - 1 := by
    intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction n with
    | zero => simpa using hUpd1
    | succ n ih =>
      have h1 : 1 ≤ n + 1 := by omega
      rw [show n + 1 + 1 = (n + 1) + 1 from rfl, updateCutTime_succ, ih h1,
        hStepK (n + 1) h1]
      push_cast
      ring
  have hPers : PersistentMemoryMerges W C_ow m₀ := by
    intro N
    refine ⟨max N 1, le_max_left N 1, false, hObsReal (max N 1) false, ?_⟩
    intro hInj
    have h0 := (stepMergedBitsAt_eq_zero_iff_injOn W C_ow m₀ (max N 1) false).mpr hInj
    rw [hAtK (max N 1) (le_max_right N 1) false] at h0
    norm_num at h0
  exact ⟨Metatime.growingHistoryWhole_hasIntrinsicForwardArrow,
    fun t => passiveCut_updateCutTime_eq_zero W obs m₀ t,
    fun t => xorCut_updateCutTime_eq_zero W obs m₀ t,
    hUpdGe1, updateCutTime_tendsto_atTop W C_ow m₀ hPers⟩

end ForcedErasure

/-! ### Section 4: Erased Distinctions Go to the Unread Whole (Tier 2: Injective Only) -/

section ErasedGoesToWhole

variable {Omega O M : Type*}

/-- **Theorem 2 (`erased_goes_to_whole_inj` — Tier 2 injective only, surjectivity not needed):**
If a joint map `F : Omega × M → Omega × M` is globally **injective** (it need NOT be
surjective) while its `M`-component merges two states with distinct cut memories `m₁ ≠ m₂`,
then its `Omega`-component distinguishes their images. -/
theorem erased_goes_to_whole_inj {F : Omega × M → Omega × M} (hF : Function.Injective F)
    {w₁ w₂ : Omega} {m₁ m₂ : M}
    (hm : m₁ ≠ m₂)
    (hMerge : (F (w₁, m₁)).2 = (F (w₂, m₂)).2) :
    (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1 :=
  Metatime.erased_goes_to_whole_of_injective hF hm hMerge

/-- Bijective specialization of `erased_goes_to_whole_inj` (kept for downstream callers). -/
theorem erased_goes_to_whole (F : (Omega × M) ≃ (Omega × M))
    {w₁ w₂ : Omega} {m₁ m₂ : M}
    (hm : m₁ ≠ m₂)
    (hMerge : (F (w₁, m₁)).2 = (F (w₂, m₂)).2) :
    (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1 :=
  erased_goes_to_whole_inj F.injective hm hMerge

/-- Tier 2 general pair form: if an injective `F : Omega × M → Omega × M` merges the
`M`-component of any two distinct joint states `p₁ ≠ p₂`, their `Omega`-components differ. -/
theorem erased_pair_goes_to_whole_inj {F : Omega × M → Omega × M} (hF : Function.Injective F)
    {p₁ p₂ : Omega × M} (hp : p₁ ≠ p₂) (hMerge : (F p₁).2 = (F p₂).2) :
    (F p₁).1 ≠ (F p₂).1 := by
  intro hWhole
  exact hp (hF (Prod.ext hWhole hMerge))

/-- Bijective specialization of `erased_pair_goes_to_whole_inj`. -/
theorem erased_pair_goes_to_whole (F : (Omega × M) ≃ (Omega × M))
    {p₁ p₂ : Omega × M} (hp : p₁ ≠ p₂) (hMerge : (F p₁).2 = (F p₂).2) :
    (F p₁).1 ≠ (F p₂).1 :=
  erased_pair_goes_to_whole_inj F.injective hp hMerge

/-- Back-reaction on a fixed whole state `w` (bijective specialization). -/
theorem erased_goes_to_whole_same_state (F : (Omega × M) ≃ (Omega × M))
    (w : Omega) {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (hMerge : (F (w, m₁)).2 = (F (w, m₂)).2) :
    (F (w, m₁)).1 ≠ (F (w, m₂)).1 :=
  erased_goes_to_whole F hm hMerge

/-- Tier 2 fiber injection into the unread whole (injective `F`, surjectivity not needed). -/
theorem erased_fiber_injects_into_whole_inj {F : Omega × M → Omega × M}
    (hF : Function.Injective F) (w : Omega) (m' : M) :
    Function.Injective (fun m : {m : M // (F (w, m)).2 = m'} => (F (w, m.1)).1) :=
  Metatime.erased_fiber_injects_into_whole_of_injective hF w m'

/-- Fiber injection into the unread whole (bijective specialization). -/
theorem erased_fiber_injects_into_whole (F : (Omega × M) ≃ (Omega × M))
    (w : Omega) (m' : M) :
    Function.Injective (fun m : {m : M // (F (w, m)).2 = m'} => (F (w, m.1)).1) :=
  erased_fiber_injects_into_whole_inj F.injective w m'

/-- Tier 1 (`ForwardWhole`): an uncoupled product step `(w, m) ↦ (W.T w, C.u m (C.obs w))`
fails to be injective on `Omega × M` as soon as `C.u · (C.obs w)` merges two distinct memory
states `m₁ ≠ m₂`. (Does not even require injectivity of `W.T`.) -/
theorem jointStepF_not_injective_of_mem_merge [Fintype M]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    {w : Omega} {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (hMerge : C.u m₁ (C.obs w) = C.u m₂ (C.obs w)) :
    ¬ Function.Injective (jointStepF W C) := by
  intro hInj
  have hEq : jointStepF W C (w, m₁) = jointStepF W C (w, m₂) := by
    simp [jointStepF, hMerge]
  exact hm (congrArg Prod.snd (hInj hEq))

/-- Bijective specialization of `jointStepF_not_injective_of_mem_merge`. -/
theorem jointStep_not_injective_of_mem_merge [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    {w : Omega} {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (hMerge : C.u m₁ (C.obs w) = C.u m₂ (C.obs w)) :
    ¬ Function.Injective (jointStep W C) :=
  jointStepF_not_injective_of_mem_merge W.toForwardWhole C hm hMerge

/-- **Converse (Tier 2 `InjectiveWhole`, why passive and XOR cuts need zero back-reaction):**
if `W : InjectiveWhole Omega` and every fixed-`o` slice `m ↦ C.u m o` is injective, then the
uncoupled joint step `jointStepF W.toForwardWhole C` is already globally injective on
`Omega × M` (and bijective when `W` is a `ReversibleWhole` and `M` is finite). -/
theorem jointStepF_injective_of_slice_injective [Fintype M]
    (W : InjectiveWhole Omega) (C : FiniteCut Omega O M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o)) :
    Function.Injective (jointStepF W.toForwardWhole C) := by
  rintro ⟨w₁, m₁⟩ ⟨w₂, m₂⟩ heq
  simp only [jointStepF, Prod.mk.injEq] at heq
  have hw : w₁ = w₂ := W.injective heq.1
  subst hw
  exact Prod.ext rfl (hSlice (C.obs w₁) heq.2)

/-- Tier 2 (`InjectiveWhole`): along any injective whole `W` (surjectivity not required),
distinct initial states `w₁ ≠ w₂` remain distinct at every step `t`. (Note: this depends only
on `W.injective`, not on any cut merge.) -/
theorem erased_history_distinguished_in_whole_inj
    (W : InjectiveWhole Omega) (t : ℕ) {w₁ w₂ : Omega} (hw : w₁ ≠ w₂) :
    W.T^[t] w₁ ≠ W.T^[t] w₂ :=
  fun hEq => hw (W.iterate_injective t hEq)

/-- Along the reversible whole `W`, distinct trajectories `w₁ ≠ w₂` remain distinct in `Omega`
at step `t`. (Note: `_hMerge` is unused; this is directly `W.T.injective.iterate t`.) -/
theorem erased_history_distinguished_in_whole [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (t : ℕ)
    {w₁ w₂ : Omega} (hw : w₁ ≠ w₂)
    (_hMerge : recordAt W C m₀ t w₁ = recordAt W C m₀ t w₂) :
    W.T^[t] w₁ ≠ W.T^[t] w₂ :=
  erased_history_distinguished_in_whole_inj W.toInjectiveWhole t hw

/-- Injective extension of one cut step on `Omega × M × List M`.
The whole component is `W.T`. The memory component is `C.u m (C.obs w)`.
The pre-update memory is pushed onto the tape. -/
def cutExportExtension [Fintype M] (W : ForwardWhole Omega) (C : FiniteCut Omega O M) :
    Omega × M × List M → Omega × M × List M
  | (w, m, tape) => (W.T w, C.u m (C.obs w), m :: tape)

theorem cutExportExtension_injective [Fintype M]
    (W : InjectiveWhole Omega) (C : FiniteCut Omega O M) :
    Function.Injective (cutExportExtension W.toForwardWhole C) := by
  rintro ⟨w₁, m₁, tape₁⟩ ⟨w₂, m₂, tape₂⟩ heq
  simp only [cutExportExtension] at heq
  have hw : W.T w₁ = W.T w₂ := congrArg Prod.fst heq
  have htail := congrArg Prod.snd heq
  have hmlist : m₁ :: tape₁ = m₂ :: tape₂ := congrArg Prod.snd htail
  injection hmlist with hm htape
  exact Prod.ext (W.injective hw) (Prod.ext hm htape)

theorem cutExportExtension_misses_unreachable [Fintype M]
    (W : InjectiveWhole Omega) (hArrow : W.HasIntrinsicForwardArrow)
    (C : FiniteCut Omega O M) :
    ∃ w₀ : Omega, ∀ (m : M) (tape : List M) (p : Omega × M × List M),
      cutExportExtension W.toForwardWhole C p ≠ (w₀, m, tape) := by
  have hEx : ∃ w₀ : Omega, ∀ w : Omega, W.T w ≠ w₀ := by
    by_contra hAll
    push Not at hAll
    exact hArrow hAll
  obtain ⟨w₀, hw₀⟩ := hEx
  refine ⟨w₀, ?_⟩
  intro m tape p heq
  have hw : W.T p.1 = w₀ := by
    simpa [cutExportExtension] using congrArg Prod.fst heq
  exact hw₀ p.1 hw

theorem cutExportExtension_distinguishes_merge [Fintype M]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    {w : Omega} {m₁ m₂ : M} {tape : List M}
    (hm : m₁ ≠ m₂)
    (hMerge : C.u m₁ (C.obs w) = C.u m₂ (C.obs w)) :
    cutExportExtension W C (w, m₁, tape) ≠ cutExportExtension W C (w, m₂, tape) ∧
      (cutExportExtension W C (w, m₁, tape)).2.1 =
        (cutExportExtension W C (w, m₂, tape)).2.1 := by
  refine ⟨?_, by simp [cutExportExtension, hMerge]⟩
  intro heq
  have hmlist : m₁ :: tape = m₂ :: tape := by
    simpa [cutExportExtension] using congrArg (fun p => p.2.2) heq
  injection hmlist with hmEq _
  exact hm hmEq

/-- **Injective cut extension tied to `W.T` and `C.u` (`injective_cut_extension_implements_update`):**
`cutExportExtension W C` is injective when `W` is an `InjectiveWhole`. Its whole component
equals `W.T` and its memory component equals `C.u`. If `W.T` misses a state, the extension
misses every joint state with that whole component. A merge of `C.u` is still distinguished
by the tape. This is not `jointStepF`, which drops the pre-update memory. -/
theorem injective_cut_extension_implements_update [Fintype M]
    (W : InjectiveWhole Omega) (hArrow : W.HasIntrinsicForwardArrow)
    (C : FiniteCut Omega O M) :
    Function.Injective (cutExportExtension W.toForwardWhole C) ∧
    (∀ (w : Omega) (m : M) (tape : List M),
      (cutExportExtension W.toForwardWhole C (w, m, tape)).1 = W.T w ∧
        (cutExportExtension W.toForwardWhole C (w, m, tape)).2.1 = C.u m (C.obs w)) ∧
    (∃ w₀ : Omega, ∀ (m : M) (tape : List M) (p : Omega × M × List M),
      cutExportExtension W.toForwardWhole C p ≠ (w₀, m, tape)) ∧
    (∀ {w : Omega} {m₁ m₂ : M} {tape : List M},
      m₁ ≠ m₂ → C.u m₁ (C.obs w) = C.u m₂ (C.obs w) →
        cutExportExtension W.toForwardWhole C (w, m₁, tape) ≠
          cutExportExtension W.toForwardWhole C (w, m₂, tape)) := by
  refine ⟨cutExportExtension_injective W C, ?_,
    cutExportExtension_misses_unreachable W hArrow C, ?_⟩
  · intro w m tape
    simp [cutExportExtension]
  · intro w m₁ m₂ tape hm hMerge
    exact (cutExportExtension_distinguishes_merge W.toForwardWhole C hm hMerge).1

end ErasedGoesToWhole

/-! ### Section 5: Landauer Heat per Merged Bit (Derived from Second Law + Legacy Bridge) -/

section LandauerPerMerge

variable {Omega O M : Type*} [Fintype M]

/-- **Support-restricted Shannon entropy upper bound:**
any probability distribution `p` on a finite type `Ω` supported inside `S : Finset Ω` has
Shannon entropy at most `Real.log S.card`. -/
theorem shannonEntropy_le_log_support {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Landauer.ProbDist Ω) (S : Finset Ω) (hSupp : ∀ ω, p.prob ω ≠ 0 → ω ∈ S) :
    Landauer.shannonEntropy p ≤ Real.log (S.card : ℝ) := by
  have hSumS : ∑ ω ∈ S, p.prob ω = 1 := by
    rw [← p.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ S) fun ω _ hω => by
      by_contra hne
      exact hω (hSupp ω hne)
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    rw [hEmpty, Finset.sum_empty] at hSumS
    norm_num at hSumS
  have hEntS : Landauer.shannonEntropy p = ∑ ω ∈ S, Real.negMulLog (p.prob ω) := by
    unfold Landauer.shannonEntropy
    exact (Finset.sum_subset (Finset.subset_univ S) fun ω _ hω => by
      have hp0 : p.prob ω = 0 := by
        by_contra hne
        exact hω (hSupp ω hne)
      simp [hp0]).symm
  set n : ℝ := (S.card : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr hS_pos
  have hsum :
      ∑ ω ∈ S, Real.negMulLog (n * p.prob ω) ≤ ∑ ω ∈ S, (1 - n * p.prob ω) :=
    Finset.sum_le_sum fun ω _ =>
      Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (p.nonneg ω))
  have hlhs :
      ∑ ω ∈ S, Real.negMulLog (n * p.prob ω) = n * (Landauer.shannonEntropy p - Real.log n) := by
    simp_rw [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hSumS, one_mul, ← hEntS,
      Real.negMulLog_def]
    ring
  have hrhs : ∑ ω ∈ S, (1 - n * p.prob ω) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, hSumS, mul_one]
    simp [n]
  rw [hlhs, hrhs] at hsum
  nlinarith

/-- Any probability distribution supported on a singleton `{b}` is `Landauer.ProbDist.pointMass b`. -/
theorem probDist_eq_pointMass_of_support_singleton {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : Landauer.ProbDist Ω) (b : Ω) (hSupp : ∀ ω, p.prob ω ≠ 0 → ω = b) :
    p = Landauer.ProbDist.pointMass b := by
  ext ω
  by_cases hω : ω = b
  · subst hω
    have hSum : ∑ x : Ω, p.prob x = p.prob ω := by
      rw [Finset.sum_eq_single ω]
      · intro x _ hne
        by_contra h0
        exact hne (hSupp x h0)
      · intro hAbs; exact absurd (Finset.mem_univ ω) hAbs
    have hb1 : p.prob ω = 1 := by linarith [p.sum_eq_one, hSum]
    simp [Landauer.ProbDist.pointMass, hb1]
  · have h0 : p.prob ω = 0 := by
      by_contra hne
      exact hω (hSupp ω hne)
    simp [Landauer.ProbDist.pointMass, hω, h0]

/-- **Thermodynamic step-update model (`CutStepThermodynamicModel`):**
A family of experiments on `M` coupled to `bath`, without postulating
`updateCutTime ≤ erasedBits`.
At each step `k`, `obsAt k` is a realized observation attaining `stepMergedBits W C m₀ k`
(chosen separately at that step). The process `stepProc k` starts from the uniform distribution
on `compatibleMem W C m₀ k (obsAt k)` and ends supported on `postUpdateMem`. The final law is
not required to be the pushforward of the initial law under `C.u`, and the steps are not
required to be the conditionals of one trajectory measure.

`updateCutTime W C m₀ t ≤ model.erasedBits t` and
`k_B T ln 2 * updateCutTime W C m₀ t ≤ model.totalHeat t` bound the sum of the heats of these
selected experiments. -/
structure CutStepThermodynamicModel [DecidableEq M]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (bath : Landauer.ThermalBath) where
  /-- Realized observation occurring at step `k`. -/
  obsAt : ℕ → O
  /-- `obsAt k` is realized by `W` at step `k`. -/
  obsAt_realized : ∀ k : ℕ, obsAt k ∈ realizedObs W C k
  /-- `obsAt k` attains the step's merged-bit count (e.g., automatic for uniform-merge cuts
  or via `exists_realizedObs_eq_stepMergedBits`). -/
  obsAt_attains : ∀ k : ℕ, stepMergedBitsAt W C m₀ k (obsAt k) = stepMergedBits W C m₀ k
  /-- Physical thermodynamic process on `M` executing step `k` under `second_law`. -/
  stepProc : ℕ → Landauer.ThermodynamicProcess (Ω := M) bath
  /-- Pre-step memory state conditioned on `obsAt k` is uniform over `compatibleMem`. -/
  initial_uniform : ∀ k : ℕ,
    ∃ hNe : (compatibleMem W C m₀ k (obsAt k)).Nonempty,
      (stepProc k).initial = Landauer.ProbDist.uniformOn (compatibleMem W C m₀ k (obsAt k)) hNe
  /-- Post-step memory state is supported on the update image `postUpdateMem`. -/
  final_supported : ∀ k : ℕ, ∀ m : M,
    (stepProc k).final.prob m ≠ 0 → m ∈ postUpdateMem W C m₀ k (obsAt k)

/-- Cumulative Shannon bits erased by a `CutStepThermodynamicModel` over steps `0 .. t - 1`. -/
noncomputable def CutStepThermodynamicModel.erasedBits [DecidableEq M]
    {W : ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M} {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W C m₀ bath) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t,
    (Landauer.shannonEntropy (model.stepProc k).initial -
      Landauer.shannonEntropy (model.stepProc k).final) / Real.log 2

/-- Cumulative heat delivered to `bath` by a `CutStepThermodynamicModel` over steps `0 .. t - 1`. -/
def CutStepThermodynamicModel.totalHeat [DecidableEq M]
    {W : ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M} {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W C m₀ bath) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, (model.stepProc k).heat

/-- **Derived (not postulated!) single-step erasure bound:**
`stepMergedBits W C m₀ k ≤ (H(initial) - H(final)) / ln 2`, proved directly from
`Landauer.shannonEntropy_uniformOn` and `shannonEntropy_le_log_support`. -/
theorem CutStepThermodynamicModel.stepMergedBits_le_stepErasedBits [DecidableEq M]
    {W : ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M} {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W C m₀ bath) (k : ℕ) :
    stepMergedBits W C m₀ k ≤
      (Landauer.shannonEntropy (model.stepProc k).initial -
        Landauer.shannonEntropy (model.stepProc k).final) / Real.log 2 := by
  obtain ⟨hNe, hInit⟩ := model.initial_uniform k
  have hInitEnt : Landauer.shannonEntropy (model.stepProc k).initial =
      Real.log ((compatibleMem W C m₀ k (model.obsAt k)).card : ℝ) := by
    rw [hInit, Landauer.shannonEntropy_uniformOn]
  have hFinEnt : Landauer.shannonEntropy (model.stepProc k).final ≤
      Real.log ((postUpdateMem W C m₀ k (model.obsAt k)).card : ℝ) :=
    shannonEntropy_le_log_support (model.stepProc k).final
      (postUpdateMem W C m₀ k (model.obsAt k)) (model.final_supported k)
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← model.obsAt_attains k]
  unfold stepMergedBitsAt
  simp only [Real.logb]
  rw [← sub_div, hInitEnt]
  exact div_le_div_of_nonneg_right (by linarith) hlogPos.le

/-- **Derived (not postulated!) cumulative erasure bound:**
`updateCutTime W C m₀ t ≤ model.erasedBits t`, proved directly from the step dynamics. -/
theorem CutStepThermodynamicModel.updateCutTime_le_erasedBits [DecidableEq M]
    {W : ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M} {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W C m₀ bath) (t : ℕ) :
    updateCutTime W C m₀ t ≤ model.erasedBits t := by
  unfold updateCutTime CutStepThermodynamicModel.erasedBits
  exact Finset.sum_le_sum fun k _ => model.stepMergedBits_le_stepErasedBits k

/-- **Derived Landauer heat floor for `updateCutTime` (zero postulated `cutTime ≤ erasedBits`):**
`k_B T ln 2 * updateCutTime W C m₀ t ≤ model.totalHeat t`, proved directly from
`Landauer.heat_ge_of_second_law` and `CutStepThermodynamicModel.updateCutTime_le_erasedBits`. -/
theorem CutStepThermodynamicModel.landauer_heat_ge_updateCutTime [DecidableEq M]
    {W : ForwardWhole Omega} {C : FiniteCut Omega O M} {m₀ : M} {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W C m₀ bath) (t : ℕ) :
    bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ model.totalHeat t := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hlandPos : 0 ≤ bath.kT * Real.log 2 := (mul_pos bath.kT_pos hlogPos).le
  calc
    bath.kT * Real.log 2 * updateCutTime W C m₀ t
        ≤ bath.kT * Real.log 2 * model.erasedBits t :=
          mul_le_mul_of_nonneg_left (model.updateCutTime_le_erasedBits t) hlandPos
    _ = ∑ k ∈ Finset.range t,
          bath.kT * (Landauer.shannonEntropy (model.stepProc k).initial -
            Landauer.shannonEntropy (model.stepProc k).final) := by
          unfold CutStepThermodynamicModel.erasedBits
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp [hlogNe]
    _ ≤ ∑ k ∈ Finset.range t, (model.stepProc k).heat :=
          Finset.sum_le_sum fun k _ => Landauer.heat_ge_of_second_law (model.stepProc k)
    _ = model.totalHeat t := rfl

/-- Update-sensitive thermodynamic registrar bridge linking `updateCutTime` to a
`RecordPrice.FiniteRegistrarRun` on an arbitrary `Cell` type.

Note: when `Cell` is decoupled from `M`, `mergedBits_le_erasedBits` is an explicit coupling
assumption; when `M = Bool` and the physical steps end in point masses (as for every 1-bit
overwrite cut), `CutStepThermodynamicModel.toUpdateCutThermodynamicBridge` **derives** this
bridge as a theorem with zero postulated inequality. -/
structure UpdateCutThermodynamicBridge
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Thermodynamic registrar run implementing the cut's memory up to step `t`. -/
  run : ℕ → RecordPrice.FiniteRegistrarRun Cell bath
  /-- Coupling inequality: `updateCutTime W C m₀ t ≤ (run t).erasedBits`. -/
  mergedBits_le_erasedBits : ∀ t : ℕ, updateCutTime W C m₀ t ≤ (run t).erasedBits

private def alternatingUnitOps : ℕ → List (SteadyRegistrar.Op Unit)
  | 0 => []
  | n + 1 => alternatingUnitOps n ++ [SteadyRegistrar.Op.write (), SteadyRegistrar.Op.reset ()]

private theorem alternatingUnitOps_valid (n : ℕ) :
    SteadyRegistrar.run (∅ : Finset Unit) (alternatingUnitOps n) = some ∅ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [alternatingUnitOps, SteadyRegistrar.run_append, ih, SteadyRegistrar.run,
      SteadyRegistrar.step]

private theorem alternatingUnitOps_writes (n : ℕ) :
    SteadyRegistrar.writes (alternatingUnitOps n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [alternatingUnitOps, SteadyRegistrar.writes_append, SteadyRegistrar.writes, ih]

private theorem alternatingUnitOps_resets (n : ℕ) :
    SteadyRegistrar.resets (alternatingUnitOps n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [alternatingUnitOps, SteadyRegistrar.resets_append, SteadyRegistrar.resets, ih]

/-- **Theorem-backed `UpdateCutThermodynamicBridge` for 1-bit point-mass cuts (`M = Bool`):**
whenever every step of a `CutStepThermodynamicModel` on `Bool` ends in a point mass (which
holds automatically whenever `|postUpdateMem| = 1`, e.g. for any 1-bit overwrite cut),
the `RecordPrice.FiniteRegistrarRun Unit bath` executing `t` alternating zero-heat copies and
`model.stepProc` resets **proves** `updateCutTime W C m₀ t ≤ (run t).erasedBits` directly from
`CutStepThermodynamicModel.updateCutTime_le_erasedBits`, with zero postulated inequality! -/
noncomputable def CutStepThermodynamicModel.toUpdateCutThermodynamicBridge
    {W : ForwardWhole Omega} {C : FiniteCut Omega O Bool} {m₀ : Bool}
    {bath : Landauer.ThermalBath}
    (model : CutStepThermodynamicModel W C m₀ bath)
    (hPoint : ∀ k : ℕ, ∃ b : Bool, (model.stepProc k).final = Landauer.ProbDist.pointMass b) :
    UpdateCutThermodynamicBridge W C m₀ Unit bath where
  run t :=
    { ops := alternatingUnitOps t
      start := ∅
      final := ∅
      valid := alternatingUnitOps_valid t
      writeDist := fun _ => Landauer.ProbDist.uniformBit
      writeBlank := fun _ => false
      writeProc := fun _ => RecordPrice.idealBitCopy bath Landauer.ProbDist.uniformBit false
      write_init := fun _ => rfl
      write_final := fun _ => rfl
      resetBlank := fun i => (hPoint i.val).choose
      resetProc := fun i => model.stepProc i.val
      reset_final := fun i => (hPoint i.val).choose_spec }
  mergedBits_le_erasedBits t := by
    have hLe := model.updateCutTime_le_erasedBits t
    have hEq :
        (RecordPrice.FiniteRegistrarRun.erasedBits
          { ops := alternatingUnitOps t
            start := ∅
            final := ∅
            valid := alternatingUnitOps_valid t
            writeDist := fun _ => Landauer.ProbDist.uniformBit
            writeBlank := fun _ => false
            writeProc := fun _ => RecordPrice.idealBitCopy bath Landauer.ProbDist.uniformBit false
            write_init := fun _ => rfl
            write_final := fun _ => rfl
            resetBlank := fun i => (hPoint i.val).choose
            resetProc := fun i => model.stepProc i.val
            reset_final := fun i => (hPoint i.val).choose_spec }) = model.erasedBits t := by
      unfold RecordPrice.FiniteRegistrarRun.erasedBits RecordPrice.FiniteRegistrarRun.erasedEntropy
        CutStepThermodynamicModel.erasedBits
      rw [← Finset.sum_div]
      congr 1
      have hr : SteadyRegistrar.resets (alternatingUnitOps t) = t := alternatingUnitOps_resets t
      let e : Fin (SteadyRegistrar.resets (alternatingUnitOps t)) ≃ Fin t := finCongr hr
      calc
        ∑ i : Fin (SteadyRegistrar.resets (alternatingUnitOps t)),
            (Landauer.shannonEntropy (model.stepProc i.val).initial -
              Landauer.shannonEntropy (model.stepProc i.val).final)
            = ∑ j : Fin t,
                (Landauer.shannonEntropy (model.stepProc j.val).initial -
                  Landauer.shannonEntropy (model.stepProc j.val).final) := by
              refine Fintype.sum_equiv e _ _ fun i => ?_
              rfl
        _ = ∑ k ∈ Finset.range t,
              (Landauer.shannonEntropy (model.stepProc k).initial -
                Landauer.shannonEntropy (model.stepProc k).final) := by
              simpa using Fin.sum_univ_eq_sum_range
                (fun k => Landauer.shannonEntropy (model.stepProc k).initial -
                  Landauer.shannonEntropy (model.stepProc k).final) t
    exact hLe.trans hEq.ge

/-- **Explicit hypothesis structure (legacy `cutTime` / history-overflow bridge):**
Bridges the legacy history-capacity bound `cutTime W C t` (`historyOverflowBits`) to
`RecordPrice.FiniteRegistrarRun.erasedBits`.

**Honest scope note (Audit Defect 1):** `mergedBits_le_erasedBits` is an **explicit coupling
assumption**, not derived from `C.u` (and cannot hold for a zero-heat passive or XOR cut
where `cutTime → +∞` yet `erasedBits = 0`). Retained for downstream compatibility; for a
derived (non-postulated) thermodynamic bridge on actual `C.u` memory merges, use
`CutStepThermodynamicModel` and `CutStepThermodynamicModel.toUpdateCutThermodynamicBridge`. -/
structure CutThermodynamicBridge
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Thermodynamic registrar run implementing the cut's memory up to step `t`. -/
  run : ℕ → RecordPrice.FiniteRegistrarRun Cell bath
  /-- Explicit bridge assumption: `cutTime W C t ≤ (run t).erasedBits`. -/
  mergedBits_le_erasedBits : ∀ t : ℕ, cutTime W C t ≤ (run t).erasedBits

/-- General `RecordPrice` reset bound in bit units: for any `FiniteRegistrarRun` and any real
merged-bit count `b ≤ R.erasedBits`, both `resetHeat` and `totalHeat` are at least
`k_B T ln 2 * b`. -/
theorem landauer_of_merged_bits {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} (R : RecordPrice.FiniteRegistrarRun Cell bath)
    {b : ℝ} (hb : b ≤ R.erasedBits) :
    bath.kT * Real.log 2 * b ≤ R.resetHeat ∧
    bath.kT * Real.log 2 * b ≤ R.totalHeat := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hlandPos : 0 ≤ bath.kT * Real.log 2 := (mul_pos bath.kT_pos hlogPos).le
  have hreset_bits : bath.kT * Real.log 2 * R.erasedBits ≤ R.resetHeat := by
    have heq : bath.kT * Real.log 2 * R.erasedBits = bath.kT * R.erasedEntropy := by
      unfold RecordPrice.FiniteRegistrarRun.erasedBits
      field_simp [hlogNe]
    rw [heq]
    exact R.resetHeat_ge_erasedEntropy
  have htotal_bits : bath.kT * Real.log 2 * R.erasedBits ≤ R.totalHeat := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using R.totalHeat_ge_erasedBits
  exact ⟨(mul_le_mul_of_nonneg_left hb hlandPos).trans hreset_bits,
    (mul_le_mul_of_nonneg_left hb hlandPos).trans htotal_bits⟩

/-- Landauer bound for `updateCutTime` via `UpdateCutThermodynamicBridge`. -/
theorem landauer_per_merge_update {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (bridge : UpdateCutThermodynamicBridge W C m₀ Cell bath) (t : ℕ) :
    bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ (bridge.run t).resetHeat ∧
    bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ (bridge.run t).totalHeat :=
  landauer_of_merged_bits (bridge.run t) (bridge.mergedBits_le_erasedBits t)

/-- **Theorem 3 (`landauer_per_merge` — legacy `CutThermodynamicBridge` specialization):**
Each legacy `cutTime` bit costs at least `k_B T ln 2` of heat under the explicit hypothesis
structure `CutThermodynamicBridge`. -/
theorem landauer_per_merge {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (bridge : CutThermodynamicBridge W C Cell bath) (t : ℕ) :
    bath.kT * Real.log 2 * cutTime W C t ≤ (bridge.run t).resetHeat ∧
    bath.kT * Real.log 2 * cutTime W C t ≤ (bridge.run t).totalHeat ∧
    bath.kT * Real.log 2 * mergedBitsLower W C t ≤ (bridge.run t).totalHeat := by
  have h := landauer_of_merged_bits (bridge.run t) (bridge.mergedBits_le_erasedBits t)
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hraw : mergedBitsLower W C t ≤ cutTime W C t := le_max_right 0 _
  exact ⟨h.1, h.2, (mul_le_mul_of_nonneg_left hraw hlandPos).trans h.2⟩

/-- Direct Second-Law companion (without needing `CutThermodynamicBridge`): any
`Landauer.ThermodynamicProcess` on a finite space `H` taking a uniform distribution over a
nonempty set `S` of realized histories to a distribution whose Shannon entropy is bounded by
`Real.log |M|` (the maximum entropy a memory `M` can hold) dissipates at least
`k_B T ln 2 * (log₂ |S| - log₂ |M|)` of heat. -/
theorem landauer_per_merge_process {H : Type*} [Fintype H] [DecidableEq H]
    {bath : Landauer.ThermalBath}
    (proc : Landauer.ThermodynamicProcess (Ω := H) bath)
    (S : Finset H) (hS : S.Nonempty)
    (hInit : proc.initial = Landauer.ProbDist.uniformOn S hS)
    (hFinal : Landauer.shannonEntropy proc.final ≤ Real.log (Fintype.card M : ℝ)) :
    bath.kT * Real.log 2 * (Real.logb 2 (S.card : ℝ) - Real.logb 2 (Fintype.card M : ℝ)) ≤
      proc.heat := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
  have hSecond := Landauer.heat_ge_of_second_law proc
  rw [hInit, Landauer.shannonEntropy_uniformOn S hS] at hSecond
  have hDrop : Real.log (S.card : ℝ) - Real.log (Fintype.card M : ℝ) ≤
      Real.log (S.card : ℝ) - Landauer.shannonEntropy proc.final :=
    sub_le_sub_left hFinal _
  have hBit :
      bath.kT * Real.log 2 * (Real.logb 2 (S.card : ℝ) - Real.logb 2 (Fintype.card M : ℝ)) =
        bath.kT * (Real.log (S.card : ℝ) - Real.log (Fintype.card M : ℝ)) := by
    simp only [Real.logb]
    field_simp [hlogNe]
  rw [hBit]
  exact (mul_le_mul_of_nonneg_left hDrop bath.kT_pos.le).trans hSecond

end LandauerPerMerge

/-! ### Section 6: Emergent Clock and Arrow of Time at the Cut (Tiers 1, 2, and 3) -/

section ArrowAtTheCut

variable {Omega O M : Type*} [Fintype M]

theorem historyOverflowBits_nonneg (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    0 ≤ historyOverflowBits W C t :=
  le_max_left 0 _

/-- Legacy `cutTime` is always nonnegative. -/
theorem cutTime_nonneg (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    0 ≤ cutTime W C t :=
  le_max_left 0 _

theorem historyOverflowBits_zero [Nonempty M] (W : ForwardWhole Omega) (C : FiniteCut Omega O M) :
    historyOverflowBits W C 0 = 0 := by
  unfold historyOverflowBits historyOverflowRaw
  have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) :=
    Real.logb_nonneg one_lt_two hM
  have h0 : histCountF W C 0 ≤ 1 := histCountF_zero_le_one W C
  have hlog0 : Real.logb 2 (histCountF W C 0 : ℝ) = 0 := by
    interval_cases h : histCountF W C 0 <;> simp
  rw [hlog0]
  exact max_eq_left (by linarith)

/-- At step `0`, no histories have merged and `cutTime W C 0 = 0`. -/
theorem cutTime_zero [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    cutTime W C 0 = 0 :=
  historyOverflowBits_zero W.toForwardWhole C

theorem historyOverflowBits_mono [Nonempty M] (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistoriesF W C) :
    Monotone (historyOverflowBits W C) := by
  intro s t hst
  unfold historyOverflowBits historyOverflowRaw
  by_cases hs : histCountF W C s = 0
  · have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
    rw [hs, Nat.cast_zero, Real.logb_zero]
    rw [max_eq_left (by linarith)]
    exact le_max_left 0 _
  · have hsPos : (0 : ℝ) < (histCountF W C s : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hle : (histCountF W C s : ℝ) ≤ (histCountF W C t : ℝ) :=
      Nat.cast_le.mpr (histCountF_mono W C hFin hst)
    have hlog : Real.logb 2 (histCountF W C s : ℝ) ≤ Real.logb 2 (histCountF W C t : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hsPos hle
    exact max_le_max_left 0 (sub_le_sub_right hlog _)

/-- Legacy `cutTime` is monotone nondecreasing in the step count `t`. -/
theorem cutTime_mono [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C) :
    Monotone (cutTime W C) :=
  historyOverflowBits_mono W.toForwardWhole C hFin

theorem historyOverflowBits_unbounded [Nonempty M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (hRich : RichHistoryF W C) :
    ∀ B : ℝ, ∃ t : ℕ, B < historyOverflowBits W C t := by
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (B + Real.logb 2 (Fintype.card M : ℝ))
  obtain ⟨t, ht⟩ := hRich.2 (2 ^ k)
  refine ⟨t, ?_⟩
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hltR : (2 : ℝ) ^ k < (histCountF W C t : ℝ) := by exact_mod_cast ht
  have hlog : (k : ℝ) < Real.logb 2 (histCountF W C t : ℝ) := by
    have h1 := Real.logb_lt_logb one_lt_two hpowPos hltR
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
  have hraw : B < historyOverflowRaw W C t := by
    unfold historyOverflowRaw
    linarith
  exact hraw.trans_le (le_max_right 0 _)

/-- Under `RichHistory W C`, legacy `cutTime W C t` grows beyond every real bound `B`. -/
theorem cutTime_unbounded [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hRich : RichHistory W C) :
    ∀ B : ℝ, ∃ t : ℕ, B < cutTime W C t :=
  historyOverflowBits_unbounded W.toForwardWhole C hRich

theorem historyOverflowBits_tendsto_atTop [Nonempty M] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (hRich : RichHistoryF W C) :
    Tendsto (historyOverflowBits W C) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨t₀, ht₀⟩ := historyOverflowBits_unbounded W C hRich B
  exact ⟨t₀, fun t ht => ht₀.le.trans (historyOverflowBits_mono W C hRich.1 ht)⟩

/-- Under `RichHistory W C`, legacy `cutTime W C t → +∞` as `t → ∞`. -/
theorem cutTime_tendsto_atTop [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hRich : RichHistory W C) :
    Tendsto (cutTime W C) atTop atTop :=
  historyOverflowBits_tendsto_atTop W.toForwardWhole C hRich

/-- Legacy `Metatime.RegisteredClock` lifting `cutTime` (`historyOverflowBits`). -/
noncomputable def cutClock [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) :
    Metatime.RegisteredClock where
  work x := cutTime W C ⌊x⌋₊
  work_nonneg x := cutTime_nonneg W C ⌊x⌋₊
  work_mono := (cutTime_mono W C hFin).comp Nat.floor_mono
  ownTime x := cutTime W C ⌊x⌋₊ / ch.rate
  time_mono _ _ hst :=
    div_le_div_of_nonneg_right ((cutTime_mono W C hFin) (Nat.floor_mono hst)) ch.rate_pos.le
  channel := ch
  rate_bound s t _ := by
    have hr : ch.rate ≠ 0 := ch.rate_pos.ne'
    have heq :
        ch.rate * (cutTime W C ⌊t⌋₊ / ch.rate - cutTime W C ⌊s⌋₊ / ch.rate) =
          cutTime W C ⌊t⌋₊ - cutTime W C ⌊s⌋₊ := by
      field_simp [hr]
    exact heq.ge

theorem cutClock_work_nat [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) (t : ℕ) :
    (cutClock W C hFin ch).work (t : ℝ) = cutTime W C t := by
  simp [cutClock]

theorem cutClock_count_unbounded [Nonempty M] (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (hRich : RichHistory W C)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) :
    ∀ N : ℕ, ∃ t : ℕ, N < (cutClock W C hRich.1 ch).count (t : ℝ) := by
  intro N
  obtain ⟨t, ht⟩ := cutTime_unbounded W C hRich ((N : ℝ) + 1)
  refine ⟨t, ?_⟩
  unfold Metatime.RegisteredClock.count
  rw [cutClock_work_nat W C hRich.1 ch t]
  have hle : N + 1 ≤ ⌊cutTime W C t⌋₊ :=
    (Nat.le_floor_iff (cutTime_nonneg W C t)).mpr (by exact_mod_cast ht.le)
  omega

/-- Tier 1 (`ForwardWhole`) one-step branching bound for a finite observation alphabet `O`. -/
theorem histCountF_succ_le_mul_card [Fintype O] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    histCountF W C (t + 1) ≤ histCountF W C t * Fintype.card O := by
  let splitLast : (Fin (t + 1) → O) → (Fin t → O) × O :=
    fun h => (prefixHistory h, h (Fin.last t))
  have hSplitInj : Function.Injective splitLast := by
    intro h₁ h₂ heq
    have hpre : prefixHistory h₁ = prefixHistory h₂ := congrArg Prod.fst heq
    have hlast : h₁ (Fin.last t) = h₂ (Fin.last t) := congrArg Prod.snd heq
    ext i
    refine Fin.lastCases hlast (fun j => congrFun hpre j) i
  have hSub : splitLast '' realizedHistoriesF W C (t + 1) ⊆
      realizedHistoriesF W C t ×ˢ (Set.univ : Set O) := by
    rintro _ ⟨h, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨w, rfl⟩, Set.mem_univ _⟩
  unfold histCountF
  calc
    (realizedHistoriesF W C (t + 1)).ncard
        = (splitLast '' realizedHistoriesF W C (t + 1)).ncard :=
          (Set.ncard_image_of_injective _ hSplitInj).symm
    _ ≤ (realizedHistoriesF W C t ×ˢ (Set.univ : Set O)).ncard :=
          Set.ncard_le_ncard hSub ((Set.toFinite _).prod (Set.toFinite _))
    _ = (realizedHistoriesF W C t).ncard * Fintype.card O := by
          rw [Set.ncard_prod]
          simp

theorem histCount_succ_le_mul_card [Fintype O] (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    histCount W C (t + 1) ≤ histCount W C t * Fintype.card O :=
  histCountF_succ_le_mul_card W.toForwardWhole C t

theorem histCountF_add_le_mul_pow [Fintype O] (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m d : ℕ) :
    histCountF W C (m + d) ≤ histCountF W C m * (Fintype.card O) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      histCountF W C (m + (d + 1)) = histCountF W C ((m + d) + 1) := by rw [Nat.add_assoc]
      _ ≤ histCountF W C (m + d) * Fintype.card O := histCountF_succ_le_mul_card W C (m + d)
      _ ≤ (histCountF W C m * (Fintype.card O) ^ d) * Fintype.card O :=
            Nat.mul_le_mul_right _ ih
      _ = histCountF W C m * (Fintype.card O) ^ (d + 1) := by rw [pow_succ, mul_assoc]

theorem histCount_add_le_mul_pow [Fintype O] (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (m d : ℕ) :
    histCount W C (m + d) ≤ histCount W C m * (Fintype.card O) ^ d :=
  histCountF_add_le_mul_pow W.toForwardWhole C m d

theorem historyOverflowBits_sub_le_step_rate [Nonempty M] [Fintype O]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hO : 2 ≤ Fintype.card O) {m n : ℕ} (hmn : m ≤ n) :
    historyOverflowBits W C n - historyOverflowBits W C m ≤
      Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) := by
  have hOgt1 : (1 : ℝ) < (Fintype.card O : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card O by omega)
  have hOpos : (0 : ℝ) < (Fintype.card O : ℝ) := zero_lt_one.trans hOgt1
  have hlogO : 0 ≤ Real.logb 2 (Fintype.card O : ℝ) := Real.logb_nonneg one_lt_two hOgt1.le
  have hdiff_nonneg : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have hrhs_nonneg : 0 ≤ Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) :=
    mul_nonneg hlogO hdiff_nonneg
  by_cases hm0 : histCountF W C m = 0
  · have hEmpty : realizedHistoriesF W C m = ∅ :=
      (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hm0
    have hOmegaEmpty : IsEmpty Omega := by
      refine ⟨fun w => ?_⟩
      have hmem : historyF W C m w ∈ (∅ : Set (Fin m → O)) := hEmpty ▸ ⟨w, rfl⟩
      exact Set.notMem_empty _ hmem
    have hEmptyN : realizedHistoriesF W C n = ∅ := by
      ext h
      simp only [realizedHistoriesF, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro w
      exact False.elim (hOmegaEmpty.false w)
    have hn0 : histCountF W C n = 0 := by simp [histCountF, hEmptyN]
    have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
    have hcm : historyOverflowBits W C m = 0 := by
      unfold historyOverflowBits historyOverflowRaw
      rw [hm0, Nat.cast_zero, Real.logb_zero]
      exact max_eq_left (by linarith)
    have hcn : historyOverflowBits W C n = 0 := by
      unfold historyOverflowBits historyOverflowRaw
      rw [hn0, Nat.cast_zero, Real.logb_zero]
      exact max_eq_left (by linarith)
    rw [hcm, hcn, sub_self]
    exact hrhs_nonneg
  · set d : ℕ := n - m
    have hmd : m + d = n := Nat.add_sub_of_le hmn
    have hcount : histCountF W C n ≤ histCountF W C m * (Fintype.card O) ^ d := by
      simpa [hmd] using histCountF_add_le_mul_pow W C m d
    have hmPos : (0 : ℝ) < (histCountF W C m : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hnPos : (0 : ℝ) < (histCountF W C n : ℝ) :=
      lt_of_lt_of_le hmPos
        (Nat.cast_le.mpr (histCountF_mono W C (finiteStepHistoriesF_of_fintype W C) hmn))
    have hcountR : (histCountF W C n : ℝ) ≤
        (histCountF W C m : ℝ) * (Fintype.card O : ℝ) ^ d := by
      exact_mod_cast hcount
    have hlogStep :
        Real.logb 2 (histCountF W C n : ℝ) ≤
          Real.logb 2 (histCountF W C m : ℝ) +
            (d : ℝ) * Real.logb 2 (Fintype.card O : ℝ) := by
      calc
        Real.logb 2 (histCountF W C n : ℝ)
            ≤ Real.logb 2 ((histCountF W C m : ℝ) * (Fintype.card O : ℝ) ^ d) :=
              Real.logb_le_logb_of_le one_lt_two hnPos hcountR
        _ = Real.logb 2 (histCountF W C m : ℝ) +
              Real.logb 2 ((Fintype.card O : ℝ) ^ d) :=
              Real.logb_mul hmPos.ne' (pow_pos hOpos d).ne'
        _ = Real.logb 2 (histCountF W C m : ℝ) +
              (d : ℝ) * Real.logb 2 (Fintype.card O : ℝ) := by
              rw [Real.logb_pow]
    have hdR : (d : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
    have hraw : historyOverflowRaw W C n ≤
        historyOverflowRaw W C m + Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) := by
      unfold historyOverflowRaw
      rw [hdR] at hlogStep
      linarith
    unfold historyOverflowBits
    by_cases hneg : historyOverflowRaw W C n ≤ 0
    · rw [max_eq_left hneg]
      have h0 : 0 ≤ max 0 (historyOverflowRaw W C m) := le_max_left 0 _
      linarith
    · push Not at hneg
      rw [max_eq_right hneg.le]
      have hm_le : historyOverflowRaw W C m ≤ max 0 (historyOverflowRaw W C m) := le_max_right 0 _
      linarith

theorem cutTime_sub_le_step_rate [Nonempty M] [Fintype O]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hO : 2 ≤ Fintype.card O) {m n : ℕ} (hmn : m ≤ n) :
    cutTime W C n - cutTime W C m ≤
      Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) :=
  historyOverflowBits_sub_le_step_rate W.toForwardWhole C hO hmn

noncomputable def cutStepClock [Nonempty M] [Fintype O]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hO : 2 ≤ Fintype.card O) :
    Metatime.RegisteredClock where
  work x := cutTime W C ⌊x⌋₊
  work_nonneg x := cutTime_nonneg W C ⌊x⌋₊
  work_mono := (cutTime_mono W C (finiteStepHistories_of_fintype W C)).comp Nat.floor_mono
  ownTime x := (⌊x⌋₊ : ℝ)
  time_mono := Nat.mono_cast.comp Nat.floor_mono
  channel :=
    ⟨Real.logb 2 (Fintype.card O : ℝ),
      Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < Fintype.card O by omega))⟩
  rate_bound _ _ hst := cutTime_sub_le_step_rate W C hO (Nat.floor_mono hst)

/-- **Tier 3 (`ReversibleWhole` only):** every `t`-step iterate `W.T^[t]` of a bijective whole
has the two-sided inverse `W.T.symm^[t]`. This is the ONLY theorem in this module that
genuinely uses `W.T.symm`. -/
theorem whole_has_two_sided_inverse (W : ReversibleWhole Omega) (t : ℕ) :
    Function.LeftInverse (W.T.symm^[t]) (W.T^[t]) ∧
    Function.RightInverse (W.T.symm^[t]) (W.T^[t]) := by
  induction t with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ t ih =>
    refine ⟨fun w => ?_, fun w => ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply', W.T.symm_apply_apply]
      exact ih.1 w
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply', W.T.apply_symm_apply]
      exact ih.2 w

/-- Tier 1 (`ForwardWhole`): once `|M| < histCountF W C t`, neither `recordAtF W C m₀ t` nor
`foldHistory C m₀` on `realizedHistoriesF W C t` admits a left inverse. -/
theorem cut_record_no_leftInverse_after_merge_forward (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M)
    (hFin : FiniteStepHistoriesF W C) {t : ℕ}
    (hMerge : Fintype.card M < histCountF W C t) :
    (¬ ∃ g : M → Omega, Function.LeftInverse g (recordAtF W C m₀ t)) ∧
    (¬ ∃ g : M → realizedHistoriesF W C t,
      Function.LeftInverse g (fun h : realizedHistoriesF W C t => foldHistory C m₀ h.1)) := by
  have hNotInj := foldHistory_not_injOn_of_card_lt_forward W C m₀ (hFin t) hMerge
  refine ⟨?_, ?_⟩
  · apply no_leftInverse_of_not_injective
    intro hRec
    apply hNotInj
    rintro h₁ ⟨w₁, rfl⟩ h₂ ⟨w₂, rfl⟩ heq
    rw [hRec heq]
  · apply no_leftInverse_of_not_injective
    intro hSub
    apply hNotInj
    intro h₁ hh₁ h₂ hh₂ heq
    exact congrArg Subtype.val (hSub (a₁ := ⟨h₁, hh₁⟩) (a₂ := ⟨h₂, hh₂⟩) heq)

theorem cut_record_no_leftInverse_after_merge (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M)
    (hFin : FiniteStepHistories W C) {t : ℕ}
    (hMerge : Fintype.card M < histCount W C t) :
    (¬ ∃ g : M → Omega, Function.LeftInverse g (recordAt W C m₀ t)) ∧
    (¬ ∃ g : M → realizedHistories W C t,
      Function.LeftInverse g (fun h : realizedHistories W C t => foldHistory C m₀ h.1)) :=
  cut_record_no_leftInverse_after_merge_forward W.toForwardWhole C m₀ hFin hMerge

/-- **Theorem 4a (`arrow_at_the_cut_forward` — Tier 1 `ForwardWhole`, update-sensitive clock,
and DERIVED Landauer heat floor):**
Requires ONLY a forward map `W : ForwardWhole Omega` (neither injectivity nor bijectivity),
persistent realized memory merges `PersistentMemoryMerges W C m₀`, and a physical step model
`CutStepThermodynamicModel W C m₀ bath` (zero postulated `cutTime ≤ erasedBits`!):
1. `updateCutTime` starts at `0`, is nonnegative and monotone, and lifts to `updateCutClock`;
2. `updateCutTime` is unbounded and tends to `+∞`;
3. `updateCutTime W C m₀ t ≤ model.erasedBits t` and
   `k_B T ln 2 * updateCutTime W C m₀ t ≤ model.totalHeat t` are **proved theorems** (and
   cumulative heat is unbounded);
4. The one-step update `C.u` has a realized non-injective slice `m ↦ C.u m o` (no left inverse),
   and `jointStepF W C` fails to be injective on `Omega × M`. -/
theorem arrow_at_the_cut_forward [DecidableEq M]
    {bath : Landauer.ThermalBath}
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (hPers : PersistentMemoryMerges W C m₀)
    (model : CutStepThermodynamicModel W C m₀ bath) :
    (updateCutTime W C m₀ 0 = 0 ∧ (∀ t : ℕ, 0 ≤ updateCutTime W C m₀ t) ∧
      Monotone (updateCutTime W C m₀)) ∧
    (∃ clock : Metatime.RegisteredClock,
      (∀ t : ℕ, clock.work (t : ℝ) = updateCutTime W C m₀ t) ∧
      Monotone clock.count ∧
      (∀ N : ℕ, ∃ t : ℕ, N < clock.count (t : ℝ))) ∧
    ((∀ B : ℝ, ∃ t : ℕ, B < updateCutTime W C m₀ t) ∧
      Tendsto (updateCutTime W C m₀) atTop atTop) ∧
    ((∀ t : ℕ, updateCutTime W C m₀ t ≤ model.erasedBits t) ∧
      (∀ t : ℕ, bath.kT * Real.log 2 * updateCutTime W C m₀ t ≤ model.totalHeat t) ∧
      (∀ Q : ℝ, ∃ t : ℕ, Q < model.totalHeat t)) ∧
    ((∃ o : O, ¬ Function.Injective (fun m => C.u m o) ∧
        ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m => C.u m o)) ∧
      ¬ Function.Injective (jointStepF W C)) := by
  have hLandPos : 0 < bath.kT * Real.log 2 :=
    mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hHeatUnb : ∀ Q : ℝ, ∃ t : ℕ, Q < model.totalHeat t := by
    intro Q
    obtain ⟨t, ht⟩ := updateCutTime_unbounded W C m₀ hPers (Q / (bath.kT * Real.log 2))
    refine ⟨t, ?_⟩
    have hmul : Q < bath.kT * Real.log 2 * updateCutTime W C m₀ t := by
      have h1 := (div_lt_iff₀' hLandPos).mp ht
      linarith
    exact hmul.trans_le (model.landauer_heat_ge_updateCutTime t)
  obtain ⟨k, _, o, ho, hNotInjOn⟩ := hPers 0
  have hEx : ∃ m₁ ∈ compatibleMem W C m₀ k o, ∃ m₂ ∈ compatibleMem W C m₀ k o,
      C.u m₁ o = C.u m₂ o ∧ m₁ ≠ m₂ := by
    by_contra hAll
    push Not at hAll
    exact hNotInjOn fun m₁ hm₁ m₂ hm₂ heq => hAll m₁ hm₁ m₂ hm₂ heq
  obtain ⟨m₁, hm₁, m₂, _, heqU, hneM⟩ := hEx
  obtain ⟨w, _, hobs⟩ := (mem_compatibleMem W C m₀ k o m₁).mp hm₁
  have hSliceNotInj : ¬ Function.Injective (fun m => C.u m o) := fun hInj => hneM (hInj heqU)
  have hJointNotInj : ¬ Function.Injective (jointStepF W C) :=
    jointStepF_not_injective_of_mem_merge W C (w := W.T^[k] w) hneM (by simpa [hobs] using heqU)
  refine ⟨⟨updateCutTime_zero W C m₀, updateCutTime_nonneg W C m₀, updateCutTime_mono W C m₀⟩,
    ⟨updateCutClock W C m₀, updateCutClock_work_nat W C m₀,
      (updateCutClock W C m₀).count_mono, updateCutClock_count_unbounded W C m₀ hPers⟩,
    ⟨updateCutTime_unbounded W C m₀ hPers, updateCutTime_tendsto_atTop W C m₀ hPers⟩,
    ⟨model.updateCutTime_le_erasedBits, model.landauer_heat_ge_updateCutTime, hHeatUnb⟩,
    ⟨⟨o, hSliceNotInj, no_leftInverse_of_not_injective hSliceNotInj⟩, hJointNotInj⟩⟩

/-- **Theorem 4b (`arrow_at_the_cut_injective` — two separate results):**
Combines `arrow_at_the_cut_forward` with the arrow half of
`Metatime.non_surjective_injective_whole_arrow_and_export`.
A non-surjective injective whole has no backward step from points outside `Set.range W.T`,
and a persistently merging cut has an unbounded `updateCutTime` with the Landauer bound from
its `CutStepThermodynamicModel`. The export conjunct quantifies over an independently supplied
injective `F`. It is not a property of `jointStepF W C`, which `arrow_at_the_cut_forward`
proves is non-injective under persistent merges. The extension tied to `W.T` and `C.u` is
`cutExportExtension` (`injective_cut_extension_implements_update`). -/
theorem arrow_at_the_cut_injective [DecidableEq M]
    {bath : Landauer.ThermalBath}
    (W : InjectiveWhole Omega) (hArrow : W.HasIntrinsicForwardArrow)
    (C : FiniteCut Omega O M) (m₀ : M)
    (hPers : PersistentMemoryMerges W.toForwardWhole C m₀)
    (model : CutStepThermodynamicModel W.toForwardWhole C m₀ bath) :
    (Tendsto (updateCutTime W.toForwardWhole C m₀) atTop atTop ∧
      (∀ t : ℕ, bath.kT * Real.log 2 * updateCutTime W.toForwardWhole C m₀ t ≤
        model.totalHeat t)) ∧
    (∃ w₀ : Omega, ∀ t : ℕ, 1 ≤ t → ∀ w : Omega, W.T^[t] w ≠ w₀) ∧
    (∀ t : ℕ, Function.Injective (W.T^[t])) ∧
    (∀ (F : Omega × M → Omega × M), Function.Injective F →
      ∀ {w₁ w₂ : Omega} {m₁ m₂ : M},
        m₁ ≠ m₂ → (F (w₁, m₁)).2 = (F (w₂, m₂)).2 →
        (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1) := by
  have hFwd := arrow_at_the_cut_forward W.toForwardWhole C m₀ hPers model
  have hMeta := Metatime.non_surjective_injective_whole_arrow_and_export W hArrow
  refine ⟨⟨hFwd.2.2.1.2, hFwd.2.2.2.1.2.1⟩, ?_, hMeta.2.2.1, fun F hF => (hMeta.2.2.2 M F hF).1⟩
  obtain ⟨w₀, _, hIter⟩ := hMeta.1
  exact ⟨w₀, hIter⟩

/-- **Theorem 4 (`arrow_at_the_cut` — Tier 3 bijective legacy wrapper):**
Retained with its exact original signature for downstream compatibility.
**Honest scope note:** uses legacy `cutTime` (`historyOverflowBits`, which ignores `C.u`) and
the explicit bridge assumption `CutThermodynamicBridge`. Only the 5th conjunct's
`whole_has_two_sided_inverse` requires `W.T.symm`; for the fixed update-sensitive clock with
derived Landauer heat on forward/injective metatime wholes, see `arrow_at_the_cut_forward` and
`arrow_at_the_cut_injective`. -/
theorem arrow_at_the_cut {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    [Nonempty M] (m₀ : M) (hRich : RichHistory W C)
    (bridge : CutThermodynamicBridge W C Cell bath) :
    (cutTime W C 0 = 0 ∧ (∀ t : ℕ, 0 ≤ cutTime W C t) ∧ Monotone (cutTime W C)) ∧
    (∃ clock : Metatime.RegisteredClock,
      (∀ t : ℕ, clock.work (t : ℝ) = cutTime W C t) ∧
      Monotone clock.count ∧
      (∀ N : ℕ, ∃ t : ℕ, N < clock.count (t : ℝ))) ∧
    ((∀ B : ℝ, ∃ t : ℕ, B < cutTime W C t) ∧ Tendsto (cutTime W C) atTop atTop) ∧
    ((∀ t : ℕ, bath.kT * Real.log 2 * cutTime W C t ≤ (bridge.run t).totalHeat) ∧
      (∀ Q : ℝ, ∃ t : ℕ, Q < (bridge.run t).totalHeat)) ∧
    ((∀ t : ℕ,
        Function.LeftInverse (W.T.symm^[t]) (W.T^[t]) ∧
        Function.RightInverse (W.T.symm^[t]) (W.T^[t])) ∧
      (¬ ∃ g : M → M × O, Function.LeftInverse g (Function.uncurry C.u)) ∧
      (∃ t₀ : ℕ, ∀ t ≥ t₀,
        (¬ ∃ g : M → Omega, Function.LeftInverse g (recordAt W C m₀ t)) ∧
        (¬ ∃ g : M → realizedHistories W C t,
          Function.LeftInverse g (fun h : realizedHistories W C t => foldHistory C m₀ h.1)))) := by
  have hLandPos : 0 < bath.kT * Real.log 2 :=
    mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  have hHeat : ∀ t : ℕ, bath.kT * Real.log 2 * cutTime W C t ≤ (bridge.run t).totalHeat :=
    fun t => (landauer_per_merge W C bridge t).2.1
  have hHeatUnb : ∀ Q : ℝ, ∃ t : ℕ, Q < (bridge.run t).totalHeat := by
    intro Q
    obtain ⟨t, ht⟩ := cutTime_unbounded W C hRich (Q / (bath.kT * Real.log 2))
    refine ⟨t, ?_⟩
    have hmul : Q < bath.kT * Real.log 2 * cutTime W C t := by
      have h1 := (div_lt_iff₀' hLandPos).mp ht
      linarith
    exact hmul.trans_le (hHeat t)
  obtain ⟨t₀, ht₀⟩ := hRich.2 (Fintype.card M)
  have hForced := forced_erasure W C m₀ hRich
  refine ⟨⟨cutTime_zero W C, cutTime_nonneg W C, cutTime_mono W C hRich.1⟩,
    ⟨cutClock W C hRich.1, cutClock_work_nat W C hRich.1,
      (cutClock W C hRich.1).count_mono, cutClock_count_unbounded W C hRich⟩,
    ⟨cutTime_unbounded W C hRich, cutTime_tendsto_atTop W C hRich⟩,
    ⟨hHeat, hHeatUnb⟩,
    ⟨whole_has_two_sided_inverse W, hForced.2.2.2.1,
      ⟨t₀, fun t ht => cut_record_no_leftInverse_after_merge W C m₀ hRich.1
        (lt_of_lt_of_le ht₀ (histCount_mono W C hRich.1 ht))⟩⟩⟩

end ArrowAtTheCut

/-! ### Section 6: Compatibility Slice Diagnostics and Shift Witnesses -/

section MetatimeAndSliceDiagnostics

/-- Intrinsic forward arrow on an `InjectiveWhole`: forward evolution is injective yet not
surjective (strictly growing / non-recurrent state progression upstream of any cut). -/
def HasIntrinsicArrow {Omega : Type*} (W : InjectiveWhole Omega) : Prop :=
  ¬ Function.Surjective W.T

/-- Distinction export requires ONLY injectivity of the joint map `F : Omega × M → Omega × M`,
not surjectivity or two-sided `Equiv`: even on an injective metatime whole with an intrinsic arrow,
any distinction merged in `M` must be exported into `Omega`. -/
theorem erased_goes_to_whole_of_injective {Omega M : Type*}
    {F : Omega × M → Omega × M} (hInj : Function.Injective F)
    {w₁ w₂ : Omega} {m₁ m₂ : M}
    (hm : m₁ ≠ m₂)
    (hMerge : (F (w₁, m₁)).2 = (F (w₂, m₂)).2) :
    (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1 := by
  intro hWhole
  exact hm (congrArg Prod.snd (hInj (Prod.ext hWhole hMerge)))

/-- Concrete injective non-surjective metatime whole on `ℕ → Bool` (one-sided right shift
prepends `false`, injective yet missing every stream starting with `true`). -/
def metatimeShiftWhole : InjectiveWhole (ℕ → Bool) where
  T f n := if n = 0 then false else f (n - 1)
  injective := by
    intro f g hEq
    ext n
    have h := congrFun hEq (n + 1)
    simpa using h

/-- `metatimeShiftWhole` has a genuine intrinsic forward arrow (`¬ Function.Surjective`). -/
theorem metatimeShiftWhole_hasIntrinsicArrow : HasIntrinsicArrow metatimeShiftWhole := by
  intro hSurj
  obtain ⟨f, hf⟩ := hSurj (fun _ => true)
  have h0 := congrFun hf 0
  simp [metatimeShiftWhole] at h0

/-- Observation history realized along a forward-only (possibly dissipative or non-surjective)
whole `W : ForwardWhole Omega`. -/
def forwardHistory {Omega O M : Type*} [Fintype M]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) (w : Omega) : Fin t → O :=
  fun i => C.obs (W.T^[i.val] w)

/-- **Pigeonhole erasure does not require `W.T.symm` or even `W.T.injective`:**
for any `ForwardWhole Omega`, as soon as the realized `t`-step observation histories strictly
exceed `|M|`, `foldHistory C m₀` fails to be injective on `Set.range (forwardHistory W C t)`. -/
theorem forced_erasure_of_forwardWhole {Omega O M : Type*} [Fintype M]
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) {t : ℕ}
    (hFin : (Set.range (forwardHistory W C t)).Finite)
    (hCard : Fintype.card M < (Set.range (forwardHistory W C t)).ncard) :
    ¬ Set.InjOn (foldHistory C m₀) (Set.range (forwardHistory W C t)) := by
  classical
  intro hInj
  let S := hFin.toFinset
  have hScard : S.card = (Set.range (forwardHistory W C t)).ncard := by
    simpa [S] using (Set.ncard_eq_toFinset_card _ hFin).symm
  have hInjS : Set.InjOn (foldHistory C m₀) (S : Set (Fin t → O)) := by
    simpa [S] using hInj
  have hle : S.card ≤ Fintype.card M := by
    rw [← Finset.card_image_of_injOn hInjS]
    exact Finset.card_le_univ _
  omega

/-- A finite cut is *slice-injective* if every fixed-observation update `m ↦ C.u m o` is
injective on `M` (hence bijective on finite `M`, erasing zero bits of prior memory state). -/
def IsSliceInjective {Omega O M : Type*} [Fintype M] (C : FiniteCut Omega O M) : Prop :=
  ∀ o : O, Function.Injective (fun m : M => C.u m o)

/-- One-step memory erasure (in bits) at fixed observation `o`: `log₂ |M| - log₂ |range (C.u · o)|`.
Zero whenever `C.u · o` is injective on finite `M`; equals `log₂ |M|` for a clean overwrite. -/
noncomputable def stepMemoryErasureBits {Omega O M : Type*} [Fintype M]
    (C : FiniteCut Omega O M) (o : O) : ℝ :=
  Real.logb 2 (Fintype.card M : ℝ) -
    Real.logb 2 ((Set.range (fun m : M => C.u m o)).ncard : ℝ)

/-- Every slice-injective cut has zero one-step memory erasure at every observation `o`. -/
theorem stepMemoryErasureBits_eq_zero_of_sliceInjective {Omega O M : Type*} [Fintype M]
    (C : FiniteCut Omega O M) (hSlice : IsSliceInjective C) (o : O) :
    stepMemoryErasureBits C o = 0 := by
  have hSurj : Function.Surjective (fun m : M => C.u m o) :=
    (Finite.injective_iff_surjective).mp (hSlice o)
  have hRange : Set.range (fun m : M => C.u m o) = Set.univ := hSurj.range_eq
  unfold stepMemoryErasureBits
  rw [hRange, Set.ncard_univ, Nat.card_eq_fintype_card, sub_self]

/-- Any slice-injective cut on a `ReversibleWhole` induces a globally **bijective**
`jointStep W C : Omega × M → Omega × M` (zero physical erasure at the joint level). -/
theorem jointStep_bijective_of_sliceInjective {Omega O M : Type*} [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (hSlice : IsSliceInjective C) :
    Function.Bijective (jointStep W C) := by
  have hSliceBij : ∀ o : O, Function.Bijective (fun m : M => C.u m o) :=
    fun o => (Finite.injective_iff_bijective).mp (hSlice o)
  constructor
  · rintro ⟨w₁, m₁⟩ ⟨w₂, m₂⟩ heq
    have hw : W.T w₁ = W.T w₂ := congrArg Prod.fst heq
    have hwEq : w₁ = w₂ := W.T.injective hw
    subst hwEq
    have hm : C.u m₁ (C.obs w₁) = C.u m₂ (C.obs w₁) := congrArg Prod.snd heq
    exact Prod.ext rfl ((hSlice _) hm)
  · rintro ⟨w', m'⟩
    let w := W.T.symm w'
    obtain ⟨m, hm⟩ := (hSliceBij (C.obs w)).2 m'
    refine ⟨(w, m), ?_⟩
    simp [jointStep, w, hm]

/-- Clean overwrite (`∀ m₁ m₂, C.u m₁ o = C.u m₂ o`) erases all `log₂ |M|` memory bits at `o`. -/
theorem clean_overwrite_stepMemoryErasureBits {Omega O M : Type*} [Fintype M] [Nonempty M]
    (C : FiniteCut Omega O M) {o : O} (hConst : ∀ m₁ m₂ : M, C.u m₁ o = C.u m₂ o) :
    stepMemoryErasureBits C o = Real.logb 2 (Fintype.card M : ℝ) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have hRange : Set.range (fun m : M => C.u m o) = {C.u m₀ o} := by
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      simp [hConst m m₀]
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨m₀, hy.symm⟩
  unfold stepMemoryErasureBits
  rw [hRange, Set.ncard_singleton]
  simp

private def bilateralBoolShiftWhole : ReversibleWhole (ℤ → Bool) where
  T :=
    { toFun := fun f n => f (n + 1)
      invFun := fun f n => f (n - 1)
      left_inv := fun f => by ext n; simp
      right_inv := fun f => by ext n; simp }

private theorem bilateralBoolShift_histCount (u : Bool → Bool → Bool) (t : ℕ) :
    histCount bilateralBoolShiftWhole (⟨fun f => f 0, u⟩ : FiniteCut (ℤ → Bool) Bool Bool) t =
      2 ^ t := by
  let W := bilateralBoolShiftWhole
  let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, u⟩
  have hshift_iter : ∀ (k : ℕ) (f : ℤ → Bool) (n : ℤ), (W.T^[k] f) n = f (n + k) := by
    intro k
    induction k with
    | zero => intro f n; simp
    | succ k ih =>
      intro f n
      rw [Function.iterate_succ_apply',
        show W.T (W.T^[k] f) n = (W.T^[k] f) (n + 1) from rfl, ih]
      congr 1
      push_cast
      ring
  have hsurj : realizedHistories W C t = Set.univ := by
    ext h
    simp only [Set.mem_univ, iff_true, realizedHistories, Set.mem_range]
    refine ⟨fun n => if hn : 0 ≤ n ∧ n < (t : ℤ) then h ⟨n.toNat, by omega⟩ else false, ?_⟩
    ext i
    simp only [history, C, hshift_iter, zero_add]
    have hi1 : (0 : ℤ) ≤ (i.val : ℤ) := Nat.cast_nonneg _
    have hi2 : (i.val : ℤ) < (t : ℤ) := Nat.cast_lt.mpr i.isLt
    simp [hi1, hi2]
  unfold histCount
  rw [hsurj]
  simp

/-- **Bug witness (`cutTime` ignores `C.u` — passive cut):**
A completely passive cut (`C.u m o := m`, ignoring all observations) has `IsSliceInjective C`,
globally bijective `jointStep`, and `stepMemoryErasureBits C o = 0`, yet achieves the exact
same unbounded `cutTime = t - 1 → +∞` as an erasing cut. -/
theorem passive_cut_unbounded_cutTime_zero_memory_erasure :
    let W := bilateralBoolShiftWhole
    let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m _ => m⟩
    IsSliceInjective C ∧
    Function.Bijective (jointStep W C) ∧
    (∀ o : Bool, stepMemoryErasureBits C o = 0) ∧
    (∀ t : ℕ, 1 ≤ t → cutTime W C t = (t : ℝ) - 1) ∧
    Tendsto (cutTime W C) atTop atTop := by
  intro W C
  have hSlice : IsSliceInjective C := fun _ _ _ h => h
  have hBij := jointStep_bijective_of_sliceInjective W C hSlice
  have hZero := fun o => stepMemoryErasureBits_eq_zero_of_sliceInjective C hSlice o
  have hct : ∀ t : ℕ, 1 ≤ t → cutTime W C t = (t : ℝ) - 1 := by
    intro t ht
    unfold cutTime mergedBitsLower
    rw [bilateralBoolShift_histCount (fun m _ => m) t, Fintype.card_bool]
    have hlog2 : Real.logb 2 ((2 ^ t : ℕ) : ℝ) = (t : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hlogM : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    rw [hlog2, hlogM]
    have hnonneg : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    exact max_eq_right hnonneg
  refine ⟨hSlice, hBij, hZero, hct, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max 1 (B + 2)), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ max 1 (B + 2) := le_max_left _ _
    have hceil : (1 : ℝ) ≤ (Nat.ceil (max 1 (B + 2)) : ℝ) := this.trans (Nat.le_ceil _)
    have htR : (Nat.ceil (max 1 (B + 2)) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact_mod_cast (show (1 : ℝ) ≤ (t : ℝ) from hceil.trans htR)
  rw [hct t ht1]
  have hB : B + 2 ≤ max 1 (B + 2) := le_max_right _ _
  have hceilB : B + 2 ≤ (Nat.ceil (max 1 (B + 2)) : ℝ) := hB.trans (Nat.le_ceil _)
  have htR : (Nat.ceil (max 1 (B + 2)) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

/-- **Bug witness (`cutTime` ignores `C.u` — reversible CNOT parity cut):**
The XOR parity cut (`C.u m o := xor m o`) likewise has `IsSliceInjective C`, globally bijective
`jointStep`, and `stepMemoryErasureBits C o = 0`, yet `cutTime W C t = t - 1 → +∞`. -/
theorem xor_cut_unbounded_cutTime_zero_memory_erasure :
    let W := bilateralBoolShiftWhole
    let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m o => xor m o⟩
    IsSliceInjective C ∧
    Function.Bijective (jointStep W C) ∧
    (∀ o : Bool, stepMemoryErasureBits C o = 0) ∧
    (∀ t : ℕ, 1 ≤ t → cutTime W C t = (t : ℝ) - 1) ∧
    Tendsto (cutTime W C) atTop atTop := by
  intro W C
  have hSlice : IsSliceInjective C := by
    intro o m₁ m₂ h
    cases o <;> cases m₁ <;> cases m₂ <;> simp_all [C]
  have hBij := jointStep_bijective_of_sliceInjective W C hSlice
  have hZero := fun o => stepMemoryErasureBits_eq_zero_of_sliceInjective C hSlice o
  have hct : ∀ t : ℕ, 1 ≤ t → cutTime W C t = (t : ℝ) - 1 := by
    intro t ht
    unfold cutTime mergedBitsLower
    rw [bilateralBoolShift_histCount (fun m o => xor m o) t, Fintype.card_bool]
    have hlog2 : Real.logb 2 ((2 ^ t : ℕ) : ℝ) = (t : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    have hlogM : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    rw [hlog2, hlogM]
    have hnonneg : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    exact max_eq_right hnonneg
  refine ⟨hSlice, hBij, hZero, hct, ?_⟩
  rw [Filter.tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (max 1 (B + 2)), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ max 1 (B + 2) := le_max_left _ _
    have hceil : (1 : ℝ) ≤ (Nat.ceil (max 1 (B + 2)) : ℝ) := this.trans (Nat.le_ceil _)
    have htR : (Nat.ceil (max 1 (B + 2)) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact_mod_cast (show (1 : ℝ) ≤ (t : ℝ) from hceil.trans htR)
  rw [hct t ht1]
  have hB : B + 2 ≤ max 1 (B + 2) := le_max_right _ _
  have hceilB : B + 2 ≤ (Nat.ceil (max 1 (B + 2)) : ℝ) := hB.trans (Nat.le_ceil _)
  have htR : (Nat.ceil (max 1 (B + 2)) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

end MetatimeAndSliceDiagnostics

end Unification.TimeFromReversibleWhole

-- Audit coverage for every theorem in Unification.TimeFromReversibleWhole
#print axioms Unification.TimeFromReversibleWhole.prefixHistory_historyF
#print axioms Unification.TimeFromReversibleWhole.prefixHistory_history
#print axioms Unification.TimeFromReversibleWhole.jointStepF_iterate_eq
#print axioms Unification.TimeFromReversibleWhole.jointStep_iterate_eq
#print axioms Unification.TimeFromReversibleWhole.finiteStepHistoriesF_of_fintype
#print axioms Unification.TimeFromReversibleWhole.finiteStepHistories_of_fintype
#print axioms Unification.TimeFromReversibleWhole.finiteStepHistoriesF_of_finite_range
#print axioms Unification.TimeFromReversibleWhole.finiteStepHistories_of_finite_range
#print axioms Unification.TimeFromReversibleWhole.restrictHistory_image_realizedHistoriesF
#print axioms Unification.TimeFromReversibleWhole.restrictHistory_image_realizedHistories
#print axioms Unification.TimeFromReversibleWhole.prefixHistory_image_realizedHistoriesF
#print axioms Unification.TimeFromReversibleWhole.prefixHistory_image_realizedHistories
#print axioms Unification.TimeFromReversibleWhole.histCountF_mono
#print axioms Unification.TimeFromReversibleWhole.histCount_mono
#print axioms Unification.TimeFromReversibleWhole.histCountF_zero_le_one
#print axioms Unification.TimeFromReversibleWhole.histCount_zero_le_one
#print axioms Unification.TimeFromReversibleWhole.stepMergedBitsAt_nonneg
#print axioms Unification.TimeFromReversibleWhole.stepMergedBitsAt_le_logb_card
#print axioms Unification.TimeFromReversibleWhole.stepMergedBitsAt_eq_zero_iff_injOn
#print axioms Unification.TimeFromReversibleWhole.stepMergedBitsAt_eq_zero_of_slice_injective
#print axioms Unification.TimeFromReversibleWhole.stepMergedBitsAt_ge_minMergeBit_of_not_injOn
#print axioms Unification.TimeFromReversibleWhole.stepMergedBits_image_finite
#print axioms Unification.TimeFromReversibleWhole.stepMergedBits_nonneg
#print axioms Unification.TimeFromReversibleWhole.stepMergedBits_le_logb_card
#print axioms Unification.TimeFromReversibleWhole.exists_realizedObs_eq_stepMergedBits
#print axioms Unification.TimeFromReversibleWhole.stepMergedBits_eq_zero_iff
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_zero
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_nonneg
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_succ
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_mono
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_sub_le_step_rate
#print axioms Unification.TimeFromReversibleWhole.sliceInjective_updateCutTime_eq_zero
#print axioms Unification.TimeFromReversibleWhole.passiveCut_updateCutTime_eq_zero
#print axioms Unification.TimeFromReversibleWhole.xorCut_updateCutTime_eq_zero
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_unbounded
#print axioms Unification.TimeFromReversibleWhole.updateCutTime_tendsto_atTop
#print axioms Unification.TimeFromReversibleWhole.updateCutClock_work_nat
#print axioms Unification.TimeFromReversibleWhole.updateCutClock_count_unbounded
#print axioms Unification.TimeFromReversibleWhole.exists_merged_fiber_ge
#print axioms Unification.TimeFromReversibleWhole.exists_merged_fiber_logb_ge
#print axioms Unification.TimeFromReversibleWhole.foldHistory_not_injOn_of_card_lt_forward
#print axioms Unification.TimeFromReversibleWhole.foldHistory_not_injOn_of_card_lt
#print axioms Unification.TimeFromReversibleWhole.foldHistory_injective_of_uncurry_injective
#print axioms Unification.TimeFromReversibleWhole.exists_realized_step_merge_of_not_injOn_forward
#print axioms Unification.TimeFromReversibleWhole.exists_realized_step_merge_of_not_injOn
#print axioms Unification.TimeFromReversibleWhole.no_leftInverse_of_not_injective
#print axioms Unification.TimeFromReversibleWhole.forced_erasure_forward
#print axioms Unification.TimeFromReversibleWhole.forced_erasure
#print axioms Unification.TimeFromReversibleWhole.slice_injective_rich_witness
#print axioms Unification.TimeFromReversibleWhole.overwriteCut_updateCutTime_eq
#print axioms Unification.TimeFromReversibleWhole.xorCut_vs_historyOverflow_separation
#print axioms Unification.TimeFromReversibleWhole.growingHistory_overwrite_vs_passive_and_xor
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole_inj
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole
#print axioms Unification.TimeFromReversibleWhole.erased_pair_goes_to_whole_inj
#print axioms Unification.TimeFromReversibleWhole.erased_pair_goes_to_whole
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole_same_state
#print axioms Unification.TimeFromReversibleWhole.erased_fiber_injects_into_whole_inj
#print axioms Unification.TimeFromReversibleWhole.erased_fiber_injects_into_whole
#print axioms Unification.TimeFromReversibleWhole.jointStepF_not_injective_of_mem_merge
#print axioms Unification.TimeFromReversibleWhole.jointStep_not_injective_of_mem_merge
#print axioms Unification.TimeFromReversibleWhole.jointStepF_injective_of_slice_injective
#print axioms Unification.TimeFromReversibleWhole.erased_history_distinguished_in_whole_inj
#print axioms Unification.TimeFromReversibleWhole.erased_history_distinguished_in_whole
#print axioms Unification.TimeFromReversibleWhole.shannonEntropy_le_log_support
#print axioms Unification.TimeFromReversibleWhole.probDist_eq_pointMass_of_support_singleton
#print axioms Unification.TimeFromReversibleWhole.CutStepThermodynamicModel.stepMergedBits_le_stepErasedBits
#print axioms Unification.TimeFromReversibleWhole.CutStepThermodynamicModel.updateCutTime_le_erasedBits
#print axioms Unification.TimeFromReversibleWhole.CutStepThermodynamicModel.landauer_heat_ge_updateCutTime
#print axioms Unification.TimeFromReversibleWhole.landauer_of_merged_bits
#print axioms Unification.TimeFromReversibleWhole.landauer_per_merge_update
#print axioms Unification.TimeFromReversibleWhole.landauer_per_merge
#print axioms Unification.TimeFromReversibleWhole.landauer_per_merge_process
#print axioms Unification.TimeFromReversibleWhole.cutTime_nonneg
#print axioms Unification.TimeFromReversibleWhole.cutTime_zero
#print axioms Unification.TimeFromReversibleWhole.cutTime_mono
#print axioms Unification.TimeFromReversibleWhole.cutTime_unbounded
#print axioms Unification.TimeFromReversibleWhole.cutTime_tendsto_atTop
#print axioms Unification.TimeFromReversibleWhole.cutClock_work_nat
#print axioms Unification.TimeFromReversibleWhole.cutClock_count_unbounded
#print axioms Unification.TimeFromReversibleWhole.histCountF_succ_le_mul_card
#print axioms Unification.TimeFromReversibleWhole.histCount_succ_le_mul_card
#print axioms Unification.TimeFromReversibleWhole.histCountF_add_le_mul_pow
#print axioms Unification.TimeFromReversibleWhole.histCount_add_le_mul_pow
#print axioms Unification.TimeFromReversibleWhole.historyOverflowBits_sub_le_step_rate
#print axioms Unification.TimeFromReversibleWhole.cutTime_sub_le_step_rate
#print axioms Unification.TimeFromReversibleWhole.whole_has_two_sided_inverse
#print axioms Unification.TimeFromReversibleWhole.cut_record_no_leftInverse_after_merge_forward
#print axioms Unification.TimeFromReversibleWhole.cut_record_no_leftInverse_after_merge
#print axioms Unification.TimeFromReversibleWhole.arrow_at_the_cut_forward
#print axioms Unification.TimeFromReversibleWhole.cutExportExtension_injective
#print axioms Unification.TimeFromReversibleWhole.cutExportExtension_misses_unreachable
#print axioms Unification.TimeFromReversibleWhole.cutExportExtension_distinguishes_merge
#print axioms Unification.TimeFromReversibleWhole.injective_cut_extension_implements_update
#print axioms Unification.TimeFromReversibleWhole.arrow_at_the_cut_injective
#print axioms Unification.TimeFromReversibleWhole.arrow_at_the_cut
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole_of_injective
#print axioms Unification.TimeFromReversibleWhole.metatimeShiftWhole_hasIntrinsicArrow
#print axioms Unification.TimeFromReversibleWhole.forced_erasure_of_forwardWhole
#print axioms Unification.TimeFromReversibleWhole.stepMemoryErasureBits_eq_zero_of_sliceInjective
#print axioms Unification.TimeFromReversibleWhole.jointStep_bijective_of_sliceInjective
#print axioms Unification.TimeFromReversibleWhole.clean_overwrite_stepMemoryErasureBits
#print axioms Unification.TimeFromReversibleWhole.passive_cut_unbounded_cutTime_zero_memory_erasure
#print axioms Unification.TimeFromReversibleWhole.xor_cut_unbounded_cutTime_zero_memory_erasure
