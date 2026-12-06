import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Metatime
import Unification.RecordPrice

/-!
# Time, History Compression, and Metatime from a Whole and Finite Cut

A whole is an arbitrary state type `Omega` (with no finiteness or countability assumed).
Originally written for a bijection `T : Omega ≃ Omega` (`ReversibleWhole`), **virtually every
combinatorial, clock, and Landauer result in this file uses only the forward map
`T : Omega → Omega` (`ForwardWhole`)**, and global distinction export (`erased_goes_to_whole`)
requires only `Function.Injective` (`InjectiveWhole`, allowing a non-surjective metatime whole
with an intrinsic forward arrow `HasIntrinsicArrow`). Only `whole_has_two_sided_inverse` uses
`T.symm`.

**Scope note (Metatime & `cutTime` vs. `C.u`):**
- **Metatime compatibility:** `Unification.Metatime` models change and an
  arrow upstream of measurement. Section 6 below explicitly formalizes `ForwardWhole` and
  `InjectiveWhole` (with witness `metatimeShiftWhole` having `¬ Function.Surjective`, i.e., an
  intrinsic forward arrow upstream of the cut) and verifies that both `forced_erasure` and
  `erased_goes_to_whole` hold verbatim without requiring `T.symm`.
- **`cutTime` ignores `C.u`:** `cutTime W C t := max 0 (log₂(#histories_t) - log₂ |M|)`
  depends only on `C.obs` and `|M|`, not on the update rule `C.u`. Consequently, both a passive
  cut (`u m o = m`) and a reversible CNOT parity cut (`u m o = xor m o`) obtain unbounded
  `cutTime` while having bijective `jointStep`, `IsSliceInjective C`, and zero one-step memory
  erasure (`stepMemoryErasureBits C o = 0`). `CutThermodynamicBridge` is therefore an explicit
  physical bridge hypothesis that does not hold for arbitrary `FiniteCut` unless `C.u` actually
  merges memory states (e.g., clean overwrite).

A **finite cut** consists of a finite memory `M` (`[Fintype M]`), an observation map
`obs : Omega → O`, and an update `u : M → O → M` advancing the cut's running record by the joint
step `(w, m) ↦ (T w, u m (obs w))`.

## Main results

1. **`forced_erasure` (Pigeonhole & history-compression irreversibility):**
   Whenever the number of distinct length-`t` observation histories realized by the whole is
   unbounded in `t` (`RichHistory`), the cut's record map from realized histories into `M` is
   eventually non-injective. Quantitatively, at every step `t` with nonempty realized histories,
   some memory state merges a fiber of at least `log₂(#histories_t) - log₂ |M|` bits of realized
   histories (`exists_merged_fiber_logb_ge`). Moreover, the one-step update
   `Function.uncurry C.u : M × O → M` is non-injective (has no left inverse), witnessed by a
   realized step of the whole, with the sharp dichotomy: either a fixed-observation slice
   `m ↦ u m o` is non-injective, or `u` merges distinct observations across `M × O → M`.
   `slice_injective_rich_witness` exhibits a shift with a 1-bit parity cut where every fixed-`o`
   slice `m ↦ xor m o` is injective, showing this scope boundary is exact.
2. **`erased_goes_to_whole` (Global injectivity exports erased distinctions):**
   If a joint map `F : Omega × M → Omega × M` is injective (`erased_goes_to_whole_of_injective`,
   strictly weaker than `Equiv`) while its `M`-component merges two distinct memory states
   `m₁ ≠ m₂`, then its `Omega`-component distinguishes their images.
3. **`landauer_per_merge` (Thermodynamic price per merged bit):**
   Bridging `cutTime W C t` to `RecordPrice.FiniteRegistrarRun.erasedBits` via the explicit
   hypothesis structure `CutThermodynamicBridge` yields `k_B T ln 2 * cutTime W C t ≤ resetHeat`
   and `k_B T ln 2 * cutTime W C t ≤ totalHeat`.
4. **`arrow_at_the_cut` (Emergent monotone clock & asymmetry):**
   `cutTime W C t` is nonnegative, monotone, unbounded under `RichHistory`, lifts to
   `Metatime.RegisteredClock`, and coexists with two-sided invertibility when `W` happens to be a
   `ReversibleWhole`.
5. **Section 6 (Metatime / Forward-Only Whole & `cutTime` vs. `C.u` Diagnostics):**
   Formalizes `ForwardWhole`, `InjectiveWhole`, `HasIntrinsicArrow`, `metatimeShiftWhole`,
   `forced_erasure_of_forwardWhole`, `IsSliceInjective`, `stepMemoryErasureBits`, and the explicit
   `passive_cut_unbounded_cutTime_zero_memory_erasure` /
   `xor_cut_unbounded_cutTime_zero_memory_erasure` counterexamples showing `cutTime` measures
   history compression rather than local memory erasure unless `C.u` compresses `M`.
-/

namespace Unification.TimeFromReversibleWhole

open Finset Filter
open scoped BigOperators Topology

/-! ### Section 1: Reversible Whole, Finite Cut, and Realized Histories -/

/-- A reversible whole: an arbitrary state type `Omega` (no finiteness or countability
assumed) together with a bijection `T : Omega ≃ Omega`. Nothing in the whole is ever erased. -/
structure ReversibleWhole (Omega : Type*) where
  /-- Reversible one-step evolution on the whole. -/
  T : Omega ≃ Omega

/-- A finite cut of a whole: a finite memory `M`, an observation map `obs : Omega → O`,
and a record update `u : M → O → M`. -/
structure FiniteCut (Omega O M : Type*) [Fintype M] where
  /-- Observation extracted by the cut from a state of the whole. -/
  obs : Omega → O
  /-- Record update folding a new observation into the cut's finite memory. -/
  u : M → O → M

section Setting

variable {Omega O M : Type*} [Fintype M]

/-- Joint one-step evolution `(w, m) ↦ (T w, u m (obs w))` on `Omega × M`. -/
def jointStep (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    Omega × M → Omega × M :=
  fun p => (W.T p.1, C.u p.2 (C.obs p.1))

/-- Length-`t` observation history realized by the whole starting from `w : Omega`:
at index `i : Fin t`, the cut observes `C.obs (W.T^[i] w)`. -/
def history (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) (w : Omega) :
    Fin t → O :=
  fun i => C.obs (W.T^[i.val] w)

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

/-- Cut memory state at step `t` along the trajectory of the whole starting from `(w, m₀)`. -/
def recordAt (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (t : ℕ) (w : Omega) :
    M :=
  foldHistory C m₀ (history W C t w)

/-- Dropping the last observation of `history W C (t + 1) w` recovers `history W C t w`. -/
theorem prefixHistory_history (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) :
    prefixHistory (history W C (t + 1) w) = history W C t w :=
  rfl

/-- Iterating `jointStep` for `t` steps advances the whole by `W.T^[t]` and folds the
length-`t` observation history into the cut's memory. -/
theorem jointStep_iterate_eq (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) (w : Omega) (m₀ : M) :
    (jointStep W C)^[t] (w, m₀) = (W.T^[t] w, recordAt W C m₀ t w) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [jointStep, recordAt, foldHistory, prefixHistory_history, history,
      Function.iterate_succ_apply', Fin.val_last]

/-- The set of length-`t` observation histories realized by the whole under the cut. -/
def realizedHistories (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    Set (Fin t → O) :=
  Set.range (history W C t)

/-- At each finite horizon `t`, only finitely many length-`t` observation histories are realized.
This holds automatically whenever `O` is finite (`finiteStepHistories_of_fintype`) or whenever
`obs` has finite range (`finiteStepHistories_of_finite_range`), with no finiteness or
countability assumption on `Omega`. -/
def FiniteStepHistories (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) : Prop :=
  ∀ t : ℕ, (realizedHistories W C t).Finite

/-- Any finite observation alphabet `O` yields finite realized history sets at every step `t`,
regardless of the cardinality of `Omega`. -/
theorem finiteStepHistories_of_fintype [Fintype O]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    FiniteStepHistories W C :=
  fun _ => Set.toFinite _

/-- Any observation map `obs` with finite range yields finite realized history sets at every
step `t`, regardless of the cardinality of `Omega` or `O`. -/
theorem finiteStepHistories_of_finite_range
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hRange : (Set.range C.obs).Finite) :
    FiniteStepHistories W C := by
  intro t
  have hpi : {f : Fin t → O | ∀ i, f i ∈ Set.range C.obs}.Finite :=
    Set.Finite.pi' fun _ => hRange
  refine hpi.subset ?_
  rintro h ⟨w, rfl⟩ i
  exact ⟨W.T^[i.val] w, rfl⟩

/-- Number of distinct length-`t` observation histories realized by the whole. -/
noncomputable def histCount (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℕ :=
  (realizedHistories W C t).ncard

/-- Richness hypothesis: at every step `t` the realized history set is finite, and its
cardinality grows without bound as `t` increases. -/
def RichHistory (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) : Prop :=
  FiniteStepHistories W C ∧ ∀ N : ℕ, ∃ t : ℕ, N < histCount W C t

/-- Restricting length-`t` realized histories to length `s ≤ t` maps `realizedHistories t`
surjectively onto `realizedHistories s`. -/
theorem restrictHistory_image_realizedHistories (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) {s t : ℕ} (hst : s ≤ t) :
    restrictHistory hst '' realizedHistories W C t = realizedHistories W C s := by
  ext h
  constructor
  · rintro ⟨h', ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨history W C t w, ⟨w, rfl⟩, rfl⟩

/-- Dropping the final observation maps `realizedHistories (t + 1)` onto `realizedHistories t`. -/
theorem prefixHistory_image_realizedHistories (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    prefixHistory '' realizedHistories W C (t + 1) = realizedHistories W C t := by
  ext h
  constructor
  · rintro ⟨h', ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨history W C (t + 1) w, ⟨w, rfl⟩, rfl⟩

/-- Realized history count is monotone nondecreasing in the horizon `t`. -/
theorem histCount_mono (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C) :
    Monotone (histCount W C) := by
  intro s t hst
  unfold histCount
  rw [← restrictHistory_image_realizedHistories W C hst]
  exact Set.ncard_image_le (hFin t)

/-- At `t = 0`, there is at most one length-`0` history (the empty tuple). -/
theorem histCount_zero_le_one (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    histCount W C 0 ≤ 1 := by
  unfold histCount
  calc
    (realizedHistories W C 0).ncard ≤ (Set.univ : Set (Fin 0 → O)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 1 := by simp

end Setting

/-! ### Section 2: Forced Erasure at a Finite Cut (Pigeonhole & Logical Irreversibility) -/

section ForcedErasure

variable {Omega O M : Type*} [Fintype M]

/-- Raw pigeonhole lower bound `log₂(#histories_t) - log₂ |M|` on bits merged by step `t`. -/
noncomputable def mergedBitsLower (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (t : ℕ) : ℝ :=
  Real.logb 2 (histCount W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ)

/-- **Cut time:** cumulative merged bits up to step `t`, floored at `0`.
Before realized histories exceed `|M|`, no merge is forced and `cutTime = 0`; once
`#histories_t > |M|`, `cutTime t = log₂(#histories_t) - log₂ |M| > 0`. -/
noncomputable def cutTime (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) : ℝ :=
  max 0 (mergedBitsLower W C t)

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

/-- Pigeonhole non-injectivity: as soon as `|M| < histCount W C t`, the cut's record map
`foldHistory C m₀` is not injective on `realizedHistories W C t`. -/
theorem foldHistory_not_injOn_of_card_lt (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) {t : ℕ} (hFin : (realizedHistories W C t).Finite)
    (hLt : Fintype.card M < histCount W C t) :
    ¬ Set.InjOn (foldHistory C m₀) (realizedHistories W C t) := by
  classical
  intro hInj
  let S := hFin.toFinset
  have hScard : S.card = histCount W C t := by
    simpa [S, histCount] using (Set.ncard_eq_toFinset_card _ hFin).symm
  have hInjS : Set.InjOn (foldHistory C m₀) (S : Set (Fin t → O)) := by
    simpa [S] using hInj
  have hle : S.card ≤ Fintype.card M := by
    rw [← Finset.card_image_of_injOn hInjS]
    exact Finset.card_le_univ _
  omega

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

/-- First realized merge: if `foldHistory C m₀` fails to be injective on `realizedHistories W C t`,
there is a step `k < t` and two whole trajectories `w₁, w₂` whose `(memory, observation)` pairs
at step `k` are distinct yet merge into the same memory state under `C.u`. -/
theorem exists_realized_step_merge_of_not_injOn (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) {t : ℕ}
    (hNotInj : ¬ Set.InjOn (foldHistory C m₀) (realizedHistories W C t)) :
    ∃ k < t, ∃ w₁ w₂ : Omega,
      (recordAt W C m₀ k w₁, C.obs (W.T^[k] w₁)) ≠
        (recordAt W C m₀ k w₂, C.obs (W.T^[k] w₂)) ∧
      C.u (recordAt W C m₀ k w₁) (C.obs (W.T^[k] w₁)) =
        C.u (recordAt W C m₀ k w₂) (C.obs (W.T^[k] w₂)) := by
  classical
  induction t with
  | zero =>
    exfalso
    apply hNotInj
    intro h₁ _ h₂ _ _
    ext i
    exact Fin.elim0 i
  | succ t ih =>
    by_cases hPrev : Set.InjOn (foldHistory C m₀) (realizedHistories W C t)
    · have hEx : ∃ h₁ ∈ realizedHistories W C (t + 1),
          ∃ h₂ ∈ realizedHistories W C (t + 1),
            foldHistory C m₀ h₁ = foldHistory C m₀ h₂ ∧ h₁ ≠ h₂ := by
        by_contra hAll
        push Not at hAll
        exact hNotInj fun h₁ hh₁ h₂ hh₂ heq => hAll h₁ hh₁ h₂ hh₂ heq
      obtain ⟨h₁, ⟨w₁, rfl⟩, h₂, ⟨w₂, rfl⟩, hfold, hne⟩ := hEx
      refine ⟨t, Nat.lt_succ_self t, w₁, w₂, ?_, ?_⟩
      · intro hpair
        have hm : recordAt W C m₀ t w₁ = recordAt W C m₀ t w₂ := congrArg Prod.fst hpair
        have ho : C.obs (W.T^[t] w₁) = C.obs (W.T^[t] w₂) := congrArg Prod.snd hpair
        have hpre : history W C t w₁ = history W C t w₂ :=
          hPrev ⟨w₁, rfl⟩ ⟨w₂, rfl⟩ hm
        apply hne
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [history] using ho
        · simpa [history] using congrFun hpre j
      · simpa [recordAt, foldHistory, prefixHistory_history, history] using hfold
    · obtain ⟨k, hk, w₁, w₂, hne, heq⟩ := ih hPrev
      exact ⟨k, Nat.lt_succ_of_lt hk, w₁, w₂, hne, heq⟩

/-- Any non-injective function has no left inverse. -/
theorem no_leftInverse_of_not_injective {α β : Type*} {f : α → β} (h : ¬ Function.Injective f) :
    ¬ ∃ g : β → α, Function.LeftInverse g f := by
  rintro ⟨g, hg⟩
  exact h hg.injective

/-- **Theorem 1 (`forced_erasure`):**
Under `RichHistory W C` (unboundedly many distinct realized length-`t` observation histories):
1. **Eventual non-injectivity:** there exists `t₀` such that for all `t ≥ t₀`, the cut's record
   map `foldHistory C m₀` is non-injective on `realizedHistories W C t` (and `recordAt W C m₀ t`
   is non-injective on `Omega`).
2. **Quantitative pigeonhole floor:** at every step `t` with `0 < histCount W C t`, there exists
   a memory state `m : M` whose fiber of realized histories has size `k > 0` satisfying
   `log₂(#histories_t) - log₂ |M| ≤ log₂ k` (at least `log₂(#histories_t) - log₂ |M|` merged bits).
3. **Single-step logical irreversibility:** the one-step update `Function.uncurry C.u : M × O → M`
   is non-injective and admits no left inverse `M → M × O`, witnessed by an actual realized step
   `k` of the whole, with the sharp dichotomy: either some fixed-observation slice
   `fun m => C.u m o` is non-injective (no left inverse `M → M`), or `C.u` merges two distinct
   observations from realized memory states. -/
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
  classical
  obtain ⟨t₀, ht₀⟩ := hRich.2 (Fintype.card M)
  have hEventual : ∀ t ≥ t₀,
      ¬ Set.InjOn (foldHistory C m₀) (realizedHistories W C t) ∧
      ¬ Function.Injective (recordAt W C m₀ t) := by
    intro t ht
    have hLt : Fintype.card M < histCount W C t :=
      lt_of_lt_of_le ht₀ (histCount_mono W C hRich.1 ht)
    have hNotInj := foldHistory_not_injOn_of_card_lt W C m₀ (hRich.1 t) hLt
    refine ⟨hNotInj, fun hRec => hNotInj ?_⟩
    rintro h₁ ⟨w₁, rfl⟩ h₂ ⟨w₂, rfl⟩ heq
    have hw : w₁ = w₂ := hRec heq
    rw [hw]
  have hQuant : ∀ t : ℕ, 0 < histCount W C t →
      letI : DecidableEq M := Classical.decEq M
      let S := (hRich.1 t).toFinset
      ∃ m : M,
        0 < (S.filter (fun h => foldHistory C m₀ h = m)).card ∧
        Real.logb 2 (histCount W C t : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
          Real.logb 2 ((S.filter (fun h => foldHistory C m₀ h = m)).card : ℝ) := by
    intro t hpos
    let _ : DecidableEq M := Classical.decEq M
    let S := (hRich.1 t).toFinset
    have hScard : S.card = histCount W C t := by
      simpa [S, histCount] using (Set.ncard_eq_toFinset_card _ (hRich.1 t)).symm
    obtain ⟨m, hfibPos, hlog⟩ :=
      exists_merged_fiber_logb_ge S (hScard.symm ▸ hpos) (foldHistory C m₀)
    refine ⟨m, hfibPos, ?_⟩
    rwa [hScard] at hlog
  obtain ⟨k, _, w₁, w₂, hnePair, heqU⟩ :=
    exists_realized_step_merge_of_not_injOn W C m₀ (hEventual t₀ le_rfl).1
  have hUncurryNotInj : ¬ Function.Injective (Function.uncurry C.u) :=
    fun hInj => hnePair (hInj heqU)
  have hDichotomy :
      (∃ o : O, ¬ Function.Injective (fun m => C.u m o) ∧
          ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m => C.u m o)) ∨
        ∃ m₁ m₂ : M, ∃ o₁ o₂ : O, o₁ ≠ o₂ ∧ C.u m₁ o₁ = C.u m₂ o₂ := by
    by_cases ho : C.obs (W.T^[k] w₁) = C.obs (W.T^[k] w₂)
    · left
      have hmNe : recordAt W C m₀ k w₁ ≠ recordAt W C m₀ k w₂ := fun hm =>
        hnePair (Prod.ext hm ho)
      have hSliceNotInj : ¬ Function.Injective (fun m => C.u m (C.obs (W.T^[k] w₁))) := by
        intro hInj
        apply hmNe
        apply hInj
        simpa [ho] using heqU
      exact ⟨C.obs (W.T^[k] w₁), hSliceNotInj, no_leftInverse_of_not_injective hSliceNotInj⟩
    · right
      exact ⟨recordAt W C m₀ k w₁, recordAt W C m₀ k w₂,
        C.obs (W.T^[k] w₁), C.obs (W.T^[k] w₂), ho, heqU⟩
  exact ⟨⟨t₀, hEventual⟩, hQuant,
    ⟨hUncurryNotInj, no_leftInverse_of_not_injective hUncurryNotInj, hDichotomy⟩⟩

/-- **Scope boundary witness (`slice_injective_rich_witness`):**
The two-sided Bernoulli shift on `Omega = ℤ → Bool` is a reversible whole (`T : Omega ≃ Omega`),
and the 1-bit parity cut (`M = Bool`, `O = Bool`, `obs w = w 0`, `u m o = xor m o`) realizes
all `2^t` length-`t` histories (`RichHistory` holds), yet EVERY fixed-observation slice
`fun m => u m o` is injective (indeed bijective). Thus unconditional single-step logical
irreversibility lives on the full update `Function.uncurry u : M × O → M`, while non-injectivity
of a fixed-`o` slice `u(·, o)` occurs precisely on the first branch of the dichotomy in
`forced_erasure`. -/
theorem slice_injective_rich_witness :
    ∃ (W : ReversibleWhole (ℤ → Bool)) (C : FiniteCut (ℤ → Bool) Bool Bool),
      RichHistory W C ∧
      (∀ o : Bool, Function.Injective (fun m => C.u m o)) ∧
      ¬ Function.Injective (Function.uncurry C.u) := by
  let shift : (ℤ → Bool) ≃ (ℤ → Bool) :=
    { toFun := fun f n => f (n + 1)
      invFun := fun f n => f (n - 1)
      left_inv := fun f => by ext n; simp
      right_inv := fun f => by ext n; simp }
  let W : ReversibleWhole (ℤ → Bool) := ⟨shift⟩
  let C : FiniteCut (ℤ → Bool) Bool Bool := ⟨fun f => f 0, fun m o => xor m o⟩
  have hshift_iter : ∀ (k : ℕ) (f : ℤ → Bool) (n : ℤ), (shift^[k] f) n = f (n + k) := by
    intro k
    induction k with
    | zero => intro f n; simp
    | succ k ih =>
      intro f n
      rw [Function.iterate_succ_apply', show shift (shift^[k] f) n = (shift^[k] f) (n + 1) from rfl,
        ih]
      congr 1
      push_cast
      ring
  have hsurj : ∀ t : ℕ, realizedHistories W C t = Set.univ := by
    intro t
    ext h
    simp only [Set.mem_univ, iff_true, realizedHistories, Set.mem_range]
    refine ⟨fun n => if hn : 0 ≤ n ∧ n < (t : ℤ) then h ⟨n.toNat, by omega⟩ else false, ?_⟩
    ext i
    simp only [history, C, W, hshift_iter, zero_add]
    have hi1 : (0 : ℤ) ≤ (i.val : ℤ) := Nat.cast_nonneg _
    have hi2 : (i.val : ℤ) < (t : ℤ) := Nat.cast_lt.mpr i.isLt
    simp [hi1, hi2]
  have hRich : RichHistory W C := by
    refine ⟨finiteStepHistories_of_fintype W C, fun N => ⟨N + 1, ?_⟩⟩
    unfold histCount
    rw [hsurj (N + 1)]
    have hcard : (Set.univ : Set (Fin (N + 1) → Bool)).ncard = 2 ^ (N + 1) := by
      simp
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

end ForcedErasure

/-! ### Section 3: Erased Distinctions Go to the Unread Whole -/

section ErasedGoesToWhole

variable {Omega O M : Type*}

/-- **Theorem 2 (`erased_goes_to_whole`):**
If a joint map `F : (Omega × M) ≃ (Omega × M)` is globally bijective while its `M`-component
merges two states with distinct cut memories `m₁ ≠ m₂`, then its `Omega`-component distinguishes
their images: the distinction erased from the cut is carried by the unread whole. -/
theorem erased_goes_to_whole (F : (Omega × M) ≃ (Omega × M))
    {w₁ w₂ : Omega} {m₁ m₂ : M}
    (hm : m₁ ≠ m₂)
    (hMerge : (F (w₁, m₁)).2 = (F (w₂, m₂)).2) :
    (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1 := by
  intro hWhole
  have hEq : F (w₁, m₁) = F (w₂, m₂) := Prod.ext hWhole hMerge
  have hPair : (w₁, m₁) = (w₂, m₂) := F.injective hEq
  exact hm (congrArg Prod.snd hPair)

/-- General pair form: if `F : (Omega × M) ≃ (Omega × M)` merges the `M`-component of any two
distinct joint states `p₁ ≠ p₂`, their `Omega`-components after `F` must differ. -/
theorem erased_pair_goes_to_whole (F : (Omega × M) ≃ (Omega × M))
    {p₁ p₂ : Omega × M} (hp : p₁ ≠ p₂) (hMerge : (F p₁).2 = (F p₂).2) :
    (F p₁).1 ≠ (F p₂).1 := by
  intro hWhole
  exact hp (F.injective (Prod.ext hWhole hMerge))

/-- Back-reaction on a fixed whole state `w`: if a globally reversible `F` merges two distinct
memory states `m₁ ≠ m₂` from the same whole state `w`, the whole cannot evolve independently of
the cut's memory — `(F (w, m₁)).1` and `(F (w, m₂)).1` must be distinct states of `Omega`. -/
theorem erased_goes_to_whole_same_state (F : (Omega × M) ≃ (Omega × M))
    (w : Omega) {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (hMerge : (F (w, m₁)).2 = (F (w, m₂)).2) :
    (F (w, m₁)).1 ≠ (F (w, m₂)).1 :=
  erased_goes_to_whole F hm hMerge

/-- Fiber injection into the unread whole: for any fixed whole state `w` and target memory
state `m'`, the entire fiber of memory states merged into `m'` injects into `Omega` via
`m ↦ (F (w, m)).1`. -/
theorem erased_fiber_injects_into_whole (F : (Omega × M) ≃ (Omega × M))
    (w : Omega) (m' : M) :
    Function.Injective (fun m : {m : M // (F (w, m)).2 = m'} => (F (w, m.1)).1) := by
  intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
  by_contra hne
  have hmNe : m₁ ≠ m₂ := fun h => hne (Subtype.ext h)
  exact erased_goes_to_whole F hmNe (hm₁.trans hm₂.symm) hEq

/-- An uncoupled product step `(w, m) ↦ (W.T w, C.u m (C.obs w))` fails to be injective on
`Omega × M` as soon as `C.u · (C.obs w)` merges two distinct memory states: preserving global
reversibility under local memory erasure forces back-reaction into `Omega`. -/
theorem jointStep_not_injective_of_mem_merge [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    {w : Omega} {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (hMerge : C.u m₁ (C.obs w) = C.u m₂ (C.obs w)) :
    ¬ Function.Injective (jointStep W C) := by
  intro hInj
  have hEq : jointStep W C (w, m₁) = jointStep W C (w, m₂) := by
    simp [jointStep, hMerge]
  exact hm (congrArg Prod.snd (hInj hEq))

/-- Along the reversible whole `W`, even when two distinct trajectories `w₁ ≠ w₂` have been
merged into the same cut memory state at step `t`, their whole states remain distinct. -/
theorem erased_history_distinguished_in_whole [Fintype M]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (t : ℕ)
    {w₁ w₂ : Omega} (hw : w₁ ≠ w₂)
    (_hMerge : recordAt W C m₀ t w₁ = recordAt W C m₀ t w₂) :
    W.T^[t] w₁ ≠ W.T^[t] w₂ := by
  intro hEq
  exact hw ((W.T.injective.iterate t) hEq)

end ErasedGoesToWhole

/-! ### Section 4: Landauer Heat per Merged Bit -/

section LandauerPerMerge

variable {Omega O M : Type*} [Fintype M]

/-- Explicit physical identification bridging combinatorial history merges at a finite cut to
thermodynamic bit erasure in a `RecordPrice.FiniteRegistrarRun` coupled to `bath`.

This is an explicit hypothesis structure, not a global assumption: every theorem depending on
this bridge takes a value `bridge : CutThermodynamicBridge W C Cell bath` explicitly. Its sole
physical claim is that by step `t`, the finite-memory registrar realizing the cut has erased at
least `cutTime W C t` bits of Shannon entropy (`cutTime W C t ≤ (run t).erasedBits`). -/
structure CutThermodynamicBridge
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Thermodynamic registrar run implementing the cut's memory up to step `t`. -/
  run : ℕ → RecordPrice.FiniteRegistrarRun Cell bath
  /-- Physical bridge: merging `cutTime W C t` bits of realized histories into the finite cut
  memory requires erasing at least `cutTime W C t` bits of Shannon entropy in the registrar. -/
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

/-- **Theorem 3 (`landauer_per_merge`):**
Each merged bit at the cut costs at least `k_B T ln 2` of heat, derived from `RecordPrice`'s
reset theorems (`resetHeat_ge_erasedEntropy` and `totalHeat_ge_erasedBits`) through the explicit
hypothesis structure `CutThermodynamicBridge`:
1. `bath.kT * Real.log 2 * cutTime W C t ≤ (bridge.run t).resetHeat`,
2. `bath.kT * Real.log 2 * cutTime W C t ≤ (bridge.run t).totalHeat`,
3. `bath.kT * Real.log 2 * mergedBitsLower W C t ≤ (bridge.run t).totalHeat`. -/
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

/-! ### Section 5: Emergent Clock and Arrow of Time at the Cut -/

section ArrowAtTheCut

variable {Omega O M : Type*} [Fintype M]

/-- Cut time is always nonnegative. -/
theorem cutTime_nonneg (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) (t : ℕ) :
    0 ≤ cutTime W C t :=
  le_max_left 0 _

/-- At step `0`, no histories have merged and `cutTime W C 0 = 0`. -/
theorem cutTime_zero [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M) :
    cutTime W C 0 = 0 := by
  unfold cutTime mergedBitsLower
  have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) :=
    Real.logb_nonneg one_lt_two hM
  have h0 : histCount W C 0 ≤ 1 := histCount_zero_le_one W C
  have hlog0 : Real.logb 2 (histCount W C 0 : ℝ) = 0 := by
    interval_cases h : histCount W C 0 <;> simp
  rw [hlog0]
  exact max_eq_left (by linarith)

/-- Cut time is monotone nondecreasing in the step count `t`. -/
theorem cutTime_mono [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C) :
    Monotone (cutTime W C) := by
  intro s t hst
  unfold cutTime mergedBitsLower
  by_cases hs : histCount W C s = 0
  · have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
    rw [hs, Nat.cast_zero, Real.logb_zero]
    rw [max_eq_left (by linarith)]
    exact le_max_left 0 _
  · have hsPos : (0 : ℝ) < (histCount W C s : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hle : (histCount W C s : ℝ) ≤ (histCount W C t : ℝ) :=
      Nat.cast_le.mpr (histCount_mono W C hFin hst)
    have hlog : Real.logb 2 (histCount W C s : ℝ) ≤ Real.logb 2 (histCount W C t : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hsPos hle
    exact max_le_max_left 0 (sub_le_sub_right hlog _)

/-- Under `RichHistory W C`, `cutTime W C t` grows beyond every real bound `B`. -/
theorem cutTime_unbounded [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hRich : RichHistory W C) :
    ∀ B : ℝ, ∃ t : ℕ, B < cutTime W C t := by
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (B + Real.logb 2 (Fintype.card M : ℝ))
  obtain ⟨t, ht⟩ := hRich.2 (2 ^ k)
  refine ⟨t, ?_⟩
  have hpowPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hltR : (2 : ℝ) ^ k < (histCount W C t : ℝ) := by exact_mod_cast ht
  have hlog : (k : ℝ) < Real.logb 2 (histCount W C t : ℝ) := by
    have h1 := Real.logb_lt_logb one_lt_two hpowPos hltR
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h1
  have hraw : B < mergedBitsLower W C t := by
    unfold mergedBitsLower
    linarith
  exact hraw.trans_le (le_max_right 0 _)

/-- Under `RichHistory W C`, `cutTime W C t → +∞` as `t → ∞`. -/
theorem cutTime_tendsto_atTop [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hRich : RichHistory W C) :
    Tendsto (cutTime W C) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨t₀, ht₀⟩ := cutTime_unbounded W C hRich B
  exact ⟨t₀, fun t ht => ht₀.le.trans (cutTime_mono W C hRich.1 ht)⟩

/-- **Intrinsic registered clock of a finite cut (`cutClock`):**
Lifts `cutTime W C` to a `Metatime.RegisteredClock` whose cumulative work at real parameter `x`
is `cutTime W C ⌊x⌋₊` and whose own elapsed time is scaled by any finite-rate channel `ch`
(defaulting to unit rate `1` merged bit per unit own time). -/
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

/-- On natural-number steps `t : ℕ`, `cutClock`'s cumulative work equals `cutTime W C t`. -/
theorem cutClock_work_nat [Nonempty M] (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hFin : FiniteStepHistories W C)
    (ch : InfiniteWhole.BoundedRateChannel := ⟨1, zero_lt_one⟩) (t : ℕ) :
    (cutClock W C hFin ch).work (t : ℝ) = cutTime W C t := by
  simp [cutClock]

/-- Under `RichHistory W C`, the integer tick counter `(cutClock ...).count` grows without
bound. -/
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

/-- One-step branching bound for a finite observation alphabet `O`:
each step can multiply the number of realized histories by at most `|O|`. -/
theorem histCount_succ_le_mul_card [Fintype O] (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (t : ℕ) :
    histCount W C (t + 1) ≤ histCount W C t * Fintype.card O := by
  let splitLast : (Fin (t + 1) → O) → (Fin t → O) × O :=
    fun h => (prefixHistory h, h (Fin.last t))
  have hSplitInj : Function.Injective splitLast := by
    intro h₁ h₂ heq
    have hpre : prefixHistory h₁ = prefixHistory h₂ := congrArg Prod.fst heq
    have hlast : h₁ (Fin.last t) = h₂ (Fin.last t) := congrArg Prod.snd heq
    ext i
    refine Fin.lastCases hlast (fun j => congrFun hpre j) i
  have hSub : splitLast '' realizedHistories W C (t + 1) ⊆
      realizedHistories W C t ×ˢ (Set.univ : Set O) := by
    rintro _ ⟨h, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨w, rfl⟩, Set.mem_univ _⟩
  unfold histCount
  calc
    (realizedHistories W C (t + 1)).ncard
        = (splitLast '' realizedHistories W C (t + 1)).ncard :=
          (Set.ncard_image_of_injective _ hSplitInj).symm
    _ ≤ (realizedHistories W C t ×ˢ (Set.univ : Set O)).ncard :=
          Set.ncard_le_ncard hSub ((Set.toFinite _).prod (Set.toFinite _))
    _ = (realizedHistories W C t).ncard * Fintype.card O := by
          rw [Set.ncard_prod]
          simp

/-- Multi-step branching bound for a finite observation alphabet `O`:
`histCount (m + d) ≤ histCount m * |O|^d`. -/
theorem histCount_add_le_mul_pow [Fintype O] (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (m d : ℕ) :
    histCount W C (m + d) ≤ histCount W C m * (Fintype.card O) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      histCount W C (m + (d + 1)) = histCount W C ((m + d) + 1) := by rw [Nat.add_assoc]
      _ ≤ histCount W C (m + d) * Fintype.card O := histCount_succ_le_mul_card W C (m + d)
      _ ≤ (histCount W C m * (Fintype.card O) ^ d) * Fintype.card O :=
            Nat.mul_le_mul_right _ ih
      _ = histCount W C m * (Fintype.card O) ^ (d + 1) := by rw [pow_succ, mul_assoc]

/-- Finite-alphabet rate bound on `cutTime`: each discrete step increases `cutTime` by at most
`log₂ |O|` bits. -/
theorem cutTime_sub_le_step_rate [Nonempty M] [Fintype O]
    (W : ReversibleWhole Omega) (C : FiniteCut Omega O M)
    (hO : 2 ≤ Fintype.card O) {m n : ℕ} (hmn : m ≤ n) :
    cutTime W C n - cutTime W C m ≤
      Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) := by
  have hOgt1 : (1 : ℝ) < (Fintype.card O : ℝ) := by exact_mod_cast (show 1 < Fintype.card O by omega)
  have hOpos : (0 : ℝ) < (Fintype.card O : ℝ) := zero_lt_one.trans hOgt1
  have hlogO : 0 ≤ Real.logb 2 (Fintype.card O : ℝ) := Real.logb_nonneg one_lt_two hOgt1.le
  have hdiff_nonneg : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hmn)
  have hrhs_nonneg : 0 ≤ Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) :=
    mul_nonneg hlogO hdiff_nonneg
  by_cases hm0 : histCount W C m = 0
  · -- If `histCount m = 0`, `realizedHistories m` is empty, so `Omega` is empty and
    -- `histCount n = 0` too.
    have hEmpty : realizedHistories W C m = ∅ :=
      (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hm0
    have hOmegaEmpty : IsEmpty Omega := by
      refine ⟨fun w => ?_⟩
      have hmem : history W C m w ∈ (∅ : Set (Fin m → O)) := hEmpty ▸ ⟨w, rfl⟩
      exact Set.notMem_empty _ hmem
    have hEmptyN : realizedHistories W C n = ∅ := by
      ext h
      simp only [realizedHistories, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro w
      exact False.elim (hOmegaEmpty.false w)
    have hn0 : histCount W C n = 0 := by simp [histCount, hEmptyN]
    have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
    have hcm : cutTime W C m = 0 := by
      unfold cutTime mergedBitsLower
      rw [hm0, Nat.cast_zero, Real.logb_zero]
      exact max_eq_left (by linarith)
    have hcn : cutTime W C n = 0 := by
      unfold cutTime mergedBitsLower
      rw [hn0, Nat.cast_zero, Real.logb_zero]
      exact max_eq_left (by linarith)
    rw [hcm, hcn, sub_self]
    exact hrhs_nonneg
  · set d : ℕ := n - m
    have hmd : m + d = n := Nat.add_sub_of_le hmn
    have hcount : histCount W C n ≤ histCount W C m * (Fintype.card O) ^ d := by
      simpa [hmd] using histCount_add_le_mul_pow W C m d
    have hmPos : (0 : ℝ) < (histCount W C m : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hnPos : (0 : ℝ) < (histCount W C n : ℝ) :=
      lt_of_lt_of_le hmPos (Nat.cast_le.mpr (histCount_mono W C (finiteStepHistories_of_fintype W C) hmn))
    have hcountR : (histCount W C n : ℝ) ≤
        (histCount W C m : ℝ) * (Fintype.card O : ℝ) ^ d := by
      exact_mod_cast hcount
    have hlogStep :
        Real.logb 2 (histCount W C n : ℝ) ≤
          Real.logb 2 (histCount W C m : ℝ) +
            (d : ℝ) * Real.logb 2 (Fintype.card O : ℝ) := by
      calc
        Real.logb 2 (histCount W C n : ℝ)
            ≤ Real.logb 2 ((histCount W C m : ℝ) * (Fintype.card O : ℝ) ^ d) :=
              Real.logb_le_logb_of_le one_lt_two hnPos hcountR
        _ = Real.logb 2 (histCount W C m : ℝ) +
              Real.logb 2 ((Fintype.card O : ℝ) ^ d) :=
              Real.logb_mul hmPos.ne' (pow_pos hOpos d).ne'
        _ = Real.logb 2 (histCount W C m : ℝ) +
              (d : ℝ) * Real.logb 2 (Fintype.card O : ℝ) := by
              rw [Real.logb_pow]
    have hdR : (d : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
    have hraw : mergedBitsLower W C n ≤
        mergedBitsLower W C m + Real.logb 2 (Fintype.card O : ℝ) * ((n : ℝ) - (m : ℝ)) := by
      unfold mergedBitsLower
      rw [hdR] at hlogStep
      linarith
    unfold cutTime
    by_cases hneg : mergedBitsLower W C n ≤ 0
    · rw [max_eq_left hneg]
      have h0 : 0 ≤ max 0 (mergedBitsLower W C m) := le_max_left 0 _
      linarith
    · push Not at hneg
      rw [max_eq_right hneg.le]
      have hm_le : mergedBitsLower W C m ≤ max 0 (mergedBitsLower W C m) := le_max_right 0 _
      linarith

/-- **Step-indexed registered clock of a finite-alphabet cut (`cutStepClock`):**
When the observation alphabet `O` is finite with `2 ≤ |O|`, `cutTime W C ⌊x⌋₊` forms a
`Metatime.RegisteredClock` against the discrete step counter `ownTime x = ⌊x⌋₊`, with channel
bandwidth `log₂ |O| > 0`. -/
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

/-- Reversibility of the whole: every `t`-step iterate `W.T^[t]` has the two-sided inverse
`W.T.symm^[t]`. -/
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

/-- Once a merge has occurred (`|M| < histCount W C t`), neither the cut's record map
`recordAt W C m₀ t : Omega → M` nor its restriction to `realizedHistories W C t` admits a
left inverse. -/
theorem cut_record_no_leftInverse_after_merge (W : ReversibleWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M)
    (hFin : FiniteStepHistories W C) {t : ℕ}
    (hMerge : Fintype.card M < histCount W C t) :
    (¬ ∃ g : M → Omega, Function.LeftInverse g (recordAt W C m₀ t)) ∧
    (¬ ∃ g : M → realizedHistories W C t,
      Function.LeftInverse g (fun h : realizedHistories W C t => foldHistory C m₀ h.1)) := by
  have hNotInj := foldHistory_not_injOn_of_card_lt W C m₀ (hFin t) hMerge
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

/-- **Theorem 4 (`arrow_at_the_cut`):**
For a reversible whole `W : ReversibleWhole Omega`, a finite cut `C : FiniteCut Omega O M`
with initial memory `m₀ : M` satisfying `RichHistory W C`, and a `CutThermodynamicBridge`
to a thermal bath `bath`:
1. **Monotone emergent clock:** `cutTime W C` starts at `0`, is nonnegative and monotone,
   and lifts to a `Metatime.RegisteredClock` whose work agrees with `cutTime W C t` at every
   step `t` and whose integer tick counter is monotone and unbounded.
2. **Unboundedness:** `cutTime W C t` exceeds every real bound and tends to `+∞`.
3. **Heat-backed arrow:** at every step `t`, cumulative dissipated heat satisfies
   `k_B T ln 2 * cutTime W C t ≤ (bridge.run t).totalHeat` (and cumulative heat is unbounded).
4. **Asymmetry between whole and cut:** every iterate `W.T^[t]` of the whole is two-sided
   invertible (`W.T.symm^[t]`), whereas the cut's one-step update `Function.uncurry C.u` admits
   no left inverse, and once a merge has occurred (`∃ t₀, ∀ t ≥ t₀`), neither the cut's
   realized-history record map nor `recordAt W C m₀ t` admits a left inverse. -/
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

/-! ### Section 6: Metatime (Forward-Only Whole) and `cutTime`-vs.-`C.u` Diagnostics -/

section MetatimeAndSliceDiagnostics

/-- A forward-only evolving whole (`T : Omega → Omega`, no two-sided inverse assumed). -/
structure ForwardWhole (Omega : Type*) where
  /-- Forward one-step evolution on the whole. -/
  T : Omega → Omega

/-- An injective forward-only whole: every state has a unique predecessor along `T`, while `T`
need not be surjective (`HasIntrinsicArrow`), allowing intrinsic arrow of time / metatime. -/
structure InjectiveWhole (Omega : Type*) extends ForwardWhole Omega where
  /-- Injectivity of the whole's forward evolution. -/
  T_inj : Function.Injective T

/-- Forget the backward inverse of a `ReversibleWhole` to view it as an `InjectiveWhole`. -/
def ReversibleWhole.toInjectiveWhole {Omega : Type*} (W : ReversibleWhole Omega) :
    InjectiveWhole Omega where
  T := W.T
  T_inj := W.T.injective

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
  T_inj := by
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
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole_of_injective
#print axioms Unification.TimeFromReversibleWhole.metatimeShiftWhole_hasIntrinsicArrow
#print axioms Unification.TimeFromReversibleWhole.forced_erasure_of_forwardWhole
#print axioms Unification.TimeFromReversibleWhole.stepMemoryErasureBits_eq_zero_of_sliceInjective
#print axioms Unification.TimeFromReversibleWhole.jointStep_bijective_of_sliceInjective
#print axioms Unification.TimeFromReversibleWhole.clean_overwrite_stepMemoryErasureBits
#print axioms Unification.TimeFromReversibleWhole.passive_cut_unbounded_cutTime_zero_memory_erasure
#print axioms Unification.TimeFromReversibleWhole.xor_cut_unbounded_cutTime_zero_memory_erasure
#print axioms Unification.TimeFromReversibleWhole.prefixHistory_history
#print axioms Unification.TimeFromReversibleWhole.jointStep_iterate_eq
#print axioms Unification.TimeFromReversibleWhole.finiteStepHistories_of_fintype
#print axioms Unification.TimeFromReversibleWhole.finiteStepHistories_of_finite_range
#print axioms Unification.TimeFromReversibleWhole.restrictHistory_image_realizedHistories
#print axioms Unification.TimeFromReversibleWhole.prefixHistory_image_realizedHistories
#print axioms Unification.TimeFromReversibleWhole.histCount_mono
#print axioms Unification.TimeFromReversibleWhole.histCount_zero_le_one
#print axioms Unification.TimeFromReversibleWhole.exists_merged_fiber_ge
#print axioms Unification.TimeFromReversibleWhole.exists_merged_fiber_logb_ge
#print axioms Unification.TimeFromReversibleWhole.foldHistory_not_injOn_of_card_lt
#print axioms Unification.TimeFromReversibleWhole.foldHistory_injective_of_uncurry_injective
#print axioms Unification.TimeFromReversibleWhole.exists_realized_step_merge_of_not_injOn
#print axioms Unification.TimeFromReversibleWhole.no_leftInverse_of_not_injective
#print axioms Unification.TimeFromReversibleWhole.forced_erasure
#print axioms Unification.TimeFromReversibleWhole.slice_injective_rich_witness
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole
#print axioms Unification.TimeFromReversibleWhole.erased_pair_goes_to_whole
#print axioms Unification.TimeFromReversibleWhole.erased_goes_to_whole_same_state
#print axioms Unification.TimeFromReversibleWhole.erased_fiber_injects_into_whole
#print axioms Unification.TimeFromReversibleWhole.jointStep_not_injective_of_mem_merge
#print axioms Unification.TimeFromReversibleWhole.erased_history_distinguished_in_whole
#print axioms Unification.TimeFromReversibleWhole.landauer_of_merged_bits
#print axioms Unification.TimeFromReversibleWhole.landauer_per_merge
#print axioms Unification.TimeFromReversibleWhole.landauer_per_merge_process
#print axioms Unification.TimeFromReversibleWhole.cutTime_nonneg
#print axioms Unification.TimeFromReversibleWhole.cutTime_zero
#print axioms Unification.TimeFromReversibleWhole.cutTime_mono
#print axioms Unification.TimeFromReversibleWhole.cutTime_unbounded
#print axioms Unification.TimeFromReversibleWhole.cutTime_tendsto_atTop
#print axioms Unification.TimeFromReversibleWhole.cutClock_work_nat
#print axioms Unification.TimeFromReversibleWhole.cutClock_count_unbounded
#print axioms Unification.TimeFromReversibleWhole.histCount_succ_le_mul_card
#print axioms Unification.TimeFromReversibleWhole.histCount_add_le_mul_pow
#print axioms Unification.TimeFromReversibleWhole.cutTime_sub_le_step_rate
#print axioms Unification.TimeFromReversibleWhole.whole_has_two_sided_inverse
#print axioms Unification.TimeFromReversibleWhole.cut_record_no_leftInverse_after_merge
#print axioms Unification.TimeFromReversibleWhole.arrow_at_the_cut
