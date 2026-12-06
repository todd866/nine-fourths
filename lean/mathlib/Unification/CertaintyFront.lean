import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Int.Interval
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.RecordLocalityD3
import Unification.RecordMaintenanceCost
import Unification.RecordRequiresErasure
import Unification.RecordStabilityD3
import Unification.ThresholdRecord
import Unification.TimeFromReversibleWhole

/-!
# Certainty Fronts from Threshold Crossings and Concentration of Measure

Formalizes how a threshold crossing event diffuses certainty outwards via concentration of measure.

Registration is a threshold crossing (`Unification.ThresholdRecord`);
time is paid registrations (`Unification.TimeFromReversibleWhole.cutTime`); recording into a full
register requires erasure because there are no native blanks (`Unification.RecordRequiresErasure`).

## Adjacent prior art (cited, not claimed as novel)

- **W. H. Zurek (2009), *Quantum Darwinism*** (*Nature Physics* 5, 181–188; Blume-Kohout &
  Zurek 2006): redundant proliferation of records into the environment makes macro-facts objective
  via concentration across environmental fragments.
- **E. H. Lieb & D. W. Robinson (1972)** (*Commun. Math. Phys.* 28, 251–257): finite propagation
  speed of information and correlations on local lattices.

The new contribution formalized here is the **Landauer price of certainty** (with no native blanks,
every redundant copy pays at least `k_B T ln 2 · I_copy`) and the **paid-tick certainty front**
whose macro-error decays exponentially in the number of paid registrations, scaling as
`exp(-2 c_d t^d (p - 1/2)^2)` on nearest-neighbour `ℤ^d` while advancing local clocks by paid
ticks.

## Main results

1. **Concentration of a registered fact (`hoeffding_agreement_le`, `majority_disagree_prob_le`,
   `threshold_crossing_certainty_front`):**
   A threshold crossing fixes a bit `B = ThresholdRecord.threshold θ₀ x`. Given `N` downstream
   units each independently registering a copy of `B` with fidelity `p > 1/2` (implemented directly
   via Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
   `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` with sub-Gaussian parameter
   `c = 1/4`), the probability that the majority (or empirical-mean) macro-observable disagrees
   with `B` is at most `exp(-2 N (p - 1/2)^2)`. Certainty about `B` rises exponentially in `N`
   and converges to `1` as `N → ∞`.
2. **Certainty costs registrations (`minCopiesForError_iff`, `copyMutualInfoBits_pos`,
   `certainty_costs_registrations_and_ticks`):**
   Each copy is a registration into a full register with no native blanks
   (`Unification.RecordRequiresErasure.CleanRecordRun`, `DirectCleanRecordRun`, and
   `TimeFromReversibleWhole.landauer_of_merged_bits`), costing at least `k_B T ln 2 · I_copy` of
   heat. Reaching Hoeffding macro-error `≤ ε` requires at least
   `N_ε = ⌈log(1/ε) / (2 (p - 1/2)^2)⌉₊` registrations, heat at least
   `N_ε · k_B T ln 2 · I_copy`, and advances the local clocks (`cutTime` / registration ticks) by
   at least `N_ε` paid registrations.
3. **Geometry of the front (`hopReachable_iff_mem_latticeL1Ball`, `card_latticeL1Ball_ge`,
   `lattice_front_error_le`, `lattice_front_d3_vs_d1`, `completeGraph_reaches_all_in_one_tick`):**
   Under nearest-neighbour one-hop-per-tick registration on `ℤ^d`, the copies at tick `t` fill
   the exact closed `ℓ¹` ball `latticeL1Ball d t` of radius `t`, whose cardinality satisfies
   `(2^d / d!) · t^d ≤ |B_1(t)| ≤ (2t + 1)^d` for all `d, t : ℕ` (with exact formulas `2t + 1`
   in `d = 1` and `3 |B_1(t)| = 4t^3 + 6t^2 + 8t + 3` in `d = 3`). Hence the macro-error at tick
   `t` is at most `exp(-2 c_d t^d (p - 1/2)^2)` with `c_d = 2^d / d!`: sharpening like
   `exp(-(8/3) t^3 (p - 1/2)^2)` in `d = 3` (the unique record-stable/local dimension of
   `RecordStabilityD3` / `RecordLocalityD3`) versus only `exp(-4 t (p - 1/2)^2)` on nearest-neighbour
   `ℤ¹`. One-dimensional caveat (`RecordLocalityD3.oneD_all_to_all_constant_force`):
   in physical 1D with distance-independent coupling through concentration of matter (complete
   graph), the front reaches all `N` units in `1` tick (`completeGraph_one_tick_certainty_bound`),
   while still paying the full Landauer heat of `N` registrations.
4. **Countermodels:**
   - `countermodel_fair_coin_no_concentration`: at `p = 1/2`, copies carry `0` bits of mutual
     information, the Hoeffding exponent vanishes, and on the explicit uniform product space
     `Fin N → Bool` the majority-vote error stays `≥ 1/2` (averaged over `B`, identically `1/2`)
     for every `N`.
   - `countermodel_native_blank_zero_heat`: with a native blank (`pointMass false`), `N` clean
     copies execute at `0` total heat for every `N`.
   - `countermodel_reversible_cut_no_sharpening`: a reversible (no-merge, bijective) cut with no
     threshold-dependent write accrues `cutTime = 0` at every step, exports zero information about
     `B`, and its macro-record error stays `≥ 1/2` (averaged over `B`, identically `1/2`) at every
     tick `t` and every `N`.
-/

namespace Unification.CertaintyFront

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

/-! ## Section 1: Concentration of a Registered Fact (Hoeffding via Sub-Gaussian MGF) -/

/-- Agreement indicator of a downstream Boolean copy `c` with the registered bit `B`:
`1` if `c = B`, `0` otherwise. -/
def agreementIndicator (B c : Bool) : ℝ :=
  if c = B then 1 else 0

/-- True-bit indicator: `1` if `c = true`, `0` if `c = false`. -/
def trueIndicator (c : Bool) : ℝ :=
  if c then 1 else 0

/-- Empirical mean of real-valued observables `f` over a finite set `s` of downstream units. -/
def empiricalMean {ι Ω : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ s, f i ω) / (s.card : ℝ)

/-- Macro-level majority vote over a finite set `s` of Boolean copies: outputs `true` iff
strictly more than half of the copies in `s` read `true`. -/
def majorityVote {ι Ω : Type*} (s : Finset ι) (copy : ι → Ω → Bool) (ω : Ω) : Bool :=
  decide ((s.card : ℝ) / 2 < ∑ i ∈ s, trueIndicator (copy i ω))

theorem agreementIndicator_mem_Icc (B c : Bool) :
    agreementIndicator B c ∈ Set.Icc (0 : ℝ) 1 := by
  unfold agreementIndicator
  split_ifs <;> norm_num

theorem trueIndicator_add_agreementIndicator_false (c : Bool) :
    trueIndicator c + agreementIndicator false c = 1 := by
  cases c <;> simp [trueIndicator, agreementIndicator]

theorem trueIndicator_eq_agreementIndicator_true (c : Bool) :
    trueIndicator c = agreementIndicator true c := by
  cases c <;> simp [trueIndicator, agreementIndicator]

/-- Whenever the majority vote over `s` disagrees with the registered bit `B` (for either
`B = true` or `B = false`), at most half of the copies in `s` agree with `B`. -/
theorem sum_agreement_le_half_of_majorityVote_ne {ι Ω : Type*} (s : Finset ι)
    (copy : ι → Ω → Bool) (B : Bool) (ω : Ω)
    (hne : majorityVote s copy ω ≠ B) :
    ∑ i ∈ s, agreementIndicator B (copy i ω) ≤ (s.card : ℝ) / 2 := by
  cases B with
  | true =>
    have hfalse : majorityVote s copy ω = false := by
      cases hm : majorityVote s copy ω
      · rfl
      · exact absurd hm hne
    unfold majorityVote at hfalse
    rw [decide_eq_false_iff_not, not_lt] at hfalse
    simpa [trueIndicator_eq_agreementIndicator_true] using hfalse
  | false =>
    have htrue : majorityVote s copy ω = true := by
      cases hm : majorityVote s copy ω
      · exact absurd hm hne
      · rfl
    unfold majorityVote at htrue
    rw [decide_eq_true_iff] at htrue
    have hsum :
        (∑ i ∈ s, trueIndicator (copy i ω)) + ∑ i ∈ s, agreementIndicator false (copy i ω) =
          (s.card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp [trueIndicator_add_agreementIndicator_false]
    linarith

/-- **Core Hoeffding concentration bound (general finite index set `s`):**
If `X : ι → Ω → ℝ` are mutually independent random variables under a probability measure `μ`,
each taking values in `[0, 1]` almost surely with expectation at least `p` (`1 / 2 ≤ p`), then
the probability that their sum is at most `|s| / 2` is bounded by
`exp(-2 |s| (p - 1/2)^2)`.

Proved directly from Mathlib's `hasSubgaussianMGF_of_mem_Icc` (sub-Gaussian parameter
`((1 - 0)/2)^2 = 1/4`) and `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`. -/
theorem hoeffding_agreement_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ)
    (s : Finset ι) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i ∈ s, p ≤ μ[X i]) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 2} ≤
      Real.exp (-2 * (s.card : ℝ) * (p - 1 / 2) ^ 2) := by
  let g : ι → ℝ → ℝ := fun i x => -(x - μ[X i])
  let Z : ι → Ω → ℝ := fun i => g i ∘ X i
  have hIndepZ : iIndepFun Z μ :=
    iIndepFun.comp (β := fun _ => ℝ) (γ := fun _ => ℝ) hIndep g
      (fun _ => (measurable_id.sub_const _).neg)
  have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext
    norm_num
  have hSubG : ∀ i ∈ s, HasSubgaussianMGF (Z i) (1 / 4 : ℝ≥0) μ := by
    intro i hi
    have hpos := hasSubgaussianMGF_of_mem_Icc (hMeas i hi) (hBound i hi)
    rw [hc] at hpos
    have hZeq : Z i = -(fun ω => X i ω - μ[X i]) := by funext ω; rfl
    rw [hZeq]
    exact hpos.neg
  let ε : ℝ := (s.card : ℝ) * (p - 1 / 2)
  have hε : 0 ≤ ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hTail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndepZ
    (c := fun _ => (1 / 4 : ℝ≥0)) hSubG hε
  have hSub : {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 2} ⊆ {ω | ε ≤ ∑ i ∈ s, Z i ω} := by
    intro ω hω
    change ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 2 at hω
    change ε ≤ ∑ i ∈ s, -(X i ω - μ[X i])
    have hmeanSum : (s.card : ℝ) * p ≤ ∑ i ∈ s, μ[X i] := by
      calc
        (s.card : ℝ) * p = ∑ _i ∈ s, p := by simp
        _ ≤ ∑ i ∈ s, μ[X i] := Finset.sum_le_sum hMean
    have hrew : ∑ i ∈ s, -(X i ω - μ[X i]) = (∑ i ∈ s, μ[X i]) - ∑ i ∈ s, X i ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrew]
    dsimp [ε]
    linarith
  have hMono : μ.real {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 2} ≤
      μ.real {ω | ε ≤ ∑ i ∈ s, Z i ω} :=
    measureReal_mono hSub
  refine hMono.trans (hTail.trans_eq ?_)
  congr 1
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  by_cases hcard : s.card = 0
  · simp [ε, hcard]
  · have hcardR : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    dsimp [ε]
    field_simp [hcardR]
    ring

/-- **Empirical-mean Hoeffding bound:** for nonempty `s`, the empirical agreement mean fails to
exceed `1 / 2` with probability at most `exp(-2 |s| (p - 1/2)^2)`. -/
theorem empiricalMean_agreement_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (hIndep : iIndepFun X μ)
    (s : Finset ι) (hs : s.Nonempty) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hMeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hBound : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ i ∈ s, p ≤ μ[X i]) :
    μ.real {ω | empiricalMean s X ω ≤ 1 / 2} ≤
      Real.exp (-2 * (s.card : ℝ) * (p - 1 / 2) ^ 2) := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hset : {ω | empiricalMean s X ω ≤ 1 / 2} = {ω | ∑ i ∈ s, X i ω ≤ (s.card : ℝ) / 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalMean]
    rw [div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact hoeffding_agreement_le hIndep s hp hMeas hBound hMean

/-- **Theorem 1a (`majority_disagree_prob_le`):**
Given a registered bit `B : Bool` and mutually independent downstream Boolean copies `copy` over a
finite set `s` of units, each agreeing with `B` with fidelity at least `p ≥ 1/2`, the majority
macro-observable disagrees with `B` with probability at most `exp(-2 |s| (p - 1/2)^2)`. -/
theorem majority_disagree_prob_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {copy : ι → Ω → Bool} (B : Bool)
    (hIndep : iIndepFun (fun i ω => agreementIndicator B (copy i ω)) μ)
    (s : Finset ι) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hMeas : ∀ i ∈ s, AEMeasurable (fun ω => agreementIndicator B (copy i ω)) μ)
    (hFid : ∀ i ∈ s, p ≤ μ[fun ω => agreementIndicator B (copy i ω)]) :
    μ.real {ω | majorityVote s copy ω ≠ B} ≤
      Real.exp (-2 * (s.card : ℝ) * (p - 1 / 2) ^ 2) := by
  have hSub : {ω | majorityVote s copy ω ≠ B} ⊆
      {ω | ∑ i ∈ s, agreementIndicator B (copy i ω) ≤ (s.card : ℝ) / 2} :=
    fun ω hω => sum_agreement_le_half_of_majorityVote_ne s copy B ω hω
  refine (measureReal_mono hSub).trans ?_
  exact hoeffding_agreement_le hIndep s hp hMeas
    (fun i _ => ae_of_all _ fun ω => agreementIndicator_mem_Icc B (copy i ω)) hFid

/-- **Theorem 1b (`threshold_crossing_certainty_front`):**
Once a threshold crossing fixes the bit `B = ThresholdRecord.threshold θ₀ x`, `N` independent
downstream copies of `B` with fidelity `p > 1/2` produce a macro-majority observable whose:
1. disagreement probability is at most `exp(-2 N (p - 1/2)^2)`;
2. macro-certainty `1 - P(majority ≠ B)` is at least `1 - exp(-2 N (p - 1/2)^2)`. -/
theorem threshold_crossing_certainty_front {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (θ₀ x : ℝ) {N : ℕ}
    {copy : Fin N → Ω → Bool} {p : ℝ} (hp : 1 / 2 < p)
    (hIndep : iIndepFun (fun i ω => agreementIndicator (ThresholdRecord.threshold θ₀ x) (copy i ω)) μ)
    (hMeas : ∀ i : Fin N,
      AEMeasurable (fun ω => agreementIndicator (ThresholdRecord.threshold θ₀ x) (copy i ω)) μ)
    (hFid : ∀ i : Fin N,
      p ≤ μ[fun ω => agreementIndicator (ThresholdRecord.threshold θ₀ x) (copy i ω)]) :
    let B := ThresholdRecord.threshold θ₀ x
    μ.real {ω | majorityVote Finset.univ copy ω ≠ B} ≤ Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ∧
    1 - Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ≤
      1 - μ.real {ω | majorityVote Finset.univ copy ω ≠ B} := by
  dsimp only
  have hErr := majority_disagree_prob_le (ThresholdRecord.threshold θ₀ x) hIndep Finset.univ hp.le
    (fun i _ => hMeas i) (fun i _ => hFid i)
  simp only [Finset.card_univ, Fintype.card_fin] at hErr
  exact ⟨hErr, by linarith⟩

/-- Exponential sharpening of macro-certainty: for any fidelity `p > 1/2`, the Hoeffding error
envelope `exp(-2 N (p - 1/2)^2)` tends to `0` as `N → ∞`, so certainty `1 - exp(...)` tends to `1`. -/
theorem hoeffding_envelope_tendsto_zero {p : ℝ} (hp : 1 / 2 < p) :
    Tendsto (fun N : ℕ => Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => 1 - Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2)) atTop (𝓝 1) := by
  have hc : 0 < 2 * (p - 1 / 2) ^ 2 := by
    have hsub : 0 < p - 1 / 2 := by linarith
    positivity
  have hlin : Tendsto (fun N : ℕ => (2 * (p - 1 / 2) ^ 2) * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun N : ℕ => Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    refine h1.congr fun N => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have h1 : Tendsto (fun N : ℕ => 1 - Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  exact ⟨h0, h1⟩

/-! ## Section 2: Certainty Costs Registrations (No Native Blanks & Paid Ticks) -/

/-- Minimum integer number of independent fidelity-`p` copies needed for the Hoeffding macro-error
envelope `exp(-2 N (p - 1/2)^2)` to reach `ε`:
`N_ε = ⌈log(1 / ε) / (2 (p - 1/2)^2)⌉₊`. -/
def minCopiesForError (p ε : ℝ) : ℕ :=
  ⌈Real.log (1 / ε) / (2 * (p - 1 / 2) ^ 2)⌉₊

/-- Exact threshold characterization of `minCopiesForError`:
for `p > 1/2` and `0 < ε ≤ 1`, `exp(-2 N (p - 1/2)^2) ≤ ε` holds **if and only if**
`minCopiesForError p ε ≤ N`. -/
theorem hoeffding_le_eps_iff_minCopies {p ε : ℝ} (hp : 1 / 2 < p) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (N : ℕ) :
    Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ≤ ε ↔ minCopiesForError p ε ≤ N := by
  have hc : 0 < 2 * (p - 1 / 2) ^ 2 := by
    have hsub : 0 < p - 1 / 2 := by linarith
    positivity
  unfold minCopiesForError
  rw [Nat.ceil_le, div_le_iff₀ hc, ← Real.log_le_log_iff (Real.exp_pos _) hε0, Real.log_exp,
    Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]
  constructor <;> intro h <;> linarith

/-- Real lower bound on `minCopiesForError`: `log(1/ε) / (2 (p - 1/2)^2) ≤ N_ε`. -/
theorem log_div_le_minCopies (p ε : ℝ) :
    Real.log (1 / ε) / (2 * (p - 1 / 2) ^ 2) ≤ (minCopiesForError p ε : ℝ) :=
  Nat.le_ceil _

/-- Reaching `N ≥ minCopiesForError p ε` independent copies guarantees macro-majority error `≤ ε`. -/
theorem majority_error_le_eps_of_ge_minCopies {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {copy : ι → Ω → Bool} (B : Bool)
    (hIndep : iIndepFun (fun i ω => agreementIndicator B (copy i ω)) μ)
    (s : Finset ι) {p ε : ℝ} (hp : 1 / 2 < p) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : minCopiesForError p ε ≤ s.card)
    (hMeas : ∀ i ∈ s, AEMeasurable (fun ω => agreementIndicator B (copy i ω)) μ)
    (hFid : ∀ i ∈ s, p ≤ μ[fun ω => agreementIndicator B (copy i ω)]) :
    μ.real {ω | majorityVote s copy ω ≠ B} ≤ ε := by
  have h1 := majority_disagree_prob_le B hIndep s hp.le hMeas hFid
  have h2 := (hoeffding_le_eps_iff_minCopies hp hε0 hε1 s.card).mpr hN
  exact h1.trans h2

/-- Binary distribution on `Bool` with fidelity `p` (weight `p` on `true`, `1 - p` on `false`). -/
def bernoulliDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Landauer.ProbDist Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_eq_one := by rw [Fintype.sum_bool]; simp

/-- Binary symmetric channel of fidelity `p`: outputs `B` with probability `p` and `!B` with
probability `1 - p`. -/
def bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Bool) : Landauer.ProbDist Bool where
  prob c := if c = B then p else 1 - p
  nonneg c := by split_ifs <;> linarith
  sum_eq_one := by cases B <;> rw [Fintype.sum_bool] <;> simp

/-- Mutual information (in bits) carried by one fidelity-`p` copy of a fair bit `B`:
`I_copy(p) = I(B; Y) / ln 2 = 1 - H_2(p)`. -/
def copyMutualInfoBits (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ThresholdRecord.mutualInformation Landauer.ProbDist.uniformBit (bscChannel p hp0 hp1) /
    Real.log 2

/-- Marginal output distribution of a binary symmetric channel on a fair input bit is uniform. -/
theorem recordMarginal_bsc_uniform (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ThresholdRecord.recordMarginal Landauer.ProbDist.uniformBit (bscChannel p hp0 hp1) =
      Landauer.ProbDist.uniformBit := by
  ext c
  simp only [ThresholdRecord.recordMarginal, Fintype.sum_bool, bscChannel,
    Landauer.ProbDist.uniformBit, Landauer.ProbDist.uniform, Fintype.card_bool]
  cases c <;> norm_num <;> ring

/-- Exact Shannon entropy of a binary symmetric channel output given `B` equals `H(bernoulliDist p)`. -/
theorem shannonEntropy_bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Bool) :
    Landauer.shannonEntropy (bscChannel p hp0 hp1 B) =
      Landauer.shannonEntropy (bernoulliDist p hp0 hp1) := by
  unfold Landauer.shannonEntropy
  cases B <;> simp [bscChannel, bernoulliDist, add_comm]

/-- Exact formula `I_copy(p) = 1 - H(bernoulliDist p) / ln 2` in bits. -/
theorem copyMutualInfoBits_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    copyMutualInfoBits p hp0 hp1 =
      1 - Landauer.shannonEntropy (bernoulliDist p hp0 hp1) / Real.log 2 := by
  have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold copyMutualInfoBits ThresholdRecord.mutualInformation
  rw [recordMarginal_bsc_uniform, Landauer.shannonEntropy_uniformBit]
  simp_rw [shannonEntropy_bscChannel]
  rw [← Finset.sum_mul, Landauer.ProbDist.uniformBit.sum_eq_one, one_mul, sub_div,
    div_self hlogNe]

/-- A fidelity-`1/2` copy carries `0` bits of mutual information about `B`. -/
theorem copyMutualInfoBits_half :
    copyMutualInfoBits (1 / 2) (by norm_num) (by norm_num) = 0 := by
  rw [copyMutualInfoBits_eq]
  have hdist : bernoulliDist (1 / 2) (by norm_num) (by norm_num) = Landauer.ProbDist.uniformBit := by
    ext b
    cases b <;> norm_num [bernoulliDist, Landauer.ProbDist.uniformBit, Landauer.ProbDist.uniform]
  rw [hdist, Landauer.shannonEntropy_uniformBit, div_self (Real.log_pos one_lt_two).ne', sub_self]

/-- A noiseless fidelity-`1` copy carries `1` full bit of mutual information about `B`. -/
theorem copyMutualInfoBits_one :
    copyMutualInfoBits 1 (by norm_num) (by norm_num) = 1 := by
  rw [copyMutualInfoBits_eq]
  have hdist : bernoulliDist 1 (by norm_num) (by norm_num) = Landauer.ProbDist.pointMass true := by
    ext b
    cases b <;> norm_num [bernoulliDist, Landauer.ProbDist.pointMass]
  rw [hdist, Landauer.shannonEntropy_pointMass, zero_div, sub_zero]

/-- Any copy with fidelity `p > 1/2` (`p ≤ 1`) carries strictly positive mutual information
`0 < copyMutualInfoBits p`. -/
theorem copyMutualInfoBits_pos {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    0 < copyMutualInfoBits p (by linarith) hp1 := by
  have hp0 : 0 ≤ p := by linarith
  rw [copyMutualInfoBits_eq]
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices hlt : Landauer.shannonEntropy (bernoulliDist p hp0 hp1) < Real.log 2 by
    have hdiv : Landauer.shannonEntropy (bernoulliDist p hp0 hp1) / Real.log 2 < 1 :=
      (div_lt_one hlogPos).mpr hlt
    linarith
  -- Strict Gibbs / Jensen inequality: `H(bernoulliDist p) < log 2` because `bernoulliDist p ≠ uniform`.
  -- Direct elementary bound using `Real.log_le_sub_one_of_pos`:
  -- for `p = 1`, `H = 0 < log 2`; for `1/2 < p < 1`, use strict `Real.log_lt_sub_one_of_pos`.
  rcases eq_or_lt_of_le hp1 with rfl | hplt1
  · have hdist : bernoulliDist 1 hp0 hp1 = Landauer.ProbDist.pointMass true := by
      ext b; cases b <;> norm_num [bernoulliDist, Landauer.ProbDist.pointMass]
    rw [hdist, Landauer.shannonEntropy_pointMass]
    exact hlogPos
  · have hpPos : 0 < p := by linarith
    have hqPos : 0 < 1 - p := by linarith
    have hne1 : 1 / (2 * p) ≠ 1 := by
      intro heq
      have : 2 * p = 1 := by
        have h2p : 2 * p ≠ 0 := by linarith
        have := (div_eq_one_iff_eq h2p).mp heq
        linarith
      linarith
    have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 / (2 * p)) hne1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (2 * (1 - p)))
    have hmul1 : p * Real.log (1 / (2 * p)) < p * (1 / (2 * p) - 1) :=
      mul_lt_mul_of_pos_left h1 hpPos
    have hmul2 : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
      mul_le_mul_of_nonneg_left h2 hqPos.le
    have hrhs : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
      field_simp [hpPos.ne', hqPos.ne']
      ring
    have hlhs :
        p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) =
          Landauer.shannonEntropy (bernoulliDist p hp0 hp1) - Real.log 2 := by
      unfold Landauer.shannonEntropy
      rw [Fintype.sum_bool]
      simp only [bernoulliDist, ↓reduceIte, Bool.false_eq_true, Real.negMulLog]
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hpPos.ne',
        one_div, Real.log_inv, Real.log_mul two_ne_zero hqPos.ne']
      ring
    linarith

/-- Explicit accounting record for a paid-tick certainty front: `N` downstream registrations
into full registers (no native blanks), each erasing at least `I_copy` bits and advancing local
registration clocks (`TimeFromReversibleWhole.cutTime`) by paid ticks. -/
structure PaidCertaintyFront
    (Omega O M Src Reg : Type*) [Fintype M] [Fintype Src] [Fintype Reg] [DecidableEq Reg]
    (bath : Landauer.ThermalBath) (N : ℕ) (I_copy : ℝ) where
  /-- Reversible whole in which the front runs. -/
  whole : TimeFromReversibleWhole.ReversibleWhole Omega
  /-- Finite cut tracking the front's cumulative paid registrations. -/
  cut : TimeFromReversibleWhole.FiniteCut Omega O M
  /-- Step index at which the `N` copies have been registered. -/
  horizon : ℕ
  /-- Each of the `N` copies is registered into a full register carrying at least `I_copy` bits
  of prior entropy (no native blanks: `RecordRequiresErasure.CleanRecordRun`). -/
  cleanRun : RecordRequiresErasure.CleanRecordRun Src Reg bath N I_copy
  /-- Each of the `N` copies advances the front's cumulative paid registration count (`cutTime`)
  by at least `I_copy` merged bits. -/
  clock_paid_bits : (N : ℝ) * I_copy ≤ TimeFromReversibleWhole.cutTime whole cut horizon
  /-- Explicit tick count of paid registrations recorded across the local clocks. -/
  localClockTicks : ℕ
  /-- Each copy advances the local registration clocks by at least one paid registration tick. -/
  ticks_ge_copies : N ≤ localClockTicks

/-- **Theorem 2 (`certainty_costs_registrations_and_ticks`):**
Suppose a paid certainty front achieves Hoeffding error envelope `exp(-2 N (p - 1/2)^2) ≤ ε`
for fidelity `p > 1/2`, `0 < ε ≤ 1`, and per-copy information `I_copy ≥ 0`. Then:
1. **Minimum registrations:** `minCopiesForError p ε ≤ N`, where
   `minCopiesForError p ε = ⌈log(1/ε) / (2 (p - 1/2)^2)⌉₊`.
2. **Minimum Landauer heat (integer-ceiling form):**
   `(minCopiesForError p ε : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ front.cleanRun.totalHeat`.
3. **Minimum Landauer heat (analytic log-error form):**
   `(Real.log (1 / ε) / (2 * (p - 1 / 2) ^ 2)) * (bath.kT * Real.log 2 * I_copy) ≤
      front.cleanRun.totalHeat`.
4. **Local clock advance (paid ticks & merged bits `cutTime`):**
   `minCopiesForError p ε ≤ front.localClockTicks` and
   `(minCopiesForError p ε : ℝ) * I_copy ≤
      TimeFromReversibleWhole.cutTime front.whole front.cut front.horizon`. -/
theorem certainty_costs_registrations_and_ticks
    {Omega O M Src Reg : Type*} [Fintype M] [Fintype Src] [Fintype Reg] [DecidableEq Reg]
    {bath : Landauer.ThermalBath} {N : ℕ} {I_copy p ε : ℝ}
    (hp : 1 / 2 < p) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hI : 0 ≤ I_copy)
    (front : PaidCertaintyFront Omega O M Src Reg bath N I_copy)
    (hErr : Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ≤ ε) :
    minCopiesForError p ε ≤ N ∧
    (minCopiesForError p ε : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ front.cleanRun.totalHeat ∧
    (Real.log (1 / ε) / (2 * (p - 1 / 2) ^ 2)) * (bath.kT * Real.log 2 * I_copy) ≤
      front.cleanRun.totalHeat ∧
    minCopiesForError p ε ≤ front.localClockTicks ∧
    (minCopiesForError p ε : ℝ) * I_copy ≤
      TimeFromReversibleWhole.cutTime front.whole front.cut front.horizon := by
  have hN : minCopiesForError p ε ≤ N := (hoeffding_le_eps_iff_minCopies hp hε0 hε1 N).mp hErr
  have hNR : (minCopiesForError p ε : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hPriceNonneg : 0 ≤ bath.kT * Real.log 2 * I_copy :=
    mul_nonneg (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le hI
  have hRunHeat : (N : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ front.cleanRun.totalHeat := by
    have h := front.cleanRun.totalHeat_ge.2.2
    linarith
  have hHeatCeil :
      (minCopiesForError p ε : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ front.cleanRun.totalHeat :=
    (mul_le_mul_of_nonneg_right hNR hPriceNonneg).trans hRunHeat
  have hHeatLog :
      (Real.log (1 / ε) / (2 * (p - 1 / 2) ^ 2)) * (bath.kT * Real.log 2 * I_copy) ≤
        front.cleanRun.totalHeat :=
    (mul_le_mul_of_nonneg_right (log_div_le_minCopies p ε) hPriceNonneg).trans hHeatCeil
  have hClockBits :
      (minCopiesForError p ε : ℝ) * I_copy ≤
        TimeFromReversibleWhole.cutTime front.whole front.cut front.horizon :=
    (mul_le_mul_of_nonneg_right hNR hI).trans front.clock_paid_bits
  exact ⟨hN, hHeatCeil, hHeatLog, hN.trans front.ticks_ge_copies, hClockBits⟩

/-- Direct companion for `RecordRequiresErasure.DirectCleanRecordRun` (direct clean overwrite
without a separate reset stroke): reaching `N ≥ minCopiesForError p ε` pays the exact same
Landauer heat floor. -/
theorem certainty_direct_overwrite_heat_floor
    {Src Reg : Type*} [Fintype Src] [Fintype Reg] [DecidableEq Reg]
    {bath : Landauer.ThermalBath} {N : ℕ} {I_copy p ε : ℝ}
    (hp : 1 / 2 < p) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hI : 0 ≤ I_copy)
    (run : RecordRequiresErasure.DirectCleanRecordRun Src Reg bath N I_copy)
    (hErr : Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ≤ ε) :
    (minCopiesForError p ε : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ run.totalHeat := by
  have hN : minCopiesForError p ε ≤ N := (hoeffding_le_eps_iff_minCopies hp hε0 hε1 N).mp hErr
  have hNR : (minCopiesForError p ε : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hPriceNonneg : 0 ≤ bath.kT * Real.log 2 * I_copy :=
    mul_nonneg (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le hI
  have hRunHeat : (N : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ run.totalHeat := by
    have h := run.totalHeat_ge
    linarith
  exact (mul_le_mul_of_nonneg_right hNR hPriceNonneg).trans hRunHeat

/-- Registrar-bridge companion via `TimeFromReversibleWhole.landauer_of_merged_bits`:
any `RecordPrice.FiniteRegistrarRun` erasing at least `N * I_copy` bits while achieving Hoeffding
error `≤ ε` pays at least `minCopiesForError p ε * (k_B T ln 2 * I_copy)` in both `resetHeat`
and `totalHeat`. -/
theorem certainty_registrar_heat_floor {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} {N : ℕ} {I_copy p ε : ℝ}
    (hp : 1 / 2 < p) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hI : 0 ≤ I_copy)
    (R : RecordPrice.FiniteRegistrarRun Cell bath)
    (hErased : (N : ℝ) * I_copy ≤ R.erasedBits)
    (hErr : Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ≤ ε) :
    (minCopiesForError p ε : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ R.resetHeat ∧
    (minCopiesForError p ε : ℝ) * (bath.kT * Real.log 2 * I_copy) ≤ R.totalHeat := by
  have hN : minCopiesForError p ε ≤ N := (hoeffding_le_eps_iff_minCopies hp hε0 hε1 N).mp hErr
  have hNR : (minCopiesForError p ε : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hBits : (minCopiesForError p ε : ℝ) * I_copy ≤ R.erasedBits :=
    (mul_le_mul_of_nonneg_right hNR hI).trans hErased
  have hL := TimeFromReversibleWhole.landauer_of_merged_bits R hBits
  constructor <;> linarith [hL.1, hL.2]

/-! ## Section 3: Geometry of the Front (`ℤ^d` Nearest-Neighbour Ball and 1D All-to-All Variant) -/

/-- `ℓ¹` norm on the integer lattice `ℤ^d` (`Fin d → ℤ`), valued in `ℕ`. -/
def intL1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, (x i).natAbs

/-- `ℓ¹` (Manhattan / nearest-neighbour hop) distance on `ℤ^d`. -/
def intL1Dist {d : ℕ} (x y : Fin d → ℤ) : ℕ :=
  intL1Norm (x - y)

/-- Closed `ℓ^∞` box `[-t, t]^d` on `ℤ^d`. -/
def intLInfBall (d t : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(t : ℤ)) (t : ℤ)

/-- Closed `ℓ¹` ball `{x ∈ ℤ^d | ‖x‖₁ ≤ t}` of radius `t` around the origin. -/
def latticeL1Ball (d t : ℕ) : Finset (Fin d → ℤ) :=
  (intLInfBall d t).filter fun x => intL1Norm x ≤ t

/-- Continuum `d`-dimensional cross-polytope (`ℓ¹` unit ball) volume `c_d = 2^d / d!`. -/
def crossPolytopeVol (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d / (d.factorial : ℝ)

theorem crossPolytopeVol_pos (d : ℕ) : 0 < crossPolytopeVol d := by
  unfold crossPolytopeVol
  positivity

theorem crossPolytopeVol_zero : crossPolytopeVol 0 = 1 := by
  simp [crossPolytopeVol]

theorem crossPolytopeVol_one : crossPolytopeVol 1 = 2 := by
  norm_num [crossPolytopeVol]

theorem crossPolytopeVol_three : crossPolytopeVol 3 = 4 / 3 := by
  norm_num [crossPolytopeVol, Nat.factorial]

theorem intL1Norm_zero (d : ℕ) : intL1Norm (0 : Fin d → ℤ) = 0 := by
  simp [intL1Norm]

theorem intL1Norm_add_le {d : ℕ} (x y : Fin d → ℤ) :
    intL1Norm (x + y) ≤ intL1Norm x + intL1Norm y := by
  unfold intL1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (x i) (y i)

theorem intL1Norm_neg {d : ℕ} (x : Fin d → ℤ) : intL1Norm (-x) = intL1Norm x := by
  simp [intL1Norm]

theorem intL1Norm_le_of_dist {d : ℕ} (x y : Fin d → ℤ) :
    intL1Norm x ≤ intL1Norm y + intL1Dist y x := by
  have hrew : x = y + (-(y - x)) := by abel
  calc
    intL1Norm x = intL1Norm (y + -(y - x)) := by rw [← hrew]
    _ ≤ intL1Norm y + intL1Norm (-(y - x)) := intL1Norm_add_le _ _
    _ = intL1Norm y + intL1Dist y x := by rw [intL1Norm_neg, intL1Dist]

theorem mem_intLInfBall_iff {d t : ℕ} {x : Fin d → ℤ} :
    x ∈ intLInfBall d t ↔ ∀ i : Fin d, (x i).natAbs ≤ t := by
  simp only [intLInfBall, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  omega

theorem mem_latticeL1Ball_iff {d t : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeL1Ball d t ↔ intL1Norm x ≤ t := by
  simp only [latticeL1Ball, Finset.mem_filter, mem_intLInfBall_iff, and_iff_right_iff_imp]
  intro h i
  exact (Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

/-- One-hop-per-tick nearest-neighbour reachability from the origin on `ℤ^d`. -/
def hopReachable (d : ℕ) : ℕ → (Fin d → ℤ) → Prop
  | 0, x => x = 0
  | t + 1, x => hopReachable d t x ∨ ∃ y : Fin d → ℤ, hopReachable d t y ∧ intL1Dist y x = 1

/-- Stepping one nonzero coordinate of `x` by `±1` toward `0` gives a nearest neighbour `y`
with `intL1Dist y x = 1` and `intL1Norm y + 1 = intL1Norm x`. -/
private lemma exists_step_toward_zero {d : ℕ} {x : Fin d → ℤ} (hx : 0 < intL1Norm x) :
    ∃ y : Fin d → ℤ, intL1Dist y x = 1 ∧ intL1Norm y + 1 = intL1Norm x := by
  have hex : ∃ i : Fin d, 0 < (x i).natAbs := by
    by_contra hall
    push Not at hall
    have h0 : intL1Norm x = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨i, hi⟩ := hex
  let step : ℤ := if 0 < x i then x i - 1 else x i + 1
  let y : Fin d → ℤ := Function.update x i step
  have hstep_abs : step.natAbs + 1 = (x i).natAbs := by
    dsimp [step]
    split_ifs <;> omega
  have hdiff_abs : (step - x i).natAbs = 1 := by
    dsimp [step]
    split_ifs <;> omega
  refine ⟨y, ?_, ?_⟩
  · unfold intL1Dist intL1Norm
    rw [← Finset.add_sum_erase Finset.univ (fun j => ((y - x) j).natAbs) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, ((y - x) j).natAbs = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [y, Function.update_of_ne hne]
    rw [hrest, add_zero]
    simpa [y] using hdiff_abs
  · unfold intL1Norm
    rw [← Finset.add_sum_erase Finset.univ (fun j => (y j).natAbs) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => (x j).natAbs) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (y j).natAbs =
        ∑ j ∈ Finset.univ.erase i, (x j).natAbs := by
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp only [y]
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest]
    dsimp only [y]
    rw [Function.update_self]
    omega

/-- **Exact front characterization on `ℤ^d`:**
A lattice site `x ∈ ℤ^d` is reachable from the origin in `t` ticks of nearest-neighbour
one-hop-per-tick registration **if and only if** `x ∈ latticeL1Ball d t` (`‖x‖₁ ≤ t`). -/
theorem hopReachable_iff_mem_latticeL1Ball (d t : ℕ) (x : Fin d → ℤ) :
    hopReachable d t x ↔ x ∈ latticeL1Ball d t := by
  rw [mem_latticeL1Ball_iff]
  induction t generalizing x with
  | zero =>
    constructor
    · rintro rfl
      simp [intL1Norm_zero]
    · intro h
      have h0 : intL1Norm x = 0 := Nat.eq_zero_of_le_zero h
      funext i
      have hi : (x i).natAbs = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)
      exact Int.natAbs_eq_zero.mp hi
  | succ t ih =>
    constructor
    · rintro (hprev | ⟨y, hy, hdist⟩)
      · exact ((ih x).mp hprev).trans (Nat.le_succ t)
      · have hyNorm : intL1Norm y ≤ t := (ih y).mp hy
        have htri := intL1Norm_le_of_dist x y
        omega
    · intro hx
      by_cases hle : intL1Norm x ≤ t
      · exact Or.inl ((ih x).mpr hle)
      · have hpos : 0 < intL1Norm x := by omega
        obtain ⟨y, hdist, hnorm⟩ := exists_step_toward_zero hpos
        refine Or.inr ⟨y, (ih y).mpr (by omega), hdist⟩

/-- `latticeL1Ball d t` is always nonempty (contains the origin `0`). -/
theorem origin_mem_latticeL1Ball (d t : ℕ) : (0 : Fin d → ℤ) ∈ latticeL1Ball d t := by
  rw [mem_latticeL1Ball_iff, intL1Norm_zero]
  exact Nat.zero_le t

/-- Upper cardinality bound on `latticeL1Ball d t`: at most `(2 t + 1)^d` sites. -/
theorem card_latticeL1Ball_le (d t : ℕ) :
    (latticeL1Ball d t).card ≤ (2 * t + 1) ^ d := by
  have hsub : (latticeL1Ball d t).card ≤ (intLInfBall d t).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hbox : (intLInfBall d t).card = (2 * t + 1) ^ d := by
    unfold intLInfBall
    rw [Fintype.card_piFinset]
    have hcardIcc : (Finset.Icc (-(t : ℤ)) (t : ℤ)).card = 2 * t + 1 := by
      rw [Int.card_Icc]
      omega
    simp [hcardIcc]
  rwa [hbox] at hsub

/-- Base dimension `d = 0`: `latticeL1Ball 0 t` has cardinality `1`. -/
theorem card_latticeL1Ball_zero (t : ℕ) : (latticeL1Ball 0 t).card = 1 := by
  have heq : latticeL1Ball 0 t = {0} := by
    ext x
    simp only [mem_latticeL1Ball_iff, Finset.mem_singleton, intL1Norm, Finset.univ_eq_empty,
      Finset.sum_empty, Nat.zero_le, true_iff]
    ext i
    exact Fin.elim0 i
  rw [heq, Finset.card_singleton]

/-- Exact dimensional recurrence for `ℓ¹` lattice ball cardinality:
`|B_1^{d+1}(t)| = |B_1^d(t)| + 2 ∑_{m=0}^{t-1} |B_1^d(m)|`. -/
theorem card_latticeL1Ball_succ (d t : ℕ) :
    (latticeL1Ball (d + 1) t).card =
      (latticeL1Ball d t).card + 2 * ∑ m ∈ Finset.range t, (latticeL1Ball d m).card := by
  -- Slice `latticeL1Ball (d + 1) t` by the last coordinate `k = x (Fin.last d) ∈ [-t, t]`.
  let slice : ℤ → Finset (Fin (d + 1) → ℤ) :=
    fun k => (latticeL1Ball d (t - k.natAbs)).image (fun y => Fin.snoc y k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc (-(t : ℤ)) (t : ℤ)) : Set ℤ) slice := by
    intro k₁ _ k₂ _ hne
    change Disjoint (slice k₁) (slice k₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, hEq⟩
    have hlast := congrFun hEq (Fin.last d)
    simp only [Fin.snoc_last] at hlast
    exact hne hlast.symm
  have hunion : latticeL1Ball (d + 1) t =
      (Finset.Icc (-(t : ℤ)) (t : ℤ)).biUnion slice := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, slice, Finset.mem_image,
      mem_latticeL1Ball_iff]
    constructor
    · intro hx
      let k : ℤ := x (Fin.last d)
      let y : Fin d → ℤ := Fin.init x
      have hsum : intL1Norm x = intL1Norm y + k.natAbs := by
        unfold intL1Norm
        rw [Fin.sum_univ_castSucc]
        rfl
      have hk : k.natAbs ≤ t := by omega
      refine ⟨k, ⟨by omega, by omega⟩, y, ?_, ?_⟩
      · omega
      · exact Fin.snoc_init_self x
    · rintro ⟨k, ⟨hk1, hk2⟩, y, hy, rfl⟩
      have hsum : intL1Norm (Fin.snoc y k) = intL1Norm y + k.natAbs := by
        unfold intL1Norm
        rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum]
      omega
  have hcardSlice : ∀ k : ℤ, (slice k).card = (latticeL1Ball d (t - k.natAbs)).card := by
    intro k
    refine Finset.card_image_of_injective _ fun y₁ y₂ hEq => ?_
    funext i
    have hi := congrFun hEq i.castSucc
    simpa [Fin.snoc_castSucc] using hi
  rw [hunion, Finset.card_biUnion hdisj]
  simp_rw [hcardSlice]
  -- Split `Finset.Icc (-t) t` into `{0}`, `[1, t]`, and `[-t, -1]`.
  have hIcc :
      ∑ k ∈ Finset.Icc (-(t : ℤ)) (t : ℤ), (latticeL1Ball d (t - k.natAbs)).card =
        (latticeL1Ball d t).card + 2 * ∑ m ∈ Finset.range t, (latticeL1Ball d m).card := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ) =
          insert (-((t + 1 : ℕ) : ℤ))
            (insert (((t + 1 : ℕ) : ℤ)) (Finset.Icc (-(t : ℤ)) (t : ℤ))) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hmem1 : -((t + 1 : ℕ) : ℤ) ∉
          insert (((t + 1 : ℕ) : ℤ)) (Finset.Icc (-(t : ℤ)) (t : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hmem2 : (((t + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(t : ℤ)) (t : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      -- Better: direct bijection from `Icc (-t) t` via `k = 0`, `k = j + 1`, `k = -(j + 1)`!
      clear hsplit hmem1 hmem2 ih
      let posPart : Finset ℤ := (Finset.range t.succ).image (fun j : ℕ => ((j + 1 : ℕ) : ℤ))
      let negPart : Finset ℤ := (Finset.range t.succ).image (fun j : ℕ => -((j + 1 : ℕ) : ℤ))
      have hpart : Finset.Icc (-((t + 1 : ℕ) : ℤ)) ((t + 1 : ℕ) : ℤ) =
          insert (0 : ℤ) (posPart ∪ negPart) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, posPart, negPart,
          Finset.mem_image, Finset.mem_range]
        constructor
        · intro hz
          rcases lt_trichotomy z 0 with hneg | rfl | hpos
          · right; right
            refine ⟨z.natAbs - 1, by omega, by omega⟩
          · exact Or.inl rfl
          · right; left
            refine ⟨z.natAbs - 1, by omega, by omega⟩
        · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
      have h0not : (0 : ℤ) ∉ posPart ∪ negPart := by
        simp only [Finset.mem_union, posPart, negPart, Finset.mem_image, Finset.mem_range]
        rintro (⟨j, _, h⟩ | ⟨j, _, h⟩) <;> omega
      have hdisjPN : Disjoint posPart negPart := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [posPart, negPart, Finset.mem_image, Finset.mem_range] at hz1 hz2
        rcases hz1 with ⟨j1, _, rfl⟩
        rcases hz2 with ⟨j2, _, h⟩
        omega
      rw [hpart, Finset.sum_insert h0not, Finset.sum_union hdisjPN]
      have hposSum :
          ∑ k ∈ posPart, (latticeL1Ball d (t + 1 - k.natAbs)).card =
            ∑ m ∈ Finset.range (t + 1), (latticeL1Ball d m).card := by
        rw [Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj (Int.ofNat.inj h))]
        have hrew : ∀ j ∈ Finset.range (t + 1),
            (latticeL1Ball d (t + 1 - (((j + 1 : ℕ) : ℤ)).natAbs)).card =
              (latticeL1Ball d (t + 1 - 1 - j)).card := by
          intro j _
          congr 2
          omega
        rw [Finset.sum_congr rfl hrew]
        exact Finset.sum_range_reflect (fun m => (latticeL1Ball d m).card) (t + 1)
      have hnegSum :
          ∑ k ∈ negPart, (latticeL1Ball d (t + 1 - k.natAbs)).card =
            ∑ m ∈ Finset.range (t + 1), (latticeL1Ball d m).card := by
        rw [Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h)))]
        have hrew : ∀ j ∈ Finset.range (t + 1),
            (latticeL1Ball d (t + 1 - (-((j + 1 : ℕ) : ℤ)).natAbs)).card =
              (latticeL1Ball d (t + 1 - 1 - j)).card := by
          intro j _
          congr 2
          omega
        rw [Finset.sum_congr rfl hrew]
        exact Finset.sum_range_reflect (fun m => (latticeL1Ball d m).card) (t + 1)
      rw [hposSum, hnegSum]
      simp only [Int.natAbs_zero, Nat.sub_zero]
      ring
  exact hIcc

/-- Exact `d = 1` lattice ball cardinality: `|B_1^1(t)| = 2 t + 1`. -/
theorem card_latticeL1Ball_one (t : ℕ) : (latticeL1Ball 1 t).card = 2 * t + 1 := by
  rw [card_latticeL1Ball_succ 0 t]
  simp [card_latticeL1Ball_zero]
  ring

/-- Exact `d = 2` lattice ball cardinality: `|B_1^2(t)| = 2 t^2 + 2 t + 1`. -/
theorem card_latticeL1Ball_two (t : ℕ) : (latticeL1Ball 2 t).card = 2 * t ^ 2 + 2 * t + 1 := by
  rw [card_latticeL1Ball_succ 1 t]
  simp_rw [card_latticeL1Ball_one]
  have hsum : ∑ m ∈ Finset.range t, (2 * m + 1) = t ^ 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hsum]
  ring

/-- Exact `d = 3` lattice ball cardinality (centered octahedral numbers):
`3 * |B_1^3(t)| = 4 t^3 + 6 t^2 + 8 t + 3`. -/
theorem three_mul_card_latticeL1Ball_three (t : ℕ) :
    3 * (latticeL1Ball 3 t).card = 4 * t ^ 3 + 6 * t ^ 2 + 8 * t + 3 := by
  rw [card_latticeL1Ball_succ 2 t]
  simp_rw [card_latticeL1Ball_two]
  have hsum : 3 * ∑ m ∈ Finset.range t, (2 * m ^ 2 + 2 * m + 1) = 2 * t ^ 3 + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  linarith

/-- Elementary trapezoidal inequality on consecutive integers: for all `m, d : ℕ`,
`2 * ((m + 1)^(d + 1) - m^(d + 1)) ≤ (d + 1) * (m^d + (m + 1)^d)`. -/
private lemma two_mul_pow_sub_le (d m : ℕ) :
    2 * (((m + 1 : ℝ) ^ (d + 1)) - (m : ℝ) ^ (d + 1)) ≤
      ((d + 1 : ℕ) : ℝ) * ((m : ℝ) ^ d + (m + 1 : ℝ) ^ d) := by
  have hgeom :
      ((m + 1 : ℝ) ^ (d + 1)) - (m : ℝ) ^ (d + 1) =
        ∑ k ∈ Finset.range (d + 1), (m : ℝ) ^ k * (m + 1 : ℝ) ^ (d - k) := by
    have h := geom_sum₂_mul (m + 1 : ℝ) (m : ℝ) (d + 1)
    have h1 : (m + 1 : ℝ) - (m : ℝ) = 1 := by ring
    rw [h1, mul_one] at h
    rw [← h]
    simp only [Nat.add_sub_cancel]
    rw [← Finset.sum_range_reflect (fun k => (m + 1 : ℝ) ^ k * (m : ℝ) ^ (d - k)) (d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show d + 1 - 1 - k = d - k by omega, show d - (d - k) = k by omega, mul_comm]
  have hrefl :
      ∑ k ∈ Finset.range (d + 1), (m : ℝ) ^ k * (m + 1 : ℝ) ^ (d - k) =
        ∑ k ∈ Finset.range (d + 1), (m : ℝ) ^ (d - k) * (m + 1 : ℝ) ^ k := by
    rw [← Finset.sum_range_reflect (fun k => (m : ℝ) ^ k * (m + 1 : ℝ) ^ (d - k)) (d + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show d + 1 - 1 - k = d - k by omega, show d - (d - k) = k by omega]
  have hdouble :
      2 * (((m + 1 : ℝ) ^ (d + 1)) - (m : ℝ) ^ (d + 1)) =
        ∑ k ∈ Finset.range (d + 1),
          ((m : ℝ) ^ k * (m + 1 : ℝ) ^ (d - k) + (m : ℝ) ^ (d - k) * (m + 1 : ℝ) ^ k) := by
    rw [Finset.sum_add_distrib, ← hrefl, ← hgeom]
    ring
  rw [hdouble]
  calc
    ∑ k ∈ Finset.range (d + 1),
        ((m : ℝ) ^ k * (m + 1 : ℝ) ^ (d - k) + (m : ℝ) ^ (d - k) * (m + 1 : ℝ) ^ k)
      ≤ ∑ _k ∈ Finset.range (d + 1), ((m : ℝ) ^ d + (m + 1 : ℝ) ^ d) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hmle : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
          have h1 : (m : ℝ) ^ k ≤ (m + 1 : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg m) hmle k
          have h2 : (m : ℝ) ^ (d - k) ≤ (m + 1 : ℝ) ^ (d - k) :=
            pow_le_pow_left₀ (Nat.cast_nonneg m) hmle (d - k)
          have hprod : 0 ≤ ((m + 1 : ℝ) ^ k - (m : ℝ) ^ k) *
              ((m + 1 : ℝ) ^ (d - k) - (m : ℝ) ^ (d - k)) :=
            mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
          have hp1 : (m + 1 : ℝ) ^ k * (m + 1 : ℝ) ^ (d - k) = (m + 1 : ℝ) ^ d := by
            rw [← pow_add, show k + (d - k) = d by omega]
          have hp2 : (m : ℝ) ^ k * (m : ℝ) ^ (d - k) = (m : ℝ) ^ d := by
            rw [← pow_add, show k + (d - k) = d by omega]
          nlinarith [hprod, hp1, hp2]
    _ = ((d + 1 : ℕ) : ℝ) * ((m : ℝ) ^ d + (m + 1 : ℝ) ^ d) := by
          simp
          ring

/-- **Exact-constant `ℓ¹` lattice ball cardinality lower bound (all `d, t : ℕ`):**
For every dimension `d : ℕ` and every radius `t : ℕ`,
`crossPolytopeVol d * t^d = (2^d / d!) * t^d ≤ |(latticeL1Ball d t)|`. -/
theorem card_latticeL1Ball_ge (d t : ℕ) :
    crossPolytopeVol d * (t : ℝ) ^ d ≤ ((latticeL1Ball d t).card : ℝ) := by
  induction d generalizing t with
  | zero =>
    rw [crossPolytopeVol_zero, pow_zero, mul_one, card_latticeL1Ball_zero]
    norm_num
  | succ d ih =>
    -- Trapezoidal sum bound: `2 * t^(d+1) ≤ (d+1) * (t^d + 2 * ∑_{m<t} m^d)`.
    have htrap : 2 * (t : ℝ) ^ (d + 1) ≤
        ((d + 1 : ℕ) : ℝ) * ((t : ℝ) ^ d + 2 * ∑ m ∈ Finset.range t, (m : ℝ) ^ d) := by
      induction t with
      | zero =>
        simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero d), mul_zero, Finset.range_zero,
          Finset.sum_empty]
        positivity
      | succ t iht =>
        have hstep := two_mul_pow_sub_le d t
        rw [Finset.sum_range_succ]
        push_cast at iht hstep ⊢
        linarith
    have hrec : ((latticeL1Ball (d + 1) t).card : ℝ) =
        ((latticeL1Ball d t).card : ℝ) +
          2 * ∑ m ∈ Finset.range t, ((latticeL1Ball d m).card : ℝ) := by
      exact_mod_cast card_latticeL1Ball_succ d t
    rw [hrec]
    have hvol_pos : 0 < crossPolytopeVol d := crossPolytopeVol_pos d
    have hvol_step : crossPolytopeVol (d + 1) =
        crossPolytopeVol d * (2 / ((d + 1 : ℕ) : ℝ)) := by
      unfold crossPolytopeVol
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      field_simp [hfac, hd1]
    have hd1pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have hdiv : (2 / ((d + 1 : ℕ) : ℝ)) * (t : ℝ) ^ (d + 1) ≤
        (t : ℝ) ^ d + 2 * ∑ m ∈ Finset.range t, (m : ℝ) ^ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd1pos]
      linarith
    calc
      crossPolytopeVol (d + 1) * (t : ℝ) ^ (d + 1)
          = crossPolytopeVol d * ((2 / ((d + 1 : ℕ) : ℝ)) * (t : ℝ) ^ (d + 1)) := by
              rw [hvol_step, mul_assoc]
      _ ≤ crossPolytopeVol d * ((t : ℝ) ^ d + 2 * ∑ m ∈ Finset.range t, (m : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hdiv hvol_pos.le
      _ = crossPolytopeVol d * (t : ℝ) ^ d +
            2 * ∑ m ∈ Finset.range t, crossPolytopeVol d * (m : ℝ) ^ d := by
            rw [mul_add, ← Finset.mul_sum]
            ring
      _ ≤ ((latticeL1Ball d t).card : ℝ) +
            2 * ∑ m ∈ Finset.range t, ((latticeL1Ball d m).card : ℝ) := by
            refine add_le_add (ih t) ?_
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact Finset.sum_le_sum fun m _ => ih m

/-- **Theorem 3a (`lattice_front_error_le`):**
When copies propagate by nearest-neighbour one-hop-per-tick registration on `ℤ^d`, the copies at
tick `t` fill `latticeL1Ball d t`, and the macro-majority error at tick `t` satisfies
`P(majority ≠ B) ≤ exp(-2 c_d t^d (p - 1/2)^2)` with `c_d = 2^d / d!`. -/
theorem lattice_front_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (d t : ℕ) (B : Bool)
    {copy : (Fin d → ℤ) → Ω → Bool} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hIndep : iIndepFun (fun x ω => agreementIndicator B (copy x ω)) μ)
    (hMeas : ∀ x ∈ latticeL1Ball d t, AEMeasurable (fun ω => agreementIndicator B (copy x ω)) μ)
    (hFid : ∀ x ∈ latticeL1Ball d t, p ≤ μ[fun ω => agreementIndicator B (copy x ω)]) :
    μ.real {ω | majorityVote (latticeL1Ball d t) copy ω ≠ B} ≤
      Real.exp (-2 * crossPolytopeVol d * (t : ℝ) ^ d * (p - 1 / 2) ^ 2) := by
  have h1 := majority_disagree_prob_le B hIndep (latticeL1Ball d t) hp hMeas hFid
  refine h1.trans ?_
  rw [Real.exp_le_exp]
  have hcard := card_latticeL1Ball_ge d t
  have hsq : 0 ≤ 2 * (p - 1 / 2) ^ 2 := by positivity
  nlinarith

/-- **Theorem 3b (`lattice_front_d3_error_le` and `lattice_front_d1_error_le`):**
In `d = 3`, the nearest-neighbour certainty front sharpens cubically as
`exp(-(8/3) t^3 (p - 1/2)^2)`; on nearest-neighbour `ℤ¹`, it sharpens only linearly as
`exp(-4 t (p - 1/2)^2)` (with exact count `2 t + 1`). -/
theorem lattice_front_d3_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (t : ℕ) (B : Bool)
    {copy : (Fin 3 → ℤ) → Ω → Bool} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hIndep : iIndepFun (fun x ω => agreementIndicator B (copy x ω)) μ)
    (hMeas : ∀ x ∈ latticeL1Ball 3 t, AEMeasurable (fun ω => agreementIndicator B (copy x ω)) μ)
    (hFid : ∀ x ∈ latticeL1Ball 3 t, p ≤ μ[fun ω => agreementIndicator B (copy x ω)]) :
    μ.real {ω | majorityVote (latticeL1Ball 3 t) copy ω ≠ B} ≤
      Real.exp (-(8 / 3 : ℝ) * (t : ℝ) ^ 3 * (p - 1 / 2) ^ 2) := by
  have h := lattice_front_error_le 3 t B hp hIndep hMeas hFid
  rw [crossPolytopeVol_three] at h
  convert h using 2
  ring

theorem lattice_front_d1_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (t : ℕ) (B : Bool)
    {copy : (Fin 1 → ℤ) → Ω → Bool} {p : ℝ} (hp : 1 / 2 ≤ p)
    (hIndep : iIndepFun (fun x ω => agreementIndicator B (copy x ω)) μ)
    (hMeas : ∀ x ∈ latticeL1Ball 1 t, AEMeasurable (fun ω => agreementIndicator B (copy x ω)) μ)
    (hFid : ∀ x ∈ latticeL1Ball 1 t, p ≤ μ[fun ω => agreementIndicator B (copy x ω)]) :
    μ.real {ω | majorityVote (latticeL1Ball 1 t) copy ω ≠ B} ≤
      Real.exp (-2 * (2 * (t : ℝ) + 1) * (p - 1 / 2) ^ 2) ∧
    μ.real {ω | majorityVote (latticeL1Ball 1 t) copy ω ≠ B} ≤
      Real.exp (-4 * (t : ℝ) * (p - 1 / 2) ^ 2) := by
  have h1 := majority_disagree_prob_le B hIndep (latticeL1Ball 1 t) hp hMeas hFid
  rw [card_latticeL1Ball_one] at h1
  have h2 := lattice_front_error_le 1 t B hp hIndep hMeas hFid
  rw [crossPolytopeVol_one] at h2
  refine ⟨?_, ?_⟩
  · push_cast at h1
    exact h1
  · convert h2 using 2
    ring

/-- **Quantitative `d = 3` vs `d = 1` sharpening gap:**
1. For every `t ≥ 1`, `|B_1^1(t)| < |B_1^3(t)|` (`2 t + 1 < (4t^3 + 6t^2 + 8t + 3)/3`).
2. For any `p > 1/2`, the ratio of the `d = 3` Hoeffding error bound to the `d = 1` nearest-neighbour
   Hoeffding error bound tends to `0` as `t → ∞`.
3. By `RecordStabilityD3.record_stable_dimension`, `d = 3` is the unique spatial dimension where
   records are both transient and bound-stable. -/
theorem lattice_front_d3_vs_d1 {p : ℝ} (hp : 1 / 2 < p) :
    (∀ t : ℕ, 1 ≤ t → (latticeL1Ball 1 t).card < (latticeL1Ball 3 t).card) ∧
    Tendsto
      (fun t : ℕ =>
        Real.exp (-(8 / 3 : ℝ) * (t : ℝ) ^ 3 * (p - 1 / 2) ^ 2) /
          Real.exp (-2 * (2 * (t : ℝ) + 1) * (p - 1 / 2) ^ 2))
      atTop (𝓝 0) ∧
    (RecordStabilityD3.transient 3 ∧ RecordStabilityD3.boundStable 3) := by
  refine ⟨fun t ht => ?_, ?_, (RecordStabilityD3.record_stable_dimension (d := 3) (by omega)).mpr rfl⟩
  · have h1 := card_latticeL1Ball_one t
    have h3 := three_mul_card_latticeL1Ball_three t
    have hcube : 1 ≤ t ^ 3 := one_le_pow₀ ht
    have hsq : 1 ≤ t ^ 2 := one_le_pow₀ ht
    nlinarith
  · have hδ : 0 < (p - 1 / 2) ^ 2 := by
      have : 0 < p - 1 / 2 := by linarith
      positivity
    have hdiv : ∀ t : ℕ,
        Real.exp (-(8 / 3 : ℝ) * (t : ℝ) ^ 3 * (p - 1 / 2) ^ 2) /
          Real.exp (-2 * (2 * (t : ℝ) + 1) * (p - 1 / 2) ^ 2) =
        Real.exp (-(((8 / 3 : ℝ) * (t : ℝ) ^ 3 - 4 * (t : ℝ) - 2) * (p - 1 / 2) ^ 2)) := by
      intro t
      rw [← Real.exp_sub]
      congr 1
      ring
    simp_rw [hdiv]
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    have hpoly : Tendsto (fun t : ℕ => (8 / 3 : ℝ) * (t : ℝ) ^ 3 - 4 * (t : ℝ) - 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt (max B 0 + 6)
      refine ⟨max N 2, fun t ht => ?_⟩
      have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_right N 2) ht
      have htN : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (le_max_left N 2) ht
      have hsq : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
      have hcube : 4 * (t : ℝ) ≤ (t : ℝ) ^ 3 := by
        calc
          4 * (t : ℝ) ≤ (t : ℝ) ^ 2 * (t : ℝ) := by nlinarith
          _ = (t : ℝ) ^ 3 := by ring
      nlinarith [le_max_left B 0, le_max_right B 0]
    exact hpoly.atTop_mul_const hδ

/-- General one-hop-per-tick reachability from `origin` on any adjacency relation `adj`. -/
def graphReachable {V : Type*} (adj : V → V → Prop) (origin : V) : ℕ → V → Prop
  | 0, v => v = origin
  | t + 1, v => graphReachable adj origin t v ∨ ∃ u : V, graphReachable adj origin t u ∧ adj u v

/-- Complete-graph adjacency on `Fin N`: every unit couples directly to every other unit. -/
def completeGraphAdj {N : ℕ} (u v : Fin N) : Prop :=
  u ≠ v

/-- **1D All-to-All Variant (`completeGraph_reaches_all_in_one_tick`):**
As formalized in `RecordLocalityD3.oneD_all_to_all_constant_force`, 1D matter
couples via `G₁(r) = r` with constant distance-independent force `deriv (radialGreen 1) r = 1`,
yielding an all-to-all (complete graph) coupling rather than nearest-neighbour `ℤ¹`.
On the complete graph on `Fin N`, for every `origin : Fin N` and every tick `t ≥ 1`, the front
reaches **all `N` units in one tick** (`graphReachable completeGraphAdj origin t v` for all `v`). -/
theorem completeGraph_reaches_all_in_one_tick {N : ℕ} (origin : Fin N) :
    (∀ r₁ r₂ : ℝ, deriv (RecordLocalityD3.radialGreen 1) r₁ =
      deriv (RecordLocalityD3.radialGreen 1) r₂) ∧
    (∀ v : Fin N, graphReachable completeGraphAdj origin 1 v) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ v : Fin N, graphReachable completeGraphAdj origin t v) := by
  have h1 : ∀ v : Fin N, graphReachable completeGraphAdj origin 1 v := by
    intro v
    by_cases hv : v = origin
    · exact Or.inl hv
    · exact Or.inr ⟨origin, rfl, Ne.symm hv⟩
  have hge : ∀ t : ℕ, 1 ≤ t → ∀ v : Fin N, graphReachable completeGraphAdj origin t v := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases t with _ | t
      · exact h1
      · intro v
        exact Or.inl (ih (Nat.succ_le_succ (Nat.zero_le t)) v)
  exact ⟨RecordLocalityD3.oneD_all_to_all_constant_force.2, h1, hge⟩

/-- **Complete-graph one-tick certainty and Landauer heat:**
On the all-to-all complete graph on `Fin N`, the front reaches all `N` units at tick `t = 1`,
so macro-error immediately drops to `≤ exp(-2 N (p - 1/2)^2)` in a single tick — yet all-to-all
geometry removes only the spatial propagation bottleneck, NOT the thermodynamic price: registering
all `N` copies into full registers still costs at least `N * k_B T ln 2 * I_copy` of heat. -/
theorem completeGraph_one_tick_certainty_bound
    {Ω Src Reg : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype Src] [Fintype Reg] [DecidableEq Reg]
    {bath : Landauer.ThermalBath} {N : ℕ} (origin : Fin N) (B : Bool)
    {copy : Fin N → Ω → Bool} {p I_copy : ℝ} (hp : 1 / 2 ≤ p)
    (hIndep : iIndepFun (fun i ω => agreementIndicator B (copy i ω)) μ)
    (hMeas : ∀ i : Fin N, AEMeasurable (fun ω => agreementIndicator B (copy i ω)) μ)
    (hFid : ∀ i : Fin N, p ≤ μ[fun ω => agreementIndicator B (copy i ω)])
    (run : RecordRequiresErasure.CleanRecordRun Src Reg bath N I_copy) :
    (∀ v : Fin N, graphReachable completeGraphAdj origin 1 v) ∧
    μ.real {ω | majorityVote Finset.univ copy ω ≠ B} ≤
      Real.exp (-2 * (N : ℝ) * (p - 1 / 2) ^ 2) ∧
    bath.kT * Real.log 2 * (N : ℝ) * I_copy ≤ run.totalHeat := by
  have hErr := majority_disagree_prob_le B hIndep Finset.univ hp
    (fun i _ => hMeas i) (fun i _ => hFid i)
  simp only [Finset.card_univ, Fintype.card_fin] at hErr
  exact ⟨(completeGraph_reaches_all_in_one_tick origin).2.1, hErr, run.totalHeat_ge.2.2⟩

/-! ## Section 4: Countermodels (Scope Boundaries) -/

/-- Fair-coin probability measure on `Bool` (`1/2` on `true`, `1/2` on `false`). -/
def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Uniform i.i.d. fair-coin product measure on `Fin N → Bool`. -/
def fairCoinProductMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N => fairBoolMeasure

instance (N : ℕ) : IsProbabilityMeasure (fairCoinProductMeasure N) := by
  unfold fairCoinProductMeasure
  infer_instance

/-- Bitwise negation involution on `Fin N → Bool`. -/
def flipAll {N : ℕ} : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun ω i := !(ω i)
  invFun ω i := !(ω i)
  left_inv ω := by funext i; simp
  right_inv ω := by funext i; simp

private lemma fairBoolMeasure_singleton (b : Bool) :
    fairBoolMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;>
    simp [fairBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma fairBoolMeasure_not :
    Measure.map (!·) fairBoolMeasure = fairBoolMeasure := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
  have hpre : (!·) ⁻¹' ({b} : Set Bool) = {!b} := by
    ext x
    cases x <;> cases b <;> simp
  rw [hpre, fairBoolMeasure_singleton, fairBoolMeasure_singleton]

private lemma measurePreserving_flipAll (N : ℕ) :
    MeasurePreserving (flipAll (N := N)) (fairCoinProductMeasure N) (fairCoinProductMeasure N) := by
  have hcoord : ∀ i : Fin N, MeasurePreserving (fun b : Bool => !b) fairBoolMeasure fairBoolMeasure :=
    fun _ => ⟨measurable_of_countable _, fairBoolMeasure_not⟩
  have hpi := MeasureTheory.measurePreserving_pi
    (μ := fun _ : Fin N => fairBoolMeasure) (ν := fun _ : Fin N => fairBoolMeasure)
    (f := fun _ : Fin N => fun b : Bool => !b) hcoord
  simpa [flipAll, fairCoinProductMeasure] using hpi

private lemma fairCoin_agreement_integral (N : ℕ) (B : Bool) (i : Fin N) :
    ∫ ω, agreementIndicator B (ω i) ∂fairCoinProductMeasure N = 1 / 2 := by
  have hmp : MeasurePreserving (Function.eval i) (fairCoinProductMeasure N) fairBoolMeasure :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin N => fairBoolMeasure) i
  have hmap : ∫ b, agreementIndicator B b ∂fairBoolMeasure =
      ∫ ω, agreementIndicator B (ω i) ∂fairCoinProductMeasure N := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [← hmap, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, fairBoolMeasure_singleton, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  cases B <;> norm_num [agreementIndicator]

/-- **Countermodel 4a (`countermodel_fair_coin_no_concentration`):**
At fidelity `p = 1 / 2` (copies carry zero information about `B`), concentration fails completely
at EVERY `N : ℕ`:
1. Each copy carries `0` bits of mutual information (`copyMutualInfoBits (1/2) = 0`), and the
   Hoeffding envelope is identically `1` for all `N`.
2. On the explicit uniform i.i.d. fair-coin space `(Fin N → Bool, fairCoinProductMeasure N)`:
   - the coordinate indicators are mutually independent (`iIndepFun`) with exact mean `1 / 2`;
   - averaged over `B ∈ {true, false}`, the majority-vote disagreement probability is **identically
     `1 / 2`** for every `N : ℕ`;
   - for `B = true`, the disagreement probability is **at least `1 / 2`** for every `N : ℕ`
     (and for every odd `N`, the disagreement probability equals **`1 / 2`** for BOTH `B = true`
     and `B = false`). -/
theorem countermodel_fair_coin_no_concentration (N : ℕ) :
    copyMutualInfoBits (1 / 2) (by norm_num) (by norm_num) = 0 ∧
    Real.exp (-2 * (N : ℝ) * ((1 / 2 : ℝ) - 1 / 2) ^ 2) = 1 ∧
    (∀ B : Bool,
      iIndepFun (fun (i : Fin N) (ω : Fin N → Bool) => agreementIndicator B (ω i))
        (fairCoinProductMeasure N) ∧
      ∀ i : Fin N, ∫ ω, agreementIndicator B (ω i) ∂fairCoinProductMeasure N = 1 / 2) ∧
    ((fairCoinProductMeasure N).real {ω | majorityVote Finset.univ (fun i ω => ω i) ω ≠ true} +
      (fairCoinProductMeasure N).real {ω | majorityVote Finset.univ (fun i ω => ω i) ω ≠ false}) / 2 =
      1 / 2 ∧
    (1 / 2 : ℝ) ≤
      (fairCoinProductMeasure N).real {ω | majorityVote Finset.univ (fun i ω => ω i) ω ≠ true} ∧
    (Odd N → ∀ B : Bool,
      (fairCoinProductMeasure N).real {ω | majorityVote Finset.univ (fun i ω => ω i) ω ≠ B} =
        1 / 2) := by
  let μ := fairCoinProductMeasure N
  let maj : (Fin N → Bool) → Bool := majorityVote Finset.univ (fun i ω => ω i)
  have hCompl : {ω | maj ω ≠ false} = {ω | maj ω ≠ true}ᶜ := by
    ext ω
    cases h : maj ω <;> simp
  have hMeasT : MeasurableSet {ω | maj ω ≠ true} := (Set.to_countable _).measurableSet
  have hSumOne : μ.real {ω | maj ω ≠ true} + μ.real {ω | maj ω ≠ false} = 1 := by
    rw [hCompl, probReal_compl_eq_one_sub hMeasT]
    ring
  -- Under `flipAll`, `{ω | maj ω = true}` maps into `{ω | maj ω = false}`.
  have hFlipSum : ∀ ω : Fin N → Bool,
      (∑ i : Fin N, trueIndicator (flipAll ω i)) + (∑ i : Fin N, trueIndicator (ω i)) = (N : ℝ) := by
    intro ω
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin N, trueIndicator (!(ω i)) + trueIndicator (ω i) = 1 := by
      intro i
      cases ω i <;> norm_num [trueIndicator]
    simp [flipAll, hpt]
  have hSubFlip : {ω | maj ω = true} ⊆ flipAll ⁻¹' {ω | maj ω ≠ true} := by
    intro ω hω
    change maj (flipAll ω) ≠ true
    have hgt : (N : ℝ) / 2 < ∑ i : Fin N, trueIndicator (ω i) := by
      simpa [maj, majorityVote] using hω
    have hle : ∑ i : Fin N, trueIndicator (flipAll ω i) ≤ (N : ℝ) / 2 := by
      linarith [hFlipSum ω]
    simp [maj, majorityVote, hle]
  have hEqFlip :
      μ.real (flipAll ⁻¹' {ω | maj ω ≠ true}) = μ.real {ω | maj ω ≠ true} := by
    have hmp := measurePreserving_flipAll N
    rw [Measure.real, Measure.real, hmp.measure_preimage hMeasT.nullMeasurableSet]
  have hLeFlip : μ.real {ω | maj ω ≠ false} ≤ μ.real {ω | maj ω ≠ true} := by
    have hEqSet : {ω | maj ω ≠ false} = {ω | maj ω = true} := by
      ext ω; cases h : maj ω <;> simp
    rw [hEqSet]
    exact (measureReal_mono hSubFlip).trans hEqFlip.le
  have hHalfTrue : (1 / 2 : ℝ) ≤ μ.real {ω | maj ω ≠ true} := by linarith
  refine ⟨copyMutualInfoBits_half, by norm_num, fun B => ⟨?_, fairCoin_agreement_integral N B⟩,
    by linarith, hHalfTrue, fun hOdd B => ?_⟩
  · exact iIndepFun_pi (X := fun (_ : Fin N) (b : Bool) => agreementIndicator B b)
      (fun _ => (measurable_of_countable _).aemeasurable)
  · -- For odd `N`, the integer sum cannot equal `N / 2`, so `flipAll` swaps `{maj = true}` and `{maj = false}`.
    have hNoTie : ∀ ω : Fin N → Bool, (∑ i : Fin N, trueIndicator (ω i)) ≠ (N : ℝ) / 2 := by
      intro ω heq
      have hnat : (∑ i : Fin N, trueIndicator (ω i)) =
          ((Finset.univ.filter (fun i : Fin N => ω i = true)).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        cases ω i <;> simp [trueIndicator]
      rw [hnat] at heq
      rcases hOdd with ⟨k, rfl⟩
      have h2 : 2 * (Finset.univ.filter (fun i : Fin (2 * k + 1) => ω i = true)).card = 2 * k + 1 := by
        have h2R : (2 : ℝ) * ((Finset.univ.filter (fun i : Fin (2 * k + 1) => ω i = true)).card : ℝ) =
            ((2 * k + 1 : ℕ) : ℝ) := by
          push_cast at heq ⊢
          linarith
        exact_mod_cast h2R
      omega
    have hSubFlip2 : {ω | maj ω ≠ true} ⊆ flipAll ⁻¹' {ω | maj ω = true} := by
      intro ω hω
      change maj (flipAll ω) = true
      have hle : ∑ i : Fin N, trueIndicator (ω i) ≤ (N : ℝ) / 2 := by
        have hfalse : maj ω = false := by cases h : maj ω <;> simp_all
        simpa [maj, majorityVote] using hfalse
      have hlt : ∑ i : Fin N, trueIndicator (ω i) < (N : ℝ) / 2 :=
        lt_of_le_of_ne hle (hNoTie ω)
      have hgt : (N : ℝ) / 2 < ∑ i : Fin N, trueIndicator (flipAll ω i) := by
        linarith [hFlipSum ω]
      simp [maj, majorityVote, hgt]
    have hMeasF : MeasurableSet {ω | maj ω = true} := (Set.to_countable _).measurableSet
    have hEqFlip2 :
        μ.real (flipAll ⁻¹' {ω | maj ω = true}) = μ.real {ω | maj ω = true} := by
      have hmp := measurePreserving_flipAll N
      rw [Measure.real, Measure.real, hmp.measure_preimage hMeasF.nullMeasurableSet]
    have hLeFlip2 : μ.real {ω | maj ω ≠ true} ≤ μ.real {ω | maj ω ≠ false} := by
      have hEqSet : {ω | maj ω ≠ false} = {ω | maj ω = true} := by
        ext ω; cases h : maj ω <;> simp
      rw [hEqSet]
      exact (measureReal_mono hSubFlip2).trans hEqFlip2.le
    cases B <;> linarith

/-- **Countermodel 4b (`countermodel_native_blank_zero_heat`):**
If each of `N` downstream registers starts with a native blank (`ProbDist.pointMass blank`), then
copying any source distribution `p : ProbDist Src` via any readout `read : Src → M` into all `N`
registers executes at **zero heat** (`∑ k : Fin N, (w k).heat = 0`), breaking the Landauer price
of certainty. -/
theorem countermodel_native_blank_zero_heat {Src M : Type*} [Fintype Src] [Fintype M]
    [DecidableEq M] (bath : Landauer.ThermalBath) (N : ℕ)
    (p : Landauer.ProbDist Src) (read : Src → M) (blank : M) :
    ∃ w : Fin N → Landauer.ThermodynamicProcess (Ω := Src × M) bath,
      (∀ k : Fin N,
        (w k).initial = p.prod (Landauer.ProbDist.pointMass blank) ∧
        (w k).final = FeedbackBound.codeReadoutJoint p read ∧
        (w k).heat = 0) ∧
      (∑ k : Fin N, (w k).heat) = 0 := by
  obtain ⟨w₀, hInit, hFinal, hZero⟩ :=
    (RecordRequiresErasure.write_free_only_onto_blank bath p
      (Landauer.ProbDist.pointMass blank) read).2.1.mpr ⟨blank, rfl⟩
  refine ⟨fun _ => w₀, fun _ => ⟨hInit, hFinal, hZero⟩, ?_⟩
  simp [hZero]

/-- **Countermodel 4c (`countermodel_reversible_cut_no_sharpening`):**
A reversible (no-merge) cut whose memory update is a bijection `σ : M ≃ M` independent of the
observation (and tracking a subthreshold constant observation `o₀`) makes zero merges, accrues
`cutTime = 0` at every step `t`, yields a record `recordAt` completely independent of the whole
state `w`, and when `N` such reversible non-recording units evolve from independent fair initial
states on `(Fin N → Bool, fairCoinProductMeasure N)` under arbitrary bijections `τ : Fin N → Bool ≃ Bool`,
the macro-majority error at EVERY tick `t` and EVERY `N` stays identically `1/2` averaged over `B`
(and `≥ 1/2` for `B = true`): the macro-record never sharpens. -/
theorem countermodel_reversible_cut_no_sharpening
    {Omega O M : Type*} [Fintype M] [Nonempty M]
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (o₀ : O) (σ : M ≃ M) (m₀ : M) (N : ℕ) (τ : Fin N → Bool ≃ Bool) :
    let C : TimeFromReversibleWhole.FiniteCut Omega O M := ⟨fun _ => o₀, fun m _ => σ m⟩
    (∀ o : O, Function.Bijective (fun m : M => C.u m o)) ∧
    (∀ t : ℕ, TimeFromReversibleWhole.cutTime W C t = 0) ∧
    (∀ t : ℕ, ∀ w₁ w₂ : Omega,
      TimeFromReversibleWhole.recordAt W C m₀ t w₁ =
        TimeFromReversibleWhole.recordAt W C m₀ t w₂) ∧
    (∀ t : ℕ,
      let evolvedCopy : Fin N → (Fin N → Bool) → Bool := fun i ω => (τ i)^[t] (ω i)
      ((fairCoinProductMeasure N).real {ω | majorityVote Finset.univ evolvedCopy ω ≠ true} +
        (fairCoinProductMeasure N).real {ω | majorityVote Finset.univ evolvedCopy ω ≠ false}) / 2 =
        1 / 2 ∧
      (1 / 2 : ℝ) ≤
        (fairCoinProductMeasure N).real {ω | majorityVote Finset.univ evolvedCopy ω ≠ true}) := by
  dsimp only
  let C : TimeFromReversibleWhole.FiniteCut Omega O M := ⟨fun _ => o₀, fun m _ => σ m⟩
  have hBij : ∀ o : O, Function.Bijective (fun m : M => C.u m o) := fun _ => σ.bijective
  have hCutZero : ∀ t : ℕ, TimeFromReversibleWhole.cutTime W C t = 0 := by
    intro t
    have hCardLe : TimeFromReversibleWhole.histCount W C t ≤ 1 := by
      unfold TimeFromReversibleWhole.histCount TimeFromReversibleWhole.realizedHistories
      have hSub : Set.range (TimeFromReversibleWhole.history W C t) ⊆ {fun _ : Fin t => o₀} := by
        rintro _ ⟨w, rfl⟩
        simp only [Set.mem_singleton_iff]
        funext i
        rfl
      calc
        (Set.range (TimeFromReversibleWhole.history W C t)).ncard
            ≤ ({fun _ : Fin t => o₀} : Set (Fin t → O)).ncard :=
              Set.ncard_le_ncard hSub (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    have hM : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := Real.logb_nonneg one_lt_two hM
    unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
    have hlogH : Real.logb 2 (TimeFromReversibleWhole.histCount W C t : ℝ) = 0 := by
      interval_cases h : TimeFromReversibleWhole.histCount W C t <;> simp
    rw [hlogH]
    exact max_eq_left (by linarith)
  have hIndepW : ∀ t : ℕ, ∀ w₁ w₂ : Omega,
      TimeFromReversibleWhole.recordAt W C m₀ t w₁ =
        TimeFromReversibleWhole.recordAt W C m₀ t w₂ := by
    intro t w₁ w₂
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [TimeFromReversibleWhole.recordAt, TimeFromReversibleWhole.foldHistory,
        TimeFromReversibleWhole.prefixHistory_history]
      change σ (TimeFromReversibleWhole.recordAt W C m₀ t w₁) =
        σ (TimeFromReversibleWhole.recordAt W C m₀ t w₂)
      rw [ih]
  refine ⟨hBij, hCutZero, hIndepW, fun t => ?_⟩
  -- Each coordinate bijection `(τ i)^[t]` is a measure-preserving bijection on `fairBoolMeasure`.
  have hbool_mp : ∀ e : Bool ≃ Bool, MeasurePreserving e fairBoolMeasure fairBoolMeasure := by
    intro e
    refine ⟨measurable_of_countable _, ?_⟩
    refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b)]
    have hpre : e ⁻¹' ({b} : Set Bool) = {e.symm b} := by
      ext x
      simp [Equiv.eq_symm_apply]
    rw [hpre, fairBoolMeasure_singleton, fairBoolMeasure_singleton]
  let evolve : (Fin N → Bool) → (Fin N → Bool) := fun ω i => (τ i ^ t) (ω i)
  have hpi_mp : MeasurePreserving evolve (fairCoinProductMeasure N) (fairCoinProductMeasure N) := by
    have hcoord : ∀ i : Fin N, MeasurePreserving ⇑(τ i ^ t) fairBoolMeasure fairBoolMeasure :=
      fun i => hbool_mp (τ i ^ t)
    simpa [evolve, fairCoinProductMeasure] using
      MeasureTheory.measurePreserving_pi
        (μ := fun _ : Fin N => fairBoolMeasure) (ν := fun _ : Fin N => fairBoolMeasure)
        (f := fun i => ⇑(τ i ^ t)) hcoord
  have hevEq : (fun i ω => (τ i)^[t] (ω i)) = (fun i ω => evolve ω i) := by
    funext i ω
    simp [evolve, Equiv.Perm.coe_pow]
  rw [hevEq]
  have hPre : ∀ B : Bool,
      {ω : Fin N → Bool | majorityVote Finset.univ (fun i ω => evolve ω i) ω ≠ B} =
        evolve ⁻¹' {ω : Fin N → Bool | majorityVote Finset.univ (fun i ω => ω i) ω ≠ B} := by
    intro B
    ext ω
    rfl
  have hMeasEq : ∀ B : Bool,
      (fairCoinProductMeasure N).real
          {ω | majorityVote Finset.univ (fun i ω => evolve ω i) ω ≠ B} =
        (fairCoinProductMeasure N).real
          {ω | majorityVote Finset.univ (fun i ω => ω i) ω ≠ B} := by
    intro B
    rw [hPre B, Measure.real, Measure.real,
      hpi_mp.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  rw [hMeasEq true, hMeasEq false]
  have hCounter := countermodel_fair_coin_no_concentration N
  exact ⟨hCounter.2.2.2.1, hCounter.2.2.2.2.1⟩

end

end Unification.CertaintyFront

#print axioms Unification.CertaintyFront.agreementIndicator_mem_Icc
#print axioms Unification.CertaintyFront.trueIndicator_add_agreementIndicator_false
#print axioms Unification.CertaintyFront.trueIndicator_eq_agreementIndicator_true
#print axioms Unification.CertaintyFront.sum_agreement_le_half_of_majorityVote_ne
#print axioms Unification.CertaintyFront.hoeffding_agreement_le
#print axioms Unification.CertaintyFront.empiricalMean_agreement_le
#print axioms Unification.CertaintyFront.majority_disagree_prob_le
#print axioms Unification.CertaintyFront.threshold_crossing_certainty_front
#print axioms Unification.CertaintyFront.hoeffding_envelope_tendsto_zero
#print axioms Unification.CertaintyFront.hoeffding_le_eps_iff_minCopies
#print axioms Unification.CertaintyFront.log_div_le_minCopies
#print axioms Unification.CertaintyFront.majority_error_le_eps_of_ge_minCopies
#print axioms Unification.CertaintyFront.recordMarginal_bsc_uniform
#print axioms Unification.CertaintyFront.shannonEntropy_bscChannel
#print axioms Unification.CertaintyFront.copyMutualInfoBits_eq
#print axioms Unification.CertaintyFront.copyMutualInfoBits_half
#print axioms Unification.CertaintyFront.copyMutualInfoBits_one
#print axioms Unification.CertaintyFront.copyMutualInfoBits_pos
#print axioms Unification.CertaintyFront.certainty_costs_registrations_and_ticks
#print axioms Unification.CertaintyFront.certainty_direct_overwrite_heat_floor
#print axioms Unification.CertaintyFront.certainty_registrar_heat_floor
#print axioms Unification.CertaintyFront.crossPolytopeVol_pos
#print axioms Unification.CertaintyFront.crossPolytopeVol_zero
#print axioms Unification.CertaintyFront.crossPolytopeVol_one
#print axioms Unification.CertaintyFront.crossPolytopeVol_three
#print axioms Unification.CertaintyFront.intL1Norm_zero
#print axioms Unification.CertaintyFront.intL1Norm_add_le
#print axioms Unification.CertaintyFront.intL1Norm_neg
#print axioms Unification.CertaintyFront.intL1Norm_le_of_dist
#print axioms Unification.CertaintyFront.mem_intLInfBall_iff
#print axioms Unification.CertaintyFront.mem_latticeL1Ball_iff
#print axioms Unification.CertaintyFront.hopReachable_iff_mem_latticeL1Ball
#print axioms Unification.CertaintyFront.origin_mem_latticeL1Ball
#print axioms Unification.CertaintyFront.card_latticeL1Ball_le
#print axioms Unification.CertaintyFront.card_latticeL1Ball_zero
#print axioms Unification.CertaintyFront.card_latticeL1Ball_succ
#print axioms Unification.CertaintyFront.card_latticeL1Ball_one
#print axioms Unification.CertaintyFront.card_latticeL1Ball_two
#print axioms Unification.CertaintyFront.three_mul_card_latticeL1Ball_three
#print axioms Unification.CertaintyFront.card_latticeL1Ball_ge
#print axioms Unification.CertaintyFront.lattice_front_error_le
#print axioms Unification.CertaintyFront.lattice_front_d3_error_le
#print axioms Unification.CertaintyFront.lattice_front_d1_error_le
#print axioms Unification.CertaintyFront.lattice_front_d3_vs_d1
#print axioms Unification.CertaintyFront.completeGraph_reaches_all_in_one_tick
#print axioms Unification.CertaintyFront.completeGraph_one_tick_certainty_bound
#print axioms Unification.CertaintyFront.countermodel_fair_coin_no_concentration
#print axioms Unification.CertaintyFront.countermodel_native_blank_zero_heat
#print axioms Unification.CertaintyFront.countermodel_reversible_cut_no_sharpening
