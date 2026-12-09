import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.Compact
import Unification.BitFromIt.FiniteLifts

/-!
# The Dimensionality Ladder: Proof Trace < Clocked Model < Unclocked Continuous System

Formal companion to *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics*.

This module formalises a strict three-rung dimensionality ladder separating three
mathematical classes of state spaces:

1. **Proof trace** (`FiniteTrace k := List (Fin k)`): finite words over a finite alphabet.
   The type of all traces is countable.
2. **Clocked model** (`ClockedState N := Fin N → ℝ`, `ClockedModel N`, or
   `EuclideanSpace ℝ (Fin N)`): a finite-dimensional real state space advancing by a
   discrete step map. Any finite run of `T` steps is a point of a finite-dimensional
   space of dimension `(T + 1) * N`, and any set of states reachable by continuous
   parameterisation from `ℝᵖ` is the continuous image of a `σ`-compact space.
3. **Unclocked continuous system** (`UnclockedStateSpace E`): a state space modelled as
   an infinite-dimensional real normed (or Banach) space `E`. Two concrete Banach-space
   instances are supplied:
   - `FiniteLifts.l2` (`ℓ²(ℕ, ℝ)`, reusing `Unification.BitFromIt.FiniteLifts`);
   - `DelayHistory τ := C(Set.Icc (-τ) 0, ℝ)` for `τ > 0`, the continuous initial-history
     space of a delay system, proved infinite-dimensional here by linear independence of
     the monomials `t ↦ tⁿ` (a real polynomial vanishing on `[-τ, 0]` is zero).

## Modelling Premises (Scope and Fidelity)

The three models above are **modelling premises**, not theorems proved inside Lean:
identifying mathematical proof structures with finite words over a finite alphabet,
large language models with clocked finite-dimensional (or finitely parameterised
continuous) state spaces, and biological systems with infinite-dimensional continuous
state spaces are external modelling choices of the paper. What is proved unconditionally
in Lean is the mathematical separation among the three classes of spaces once those
modelling premises are adopted.

## Strongest Literature Objection (Not Formalised Here)

Global attractors of dissipative autonomous delay differential equations are
finite-dimensional (Mallet-Paret 1976; Hale 1988). The ladder proved in this module is
about **state spaces and reachable sets**, not attractor dimension. Whether a driven,
open biological system possesses a finite-dimensional attractor is a premise of the
paper and is not settled here.

## Main Results

- **L1 (`L1_trace_lt_clocked`)**: For every `k : ℕ`, every `N ≥ 1`, and *every* encoding
  `enc : FiniteTrace k → ClockedState N` (with no continuity or linearity restriction),
  `Set.range enc` is countable, meagre, has dense complement, has Lebesgue measure zero,
  and is not surjective. Thus no proof-trace encoding represents the state space of a
  clocked model of width `N ≥ 1`.
- **L2 (`L2_clocked_lt_unclocked`, `L2_clocked_lt_l2`, `L2_clocked_lt_delayHistory`)**:
  Reusing `FiniteLifts` T5 (`isMeagre_range_of_continuous_sigmaCompact`,
  `not_surjective_of_continuous_sigmaCompact`), for every infinite-dimensional real Banach
  space `E` (including `FiniteLifts.l2` and `DelayHistory τ` for `τ > 0`), every
  continuous finite-parameter map `f : (Fin p → ℝ) → E` (and every countable union of
  such families) has meagre image, dense complement, and fails to be surjective. In
  addition, there is no injective linear map `E →ₗ[ℝ] ClockedState N`
  (`no_injective_linearMap_to_clocked`).
- **L3 (`dimension_ladder`)**: Headline conjunction packaging L1, L2 (general Banach
  space plus both concrete instances `l2` and `DelayHistory τ`), and `FiniteLifts` T2
  (finite stages match every finite set of continuous linear readouts within any `ε > 0`
  while their union remains meagre) — together with the analogous finite-readout
  indistinguishability of dense countable trace encodings inside `ClockedState N`
  (`exists_trace_encoding_matching_clocked_readouts`).
-/

namespace Unification.BitFromIt.DimensionLadder

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

/-! ## Section 1: The Three Modelling Premises -/

/-! ### Rung 1: Proof Traces (Modelling Premise) -/

/-- **Modelling premise (Rung 1 — Proof trace):** a proof trace over a `k`-symbol
finite alphabet is a finite word `List (Fin k)`. -/
abbrev FiniteTrace (k : ℕ) : Type := List (Fin k)

/-- The set of all finite proof traces over any finite alphabet `Fin k` is countable. -/
theorem countable_finiteTrace (k : ℕ) : Countable (FiniteTrace k) :=
  inferInstance

/-! ### Rung 2: Clocked Finite-Dimensional Models (Modelling Premise) -/

/-- **Modelling premise (Rung 2 — Clocked model state space):** the instantaneous
state of a clocked model (such as a discrete-tick neural network or transformer) of
width `N` is a vector in `ℝᴺ = Fin N → ℝ`. -/
abbrev ClockedState (N : ℕ) : Type := Fin N → ℝ

/-- **Modelling premise (Rung 2 — Clocked model):** a finite-dimensional state space
`ClockedState N` equipped with any single-tick step map `step`. -/
structure ClockedModel (N : ℕ) where
  /-- One discrete clock tick on `ℝᴺ`. -/
  step : ClockedState N → ClockedState N

/-- The state reached by a clocked model after `T` ticks from initial state `s₀`. -/
def ClockedModel.run {N : ℕ} (M : ClockedModel N) (s₀ : ClockedState N) (T : ℕ) :
    ClockedState N :=
  M.step^[T] s₀

/-- A `T`-step run of a clocked model of width `N`, recorded as the `(T + 1)`-tuple of
states at ticks `0, 1, …, T`. -/
def ClockedModel.trajectory {N : ℕ} (M : ClockedModel N) (s₀ : ClockedState N) (T : ℕ) :
    Fin (T + 1) → ClockedState N :=
  fun t => M.run s₀ t.val

/-- The space of `T`-step trajectories of a width-`N` clocked model is finite-dimensional. -/
theorem clockedModel_trajectory_finiteDimensional (N T : ℕ) :
    FiniteDimensional ℝ (Fin (T + 1) → ClockedState N) :=
  inferInstance

/-- The real vector-space dimension of the `T`-step trajectory space of a width-`N`
clocked model is `(T + 1) * N`. -/
theorem clockedModel_trajectory_finrank (N T : ℕ) :
    Module.finrank ℝ (Fin (T + 1) → ClockedState N) = (T + 1) * N := by
  rw [Module.finrank_pi_fintype]
  simp [ClockedState]

/-- Euclidean clocked state space `EuclideanSpace ℝ (Fin N)` is also finite-dimensional. -/
theorem euclideanClocked_finiteDimensional (N : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin N)) :=
  inferInstance

/-- If the step map of a clocked model is continuous, then its `T`-step evolution map
`s₀ ↦ M.run s₀ T` is continuous for every `T : ℕ`. -/
theorem clockedModel_continuous_run {N : ℕ} (M : ClockedModel N)
    (hstep : Continuous M.step) (T : ℕ) :
    Continuous (fun s₀ => M.run s₀ T) := by
  induction T with
  | zero => exact continuous_id
  | succ t ih =>
    have hcomp : (fun s₀ => M.run s₀ (t + 1)) = M.step ∘ (fun s₀ => M.run s₀ t) := by
      funext s₀
      exact Function.iterate_succ_apply' M.step t s₀
    rw [hcomp]
    exact hstep.comp ih

/-- States of a target space `E` reachable via a `p`-parameter map `embed : ℝᵖ → E`. -/
def ReachableFromParams {p : ℕ} {E : Type*} (embed : (Fin p → ℝ) → E) : Set E :=
  Set.range embed

/-- Every continuous `p`-parameter map from `ℝᵖ` into a topological space `E` has
`σ`-compact image (since `Fin p → ℝ` is `σ`-compact). -/
theorem isSigmaCompact_reachableFromParams {p : ℕ} {E : Type*} [TopologicalSpace E]
    {embed : (Fin p → ℝ) → E} (hembed : Continuous embed) :
    IsSigmaCompact (ReachableFromParams embed) :=
  isSigmaCompact_range hembed

/-! ### Rung 3: Unclocked Continuous Systems (Modelling Premise) -/

/-- **Modelling premise (Rung 3 — Unclocked continuous system):** the state space of an
unclocked continuous system is an infinite-dimensional real normed space `E`. -/
structure UnclockedStateSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  /-- The state space is not finite-dimensional over `ℝ`. -/
  infiniteDimensional : ¬ FiniteDimensional ℝ E

/-- **Instance 1 of Rung 3:** `ℓ²(ℕ, ℝ)` (`FiniteLifts.l2`) is an infinite-dimensional
real Banach space (reusing `FiniteLifts.not_finiteDimensional_l2`). -/
theorem unclockedStateSpace_l2 : UnclockedStateSpace FiniteLifts.l2 :=
  ⟨FiniteLifts.not_finiteDimensional_l2⟩

/-- **Instance 2 of Rung 3 (Delay history space):** the real Banach space
`C(Set.Icc (-τ) 0, ℝ)` of continuous functions on the delay window `[-τ, 0]`, equipped
with the supremum norm. -/
abbrev DelayHistory (τ : ℝ) : Type := C(Set.Icc (-τ) 0, ℝ)

/-- The `n`-th monomial `t ↦ tⁿ` viewed as a continuous history on `[-τ, 0]`. -/
def monomialHistory (τ : ℝ) (n : ℕ) : DelayHistory τ :=
  ⟨fun t => (t.1 : ℝ) ^ n, by fun_prop⟩

/-- A real polynomial that vanishes at every point of a nondegenerate interval `[-τ, 0]`
(`τ > 0`) is the zero polynomial. -/
theorem polynomial_eq_zero_of_vanishes_on_Icc {τ : ℝ} (hτ : 0 < τ) (P : Polynomial ℝ)
    (hP : ∀ x ∈ Set.Icc (-τ) 0, Polynomial.eval x P = 0) :
    P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : (Set.Icc (-τ) 0).Infinite := Set.Icc_infinite (by linarith)
  exact hinf.mono fun x hx => hP x hx

/-- The monomials `t ↦ tⁿ` (`n : ℕ`) are linearly independent over `ℝ` in the delay
history space `C(Set.Icc (-τ) 0, ℝ)` for every `τ > 0`. -/
theorem linearIndependent_monomialHistory {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (monomialHistory τ) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let P : Polynomial ℝ := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j
  have hvanish : ∀ x ∈ Set.Icc (-τ) 0, Polynomial.eval x P = 0 := by
    intro x hx
    have heval : (∑ j ∈ s, c j • monomialHistory τ j) ⟨x, hx⟩ = 0 := by
      rw [hc]
      rfl
    have hsum :
        (∑ j ∈ s, c j • monomialHistory τ j) ⟨x, hx⟩ =
          ∑ j ∈ s, c j * x ^ j := by
      simp [monomialHistory, ContinuousMap.coe_sum, Finset.sum_apply]
    rw [hsum] at heval
    change (Polynomial.evalRingHom x) (∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j) = 0
    rw [map_sum]
    simpa [Polynomial.coe_evalRingHom] using heval
  have hP0 : P = 0 := polynomial_eq_zero_of_vanishes_on_Icc hτ P hvanish
  have hcoeff : P.coeff i = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hPi : P.coeff i = c i := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hni
      exact absurd hi hni
  linarith

/-- For every positive delay `τ > 0`, the delay history space `C(Set.Icc (-τ) 0, ℝ)` is
infinite-dimensional over `ℝ` (proved via linear independence of the monomials). -/
theorem not_finiteDimensional_delayHistory {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ (DelayHistory τ) := by
  intro hfin
  have hge : Cardinal.aleph0 ≤ Module.rank ℝ (DelayHistory τ) := by
    simpa [Cardinal.mk_nat] using (linearIndependent_monomialHistory hτ).cardinal_lift_le_rank
  have hlt : Module.rank ℝ (DelayHistory τ) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℝ (DelayHistory τ)
  exact not_lt_of_ge hge hlt

/-- For every `τ > 0`, `DelayHistory τ` satisfies `UnclockedStateSpace`. -/
theorem unclockedStateSpace_delayHistory {τ : ℝ} (hτ : 0 < τ) :
    UnclockedStateSpace (DelayHistory τ) :=
  ⟨not_finiteDimensional_delayHistory hτ⟩

/-! ## Section 2: L1 — Proof Trace < Clocked Model -/

/-- Every singleton `{x}` in `ClockedState N` (`N ≥ 1`) is nowhere dense. -/
theorem isNowhereDense_singleton_clocked {N : ℕ} (hN : 1 ≤ N) (x : ClockedState N) :
    IsNowhereDense ({x} : Set (ClockedState N)) := by
  change interior (closure ({x} : Set (ClockedState N))) = ∅
  rw [isClosed_singleton.closure_eq]
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨y, hy⟩
  have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  rw [hyx] at hy
  rcases Metric.isOpen_iff.mp isOpen_interior x hy with ⟨r, hr, hball⟩
  let i0 : Fin N := ⟨0, hN⟩
  let z : ClockedState N := Function.update x i0 (x i0 + r / 2)
  have hdist : dist z x < r := by
    rw [dist_pi_lt_iff hr]
    intro j
    by_cases hj : j = i0
    · subst hj
      simp only [z, Function.update_self, Real.dist_eq, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · simp only [z, Function.update_of_ne hj, dist_self]
      exact hr
  have hz_eq : z = x := Set.mem_singleton_iff.mp (interior_subset (hball (Metric.mem_ball.mpr hdist)))
  have hcoord : z i0 = x i0 := congrFun hz_eq i0
  simp only [z, Function.update_self] at hcoord
  linarith

/-- Every countable subset of `ClockedState N` (`N ≥ 1`) is meagre. -/
theorem isMeagre_of_countable_clocked {N : ℕ} (hN : 1 ≤ N) {s : Set (ClockedState N)}
    (hs : s.Countable) :
    IsMeagre s := by
  have hunion : s = ⋃ x ∈ s, ({x} : Set (ClockedState N)) := by
    ext y
    simp
  rw [hunion]
  exact isMeagre_biUnion hs fun x _ => (isNowhereDense_singleton_clocked hN x).isMeagre

/-- Every countable subset of `ClockedState N` (`N ≥ 1`) has Lebesgue measure zero. -/
theorem volume_eq_zero_of_countable_clocked {N : ℕ} (hN : 1 ≤ N) {s : Set (ClockedState N)}
    (hs : s.Countable) :
    MeasureTheory.volume s = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact hs.measure_zero MeasureTheory.volume

/-- Any map from finite traces `FiniteTrace k` into `ClockedState N` has countable range. -/
theorem trace_range_countable (k N : ℕ) (enc : FiniteTrace k → ClockedState N) :
    (Set.range enc).Countable :=
  Set.countable_range enc

/-- Any map from finite traces into `ClockedState N` (`N ≥ 1`) has meagre range. -/
theorem trace_range_isMeagre {k N : ℕ} (hN : 1 ≤ N) (enc : FiniteTrace k → ClockedState N) :
    IsMeagre (Set.range enc) :=
  isMeagre_of_countable_clocked hN (trace_range_countable k N enc)

/-- Any map from finite traces into `ClockedState N` (`N ≥ 1`) has measure-zero range. -/
theorem trace_range_measure_zero {k N : ℕ} (hN : 1 ≤ N)
    (enc : FiniteTrace k → ClockedState N) :
    MeasureTheory.volume (Set.range enc) = 0 :=
  volume_eq_zero_of_countable_clocked hN (trace_range_countable k N enc)

/-- No map from finite traces into `ClockedState N` (`N ≥ 1`) is surjective, regardless
of the encoding. -/
theorem trace_not_surjective_clocked {k N : ℕ} (hN : 1 ≤ N)
    (enc : FiniteTrace k → ClockedState N) :
    ¬ Function.Surjective enc := by
  intro hsurj
  have hmeagre : IsMeagre (Set.univ : Set (ClockedState N)) := by
    rw [← hsurj.range_eq]
    exact trace_range_isMeagre hN enc
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre

/-- **L1 (Trace < Clocked):** For every alphabet size `k`, every clocked state width
`N ≥ 1`, and *every* encoding `enc : FiniteTrace k → ClockedState N` (without continuity
or linearity hypotheses), the image `Set.range enc` is countable, meagre, has dense
complement, has Lebesgue measure zero, and fails to cover `ClockedState N`. -/
theorem L1_trace_lt_clocked {k N : ℕ} (hN : 1 ≤ N) (enc : FiniteTrace k → ClockedState N) :
    (Set.range enc).Countable ∧
    IsMeagre (Set.range enc) ∧
    Dense (Set.range enc)ᶜ ∧
    MeasureTheory.volume (Set.range enc) = 0 ∧
    ¬ Function.Surjective enc :=
  ⟨trace_range_countable k N enc,
   trace_range_isMeagre hN enc,
   dense_of_mem_residual (trace_range_isMeagre hN enc),
   trace_range_measure_zero hN enc,
   trace_not_surjective_clocked hN enc⟩

/-- **Epicycle property at Rung 1 → Rung 2:** For every nonempty alphabet (`k ≥ 1`) and
clocked width `N ≥ 1`, there exists an encoding `enc : FiniteTrace k → ClockedState N`
whose range matches every finite collection of continuous linear readouts of any clocked
state within any `ε > 0`, while still being meagre, measure zero, and non-surjective. -/
theorem exists_trace_encoding_matching_clocked_readouts {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    ∃ enc : FiniteTrace k → ClockedState N,
      (∀ (x : ClockedState N) (ε : ℝ), 0 < ε →
        ∀ (Φ : Finset (ClockedState N →L[ℝ] ℝ)),
          ∃ w : FiniteTrace k, ∀ φ ∈ Φ, |φ x - φ (enc w)| < ε) ∧
      IsMeagre (Set.range enc) ∧
      MeasureTheory.volume (Set.range enc) = 0 ∧
      ¬ Function.Surjective enc := by
  rcases TopologicalSpace.exists_countable_dense (ClockedState N) with ⟨D, hD_count, hD_dense⟩
  have hD_nonempty : D.Nonempty := hD_dense.nonempty
  rcases hD_count.exists_eq_range hD_nonempty with ⟨g, hg⟩
  let a0 : Fin k := ⟨0, hk⟩
  let enc : FiniteTrace k → ClockedState N := fun w => g w.length
  have hrange : Set.range enc = D := by
    rw [hg]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.length, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨List.replicate n a0, by simp [enc]⟩
  have hdense : Dense (Set.range enc) := hrange ▸ hD_dense
  refine ⟨enc, ?_, trace_range_isMeagre hN enc, trace_range_measure_zero hN enc,
    trace_not_surjective_clocked hN enc⟩
  intro x ε hε Φ
  rcases FiniteLifts.exists_mem_matching_readouts_of_dense hdense x hε Φ with
    ⟨y, ⟨w, rfl⟩, hmatch⟩
  exact ⟨w, fun φ hφ => by simpa only [Real.norm_eq_abs] using hmatch φ hφ⟩

/-! ## Section 3: L2 — Clocked Model < Unclocked Continuous System -/

/-- Any continuous map from a `p`-parameter space `ℝᵖ` into an infinite-dimensional real
normed space `E` has meagre image (reusing `FiniteLifts.isMeagre_range_of_continuous_sigmaCompact`). -/
theorem clocked_param_range_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ} {f : (Fin p → ℝ) → E} (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  FiniteLifts.isMeagre_range_of_continuous_sigmaCompact hinf hf

/-- Any continuous map from Euclidean space `EuclideanSpace ℝ (Fin p)` into an
infinite-dimensional real normed space `E` has meagre image. -/
theorem clocked_euclidean_range_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → E}
    (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  FiniteLifts.isMeagre_range_of_continuous_sigmaCompact hinf hf

/-- No continuous map from `ℝᵖ` surjects onto an infinite-dimensional real Banach space `E`
(reusing `FiniteLifts.not_surjective_of_continuous_sigmaCompact`). -/
theorem clocked_param_not_surjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ} {f : (Fin p → ℝ) → E} (hf : Continuous f) :
    ¬ Function.Surjective f :=
  FiniteLifts.not_surjective_of_continuous_sigmaCompact hinf hf

/-- For any clocked model `M` of width `N` with continuous step map, any horizon `T`, and
any continuous embedding `embed : ClockedState N → E` into an infinite-dimensional real
normed space `E`, the set of states reachable after `T` steps is meagre in `E`. -/
theorem clocked_run_range_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {N : ℕ} (M : ClockedModel N)
    (hstep : Continuous M.step) (T : ℕ)
    {embed : ClockedState N → E} (hembed : Continuous embed) :
    IsMeagre (Set.range fun s₀ => embed (M.run s₀ T)) :=
  clocked_param_range_isMeagre hinf (hembed.comp (clockedModel_continuous_run M hstep T))

/-- Even a countable union of continuous finite-parameter families `f m : ℝ^{p m} → E`
(e.g., varying parameter count or step horizon) remains meagre in any infinite-dimensional
real normed space `E`. -/
theorem clocked_all_runs_iUnion_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ → ℕ} {f : ∀ m, (Fin (p m) → ℝ) → E}
    (hf : ∀ m, Continuous (f m)) :
    IsMeagre (⋃ m : ℕ, Set.range (f m)) :=
  isMeagre_iUnion fun m => clocked_param_range_isMeagre hinf (hf m)

/-- **Linear obstruction:** No infinite-dimensional real vector space `E` admits an
injective `ℝ`-linear map into a finite-dimensional clocked state space `ClockedState N`. -/
theorem no_injective_linearMap_to_clocked {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (N : ℕ) (L : E →ₗ[ℝ] ClockedState N) :
    ¬ Function.Injective L := by
  intro hinj
  exact hinf (Module.Finite.of_injective L hinj)

/-- **L2 (Clocked < Unclocked — General):** In any infinite-dimensional real Banach
space `E`:
1. every continuous finite-parameter map `f : (Fin p → ℝ) → E` has meagre image, dense
   complement, and fails to be surjective;
2. every countable family of continuous finite-parameter maps `f m : (Fin (p m) → ℝ) → E`
   has meagre union with dense complement; and
3. no linear map `L : E →ₗ[ℝ] ClockedState N` is injective. -/
theorem L2_clocked_lt_unclocked {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    (∀ (p : ℕ) (f : (Fin p → ℝ) → E), Continuous f →
      IsMeagre (Set.range f) ∧ Dense (Set.range f)ᶜ ∧ ¬ Function.Surjective f) ∧
    (∀ (p : ℕ → ℕ) (f : ∀ m, (Fin (p m) → ℝ) → E), (∀ m, Continuous (f m)) →
      IsMeagre (⋃ m : ℕ, Set.range (f m)) ∧ Dense (⋃ m : ℕ, Set.range (f m))ᶜ) ∧
    (∀ (N : ℕ) (L : E →ₗ[ℝ] ClockedState N), ¬ Function.Injective L) :=
  ⟨fun _ _ hf =>
     ⟨clocked_param_range_isMeagre hinf hf,
      FiniteLifts.dense_compl_range_of_continuous_sigmaCompact hinf hf,
      clocked_param_not_surjective hinf hf⟩,
   fun _ _ hf =>
     ⟨clocked_all_runs_iUnion_isMeagre hinf hf,
      dense_of_mem_residual (clocked_all_runs_iUnion_isMeagre hinf hf)⟩,
   fun N L => no_injective_linearMap_to_clocked hinf N L⟩

/-- **L2 instantiated on `ℓ²(ℕ, ℝ)` (`FiniteLifts.l2`).** -/
theorem L2_clocked_lt_l2 :
    (∀ (p : ℕ) (f : (Fin p → ℝ) → FiniteLifts.l2), Continuous f →
      IsMeagre (Set.range f) ∧ Dense (Set.range f)ᶜ ∧ ¬ Function.Surjective f) ∧
    (∀ (p : ℕ → ℕ) (f : ∀ m, (Fin (p m) → ℝ) → FiniteLifts.l2), (∀ m, Continuous (f m)) →
      IsMeagre (⋃ m : ℕ, Set.range (f m)) ∧ Dense (⋃ m : ℕ, Set.range (f m))ᶜ) ∧
    (∀ (N : ℕ) (L : FiniteLifts.l2 →ₗ[ℝ] ClockedState N), ¬ Function.Injective L) :=
  L2_clocked_lt_unclocked FiniteLifts.not_finiteDimensional_l2

/-- **L2 instantiated on the delay history space `C(Set.Icc (-τ) 0, ℝ)` (`τ > 0`).** -/
theorem L2_clocked_lt_delayHistory {τ : ℝ} (hτ : 0 < τ) :
    (∀ (p : ℕ) (f : (Fin p → ℝ) → DelayHistory τ), Continuous f →
      IsMeagre (Set.range f) ∧ Dense (Set.range f)ᶜ ∧ ¬ Function.Surjective f) ∧
    (∀ (p : ℕ → ℕ) (f : ∀ m, (Fin (p m) → ℝ) → DelayHistory τ), (∀ m, Continuous (f m)) →
      IsMeagre (⋃ m : ℕ, Set.range (f m)) ∧ Dense (⋃ m : ℕ, Set.range (f m))ᶜ) ∧
    (∀ (N : ℕ) (L : DelayHistory τ →ₗ[ℝ] ClockedState N), ¬ Function.Injective L) :=
  L2_clocked_lt_unclocked (not_finiteDimensional_delayHistory hτ)

/-! ## Section 4: L3 — The Dimension Ladder Headline -/

/-- **L3 (`dimension_ladder`):** Headline conjunction uniting L1 (proof trace < clocked
model), L2 (clocked model < unclocked continuous system, for any infinite-dimensional
real Banach space `E` together with both concrete instances `FiniteLifts.l2` and
`DelayHistory τ` for `τ > 0`), and `FiniteLifts` T2 (finite lift stages in `l2` match
every finite collection of continuous linear readouts within arbitrary `ε > 0` while
their union remains meagre, and trace encodings similarly match every finite collection
of continuous linear readouts in `ClockedState N` while remaining meagre and measure
zero).

Each lower rung can agree with the higher on any finite set of continuous linear
readouts within arbitrary positive tolerance, and still covers a meagre (and at Rung 1,
measure-zero) subset of the higher space. -/
theorem dimension_ladder {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) {τ : ℝ} (hτ : 0 < τ) :
    -- (L1) Proof trace < Clocked model (arbitrary encoding)
    (∀ (k N : ℕ), 1 ≤ N → ∀ (enc : FiniteTrace k → ClockedState N),
      (Set.range enc).Countable ∧
      IsMeagre (Set.range enc) ∧
      Dense (Set.range enc)ᶜ ∧
      MeasureTheory.volume (Set.range enc) = 0 ∧
      ¬ Function.Surjective enc) ∧
    -- (L2) Clocked model < Unclocked continuous system (general E + l2 + DelayHistory τ)
    ((∀ (p : ℕ) (f : (Fin p → ℝ) → E), Continuous f →
        IsMeagre (Set.range f) ∧ Dense (Set.range f)ᶜ ∧ ¬ Function.Surjective f) ∧
     (∀ (p : ℕ → ℕ) (f : ∀ m, (Fin (p m) → ℝ) → E), (∀ m, Continuous (f m)) →
        IsMeagre (⋃ m : ℕ, Set.range (f m)) ∧ Dense (⋃ m : ℕ, Set.range (f m))ᶜ) ∧
     (∀ (N : ℕ) (L : E →ₗ[ℝ] ClockedState N), ¬ Function.Injective L) ∧
     UnclockedStateSpace FiniteLifts.l2 ∧
     UnclockedStateSpace (DelayHistory τ)) ∧
    -- (T2 / Epicycle) Finite-readout agreement alongside meagreness at both steps
    ((∀ (x : FiniteLifts.l2) (ε : ℝ), 0 < ε → ∀ (Φ : Finset (FiniteLifts.l2 →L[ℝ] ℝ)),
        ∃ n : ℕ, ∃ y ∈ FiniteLifts.finiteStage n, ∀ φ ∈ Φ, |φ x - φ y| < ε) ∧
     IsMeagre FiniteLifts.finiteLiftUnion ∧
     (∀ (k N : ℕ), 1 ≤ k → 1 ≤ N →
       ∃ enc : FiniteTrace k → ClockedState N,
         (∀ (x : ClockedState N) (ε : ℝ), 0 < ε →
           ∀ (Φ : Finset (ClockedState N →L[ℝ] ℝ)),
             ∃ w : FiniteTrace k, ∀ φ ∈ Φ, |φ x - φ (enc w)| < ε) ∧
         IsMeagre (Set.range enc) ∧
         MeasureTheory.volume (Set.range enc) = 0 ∧
         ¬ Function.Surjective enc)) :=
  ⟨fun _ _ hN enc => L1_trace_lt_clocked hN enc,
   ⟨(L2_clocked_lt_unclocked hinf).1,
    (L2_clocked_lt_unclocked hinf).2.1,
    (L2_clocked_lt_unclocked hinf).2.2,
    unclockedStateSpace_l2,
    unclockedStateSpace_delayHistory hτ⟩,
   ⟨fun x _ hε Φ => FiniteLifts.finite_stage_matches_readouts x hε Φ,
    FiniteLifts.isMeagre_finiteLiftUnion,
    fun _ _ hk hN => exists_trace_encoding_matching_clocked_readouts hk hN⟩⟩

end Unification.BitFromIt.DimensionLadder

#print axioms Unification.BitFromIt.DimensionLadder.L1_trace_lt_clocked
#print axioms Unification.BitFromIt.DimensionLadder.L2_clocked_lt_unclocked
#print axioms Unification.BitFromIt.DimensionLadder.L2_clocked_lt_l2
#print axioms Unification.BitFromIt.DimensionLadder.L2_clocked_lt_delayHistory
#print axioms Unification.BitFromIt.DimensionLadder.dimension_ladder
