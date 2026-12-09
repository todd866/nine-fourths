import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UrysohnsLemma
import Unification.BitFromIt.CouplingSpace
import Unification.BitFromIt.FiniteLifts

/-!
# The Dimensionality Ladder (v2): Category Scope, Finite-Precision Reversal, and Metric-Entropy Order

Formal companion to *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics*.

This module formalises two complementary layers for comparing three classes of state spaces:
1. **Proof traces** (`FiniteTrace k := List (Fin k)`): finite words over a finite alphabet.
2. **Clocked models** (`ClockedState N := Fin N → ℝ`, `ClockedModel N`, or
   `EuclideanSpace ℝ (Fin N)`): a finite-dimensional real state space advancing by discrete ticks.
3. **Continuum / infinite-dimensional state spaces** (`E` with `¬ FiniteDimensional ℝ E`,
   derived structurally from non-gridded coupling on a compact Hausdorff infinite continuum `K`
   via `Unification.BitFromIt.CouplingSpace` — giving `C(K, ℝ)`, in particular the delay-history
   space `DelayHistory τ := C(Set.Icc (-τ) 0, ℝ)` and `C(SpatialPatch d a b, ℝ)` — together with
   `FiniteLifts.l2 := ℓ²(ℕ, ℝ)`).

## Part A: Category / Measure Separation and Its Exact Scope (Fidelity Fixes 1–6)

- **L1 (`L1_trace_lt_clocked`) and finite-precision reversal (`L1_reverses_finitePrecision`):**
  For exact real-valued activations (`ClockedState N = Fin N → ℝ`, `N ≥ 1`), *every* encoding
  `enc : FiniteTrace k → ClockedState N` has countable, meagre, Lebesgue-measure-zero range with
  dense complement and fails to be surjective. However, `L1` depends crucially on exact real
  coordinates: under finite precision (`Fin N → Fin B`, `B ≥ 1`, `k ≥ 1`), the state space is
  finite and admits a surjective map from `FiniteTrace k` (`L1_reverses_finitePrecision`), so
  the cardinality, discrete-topology category, and counting-measure comparisons reverse.
- **L2 (`isMeagre_of_sigmaCompact`, `single_trajectory_isMeagre`, `L2_clocked_lt_unclocked`,
  `dimension_ladder_category`, `L2_not_cardinal`, `infiniteDimensional_iff_no_linear_injection`):**
  In any infinite-dimensional real normed space `E`, every `σ`-compact subset is meagre
  (`isMeagre_of_sigmaCompact`). In particular, every single continuous trajectory `γ : ℝ → E`
  has meagre range (`single_trajectory_isMeagre`). **Baire category therefore does not separate
  a brain's continuous orbit from a transformer's trajectory** (both are continuous images of
  `σ`-compact parameter domains and hence meagre in `E`). In a Banach space `E`, every continuous
  finite-parameter map `f : (Fin p → ℝ) → E` has meagre range, dense complement, and is not
  surjective, and every countable union of such maps has meagre union, dense complement, and
  satisfies `(⋃ m, Set.range (f m)) ≠ Set.univ`. Unlike L1, L2 is not a cardinality gap:
  `L2_not_cardinal` exhibits continuous `f : (Fin p → ℝ) → l2` with uncountable range for
  every `p ≥ 1`. Linear non-embeddability into `ClockedState N` is not an independent conclusion
  but is equivalent to `¬ FiniteDimensional ℝ E` (`infiniteDimensional_iff_no_linear_injection`).

## Part B: One Unified Order for the Whole Ladder — Metric Entropy (`sepCount` as `ε → 0⁺`)

Category and cardinality do not form one transitive order across all three rungs and fail under
finite precision. Metric entropy — measured uniformly across all three rungs by the `ε`-separated
count `sepCount S ε` (maximum size of a finite `F ⊆ S` with pairwise distances `> ε`, tightly
sandwiched with `ε`-covering numbers via `sepCount_le_cover_card` and
`exists_closedBall_cover_of_isCompact`) — puts the whole ladder in **one strict order as
`ε → 0⁺`**:

1. **Rung 1 (bounded-length proof traces):** `boundedTraces k L = {w : FiniteTrace k | w.length ≤ L}`
   has at most `k ^ (L + 1)` distinct points (for `k ≥ 2`), so for *every* metric space `X`,
   *every* encoding `enc : FiniteTrace k → X`, and *every* `ε : ℝ`,
   `sepCount (enc '' boundedTraces k L) ε ≤ k ^ (L + 1)` — **constant, independent of `ε`**
   (`trace_sepCount_le`).
2. **Rung 2 (clocked model in a bounded subset of `ℝᴺ`):** for any bounded `B ⊆ ClockedState N`
   (say `B ⊆ Metric.closedBall x₁ R`, `R > 0`), `sepCount B ε ≤ (3 * R / ε) ^ N` for all
   `0 < ε ≤ R` (`clocked_closedBall_sepCount_le`, `clocked_bounded_sepCount_le`) — **polynomial
   in `1 / ε` of degree `N`**. If `B` contains a closed ball of radius `r > 0`, then
   `(r / ε) ^ N < sepCount B ε` for all `ε > 0` (`clocked_closedBall_sepCount_gt`).
3. **Rung 3 (compact Hilbert cubes in `C(K, ℝ)` and `ℓ²`):**
   - In `FiniteLifts.l2`: `hilbertCubeL2 := {x | ∀ i, |x i| ≤ 1 / (i + 1)}` is compact
     (`isCompact_hilbertCubeL2`) and contains explicit `ε`-separated families of size
     `2 ^ ⌊1 / (2 * ε)⌋` (`exists_epsSeparated_hilbertCubeL2`), beating every polynomial
     `(C / ε) ^ N` (`hilbertCubeL2_superpolynomial`).
   - In `C(K, ℝ)` for **any** compact Hausdorff space `K` with `Infinite K` (instantiated on
     `DelayHistory τ = C(DelayWindow τ, ℝ)` and `C(SpatialPatch d a b, ℝ)`): disjointly supported
     Urysohn bumps build an explicit compact Hilbert cube `hilbertCubeC K ⊆ C(K, ℝ)`
     (`isCompact_hilbertCubeC`) with `ε`-separated families of size `2 ^ ⌊1 / (2 * ε)⌋`
     (`exists_epsSeparated_hilbertCubeC`), beating every polynomial `(C / ε) ^ N`
     (`hilbertCubeC_superpolynomial`).
4. **Headline (`metric_entropy_ladder`) and link to `CouplingSpace`
   (`upper_rung_from_continuum_coupling`, `upper_rung_from_delay_coupling`,
   `upper_rung_from_spatial_coupling`):**
   There exists `ε₀ > 0` such that for all `0 < ε < ε₀`, the three `ε`-separated counts are
   strictly ordered (`trace < clocked < top rung`), and the top rung beats every fixed `M : ℕ`
   and `C > 0`. Coupling spread over a non-gridded continuum `K` (`CouplingSpace`) forces the
   state space `C(K, ℝ)` containing `hilbertCubeC K`, so the upper rung is **derived**, not
   assumed.

## Finite Precision as the Honest Record-Side Regime

Finite precision (or a cosmological operation/storage cap, cf.
`Unification.BitFromIt.MeasurabilityHorizon.LloydResourceBound`) is the honest record-side
regime: it **caps `ε` from below** at some hardware or physical resolution floor `ε_min > 0`.
Above a fixed floor `ε ≥ ε_min`, the asymptotic regime `ε → 0⁺` is cut off, every compact set
has a finite `ε_min`-separated count, and on a finite discrete grid `Fin N → Fin B` the L1
comparison reverses (`L1_reverses_finitePrecision`). Metric entropy compares the scaling laws
as resolution `ε` is refined; finite precision limits how far down in `ε` any physical record
can probe.

## Modelling Premises and Strongest Literature Objection

Identifying mathematical proofs with finite words, clocked models/LLMs with bounded regions of
`ℝᴺ`, and living/unclocked systems with non-gridded continuum coupling over `K` are external
**modelling premises**, not theorems proved in Lean. Per Mallet-Paret (1976) and Hale (1988),
global attractors of dissipative autonomous delay equations have finite Hausdorff dimension
inside the infinite-dimensional ambient history space `C([-τ, 0], ℝ)`: dissipation erodes the
active set into a finite-dimensional record, whereas this module derives the ambient state space
and its compact subsets' metric-entropy scaling without an attractor-dimension theorem.

## Epicycle Guard (Hypothesis Growth Report vs. v1)

- **Removed:** the circular wrapper `structure UnclockedStateSpace` (whose sole field was
  `¬ FiniteDimensional ℝ E`) and its tautological conjuncts in the old headline; the overstated
  "represents" claim for L1; and the restated linear-injection conjunct in L2 (replaced by the
  explicit equivalence `infiniteDimensional_iff_no_linear_injection`).
- **Hypotheses added for the unified metric-entropy order:**
  1. On Rung 1: trace length cap `L : ℕ` and alphabet size `k ≥ 2` (needed for `∑_{j≤L} k^j ≤ k^{L+1}`).
  2. On Rung 2: boundedness of the clocked state region `B ⊆ Metric.closedBall x₁ R` (needed for
     the upper bound `(3R / ε)^N`), plus an interior ball `Metric.closedBall x₀ r ⊆ B` with `r > 0`
     and `N ≥ 1` (needed for the strict lower separation `Rung 1 < Rung 2`).
  3. On Rung 3: compact Hausdorff `K` with `Infinite K` and a `StrictlyPositiveCoupling K`
     (derived structurally from `CouplingSpace`, replacing the circular `UnclockedStateSpace`
     premise), or the explicit compact cube `hilbertCubeL2 ⊆ l2`.
- **What is forbidden:** no bounded-length trace encoding grows with `1 / ε`; no bounded region
  of `ℝᴺ` exceeds polynomial degree `N` in `1 / ε`; no finite sample grid on `K` determines a
  strictly positive coupling functional; and no fixed degree `M` polynomial in `1 / ε` bounds the
  `ε`-separated count of `hilbertCubeC K` or `hilbertCubeL2` as `ε → 0⁺`.
- **What is NOT claimed:** Baire category does not separate single trajectories
  (`single_trajectory_isMeagre`); finite precision caps `ε` from below and reverses L1
  (`L1_reverses_finitePrecision`); attractor dimension (D2) for dissipative PDEs/DDEs is not
  proved here.
-/

namespace Unification.BitFromIt.DimensionLadder

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

/-! ## Section 1: State Spaces (Rung 1 Traces, Rung 2 Clocked Models, Rung 3 Continuum Spaces) -/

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
width `N` is a vector in `ℝᴺ = Fin N → ℝ` equipped with the standard `L^∞` product metric. -/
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

/-! ### Rung 3: Delay History Space (Derived from Non-Gridded Coupling, No Circular Wrapper) -/

/-- **Delay history space:** the real Banach space `C(Set.Icc (-τ) 0, ℝ)` of continuous
functions on the delay window `[-τ, 0]`, equipped with the supremum norm. Definitionally
identical to `C(CouplingSpace.DelayWindow τ, ℝ)`. -/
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

/-! ## Section 2: L1 (Exact `ℝ` Activations) and Finite-Precision Reversal -/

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

/-- **L1 (Trace < Exact-Real Clocked State):** For every alphabet size `k`, every clocked
state width `N ≥ 1`, and *every* encoding `enc : FiniteTrace k → ClockedState N` (without
continuity or linearity hypotheses), the image `Set.range enc` is countable, meagre, has
dense complement, has Lebesgue measure zero, and fails to cover `ClockedState N`.

Scope caveat: this separation relies on exact real coordinates `ℝᴺ`; under finite precision
`Fin N → Fin B` it reverses (`L1_reverses_finitePrecision`). -/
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

/-- **Finite-precision reversal of L1:** When each of the `N` clocked coordinates is stored
at finite precision `Fin B` (`B ≥ 1`, e.g. `B = 2^32` floats), the clocked state space
`Fin N → Fin B` is finite and nonempty, and for any nonempty trace alphabet (`k ≥ 1`) there
exists a surjective encoding `enc : FiniteTrace k → (Fin N → Fin B)`. In the discrete
topology its range is `Set.univ` (neither meagre nor null under counting measure), so
cardinality/category cannot separate traces from finite-precision clocked models; use the
metric-entropy order (`metric_entropy_ladder`) instead. -/
theorem L1_reverses_finitePrecision {k N B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) :
    Finite (Fin N → Fin B) ∧
    ∃ enc : FiniteTrace k → (Fin N → Fin B), Function.Surjective enc := by
  refine ⟨inferInstance, ?_⟩
  have hne : Nonempty (Fin N → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
  let e : (Fin N → Fin B) ≃ Fin (Fintype.card (Fin N → Fin B)) :=
    Fintype.equivFin (Fin N → Fin B)
  have hM : 0 < Fintype.card (Fin N → Fin B) := Fintype.card_pos
  let a0 : Fin k := ⟨0, hk⟩
  refine ⟨fun w => e.symm ⟨w.length % Fintype.card (Fin N → Fin B), Nat.mod_lt _ hM⟩, ?_⟩
  intro y
  refine ⟨List.replicate (e y).val a0, ?_⟩
  have hlt : (e y).val < Fintype.card (Fin N → Fin B) := (e y).isLt
  have hmod : (List.replicate (e y).val a0).length % Fintype.card (Fin N → Fin B) = (e y).val := by
    rw [List.length_replicate, Nat.mod_eq_of_lt hlt]
  have hfin : (⟨(List.replicate (e y).val a0).length % Fintype.card (Fin N → Fin B),
      Nat.mod_lt _ hM⟩ : Fin (Fintype.card (Fin N → Fin B))) = e y :=
    Fin.ext hmod
  dsimp only
  rw [hfin, Equiv.symm_apply_apply]

/-- **Epicycle property at Rung 1 → Rung 2 (exact `ℝ`):** For every nonempty alphabet (`k ≥ 1`)
and clocked width `N ≥ 1`, there exists an encoding `enc : FiniteTrace k → ClockedState N`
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

/-! ## Section 3: L2 — `σ`-Compact Meagreness, Single-Trajectory Scope, and Linear Equivalence -/

/-- Every `σ`-compact subset of an infinite-dimensional real normed space `E` is meagre
(via Riesz's theorem: every compact subset is nowhere dense). -/
theorem isMeagre_of_sigmaCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {s : Set E} (hs : IsSigmaCompact s) :
    IsMeagre s :=
  FiniteLifts.isSigmaCompact_isMeagre_of_infiniteDimensional hinf hs

/-- **Scope limitation of Baire category:** Every single continuous trajectory `γ : ℝ → E`
in an infinite-dimensional real normed space `E` has meagre image (because `ℝ` is `σ`-compact,
so `Set.range γ` is `σ`-compact).

Baire category therefore **does not separate a brain's orbit from a transformer's trajectory**:
any single continuous curve in `E` satisfies the exact same meagreness predicate that L2
applies to continuous images of `ℝᵖ`. -/
theorem single_trajectory_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {γ : ℝ → E} (hγ : Continuous γ) :
    IsMeagre (Set.range γ) :=
  isMeagre_of_sigmaCompact hinf (isSigmaCompact_range hγ)

/-- Any continuous map from a `p`-parameter space `ℝᵖ` into an infinite-dimensional real
normed space `E` has meagre image (derived from `isMeagre_of_sigmaCompact`). -/
theorem clocked_param_range_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ} {f : (Fin p → ℝ) → E} (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  isMeagre_of_sigmaCompact hinf (isSigmaCompact_range hf)

/-- Any continuous map from Euclidean space `EuclideanSpace ℝ (Fin p)` into an
infinite-dimensional real normed space `E` has meagre image (derived from
`isMeagre_of_sigmaCompact`). -/
theorem clocked_euclidean_range_isMeagre {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → E}
    (hf : Continuous f) :
    IsMeagre (Set.range f) :=
  isMeagre_of_sigmaCompact hinf (isSigmaCompact_range hf)

/-- No continuous map from `ℝᵖ` surjects onto an infinite-dimensional real Banach space `E`. -/
theorem clocked_param_not_surjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) {p : ℕ} {f : (Fin p → ℝ) → E} (hf : Continuous f) :
    ¬ Function.Surjective f := by
  intro hsurj
  have hmeagre : IsMeagre (Set.univ : Set E) := by
    rw [← hsurj.range_eq]
    exact clocked_param_range_isMeagre hinf hf
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hmeagre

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

/-- **Linear-embedding equivalence (replaces the restated conjunct in L2):**
An `ℝ`-vector space `E` is infinite-dimensional if and only if no `ℝ`-linear map
`L : E →ₗ[ℝ] ClockedState N` is injective. -/
theorem infiniteDimensional_iff_no_linear_injection {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ¬ FiniteDimensional ℝ E ↔
      ∀ N, ∀ L : E →ₗ[ℝ] ClockedState N, ¬ Function.Injective L := by
  constructor
  · intro hinf N L hinj
    exact hinf (Module.Finite.of_injective L hinj)
  · intro hno hfin
    let b := Module.finBasis ℝ E
    exact hno (Module.finrank ℝ E) b.equivFun.toLinearMap b.equivFun.injective

/-- Forward direction of `infiniteDimensional_iff_no_linear_injection`. -/
theorem no_injective_linearMap_to_clocked {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hinf : ¬ FiniteDimensional ℝ E) (N : ℕ) (L : E →ₗ[ℝ] ClockedState N) :
    ¬ Function.Injective L :=
  infiniteDimensional_iff_no_linear_injection.mp hinf N L

/-- Transparent abbreviation for the L2 Baire-category statement on a real normed space `E`:
every continuous finite-parameter map has meagre range, dense complement, and is not
surjective; and every countable union of such maps has meagre union, dense complement,
and satisfies `(⋃ m, Set.range (f m)) ≠ Set.univ`.

Note: this is a Baire-category property of `σ`-compact images and does **not** separate
single continuous trajectories (`single_trajectory_isMeagre`). -/
abbrev L2CategoryStatement (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  (∀ (p : ℕ) (f : (Fin p → ℝ) → E), Continuous f →
    IsMeagre (Set.range f) ∧ Dense (Set.range f)ᶜ ∧ ¬ Function.Surjective f) ∧
  (∀ (p : ℕ → ℕ) (f : ∀ m, (Fin (p m) → ℝ) → E), (∀ m, Continuous (f m)) →
    IsMeagre (⋃ m : ℕ, Set.range (f m)) ∧
    Dense (⋃ m : ℕ, Set.range (f m))ᶜ ∧
    (⋃ m : ℕ, Set.range (f m)) ≠ Set.univ)

/-- **L2 (Baire-category form — General Banach space `E`):** In any infinite-dimensional
real Banach space `E`:
1. every continuous finite-parameter map `f : (Fin p → ℝ) → E` has meagre image, dense
   complement, and fails to be surjective;
2. every countable family of continuous finite-parameter maps `f m : (Fin (p m) → ℝ) → E`
   has meagre union, dense complement, and `⋃ m, Set.range (f m) ≠ Set.univ`.

Both clauses are consequences of `isMeagre_of_sigmaCompact` (and apply equally to any single
continuous trajectory `γ : ℝ → E`, see `single_trajectory_isMeagre`). Linear non-embedding
into `ClockedState N` is recorded separately as the equivalence
`infiniteDimensional_iff_no_linear_injection`. -/
theorem L2_clocked_lt_unclocked {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℝ E) :
    L2CategoryStatement E := by
  refine ⟨fun _ _ hf =>
    ⟨clocked_param_range_isMeagre hinf hf,
     dense_of_mem_residual (clocked_param_range_isMeagre hinf hf),
     clocked_param_not_surjective hinf hf⟩,
   fun _ f hf => ?_⟩
  have hm : IsMeagre (⋃ m : ℕ, Set.range (f m)) := clocked_all_runs_iUnion_isMeagre hinf hf
  refine ⟨hm, dense_of_mem_residual hm, ?_⟩
  intro huniv
  rw [huniv] at hm
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hm

/-- **L2 instantiated on `ℓ²(ℕ, ℝ)` (`FiniteLifts.l2`).** -/
theorem L2_clocked_lt_l2 : L2CategoryStatement FiniteLifts.l2 :=
  L2_clocked_lt_unclocked FiniteLifts.not_finiteDimensional_l2

/-- **L2 instantiated on the delay history space `C(Set.Icc (-τ) 0, ℝ)` (`τ > 0`).** -/
theorem L2_clocked_lt_delayHistory {τ : ℝ} (hτ : 0 < τ) :
    L2CategoryStatement (DelayHistory τ) :=
  L2_clocked_lt_unclocked (not_finiteDimensional_delayHistory hτ)

/-- **Split headline 1 (Concrete category statements):** Packages the Baire-category L2
statements for both concrete infinite-dimensional Banach spaces `FiniteLifts.l2` and
`DelayHistory τ` (`τ > 0`). Because category does not separate single orbits
(`single_trajectory_isMeagre`) and differs from L1's cardinality/measure order, this theorem
is kept separate from L1 and from the unified metric-entropy order (`metric_entropy_ladder`). -/
theorem dimension_ladder_category {τ : ℝ} (hτ : 0 < τ) :
    L2CategoryStatement FiniteLifts.l2 ∧ L2CategoryStatement (DelayHistory τ) :=
  ⟨L2_clocked_lt_l2, L2_clocked_lt_delayHistory hτ⟩

/-- **Split headline 2 (L2 is not a cardinality gap):** For every `p ≥ 1`, there exists a
continuous map `f : (Fin p → ℝ) → FiniteLifts.l2` whose range is uncountable, showing
directly why L1 (countability) and L2 (Baire category) are distinct predicates rather than
one transitive order. -/
theorem L2_not_cardinal (p : ℕ) (hp : 1 ≤ p) :
    ∃ f : (Fin p → ℝ) → FiniteLifts.l2, Continuous f ∧ ¬ (Set.range f).Countable := by
  let i0 : Fin p := ⟨0, hp⟩
  let f : (Fin p → ℝ) → FiniteLifts.l2 := fun v => (v i0) • FiniteLifts.stdBasis 0
  have hf_cont : Continuous f :=
    (continuous_apply i0).smul continuous_const
  refine ⟨f, hf_cont, ?_⟩
  intro hcount
  let g : ℝ → FiniteLifts.l2 := fun r => f (fun _ => r)
  have hginj : Function.Injective g := by
    intro r₁ r₂ h
    have h0 : g r₁ 0 = g r₂ 0 := congrArg (fun x : FiniteLifts.l2 => x 0) h
    simpa [g, f] using h0
  have hsub : Set.range g ⊆ Set.range f := by
    rintro _ ⟨r, rfl⟩
    exact ⟨fun _ => r, rfl⟩
  have hrcount : (Set.range g).Countable := hcount.mono hsub
  have huniv_count : (Set.univ : Set ℝ).Countable := by
    have h1 : Countable (Set.range g) := hrcount.to_subtype
    have h2 : Countable ℝ :=
      Function.Injective.countable (f := fun r : ℝ => (⟨g r, ⟨r, rfl⟩⟩ : Set.range g))
        (fun _ _ h => hginj (congrArg Subtype.val h))
    exact Set.to_countable Set.univ
  exact Cardinal.not_countable_real huniv_count

/-! ## Section 4: Unified Metric-Entropy Order (`IsEpsSeparated`, `sepCount`, and Covering Duality) -/

/-- A finite subset `F` of `S` in a pseudometric space is `ε`-separated if distinct elements
of `F` lie at distance strictly greater than `ε`. -/
def IsEpsSeparated {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ) (F : Finset X) : Prop :=
  (↑F : Set X) ⊆ S ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ε < dist x y

/-- The `ε`-separated count (packing number) of `S ⊆ X`: the supremum in `ℕ` of the
cardinalities of `ε`-separated finite subsets of `S`. Whenever the set of cardinalities is
bounded above (in particular, for every finite set, every bounded subset of `ℝᴺ`, and every
totally bounded / compact set at `ε > 0`), `sepCount S ε` is the exact maximum cardinality
of an `ε`-separated finite subset of `S`. -/
noncomputable def sepCount {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ) : ℕ :=
  sSup { n : ℕ | ∃ F : Finset X, IsEpsSeparated S ε F ∧ F.card = n }

/-- The set of cardinalities of `ε`-separated finite subsets of `S` is always nonempty
(witnessed by `∅` with cardinality `0`). -/
theorem sepCount_set_nonempty {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ) :
    ({ n : ℕ | ∃ F : Finset X, IsEpsSeparated S ε F ∧ F.card = n }).Nonempty :=
  ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩

/-- Upper bound criterion for `sepCount`: if every `ε`-separated finite subset of `S` has
cardinality at most `M`, then the cardinality set is bounded above and `sepCount S ε ≤ M`. -/
theorem sepCount_le_of_forall {X : Type*} [PseudoMetricSpace X] {S : Set X} {ε : ℝ} {M : ℕ}
    (hM : ∀ F : Finset X, IsEpsSeparated S ε F → F.card ≤ M) :
    sepCount S ε ≤ M := by
  unfold sepCount
  apply csSup_le (sepCount_set_nonempty S ε)
  rintro n ⟨F, hF, rfl⟩
  exact hM F hF

/-- Lower bound criterion for `sepCount`: when the cardinality set is bounded above, any
explicit `ε`-separated `F ⊆ S` gives `F.card ≤ sepCount S ε`. -/
theorem le_sepCount_of_bddAbove {X : Type*} [PseudoMetricSpace X] {S : Set X} {ε : ℝ}
    (hbdd : BddAbove { n : ℕ | ∃ F : Finset X, IsEpsSeparated S ε F ∧ F.card = n })
    {F : Finset X} (hF : IsEpsSeparated S ε F) :
    F.card ≤ sepCount S ε :=
  le_csSup hbdd ⟨F, hF, rfl⟩

/-- **Pigeonhole packing-vs-covering inequality:** If `S` is covered by a finite family `C`
of sets each of diameter at most `ε`, then every `ε`-separated `F ⊆ S` has `F.card ≤ C.card`. -/
theorem card_le_of_isEpsSeparated_of_cover {X ι : Type*} [PseudoMetricSpace X]
    {S : Set X} {ε : ℝ} {F : Finset X} (hF : IsEpsSeparated S ε F)
    (C : Finset ι) (U : ι → Set X)
    (hcover : S ⊆ ⋃ j ∈ C, U j)
    (hdiam : ∀ j ∈ C, ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ ε) :
    F.card ≤ C.card := by
  classical
  have hmem : ∀ x : F, ∃ j ∈ C, (x : X) ∈ U j := by
    intro x
    have hxS : (x : X) ∈ S := hF.1 (Finset.mem_coe.mpr x.2)
    have hxU := hcover hxS
    simp only [Set.mem_iUnion, exists_prop] at hxU
    exact hxU
  choose g hgC hgU using hmem
  have hginj : Function.Injective (fun x : F => (⟨g x, hgC x⟩ : C)) := by
    intro x y hxy
    have hge : g x = g y := congrArg Subtype.val hxy
    by_contra hne
    have hne' : (x : X) ≠ (y : X) := fun h => hne (Subtype.ext h)
    have hgt : ε < dist (x : X) (y : X) := hF.2 x.1 x.2 y.1 y.2 hne'
    have hle : dist (x : X) (y : X) ≤ ε :=
      hdiam (g x) (hgC x) x.1 (hgU x) y.1 (hge ▸ hgU y)
    linarith
  have hcard := Fintype.card_le_of_injective _ hginj
  simpa using hcard

/-- Every finite cover of `S` by sets of diameter `≤ ε` bounds `sepCount S ε` from above,
establishing `sepCount S ε ≤ N_diam(S, ε)`. -/
theorem sepCount_le_cover_card {X ι : Type*} [PseudoMetricSpace X]
    {S : Set X} {ε : ℝ} (C : Finset ι) (U : ι → Set X)
    (hcover : S ⊆ ⋃ j ∈ C, U j)
    (hdiam : ∀ j ∈ C, ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ ε) :
    sepCount S ε ≤ C.card :=
  sepCount_le_of_forall fun _ hF => card_le_of_isEpsSeparated_of_cover hF C U hcover hdiam

/-- For any totally bounded set `S` and `ε > 0`, the cardinalities of `ε`-separated subsets
of `S` are bounded above. -/
theorem sepCount_bddAbove_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    BddAbove { n : ℕ | ∃ F : Finset X, IsEpsSeparated S ε F ∧ F.card = n } := by
  classical
  rcases Metric.totallyBounded_iff.mp hS (ε / 2) (half_pos hε) with ⟨t, htfin, hcov⟩
  let C : Finset X := htfin.toFinset
  refine ⟨C.card, ?_⟩
  rintro n ⟨F, hF, rfl⟩
  refine card_le_of_isEpsSeparated_of_cover hF C (fun c => Metric.ball c (ε / 2)) ?_ ?_
  · intro x hx
    have hx' := hcov hx
    simp only [Set.mem_iUnion, exists_prop] at hx' ⊢
    rcases hx' with ⟨c, hct, hxc⟩
    exact ⟨c, htfin.mem_toFinset.mpr hct, hxc⟩
  · intro c _ x hx y hy
    have hxc : dist x c < ε / 2 := Metric.mem_ball.mp hx
    have hcy : dist c y < ε / 2 := by rw [dist_comm]; exact Metric.mem_ball.mp hy
    linarith [dist_triangle x c y]

/-- For any compact set `H` and `ε > 0`, the cardinalities of `ε`-separated subsets of `H`
are bounded above. -/
theorem sepCount_bddAbove_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {H : Set X} (hH : IsCompact H) {ε : ℝ} (hε : 0 < ε) :
    BddAbove { n : ℕ | ∃ F : Finset X, IsEpsSeparated H ε F ∧ F.card = n } :=
  sepCount_bddAbove_of_totallyBounded hH.totallyBounded hε

/-- Lower bound for `sepCount` on a compact set `H`: any `ε`-separated `F ⊆ H` gives
`F.card ≤ sepCount H ε`. -/
theorem le_sepCount_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {H : Set X} (hH : IsCompact H) {ε : ℝ} (hε : 0 < ε)
    {F : Finset X} (hF : IsEpsSeparated H ε F) :
    F.card ≤ sepCount H ε :=
  le_sepCount_of_bddAbove (sepCount_bddAbove_of_isCompact hH hε) hF

/-- Monotonicity of `sepCount` under set inclusion (when the larger set has bounded
`ε`-separated counts). -/
theorem sepCount_mono {X : Type*} [PseudoMetricSpace X] {A B : Set X} (hAB : A ⊆ B) {ε : ℝ}
    (hbdd : BddAbove { n : ℕ | ∃ F : Finset X, IsEpsSeparated B ε F ∧ F.card = n }) :
    sepCount A ε ≤ sepCount B ε := by
  refine sepCount_le_of_forall fun F hF => ?_
  exact le_sepCount_of_bddAbove hbdd ⟨hF.1.trans hAB, hF.2⟩

/-- **Covering-vs-packing duality (upper half):** For any totally bounded (in particular,
compact) set `S` and `ε > 0`, there exists a maximal `ε`-separated finite set `F ⊆ S` with
`F.card = sepCount S ε` whose closed `ε`-balls cover `S`. Together with
`sepCount_le_cover_card`, this sandwiches `sepCount S ε` between the `ε`-covering number
and the `(ε / 2)`-covering number. -/
theorem exists_closedBall_cover_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, IsEpsSeparated S ε F ∧ F.card = sepCount S ε ∧
      S ⊆ ⋃ x ∈ F, Metric.closedBall x ε := by
  classical
  have hbdd := sepCount_bddAbove_of_totallyBounded hS hε
  have hmem : sepCount S ε ∈ { n : ℕ | ∃ F : Finset X, IsEpsSeparated S ε F ∧ F.card = n } :=
    Nat.sSup_mem (sepCount_set_nonempty S ε) hbdd
  rcases hmem with ⟨F, hF, hcard⟩
  refine ⟨F, hF, hcard, ?_⟩
  intro y hy
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop, not_exists, not_and, not_le] at hnot
  have hyF : y ∉ F := by
    intro hyin
    have hgt := hnot y hyin
    rw [dist_self] at hgt
    linarith
  have hF' : IsEpsSeparated S ε (insert y F) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hy hF.1
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haF
      · rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact absurd rfl hab
        · exact hnot b hbF
      · rcases Finset.mem_insert.mp hb with rfl | hbF
        · rw [dist_comm]; exact hnot a haF
        · exact hF.2 a haF b hbF hab
  have hle : (insert y F).card ≤ sepCount S ε := le_sepCount_of_bddAbove hbdd hF'
  rw [Finset.card_insert_of_notMem hyF, hcard] at hle
  omega

/-- Specialisation of `exists_closedBall_cover_of_totallyBounded` to compact sets. -/
theorem exists_closedBall_cover_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {H : Set X} (hH : IsCompact H) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, IsEpsSeparated H ε F ∧ F.card = sepCount H ε ∧
      H ⊆ ⋃ x ∈ F, Metric.closedBall x ε :=
  exists_closedBall_cover_of_totallyBounded hH.totallyBounded hε

/-! ## Section 5: Rung 1 Metric Entropy — Bounded Proof Traces (Constant in `ε`) -/

/-- The set of proof traces of length at most `L` over a `k`-symbol alphabet. -/
def boundedTraces (k L : ℕ) : Set (FiniteTrace k) :=
  { w : FiniteTrace k | w.length ≤ L }

/-- Equivalence between proof traces of exact length `j` and `j`-tuples `Fin j → Fin k`. -/
def traceOfLengthEquiv (k j : ℕ) :
    { w : FiniteTrace k // w.length = j } ≃ (Fin j → Fin k) where
  toFun w i := w.1.get (i.cast w.2.symm)
  invFun v := ⟨List.ofFn v, List.length_ofFn⟩
  left_inv := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    apply List.ext_get
    · simp [hw]
    · intro n h1 h2
      simp
  right_inv := fun v => by
    funext i
    simp

/-- Extensionality for sigma pairs `(j, f)` with `j : Fin (L + 1)` and `f : Fin j.val → Fin k`. -/
theorem sigma_fin_fun_ext {L k : ℕ} {j₁ j₂ : Fin (L + 1)} (hj : j₁ = j₂)
    {f : Fin j₁.val → Fin k} {g : Fin j₂.val → Fin k}
    (hfg : ∀ i : Fin j₁.val, f i = g (i.cast (congrArg Fin.val hj))) :
    (⟨j₁, f⟩ : Σ j : Fin (L + 1), (Fin j.val → Fin k)) = ⟨j₂, g⟩ := by
  subst hj
  congr 1
  funext i
  exact hfg i

/-- Equivalence between proof traces of length `≤ L` and the sigma type over lengths `0, …, L`. -/
def boundedTracesEquivSigma (k L : ℕ) :
    { w : FiniteTrace k // w.length ≤ L } ≃ Σ j : Fin (L + 1), (Fin j.val → Fin k) where
  toFun w := ⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, fun i => w.1.get i⟩
  invFun p := ⟨List.ofFn p.2, by
    rw [List.length_ofFn]
    exact Nat.lt_succ_iff.mp p.1.isLt⟩
  left_inv := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    exact List.ofFn_get w
  right_inv := fun ⟨⟨j, hj⟩, v⟩ => by
    apply sigma_fin_fun_ext (Fin.ext List.length_ofFn)
    intro i
    simp [Fin.cast]

/-- Exact cardinality of proof traces of length at most `L` over `k` symbols:
`∑ j ∈ Finset.range (L + 1), k ^ j`. -/
theorem card_boundedTraces_eq (k L : ℕ) :
    Nat.card { w : FiniteTrace k // w.length ≤ L } = ∑ j ∈ Finset.range (L + 1), k ^ j := by
  have hcard := Nat.card_congr (boundedTracesEquivSigma k L)
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Fin.sum_univ_eq_sum_range]

/-- Geometric-sum elementary bound: for `k ≥ 2`, `∑_{j=0}^L k^j ≤ k^(L + 1)`. -/
theorem sum_pow_le_pow_succ {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    ∑ j ∈ Finset.range (L + 1), k ^ j ≤ k ^ (L + 1) := by
  induction L with
  | zero =>
    simp
    omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 * k ^ (m + 1) ≤ k * k ^ (m + 1) := Nat.mul_le_mul_right _ hk
    calc
      ∑ j ∈ Finset.range (m + 1), k ^ j + k ^ (m + 1)
          ≤ k ^ (m + 1) + k ^ (m + 1) := Nat.add_le_add_right ih _
      _ = 2 * k ^ (m + 1) := by ring
      _ ≤ k * k ^ (m + 1) := h2
      _ = k ^ (m + 2) := by ring

/-- For `k ≥ 2`, there are at most `k ^ (L + 1)` distinct proof traces of length `≤ L`. -/
theorem card_boundedTraces_le {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    Nat.card { w : FiniteTrace k // w.length ≤ L } ≤ k ^ (L + 1) := by
  rw [card_boundedTraces_eq]
  exact sum_pow_le_pow_succ hk L

/-- The set `boundedTraces k L` is finite. -/
theorem finite_boundedTraces (k L : ℕ) : (boundedTraces k L).Finite := by
  have : Finite { w : FiniteTrace k // w.length ≤ L } :=
    Finite.of_equiv _ (boundedTracesEquivSigma k L).symm
  exact Set.finite_coe_iff.mp this

/-- **Rung 1 metric entropy (constant in `ε`):** For `k ≥ 2`, length cap `L`, *any*
pseudometric space `X`, *any* encoding `enc : FiniteTrace k → X`, and *every* `ε : ℝ`,
the `ε`-separated count of `enc '' boundedTraces k L` is at most `k ^ (L + 1)` — completely
independent of `ε`. -/
theorem trace_sepCount_le {X : Type*} [PseudoMetricSpace X] {k : ℕ} (hk : 2 ≤ k) (L : ℕ)
    (enc : FiniteTrace k → X) (ε : ℝ) :
    sepCount (enc '' boundedTraces k L) ε ≤ k ^ (L + 1) := by
  classical
  have hfin : (boundedTraces k L).Finite := finite_boundedTraces k L
  let Sfin : Finset (FiniteTrace k) := hfin.toFinset
  have hScard : Sfin.card = Nat.card { w : FiniteTrace k // w.length ≤ L } := by
    let _ : Fintype { w : FiniteTrace k // w.length ≤ L } :=
      Fintype.ofEquiv _ (boundedTracesEquivSigma k L).symm
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype Sfin (fun x => by simp [Sfin, boundedTraces])).symm
  refine sepCount_le_of_forall fun F hF => ?_
  have hsub : F ⊆ Sfin.image enc := by
    intro x hx
    rcases hF.1 (Finset.mem_coe.mpr hx) with ⟨w, hw, rfl⟩
    exact Finset.mem_image.mpr ⟨w, hfin.mem_toFinset.mpr hw, rfl⟩
  calc
    F.card ≤ (Sfin.image enc).card := Finset.card_le_card hsub
    _ ≤ Sfin.card := Finset.card_image_le
    _ = Nat.card { w : FiniteTrace k // w.length ≤ L } := hScard
    _ ≤ k ^ (L + 1) := card_boundedTraces_le hk L

/-! ## Section 6: Rung 2 Metric Entropy — Bounded Clocked States (Polynomial `(C / ε)^N`) -/

/-- **Rung 2 upper bound (explicit ball, all `ε > 0`):** Every `ε`-separated finite subset of
`Metric.closedBall x₀ R` in `ClockedState N` (`R > 0`, `ε > 0`) has cardinality at most
`(⌊2 * R / ε⌋ + 1) ^ N`, hence `(sepCount (Metric.closedBall x₀ R) ε : ℝ) ≤ (2 * R / ε + 1) ^ N`. -/
theorem clocked_closedBall_sepCount_le_nat {N : ℕ} (x₀ : ClockedState N) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    sepCount (Metric.closedBall x₀ R) ε ≤ (Nat.floor (2 * R / ε) + 1) ^ N := by
  classical
  let m : ℕ := Nat.floor (2 * R / ε) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : 2 * R / ε < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Nat.lt_floor_add_one (2 * R / ε)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let h : ℝ := 2 * R / (m : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hm_real_pos
  have hh_lt : h < ε := by
    dsimp only [h]
    rw [div_lt_iff₀ hm_real_pos]
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  let cellCoord : Fin N → ClockedState N → Fin m := fun i x =>
    ⟨min (m - 1) (Nat.floor ((x i - (x₀ i - R)) / h)), by
      have hle : min (m - 1) (Nat.floor ((x i - (x₀ i - R)) / h)) ≤ m - 1 := min_le_left _ _
      omega⟩
  let cell : ClockedState N → (Fin N → Fin m) := fun x i => cellCoord i x
  have hcell_dist : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
      cell x = cell y → dist x y ≤ h := by
    intro x hx y hy hxy
    rw [dist_pi_le_iff hh_pos.le]
    intro i
    have hx_dist : |x i - x₀ i| ≤ R := by
      have := (dist_pi_le_iff hR.le).mp (Metric.mem_closedBall.mp hx) i
      rwa [Real.dist_eq] at this
    have hy_dist : |y i - x₀ i| ≤ R := by
      have := (dist_pi_le_iff hR.le).mp (Metric.mem_closedBall.mp hy) i
      rwa [Real.dist_eq] at this
    have hx_lo : 0 ≤ x i - (x₀ i - R) := by linarith [(abs_le.mp hx_dist).1]
    have hx_hi : x i - (x₀ i - R) ≤ 2 * R := by linarith [(abs_le.mp hx_dist).2]
    have hy_lo : 0 ≤ y i - (x₀ i - R) := by linarith [(abs_le.mp hy_dist).1]
    have hy_hi : y i - (x₀ i - R) ≤ 2 * R := by linarith [(abs_le.mp hy_dist).2]
    have hm_mul_h : (m : ℝ) * h = 2 * R := by
      dsimp only [h]
      field_simp
    have hbounds : ∀ (u : ℝ), 0 ≤ u → u ≤ 2 * R →
        ((min (m - 1) (Nat.floor (u / h)) : ℕ) : ℝ) ≤ u / h ∧
        u / h ≤ ((min (m - 1) (Nat.floor (u / h)) : ℕ) : ℝ) + 1 := by
      intro u hu0 hu2R
      have ht0 : 0 ≤ u / h := div_nonneg hu0 hh_pos.le
      have htm : u / h ≤ (m : ℝ) := by
        rw [div_le_iff₀ hh_pos]
        linarith
      by_cases hlt : Nat.floor (u / h) ≤ m - 1
      · rw [min_eq_right hlt]
        exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one (u / h)).le⟩
      · have hge : m - 1 ≤ Nat.floor (u / h) := by omega
        rw [min_eq_left hge]
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have hfl_ge : (m : ℝ) - 1 ≤ u / h := by
          have h1 : ((m - 1 : ℕ) : ℝ) ≤ (Nat.floor (u / h) : ℝ) := Nat.cast_le.mpr hge
          rw [hm1_cast] at h1
          exact h1.trans (Nat.floor_le ht0)
        rw [hm1_cast]
        exact ⟨hfl_ge, by linarith⟩
    have hbx := hbounds (x i - (x₀ i - R)) hx_lo hx_hi
    have hby := hbounds (y i - (x₀ i - R)) hy_lo hy_hi
    have hci : (cell x i).val = (cell y i).val := congrArg (fun f => (f i).val) hxy
    dsimp only [cell, cellCoord] at hci
    rw [hci] at hbx
    have hdiff_div : |(x i - (x₀ i - R)) / h - (y i - (x₀ i - R)) / h| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hsub_eq : (x i - (x₀ i - R)) / h - (y i - (x₀ i - R)) / h = (x i - y i) / h := by
      ring
    rw [hsub_eq, abs_div, abs_of_pos hh_pos, div_le_one hh_pos] at hdiff_div
    simpa [Real.dist_eq] using hdiff_div
  refine sepCount_le_of_forall fun F hF => ?_
  have hinj : Function.Injective (fun x : F => cell x.1) := by
    intro x y hxy
    by_contra hne
    have hne' : (x : ClockedState N) ≠ (y : ClockedState N) := fun h => hne (Subtype.ext h)
    have hgt : ε < dist x.1 y.1 := hF.2 x.1 x.2 y.1 y.2 hne'
    have hle : dist x.1 y.1 ≤ h :=
      hcell_dist x.1 (hF.1 (Finset.mem_coe.mpr x.2)) y.1 (hF.1 (Finset.mem_coe.mpr y.2)) hxy
    linarith
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_pi, m] using hcard

/-- Real-valued version of `clocked_closedBall_sepCount_le_nat`:
for all `R > 0` and `ε > 0`, `(sepCount (Metric.closedBall x₀ R) ε : ℝ) ≤ (2 * R / ε + 1) ^ N`. -/
theorem clocked_closedBall_sepCount_le {N : ℕ} (x₀ : ClockedState N) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    (sepCount (Metric.closedBall x₀ R) ε : ℝ) ≤ (2 * R / ε + 1) ^ N := by
  have hnat : (sepCount (Metric.closedBall x₀ R) ε : ℝ) ≤
      ((Nat.floor (2 * R / ε) + 1 : ℕ) : ℝ) ^ N := by
    exact_mod_cast clocked_closedBall_sepCount_le_nat x₀ hR hε
  have hbase : ((Nat.floor (2 * R / ε) + 1 : ℕ) : ℝ) ≤ 2 * R / ε + 1 := by
    push_cast
    linarith [Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * R) hε.le)]
  exact hnat.trans (pow_le_pow_left₀ (by positivity) hbase N)

/-- Clean polynomial bound `(3 * R / ε) ^ N` for `0 < ε ≤ R` on any subset `B` of
`Metric.closedBall x₀ R` in `ClockedState N`. -/
theorem clocked_subset_closedBall_sepCount_le {N : ℕ} {B : Set (ClockedState N)}
    (x₀ : ClockedState N) {R : ℝ} (hR : 0 < R) (hBR : B ⊆ Metric.closedBall x₀ R)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    (sepCount B ε : ℝ) ≤ (3 * R / ε) ^ N := by
  have hbdd : BddAbove { n : ℕ | ∃ F : Finset (ClockedState N),
      IsEpsSeparated (Metric.closedBall x₀ R) ε F ∧ F.card = n } :=
    sepCount_bddAbove_of_isCompact (isCompact_closedBall x₀ R) hε
  have hmono : (sepCount B ε : ℝ) ≤ (sepCount (Metric.closedBall x₀ R) ε : ℝ) :=
    Nat.cast_le.mpr (sepCount_mono hBR hbdd)
  have h1 : (1 : ℝ) ≤ R / ε := (one_le_div hε).mpr hεR
  have hbase : 2 * R / ε + 1 ≤ 3 * R / ε := by
    have : 2 * R / ε + R / ε = 3 * R / ε := by ring
    linarith
  calc
    (sepCount B ε : ℝ) ≤ (sepCount (Metric.closedBall x₀ R) ε : ℝ) := hmono
    _ ≤ (2 * R / ε + 1) ^ N := clocked_closedBall_sepCount_le x₀ hR hε
    _ ≤ (3 * R / ε) ^ N := pow_le_pow_left₀ (by positivity) hbase N

/-- **Rung 2 polynomial upper bound (general bounded subset of `ℝᴺ`):** For *any* bounded
subset `B ⊆ ClockedState N`, there exists `C > 0` such that for all `0 < ε ≤ 1`,
`(sepCount B ε : ℝ) ≤ (C / ε) ^ N` — polynomial in `1 / ε` with degree `N`. -/
theorem clocked_bounded_sepCount_le {N : ℕ} {B : Set (ClockedState N)}
    (hB : Bornology.IsBounded B) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (sepCount B ε : ℝ) ≤ (C / ε) ^ N := by
  rcases hB.subset_closedBall (0 : ClockedState N) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hBR : B ⊆ Metric.closedBall (0 : ClockedState N) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  refine ⟨3 * R, by positivity, fun ε hε hε1 => ?_⟩
  exact clocked_subset_closedBall_sepCount_le 0 hR_pos hBR hε (hε1.trans hR1)

/-- **Rung 2 lower bound (grid packing inside a closed ball):** For any `x₀ : ClockedState N`,
radius `r > 0`, and `ε > 0`, there is an explicit `ε`-separated grid inside
`Metric.closedBall x₀ r` of cardinality `(⌊r / ε⌋ + 1) ^ N`, giving
`(r / ε) ^ N ≤ sepCount (Metric.closedBall x₀ r) ε` (and strict `<` whenever `1 ≤ N`). -/
theorem clocked_closedBall_sepCount_ge_nat {N : ℕ} (x₀ : ClockedState N) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    (Nat.floor (r / ε) + 1) ^ N ≤ sepCount (Metric.closedBall x₀ r) ε := by
  classical
  let m : ℕ := Nat.floor (r / ε) + 1
  let pt : (Fin N → Fin m) → ClockedState N :=
    fun g i => x₀ i - r + ((g i).val : ℝ) * (2 * ε)
  have hpt_mem : ∀ g, pt g ∈ Metric.closedBall x₀ r := by
    intro g
    rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    have hle_fl : ((g i).val : ℝ) ≤ (Nat.floor (r / ε) : ℝ) := by
      have : (g i).val ≤ Nat.floor (r / ε) := Nat.lt_succ_iff.mp (g i).isLt
      exact_mod_cast this
    have hle_div : ((g i).val : ℝ) ≤ r / ε :=
      hle_fl.trans (Nat.floor_le (div_nonneg hr.le hε.le))
    have hmul : ((g i).val : ℝ) * (2 * ε) ≤ 2 * r := by
      have h1 := (le_div_iff₀ hε).mp hle_div
      linarith
    have hnn : 0 ≤ ((g i).val : ℝ) * (2 * ε) := by positivity
    rw [Real.dist_eq, abs_le]
    dsimp only [pt]
    constructor <;> linarith
  have hpt_sep : ∀ g₁ g₂, g₁ ≠ g₂ → ε < dist (pt g₁) (pt g₂) := by
    intro g₁ g₂ hne
    have hex : ∃ i : Fin N, g₁ i ≠ g₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hval_ne : (g₁ i).val ≠ (g₂ i).val := fun h => hi (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |((g₁ i).val : ℝ) - ((g₂ i).val : ℝ)| := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 : ((g₁ i).val : ℝ) + 1 ≤ ((g₂ i).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : ((g₂ i).val : ℝ) + 1 ≤ ((g₁ i).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hcoord : 2 * ε ≤ dist (pt g₁ i) (pt g₂ i) := by
      rw [Real.dist_eq]
      have hsub : pt g₁ i - pt g₂ i = (((g₁ i).val : ℝ) - ((g₂ i).val : ℝ)) * (2 * ε) := by
        dsimp only [pt]; ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 2 * ε)]
      nlinarith
    exact lt_of_lt_of_le (by linarith) (hcoord.trans (dist_le_pi_dist (pt g₁) (pt g₂) i))
  have hpt_inj : Function.Injective pt := by
    intro g₁ g₂ heq
    by_contra hne
    have hgt := hpt_sep g₁ g₂ hne
    rw [heq, dist_self] at hgt
    linarith
  let F : Finset (ClockedState N) := Finset.univ.image pt
  have hF_sep : IsEpsSeparated (Metric.closedBall x₀ r) ε F := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨g, _, rfl⟩
      exact hpt_mem g
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨g₂, _, rfl⟩
      exact hpt_sep g₁ g₂ (fun h => hxy (congrArg pt h))
  have hF_card : F.card = m ^ N := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_pi]
    simp
  rw [← hF_card]
  exact le_sepCount_of_isCompact (isCompact_closedBall x₀ r) hε hF_sep

/-- Strict real-valued lower bound on a closed ball in `ClockedState N` (`N ≥ 1`):
`(r / ε) ^ N < (sepCount (Metric.closedBall x₀ r) ε : ℝ)` for every `r > 0` and `ε > 0`. -/
theorem clocked_closedBall_sepCount_gt {N : ℕ} (hN : 1 ≤ N) (x₀ : ClockedState N) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    (r / ε) ^ N < (sepCount (Metric.closedBall x₀ r) ε : ℝ) := by
  have hle := clocked_closedBall_sepCount_ge_nat x₀ hr hε
  have hlt_base : r / ε < ((Nat.floor (r / ε) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (r / ε)
  have hpow_lt : (r / ε) ^ N < ((Nat.floor (r / ε) + 1 : ℕ) : ℝ) ^ N :=
    pow_lt_pow_left₀ hlt_base (div_nonneg hr.le hε.le) (by omega)
  have hcast : ((Nat.floor (r / ε) + 1 : ℕ) : ℝ) ^ N ≤
      (sepCount (Metric.closedBall x₀ r) ε : ℝ) := by
    exact_mod_cast hle
  exact lt_of_lt_of_le hpow_lt hcast

/-! ## Section 7: Rung 3 Metric Entropy — Compact Hilbert Cubes in `ℓ²` and `C(K, ℝ)` -/

/-- Super-polynomial comparison lemma: for every fixed degree `N : ℕ` and constant `C > 0`,
there exists `ε₀ > 0` such that `(C / ε) ^ N < 2 ^ ⌊1 / (2 * ε)⌋` for all `0 < ε < ε₀`. -/
theorem exists_eps_pow_lt_two_pow_floor (N : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (C / ε) ^ N < ((2 ^ Nat.floor (1 / (2 * ε)) : ℕ) : ℝ) := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ N / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt N (by norm_num : (1 : ℝ) < 2)
  let δ : ℝ := 1 / ((4 * C) ^ N + 1)
  have hδ : 0 < δ := by positivity
  rcases (Metric.tendsto_atTop.mp htend) δ hδ with ⟨n₁, hn₁⟩
  let n₀ : ℕ := max n₁ 1
  have hn₀_pos : 0 < n₀ := lt_of_lt_of_le zero_lt_one (le_max_right n₁ 1)
  have hn₀_real : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
  refine ⟨1 / (2 * (n₀ : ℝ)), by positivity, fun ε hε hεlt => ?_⟩
  let n : ℕ := Nat.floor (1 / (2 * ε))
  have hn₀_lt_div : (n₀ : ℝ) < 1 / (2 * ε) := by
    have hmul : ε * (2 * (n₀ : ℝ)) < 1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n₀ : ℝ))).mp hεlt
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
    linarith
  have hn₀_le_n : n₀ ≤ n := Nat.le_floor hn₀_lt_div.le
  have hn₁_le_n : n₁ ≤ n := (le_max_left n₁ 1).trans hn₀_le_n
  have h1_le_n : 1 ≤ n := (le_max_right n₁ 1).trans hn₀_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one h1_le_n)
  have hdiv_lt : 1 / (2 * ε) < (n : ℝ) + 1 := Nat.lt_floor_add_one (1 / (2 * ε))
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1_le_n
    linarith
  have hinv_lt : 1 / ε < 4 * (n : ℝ) := by
    have h2 : 1 / (2 * ε) < 2 * (n : ℝ) := lt_of_lt_of_le hdiv_lt hn1_le
    have : 1 / ε = 2 * (1 / (2 * ε)) := by ring
    linarith
  have hCdiv_le : C / ε ≤ 4 * C * (n : ℝ) := by
    have : C / ε = C * (1 / ε) := by ring
    rw [this]
    nlinarith
  have hpow_le : (C / ε) ^ N ≤ (4 * C) ^ N * (n : ℝ) ^ N := by
    calc
      (C / ε) ^ N ≤ (4 * C * (n : ℝ)) ^ N := pow_le_pow_left₀ (by positivity) hCdiv_le N
      _ = (4 * C) ^ N * (n : ℝ) ^ N := mul_pow (4 * C) (n : ℝ) N
  have hratio : (n : ℝ) ^ N / (2 : ℝ) ^ n < δ := by
    have hd := hn₁ n hn₁_le_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul_lt : ((4 * C) ^ N + 1) * (n : ℝ) ^ N < (2 : ℝ) ^ n := by
    have hpos_den : (0 : ℝ) < (4 * C) ^ N + 1 := by positivity
    have h3 := (div_lt_div_iff₀ h2pos hpos_den).mp hratio
    linarith
  have hstrict : (4 * C) ^ N * (n : ℝ) ^ N < (2 : ℝ) ^ n := by
    have hnpow : (0 : ℝ) < (n : ℝ) ^ N := pow_pos hn_pos N
    linarith
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
  rw [hcast]
  exact lt_of_le_of_lt hpow_le hstrict

/-! ### 7.1 Explicit Compact Hilbert Cube in `ℓ²(ℕ, ℝ)` -/

/-- The explicit Hilbert cube `{x ∈ ℓ²(ℕ, ℝ) | ∀ i, |x i| ≤ 1 / (i + 1)}`. -/
def hilbertCubeL2 : Set FiniteLifts.l2 :=
  { x | ∀ i : ℕ, |x i| ≤ 1 / ((i + 1 : ℕ) : ℝ) }

/-- The envelope sequence `i ↦ 1 / (i + 1)` belongs to `ℓ²(ℕ, ℝ)`. -/
theorem memℓp_hilbertEnvelope :
    Memℓp (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
    hsum.comp_injective Nat.succ_injective
  refine hshift.congr fun i => ?_
  have hpos : (0 : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  norm_num [div_pow]

/-- The envelope element `i ↦ 1 / (i + 1)` in `FiniteLifts.l2`. -/
noncomputable def hilbertEnvelopeL2 : FiniteLifts.l2 :=
  ⟨fun i => 1 / ((i + 1 : ℕ) : ℝ), memℓp_hilbertEnvelope⟩

/-- Coordinate evaluation `x ↦ x i` on `FiniteLifts.l2` is continuous (in fact 1-Lipschitz). -/
theorem continuous_l2_eval (i : ℕ) : Continuous (fun x : FiniteLifts.l2 => x i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hle : dist (y i) (x i) ≤ dist y x := by
    rw [dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (y - x) i
  exact lt_of_le_of_lt hle hy

/-- `hilbertCubeL2` is closed in `FiniteLifts.l2`. -/
theorem isClosed_hilbertCubeL2 : IsClosed hilbertCubeL2 := by
  have heq : hilbertCubeL2 =
      ⋂ i : ℕ, { x : FiniteLifts.l2 | |x i| ≤ 1 / ((i + 1 : ℕ) : ℝ) } := by
    ext x
    simp [hilbertCubeL2]
  rw [heq]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_abs.comp (continuous_l2_eval i)) continuous_const

/-- `hilbertCubeL2` is totally bounded in `FiniteLifts.l2`. -/
theorem totallyBounded_hilbertCubeL2 : TotallyBounded hilbertCubeL2 := by
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  have htend := Metric.tendsto_atTop.mp (FiniteLifts.tendsto_finiteTrunc hilbertEnvelopeL2)
    (δ / 2) (half_pos hδ)
  rcases htend with ⟨M, hM⟩
  have htail : ‖hilbertEnvelopeL2 - FiniteLifts.finiteTrunc M hilbertEnvelopeL2‖ < δ / 2 := by
    have h1 := hM M le_rfl
    rw [dist_comm, dist_eq_norm] at h1
    exact h1
  let Q : Set (Fin M → ℝ) :=
    Set.univ.pi fun i : Fin M =>
      Set.Icc (-(1 / ((i.val + 1 : ℕ) : ℝ))) (1 / ((i.val + 1 : ℕ) : ℝ))
  have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  let emb : (Fin M → ℝ) → FiniteLifts.l2 :=
    fun c => ∑ i : Fin M, c i • FiniteLifts.stdBasis i.val
  have hemb_cont : Continuous emb := by
    dsimp only [emb]
    fun_prop
  have himg_tb : TotallyBounded (emb '' Q) := (hQ_comp.image hemb_cont).totallyBounded
  rcases Metric.totallyBounded_iff.mp himg_tb (δ / 2) (half_pos hδ) with ⟨t, htfin, htcov⟩
  refine ⟨t, htfin, fun x hx => ?_⟩
  have htrunc_mem : FiniteLifts.finiteTrunc M x ∈ emb '' Q := by
    refine ⟨fun i => x i.val, ?_, ?_⟩
    · intro i _
      exact abs_le.mp (hx i.val)
    · dsimp only [emb, FiniteLifts.finiteTrunc]
      rw [Fin.sum_univ_eq_sum_range (fun k => x k • FiniteLifts.stdBasis k) M]
  have hcov_x := htcov htrunc_mem
  simp only [Set.mem_iUnion, exists_prop] at hcov_x ⊢
  rcases hcov_x with ⟨y, hyt, hyball⟩
  refine ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hyball ⊢
  have hmono : ‖x - FiniteLifts.finiteTrunc M x‖ ≤
      ‖hilbertEnvelopeL2 - FiniteLifts.finiteTrunc M hilbertEnvelopeL2‖ := by
    apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro k
    simp only [lp.coeFn_sub, Pi.sub_apply, FiniteLifts.finiteTrunc_apply, Real.norm_eq_abs]
    by_cases hk : k < M
    · simp [hk]
    · simp only [hk, ↓reduceIte, sub_zero]
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      have hxk : |x k| ≤ 1 / ((k + 1 : ℕ) : ℝ) := hx k
      change |x k| ≤ |1 / ((k + 1 : ℕ) : ℝ)|
      rwa [abs_of_nonneg hpos]
  have hdist_trunc : dist x (FiniteLifts.finiteTrunc M x) < δ / 2 := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hmono htail
  linarith [dist_triangle x (FiniteLifts.finiteTrunc M x) y]

/-- `hilbertCubeL2` is a compact subset of `FiniteLifts.l2`. -/
theorem isCompact_hilbertCubeL2 : IsCompact hilbertCubeL2 :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_hilbertCubeL2, isClosed_hilbertCubeL2.isComplete⟩

/-- **Explicit `ε`-separated family in `hilbertCubeL2`:** For every `ε > 0`, exhibiting the
`2 ^ ⌊1 / (2 * ε)⌋` corner points with coordinates `x_i ∈ {0, 1 / (i + 1)}` for
`i < ⌊1 / (2 * ε)⌋` yields an `ε`-separated finite subset of `hilbertCubeL2` of exact
cardinality `2 ^ ⌊1 / (2 * ε)⌋`. -/
theorem exists_epsSeparated_hilbertCubeL2 {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset FiniteLifts.l2,
      IsEpsSeparated hilbertCubeL2 ε F ∧ F.card = 2 ^ Nat.floor (1 / (2 * ε)) := by
  classical
  let d : ℕ := Nat.floor (1 / (2 * ε))
  let pt : (Fin d → Bool) → FiniteLifts.l2 :=
    fun b => ∑ i : Fin d, (if b i then 1 / ((i.val + 1 : ℕ) : ℝ) else 0) • FiniteLifts.stdBasis i.val
  have hpt_apply : ∀ (b : Fin d → Bool) (k : ℕ),
      pt b k = if h : k < d then (if b ⟨k, h⟩ then 1 / ((k + 1 : ℕ) : ℝ) else 0) else 0 := by
    intro b k
    dsimp only [pt]
    rw [FiniteLifts.lp_sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, FiniteLifts.stdBasis_apply,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k < d
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hik
        have hne : k ≠ i.val := fun h => hik (Fin.ext h.symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · simp only [hk, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro i _
      have hne : k ≠ i.val := fun h => hk (h ▸ i.isLt)
      simp [hne]
  have hpt_mem : ∀ b, pt b ∈ hilbertCubeL2 := by
    intro b k
    rw [hpt_apply]
    have hnn : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    split_ifs
    · rw [abs_of_nonneg hnn]
    · rw [abs_zero]; exact hnn
    · rw [abs_zero]; exact hnn
  have hpt_sep : ∀ b₁ b₂, b₁ ≠ b₂ → ε < dist (pt b₁) (pt b₂) := by
    intro b₁ b₂ hne
    have hex : ∃ i : Fin d, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
      intro hd0; have := i.isLt; omega))
    have hd_le : (d : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
    have h2e_le : 2 * ε ≤ 1 / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hd_le
      linarith
    have hi_le_d : ((i.val + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast i.isLt
    have hinv_le : 1 / (d : ℝ) ≤ 1 / ((i.val + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hi_le_d
    have hcoord : 1 / ((i.val + 1 : ℕ) : ℝ) = ‖(pt b₁ - pt b₂) i.val‖ := by
      rw [lp.coeFn_sub, Pi.sub_apply, hpt_apply b₁ i.val, hpt_apply b₂ i.val]
      simp only [i.isLt, ↓reduceDIte, Real.norm_eq_abs]
      have hnn : (0 : ℝ) ≤ 1 / ((i.val + 1 : ℕ) : ℝ) := by positivity
      cases hb1 : b₁ i <;> cases hb2 : b₂ i
      · exact absurd (hb1.trans hb2.symm) hi
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hnn]
      · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, abs_of_nonneg hnn]
      · exact absurd (hb1.trans hb2.symm) hi
    have hnorm_ge : 1 / ((i.val + 1 : ℕ) : ℝ) ≤ dist (pt b₁) (pt b₂) := by
      rw [dist_eq_norm, hcoord]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (pt b₁ - pt b₂) i.val
    linarith
  have hpt_inj : Function.Injective pt := by
    intro b₁ b₂ heq
    by_contra hne
    have hgt := hpt_sep b₁ b₂ hne
    rw [heq, dist_self] at hgt
    linarith
  let F : Finset FiniteLifts.l2 := Finset.univ.image pt
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨b, _, rfl⟩
    exact hpt_mem b
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b₂, _, rfl⟩
    exact hpt_sep b₁ b₂ (fun h => hxy (congrArg pt h))
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_pi]
    simp [d]

/-- Lower bound on `sepCount hilbertCubeL2 ε`: at least `2 ^ ⌊1 / (2 * ε)⌋` for all `ε > 0`. -/
theorem hilbertCubeL2_sepCount_ge {ε : ℝ} (hε : 0 < ε) :
    2 ^ Nat.floor (1 / (2 * ε)) ≤ sepCount hilbertCubeL2 ε := by
  rcases exists_epsSeparated_hilbertCubeL2 hε with ⟨F, hF, hcard⟩
  rw [← hcard]
  exact le_sepCount_of_isCompact isCompact_hilbertCubeL2 hε hF

/-- **Rung 3 super-polynomial growth in `ℓ²`:** For every fixed degree `N : ℕ` and every
constant `C > 0`, there exists `ε₀ > 0` such that `(C / ε) ^ N < sepCount hilbertCubeL2 ε`
for all `0 < ε < ε₀`. -/
theorem hilbertCubeL2_superpolynomial (N : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (C / ε) ^ N < (sepCount hilbertCubeL2 ε : ℝ) := by
  rcases exists_eps_pow_lt_two_pow_floor N hC with ⟨ε₀, hε₀, hbound⟩
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  exact lt_of_lt_of_le (hbound ε hε hεlt) (Nat.cast_le.mpr (hilbertCubeL2_sepCount_ge hε))

/-! ### 7.2 Explicit Compact Hilbert Cube in `C(K, ℝ)` for Any Compact Hausdorff Infinite `K` -/

/-- Every compact infinite topological space has a non-isolated point. -/
theorem exists_nonIsolated_of_compact_infinite (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [Infinite K] :
    ∃ p : K, ¬ IsOpen ({p} : Set K) := by
  by_contra hall
  push Not at hall
  have : DiscreteTopology K := discreteTopology_iff_isOpen_singleton.mpr hall
  have : Finite K := finite_of_compact_of_discrete
  exact not_finite K

/-- Every compact Hausdorff space `K` with `Infinite K` admits a sequence of points `x n`
inside pairwise disjoint open neighborhoods `U n`. -/
theorem exists_disjoint_open_seq (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    ∃ (x : ℕ → K) (U : ℕ → Set K),
      (∀ n, IsOpen (U n)) ∧
      (∀ n, x n ∈ U n) ∧
      Pairwise (fun m n => Disjoint (U m) (U n)) := by
  classical
  rcases exists_nonIsolated_of_compact_infinite K with ⟨p, hp⟩
  let OpenNbhd : Type _ := { W : Set K // IsOpen W ∧ p ∈ W }
  have hstep : ∀ W : OpenNbhd, ∃ (x : K) (U : Set K) (W' : OpenNbhd),
      IsOpen U ∧ x ∈ U ∧ U ⊆ W.1 ∧ W'.1 ⊆ W.1 ∧ Disjoint U W'.1 := by
    intro W
    have hex : ∃ x ∈ W.1, x ≠ p := by
      by_contra hno
      push Not at hno
      have hEq : W.1 = {p} := by
        ext y
        constructor
        · intro hy; exact Set.mem_singleton_iff.mpr (hno y hy)
        · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact W.2.2
      exact hp (hEq ▸ W.2.1)
    rcases hex with ⟨x, hxW, hxne⟩
    rcases t2_separation hxne with ⟨A, B, hA, hB, hxA, hpB, hdisj⟩
    refine ⟨x, A ∩ W.1, ⟨B ∩ W.1, hB.inter W.2.1, hpB, W.2.2⟩,
      hA.inter W.2.1, ⟨hxA, hxW⟩, Set.inter_subset_right, Set.inter_subset_right, ?_⟩
    exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
  choose stepX stepU stepW hUopen hxU hUsub hWsub hdisj using hstep
  let Wseq : ℕ → OpenNbhd := Nat.rec ⟨Set.univ, isOpen_univ, Set.mem_univ p⟩ (fun _ W => stepW W)
  have hW_anti : ∀ m n, m ≤ n → (Wseq n).1 ⊆ (Wseq m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.refl _
    | step _ ih => exact (hWsub _).trans ih
  refine ⟨fun n => stepX (Wseq n), fun n => stepU (Wseq n),
    fun n => hUopen (Wseq n), fun n => hxU (Wseq n), ?_⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hsub : stepU (Wseq n) ⊆ (Wseq (m + 1)).1 :=
      (hUsub (Wseq n)).trans (hW_anti (m + 1) n (Nat.succ_le_of_lt hlt))
    exact (hdisj (Wseq m)).mono_right hsub
  · have hsub : stepU (Wseq m) ⊆ (Wseq (n + 1)).1 :=
      (hUsub (Wseq m)).trans (hW_anti (n + 1) m (Nat.succ_le_of_lt hgt))
    exact ((hdisj (Wseq n)).mono_right hsub).symm

/-- Package of pairwise disjointly supported continuous Urysohn bumps in `C(K, ℝ)`. -/
structure DisjointBumps (K : Type*) [TopologicalSpace K] where
  /-- Peak points `x n ∈ K`. -/
  pts : ℕ → K
  /-- Pairwise disjoint open support neighborhoods `U n ∋ pts n`. -/
  opens : ℕ → Set K
  /-- Continuous bump functions `ψ n : C(K, ℝ)`. -/
  bumps : ℕ → C(K, ℝ)
  /-- Each `opens n` is open. -/
  isOpen_opens : ∀ n, IsOpen (opens n)
  /-- `pts n ∈ opens n`. -/
  pts_mem : ∀ n, pts n ∈ opens n
  /-- The neighborhoods `opens n` are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (fun m n => Disjoint (opens m) (opens n))
  /-- Values lie in `[0, 1]`. -/
  nonneg : ∀ n y, 0 ≤ bumps n y
  /-- Values are bounded above by `1`. -/
  le_one : ∀ n y, bumps n y ≤ 1
  /-- Peak value `1` at `pts n`. -/
  at_pt : ∀ n, bumps n (pts n) = 1
  /-- Vanishing outside `opens n`. -/
  zero_outside : ∀ n y, y ∉ opens n → bumps n y = 0

/-- Every compact Hausdorff space `K` with `Infinite K` admits a `DisjointBumps K` family. -/
theorem nonempty_disjointBumps (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    Nonempty (DisjointBumps K) := by
  classical
  rcases exists_disjoint_open_seq K with ⟨x, U, hUopen, hxU, hdisj⟩
  have hbump : ∀ n : ℕ, ∃ f : C(K, ℝ),
      (∀ y, 0 ≤ f y) ∧ (∀ y, f y ≤ 1) ∧ f (x n) = 1 ∧ (∀ y, y ∉ U n → f y = 0) := by
    intro n
    have hUc : IsClosed (U n)ᶜ := (hUopen n).isClosed_compl
    have hxcl : IsClosed ({x n} : Set K) := isClosed_singleton
    have hd : Disjoint (U n)ᶜ ({x n} : Set K) := by
      rw [Set.disjoint_singleton_right]
      exact not_not.mpr (hxU n)
    rcases exists_continuous_zero_one_of_isClosed hUc hxcl hd with ⟨f, hzero, hone, hrange⟩
    exact ⟨f, fun y => (hrange y).1, fun y => (hrange y).2,
      hone (Set.mem_singleton (x n)), fun y hy => hzero hy⟩
  choose ψ hnn hle1 hat1 hzero using hbump
  exact ⟨⟨x, U, ψ, hUopen, hxU, hdisj, hnn, hle1, hat1, hzero⟩⟩

/-- Canonical choice of disjointly supported bumps on any compact Hausdorff infinite `K`. -/
noncomputable def canonicalBumps (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] : DisjointBumps K :=
  Classical.choice (nonempty_disjointBumps K)

/-- The compact product coordinate cube `∏ n, [-1 / (n + 1), 1 / (n + 1)]`. -/
abbrev HilbertCubeCoords : Type :=
  ∀ n : ℕ, Set.Icc (-(1 / ((n + 1 : ℕ) : ℝ))) (1 / ((n + 1 : ℕ) : ℝ))

/-- Raw pointwise evaluation of a disjoint-bump Hilbert-cube series at `y : K`. -/
noncomputable def bumpSeriesFun {K : Type*} [TopologicalSpace K]
    (B : DisjointBumps K) (c : HilbertCubeCoords) (y : K) : ℝ :=
  by
    classical
    exact if h : ∃ n, y ∈ B.opens n then (c h.choose : ℝ) * B.bumps h.choose y else 0

/-- At any `y ∈ B.opens n`, `bumpSeriesFun B c y` equals `(c n : ℝ) * B.bumps n y`. -/
theorem bumpSeriesFun_of_mem {K : Type*} [TopologicalSpace K]
    (B : DisjointBumps K) (c : HilbertCubeCoords) {n : ℕ} {y : K} (hy : y ∈ B.opens n) :
    bumpSeriesFun B c y = (c n : ℝ) * B.bumps n y := by
  classical
  have hex : ∃ m, y ∈ B.opens m := ⟨n, hy⟩
  simp only [bumpSeriesFun, hex, ↓reduceDIte]
  have hchoose_mem : y ∈ B.opens hex.choose := hex.choose_spec
  have hEq : hex.choose = n := by
    by_contra hne
    exact Set.disjoint_left.mp (B.pairwise_disjoint hne) hchoose_mem hy
  rw [hEq]

/-- Outside `⋃ n, B.opens n`, `bumpSeriesFun B c y = 0`. -/
theorem bumpSeriesFun_of_not_mem {K : Type*} [TopologicalSpace K]
    (B : DisjointBumps K) (c : HilbertCubeCoords) {y : K} (hy : ∀ n, y ∉ B.opens n) :
    bumpSeriesFun B c y = 0 := by
  classical
  have hnot : ¬ ∃ n, y ∈ B.opens n := not_exists.mpr hy
  simp [bumpSeriesFun, hnot]

/-- At the `n`-th peak point `B.pts n`, `bumpSeriesFun B c` evaluates exactly to `(c n : ℝ)`. -/
theorem bumpSeriesFun_at_pt {K : Type*} [TopologicalSpace K]
    (B : DisjointBumps K) (c : HilbertCubeCoords) (n : ℕ) :
    bumpSeriesFun B c (B.pts n) = (c n : ℝ) := by
  rw [bumpSeriesFun_of_mem B c (B.pts_mem n), B.at_pt n, mul_one]

/-- The partial sums `∑_{i < M} c_i * ψ_i` converge uniformly to `bumpSeriesFun B c`,
so `bumpSeriesFun B c` is continuous on `K`. -/
theorem continuous_bumpSeriesFun {K : Type*} [TopologicalSpace K]
    (B : DisjointBumps K) (c : HilbertCubeCoords) :
    Continuous (bumpSeriesFun B c) := by
  let S : ℕ → K → ℝ := fun M y => ∑ i ∈ Finset.range M, (c i : ℝ) * B.bumps i y
  have hS_cont : ∀ M, Continuous (S M) := fun M => by
    dsimp only [S]
    fun_prop
  have hbound : ∀ M y, dist (bumpSeriesFun B c y) (S M y) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
    intro M y
    rw [Real.dist_eq]
    by_cases hex : ∃ n, y ∈ B.opens n
    · rcases hex with ⟨n, hyn⟩
      rw [bumpSeriesFun_of_mem B c hyn]
      have hzero_other : ∀ i, i ≠ n → (c i : ℝ) * B.bumps i y = 0 := by
        intro i hin
        have hnot : y ∉ B.opens i := fun hyi =>
          Set.disjoint_left.mp (B.pairwise_disjoint hin) hyi hyn
        rw [B.zero_outside i y hnot, mul_zero]
      by_cases hnM : n < M
      · have hSM : S M y = (c n : ℝ) * B.bumps n y := by
          dsimp only [S]
          rw [Finset.sum_eq_single n]
          · intro i _ hin; exact hzero_other i hin
          · intro hnot; exact absurd (Finset.mem_range.mpr hnM) hnot
        rw [hSM, sub_self, abs_zero]
        positivity
      · have hSM : S M y = 0 := by
          dsimp only [S]
          apply Finset.sum_eq_zero
          intro i hi
          have hin : i ≠ n := fun h => hnM (h ▸ Finset.mem_range.mp hi)
          exact hzero_other i hin
        rw [hSM, sub_zero, abs_mul, abs_of_nonneg (B.nonneg n y)]
        have hc : |(c n : ℝ)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := abs_le.mpr (c n).2
        have hinv : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hMn : M ≤ n := Nat.le_of_not_lt hnM
          exact_mod_cast Nat.succ_le_succ hMn
        have hmul : |(c n : ℝ)| * B.bumps n y ≤ |(c n : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left (B.le_one n y) (abs_nonneg _)
        linarith
    · push Not at hex
      rw [bumpSeriesFun_of_not_mem B c hex]
      have hSM : S M y = 0 := by
        dsimp only [S]
        apply Finset.sum_eq_zero
        intro i _
        rw [B.zero_outside i y (hex i), mul_zero]
      rw [hSM, sub_self, abs_zero]
      positivity
  have hunif : TendstoUniformly S (bumpSeriesFun B c) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨M₀, hM₀⟩
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM y => ?_⟩
    have hlt : 1 / ((M + 1 : ℕ) : ℝ) < ε := by
      have hM_lt : 1 / ε < ((M + 1 : ℕ) : ℝ) := by
        have hle : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        push_cast
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
      have h1 := (div_lt_iff₀ hε).mp hM_lt
      linarith
    exact lt_of_le_of_lt (hbound M y) hlt
  exact hunif.continuous (Filter.Frequently.of_forall hS_cont)

/-- Continuous map `HilbertCubeCoords → C(K, ℝ)` embedding the Hilbert cube via `B`. -/
noncomputable def bumpSeriesMap {K : Type*} [TopologicalSpace K]
    (B : DisjointBumps K) (c : HilbertCubeCoords) : C(K, ℝ) :=
  ⟨bumpSeriesFun B c, continuous_bumpSeriesFun B c⟩

/-- The Hilbert-cube embedding `bumpSeriesMap B : HilbertCubeCoords → C(K, ℝ)` is continuous
with respect to the product topology on `HilbertCubeCoords` and the sup norm on `C(K, ℝ)`. -/
theorem continuous_bumpSeriesMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (B : DisjointBumps K) :
    Continuous (bumpSeriesMap B) := by
  rw [continuous_iff_continuousAt]
  intro c₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  rcases exists_nat_gt (2 / δ) with ⟨M, hM⟩
  have htail : 2 / ((M + 1 : ℕ) : ℝ) < δ := by
    have hlt : 2 / δ < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))]
    have h1 := (div_lt_iff₀ hδ).mp hlt
    linarith
  let V : Set HilbertCubeCoords :=
    ⋂ i ∈ (Finset.range M : Set ℕ),
      { c : HilbertCubeCoords | |(c i : ℝ) - (c₀ i : ℝ)| < δ / 2 }
  have hV_open : IsOpen V := by
    refine (Finset.range M).finite_toSet.isOpen_biInter fun i _ => ?_
    have hcont_i : Continuous (fun c : HilbertCubeCoords => |(c i : ℝ) - (c₀ i : ℝ)|) :=
      continuous_abs.comp ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const)
    exact isOpen_lt hcont_i continuous_const
  have hc₀V : c₀ ∈ V := by
    simp only [V, Set.mem_iInter, Finset.mem_coe, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _
    exact half_pos hδ
  filter_upwards [hV_open.mem_nhds hc₀V] with c hcV
  let r : ℝ := max (δ / 2) (2 / ((M + 1 : ℕ) : ℝ))
  have hr_nonneg : 0 ≤ r := le_trans (half_pos hδ).le (le_max_left _ _)
  have hr_lt : r < δ := max_lt (half_lt_self hδ) htail
  have hdist_le : dist (bumpSeriesMap B c) (bumpSeriesMap B c₀) ≤ r := by
    rw [ContinuousMap.dist_le hr_nonneg]
    intro y
    rw [Real.dist_eq]
    change |bumpSeriesFun B c y - bumpSeriesFun B c₀ y| ≤ r
    by_cases hex : ∃ n, y ∈ B.opens n
    · rcases hex with ⟨n, hyn⟩
      rw [bumpSeriesFun_of_mem B c hyn, bumpSeriesFun_of_mem B c₀ hyn]
      have hfact : (c n : ℝ) * B.bumps n y - (c₀ n : ℝ) * B.bumps n y =
          ((c n : ℝ) - (c₀ n : ℝ)) * B.bumps n y := by ring
      rw [hfact, abs_mul, abs_of_nonneg (B.nonneg n y)]
      have hmul : |(c n : ℝ) - (c₀ n : ℝ)| * B.bumps n y ≤ |(c n : ℝ) - (c₀ n : ℝ)| := by
        have := mul_le_mul_of_nonneg_left (B.le_one n y) (abs_nonneg ((c n : ℝ) - (c₀ n : ℝ)))
        linarith
      by_cases hnM : n < M
      · have hc_n : |(c n : ℝ) - (c₀ n : ℝ)| < δ / 2 := by
          simp only [V, Set.mem_iInter, Finset.mem_coe, Finset.mem_range, Set.mem_ofPred_eq] at hcV
          exact hcV n hnM
        exact le_trans (le_trans hmul hc_n.le) (le_max_left _ _)
      · have h1 : |(c n : ℝ)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := abs_le.mpr (c n).2
        have h2 : |(c₀ n : ℝ)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := abs_le.mpr (c₀ n).2
        have htri : |(c n : ℝ) - (c₀ n : ℝ)| ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
          have habs := abs_sub (c n : ℝ) (c₀ n : ℝ)
          have hsum : 1 / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) = 2 / ((n + 1 : ℕ) : ℝ) := by ring
          linarith
        have hinv : 2 / ((n + 1 : ℕ) : ℝ) ≤ 2 / ((M + 1 : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have hMn : M ≤ n := Nat.le_of_not_lt hnM
          exact_mod_cast Nat.succ_le_succ hMn
        exact le_trans (le_trans hmul (htri.trans hinv)) (le_max_right _ _)
    · push Not at hex
      rw [bumpSeriesFun_of_not_mem B c hex, bumpSeriesFun_of_not_mem B c₀ hex, sub_self, abs_zero]
      exact hr_nonneg
  exact lt_of_le_of_lt hdist_le hr_lt

/-- **Explicit compact Hilbert cube inside `C(K, ℝ)`** for any compact Hausdorff space `K`
with `Infinite K`, built from disjointly supported Urysohn bumps (`canonicalBumps K`). -/
noncomputable def hilbertCubeC (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] : Set C(K, ℝ) :=
  Set.range (bumpSeriesMap (canonicalBumps K))

/-- `hilbertCubeC K` is a compact subset of `C(K, ℝ)`. -/
theorem isCompact_hilbertCubeC (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    IsCompact (hilbertCubeC K) :=
  isCompact_range (continuous_bumpSeriesMap (canonicalBumps K))

/-- **Explicit `ε`-separated family in `hilbertCubeC K`:** For every `ε > 0`, exhibiting the
`2 ^ ⌊1 / (2 * ε)⌋` binary bump combinations yields an `ε`-separated finite subset of
`hilbertCubeC K` of exact cardinality `2 ^ ⌊1 / (2 * ε)⌋`. -/
theorem exists_epsSeparated_hilbertCubeC (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset C(K, ℝ),
      IsEpsSeparated (hilbertCubeC K) ε F ∧ F.card = 2 ^ Nat.floor (1 / (2 * ε)) := by
  classical
  let B := canonicalBumps K
  let d : ℕ := Nat.floor (1 / (2 * ε))
  let mkCoord : (Fin d → Bool) → HilbertCubeCoords := fun b n =>
    ⟨if h : n < d then (if b ⟨n, h⟩ then 1 / ((n + 1 : ℕ) : ℝ) else 0) else 0, by
      have hnn : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      split_ifs <;> constructor <;> linarith⟩
  let pt : (Fin d → Bool) → C(K, ℝ) := fun b => bumpSeriesMap B (mkCoord b)
  have hpt_sep : ∀ b₁ b₂, b₁ ≠ b₂ → ε < dist (pt b₁) (pt b₂) := by
    intro b₁ b₂ hne
    have hex : ∃ i : Fin d, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
      intro hd0; have := i.isLt; omega))
    have hd_le : (d : ℝ) ≤ 1 / (2 * ε) := Nat.floor_le (by positivity)
    have h2e_le : 2 * ε ≤ 1 / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hd_le
      linarith
    have hi_le_d : ((i.val + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast i.isLt
    have hinv_le : 1 / (d : ℝ) ≤ 1 / ((i.val + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hi_le_d
    have hpt_val : dist (pt b₁ (B.pts i.val)) (pt b₂ (B.pts i.val)) = 1 / ((i.val + 1 : ℕ) : ℝ) := by
      dsimp only [pt, bumpSeriesMap]
      change dist (bumpSeriesFun B (mkCoord b₁) (B.pts i.val))
        (bumpSeriesFun B (mkCoord b₂) (B.pts i.val)) = _
      rw [bumpSeriesFun_at_pt, bumpSeriesFun_at_pt, Real.dist_eq]
      dsimp only [mkCoord]
      simp only [i.isLt, ↓reduceDIte]
      have hnn : (0 : ℝ) ≤ 1 / ((i.val + 1 : ℕ) : ℝ) := by positivity
      cases hb1 : b₁ i <;> cases hb2 : b₂ i
      · exact absurd (hb1.trans hb2.symm) hi
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hnn]
      · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, abs_of_nonneg hnn]
      · exact absurd (hb1.trans hb2.symm) hi
    have hle_dist : dist (pt b₁ (B.pts i.val)) (pt b₂ (B.pts i.val)) ≤ dist (pt b₁) (pt b₂) :=
      ContinuousMap.dist_apply_le_dist (B.pts i.val)
    linarith
  have hpt_inj : Function.Injective pt := by
    intro b₁ b₂ heq
    by_contra hne
    have hgt := hpt_sep b₁ b₂ hne
    rw [heq, dist_self] at hgt
    linarith
  let F : Finset C(K, ℝ) := Finset.univ.image pt
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨b, _, rfl⟩
    exact ⟨mkCoord b, rfl⟩
  · intro f hf g hg hfg
    rcases Finset.mem_image.mp hf with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨b₂, _, rfl⟩
    exact hpt_sep b₁ b₂ (fun h => hfg (congrArg pt h))
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_pi]
    simp [d]

/-- Lower bound on `sepCount (hilbertCubeC K) ε`: at least `2 ^ ⌊1 / (2 * ε)⌋` for all `ε > 0`. -/
theorem hilbertCubeC_sepCount_ge (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] {ε : ℝ} (hε : 0 < ε) :
    2 ^ Nat.floor (1 / (2 * ε)) ≤ sepCount (hilbertCubeC K) ε := by
  rcases exists_epsSeparated_hilbertCubeC K hε with ⟨F, hF, hcard⟩
  rw [← hcard]
  exact le_sepCount_of_isCompact (isCompact_hilbertCubeC K) hε hF

/-- **Rung 3 super-polynomial growth in `C(K, ℝ)`:** For any compact Hausdorff space `K`
with `Infinite K`, every fixed degree `N : ℕ`, and every `C > 0`, there exists `ε₀ > 0`
such that `(C / ε) ^ N < sepCount (hilbertCubeC K) ε` for all `0 < ε < ε₀`. -/
theorem hilbertCubeC_superpolynomial (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] (N : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (C / ε) ^ N < (sepCount (hilbertCubeC K) ε : ℝ) := by
  rcases exists_eps_pow_lt_two_pow_floor N hC with ⟨ε₀, hε₀, hbound⟩
  refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
  exact lt_of_lt_of_le (hbound ε hε hεlt) (Nat.cast_le.mpr (hilbertCubeC_sepCount_ge K hε))

/-- Concrete instantiation of `hilbertCubeC` on the TimingSpace delay-history space
`DelayHistory τ = C(CouplingSpace.DelayWindow τ, ℝ)` (`τ > 0`). -/
noncomputable def hilbertCubeDelay (τ : ℝ) (hτ : 0 < τ) : Set (DelayHistory τ) :=
  letI : Infinite (CouplingSpace.DelayWindow τ) := CouplingSpace.infinite_delayWindow hτ
  hilbertCubeC (CouplingSpace.DelayWindow τ)

/-- `hilbertCubeDelay τ hτ` is compact in `DelayHistory τ`. -/
theorem isCompact_hilbertCubeDelay {τ : ℝ} (hτ : 0 < τ) :
    IsCompact (hilbertCubeDelay τ hτ) := by
  let _ : Infinite (CouplingSpace.DelayWindow τ) := CouplingSpace.infinite_delayWindow hτ
  exact isCompact_hilbertCubeC (CouplingSpace.DelayWindow τ)

/-- `hilbertCubeDelay τ hτ` beats every polynomial `(C / ε) ^ N` as `ε → 0⁺`. -/
theorem hilbertCubeDelay_superpolynomial {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (C / ε) ^ N < (sepCount (hilbertCubeDelay τ hτ) ε : ℝ) := by
  let _ : Infinite (CouplingSpace.DelayWindow τ) := CouplingSpace.infinite_delayWindow hτ
  exact hilbertCubeC_superpolynomial (CouplingSpace.DelayWindow τ) N hC

/-! ## Section 8: Headline — One Unified Metric-Entropy Ladder (`metric_entropy_ladder`) -/

/-- **Headline (`metric_entropy_ladder`) — One Strict Order Across All Three Rungs:**
Measured by the single metric-entropy functional `sepCount S ε` (maximum cardinality of an
`ε`-separated finite subset of `S`, sandwiched with `ε`-covering numbers by
`sepCount_le_cover_card` and `exists_closedBall_cover_of_isCompact`):

1. **Rung 1 (bounded-length proof traces):** `sepCount (enc '' boundedTraces k L) ε ≤ k ^ (L + 1)`
   for every `ε : ℝ`, independent of `ε`.
2. **Rung 2 (clocked model in a bounded region `B ⊆ ClockedState N` with interior ball
   `Metric.closedBall x₀ r ⊆ B ⊆ Metric.closedBall x₁ R`, `N ≥ 1`):** for `0 < ε ≤ R`,
   `(r / ε) ^ N < sepCount B ε ≤ (3 * R / ε) ^ N` (polynomial of degree `N` in `1 / ε`).
3. **Strict three-rung ordering as `ε → 0⁺`:** there exists `ε₀ > 0` such that for every
   `0 < ε < ε₀`,
   `sepCount (enc '' boundedTraces k L) ε < sepCount B ε < sepCount (hilbertCubeC K) ε`
   and `sepCount B ε < sepCount hilbertCubeL2 ε`.
4. **Top rung beats every fixed `M`:** for *every* fixed dimension `M : ℕ` and *every*
   constant `C > 0`, there exists `ε₁ > 0` such that for all `0 < ε < ε₁`,
   `(C / ε) ^ M < sepCount (hilbertCubeC K) ε` and `(C / ε) ^ M < sepCount hilbertCubeL2 ε`.

**Finite-precision record-side note:** Finite precision (and physical resource bounds such as
`MeasurabilityHorizon.LloydResourceBound`) is the honest record-side regime: it caps `ε` from
below at a positive floor `ε_min > 0`. Above a fixed floor `ε ≥ ε_min`, the limit `ε → 0⁺` is
cut off and discrete-grid states reverse L1 (`L1_reverses_finitePrecision`). This theorem
compares the scaling classes as tolerance `ε` is refined below `ε₀`. -/
theorem metric_entropy_ladder
    {X : Type*} [PseudoMetricSpace X]
    {k L N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (enc : FiniteTrace k → X)
    {B : Set (ClockedState N)} (x₀ x₁ : ClockedState N) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hsub : Metric.closedBall x₀ r ⊆ B) (hsup : B ⊆ Metric.closedBall x₁ R)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    -- (1) Rung 1 is constant in ε
    (∀ ε : ℝ, sepCount (enc '' boundedTraces k L) ε ≤ k ^ (L + 1)) ∧
    -- (2) Rung 2 is polynomial of degree N in 1 / ε
    (∀ ε : ℝ, 0 < ε → ε ≤ R →
      (r / ε) ^ N < (sepCount B ε : ℝ) ∧ (sepCount B ε : ℝ) ≤ (3 * R / ε) ^ N) ∧
    -- (3) Strict three-rung ordering for all 0 < ε < ε₀
    (∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      sepCount (enc '' boundedTraces k L) ε < sepCount B ε ∧
      sepCount B ε < sepCount (hilbertCubeC K) ε ∧
      sepCount B ε < sepCount hilbertCubeL2 ε) ∧
    -- (4) Top rung beats every fixed dimension M and constant C > 0
    (∀ (M : ℕ) (C : ℝ), 0 < C → ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (C / ε) ^ M < (sepCount (hilbertCubeC K) ε : ℝ) ∧
      (C / ε) ^ M < (sepCount hilbertCubeL2 ε : ℝ)) := by
  have hrung1 : ∀ ε : ℝ, sepCount (enc '' boundedTraces k L) ε ≤ k ^ (L + 1) :=
    fun ε => trace_sepCount_le hk L enc ε
  have hrung2 : ∀ ε : ℝ, 0 < ε → ε ≤ R →
      (r / ε) ^ N < (sepCount B ε : ℝ) ∧ (sepCount B ε : ℝ) ≤ (3 * R / ε) ^ N := by
    intro ε hε hεR
    have hbdd_ball : BddAbove { n : ℕ | ∃ F : Finset (ClockedState N),
        IsEpsSeparated (Metric.closedBall x₁ R) ε F ∧ F.card = n } :=
      sepCount_bddAbove_of_isCompact (isCompact_closedBall x₁ R) hε
    have hbdd_B : BddAbove { n : ℕ | ∃ F : Finset (ClockedState N),
        IsEpsSeparated B ε F ∧ F.card = n } := by
      rcases hbdd_ball with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro n ⟨F, hF, rfl⟩
      exact hM ⟨F, ⟨hF.1.trans hsup, hF.2⟩, rfl⟩
    have hlow : (r / ε) ^ N < (sepCount B ε : ℝ) :=
      lt_of_lt_of_le (clocked_closedBall_sepCount_gt hN x₀ hr hε)
        (Nat.cast_le.mpr (sepCount_mono hsub hbdd_B))
    have hhigh : (sepCount B ε : ℝ) ≤ (3 * R / ε) ^ N :=
      clocked_subset_closedBall_sepCount_le x₁ hR hsup hε hεR
    exact ⟨hlow, hhigh⟩
  refine ⟨hrung1, hrung2, ?_, ?_⟩
  · -- Strict three-rung ordering for 0 < ε < ε₀
    rcases exists_eps_pow_lt_two_pow_floor N (by positivity : (0 : ℝ) < 3 * R) with
      ⟨ε_top, hε_top, htop⟩
    let ε_bot : ℝ := r / ((k ^ (L + 1) : ℕ) : ℝ)
    have hk_pow_pos : (0 : ℝ) < ((k ^ (L + 1) : ℕ) : ℝ) := by
      have : 0 < k ^ (L + 1) := pow_pos (by omega) _
      exact_mod_cast this
    have hε_bot : 0 < ε_bot := div_pos hr hk_pow_pos
    let ε₀ : ℝ := min (min ε_bot ε_top) R
    have hε₀ : 0 < ε₀ := lt_min (lt_min hε_bot hε_top) hR
    refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
    have hε_lt_bot : ε < ε_bot := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt_top : ε < ε_top := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
    have hε_le_R : ε ≤ R := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
    have h12 : sepCount (enc '' boundedTraces k L) ε < sepCount B ε := by
      have hdiv_gt : ((k ^ (L + 1) : ℕ) : ℝ) < r / ε := by
        rw [lt_div_iff₀ hε]
        have h1 := (lt_div_iff₀ hk_pow_pos).mp hε_lt_bot
        linarith
      have h1_le : (1 : ℝ) ≤ r / ε := by
        have hk1 : (1 : ℝ) ≤ ((k ^ (L + 1) : ℕ) : ℝ) := by
          have : 1 ≤ k ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
          exact_mod_cast this
        linarith
      have hpow_ge : r / ε ≤ (r / ε) ^ N := by
        calc
          r / ε = (r / ε) ^ 1 := (pow_one _).symm
          _ ≤ (r / ε) ^ N := pow_le_pow_right₀ h1_le hN
      have hreal : (sepCount (enc '' boundedTraces k L) ε : ℝ) < (sepCount B ε : ℝ) := by
        have hle1 : (sepCount (enc '' boundedTraces k L) ε : ℝ) ≤ ((k ^ (L + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hrung1 ε)
        have hlt2 : (r / ε) ^ N < (sepCount B ε : ℝ) := (hrung2 ε hε hε_le_R).1
        linarith
      exact Nat.cast_lt.mp hreal
    have h23_C : sepCount B ε < sepCount (hilbertCubeC K) ε := by
      have hreal : (sepCount B ε : ℝ) < (sepCount (hilbertCubeC K) ε : ℝ) :=
        calc
          (sepCount B ε : ℝ) ≤ (3 * R / ε) ^ N := (hrung2 ε hε hε_le_R).2
          _ < ((2 ^ Nat.floor (1 / (2 * ε)) : ℕ) : ℝ) := htop ε hε hε_lt_top
          _ ≤ (sepCount (hilbertCubeC K) ε : ℝ) := Nat.cast_le.mpr (hilbertCubeC_sepCount_ge K hε)
      exact Nat.cast_lt.mp hreal
    have h23_l2 : sepCount B ε < sepCount hilbertCubeL2 ε := by
      have hreal : (sepCount B ε : ℝ) < (sepCount hilbertCubeL2 ε : ℝ) :=
        calc
          (sepCount B ε : ℝ) ≤ (3 * R / ε) ^ N := (hrung2 ε hε hε_le_R).2
          _ < ((2 ^ Nat.floor (1 / (2 * ε)) : ℕ) : ℝ) := htop ε hε hε_lt_top
          _ ≤ (sepCount hilbertCubeL2 ε : ℝ) := Nat.cast_le.mpr (hilbertCubeL2_sepCount_ge hε)
      exact Nat.cast_lt.mp hreal
    exact ⟨h12, h23_C, h23_l2⟩
  · -- Top rung beats every fixed dimension M and C > 0
    intro M C hC
    rcases exists_eps_pow_lt_two_pow_floor M hC with ⟨ε₁, hε₁, hbound⟩
    refine ⟨ε₁, hε₁, fun ε hε hεlt => ?_⟩
    exact ⟨lt_of_lt_of_le (hbound ε hε hεlt) (Nat.cast_le.mpr (hilbertCubeC_sepCount_ge K hε)),
           lt_of_lt_of_le (hbound ε hε hεlt) (Nat.cast_le.mpr (hilbertCubeL2_sepCount_ge hε))⟩

/-! ## Section 9: Link to `CouplingSpace` (TimingSpace) — The Upper Rung Is Derived, Not Assumed -/

/-- **Upper rung derived from non-gridded continuum coupling (general `K`):**
Given any compact Hausdorff space `K` with `Infinite K` and any strictly positive linear
coupling functional `I : CouplingSpace.StrictlyPositiveCoupling K` (coupling spread over `K`
with no finite grid):
1. No finite sample grid `S : Finset K` determines `I.eval` on `C(K, ℝ)` (even via an
   arbitrary nonlinear decoder), and `C(K, ℝ)` is infinite-dimensional
   (`CouplingSpace.T2_continuum_coupling_creates_space`).
2. That forced state space `C(K, ℝ)` contains an explicit compact set `H = hilbertCubeC K`
   whose `ε`-separated count exceeds `(C / ε) ^ M` for every fixed `M : ℕ` and `C > 0` as
   `ε → 0⁺`.
3. For every bounded-length proof-trace encoding (`k ≥ 2`) and every bounded clocked state
   region `B ⊆ ClockedState N` (`N ≥ 1`, containing a ball of radius `r > 0`), there exists
   `ε₀ > 0` such that `sepCount (enc '' boundedTraces k L) ε < sepCount B ε < sepCount H ε`
   for all `0 < ε < ε₀`.

Thus the upper rung of the dimensionality ladder is **derived** from non-gridded coupling
over `K`, rather than assumed through a circular wrapper. -/
theorem upper_rung_from_continuum_coupling
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (I : CouplingSpace.StrictlyPositiveCoupling K) :
    -- (1) Non-gridded coupling forces infinite-dimensional C(K, ℝ) and separates every finite grid
    (¬ FiniteDimensional ℝ C(K, ℝ) ∧
     ∀ S : Finset K, ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : C(K, ℝ), I.eval f = Φ (fun s => f s.1)) ∧
    -- (2) C(K, ℝ) contains a compact set H whose metric entropy beats every fixed degree M
    (∃ H : Set C(K, ℝ), IsCompact H ∧
      (∀ (M : ℕ) (C : ℝ), 0 < C → ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        (C / ε) ^ M < (sepCount H ε : ℝ)) ∧
      -- (3) H strictly tops every bounded trace set and every bounded ℝ^N clocked set for ε < ε₀
      (∀ {X : Type*} [PseudoMetricSpace X] {k L N : ℕ} (_ : 2 ≤ k) (_ : 1 ≤ N)
        (enc : FiniteTrace k → X) {B : Set (ClockedState N)} (x₀ x₁ : ClockedState N)
        {r R : ℝ} (_ : 0 < r) (_ : 0 < R)
        (_ : Metric.closedBall x₀ r ⊆ B) (_ : B ⊆ Metric.closedBall x₁ R),
        ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          sepCount (enc '' boundedTraces k L) ε < sepCount B ε ∧
          sepCount B ε < sepCount H ε)) := by
  refine ⟨⟨CouplingSpace.not_finiteDimensional_continuousMap_of_infinite,
    fun S => CouplingSpace.no_finite_grid_determines_coupling I S⟩,
    ⟨hilbertCubeC K, isCompact_hilbertCubeC K,
     fun M C hC => hilbertCubeC_superpolynomial K M hC,
     fun {_} _ {_ _ _} hk hN enc {_} x₀ x₁ {_ _} hr hR hsub hsup => ?_⟩⟩
  rcases (metric_entropy_ladder hk hN enc x₀ x₁ hr hR hsub hsup K).2.2.1 with ⟨ε₀, hε₀, hord⟩
  exact ⟨ε₀, hε₀, fun ε hε hεlt => ⟨(hord ε hε hεlt).1, (hord ε hε hεlt).2.1⟩⟩

/-- **TimingSpace instantiation (`DelayWindow τ = [-τ, 0]`, `τ > 0`):**
Distributed-delay coupling across `[-τ, 0]` (`CouplingSpace.T2_time_delay_instance`)
separates every finite time grid for every strictly positive continuous delay kernel `w`,
cannot factor its future drive `delayFutureDrive w` through any clocked lag stack
`ClockedLagState L N`, and forces the state space `DelayHistory τ = C([-τ, 0], ℝ)`
containing the compact set `hilbertCubeDelay τ hτ` whose `ε`-separated count strictly beats
every bounded trace set and every bounded `ℝ^N` clocked model for sufficiently small `ε > 0`. -/
theorem upper_rung_from_delay_coupling {τ : ℝ} (hτ : 0 < τ) :
    -- (1) Distributed-delay coupling separates every finite sample grid and refuses every clocked stack
    (¬ FiniteDimensional ℝ (DelayHistory τ) ∧
     ∀ (w : DelayHistory τ) (hw : ∀ s, 0 < w s),
       (∀ S : Finset (CouplingSpace.DelayWindow τ),
         ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : DelayHistory τ,
           (CouplingSpace.delayIntegralCoupling hτ w hw).eval f = Φ (fun s => f s.1)) ∧
       (∀ (L N : ℕ),
         ¬ ∃ (P : DelayHistory τ →ₗ[ℝ] CouplingSpace.ClockedLagState L N)
             (Φ : CouplingSpace.ClockedLagState L N → (Set.Icc (0 : ℝ) τ → ℝ)),
           ∀ f : DelayHistory τ, CouplingSpace.delayFutureDrive w f = Φ (P f))) ∧
    -- (2) DelayHistory τ contains the compact Hilbert cube hilbertCubeDelay τ hτ
    (IsCompact (hilbertCubeDelay τ hτ) ∧
     (∀ (M : ℕ) (C : ℝ), 0 < C → ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
       (C / ε) ^ M < (sepCount (hilbertCubeDelay τ hτ) ε : ℝ)) ∧
     (∀ {X : Type*} [PseudoMetricSpace X] {k L N : ℕ} (_ : 2 ≤ k) (_ : 1 ≤ N)
       (enc : FiniteTrace k → X) {B : Set (ClockedState N)} (x₀ x₁ : ClockedState N)
       {r R : ℝ} (_ : 0 < r) (_ : 0 < R)
       (_ : Metric.closedBall x₀ r ⊆ B) (_ : B ⊆ Metric.closedBall x₁ R),
       ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
         sepCount (enc '' boundedTraces k L) ε < sepCount B ε ∧
         sepCount B ε < sepCount (hilbertCubeDelay τ hτ) ε)) := by
  let _ : Infinite (CouplingSpace.DelayWindow τ) := CouplingSpace.infinite_delayWindow hτ
  have hT2 := CouplingSpace.T2_time_delay_instance hτ
  refine ⟨⟨not_finiteDimensional_delayHistory hτ,
      fun w hw => ⟨fun S => (hT2.2.2.2 w hw).1 S |>.2, (hT2.2.2.2 w hw).2⟩⟩,
    ⟨isCompact_hilbertCubeDelay hτ,
     fun M C hC => hilbertCubeDelay_superpolynomial hτ M hC,
     fun {_} _ {_ _ _} hk hN enc {_} x₀ x₁ {_ _} hr hR hsub hsup => ?_⟩⟩
  rcases (metric_entropy_ladder hk hN enc x₀ x₁ hr hR hsub hsup
    (CouplingSpace.DelayWindow τ)).2.2.1 with ⟨ε₀, hε₀, hord⟩
  exact ⟨ε₀, hε₀, fun ε hε hεlt => ⟨(hord ε hε hεlt).1, (hord ε hε hεlt).2.1⟩⟩

/-- **Spatial instantiation (`SpatialPatch d a b`, `1 ≤ d`, `∀ i, a i < b i`):**
Non-gridded spatial integral coupling (`CouplingSpace.T2_spatial_patch_instance`) separates
every finite sensor grid for every strictly positive continuous spatial kernel `w` and
forces `C(SpatialPatch d a b, ℝ)` containing the compact set
`hilbertCubeC (CouplingSpace.SpatialPatch d a b)` whose metric entropy beats every fixed
dimension `M`. -/
theorem upper_rung_from_spatial_coupling {d : ℕ} (hd : 1 ≤ d)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    letI : CompactSpace (CouplingSpace.SpatialPatch d a b) :=
      CouplingSpace.compactSpace_spatialPatch a b
    letI : Infinite (CouplingSpace.SpatialPatch d a b) :=
      CouplingSpace.infinite_spatialPatch hd hab
    (¬ FiniteDimensional ℝ C(CouplingSpace.SpatialPatch d a b, ℝ) ∧
     ∀ (w : C(CouplingSpace.SpatialPatch d a b, ℝ)) (hw : ∀ x, 0 < w x),
       ∀ S : Finset (CouplingSpace.SpatialPatch d a b),
         ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : C(CouplingSpace.SpatialPatch d a b, ℝ),
           (CouplingSpace.spatialIntegralCoupling hab w hw).eval f = Φ (fun s => f s.1)) ∧
    IsCompact (hilbertCubeC (CouplingSpace.SpatialPatch d a b)) ∧
    (∀ (M : ℕ) (C : ℝ), 0 < C → ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (C / ε) ^ M < (sepCount (hilbertCubeC (CouplingSpace.SpatialPatch d a b)) ε : ℝ)) := by
  let _ : CompactSpace (CouplingSpace.SpatialPatch d a b) :=
    CouplingSpace.compactSpace_spatialPatch a b
  let _ : Infinite (CouplingSpace.SpatialPatch d a b) :=
    CouplingSpace.infinite_spatialPatch hd hab
  have hT2 := CouplingSpace.T2_spatial_patch_instance hd hab
  exact ⟨⟨hT2.1, fun w hw S => (hT2.2.2.1 w hw S).2⟩,
    isCompact_hilbertCubeC (CouplingSpace.SpatialPatch d a b),
    fun M C hC => hilbertCubeC_superpolynomial (CouplingSpace.SpatialPatch d a b) M hC⟩

end Unification.BitFromIt.DimensionLadder

#print axioms Unification.BitFromIt.DimensionLadder.L1_trace_lt_clocked
#print axioms Unification.BitFromIt.DimensionLadder.L1_reverses_finitePrecision
#print axioms Unification.BitFromIt.DimensionLadder.isMeagre_of_sigmaCompact
#print axioms Unification.BitFromIt.DimensionLadder.single_trajectory_isMeagre
#print axioms Unification.BitFromIt.DimensionLadder.infiniteDimensional_iff_no_linear_injection
#print axioms Unification.BitFromIt.DimensionLadder.L2_clocked_lt_unclocked
#print axioms Unification.BitFromIt.DimensionLadder.dimension_ladder_category
#print axioms Unification.BitFromIt.DimensionLadder.L2_not_cardinal
#print axioms Unification.BitFromIt.DimensionLadder.trace_sepCount_le
#print axioms Unification.BitFromIt.DimensionLadder.clocked_bounded_sepCount_le
#print axioms Unification.BitFromIt.DimensionLadder.isCompact_hilbertCubeL2
#print axioms Unification.BitFromIt.DimensionLadder.hilbertCubeL2_superpolynomial
#print axioms Unification.BitFromIt.DimensionLadder.isCompact_hilbertCubeC
#print axioms Unification.BitFromIt.DimensionLadder.hilbertCubeC_superpolynomial
#print axioms Unification.BitFromIt.DimensionLadder.metric_entropy_ladder
#print axioms Unification.BitFromIt.DimensionLadder.upper_rung_from_continuum_coupling
#print axioms Unification.BitFromIt.DimensionLadder.upper_rung_from_delay_coupling
#print axioms Unification.BitFromIt.DimensionLadder.upper_rung_from_spatial_coupling

