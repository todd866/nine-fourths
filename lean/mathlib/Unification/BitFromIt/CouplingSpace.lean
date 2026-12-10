import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma
import Unification.BitFromIt.FiniteLifts

/-!
# Coupling Without a Grid Creates the State Space (T1–T4)

Formal companion to *Bit from It: Proofs, Ideas, and Machine-Checked Mathematics*.

## Core Thesis: The Upper Rung Is Derived, Not Premised

In `Unification.BitFromIt.DimensionLadder`, the upper rung was introduced through a
structure (`UnclockedStateSpace`) whose only field was `¬ FiniteDimensional ℝ E`. This
module replaces that circular premise by deriving the infinite-dimensional state space
directly from the structure of coupling:

- **T1 (Clocked / gridded coupling gives a fixed finite space):** `N` parts coupled across
  a finite grid `K` (`Fintype K`) have state space `GriddedState K N := K → Fin N → ℝ` of
  finite linear dimension `Fintype.card K * N`. In particular, `N` parts coupled at fixed
  integer lags of at most `L` ticks have stacked state space `ClockedLagState L N :=
  Fin L → Fin N → ℝ` of `finrank = N * L`, and the future trajectory of every such system
  factors through a single point of that fixed `N * L`-dimensional space. On a finite
  space-time grid (`L` ticks × `M` token or spatial slots × `N` channels), the dimension
  is `L * M * N`.
- **T2 (Coupling over a non-gridded continuum `K` creates `C(K, ℝ)`):** Let `K` be any
  compact Hausdorff space with infinitely many points (`Infinite K`). Coupling whose
  support is spread across `K` without a finite grid requires a state that is a continuous
  profile on `K`, i.e. a point of `C(K, ℝ)`. We prove:
  1. `C(K, ℝ)` is infinite-dimensional (`¬ FiniteDimensional ℝ C(K, ℝ)`) and in fact has
     strictly uncountable algebraic dimension (`Cardinal.aleph0 < Module.rank ℝ C(K, ℝ)`).
  2. For every strictly positive linear coupling functional `I` on `C(K, ℝ)` and every
     finite sample grid `S : Finset K`, there exist two profiles agreeing at every point of
     `S` that yield strictly different coupled outputs `I f ≠ I g`. Hence no function
     (even nonlinear) of finitely many point samples on `K` determines `I`.
  3. No finite-dimensional linear stack (such as `ClockedLagState L N`), paired with any
     decoder (even nonlinear), can factor an injective coupling operator on `C(K, ℝ)`.
  We then instantiate T2 on two symmetric domains:
  - **Time (`DelayWindow τ := Set.Icc (-τ) 0`, `τ > 0`):** continuous delay histories,
    with an explicit proof via linear independence of the monomials `t ↦ tⁿ`, an explicit
    distributed-delay integral coupling with any positive continuous kernel `w` (including
    the uniform kernel `w ≡ 1`), and an injective moving-window distributed-delay drive
    `delayFutureDrive` that cannot factor through any `ClockedLagState L N`.
  - **Space (`SpatialPatch d a b := ∏ i : Fin d, [a i, b i]`, `1 ≤ d`, `∀ i, a i < b i`):**
    a `d`-dimensional spatial region (e.g. a 1D cable, 2D membrane patch, or 3D
    extracellular field), with an explicit spatial integral coupling against `d`-dimensional
    Lebesgue measure separating every finite spatial sensor grid.
- **T3 (Relational growth):** For `n` parts with pairwise uncertain lags, the space of
  unordered-pair parameters `UnorderedPair n → ℝ` — equivalently, symmetric zero-diagonal
  lag matrices `Mᵀ = M, M i i = 0`, or skew-symmetric relative-timing matrices `Mᵀ = -M` —
  has exact linear dimension `n * (n - 1) / 2`. Clock-derived pairwise differences
  `t i - t j` form a subspace of dimension only `n - 1` (for `n ≥ 1`), leaving
  `(n - 1) * (n - 2) / 2` non-clocked cycle-timing degrees of freedom (strictly positive
  for every `n ≥ 3`). For `n ≥ 4`, `n * (n - 1) / 2` strictly exceeds the `n` per-part
  coordinates. When each pair carries its own continuum profile in `C(K, ℝ)`, the joint
  space `UnorderedPair n → C(K, ℝ)` is already infinite-dimensional for `n ≥ 2`, while
  every `m`-mode linear truncation per pair has `finrank = m * (n * (n - 1) / 2)`.
- **T4 (Noise is not timing — answer to Maass–Orponen 1998 and Maass–Sontag 1999):**
  Additive i.i.d. noise on a fixed finite state space `Fin N → ℝ` leaves the state space
  unchanged (`finrank = N`; the linear span of all states reached across all initial
  conditions, noise realizations, and steps has `finrank ≤ N`, and conditioned on a noise
  realization the future remains a function of `Fin N → ℝ`). We do **not** claim to refute
  Maass–Orponen (1998) or Maass–Sontag (1999): their collapse theorems hold in their
  setting of a fixed finite-dimensional state space with exogenous analogue noise. What T2
  and T4 show is that coupling with uncertain timing (or non-gridded spatial support)
  leaves that setting entirely by changing the required state space from `ℝᴺ` to `C(K, ℝ)`.

## Symmetry of Time and Space & Modelling Premises

The time/space split belongs to the record; the mathematical theorems in Section 2 depend
only on `K` being a compact Hausdorff space with `Infinite K`. We do **not** claim that
physical space or physical time is continuous. The explicit modelling premise is that the
coupling's support is not finitely gridded (neither in lag times nor in spatial landing
sites). Clocked models (transformers, discrete-tick networks) are the gridded case on both
axes, with finite `K` for time steps and token positions.

## Dimension Notion

This module uses **plain linear dimension (D1: `Module.finrank`, `FiniteDimensional`,
`Module.rank`)** consistently across T1–T4. It does not prove D2 (Hausdorff or attractor
dimension) or D4 (`ε`-covering counts). In particular, per Mallet-Paret (1976) and Hale
(1988), dissipative delay equations can possess finite-dimensional global attractors inside
the infinite-dimensional ambient history space `C([-τ, 0], ℝ)`; T2 derives the linear
dimension of the required ambient state space, not the fractal dimension of an attractor.

## Epicycle Guard

- **Hypotheses that grew:** Relative to `DimensionLadder.UnclockedStateSpace` (which
  postulated `¬ FiniteDimensional ℝ E` directly), the hypotheses here are structural:
  compact Hausdorff `K` with `Infinite K`, and a strictly positive linear coupling
  functional (instantiated by positive continuous integral kernels on `[-τ, 0]` and on
  `SpatialPatch d a b`).
- **What is forbidden:**
  1. No finite grid `S : Finset K` of sample points determines a strictly positive coupling
     functional on `C(K, ℝ)`, even via an arbitrary nonlinear decoder (`no_finite_grid_determines_coupling`).
  2. No finite-dimensional linear encoding into a clocked stack `ClockedLagState L N` (or
     any finite-dimensional `V`), even with an arbitrary nonlinear decoder, can determine an
     injective distributed-delay drive (`delayFutureDrive_not_factored_by_clocked`).
  3. No single scalar clock per part (`Fin n → ℝ`) surjects onto skew-symmetric pairwise
     relative timings once `n ≥ 3` (`not_surjective_clockedDifferences`).
  4. No additive noise process on a fixed `Fin N → ℝ` ever raises the linear dimension of
     the state space or trajectory span above `N` (`noisy_span_finrank_le`).
- **What remains open:** Attractors inside `C(K, ℝ)` (D2), finite-precision `ε`-covering
  hierarchies (D4), and probabilistic analysis of stochastic differential equations.
-/

namespace Unification.BitFromIt.CouplingSpace

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators

/-! ## Section 1: T1 — Clocked / Gridded Coupling Gives a Fixed Finite Space -/

/-- State space of `N` parts coupled over a discrete index grid `K` (time ticks, spatial
voxels, token positions, or a product grid). -/
abbrev GriddedState (K : Type*) (N : ℕ) : Type _ := K → Fin N → ℝ

/-- State space of `N` parts coupled at fixed integer lags `0, 1, …, L - 1` (lags of at
most `L` ticks). -/
abbrev ClockedLagState (L N : ℕ) : Type := Fin L → Fin N → ℝ

/-- State space of `N` channels on a finite space-time grid of `L` time ticks and `M`
spatial or token positions. -/
abbrev SpacetimeGridState (L M N : ℕ) : Type := (Fin L × Fin M) → Fin N → ℝ

/-- Any finitely gridded coupling state space `GriddedState K N` is finite-dimensional. -/
theorem griddedState_finiteDimensional (K : Type*) [Fintype K] (N : ℕ) :
    FiniteDimensional ℝ (GriddedState K N) :=
  inferInstance

/-- The real linear dimension of `GriddedState K N` is `Fintype.card K * N`. -/
theorem griddedState_finrank (K : Type*) [Fintype K] (N : ℕ) :
    Module.finrank ℝ (GriddedState K N) = Fintype.card K * N := by
  rw [Module.finrank_pi_fintype]
  simp

/-- The clocked lag stack `ClockedLagState L N` is finite-dimensional over `ℝ`. -/
theorem clockedLagState_finiteDimensional (L N : ℕ) :
    FiniteDimensional ℝ (ClockedLagState L N) :=
  inferInstance

/-- The real linear dimension of `ClockedLagState L N` is `N * L`. -/
theorem clockedLagState_finrank (L N : ℕ) :
    Module.finrank ℝ (ClockedLagState L N) = N * L := by
  have h := griddedState_finrank (Fin L) N
  simpa [ClockedLagState, GriddedState, Fintype.card_fin, Nat.mul_comm] using h

/-- The finite space-time grid state space (`L` ticks × `M` positions × `N` channels) has
real linear dimension `L * M * N`. -/
theorem spacetimeGridState_finrank (L M N : ℕ) :
    Module.finrank ℝ (SpacetimeGridState L M N) = L * M * N := by
  have h := griddedState_finrank (Fin L × Fin M) N
  simpa [SpacetimeGridState, GriddedState, Fintype.card_prod, Fintype.card_fin] using h

/-- A clocked coupled system of `N` parts whose next-tick value depends on the stacked
history of at most `L` integer lags (`Fin L → Fin N → ℝ`). -/
structure ClockedLagSystem (L N : ℕ) where
  /-- Next-step value of all `N` parts as a function of the `L`-step lag stack. -/
  update : ClockedLagState L N → (Fin N → ℝ)

/-- One tick of the shift-register dynamics on `ClockedLagState L N`: slot `0` receives
`S.update s` and each earlier slot `k` shifts to `k + 1` (dropping lag `L - 1`). -/
def ClockedLagSystem.shiftStep {L N : ℕ} (S : ClockedLagSystem L N)
    (s : ClockedLagState L N) : ClockedLagState L N :=
  fun i =>
    if h : i.val = 0 then
      S.update s
    else
      s ⟨i.val - 1, by omega⟩

/-- The `L`-step lag stack of `S` after `t` ticks starting from initial stack `s₀`. -/
def ClockedLagSystem.stackAt {L N : ℕ} (S : ClockedLagSystem L N)
    (s₀ : ClockedLagState L N) (t : ℕ) : ClockedLagState L N :=
  S.shiftStep^[t] s₀

/-- The entire future trajectory `t ↦ x(t + 1) ∈ ℝᴺ` produced by `S` from initial stack `s₀`. -/
def ClockedLagSystem.future {L N : ℕ} (S : ClockedLagSystem L N)
    (s₀ : ClockedLagState L N) : ℕ → (Fin N → ℝ) :=
  fun t => S.update (S.stackAt s₀ t)

/-- Linear projection extracting the most recent `L` lags (`0, …, L - 1`) from an infinite
discrete past history `h : ℕ → Fin N → ℝ`. -/
def restrictLagWindow (L N : ℕ) : (ℕ → Fin N → ℝ) →ₗ[ℝ] ClockedLagState L N where
  toFun h i := h i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The future trajectory of a clocked lag system driven by a full discrete past history
`h : ℕ → Fin N → ℝ`, obtained by restricting `h` to its `L`-step lag window. -/
def ClockedLagSystem.futureFromPast {L N : ℕ} (S : ClockedLagSystem L N)
    (h : ℕ → Fin N → ℝ) : ℕ → (Fin N → ℝ) :=
  S.future (restrictLagWindow L N h)

/-- Any two discrete past histories that agree on the last `L` lags produce identical
futures under every `ClockedLagSystem L N`. -/
theorem clocked_future_determined_by_stack {L N : ℕ} (S : ClockedLagSystem L N)
    {h₁ h₂ : ℕ → Fin N → ℝ} (hagree : ∀ k : Fin L, h₁ k.val = h₂ k.val) :
    S.futureFromPast h₁ = S.futureFromPast h₂ := by
  have hwin : restrictLagWindow L N h₁ = restrictLagWindow L N h₂ := by
    funext k
    exact hagree k
  simp [ClockedLagSystem.futureFromPast, hwin]

/-- **T1 (Clocked coupling gives a fixed finite space):** For `N` parts coupled at fixed
integer lags of at most `L`:
1. the stacked state space `ClockedLagState L N := Fin L → Fin N → ℝ` is
   finite-dimensional over `ℝ` with exact `Module.finrank = N * L`;
2. for *every* `ClockedLagSystem L N`, its future map from full discrete past histories
   factors through the fixed linear projection `restrictLagWindow L N` onto
   `ClockedLagState L N`, so the future is determined by a single point in a space of
   `finrank = N * L`;
3. more generally, any finite grid `K` (`Fintype K`) yields a state space `GriddedState K N`
   of `finrank = Fintype.card K * N` (and `L * M * N` on an `L × M` space-time grid). -/
theorem T1_clocked_coupling_finite_space (L N : ℕ) :
    FiniteDimensional ℝ (ClockedLagState L N) ∧
    Module.finrank ℝ (ClockedLagState L N) = N * L ∧
    (∀ S : ClockedLagSystem L N,
      ∃ Φ : ClockedLagState L N → (ℕ → Fin N → ℝ),
        ∀ h : ℕ → Fin N → ℝ, S.futureFromPast h = Φ (restrictLagWindow L N h)) ∧
    (∀ (M : ℕ), Module.finrank ℝ (SpacetimeGridState L M N) = L * M * N) :=
  ⟨clockedLagState_finiteDimensional L N,
   clockedLagState_finrank L N,
   fun S => ⟨S.future, fun _ => rfl⟩,
   fun M => spacetimeGridState_finrank L M N⟩

/-! ## Section 2: T2 (General) — Non-Gridded Coupling on a Continuum `K` Creates `C(K, ℝ)` -/

/-- In any normal T2 space `K` with infinitely many points (in particular, any compact
Hausdorff space with `Infinite K`), for every finite grid `S : Finset K` there exist a
point `x₀ ∉ S` and a continuous bump `φ : C(K, ℝ)` taking values in `[0, 1]` that vanishes
everywhere on `S` and equals `1` at `x₀`. -/
theorem exists_bump_off_finset {K : Type*} [TopologicalSpace K] [T2Space K] [NormalSpace K]
    [Infinite K] (S : Finset K) :
    ∃ (x₀ : K) (φ : C(K, ℝ)),
      x₀ ∉ S ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ φ x₀ = 1 ∧ (∀ x ∈ S, φ x = 0) := by
  obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset S
  have hS_closed : IsClosed (S : Set K) := S.finite_toSet.isClosed
  have hx_closed : IsClosed ({x₀} : Set K) := isClosed_singleton
  have hdisj : Disjoint (S : Set K) ({x₀} : Set K) := by
    rw [Set.disjoint_singleton_right]
    exact hx₀
  obtain ⟨φ, hzero, hone, hrange⟩ :=
    exists_continuous_zero_one_of_isClosed hS_closed hx_closed hdisj
  refine ⟨x₀, φ, hx₀, fun x => (hrange x).1, fun x => (hrange x).2, ?_, ?_⟩
  · exact hone (Set.mem_singleton x₀)
  · intro x hx
    exact hzero (Finset.mem_coe.mpr hx)

/-- Given `n` distinct points `pts : Fin n → K` in a normal T2 space `K`, Urysohn's lemma
produces `n` continuous Lagrange bumps `φ i : C(K, ℝ)` with `φ i (pts i) = 1` and
`φ i (pts j) = 0` for `j ≠ i`. -/
theorem exists_lagrange_bumps {K : Type*} [TopologicalSpace K] [T2Space K] [NormalSpace K]
    {n : ℕ} (pts : Fin n → K) (hinj : Function.Injective pts) :
    ∃ φ : Fin n → C(K, ℝ), ∀ i j : Fin n, φ i (pts j) = if j = i then 1 else 0 := by
  classical
  have hpoint : ∀ i : Fin n, ∃ f : C(K, ℝ),
      f (pts i) = 1 ∧ ∀ j : Fin n, j ≠ i → f (pts j) = 0 := by
    intro i
    let F : Set K := pts '' {j : Fin n | j ≠ i}
    have hF_closed : IsClosed F := (Set.toFinite _).isClosed
    have hi_closed : IsClosed ({pts i} : Set K) := isClosed_singleton
    have hdisj : Disjoint F ({pts i} : Set K) := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨j, hj, heq⟩
      exact hj (hinj heq)
    obtain ⟨f, hzero, hone, _⟩ :=
      exists_continuous_zero_one_of_isClosed hF_closed hi_closed hdisj
    refine ⟨f, hone (Set.mem_singleton _), fun j hj => ?_⟩
    exact hzero ⟨j, hj, rfl⟩
  choose φ hφ1 hφ0 using hpoint
  refine ⟨φ, fun i j => ?_⟩
  by_cases hji : j = i
  · subst hji; simpa using hφ1 j
  · simp [hji, hφ0 i j hji]

/-- Evaluation of `C(K, ℝ)` at any `n` distinct points `pts : Fin n → K` of a normal T2
space `K` is a surjective `ℝ`-linear map `C(K, ℝ) →ₗ[ℝ] (Fin n → ℝ)`. -/
def evalAtPoints {K : Type*} [TopologicalSpace K] {n : ℕ} (pts : Fin n → K) :
    C(K, ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun f j := f (pts j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalAtPoints_surjective {K : Type*} [TopologicalSpace K] [T2Space K] [NormalSpace K]
    {n : ℕ} (pts : Fin n → K) (hinj : Function.Injective pts) :
    Function.Surjective (evalAtPoints pts) := by
  obtain ⟨φ, hφ⟩ := exists_lagrange_bumps pts hinj
  intro v
  refine ⟨∑ i : Fin n, v i • φ i, ?_⟩
  funext j
  simp only [evalAtPoints, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hφ]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Derived infinite-dimensionality (general `K`):** For any normal T2 space `K` with
infinitely many points (in particular, any compact Hausdorff space with `Infinite K`),
the space `C(K, ℝ)` of continuous profiles on `K` is not finite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_continuousMap_of_infinite {K : Type*} [TopologicalSpace K]
    [T2Space K] [NormalSpace K] [Infinite K] :
    ¬ FiniteDimensional ℝ C(K, ℝ) := by
  intro hfin
  let d : ℕ := Module.finrank ℝ C(K, ℝ)
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let pts : Fin (d + 1) → K := fun i => emb i.val
  have hinj : Function.Injective pts := fun i j hij => Fin.ext (emb.injective hij)
  have hsurj : Function.Surjective (evalAtPoints pts) := evalAtPoints_surjective pts hinj
  have hle : Module.finrank ℝ (Fin (d + 1) → ℝ) ≤ Module.finrank ℝ C(K, ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Fintype.card_fin] at hle
  dsimp only [d] at hle
  omega

/-- When `K` is compact Hausdorff and infinite, `C(K, ℝ)` is an infinite-dimensional real
Banach space, so its algebraic dimension is strictly uncountable (`ℵ₀ < rank`). -/
theorem aleph0_lt_rank_continuousMap_of_compact_infinite {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    Cardinal.aleph0 < Module.rank ℝ C(K, ℝ) :=
  FiniteLifts.aleph0_lt_rank_of_complete_infiniteDimensional
    not_finiteDimensional_continuousMap_of_infinite

/-- **Structural coupling hypothesis (non-circular):** A linear coupling functional on
`C(K, ℝ)` whose support is spread across all of `K` in the sense that every nonnegative
continuous profile that is strictly positive somewhere produces a strictly positive
coupled output.

This holds for every integral coupling `f ↦ ∫ x, w(x) f(x) dμ` with a continuous strictly
positive kernel `w > 0` and an open-positive measure `μ` (such as Lebesgue measure on
`[-τ, 0]` or on a spatial patch `SpatialPatch d a b`). -/
structure StrictlyPositiveCoupling (K : Type*) [TopologicalSpace K] where
  /-- The linear coupling functional acting on continuous profiles over `K`. -/
  eval : C(K, ℝ) →ₗ[ℝ] ℝ
  /-- Every nonnegative continuous profile that is positive at some point gives a
  strictly positive coupled output. -/
  strictly_pos : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) → 0 < eval f

/-- **Finite-grid separation (general `K`):** For any strictly positive coupling functional
`I` on a normal T2 space `K` with `Infinite K`, any finite sample grid `S : Finset K`, and
any base profile `h : C(K, ℝ)`, there exists another profile `h' : C(K, ℝ)` that agrees
with `h` at every grid point `x ∈ S` yet yields a strictly larger coupled output
`I.eval h < I.eval h'`. -/
theorem coupling_separates_finite_grid {K : Type*} [TopologicalSpace K] [T2Space K]
    [NormalSpace K] [Infinite K] (I : StrictlyPositiveCoupling K) (S : Finset K)
    (h : C(K, ℝ)) :
    ∃ h' : C(K, ℝ), (∀ x ∈ S, h' x = h x) ∧ I.eval h < I.eval h' := by
  obtain ⟨x₀, φ, _, hφ0, _, hφx₀, hφS⟩ := exists_bump_off_finset S
  refine ⟨h + φ, fun x hx => ?_, ?_⟩
  · simp [hφS x hx]
  · have hpos : 0 < I.eval φ := I.strictly_pos φ hφ0 ⟨x₀, by linarith⟩
    rw [map_add]
    linarith

/-- **No finite grid determines a strictly positive coupling:** For any strictly positive
coupling `I` on `C(K, ℝ)` (`Infinite K`, normal T2) and any finite sample grid `S : Finset K`,
no function `Φ : (S → ℝ) → ℝ` (linear or nonlinear) of the grid samples computes `I.eval`. -/
theorem no_finite_grid_determines_coupling {K : Type*} [TopologicalSpace K] [T2Space K]
    [NormalSpace K] [Infinite K] (I : StrictlyPositiveCoupling K) (S : Finset K) :
    ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : C(K, ℝ), I.eval f = Φ (fun s => f s.1) := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨h', hagree, hlt⟩ := coupling_separates_finite_grid I S 0
  have hsample : (fun s : S => h' s.1) = (fun s : S => (0 : C(K, ℝ)) s.1) := by
    funext s
    exact hagree s.1 s.2
  have heq : I.eval h' = I.eval 0 := by
    rw [hΦ h', hΦ 0, hsample]
  linarith

/-- **No finite-dimensional linear stack factors an injective coupling operator:** If `V`
is any finite-dimensional real vector space (such as `ClockedLagState L N` or
`GriddedState G N`) and `T : C(K, ℝ) → α` is any injective coupling operator (e.g. a
future-drive or field-response map), then no linear encoding `P : C(K, ℝ) →ₗ[ℝ] V`
composed with any (even nonlinear) decoder `Φ : V → α` equals `T`. -/
theorem no_finite_linear_stack_factors_injective_coupling {K V α : Type*}
    [TopologicalSpace K] [T2Space K] [NormalSpace K] [Infinite K]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : C(K, ℝ) → α} (hT : Function.Injective T) :
    ¬ ∃ (P : C(K, ℝ) →ₗ[ℝ] V) (Φ : V → α), ∀ f : C(K, ℝ), T f = Φ (P f) := by
  rintro ⟨P, Φ, hfac⟩
  have hP_inj : Function.Injective P := by
    intro f g hfg
    apply hT
    rw [hfac f, hfac g, hfg]
  exact not_finiteDimensional_continuousMap_of_infinite (K := K)
    (Module.Finite.of_injective P hP_inj)

/-- **T2 (General — coupling over a non-gridded continuum `K` creates `C(K, ℝ)`):**
For any compact Hausdorff space `K` with infinitely many points:
1. the profile space `C(K, ℝ)` is infinite-dimensional (`¬ FiniteDimensional ℝ C(K, ℝ)`)
   with strictly uncountable algebraic dimension (`ℵ₀ < Module.rank ℝ C(K, ℝ)`);
2. for every strictly positive linear coupling `I` on `C(K, ℝ)` and every finite sample
   grid `S : Finset K`, two profiles agreeing on `S` produce different outputs of `I`,
   so no function of the grid samples determines `I`;
3. no finite-dimensional linear stack (in particular no `ClockedLagState L N`) with any
   decoder factors an injective coupling operator on `C(K, ℝ)`.

The time/space split is absent from this theorem; it depends only on `K` not being
finitely gridded. -/
theorem T2_continuum_coupling_creates_space (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    ¬ FiniteDimensional ℝ C(K, ℝ) ∧
    Cardinal.aleph0 < Module.rank ℝ C(K, ℝ) ∧
    (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
      (∃ f g : C(K, ℝ), (∀ x ∈ S, f x = g x) ∧ I.eval f ≠ I.eval g) ∧
      ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : C(K, ℝ), I.eval f = Φ (fun s => f s.1)) ∧
    (∀ (L N : ℕ) {α : Type*} (T : C(K, ℝ) → α), Function.Injective T →
      ¬ ∃ (P : C(K, ℝ) →ₗ[ℝ] ClockedLagState L N) (Φ : ClockedLagState L N → α),
        ∀ f : C(K, ℝ), T f = Φ (P f)) := by
  refine ⟨not_finiteDimensional_continuousMap_of_infinite,
    aleph0_lt_rank_continuousMap_of_compact_infinite, ?_, ?_⟩
  · intro I S
    refine ⟨?_, no_finite_grid_determines_coupling I S⟩
    obtain ⟨h', hagree, hlt⟩ := coupling_separates_finite_grid I S 0
    exact ⟨0, h', fun x hx => (hagree x hx).symm, ne_of_lt hlt⟩
  · intro L N α T hT
    exact no_finite_linear_stack_factors_injective_coupling hT

/-! ## Section 3: T2 Instances — Time (`[-τ, 0]`) and Space (`SpatialPatch d a b`) -/

/-! ### Instance 1: Time — Delay Window `K = [-τ, 0]` -/

/-- The closed delay window `[-τ, 0]` of past lag times. -/
abbrev DelayWindow (τ : ℝ) : Type := Set.Icc (-τ) 0

/-- For every `τ > 0`, the delay window `[-τ, 0]` has infinitely many points. -/
theorem infinite_delayWindow {τ : ℝ} (hτ : 0 < τ) : Infinite (DelayWindow τ) :=
  (Set.Icc_infinite (by linarith : (-τ : ℝ) < 0)).to_subtype

/-- The `n`-th monomial `t ↦ tⁿ` viewed as a continuous history on `[-τ, 0]`. -/
def monomialHistory (τ : ℝ) (n : ℕ) : C(DelayWindow τ, ℝ) :=
  ⟨fun t => (t.1 : ℝ) ^ n, by fun_prop⟩

/-- A real polynomial vanishing on `[-τ, 0]` (`τ > 0`) is the zero polynomial. -/
theorem polynomial_eq_zero_of_vanishes_on_delayWindow {τ : ℝ} (hτ : 0 < τ)
    (P : Polynomial ℝ) (hP : ∀ x ∈ Set.Icc (-τ) 0, Polynomial.eval x P = 0) :
    P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : (Set.Icc (-τ) 0).Infinite := Set.Icc_infinite (by linarith)
  exact hinf.mono fun x hx => hP x hx

/-- **Monomial independence on `[-τ, 0]`:** For every `τ > 0`, the monomials `t ↦ tⁿ`
(`n : ℕ`) are linearly independent over `ℝ` in `C(DelayWindow τ, ℝ)`. -/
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
        (∑ j ∈ s, c j • monomialHistory τ j) ⟨x, hx⟩ = ∑ j ∈ s, c j * x ^ j := by
      simp [monomialHistory, ContinuousMap.coe_sum, Finset.sum_apply]
    rw [hsum] at heval
    change (Polynomial.evalRingHom x) (∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j) = 0
    rw [map_sum]
    simpa [Polynomial.coe_evalRingHom] using heval
  have hP0 : P = 0 := polynomial_eq_zero_of_vanishes_on_delayWindow hτ P hvanish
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

/-- Direct proof from monomial independence that `C(Set.Icc (-τ) 0, ℝ)` is not
finite-dimensional for any `τ > 0`. -/
theorem not_finiteDimensional_delayWindow {τ : ℝ} (hτ : 0 < τ) :
    ¬ FiniteDimensional ℝ C(DelayWindow τ, ℝ) := by
  intro hfin
  have hge : Cardinal.aleph0 ≤ Module.rank ℝ C(DelayWindow τ, ℝ) := by
    simpa [Cardinal.mk_nat] using (linearIndependent_monomialHistory hτ).cardinal_lift_le_rank
  have hlt : Module.rank ℝ C(DelayWindow τ, ℝ) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℝ C(DelayWindow τ, ℝ)
  exact not_lt_of_ge hge hlt

/-- Zero-extension of a continuous function on `DelayWindow τ` to `ℝ`, used to form
interval integrals over subintervals of `[-τ, 0]`. -/
noncomputable def delayExtend {τ : ℝ} (f : C(DelayWindow τ, ℝ)) (s : ℝ) : ℝ :=
  if h : s ∈ Set.Icc (-τ) 0 then f ⟨s, h⟩ else 0

private theorem delayExtend_of_mem {τ : ℝ} (f : C(DelayWindow τ, ℝ)) {s : ℝ}
    (hs : s ∈ Set.Icc (-τ) 0) : delayExtend f s = f ⟨s, hs⟩ := by
  unfold delayExtend
  rw [dite_eq_left_of_eq_true (eq_true hs)]

private theorem delayExtend_of_notMem {τ : ℝ} (f : C(DelayWindow τ, ℝ)) {s : ℝ}
    (hs : s ∉ Set.Icc (-τ) 0) : delayExtend f s = 0 := by
  unfold delayExtend
  rw [dite_eq_right_of_eq_false (eq_false hs)]

private theorem continuousOn_delayExtend {τ : ℝ} (f : C(DelayWindow τ, ℝ)) :
    ContinuousOn (delayExtend f) (Set.Icc (-τ) 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : Set.domRestrict (Set.Icc (-τ) 0) (delayExtend f) = f := by
    funext x
    exact delayExtend_of_mem f x.2
  rw [hEq]
  exact f.continuous

private theorem intervalIntegrable_delayExtend_mul {τ : ℝ}
    (w f : C(DelayWindow τ, ℝ)) {a b : ℝ}
    (ha : a ∈ Set.Icc (-τ) 0) (hb : b ∈ Set.Icc (-τ) 0) :
    IntervalIntegrable (fun s => delayExtend w s * delayExtend f s) volume a b := by
  have hcont : ContinuousOn (fun s => delayExtend w s * delayExtend f s) (Set.Icc (-τ) 0) :=
    (continuousOn_delayExtend w).mul (continuousOn_delayExtend f)
  have hsub : Set.uIcc a b ⊆ Set.Icc (-τ) 0 :=
    Set.uIcc_subset_Icc ha hb
  exact (hcont.mono hsub).intervalIntegrable

/-- The uniform positive kernel `w ≡ 1` on `DelayWindow τ`. -/
def uniformDelayKernel (τ : ℝ) : C(DelayWindow τ, ℝ) :=
  ContinuousMap.const (DelayWindow τ) 1

/-- Explicit distributed-delay integral coupling `f ↦ ∫ s in (-τ)..0, w(s) f(s) ds` for
any continuous strictly positive kernel `w > 0` on `[-τ, 0]`. -/
noncomputable def delayIntegralCoupling {τ : ℝ} (hτ : 0 < τ)
    (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s) :
    StrictlyPositiveCoupling (DelayWindow τ) where
  eval :=
    { toFun := fun f => ∫ s in (-τ)..0, delayExtend w s * delayExtend f s
      map_add' := fun f g => by
        have hf := intervalIntegrable_delayExtend_mul w f
          (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        have hg := intervalIntegrable_delayExtend_mul w g
          (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
        have hEq : (fun s => delayExtend w s * delayExtend (f + g) s) =
            (fun s => delayExtend w s * delayExtend f s + delayExtend w s * delayExtend g s) := by
          funext s
          by_cases hs : s ∈ Set.Icc (-τ) 0
          · simp [delayExtend, hs, mul_add]
          · simp [delayExtend, hs]
        rw [hEq, intervalIntegral.integral_add hf hg]
      map_smul' := fun c f => by
        have hEq : (fun s => delayExtend w s * delayExtend (c • f) s) =
            (fun s => c * (delayExtend w s * delayExtend f s)) := by
          funext s
          by_cases hs : s ∈ Set.Icc (-τ) 0
          · simp [delayExtend, hs]; ring
          · simp [delayExtend, hs]
        simp only [RingHom.id_apply, smul_eq_mul, hEq]
        exact intervalIntegral.integral_const_mul c _ }
  strictly_pos := fun f hf0 ⟨x₀, hx₀⟩ => by
    have hlt : (-τ : ℝ) < 0 := by linarith
    have hcont : ContinuousOn (fun s => delayExtend w s * delayExtend f s) (Set.Icc (-τ) 0) :=
      (continuousOn_delayExtend w).mul (continuousOn_delayExtend f)
    have hpos : (∫ _ in (-τ)..0, (0 : ℝ)) <
        ∫ s in (-τ)..0, delayExtend w s * delayExtend f s := by
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt
        continuousOn_const hcont
      · intro s hs
        have hs' : s ∈ Set.Icc (-τ) 0 := Set.Ioc_subset_Icc_self hs
        simp only [delayExtend, hs', ↓reduceDIte]
        exact mul_nonneg (hw ⟨s, hs'⟩).le (hf0 ⟨s, hs'⟩)
      · refine ⟨x₀.1, x₀.2, ?_⟩
        simp only [delayExtend, x₀.2, ↓reduceDIte]
        exact mul_pos (hw x₀) hx₀
    simpa using hpos

/-- **Moving-window distributed-delay drive:** Given an initial history `f ∈ C([-τ, 0], ℝ)`
and kernel `w`, at each future time `t ∈ [0, τ]` the portion of the sliding distributed-delay
integral coming from the initial history is `∫ s in (t - τ)..0, w(s) f(s) ds`. -/
noncomputable def delayFutureDrive {τ : ℝ} (w : C(DelayWindow τ, ℝ))
    (f : C(DelayWindow τ, ℝ)) (t : Set.Icc (0 : ℝ) τ) : ℝ :=
  ∫ s in (t.1 - τ)..0, delayExtend w s * delayExtend f s

/-- For every strictly positive continuous delay kernel `w > 0` on `[-τ, 0]` (`τ > 0`),
the moving-window future drive `delayFutureDrive w` is **injective** on `C(DelayWindow τ, ℝ)`:
distinct initial histories produce distinct future distributed-delay drives over `[0, τ]`. -/
theorem delayFutureDrive_injective {τ : ℝ} (hτ : 0 < τ)
    (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s) :
    Function.Injective (delayFutureDrive w) := by
  intro f g hfg
  ext x₀
  by_contra hne
  let d : C(DelayWindow τ, ℝ) := f - g
  have hzero_int : ∀ u ∈ Set.Icc (-τ) 0,
      ∫ s in u..0, delayExtend w s * delayExtend d s = 0 := by
    intro u hu
    have ht : u + τ ∈ Set.Icc (0 : ℝ) τ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hval := congrFun hfg ⟨u + τ, ht⟩
    simp only [delayFutureDrive, add_sub_cancel_right] at hval
    have hf := intervalIntegrable_delayExtend_mul w f hu (Set.right_mem_Icc.mpr (by linarith))
    have hg := intervalIntegrable_delayExtend_mul w g hu (Set.right_mem_Icc.mpr (by linarith))
    have hEq : (fun s => delayExtend w s * delayExtend d s) =
        (fun s => delayExtend w s * delayExtend f s - delayExtend w s * delayExtend g s) := by
      funext s
      by_cases hs : s ∈ Set.Icc (-τ) 0
      · simp [d, delayExtend, hs, mul_sub]
      · simp [delayExtend, hs]
    rw [hEq, intervalIntegral.integral_sub hf hg, hval, sub_self]
  have hsub_zero : ∀ a b : ℝ, a ∈ Set.Icc (-τ) 0 → b ∈ Set.Icc (-τ) 0 →
      ∫ s in a..b, delayExtend w s * delayExtend d s = 0 := by
    intro a b ha hb
    have hab := intervalIntegrable_delayExtend_mul w d ha hb
    have hb0 := intervalIntegrable_delayExtend_mul w d hb (Set.right_mem_Icc.mpr (by linarith))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hab hb0
    rw [hzero_int a ha, hzero_int b hb, add_zero] at hadd
    exact hadd
  -- Work with `h := w * d` or `- (w * d)` so it is strictly positive at `x₀`.
  have hdx₀ : d x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hwx₀ : w x₀ * d x₀ ≠ 0 := mul_ne_zero (hw x₀).ne' hdx₀
  -- Pick sign `σ ∈ {1, -1}` so that `σ * (w x₀ * d x₀) > 0`.
  let σ : ℝ := if 0 < w x₀ * d x₀ then 1 else -1
  have hσ_pos : 0 < σ * (w x₀ * d x₀) := by
    by_cases hpos : 0 < w x₀ * d x₀
    · simp [σ, hpos]
    · have hneg : w x₀ * d x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwx₀
      simp only [σ, hpos, ↓reduceIte]
      linarith
  let ψ : ℝ → ℝ := fun s => σ * (delayExtend w s * delayExtend d s)
  have hψ_cont : ContinuousOn ψ (Set.Icc (-τ) 0) :=
    continuousOn_const.mul ((continuousOn_delayExtend w).mul (continuousOn_delayExtend d))
  have hψ_x₀ : 0 < ψ x₀.1 := by
    dsimp only [ψ]
    rw [delayExtend_of_mem w x₀.2, delayExtend_of_mem d x₀.2]
    exact hσ_pos
  have hcont_at := Metric.continuousOn_iff.mp hψ_cont x₀.1 x₀.2 (ψ x₀.1 / 2) (half_pos hψ_x₀)
  rcases hcont_at with ⟨δ, hδ, hball⟩
  -- Build a nondegenerate closed subinterval `[a, b] ⊆ [-τ, 0]` within distance `< δ` of `x₀.1`.
  have hex_ab : ∃ a b : ℝ, a < b ∧ a ∈ Set.Icc (-τ) 0 ∧ b ∈ Set.Icc (-τ) 0 ∧
      ∀ s ∈ Set.Icc a b, 0 < ψ s := by
    have hpos_on : ∀ s ∈ Set.Icc (-τ) 0, |s - x₀.1| < δ → 0 < ψ s := by
      intro s hs hdist
      have h1 := hball s hs (by simpa [Real.dist_eq] using hdist)
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    by_cases hlt0 : x₀.1 < 0
    · refine ⟨x₀.1, min 0 (x₀.1 + δ / 2), lt_min hlt0 (by linarith), x₀.2,
        ⟨le_min (by linarith) (by linarith [x₀.2.1]), min_le_left _ _⟩, fun s hs => ?_⟩
      apply hpos_on s ⟨by linarith [x₀.2.1, hs.1], le_trans hs.2 (min_le_left _ _)⟩
      have hs1 : x₀.1 ≤ s := hs.1
      have hs2 : s ≤ x₀.1 + δ / 2 := le_trans hs.2 (min_le_right _ _)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hx0_eq : x₀.1 = 0 := le_antisymm x₀.2.2 (not_lt.mp hlt0)
      refine ⟨max (-τ) (- (δ / 2)), 0, max_lt (by linarith) (by linarith),
        ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩,
        Set.right_mem_Icc.mpr (by linarith), fun s hs => ?_⟩
      apply hpos_on s ⟨le_trans (le_max_left _ _) hs.1, hs.2⟩
      have hs1 : -(δ / 2) ≤ s := le_trans (le_max_right _ _) hs.1
      have hs2 : s ≤ 0 := hs.2
      rw [hx0_eq, sub_zero, abs_of_nonpos hs2]
      linarith
  rcases hex_ab with ⟨a, b, hab, ha, hb, hψ_pos⟩
  have hsub : Set.Icc a b ⊆ Set.Icc (-τ) 0 := Set.Icc_subset_Icc ha.1 hb.2
  have hint_pos : 0 < ∫ s in a..b, ψ s := by
    have hzero : (∫ _ in a..b, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      continuousOn_const (hψ_cont.mono hsub)
    · intro s hs
      exact (hψ_pos s (Set.Ioc_subset_Icc_self hs)).le
    · exact ⟨a, Set.left_mem_Icc.mpr hab.le, hψ_pos a (Set.left_mem_Icc.mpr hab.le)⟩
  have hint_zero : ∫ s in a..b, ψ s = 0 := by
    simp only [ψ, intervalIntegral.integral_const_mul, hsub_zero a b ha hb, mul_zero]
  linarith

/-- No clocked lag stack `ClockedLagState L N` (with any linear encoding and any decoder,
even nonlinear) can determine the moving-window distributed-delay drive `delayFutureDrive w`
of a strictly positive continuous kernel `w > 0` on `[-τ, 0]`. -/
theorem delayFutureDrive_not_factored_by_clocked {τ : ℝ} (hτ : 0 < τ)
    (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s) (L N : ℕ) :
    ¬ ∃ (P : C(DelayWindow τ, ℝ) →ₗ[ℝ] ClockedLagState L N)
        (Φ : ClockedLagState L N → (Set.Icc (0 : ℝ) τ → ℝ)),
      ∀ f : C(DelayWindow τ, ℝ), delayFutureDrive w f = Φ (P f) := by
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  exact no_finite_linear_stack_factors_injective_coupling
    (delayFutureDrive_injective hτ w hw)

/-- **T2 Instance 1 (Time — lag window `[-τ, 0]`):** For every `τ > 0`:
1. the monomials `t ↦ tⁿ` are linearly independent in `C(DelayWindow τ, ℝ)`, so
   `C(DelayWindow τ, ℝ)` is infinite-dimensional with `ℵ₀ < Module.rank`;
2. for every finite grid `S : Finset (DelayWindow τ)` of sample times and every strictly
   positive continuous delay kernel `w` (in particular `w ≡ 1`), two continuous histories
   agreeing everywhere on `S` produce strictly different distributed-delay coupling
   integrals, so no function of the sampled times determines the coupling;
3. no finite clocked lag stack `ClockedLagState L N` with any linear encoding and arbitrary
   decoder determines the moving-window future drive `delayFutureDrive w`. -/
theorem T2_time_delay_instance {τ : ℝ} (hτ : 0 < τ) :
    LinearIndependent ℝ (monomialHistory τ) ∧
    ¬ FiniteDimensional ℝ C(DelayWindow τ, ℝ) ∧
    Cardinal.aleph0 < Module.rank ℝ C(DelayWindow τ, ℝ) ∧
    (∀ (w : C(DelayWindow τ, ℝ)) (hw : ∀ s, 0 < w s),
      (∀ S : Finset (DelayWindow τ),
        (∃ f g : C(DelayWindow τ, ℝ),
          (∀ s ∈ S, f s = g s) ∧
          (delayIntegralCoupling hτ w hw).eval f ≠ (delayIntegralCoupling hτ w hw).eval g) ∧
        ¬ ∃ Φ : (S → ℝ) → ℝ,
          ∀ f : C(DelayWindow τ, ℝ),
            (delayIntegralCoupling hτ w hw).eval f = Φ (fun s => f s.1)) ∧
      (∀ L N : ℕ,
        ¬ ∃ (P : C(DelayWindow τ, ℝ) →ₗ[ℝ] ClockedLagState L N)
            (Φ : ClockedLagState L N → (Set.Icc (0 : ℝ) τ → ℝ)),
          ∀ f : C(DelayWindow τ, ℝ), delayFutureDrive w f = Φ (P f))) := by
  have : Infinite (DelayWindow τ) := infinite_delayWindow hτ
  refine ⟨linearIndependent_monomialHistory hτ,
    not_finiteDimensional_delayWindow hτ,
    aleph0_lt_rank_continuousMap_of_compact_infinite, ?_⟩
  intro w hw
  refine ⟨fun S => ?_, fun L N => delayFutureDrive_not_factored_by_clocked hτ w hw L N⟩
  refine ⟨?_, no_finite_grid_determines_coupling (delayIntegralCoupling hτ w hw) S⟩
  obtain ⟨h', hagree, hlt⟩ :=
    coupling_separates_finite_grid (delayIntegralCoupling hτ w hw) S 0
  exact ⟨0, h', fun x hx => (hagree x hx).symm, ne_of_lt hlt⟩

/-! ### Instance 2: Space — Compact `d`-Dimensional Spatial Region / Membrane Patch -/

/-- A compact `d`-dimensional rectangular spatial region `∏ i : Fin d, [a i, b i]` in `ℝᵈ`
(e.g. `d = 1` for a dendritic cable segment, `d = 2` for a membrane patch, `d = 3` for an
extracellular volume). -/
abbrev SpatialPatchSet (d : ℕ) (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Icc (a i) (b i)

/-- The compact subtype of points in `SpatialPatchSet d a b`. -/
abbrev SpatialPatch (d : ℕ) (a b : Fin d → ℝ) : Type :=
  SpatialPatchSet d a b

theorem isCompact_spatialPatchSet {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (SpatialPatchSet d a b) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem compactSpace_spatialPatch {d : ℕ} (a b : Fin d → ℝ) :
    CompactSpace (SpatialPatch d a b) :=
  isCompact_iff_compactSpace.mp (isCompact_spatialPatchSet a b)

/-- Every nondegenerate spatial patch (`1 ≤ d`, `∀ i, a i < b i`) has infinitely many
points. -/
theorem infinite_spatialPatch {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    Infinite (SpatialPatch d a b) := by
  let i0 : Fin d := ⟨0, hd⟩
  have hIcc_inf : (Set.Icc (a i0) (b i0)).Infinite := Set.Icc_infinite (hab i0)
  let emb : Set.Icc (a i0) (b i0) → SpatialPatch d a b := fun t =>
    ⟨Function.update a i0 t.1, fun i _ => by
      by_cases hi : i = i0
      · subst hi; simp
      · simp [Function.update_of_ne hi, (hab i).le]⟩
  have hinj : Function.Injective emb := by
    intro t₁ t₂ ht
    have hval := congrFun (congrArg Subtype.val ht) i0
    simp only [emb, Function.update_self] at hval
    exact Subtype.ext hval
  have : Infinite (Set.Icc (a i0) (b i0)) := hIcc_inf.to_subtype
  exact Infinite.of_injective emb hinj

/-- Zero-extension of a continuous field on `SpatialPatch d a b` to `Fin d → ℝ`. -/
noncomputable def spatialExtend {d : ℕ} {a b : Fin d → ℝ}
    (f : C(SpatialPatch d a b, ℝ)) (x : Fin d → ℝ) : ℝ :=
  open Classical in
  if h : x ∈ SpatialPatchSet d a b then f ⟨x, h⟩ else 0

private theorem spatialExtend_of_mem {d : ℕ} {a b : Fin d → ℝ}
    (f : C(SpatialPatch d a b, ℝ)) {x : Fin d → ℝ}
    (hx : x ∈ SpatialPatchSet d a b) : spatialExtend f x = f ⟨x, hx⟩ := by
  unfold spatialExtend
  rw [dite_eq_left_of_eq_true (eq_true hx)]

private theorem spatialExtend_of_notMem {d : ℕ} {a b : Fin d → ℝ}
    (f : C(SpatialPatch d a b, ℝ)) {x : Fin d → ℝ}
    (hx : x ∉ SpatialPatchSet d a b) : spatialExtend f x = 0 := by
  unfold spatialExtend
  rw [dite_eq_right_of_eq_false (eq_false hx)]

private theorem continuousOn_spatialExtend {d : ℕ} {a b : Fin d → ℝ}
    (f : C(SpatialPatch d a b, ℝ)) :
    ContinuousOn (spatialExtend f) (SpatialPatchSet d a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : Set.domRestrict (SpatialPatchSet d a b) (spatialExtend f) = f := by
    funext x
    exact spatialExtend_of_mem f x.2
  rw [hEq]
  exact f.continuous

private theorem integrableOn_spatialExtend_mul {d : ℕ} {a b : Fin d → ℝ}
    (w f : C(SpatialPatch d a b, ℝ)) :
    IntegrableOn (fun x => spatialExtend w x * spatialExtend f x)
      (SpatialPatchSet d a b) volume := by
  have hcont : ContinuousOn (fun x => spatialExtend w x * spatialExtend f x)
      (SpatialPatchSet d a b) :=
    (continuousOn_spatialExtend w).mul (continuousOn_spatialExtend f)
  exact hcont.integrableOn_compact (isCompact_spatialPatchSet a b)

/-- The uniform spatial field kernel `w ≡ 1` on `SpatialPatch d a b`. -/
def uniformSpatialKernel (d : ℕ) (a b : Fin d → ℝ) : C(SpatialPatch d a b, ℝ) :=
  ContinuousMap.const (SpatialPatch d a b) 1

/-- Explicit spatial integral coupling `f ↦ ∫ x in SpatialPatchSet d a b, w(x) f(x) dx`
for any continuous strictly positive spatial kernel `w > 0` on a nondegenerate
`d`-dimensional spatial region `SpatialPatch d a b` (`∀ i, a i < b i`). -/
noncomputable def spatialIntegralCoupling {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) (w : C(SpatialPatch d a b, ℝ)) (hw : ∀ x, 0 < w x) :
    StrictlyPositiveCoupling (SpatialPatch d a b) where
  eval :=
    { toFun := fun f =>
        ∫ x in SpatialPatchSet d a b, spatialExtend w x * spatialExtend f x
      map_add' := fun f g => by
        have hf := integrableOn_spatialExtend_mul w f
        have hg := integrableOn_spatialExtend_mul w g
        have hEq : (fun x => spatialExtend w x * spatialExtend (f + g) x) =
            (fun x => spatialExtend w x * spatialExtend f x +
              spatialExtend w x * spatialExtend g x) := by
          funext x
          by_cases hx : x ∈ SpatialPatchSet d a b
          · rw [spatialExtend_of_mem w hx, spatialExtend_of_mem (f + g) hx,
              spatialExtend_of_mem f hx, spatialExtend_of_mem g hx]
            change w ⟨x, hx⟩ * (f ⟨x, hx⟩ + g ⟨x, hx⟩) = _
            ring
          · rw [spatialExtend_of_notMem w hx, spatialExtend_of_notMem (f + g) hx,
              spatialExtend_of_notMem f hx, spatialExtend_of_notMem g hx]
            ring
        rw [hEq, integral_add hf hg]
      map_smul' := fun c f => by
        have hEq : (fun x => spatialExtend w x * spatialExtend (c • f) x) =
            (fun x => c * (spatialExtend w x * spatialExtend f x)) := by
          funext x
          by_cases hx : x ∈ SpatialPatchSet d a b
          · rw [spatialExtend_of_mem w hx, spatialExtend_of_mem (c • f) hx,
              spatialExtend_of_mem f hx]
            change w ⟨x, hx⟩ * (c * f ⟨x, hx⟩) = _
            ring
          · rw [spatialExtend_of_notMem w hx, spatialExtend_of_notMem (c • f) hx,
              spatialExtend_of_notMem f hx]
            ring
        simp only [RingHom.id_apply, smul_eq_mul, hEq]
        exact integral_const_mul c _ }
  strictly_pos := fun f hf0 ⟨x₀, hx₀⟩ => by
    let g : (Fin d → ℝ) → ℝ := fun x => spatialExtend w x * spatialExtend f x
    have hg_cont : ContinuousOn g (SpatialPatchSet d a b) :=
      (continuousOn_spatialExtend w).mul (continuousOn_spatialExtend f)
    have hg_int : IntegrableOn g (SpatialPatchSet d a b) volume :=
      integrableOn_spatialExtend_mul w f
    have hmeas : MeasurableSet (SpatialPatchSet d a b) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hg_nonneg : 0 ≤ᵐ[volume.restrict (SpatialPatchSet d a b)] g := by
      rw [EventuallyLE, ae_restrict_iff' hmeas]
      filter_upwards with x hx
      simp only [Pi.zero_apply, g, spatialExtend_of_mem w hx, spatialExtend_of_mem f hx]
      exact mul_nonneg (hw ⟨x, hx⟩).le (hf0 ⟨x, hx⟩)
    change 0 < ∫ x in SpatialPatchSet d a b, g x
    rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nonneg hg_int]
    have hg_x₀ : 0 < g x₀.1 := by
      simp only [g, spatialExtend_of_mem w x₀.2, spatialExtend_of_mem f x₀.2]
      exact mul_pos (hw x₀) hx₀
    rcases Metric.continuousOn_iff.mp hg_cont x₀.1 x₀.2 (g x₀.1 / 2) (half_pos hg_x₀) with
      ⟨δ, hδ, hball⟩
    -- Build an open sub-box `U ⊆ SpatialPatchSet d a b` within `< δ` of `x₀.1`.
    have hcoord : ∀ i : Fin d, ∃ c e : ℝ,
        c < e ∧ a i ≤ c ∧ e ≤ b i ∧ ∀ t ∈ Set.Ioo c e, |t - x₀.1 i| < δ := by
      intro i
      have hxi : x₀.1 i ∈ Set.Icc (a i) (b i) := x₀.2 i (Set.mem_univ i)
      by_cases hlt : x₀.1 i < b i
      · refine ⟨x₀.1 i, min (b i) (x₀.1 i + δ / 2), lt_min hlt (by linarith),
          hxi.1, min_le_left _ _, fun t ht => ?_⟩
        have ht1 : x₀.1 i < t := ht.1
        have ht2 : t < x₀.1 i + δ / 2 := lt_of_lt_of_le ht.2 (min_le_right _ _)
        rw [abs_of_pos (by linarith)]
        linarith
      · have heq : x₀.1 i = b i := le_antisymm hxi.2 (not_lt.mp hlt)
        refine ⟨max (a i) (b i - δ / 2), b i, max_lt (hab i) (by linarith),
          le_max_left _ _, le_rfl, fun t ht => ?_⟩
        have ht1 : b i - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
        have ht2 : t < b i := ht.2
        rw [heq, abs_of_neg (by linarith)]
        linarith
    choose c e hce hac heb hclose using hcoord
    let U : Set (Fin d → ℝ) := Set.univ.pi fun i => Set.Ioo (c i) (e i)
    have hU_sub_patch : U ⊆ SpatialPatchSet d a b := by
      intro x hx i _
      have hxi := hx i (Set.mem_univ i)
      exact ⟨le_trans (hac i) hxi.1.le, le_trans hxi.2.le (heb i)⟩
    have hU_sub_supp : U ⊆ Function.support g ∩ SpatialPatchSet d a b := by
      intro x hx
      have hxP : x ∈ SpatialPatchSet d a b := hU_sub_patch hx
      refine ⟨?_, hxP⟩
      have hdist : dist x x₀.1 < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        simpa [Real.dist_eq] using hclose i (x i) (hx i (Set.mem_univ i))
      have hclose_g := hball x hxP hdist
      rw [Real.dist_eq, abs_lt] at hclose_g
      exact Function.mem_support.mpr (by linarith : g x ≠ 0)
    have hU_pos : 0 < volume U := by
      have hvol : volume U = ∏ i : Fin d, volume (Set.Ioo (c i) (e i)) := by
        change Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
          (Set.univ.pi fun i => Set.Ioo (c i) (e i)) = _
        exact Measure.pi_pi (fun _ : Fin d => (volume : Measure ℝ))
          (fun i => Set.Ioo (c i) (e i))
      rw [hvol, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hce i))).ne'
    exact hU_pos.trans_le (measure_mono hU_sub_supp)

/-- **T2 Instance 2 (Space — `d`-dimensional spatial region / membrane patch):**
For every `d ≥ 1` and nondegenerate box `SpatialPatch d a b` (`∀ i, a i < b i`):
1. `C(SpatialPatch d a b, ℝ)` is infinite-dimensional with `ℵ₀ < Module.rank`;
2. for every finite spatial sensor grid `S : Finset (SpatialPatch d a b)` and every
   strictly positive continuous spatial kernel `w` (in particular `w ≡ 1`), two continuous
   fields agreeing at every sensor in `S` yield strictly different spatial coupling
   integrals, so no function of the sensor grid determines the coupling;
3. no finite space-time grid `GriddedState G N` (`Fintype G`) admits an injective linear
   map from `C(SpatialPatch d a b, ℝ)`. -/
theorem T2_spatial_patch_instance {d : ℕ} (hd : 1 ≤ d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    ¬ FiniteDimensional ℝ C(SpatialPatch d a b, ℝ) ∧
    Cardinal.aleph0 < Module.rank ℝ C(SpatialPatch d a b, ℝ) ∧
    (∀ (w : C(SpatialPatch d a b, ℝ)) (hw : ∀ x, 0 < w x),
      ∀ S : Finset (SpatialPatch d a b),
        (∃ f g : C(SpatialPatch d a b, ℝ),
          (∀ x ∈ S, f x = g x) ∧
          (spatialIntegralCoupling hab w hw).eval f ≠
            (spatialIntegralCoupling hab w hw).eval g) ∧
        ¬ ∃ Φ : (S → ℝ) → ℝ,
          ∀ f : C(SpatialPatch d a b, ℝ),
            (spatialIntegralCoupling hab w hw).eval f = Φ (fun s => f s.1)) ∧
    (∀ (G : Type) [Fintype G] (N : ℕ) (P : C(SpatialPatch d a b, ℝ) →ₗ[ℝ] GriddedState G N),
      ¬ Function.Injective P) := by
  have : CompactSpace (SpatialPatch d a b) := compactSpace_spatialPatch a b
  have : Infinite (SpatialPatch d a b) := infinite_spatialPatch hd hab
  refine ⟨not_finiteDimensional_continuousMap_of_infinite,
    aleph0_lt_rank_continuousMap_of_compact_infinite, ?_, ?_⟩
  · intro w hw S
    refine ⟨?_, no_finite_grid_determines_coupling (spatialIntegralCoupling hab w hw) S⟩
    obtain ⟨h', hagree, hlt⟩ :=
      coupling_separates_finite_grid (spatialIntegralCoupling hab w hw) S 0
    exact ⟨0, h', fun x hx => (hagree x hx).symm, ne_of_lt hlt⟩
  · intro G _ N P hP
    exact not_finiteDimensional_continuousMap_of_infinite (K := SpatialPatch d a b)
      (Module.Finite.of_injective P hP)

/-! ## Section 4: T3 — Relational Growth (`n(n-1)/2` Pairwise Coordinates) -/

/-- Unordered pairs of distinct parts among `n` parts, represented canonically as
strictly ordered pairs `(i, j)` with `i < j`. -/
abbrev UnorderedPair (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 }

/-- The number of unordered pairs among `n` parts is `n * (n - 1) / 2`. -/
theorem card_unorderedPair (n : ℕ) :
    Fintype.card (UnorderedPair n) = n * (n - 1) / 2 := by
  classical
  let T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hcard : Fintype.card (UnorderedPair n) = Fintype.card T := by
    refine Fintype.card_of_bijective (f := fun p : UnorderedPair n =>
        (⟨({p.1.1, p.1.2} : Finset (Fin n)), by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩ : T)) ⟨?_, ?_⟩
    · intro p q hpq
      have hset : ({p.1.1, p.1.2} : Finset (Fin n)) = {q.1.1, q.1.2} := congrArg Subtype.val hpq
      have hp1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := by
        rw [← hset]; simp
      have hp2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := by
        rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt p.2)
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact absurd (lt_trans (h2 ▸ p.2) (h1 ▸ q.2)) (lt_irrefl _)
      · exact absurd (h1.trans h2.symm) (ne_of_lt p.2)
    · rintro ⟨s, hs⟩
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Subtype.ext rfl⟩
      · refine ⟨⟨(b, a), hgt⟩, Subtype.ext ?_⟩
        exact Finset.pair_comm b a
  rw [hcard, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    Nat.choose_two_right]

/-- The real parameter space of one independent pairwise lag coordinate per unordered pair
of `n` parts. -/
abbrev PairwiseLags (n : ℕ) : Type := UnorderedPair n → ℝ

/-- The exact linear dimension of `PairwiseLags n` is `n * (n - 1) / 2`. -/
theorem finrank_pairwiseLags (n : ℕ) :
    Module.finrank ℝ (PairwiseLags n) = n * (n - 1) / 2 := by
  rw [Module.finrank_pi, card_unorderedPair]

/-- Submodule of symmetric zero-diagonal `n × n` real matrices (symmetric pairwise
conduction delays `τ_{ij} = τ_{ji}` with `τ_{ii} = 0`). -/
def SymmetricLagSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { M | M.transpose = M ∧ ∀ i, M i i = 0 }
  zero_mem' := ⟨by simp, fun _ => rfl⟩
  add_mem' := fun {A B} ⟨hAs, hAd⟩ ⟨hBs, hBd⟩ =>
    ⟨by rw [Matrix.transpose_add, hAs, hBs], fun i => by simp [hAd i, hBd i]⟩
  smul_mem' := fun c {A} ⟨hAs, hAd⟩ =>
    ⟨by rw [Matrix.transpose_smul, hAs], fun i => by simp [hAd i]⟩

/-- Explicit linear equivalence between symmetric zero-diagonal `n × n` lag matrices and
`PairwiseLags n`. -/
noncomputable def symmetricLagEquiv (n : ℕ) :
    SymmetricLagSubmodule n ≃ₗ[ℝ] PairwiseLags n where
  toFun M p := M.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of fun i j =>
      if h : i < j then v ⟨(i, j), h⟩
      else if h' : j < i then v ⟨(j, i), h'⟩
      else 0,
     ⟨by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        by_cases h1 : i < j
        · have h2 : ¬ j < i := not_lt.mpr h1.le
          simp [h1, h2]
        · by_cases h2 : j < i
          · simp [h1, h2]
          · simp [h1, h2],
      fun i => by simp⟩⟩
  left_inv := fun ⟨M, hsym, hdiag⟩ => by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp only [h1, ↓reduceDIte, h2]
        have hMij := congrFun (congrFun hsym i) j
        simpa [Matrix.transpose_apply] using hMij
      · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hij
        simp [hdiag i]
  right_inv := fun v => by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Symmetric zero-diagonal pairwise lag matrices form a space of exact linear dimension
`n * (n - 1) / 2`. -/
theorem finrank_symmetricLagSubmodule (n : ℕ) :
    Module.finrank ℝ (SymmetricLagSubmodule n) = n * (n - 1) / 2 := by
  rw [(symmetricLagEquiv n).finrank_eq, finrank_pairwiseLags]

/-- Submodule of skew-symmetric `n × n` real matrices (`Mᵀ = -M`), representing signed
pairwise relative arrival-time offsets `Δ_{ij} = -Δ_{ji}`. -/
def SkewTimingSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { M | M.transpose = -M }
  zero_mem' := by simp
  add_mem' := fun {A B} hA hB => by
    show (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' := fun c {A} hA => by
    show (c • A).transpose = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- Explicit linear equivalence between skew-symmetric relative-timing matrices and
`PairwiseLags n`. -/
noncomputable def skewTimingEquiv (n : ℕ) :
    SkewTimingSubmodule n ≃ₗ[ℝ] PairwiseLags n where
  toFun M p := M.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of fun i j =>
      if h : i < j then v ⟨(i, j), h⟩
      else if h' : j < i then -v ⟨(j, i), h'⟩
      else 0,
     by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
        by_cases h1 : i < j
        · have h2 : ¬ j < i := not_lt.mpr h1.le
          simp [h1, h2]
        · by_cases h2 : j < i
          · simp [h1, h2]
          · simp [h1, h2]⟩
  left_inv := fun ⟨M, hskew⟩ => by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp only [h1, ↓reduceDIte, h2]
        have hMij := congrFun (congrFun hskew i) j
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hMij
        linarith
      · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hij
        have hMii := congrFun (congrFun hskew i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hMii
        simp only [h1, ↓reduceDIte]
        linarith
  right_inv := fun v => by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Skew-symmetric pairwise relative-timing matrices form a space of exact linear dimension
`n * (n - 1) / 2`. -/
theorem finrank_skewTimingSubmodule (n : ℕ) :
    Module.finrank ℝ (SkewTimingSubmodule n) = n * (n - 1) / 2 := by
  rw [(skewTimingEquiv n).finrank_eq, finrank_pairwiseLags]

/-- Coboundary map sending per-part scalar clock readings `t : Fin n → ℝ` to the
clock-synchronized pairwise difference matrix `(i, j) ↦ t i - t j`. -/
def clockedDifferences (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] SkewTimingSubmodule n where
  toFun t :=
    ⟨Matrix.of fun i j => t i - t j, by
      ext i j
      simp [Matrix.transpose_apply]⟩
  map_add' t₁ t₂ := by
    apply Subtype.ext
    ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    ring
  map_smul' c t := by
    apply Subtype.ext
    ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    ring

/-- The kernel of `clockedDifferences n` (`n ≥ 1`) is the 1-dimensional line of constant
vectors, so the clock-synchronized pairwise differences have linear dimension `n - 1`. -/
theorem finrank_range_clockedDifferences {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LinearMap.range (clockedDifferences n)) = n - 1 := by
  have hker_eq : LinearMap.ker (clockedDifferences n) =
      LinearMap.range (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) (fun _ => (1 : ℝ))) := by
    ext t
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro ht
      let i0 : Fin n := ⟨0, hn⟩
      refine ⟨t i0, ?_⟩
      funext j
      have h0 : (clockedDifferences n t).1 j i0 = 0 := by
        rw [ht]; rfl
      simp only [clockedDifferences, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply] at h0
      simp [LinearMap.toSpanSingleton_apply, smul_eq_mul]
      linarith
    · rintro ⟨c, rfl⟩
      apply Subtype.ext
      ext i j
      simp [clockedDifferences, LinearMap.toSpanSingleton_apply]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (clockedDifferences n)) = 1 := by
    rw [hker_eq]
    have hinj : Function.Injective (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) (fun _ => (1 : ℝ))) := by
      intro c₁ c₂ h
      have h0 := congrFun h ⟨0, hn⟩
      simpa [LinearMap.toSpanSingleton_apply] using h0
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker (clockedDifferences n)
  rw [Module.finrank_pi, Fintype.card_fin, hker_dim] at hrn
  omega

/-- For `n ≥ 3` parts, the `n * (n - 1) / 2` independent pairwise relative-timing
coordinates strictly exceed the `n - 1` clock-synchronized differences, leaving
`(n - 1) * (n - 2) / 2` non-clocked cycle-timing degrees of freedom. -/
theorem cycle_timing_excess {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (LinearMap.range (clockedDifferences n)) <
      Module.finrank ℝ (SkewTimingSubmodule n) ∧
    Module.finrank ℝ (SkewTimingSubmodule n) -
      Module.finrank ℝ (LinearMap.range (clockedDifferences n)) = (n - 1) * (n - 2) / 2 := by
  rw [finrank_range_clockedDifferences (by omega), finrank_skewTimingSubmodule]
  have hmul : n * (n - 1) = 2 * (n - 1) + (n - 1) * (n - 2) := by
    have : n = 2 + (n - 2) := by omega
    calc
      n * (n - 1) = (2 + (n - 2)) * (n - 1) := by rw [← this]
      _ = 2 * (n - 1) + (n - 1) * (n - 2) := by ring
  have hdiv : n * (n - 1) / 2 = (n - 1) + (n - 1) * (n - 2) / 2 := by
    rw [hmul, Nat.mul_add_div (by norm_num : 0 < 2)]
  have hpos : 0 < (n - 1) * (n - 2) / 2 := by
    have h1 : 2 ≤ n - 1 := by omega
    have h2 : 1 ≤ n - 2 := by omega
    have hge : 2 ≤ (n - 1) * (n - 2) := by nlinarith
    omega
  omega

/-- For `n ≥ 3` parts, no per-part scalar clock (`Fin n → ℝ`) surjects onto the space of
pairwise relative-timing offsets `SkewTimingSubmodule n`. -/
theorem not_surjective_clockedDifferences {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Surjective (clockedDifferences n) := by
  intro hsurj
  have htop : LinearMap.range (clockedDifferences n) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have heq : Module.finrank ℝ (LinearMap.range (clockedDifferences n)) =
      Module.finrank ℝ (SkewTimingSubmodule n) := by
    rw [htop, finrank_top]
  exact ne_of_lt (cycle_timing_excess hn).1 heq

/-- For `n ≥ 4` parts, the `n * (n - 1) / 2` pairwise lag coordinates strictly exceed the
`n` single-part coordinates. -/
theorem pairwiseLags_finrank_gt_parts {n : ℕ} (hn : 4 ≤ n) :
    n < Module.finrank ℝ (PairwiseLags n) := by
  rw [finrank_pairwiseLags]
  have hge : 2 * n + 2 ≤ n * (n - 1) := by
    have : 3 ≤ n - 1 := by omega
    nlinarith
  omega

/-- Stronger pairwise-continuum space: each unordered pair of parts carries a full
continuous profile on `K` (e.g. a pairwise lag history on `[-τ, 0]` or a pairwise spatial
coupling profile on `SpatialPatch d a b`). -/
abbrev PairwiseContinuumState (n : ℕ) (K : Type*) [TopologicalSpace K] : Type _ :=
  UnorderedPair n → C(K, ℝ)

/-- As soon as `n ≥ 2` and `K` is normal T2 with `Infinite K`, the pairwise continuum
coupling space `PairwiseContinuumState n K` is infinite-dimensional. -/
theorem pairwiseContinuum_not_finiteDimensional {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [TopologicalSpace K] [T2Space K] [NormalSpace K] [Infinite K] :
    ¬ FiniteDimensional ℝ (PairwiseContinuumState n K) := by
  intro hfin
  let p0 : UnorderedPair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  let evalP0 : PairwiseContinuumState n K →ₗ[ℝ] C(K, ℝ) :=
    LinearMap.proj p0
  have hsurj : Function.Surjective evalP0 := fun f =>
    ⟨fun _ => f, rfl⟩
  exact not_finiteDimensional_continuousMap_of_infinite (K := K)
    (Module.Finite.of_surjective evalP0 hsurj)

/-- Any `m`-mode linear truncation per pair across `n` parts has linear dimension
`m * (n * (n - 1) / 2)`. -/
theorem pairwiseTruncated_finrank (n m : ℕ) :
    Module.finrank ℝ (UnorderedPair n → Fin m → ℝ) = m * (n * (n - 1) / 2) := by
  rw [Module.finrank_pi_fintype]
  simp [card_unorderedPair, Nat.mul_comm]

/-- **T3 (Relational growth):** For `n` parts:
1. the unordered-pair lag space `PairwiseLags n`, symmetric zero-diagonal lag matrices
   `SymmetricLagSubmodule n`, and skew-symmetric relative-timing matrices
   `SkewTimingSubmodule n` each have exact linear dimension `n * (n - 1) / 2`;
2. per-part scalar clocks span only an `(n - 1)`-dimensional subspace (for `n ≥ 1`), so
   for `n ≥ 3` there remain `(n - 1) * (n - 2) / 2 > 0` non-clocked cycle-timing
   dimensions and `clockedDifferences n` is not surjective;
3. for `n ≥ 4`, the pairwise dimension `n * (n - 1) / 2` strictly exceeds `n`;
4. when each pair carries a continuum profile on compact Hausdorff infinite `K`, the joint
   space `PairwiseContinuumState n K` is infinite-dimensional for every `n ≥ 2`, while an
   `m`-mode truncation per pair scales as `m * (n * (n - 1) / 2)`. -/
theorem T3_relational_growth (n : ℕ) :
    Module.finrank ℝ (PairwiseLags n) = n * (n - 1) / 2 ∧
    Module.finrank ℝ (SymmetricLagSubmodule n) = n * (n - 1) / 2 ∧
    Module.finrank ℝ (SkewTimingSubmodule n) = n * (n - 1) / 2 ∧
    (3 ≤ n → ¬ Function.Surjective (clockedDifferences n) ∧
      Module.finrank ℝ (SkewTimingSubmodule n) -
        Module.finrank ℝ (LinearMap.range (clockedDifferences n)) = (n - 1) * (n - 2) / 2) ∧
    (4 ≤ n → n < Module.finrank ℝ (PairwiseLags n)) ∧
    (∀ m : ℕ, Module.finrank ℝ (UnorderedPair n → Fin m → ℝ) = m * (n * (n - 1) / 2)) :=
  ⟨finrank_pairwiseLags n,
   finrank_symmetricLagSubmodule n,
   finrank_skewTimingSubmodule n,
   fun hn => ⟨not_surjective_clockedDifferences hn, (cycle_timing_excess hn).2⟩,
   fun hn => pairwiseLags_finrank_gt_parts hn,
   fun m => pairwiseTruncated_finrank n m⟩

/-! ## Section 5: T4 — Noise Is Not Timing (Answer to Maass–Orponen / Maass–Sontag) -/

/-- A fixed-dimensional discrete-time system on `ℝᴺ` subject to additive noise
`x(t + 1) = drift(x(t)) + ξ(t)` — the fixed-state-space setting of Maass–Orponen (1998)
and Maass–Sontag (1999). -/
structure NoisyFixedStateSystem (N : ℕ) where
  /-- Deterministic drift on the fixed state space `Fin N → ℝ`. -/
  drift : (Fin N → ℝ) → (Fin N → ℝ)

/-- One step of `S` with additive perturbation `ξ : Fin N → ℝ`. -/
def NoisyFixedStateSystem.stepWithNoise {N : ℕ} (S : NoisyFixedStateSystem N)
    (x ξ : Fin N → ℝ) : Fin N → ℝ :=
  S.drift x + ξ

/-- Trajectory of `S` from initial state `x₀ : Fin N → ℝ` along an arbitrary noise
realization `ω : ℕ → Fin N → ℝ`. -/
def NoisyFixedStateSystem.runWithNoise {N : ℕ} (S : NoisyFixedStateSystem N)
    (x₀ : Fin N → ℝ) (ω : ℕ → Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => x₀
  | t + 1 => S.stepWithNoise (S.runWithNoise x₀ ω t) (ω t)

/-- The state space of any `NoisyFixedStateSystem N` has unchanged real linear dimension `N`. -/
theorem noisy_stateSpace_finrank (N : ℕ) :
    Module.finrank ℝ (Fin N → ℝ) = N := by
  rw [Module.finrank_pi, Fintype.card_fin]

/-- Every set of states visited by a noisy fixed-state system — even the union over all
initial conditions, all noise realizations `ω : ℕ → Fin N → ℝ`, and all times `t : ℕ` —
spans a subspace of `Fin N → ℝ` whose linear dimension is at most `N`. -/
theorem noisy_span_finrank_le (N : ℕ) (A : Set (Fin N → ℝ)) :
    Module.finrank ℝ (Submodule.span ℝ A) ≤ N := by
  calc
    Module.finrank ℝ (Submodule.span ℝ A) ≤ Module.finrank ℝ (Fin N → ℝ) :=
      Submodule.finrank_le _
    _ = N := noisy_stateSpace_finrank N

/-- The set of all states reachable by `S : NoisyFixedStateSystem N` across all initial
states, all noise sequences `ω`, and all steps `t` spans a subspace of `finrank ≤ N`. -/
theorem noisy_all_trajectories_span_finrank_le {N : ℕ} (S : NoisyFixedStateSystem N) :
    Module.finrank ℝ
      (Submodule.span ℝ
        { x : Fin N → ℝ | ∃ (x₀ : Fin N → ℝ) (ω : ℕ → Fin N → ℝ) (t : ℕ),
          S.runWithNoise x₀ ω t = x }) ≤ N :=
  noisy_span_finrank_le N _

/-- At each step, the joint `(state, noise)` input of `S : NoisyFixedStateSystem N` still
lives in a fixed finite-dimensional space `(Fin N → ℝ) × (Fin N → ℝ)` of `finrank = 2 * N`. -/
theorem noisy_step_space_finrank (N : ℕ) :
    Module.finrank ℝ ((Fin N → ℝ) × (Fin N → ℝ)) = 2 * N := by
  rw [Module.finrank_prod, noisy_stateSpace_finrank]
  omega

/-- Conditioned on any noise sequence `ω : ℕ → Fin N → ℝ`, the entire noisy future of
`S : NoisyFixedStateSystem N` is determined by the initial state `x₀ ∈ Fin N → ℝ`
(`finrank = N`). -/
theorem noisy_future_determined_by_fixed_space {N : ℕ} (S : NoisyFixedStateSystem N)
    (ω : ℕ → Fin N → ℝ) :
    ∃ Φ : (Fin N → ℝ) → (ℕ → Fin N → ℝ),
      ∀ x₀ : Fin N → ℝ, S.runWithNoise x₀ ω = Φ x₀ :=
  ⟨fun x₀ => S.runWithNoise x₀ ω, fun _ => rfl⟩

/-- **T4 (Noise is not timing — answer to Maass–Orponen 1998 and Maass–Sontag 1999):**
Contrasts additive noise on a fixed finite state space `Fin N → ℝ` with coupling over a
non-gridded compact Hausdorff continuum `K` (`Infinite K`):
1. Additive noise on `Fin N → ℝ` leaves the state space unchanged (`FiniteDimensional`,
   `finrank = N`, every span of visited states across all noise realizations has
   `finrank ≤ N`, and conditioned on noise the future is a function of `Fin N → ℝ`).
2. Non-gridded coupling over `K` changes the required state space itself to `C(K, ℝ)`:
   `¬ FiniteDimensional ℝ C(K, ℝ)`, `ℵ₀ < Module.rank ℝ C(K, ℝ)`, no linear map
   `C(K, ℝ) →ₗ[ℝ] (Fin N → ℝ)` is injective, and no finite sample grid on `K` determines
   any strictly positive coupling functional.

This does **not** refute Maass–Orponen (1998) or Maass–Sontag (1999): their results govern
fixed-dimensional systems with exogenous noise (clause 1), whereas uncertain timing /
non-gridded coupling leaves that setting (clause 2). -/
theorem T4_noise_is_not_timing (N : ℕ) (K : Type*) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Infinite K] :
    -- (1) Additive noise on a fixed state space leaves the space unchanged (finrank N)
    (FiniteDimensional ℝ (Fin N → ℝ) ∧
     Module.finrank ℝ (Fin N → ℝ) = N ∧
     (∀ S : NoisyFixedStateSystem N,
       Module.finrank ℝ
         (Submodule.span ℝ
           { x : Fin N → ℝ | ∃ (x₀ : Fin N → ℝ) (ω : ℕ → Fin N → ℝ) (t : ℕ),
             S.runWithNoise x₀ ω t = x }) ≤ N) ∧
     (∀ (S : NoisyFixedStateSystem N) (ω : ℕ → Fin N → ℝ),
       ∃ Φ : (Fin N → ℝ) → (ℕ → Fin N → ℝ),
         ∀ x₀ : Fin N → ℝ, S.runWithNoise x₀ ω = Φ x₀)) ∧
    -- (2) Non-gridded coupling over K changes the required state space to C(K, ℝ)
    (¬ FiniteDimensional ℝ C(K, ℝ) ∧
     Cardinal.aleph0 < Module.rank ℝ C(K, ℝ) ∧
     (∀ P : C(K, ℝ) →ₗ[ℝ] (Fin N → ℝ), ¬ Function.Injective P) ∧
     (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
       ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : C(K, ℝ), I.eval f = Φ (fun s => f s.1))) :=
  ⟨⟨inferInstance,
    noisy_stateSpace_finrank N,
    fun S => noisy_all_trajectories_span_finrank_le S,
    fun S ω => noisy_future_determined_by_fixed_space S ω⟩,
   ⟨not_finiteDimensional_continuousMap_of_infinite,
    aleph0_lt_rank_continuousMap_of_compact_infinite,
    fun P hP => not_finiteDimensional_continuousMap_of_infinite (K := K)
      (Module.Finite.of_injective P hP),
    fun I S => no_finite_grid_determines_coupling I S⟩⟩

/-! ## Section 6: Headline Synthesis (T1–T4) -/

/-- **Headline synthesis (`coupling_space_headline`):** Unites T1 (clocked / gridded
coupling gives a fixed finite space of `finrank = N * L`), T2 (non-gridded coupling over
any compact Hausdorff `K` with `Infinite K` forces `C(K, ℝ)` — infinite-dimensional with
uncountable rank and finite-grid separation — instantiated on both time `DelayWindow τ`
and space `SpatialPatch d a b`), T3 (relational growth: `n * (n - 1) / 2` independent
pairwise coordinates, strictly exceeding `n - 1` clock differences for `n ≥ 3`), and T4
(additive noise on `Fin N → ℝ` leaves `finrank = N` unchanged, whereas non-gridded
coupling changes the state space itself). -/
theorem coupling_space_headline (L N n d : ℕ) (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K] :
    -- T1: Clocked lag stack has finrank N * L and determines every ClockedLagSystem's future
    (Module.finrank ℝ (ClockedLagState L N) = N * L ∧
     ∀ S : ClockedLagSystem L N,
       ∃ Φ : ClockedLagState L N → (ℕ → Fin N → ℝ),
         ∀ h : ℕ → Fin N → ℝ, S.futureFromPast h = Φ (restrictLagWindow L N h)) ∧
    -- T2 (general + time + space): Non-gridded coupling creates infinite-dimensional C(K, ℝ)
    (¬ FiniteDimensional ℝ C(K, ℝ) ∧
     ¬ FiniteDimensional ℝ C(DelayWindow τ, ℝ) ∧
     ¬ FiniteDimensional ℝ C(SpatialPatch d a b, ℝ) ∧
     (∀ (I : StrictlyPositiveCoupling K) (S : Finset K),
       ¬ ∃ Φ : (S → ℝ) → ℝ, ∀ f : C(K, ℝ), I.eval f = Φ (fun s => f s.1))) ∧
    -- T3: Pairwise relative-timing data has finrank n * (n - 1) / 2
    (Module.finrank ℝ (PairwiseLags n) = n * (n - 1) / 2 ∧
     Module.finrank ℝ (SymmetricLagSubmodule n) = n * (n - 1) / 2 ∧
     Module.finrank ℝ (SkewTimingSubmodule n) = n * (n - 1) / 2 ∧
     (3 ≤ n → ¬ Function.Surjective (clockedDifferences n))) ∧
    -- T4: Additive noise on Fin N → ℝ stays in finrank N
    (Module.finrank ℝ (Fin N → ℝ) = N ∧
     ∀ S : NoisyFixedStateSystem N,
       Module.finrank ℝ
         (Submodule.span ℝ
           { x : Fin N → ℝ | ∃ (x₀ : Fin N → ℝ) (ω : ℕ → Fin N → ℝ) (t : ℕ),
             S.runWithNoise x₀ ω t = x }) ≤ N) :=
  ⟨⟨(T1_clocked_coupling_finite_space L N).2.1,
    (T1_clocked_coupling_finite_space L N).2.2.1⟩,
   ⟨not_finiteDimensional_continuousMap_of_infinite,
    (T2_time_delay_instance hτ).2.1,
    (T2_spatial_patch_instance hd hab).1,
    fun I S => no_finite_grid_determines_coupling I S⟩,
   ⟨(T3_relational_growth n).1,
    (T3_relational_growth n).2.1,
    (T3_relational_growth n).2.2.1,
    fun hn => ((T3_relational_growth n).2.2.2.1 hn).1⟩,
   ⟨(T4_noise_is_not_timing N K).1.2.1,
    (T4_noise_is_not_timing N K).1.2.2.1⟩⟩

end Unification.BitFromIt.CouplingSpace

#print axioms Unification.BitFromIt.CouplingSpace.T1_clocked_coupling_finite_space
#print axioms Unification.BitFromIt.CouplingSpace.T2_continuum_coupling_creates_space
#print axioms Unification.BitFromIt.CouplingSpace.T2_time_delay_instance
#print axioms Unification.BitFromIt.CouplingSpace.T2_spatial_patch_instance
#print axioms Unification.BitFromIt.CouplingSpace.T3_relational_growth
#print axioms Unification.BitFromIt.CouplingSpace.T4_noise_is_not_timing
#print axioms Unification.BitFromIt.CouplingSpace.coupling_space_headline
