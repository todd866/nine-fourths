# Finite Lifts vs the Infinite-Dimensional Whole

**Lean module:** `lean/mathlib/Unification/BitFromIt/FiniteLifts.lean` (`Unification.BitFromIt.FiniteLifts`)

Can a sequence of finite lifts ever reach an infinite-dimensional whole? No — and the sharper point is that finite lifts can look indistinguishable from the whole under every finite set of measurements while still reaching almost none of it.

## 1. Plain English

### What a lift is

Start with a finite-dimensional state space and enlarge it by adjoining finitely many new coordinates or degrees of freedom. Repeat that step as many times as you like: `1, 2, 3, …`. Each enlargement is a **finite lift**, and the resulting space after `n` steps is **stage `n`**.

In the concrete Hilbert space `ℓ²(ℕ, ℝ)` of square-summable real sequences `(x₀, x₁, x₂, …)` with `∑ xₖ² < ∞`, stage `n` is the `n`-dimensional subspace spanned by the first `n` standard unit vectors `e₀, …, eₙ₋₁` — sequences that vanish from coordinate `n` onward. The union of all finite stages is the space of finitely supported sequences (every finite linear combination of standard basis vectors).

No finite stage is the whole space `ℓ²(ℕ, ℝ)`: stage `n` always misses `eₙ` (and indeed every infinite-dimensional space equals none of its finite-dimensional subspaces). Order-theoretically, the first infinite ordinal `ω` is a limit ordinal, never the successor of any ordinal before it. You cannot step to `ω` by one more finite lift.

### What dense means

A subset `S` of a metric space is **dense** if every point of the whole space can be approximated arbitrarily closely by points of `S`.

In `ℓ²(ℕ, ℝ)`, the union of all finite stages is dense: truncating any square-summable sequence `x` to its first `n` coordinates gives a stage-`n` point whose `ℓ²` distance from `x` shrinks to `0` as `n → ∞`. Consequently, for **any** target point `x ∈ ℓ²(ℕ, ℝ)`, **any** positive tolerance `ε > 0`, and **any** finite collection of continuous linear measurements (readouts) `φ₁, …, φₘ`, there is a finite stage `n` and a point `y` in stage `n` matching every one of those readouts to within `ε`:

`|φᵢ(x) - φᵢ(y)| < ε` for all `i = 1, …, m`.

Under every finite battery of continuous linear tests at any nonzero tolerance, the finite-lift union is **indistinguishable** from the whole space.

### What meagre means

A subset is **nowhere dense** if its closure contains no nonempty open ball — no matter how small a ball you draw around any point, it cannot fit inside the set's closure. A subset is **meagre** (first category in the sense of Baire) if it is a countable union of nowhere-dense sets.

In `ℓ²(ℕ, ℝ)`, every finite stage is closed (every finite-dimensional subspace over `ℝ` is closed) and strictly proper, so it contains no open ball: each stage is nowhere dense. Taking the union over all `n ∈ ℕ` gives a countable union of nowhere-dense sets, so the entire finite-lift union is **meagre**.

Because `ℓ²(ℕ, ℝ)` is complete, the Baire category theorem guarantees that the complement of any meagre set is **residual** and **dense** — in particular, nonempty and topologically "almost everything." The same Baire argument proves that no complete infinite-dimensional normed space (such as `ℓ²(ℕ, ℝ)`) admits a countable Hamel basis: its algebraic dimension is strictly uncountable (`ℵ₀ < rank`).

### Why both hold at once

It feels paradoxical that one set can be both **everywhere** (dense) and **almost nowhere** (meagre), until you recall the simplest everyday analogy: the rational numbers `ℚ` inside the real line `ℝ`.

- `ℚ` is dense in `ℝ`: every real number is matched to arbitrary precision by a rational number.
- `ℚ` is a countable union of single points `{q}`, each closed with empty interior, so `ℚ` is meagre in `ℝ`, and the irrationals `ℝ \ ℚ` are residual and dense.

The finite-lift union in `ℓ²(ℕ, ℝ)` is the exact infinite-dimensional analogue of `ℚ` inside `ℝ`. Every finite-dimensional slice has zero thickness in the ambient space; piling up countably many slices lets you pass arbitrarily close to every point, yet never produces a single open ball's worth of interior.

The same topological obstruction extends far beyond linear subspaces. By Riesz's theorem, no closed ball of positive radius in an infinite-dimensional normed space is compact, so **every compact subset of an infinite-dimensional normed space is nowhere dense**. Any `σ`-compact space — a countable union of compact sets, including every Euclidean parameter space `ℝᵈ` — therefore maps continuously onto a **meagre** subset of `ℓ²(ℕ, ℝ)`. Even a countable family of continuous finite-parameter models `fₖ : ℝ^{dₖ} → ℓ²(ℕ, ℝ)` with arbitrarily growing finite parameter counts `dₖ` together reaches only a meagre subset of the whole.

---

## 2. Formal Declarations (`Unification.BitFromIt.FiniteLifts`)

All theorems in `lean/mathlib/Unification/BitFromIt/FiniteLifts.lean` are proved in Lean 4 / Mathlib with zero `sorry`, no `native_decide`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Setup (`ℓ²(ℕ, ℝ)` and finite lift stages)

| Declaration | Role |
| --- | --- |
| `l2` | `lp (fun _ : ℕ => ℝ) 2`, the real Hilbert space `ℓ²(ℕ, ℝ)`. |
| `stdBasis n` | The `n`-th standard unit vector `lp.single 2 n (1 : ℝ)`. |
| `finiteStage n` | `Submodule.span ℝ (stdBasis '' Finset.range n)`, the `n`-th finite lift stage. |
| `finiteLiftUnion` | `⋃ n : ℕ, (finiteStage n : Set l2)`, the union of all finite stages. |
| `finiteLiftSubmodule` | `Submodule.span ℝ (Set.range stdBasis)`, the span of the standard basis. |
| `finitelySupported` | `{x : l2 \| (Function.support (x : ℕ → ℝ)).Finite}`. |
| `finiteLiftUnion_eq_span` | `finiteLiftUnion = (finiteLiftSubmodule : Set l2)`. |
| `finiteLiftUnion_eq_finitelySupported` | `finiteLiftUnion = finitelySupported`. |
| `linearIndependent_stdBasis` | `LinearIndependent ℝ stdBasis`. |
| `not_finiteDimensional_l2` | `¬ FiniteDimensional ℝ l2`. |

### T1 — No stage is the whole

| Declaration | Statement |
| --- | --- |
| `liftTower V₀ W n` | Tower obtained by successively adjoining `W 0, W 1, …` to `V₀`. |
| `finiteLiftTower_finiteDimensional` | Every finite stage `liftTower V₀ W n` of a tower with finite-dimensional base and increments is finite-dimensional. |
| `stage_ne_top_of_infiniteDimensional` | In any infinite-dimensional vector space `E`, every finite-dimensional subspace `V` satisfies `V ≠ ⊤`. |
| `finiteStage_finiteDimensional` | Every `finiteStage n` in `ℓ²(ℕ, ℝ)` is finite-dimensional. |
| `finiteStage_ne_top` | `finiteStage n ≠ ⊤` for all `n : ℕ` (with explicit witness `stdBasis_notMem_finiteStage : stdBasis n ∉ finiteStage n`). |
| `omega0_isSuccLimit` | `Order.IsSuccLimit Ordinal.omega0` (citing Mathlib's `Ordinal.isSuccLimit_omega0`). |
| `omega0_not_isSucc` | `∀ o : Ordinal, Order.succ o ≠ Ordinal.omega0`. |
| `natCast_ne_omega0` | `∀ n : ℕ, (n : Ordinal) ≠ Ordinal.omega0`. |
| `T1_no_stage_is_whole` | Combined T1 statement: every finite-dimensional stage in an infinite-dimensional space is proper, and `ω` is a limit ordinal, never a successor. |

### T2 — Indistinguishable under every finite readout

| Declaration | Statement |
| --- | --- |
| `tendsto_finiteTrunc` | For every `x : l2`, `finiteTrunc n x → x` in `ℓ²` norm as `n → ∞`. |
| `dense_finiteLiftUnion` | `Dense finiteLiftUnion` (and equivalently `dense_finiteLiftSubmodule`, `dense_finitelySupported`). |
| `exists_mem_matching_readouts_of_dense` | In any normed space, a dense set matches every finite set `Φ` of continuous linear readouts of any `x` within any `ε > 0`. |
| `finite_stage_matches_readouts_normed` | For every `x : l2`, `ε > 0`, and finite set of continuous linear maps `Φ : Finset (l2 →L[ℝ] F)`, some stage `n` contains `y ∈ finiteStage n` with `‖φ x - φ y‖ < ε` for all `φ ∈ Φ`. |
| `finite_stage_matches_readouts` | Scalar functional specialisation: `|φ x - φ y| < ε` for all `φ ∈ Φ : Finset (l2 →L[ℝ] ℝ)`. |
| `T2_indistinguishable` | Combined T2 statement: density of all three descriptions of the finite-lift union plus finite-readout matching. |

### T3 — Almost nowhere (meagre union and no countable Hamel basis)

| Declaration | Statement |
| --- | --- |
| `submodule_isNowhereDense_of_isClosed_ne_top` | Any closed proper subspace of a normed space over a nontrivially normed field is nowhere dense. |
| `submodule_isNowhereDense_of_finiteDimensional` | Any finite-dimensional subspace of an infinite-dimensional normed space over a complete nontrivially normed field is nowhere dense. |
| `isMeagre_iUnion_finiteDimensional` | Any countable union of finite-dimensional subspaces of an infinite-dimensional normed space is meagre. |
| `finiteStage_isClosed`, `finiteStage_isNowhereDense` | Each `finiteStage n` is closed and nowhere dense in `ℓ²(ℕ, ℝ)`. |
| `isMeagre_finiteLiftUnion` | `IsMeagre finiteLiftUnion` (and `isMeagre_finiteLiftSubmodule`, `isMeagre_finitelySupported`). |
| `dense_compl_finiteLiftUnion`, `finiteLiftUnion_ne_univ` | By Baire, `finiteLiftUnionᶜ` is dense (residual) and `finiteLiftUnion ≠ Set.univ`. |
| `no_countable_hamel_basis` | No complete infinite-dimensional normed space over a complete nontrivially normed field admits a countable Hamel basis (`IsEmpty (Module.Basis ι 𝕜 E)`). |
| `not_countable_of_hamel_basis` | Every Hamel basis of a complete infinite-dimensional normed space is uncountable. |
| `aleph0_lt_rank_of_complete_infiniteDimensional` | `Cardinal.aleph0 < Module.rank 𝕜 E` for every complete infinite-dimensional normed space `E`. |
| `l2_no_countable_hamel_basis`, `T3_almost_nowhere` | Specialisation to `ℓ²(ℕ, ℝ)` and combined T3 statement. |

### T4 — Headline theorem (one statement)

| Declaration | Statement |
| --- | --- |
| `T4_finite_lifts_headline` | Every finite set of continuous linear readouts of every point in `ℓ²(ℕ, ℝ)` is matched within any `ε > 0` by a finite lift, **and** `IsMeagre finiteLiftUnion`. |
| `T4_finite_lifts_dense_yet_meagre` | `Dense finiteLiftUnion ∧ IsMeagre finiteLiftUnion ∧ Dense finiteLiftUnionᶜ` together with finite-readout matching. |

### T5 — Finitely parameterised continuous systems

| Declaration | Statement |
| --- | --- |
| `isCompact_isNowhereDense_of_infiniteDimensional` | Every compact subset of an infinite-dimensional normed space over a complete nontrivially normed field is nowhere dense (via Riesz's theorem). |
| `isSigmaCompact_isMeagre_of_infiniteDimensional` | Every `σ`-compact subset of an infinite-dimensional normed space is meagre. |
| `isMeagre_range_of_continuous_sigmaCompact` | The image of any continuous map from a `σ`-compact space into an infinite-dimensional normed space is meagre. |
| `dense_compl_range_of_continuous_sigmaCompact`, `not_surjective_of_continuous_sigmaCompact` | In an infinite-dimensional Banach space, such a map has dense complement and cannot be surjective. |
| `isCompact_isNowhereDense_l2`, `isMeagre_range_sigmaCompact_l2` | Specialisations to `ℓ²(ℕ, ℝ)`. |
| `isMeagre_range_fin_real_l2`, `isMeagre_range_euclidean_l2` | Any continuous `f : (Fin d → ℝ) → l2` or `f : EuclideanSpace ℝ (Fin d) → l2` has meagre image. |
| `isMeagre_iUnion_range_fin_real_l2` | Any countable union of images of continuous finite-parameter maps `fₖ : (Fin (d k) → ℝ) → l2` is meagre. |
| `T5_finitely_parameterised_systems` | Combined T5 statement for `ℓ²(ℕ, ℝ)`. |

---

## 3. Reading and Scope: What Is Proved vs Thesis

### What is mathematically proved

The Lean theorems prove a purely topological and functional-analytic fact about infinite-dimensional complete normed spaces (with `ℓ²(ℕ, ℝ)` as the canonical witness):

1. **No finite lift reaches the whole (T1).** Every finite stage is finite-dimensional and strictly proper; `ω` is a limit ordinal, not a successor.
2. **Finite readouts cannot tell finite lifts from the whole (T2).** Because the union of finite stages is dense in `ℓ²(ℕ, ℝ)`, any finite collection of continuous linear measurements at any positive tolerance `ε > 0` is matched by some finite-stage point.
3. **Finite lifts and finite-parameter continuous systems reach only a meagre set (T3–T5).** The union of all finite linear stages is meagre, no complete infinite-dimensional normed space has a countable Hamel basis, every compact subset is nowhere dense, and the image of any continuous map from any `σ`-compact parameter space — including `ℝᵈ` for any `d`, and even any countable family of such spaces with growing `dₖ` — is meagre in `ℓ²(ℕ, ℝ)`, leaving a dense residual complement untouched.

Nothing in T1–T5 depends on empirical claims about neural networks, brains, biology, or cognition.

### What is thesis (commitment, not proved)

The **artificial intelligence vs intelligence** reading is a **thesis**, not a theorem:

- **Formal anchor (proved):** A trained or parameterised artificial system whose reachable states are given by a continuous map from a finite-dimensional parameter space `ℝᵈ` (or a countable sequence of ever-larger finite-dimensional architectures `ℝ^{dₖ}`) into an infinite-dimensional state space `ℓ²` can match any finite set of continuous linear benchmarks/readouts arbitrarily well (T2), while the totality of states it can occupy is meagre in the ambient space (T4, T5).
- **Substantive commitment (not proved):** Treating biological or embodied intelligence as genuinely occupying points of the infinite-dimensional completion — outside the meagre finite-lift and `σ`-compact locus — is a **philosophical and physical commitment**, not a mathematical consequence of T1–T5. Lean proves the gap between dense finite-stage / finite-parameter approximation and topological genericity in a complete infinite-dimensional space; locating real minds on the completion side of that gap is the paper's thesis, open to empirical and conceptual argument rather than settled by Baire category alone.
