# How much history predicts the next record?

**Contribution branch:** [proof/pulse-finite-memory](https://github.com/todd866/nine-fourths/tree/proof/pulse-finite-memory).

This extends the pulse proof spine with an exact distinction between recovering a hidden state, predicting its future records, and separating it at finite observation precision. It belongs in `lean/pulse` and introduces no H1 premise. Both `Pulse.lean` and `Audit.lean` import the aggregate module `Unification.PredictivePulse` on this branch.

These results are added after the BioSystems submission of 5 December 2026. They extend the existing spine; the submitted tag is unchanged. [MANUSCRIPT.md](MANUSCRIPT.md) supplies proposed text and proof sketches for a revision or follow-up. [VERIFICATION.md](VERIFICATION.md) records the actual build and axiom checks.

## The main results

### 1. A finite window becomes predictive exactly when its partition stops refining

For an arbitrary deterministic state step `f` and readout `h`, write

\[
\Gamma_k(x)=(h(x),h(fx),\ldots,h(f^{k-1}x)),
\qquad E_k=\ker\Gamma_k.
\]

The following are equivalent:

- An exact next-record predictor exists on the windows that actual states produce.
- Equal length-`k` windows always produce equal next records.
- `E_k = E_{k+1}`: one further record makes no new distinctions.
- `E_k = E_\infty`: the window already determines the complete future record history.

For `k > 0`, these are also equivalent to forward invariance of `E_k`. Once closure occurs, every longer window gives the same predictive partition. The proof reuses `PulseDynamics.historyCode_greatest`, connecting the finite-window question directly to the previously defined predictive quotient.

The quantifier is uniform over all allowed states. Agreement along one selected trajectory does not establish this result. The predictor's domain is the set of attained windows, so empty carriers require no arbitrary default observation. At `k = 0`, forward invariance alone is insufficient: the empty-window partition is always invariant, while a zero-record predictor exists only when all present observations agree.

**Lean:** `FinitePrediction.nextDetermined_iff_partition_stops`, `nextDetermined_iff_historyCode`, `nextDetermined_iff_forwardInvariant`, `exists_predictor_iff`, `prefixCode_stabilizes`, `windowStep_prefix`.

### 2. Repeated rates hide individual slices but leave a finite predictive state

For the existing weighted path dynamics,

\[
T_j=a_jb_j^{\mathsf T},\qquad
M_t(T)=\sum_{j=1}^{n}w_j^tT_j.
\]

Let `d` be the number of distinct attained weights. For each weight value, form the block sum

\[
G_\lambda(T)=\sum_{j:w_j=\lambda}T_j.
\]

Two tensors have the same entire history **if and only if** every block sum agrees. The first `d` records already determine all those sums and therefore the entire future. This applies to actual realizable tensors. A block sum itself can have rank greater than one; the proof does not assign it the original single-slice geometry.

The recurrence is explicit. Set

\[
P(z)=\prod_{\lambda\in\operatorname{range}(w)}(z-\lambda)
=z^d+\sum_{r=0}^{d-1}p_rz^r.
\]

Then every actual record sequence satisfies

\[
M_{t+d}=-\sum_{r=0}^{d-1}p_rM_{t+r}.
\]

Repeated and zero weights are allowed. For positive outer dimensions, `d` is the smallest order of any scalar linear recurrence that works for every entry of every actual tensor's history. The lower bound tests a proposed recurrence on actual tensors with a single nonzero slice: each distinct weight must be a root of its characteristic polynomial.

For positive outer dimensions, the complete history identifies every actual tensor **if and only if** the weights are distinct. Repeated weights permit permanent cancellations inside an equal-weight group. Prediction can therefore close while hidden states remain distinct.

**Lean:** `PathRecurrence.realized_history_eq_iff_aggregateByWeight_eq`, `momentRecord_recurrence`, `realized_history_injective_iff`, `distinctWeightCount_le_universal_recurrence_order`, and `PredictivePulse.weighted_prefixCode_eq_historyCode`.

### 3. The hidden width is the sharp worst-case window for distinct rates

Assume both outer matrix dimensions are positive and the `n` known weights are distinct. On the entire realizable carrier,

\[
\text{the first }k\text{ records identify every tensor}
\quad\Longleftrightarrow\quad n\le k,
\]

and, more strongly,

\[
\text{an arbitrary exact next-record predictor exists on length-}k\text{ windows}
\quad\Longleftrightarrow\quad n\le k.
\]

The lower bound respects the rank-one slice constraints. For every `k < n`, solve the scalar Vandermonde system with prescribed first-`n` moments equal to the coordinate vector at `k`, and set

\[
T_j=c_j\mathbf 1_m\mathbf 1_p^{\mathsf T}.
\]

Every slice has rank at most one. Compared with the zero tensor, all records before time `k` agree and the record at `k` differs. Thus a shorter window can fail even to predict the next record. This works when the hidden width greatly exceeds the record dimensions.

The result is a uniform worst-case statement over the full carrier. The earlier two-record theorem remains valid on the additional full-inner-rank locus `rank M_0 = n`. The delayed-record witnesses for positive `k` have `M_0 = 0`, so they do not satisfy that premise. The lower bound is not a computational-complexity exponent or a statement about every particular trajectory.

**Lean:** `PathObservationHorizon.exists_realizable_first_difference`, `first_k_records_injective_iff`, and `PredictivePulse.weighted_exists_predictor_iff`.

### 4. Exact recovery does not give a rate-independent precision guarantee

There is a two-slice example with one scalar record. Take the fixed actual tensors

\[
T=(1,0),\qquad U=(0,1),\qquad w=(1,1-\delta),\quad 0<\delta\le1.
\]

Their maximum coordinate distance is one, while their records obey

\[
M_t(T)=1,\qquad M_t(U)=(1-\delta)^t,
\qquad 0\le M_t(T)-M_t(U)\le t\delta.
\]

For every finite horizon `H` and tolerance `epsilon > 0`, some strictly positive rate gap makes all observations at times `0` through `H` closer than that tolerance. The exact records still differ at time one. Consequently, no positive observation-separation bound works uniformly over all distinct rates in `[0,1]`, even for these unit-separated actual states.

The rate gap is chosen after the horizon and tolerance. This does not rule out stability estimates that depend on a fixed positive gap. Closeness in an absolute-error metric does not mean every quantizer must produce identical symbols.

There is also an operational bounded-noise theorem. For any positive noise allowance and finite horizon, choose the common midpoint window of these two histories. It is within the allowed absolute error of both. Every decoder of that same window into an estimate of the first hidden coordinate must err by at least `1/2` on one of the two actual states. The rates and common window are fixed before the decoder is quantified, so allowing the decoder to know the rates does not remove this ambiguity.

**Lean:** `PathPrecision.history_difference_bounds`, `finite_horizon_indistinguishability`, `no_uniform_observation_separation`, `finite_horizon_bounded_noise_ambiguity`.

### 5. The irrational oscillator lies on the other side of finite closure

The existing `MetatimeArrow.record_step_not_autonomous` theorem already supplies the difficult oscillator argument. The new bridge identifies its list records with the generic finite windows and proves, for every finite `k`,

\[
E_{k+1}\subsetneq E_k,
\qquad E_k\ne E_\infty.
\]

The separating states can be chosen on the same forward irrational orbit. No globally correct next-record predictor on fixed-length attained windows exists for the nontrivial arc readout. For each length there is an ambiguous window; the statement does not say every window is ambiguous, nor does it assert a positive entropy rate.

**Lean:** `PredictionBoundary.irrational_prefix_next_witness`, `irrational_prefixCode_strict`, `irrational_prefix_ne_historyCode`, `irrational_no_window_predictor`.

## The place in the paper's spine

| Question | Exact checked answer |
|---|---|
| When can a finite record become its own predictive state? | When one additional observation stops refining its collision partition |
| What survives forever under repeated weighted rates? | The sums within equal-weight groups |
| How long can an actual hidden distinction wait before appearing? | Any first-separation time below the hidden width, for distinct known rates |
| Does a short exact reconstruction theorem guarantee robustness? | No uniform separation survives arbitrarily small rate gaps |
| Can the existing irrational oscillator close after a finite window? | Its finite-window partitions refine strictly at every length |

These results make prediction, hidden-state recovery, and observation precision separate mathematical claims. A finite number of exact real-valued matrix observations is not a finite-bit memory bound, and none of these results adds a Landauer premise, an H1 premise, or a physical computational exponent.

## Files and use

| Module | Role |
|---|---|
| `FinitePrediction.lean` | Generic finite-window criterion and attained-window update |
| `PathRecurrence.lean` | Repeated-weight quotient, explicit recurrence, exact observability criterion |
| `PathObservationHorizon.lean` | Actual rank-one-slice lower-bound witnesses and sharp recovery horizon |
| `PathPrecision.lean` | Clustered-rate precision obstruction |
| `PredictionBoundary.lean` | Connection to the existing irrational-oscillator theorem |
| `PredictivePulse.lean` | Aggregate import and sharp arbitrary-predictor theorem |

All module paths are under `lean/pulse/Unification`. A new Lean file can import the whole package with `import Unification.PredictivePulse`. Both shared roots already include it on this branch.

From the repository root, the focused verifier is:

```sh
bash writeups/pulse-finite-memory/verify.sh
```

The project keeps Lean 4.36.0 and Mathlib v4.36.0. The ordinary full-project check remains `bash lean/pulse/verify.sh`. These are optional verification instructions for a checked-out branch; there is no patch-transfer step.

## Coordination and mathematical provenance

The contribution started from main commit `7b8e3145e2bd455fd7a69171b3413c1146841297`, which already includes the earlier pulse extension and its subsequent scope note. Open work claims and pull requests were checked before selection; none were listed. A separate worktree and branch were used. Independent workers owned distinct new modules; the root integrated shared imports, audits and documentation.

The earlier scope note was sharpened in two places. Surjectivity means that rank alone excludes no possible record; a chosen record still constrains the tensor to its contraction fibre. The precision limitation is now supported by a concrete clustered-rate theorem, without an unsupported universal exponential-width claim.

The methods are standard finite-observation equivalence, Vandermonde interpolation, polynomial root counting, linear recurrences and Bernoulli's inequality. The contribution is their checked composition with the pulse's actual nonlinear carrier and the existing oscillator argument. Relevant primary library sources are [Mathlib's Vandermonde development](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Vandermonde.html), [linear recurrences](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/LinearRecurrence.html), and [ordered-ring power inequalities](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Ring/Pow.html). The exact pinned sources are identified in the verification note.
