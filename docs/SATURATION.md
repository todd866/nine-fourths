# Bandwidth Saturation: Condensation, Inference Error, and Costly Display

When high-dimensional upstream structure must pass through a finite set of low-dimensional channels, bounded channels fill to capacity and any excess load is forced into whichever channel remains unbounded. The concentrated channel then looks as though it carries an irrational share of energy or value, even when every channel has equal intrinsic worth. What is happening is bandwidth saturation, not a disproportionate valuation of the condensed channel.

[`lean/mathlib/Unification/Saturation.lean`](../lean/mathlib/Unification/Saturation.lean) formalises this mechanism as a domain-neutral conservation lemma, proves the resulting inference error for a proportional-allocation observer, and develops two readings: ideal 3D Bose–Einstein condensation (conditional on named statistical-mechanics premises) and costly signalling contrasted against `Unification.Signalling.Classical` (Spence 1973; Zahavi 1975; Grafen 1990).

## Quick Verification

```sh
cd lean/mathlib
lake build Unification.Saturation Unification
lake env lean Unification/Saturation.lean
```

Every theorem in `Unification.Saturation` compiles under Lean 4.36.0 / Mathlib v4.36.0 with zero `sorry`, zero `admit`, zero `native_decide`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Status and Label Table

Status codes separate unconditional theorems, conditional consequences of named premises, definitions/illustrations, and interpretive theses:

- **PROVED** — unconditional Lean theorem in `Unification.Saturation` whose statement matches the claim.
- **CONDITIONAL** — Lean theorem proved conditional on explicit named premises listed in the Scope column.
- **DEFINITION** — construction, embedding, or definitional unpacking (`rfl`, constant-function differentiability) rather than a derived result.
- **ILLUSTRATION** — stylized model construction illustrating a contrast (not a claim about a classical theory).
- **NAMED PREMISE** — external physical bound entered as an explicit structure field, never as a global Lean postulate.
- **THESIS** — empirical, anthropological, or economic interpretation outside formal type theory.

| # | Claim | Lean Declaration | Status | Scope / Premises / Notes |
| --- | --- | --- | --- | --- |
| 1 | Overflow lower bound $x_k \ge N - C$ and $x_k \ge \max(0, N - C)$ | `ChannelLoad.overflow_ge_sub_totalCap`, `ChannelLoad.overflow_ge_forcedLoad` | **PROVED** | General conservation over `Fin (m + 1)` non-negative channel loads with `m` capacity-bounded channels. |
| 2 | Strict positivity ($x_k > 0$) and share bound ($x_k / N \ge 1 - C/N$) for $N > C$, with $x_k(N)/N \to 1$ as $N \to \infty$ | `ChannelLoad.overflow_pos_of_gt_totalCap`, `ChannelLoad.overflow_share_ge`, `tendsto_shareLowerBound_one`, `tendsto_overflow_share_one` | **PROVED** | Squeeze theorem using `1 - C/N ≤ x_k(N)/N ≤ 1` at fixed total capacity $C$. |
| 3 | Exact attainment $x_k = N - C \iff$ all bounded channels are full, and $\max(0, N - C)$ is always attainable | `ChannelLoad.overflow_eq_sub_totalCap_iff`, `exists_attaining_forcedLoad` | **PROVED** | Sharpness of the minimum forced load for any non-negative capacity vector and $N \ge 0$. |
| 4 | Kink geometry: $\max(0, N - C)$ is $0$ with derivative $0$ for $N < C$, linear with slope $1$ for $N > C$, and non-differentiable at $N = C$ | `forcedLoad_eq_zero_of_le`, `forcedLoad_eq_sub_of_ge`, `forcedLoad_slope_above`, `forcedLoad_hasDerivAt_lt`, `forcedLoad_hasDerivAt_gt`, `forcedLoad_not_differentiableAt` | **PROVED** | Left slope $0$ and right slope $1$ meet at $N = C$. |
| 5 | Proportional-allocation observer infers $v_k / v_i \ge (N - C) / c_i$, unbounded as $N \to \infty$ | `ProportionalObserver`, `inferred_value_ratio_ge`, `tendsto_inferred_ratio_bound_atTop` | **PROVED** | Holds for every proportional observer (`load j = scale * inferredValue j`, `scale > 0`) whenever bounded channel `i` has positive load. |
| 6 | Equal true marginal values are consistent with every feasible allocation; for every bound $B$ there exists $N > C$ and a capacity-saturated allocation consistent with equal true values ($v_k / v_i = 1$) on which every proportional observer infers $v_k / v_i > B$ | `EqualTrueValues`, `ValueConsistent`, `equalTrueValues_consistent_with_any_load`, `seems_irrational` | **PROVED** | Under uniform positive true value $v_0$, total value $v_0 N$ is identical across all feasible allocations of total load $N$; `seems_irrational` is existential in $N$ and $s$ (it does not claim every allocation with $N > C$ exceeds $B$, nor that the allocation is irrational). |
| 7 | Ideal 3D Bose gas excited-state capacity bound $N_{\mathrm{ex}} \le N (T / T_c)^{3/2}$ and particle conservation $N_{\mathrm{ex}} + N_0 = N$ for $0 \le T < T_c$ | `IdealBoseGas3D` (`excited_cap_bound`, `particle_conservation`) | **NAMED PREMISE** | Packages the 3D Bose integral capacity bound and particle conservation as explicit structure fields; statistical-mechanics derivation is not formalised here. |
| 8 | Embedding of `IdealBoseGas3D` into `ChannelLoad 1` | `IdealBoseGas3D.toChannelLoad` | **DEFINITION** | Maps the excited manifold to bounded channel `0` (cap $N_c(T)$) and ground state $N_0$ to the unbounded overflow channel. |
| 9 | Ground-state condensation inequalities $N_0 \ge N(1 - (T/T_c)^{3/2})$, $N_0 > 0$, $N_0 / N \ge 1 - (T/T_c)^{3/2}$, attained iff $N_{\mathrm{ex}} = N_c(T)$ | `IdealBoseGas3D.bose_ground_occupancy_ge`, `IdealBoseGas3D.bose_condensate_pos`, `IdealBoseGas3D.bose_condensate_fraction_ge`, `IdealBoseGas3D.bose_condensate_eq_iff_excited_saturated` | **CONDITIONAL** | Conditional on `IdealBoseGas3D.excited_cap_bound` and `IdealBoseGas3D.particle_conservation` (via Section 1). The classical equilibrium equality $N_0 / N = 1 - (T/T_c)^{3/2}$ holds iff $N_{\mathrm{ex}} = N_c(T)$; any smaller $N_{\mathrm{ex}}$ also inhabits `IdealBoseGas3D`. |
| 10 | Condensate-fraction lower-bound expression $1 - (T/T_c)^{3/2} \to 1$ as $T \to 0^+$ | `tendsto_bose_fraction_bound_one` | **PROVED** | One-sided limit (`𝓝[>] 0`) on the bound expression $1 - (T/T_c)^{3/2}$ (not directly on $N_0 / N$). |
| 11 | Saturation signaller display floor $\max(0, N - C)$, threshold-linearity ($0$ below $C$, derivative $0$ for $N < C$, slope $1$ for $N > C$), and non-differentiable kink at $N = C$ | `SaturationSignaller.displayInvestment_is_exact_floor`, `SaturationSignaller.displayInvestment_threshold_linear`, `SaturationSignaller.displayInvestment_kink` | **PROVED** | Derived from Section 1 (`forcedLoad`) in the `SaturationSignaller` channel model. |
| 12 | Quality-independence of `SaturationSignaller.displayInvestment` at fixed $N$ | `SaturationSignaller.displayInvestment_indep_quality` | **DEFINITION** | Holds by `rfl` because `SaturationSignaller.displayInvestment` ignores sender quality `q` by definition. |
| 13 | Classical Spence–Grafen separating handicap: strict quality separation at fixed $N$, contrasted against saturation's quality-independence and kink at $N = C$ | `HandicapSpenceModel`, `HandicapSpenceModel.equilibrium_separates`, `HandicapSpenceModel.displayInvestment_varies_with_quality`, `saturation_vs_handicap_signature` | **PROVED** | Imports `Unification.Signalling.Classical` (`SpenceGrafen`, `DifferentialCost`, `separating_of_differential`, `witnessPaid`). Classical handicap side states only quality separation (no claim of smoothness in $N$); saturation slopes $0$ and $1$ are in `displayInvestment_threshold_linear`. |
| 14 | Constant-in-$N$ differentiability of the static `HandicapSpenceModel.displayInvestment` | `HandicapSpenceModel.displayInvestment_no_kink` | **DEFINITION** | `differentiableAt_const` because the static Spence–Grafen embedding discards $N$; not a prediction of handicap theory. |
| 15 | Stipulated quadratic differential-cost payoff $(b_0 + b_1 N)I - \tfrac12 \mathrm{mc}(q)I^2$: unique maximiser $(b_0 + b_1 N)/\mathrm{mc}(q)$, strict quality separation for $N \ge 0$, differentiability at $N = C$, and contrast with saturation | `ContinuousHandicap`, `ContinuousHandicap.displayInvestment_maximizes`, `ContinuousHandicap.displayInvestment_varies_with_quality`, `ContinuousHandicap.displayInvestment_hasDerivAt`, `ContinuousHandicap.displayInvestment_no_kink`, `saturation_vs_continuousHandicap_signature` | **ILLUSTRATION** | Stipulated quadratic payoff (not Grafen 1990 or handicap theory in general). Quality separation holds for $N \ge 0$. |
| 16 | Separate axis disjointness: quality-independence vs. strict quality separation at $N$, and non-differentiability vs. differentiability at $C$ | `quality_indep_disjoint_separating`, `kink_disjoint_differentiable` | **PROVED** | Each lemma uses only its own axis's hypotheses (order contradiction on quality; differentiability contradiction at $C$ without quality hypotheses). |
| 17 | Real-world costly displays as upstream bandwidth saturation rather than handicaps | — | **THESIS** | Empirical/interpretive reading of biological and social signalling; not settled by type theory. |
| 18 | Potlatch (ceremonial wealth destruction and feasting) as bandwidth saturation | — | **THESIS** | Anthropological interpretation; see [Potlatch and Conspicuous Consumption](#4-potlatch-and-conspicuous-consumption-thesis). |
| 19 | Conspicuous consumption (Veblen 1899) as bandwidth saturation | — | **THESIS** | Economic interpretation; see [Potlatch and Conspicuous Consumption](#4-potlatch-and-conspicuous-consumption-thesis). |

---

## 1. General Saturation Lemma and Inference Error

Let $x_0, \dots, x_{m-1}, x_m \ge 0$ satisfy $\sum_{j=0}^{m} x_j = N$, with bounded channels $x_i \le c_i$ for $i < m$ and combined bounded capacity $C = \sum_{i < m} c_i$. The unbounded channel $x_m$ (`ChannelLoad.overflow`) obeys:

- **Forced overflow:** $x_m \ge N - C$ and $x_m \ge \max(0, N - C)$ (`overflow_ge_sub_totalCap`, `overflow_ge_forcedLoad`).
- **Macroscopic dominance:** for $N > C$, $x_m > 0$ and $x_m / N \ge 1 - C/N$, so any family of allocations with fixed $C$ has $x_m(N) / N \to 1$ as $N \to \infty$ (`overflow_pos_of_gt_totalCap`, `overflow_share_ge`, `tendsto_overflow_share_one`).
- **Sharpness and kink:** equality $x_m = N - C$ holds if and only if every bounded channel is full (`overflow_eq_sub_totalCap_iff`). The minimum forced load `forcedLoad C N := max 0 (N - C)` is always attainable (`exists_attaining_forcedLoad`), has derivative $0$ for $N < C$, derivative $1$ for $N > C$, and is non-differentiable at the threshold $N = C$ (`forcedLoad_hasDerivAt_lt`, `forcedLoad_hasDerivAt_gt`, `forcedLoad_not_differentiableAt`).

**Proportional-observer inference error.** A `ProportionalObserver` interprets observed loads as proportional to marginal channel value (`load j = scale * inferredValue j`, `scale > 0`). Whenever bounded channel $i$ carries positive load, the observer infers
$$\frac{v_m}{v_i} = \frac{x_m}{x_i} \ge \frac{N - C}{c_i},$$
which diverges to $+\infty$ as $N \to \infty$ (`inferred_value_ratio_ge`, `tendsto_inferred_ratio_bound_atTop`). Yet if every channel has the same positive true marginal value $v_0$ (`EqualTrueValues`), then every feasible allocation of total load $N$ delivers the exact same total value $v_0 N$ (`equalTrueValues_consistent_with_any_load`). Thus `seems_irrational` proves that equal true marginal values ($v_m / v_i = 1$) are consistent with allocations for which every proportional observer infers $v_m / v_i > B$ for any prescribed $B$.

---

## 2. Bose–Einstein Condensation Reading (`CONDITIONAL`)

In an ideal 3D Bose gas of $N$ particles below the critical temperature $T_c$, the excited-state manifold cannot hold more than the critical number
$$N_c(T) = N \left(\frac{T}{T_c}\right)^{3/2}.$$
`IdealBoseGas3D` enters this bound explicitly as a **NAMED PREMISE** (`excited_cap_bound`) together with particle conservation $N_{\mathrm{ex}} + N_0 = N$ (`particle_conservation`), without attempting to formalise the 3D Bose–Einstein integral ($\mu = 0$).

`IdealBoseGas3D.toChannelLoad` (**DEFINITION**) maps the gas into `ChannelLoad 1` (the excited manifold as the single capacity-limited channel with cap $N_c(T)$, and the ground state as the unbounded overflow channel $N_0$). Section 1 then yields the following consequences, **CONDITIONAL** on `excited_cap_bound` and `particle_conservation`:

- $N_0 \ge N \bigl(1 - (T/T_c)^{3/2}\bigr)$ (`bose_ground_occupancy_ge`),
- $N_0 > 0$ for every $0 \le T < T_c$ (`bose_condensate_pos`),
- condensate fraction $N_0 / N \ge 1 - (T/T_c)^{3/2}$ (`bose_condensate_fraction_ge`),
- exact equality $N_0 = N(1 - (T/T_c)^{3/2}) \iff N_{\mathrm{ex}} = N_c(T)$ (`bose_condensate_eq_iff_excited_saturated`).

Separately, `tendsto_bose_fraction_bound_one` (**PROVED**) establishes that the lower-bound expression $1 - (T/T_c)^{3/2} \to 1$ as $T \to 0^+$ (`𝓝[>] 0`); this is a limit on the bound expression itself, not directly on $N_0 / N$.

Because `IdealBoseGas3D` assumes only the inequality $N_{\mathrm{ex}} \le N_c(T)$, any state with smaller $N_{\mathrm{ex}}$ also inhabits the structure. The classical equilibrium equality $N_0 / N = 1 - (T/T_c)^{3/2}$ is therefore not proved unconditionally here: these theorems are **CONDITIONAL** rearrangements of `excited_cap_bound` and `particle_conservation`, attaining the classical equality precisely when the excited states saturate ($N_{\mathrm{ex}} = N_c(T)$).

---

## 3. Costly-Signalling Reading (`THESIS`) and Model Comparisons

**The saturation reading (`THESIS`).** Suppose a signaller has upstream communicative demand $N$ — for instance, conveying high-dimensional standing, social ties, or physiological condition — that must pass through $m$ bounded low-dimensional channels (total capacity $C$) plus one unbounded costly display channel (`SaturationSignaller`). Minimising display cost routes as much load as possible through the bounded channels and forces the overflow $\max(0, N - C)$ into the costly display (`displayInvestment_is_exact_floor`, **PROVED**), yielding threshold-linear slopes $0$ below $C$ and $1$ above $C$ (`displayInvestment_threshold_linear`, **PROVED**) and a non-differentiable kink at $N = C$ (`displayInvestment_kink`, **PROVED**). Quality-independence at fixed $N$ (`displayInvestment_indep_quality`) is **DEFINITION** (`rfl`), since `SaturationSignaller.displayInvestment` ignores sender quality `q` by construction.

**Contrast with classical handicap signalling and a stipulated quadratic illustration.** `Unification.Saturation` imports [`Unification.Signalling.Classical`](../lean/mathlib/Unification/Signalling/Classical.lean) (Spence 1973; Zahavi 1975; Grafen 1990) and compares `SaturationSignaller` against two models:

1. `HandicapSpenceModel` (**PROVED** quality separation): wraps a `SpenceGrafen` game satisfying `DifferentialCost` (instantiated concretely by `witnessPaid`), where `separating_of_differential` guarantees a strict separating equilibrium in which `.low` sends `.quiet` ($0$) and `.high` sends `.ornate` ($> 0$), giving $I(\mathrm{low}, N) < I(\mathrm{high}, N)$ (`displayInvestment_varies_with_quality`). Classical handicap theory predicts quality separation, not smoothness in an exogenous demand $N$; `HandicapSpenceModel.displayInvestment_no_kink` is merely **DEFINITION** (`differentiableAt_const` from embedding the static game by ignoring $N$) and is excluded from the handicap signature.
2. `ContinuousHandicap` (**ILLUSTRATION**): a stipulated quadratic differential-cost payoff $(b_0 + b_1 N)I - \tfrac12 \mathrm{mc}(q)I^2$ ($0 < \mathrm{mc}(\mathrm{high}) < \mathrm{mc}(\mathrm{low})$, $b_0 > 0, b_1 \ge 0$) — not a formalisation of Grafen (1990) or handicap theory in general. Its unique payoff-maximising investment is $(b_0 + b_1 N) / \mathrm{mc}(q)$ (`displayInvestment_maximizes`), which rises strictly with quality for every $N \ge 0$ (`displayInvestment_varies_with_quality`) and is differentiable at every $N = C$ with constant slope $b_1 / \mathrm{mc}(q)$ (`displayInvestment_hasDerivAt`, `displayInvestment_no_kink`).

The comparison theorems `saturation_vs_handicap_signature` and `saturation_vs_continuousHandicap_signature`, together with `SaturationSignaller.displayInvestment_threshold_linear` for the slopes $0$ and $1$, separate the models as follows:

| Signature axis | Bandwidth saturation (`SaturationSignaller`) | Classical handicap (`HandicapSpenceModel`) | Stipulated quadratic payoff (`ContinuousHandicap`, **ILLUSTRATION**) |
| --- | --- | --- | --- |
| Quality dependence at fixed $N$ | Independent of quality by definition (`rfl`): $I(\mathrm{low}, N) = I(\mathrm{high}, N)$ | Strictly rises with quality: $I(\mathrm{low}, N) < I(\mathrm{high}, N)$ | Strictly rises with quality for $N \ge 0$: $I(\mathrm{low}, N) < I(\mathrm{high}, N)$ |
| Response across $N = C$ | Threshold-linear kink: slope $0$ below $C$, slope $1$ above $C$ (`displayInvestment_threshold_linear`), non-differentiable at $N = C$ (`displayInvestment_kink`) | No prediction (classical static models do not predict smoothness in exogenous demand $N$) | Differentiable at $N = C$ with constant slope $b_1 / \mathrm{mc}(q)$ (`displayInvestment_hasDerivAt`, `displayInvestment_no_kink`) |

The two contradiction axes are kept separate in Lean: `quality_indep_disjoint_separating` proves that no schedule can satisfy both $I(\mathrm{low}, N) = I(\mathrm{high}, N)$ and $I(\mathrm{low}, N) < I(\mathrm{high}, N)$ at a fixed $N$, while `kink_disjoint_differentiable` proves (using only differentiability at $C$, without quality hypotheses) that no univariate schedule can be both non-differentiable and differentiable at $C$.

---

## 4. Potlatch and Conspicuous Consumption (`THESIS`)

Both historical and economic readings below are explicitly **THESIS** — interpretive applications of the saturation shape rather than formal theorems about specific societies or markets.

- **Potlatch (`THESIS`).** In Northwest Coast potlatch systems, ceremonial hosts distributed or destroyed large quantities of blankets, oil, canoes, and coppers. On a saturation reading, upstream social complexity — multi-lineage obligations, ecological surplus variation, and status relationships across many dimensions — outstrips the throughput capacity of ordinary reciprocal exchange and kinship channels. Once those bounded channels saturate at $C$, excess demand condenses into an open-ended ceremonial display channel. An observer applying proportional marginal-value inference sees massive destruction concentrated in one channel and labels it economically irrational, even though the allocation is consistent with uniform underlying marginal values across channels (`seems_irrational`).
- **Conspicuous consumption (`THESIS`).** In Veblen's (1899) account of conspicuous consumption, high-income households devote large fractions of expenditure to positional luxuries (rare art, couture, monumental estates, luxury watches). On a saturation reading, practical utilitarian channels (nutrition, basic shelter, functional transport, finite leisure hours) have hard satiation ceilings $c_i$ with finite sum $C$. When total purchasing power or status-projection demand $N$ grows far above $C$, the excess $N - C$ overflows into unbounded positional channels, pushing the positional share toward $1 - C/N \to 1$. Reading expenditure shares as proportional to intrinsic marginal utility then fabricates an arbitrarily extreme utility ratio for luxury goods over necessities.

---

## Where This Runs Counter to the Standard View

The standard signalling literature — Spence (1973), Zahavi (1975), and Grafen (1990) — **explains cost by honesty**: a display is expensive because differential marginal cost keeps low-quality senders from mimicking high-quality senders, so cost underwrites informational reliability. (As [`docs/COSTLY_SIGNALLING.md`](COSTLY_SIGNALLING.md) notes, Lachmann, Számadó & Bergstrom 2001 and Penn & Számadó 2020 sharpen this to off-path differential cost, while `Unification.Signalling.SelfOpaque` formalises sunk-cost commitment when a sender cannot read out its own future action.)

**Bandwidth saturation explains cost by overflow, not by honesty.** In the saturation mechanism, the costly display carries macroscopic load simply because the cheaper low-dimensional channels are full and total upstream demand $N$ exceeds their combined capacity $C$. No differential marginal cost across quality types is required, and no strategic honesty game needs to be solved for concentration to appear.

### What Each Explains That the Other Does Not

**What bandwidth saturation explains that the handicap principle does not:**

1. **Threshold-linear onset with a kink at $N = C$.** In the saturation model, extravagant display remains dormant ($0$) while low-dimensional channels absorb demand ($N \le C$), then switches on with unit slope above $C$ and a non-differentiable kink at $N = C$ (`displayInvestment_threshold_linear`, `displayInvestment_kink`). Classical handicap models focus on quality separation via differential cost and do not derive a bounded-channel capacity threshold in $N$ (nor do they predict smoothness in $N$).
2. **Costly concentration under equal marginal costs.** When all types face the same marginal cost of display, strict handicap separation is impossible (`Unification.Signalling.Classical.equalCost_no_strict_separating`), yet bandwidth saturation still forces macroscopic investment $\max(0, N - C)$ into the costly channel whenever $N > C$.
3. **Apparent irrationality under equal true values.** Saturation shows why a rational or value-neutral allocation across capacity-limited channels looks wildly disproportionate to an observer who infers marginal value from observed load (`seems_irrational`).
4. **Non-strategic physical condensation.** Conditional on the excited-state capacity bound (`IdealBoseGas3D.excited_cap_bound`) and particle conservation (`particle_conservation`), the same conservation inequality yields Bose–Einstein ground-state occupation below $T_c$, where there is no receiver, no hidden type, and no honesty problem.

**What the handicap principle explains that bandwidth saturation does not:**

1. **Receiver inference of hidden sender quality.** Differential marginal cost explains why receivers benefit from conditioning wages, mating choices, or alliances on the display and recover the sender's type (`SpenceGrafen.separating_of_differential`).
2. **Quality-graded investment at fixed demand.** When two senders face the same upstream demand $N$, differential marginal cost predicts higher investment by higher-quality senders (`HandicapSpenceModel.displayInvestment_varies_with_quality`, and for $N \ge 0$ in the stipulated quadratic illustration `ContinuousHandicap.displayInvestment_varies_with_quality`), whereas pure saturation makes display investment independent of quality at fixed $N$ by definition (`SaturationSignaller.displayInvestment_indep_quality`).
3. **Zero-expenditure separating equilibria.** Off-path mimicry costs can sustain honesty with zero on-path expenditure (`SpenceGrafen.unpaid_separating_equilibrium`), a regime where nothing is overflowing.
4. **Why a specific display channel is maintained strategically.** Saturation takes channel capacities and the existence of an unbounded costly channel as given; strategic signalling models explain how receiver payoffs select and stabilise which display dimension receives investment rather than being ignored.
