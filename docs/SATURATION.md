# Bandwidth Saturation: Condensation, Inference Error, and Costly Display

When high-dimensional upstream structure must pass through a finite set of low-dimensional channels, bounded channels fill to capacity and any excess load is forced into whichever channel remains unbounded. The concentrated channel then looks as though it carries an irrational share of energy or value, even when every channel has equal intrinsic worth. What is happening is bandwidth saturation, not a disproportionate valuation of the condensed channel.

[`lean/mathlib/Unification/Saturation.lean`](../lean/mathlib/Unification/Saturation.lean) formalises this mechanism as a domain-neutral conservation lemma, proves the resulting inference error for a proportional-allocation observer, and develops two readings: ideal 3D Bose–Einstein condensation (as a faithful bridge from a named statistical-mechanics premise) and costly signalling contrasted against `Unification.Signalling.Classical` (Spence 1973; Zahavi 1975; Grafen 1990).

## Quick Verification

```sh
cd lean/mathlib
lake build Unification.Saturation Unification
lake env lean Unification/Saturation.lean
```

Every theorem in `Unification.Saturation` compiles under Lean 4.36.0 / Mathlib v4.36.0 with zero `sorry`, zero `admit`, zero `native_decide`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Status and Label Table

Status codes separate machine-checked theorems from named physical premises and interpretive theses:

- **PROVED** — unconditional Lean theorem in `Unification.Saturation` (or proved directly from an explicit named premise listed in the Scope column).
- **NAMED PREMISE** — external physical bound entered as an explicit structure field, never as a global Lean postulate.
- **THESIS** — empirical, anthropological, or economic interpretation outside formal type theory.

| # | Claim | Lean Declaration | Status | Scope / Premises / Notes |
| --- | --- | --- | --- | --- |
| 1 | Overflow lower bound $x_k \ge N - C$ and $x_k \ge \max(0, N - C)$ | `ChannelLoad.overflow_ge_sub_totalCap`, `ChannelLoad.overflow_ge_forcedLoad` | **PROVED** | General conservation over `Fin (m + 1)` non-negative channel loads with `m` capacity-bounded channels. |
| 2 | Strict positivity ($x_k > 0$) and share bound ($x_k / N \ge 1 - C/N$) for $N > C$, with $x_k(N)/N \to 1$ as $N \to \infty$ | `ChannelLoad.overflow_pos_of_gt_totalCap`, `ChannelLoad.overflow_share_ge`, `tendsto_shareLowerBound_one`, `tendsto_overflow_share_one` | **PROVED** | Squeeze theorem using `1 - C/N ≤ x_k(N)/N ≤ 1` at fixed total capacity $C$. |
| 3 | Exact attainment $x_k = N - C \iff$ all bounded channels are full, and $\max(0, N - C)$ is always attainable | `ChannelLoad.overflow_eq_sub_totalCap_iff`, `exists_attaining_forcedLoad` | **PROVED** | Sharpness of the minimum forced load for any non-negative capacity vector and $N \ge 0$. |
| 4 | Kink geometry: $\max(0, N - C)$ is $0$ with derivative $0$ for $N < C$, linear with slope $1$ for $N > C$, and non-differentiable at $N = C$ | `forcedLoad_eq_zero_of_le`, `forcedLoad_eq_sub_of_ge`, `forcedLoad_slope_above`, `forcedLoad_hasDerivAt_lt`, `forcedLoad_hasDerivAt_gt`, `forcedLoad_not_differentiableAt` | **PROVED** | Left slope $0$ and right slope $1$ meet at $N = C$. |
| 5 | Proportional-allocation observer infers $v_k / v_i \ge (N - C) / c_i$, unbounded as $N \to \infty$ | `ProportionalObserver`, `inferred_value_ratio_ge`, `tendsto_inferred_ratio_bound_atTop` | **PROVED** | Holds for every proportional observer (`load j = scale * inferredValue j`, `scale > 0`) whenever bounded channel `i` has positive load. |
| 6 | "Seems irrational" theorem: equal true marginal values are consistent with every saturation-forced load, yet every proportional observer infers an arbitrarily large ratio $v_k / v_i > B$ | `EqualTrueValues`, `ValueConsistent`, `equalTrueValues_consistent_with_any_load`, `seems_irrational` | **PROVED** | Under uniform positive true value $v_0$, total value $v_0 N$ is identical across all feasible allocations of total load $N$. |
| 7 | Ideal 3D Bose gas excited-state capacity bound $N_{\mathrm{ex}} \le N (T / T_c)^{3/2}$ for $0 \le T < T_c$ | `IdealBoseGas3D` (`excited_cap_bound`, `particle_conservation`) | **NAMED PREMISE** | Packages the 3D Bose integral bound as an explicit structure field; statistical-mechanics derivation is not formalised here. |
| 8 | Ground-state condensation $N_0 \ge N(1 - (T/T_c)^{3/2})$, $N_0 > 0$, $N_0 / N \ge 1 - (T/T_c)^{3/2} \to 1$ as $T \to 0^+$, attained iff $N_{\mathrm{ex}} = N_c(T)$ | `IdealBoseGas3D.toChannelLoad`, `bose_ground_occupancy_ge`, `bose_condensate_pos`, `bose_condensate_fraction_ge`, `bose_condensate_eq_iff_excited_saturated`, `tendsto_bose_fraction_bound_one` | **PROVED** | Faithful **BRIDGE** derived directly from `ChannelLoad 1` (Section 1) conditional on `IdealBoseGas3D`. |
| 9 | Saturation signaller display investment is threshold-linear ($0$ below $C$, slope $1$ above $C$) with a kink at $N = C$ and no quality dependence at fixed $N$ | `SaturationSignaller.displayInvestment_is_exact_floor`, `displayInvestment_threshold_linear`, `displayInvestment_kink`, `displayInvestment_indep_quality` | **PROVED** | Proved in the `SaturationSignaller` channel model. |
| 10 | Distinguishing signature: saturation is quality-independent at fixed $N$ and kinked at $N = C$; Spence–Grafen and continuous differential-cost handicaps vary strictly with quality at fixed $N$ and are differentiable at $N = C$ | `HandicapSpenceModel`, `ContinuousHandicap`, `saturation_vs_handicap_signature`, `saturation_vs_continuousHandicap_signature`, `saturation_handicap_disjoint` | **PROVED** | Proved in the stated models, importing `Unification.Signalling.Classical` (`SpenceGrafen`, `DifferentialCost`, `separating_of_differential`, `witnessPaid`). |
| 11 | Real-world costly displays as upstream bandwidth saturation rather than handicaps | — | **THESIS** | Empirical/interpretive reading of biological and social signalling; not settled by type theory. |
| 12 | Potlatch (ceremonial wealth destruction and feasting) as bandwidth saturation | — | **THESIS** | Anthropological interpretation; see [Potlatch and Conspicuous Consumption](#potlatch-and-conspicuous-consumption-thesis). |
| 13 | Conspicuous consumption (Veblen 1899) as bandwidth saturation | — | **THESIS** | Economic interpretation; see [Potlatch and Conspicuous Consumption](#potlatch-and-conspicuous-consumption-thesis). |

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

## 2. Bose–Einstein Condensation Reading (`BRIDGE`)

In an ideal 3D Bose gas of $N$ particles below the critical temperature $T_c$, the excited-state manifold cannot hold more than the critical number
$$N_c(T) = N \left(\frac{T}{T_c}\right)^{3/2}.$$
`IdealBoseGas3D` enters this bound explicitly as a **NAMED PREMISE** (`excited_cap_bound`) together with particle conservation $N_{\mathrm{ex}} + N_0 = N$ (`particle_conservation`), without attempting to formalise the 3D Bose–Einstein integral.

`IdealBoseGas3D.toChannelLoad` maps the gas directly into `ChannelLoad 1` (the excited manifold as the single capacity-limited channel with cap $N_c(T)$, and the ground state as the unbounded overflow channel $N_0$). Section 1 then immediately yields (**PROVED**):

- $N_0 \ge N \bigl(1 - (T/T_c)^{3/2}\bigr)$ (`bose_ground_occupancy_ge`),
- $N_0 > 0$ for every $0 \le T < T_c$ (`bose_condensate_pos`),
- condensate fraction $N_0 / N \ge 1 - (T/T_c)^{3/2}$ (`bose_condensate_fraction_ge`), with lower bound tending to $1$ as $T \to 0^+$ (`tendsto_bose_fraction_bound_one`),
- exact equality $N_0 = N(1 - (T/T_c)^{3/2}) \iff N_{\mathrm{ex}} = N_c(T)$ (`bose_condensate_eq_iff_excited_saturated`).

This bridge is structurally faithful because Bose–Einstein condensation literally is capacity saturation of the excited states with an unbounded ground-state channel: no attractive interaction or elevated intrinsic preference for the ground state is needed once $N > N_c(T)$.

---

## 3. Costly-Signalling Reading (`THESIS`) and Distinguishing Signature (`PROVED`)

**The saturation reading (`THESIS`).** Suppose a signaller has upstream communicative demand $N$ — for instance, conveying high-dimensional standing, social ties, or physiological condition — that must pass through $m$ bounded low-dimensional channels (total capacity $C$) plus one unbounded costly display channel (`SaturationSignaller`). Minimising display cost routes as much load as possible through the bounded channels and forces the overflow $\max(0, N - C)$ into the costly display (`displayInvestment_is_exact_floor`).

**Contrast with the handicap model (`PROVED` in the stated models).** `Unification.Saturation` imports [`Unification.Signalling.Classical`](../lean/mathlib/Unification/Signalling/Classical.lean) (Spence 1973; Zahavi 1975; Grafen 1990) and compares `SaturationSignaller` against two handicap models:

1. `HandicapSpenceModel`: wraps a `SpenceGrafen` game satisfying `DifferentialCost` (instantiated concretely by `witnessPaid`), where `separating_of_differential` guarantees a strict separating equilibrium in which `.low` sends `.quiet` ($0$) and `.high` sends `.ornate` ($> 0$).
2. `ContinuousHandicap`: quadratic differential marginal cost ($0 < \mathrm{mc}(\mathrm{high}) < \mathrm{mc}(\mathrm{low})$) with smooth demand-dependent marginal benefit $b_0 + b_1 N$ ($b_0 > 0, b_1 \ge 0$), whose unique payoff-maximising investment is $(b_0 + b_1 N) / \mathrm{mc}(q)$ (`displayInvestment_maximizes`).

Theorems `saturation_vs_handicap_signature`, `saturation_vs_continuousHandicap_signature`, and `saturation_handicap_disjoint` prove a two-axis separation:

| Signature axis | Bandwidth saturation (`SaturationSignaller`) | Handicap (`HandicapSpenceModel`, `ContinuousHandicap`) |
| --- | --- | --- |
| Quality dependence at fixed $N$ | Independent of quality: $I(\mathrm{low}, N) = I(\mathrm{high}, N)$ | Strictly rises with quality: $I(\mathrm{low}, N) < I(\mathrm{high}, N)$ |
| Response across $N = C$ | Threshold-linear kink: slope $0$ below $C$, slope $1$ above $C$, non-differentiable at $N = C$ | Smooth / differentiable at $N = C$ (no kink) |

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

1. **Threshold-linear onset with a kink at $N = C$.** Extravagant display remains dormant ($0$) while low-dimensional channels absorb demand ($N \le C$), then switches on abruptly with unit slope above $C$ (`displayInvestment_threshold_linear`, `displayInvestment_kink`).
2. **Costly concentration under equal marginal costs.** When all types face the same marginal cost of display, strict handicap separation is impossible (`Unification.Signalling.Classical.equalCost_no_strict_separating`), yet bandwidth saturation still forces macroscopic investment $\max(0, N - C)$ into the costly channel whenever $N > C$.
3. **Apparent irrationality under equal true values.** Saturation shows why a rational or value-neutral allocation across capacity-limited channels looks wildly disproportionate to an observer who infers marginal value from observed load (`seems_irrational`).
4. **Non-strategic physical condensation.** The exact same conservation mechanism accounts for Bose–Einstein ground-state occupation below $T_c$, where there is no receiver, no hidden type, and no honesty problem.

**What the handicap principle explains that bandwidth saturation does not:**

1. **Receiver inference of hidden sender quality.** Differential marginal cost explains why receivers benefit from conditioning wages, mating choices, or alliances on the display and recover the sender's type (`SpenceGrafen.separating_of_differential`).
2. **Quality-graded investment at fixed demand.** When two senders face the same upstream demand $N$ — including below any saturation threshold — differential marginal cost predicts higher investment by higher-quality senders (`displayInvestment_varies_with_quality`), whereas pure saturation predicts identical investment at fixed $N$.
3. **Zero-expenditure separating equilibria.** Off-path mimicry costs can sustain honesty with zero on-path expenditure (`SpenceGrafen.unpaid_separating_equilibrium`), a regime where nothing is overflowing.
4. **Why a specific display channel is maintained strategically.** Saturation takes channel capacities and the existence of an unbounded costly channel as given; strategic signalling models explain how receiver payoffs select and stabilise which display dimension receives investment rather than being ignored.
