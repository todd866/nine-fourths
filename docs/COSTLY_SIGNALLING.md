# Costly Signalling

Author's thesis: high-dimensional intelligences do not know what they will do next, so costly signals are how they become predictable.

A high-dimensional agent does not carry its future action as an internal type it can simply look up and report. Cheap talk about that future action carries at most what the sender can already forecast, and this ceiling holds even when the sender's and receiver's interests align. A costly signal works by changing the future: a sunk, recorded cost alters the payoffs of the sender's later actions and shifts the distribution of what the sender does. Costly signals act as commitments—the mechanism by which an agent that cannot read out its own next act makes that act predictable to another individual.

Players throughout the formalization are individuals. A firm, commune, congregation, or species is never treated as an agent.

---

## 1. Classical Signalling Bridge (`Unification/Signalling/Classical.lean`)

[`Unification/Signalling/Classical.lean`](../lean/mathlib/Unification/Signalling/Classical.lean) formalizes the classical benchmark in which the sender is handed its type directly (`SenderType → Msg`, `Fin 3 → Fin 3`):

- **Separating vs. pooling equilibria** (Spence 1973, *Q. J. Econ.* **87**, 355–374, DOI `10.2307/1882010`; Zahavi 1975, *J. Theor. Biol.* **53**, 205–214, DOI `10.1016/0022-5193(75)90111-3`; Grafen 1990, *J. Theor. Biol.* **144**, 517–546, DOI `10.1016/S0022-5193(05)80088-8`):
  - `separating_of_differential`: when the wage gap lies strictly between the two types' costs of the ornate message, a separating equilibrium exists in which the receiver recovers the sender's type.
  - `equalCost_no_strict_separating`: when both types pay the same cost for each message, no strict separating equilibrium with correct on-path beliefs exists.
  - `equalCost_pooling_equilibrium`: weak pooling equilibrium in which both types send the quiet message and the receiver ignores it.
- **Unpaid on-path separation** (Lachmann, Számadó & Bergstrom 2001, *Proc. Natl. Acad. Sci. USA* **98**, 13189; Penn & Számadó 2020, *Biol. Rev.* **95**, 267–290, DOI `10.1111/brv.12563`):
  - `unpaid_separating_equilibrium` (witnessed by `witnessFree`): the separating cost can sit entirely off the equilibrium path. Both types pay zero on the path played; the low type's cost of mimicking keeps it quiet. Contrasted with `witnessPaid` where the high type pays on-path. Differential cost—not on-path expenditure—is the separating condition.
- **Cheap talk** (Crawford & Sobel 1982, *Econometrica* **50**, 1431, DOI `10.2307/1913390`):
  - `aligned_cheap_talk_fully_informative`: at zero bias, honest cheap talk by a type-informed sender is a fully revealing equilibrium.
  - `misaligned_no_fully_revealing`: at bias $1$ on `Fin 3`, no fully revealing protocol is incentive-compatible even though the sender knows its type.

---

## 2. Self-Opaque Senders (`Unification/Signalling/SelfOpaque.lean`)

[`Unification/Signalling/SelfOpaque.lean`](../lean/mathlib/Unification/Signalling/SelfOpaque.lean) replaces known types with a channel `SelfChannel A ι` from the sender's future action to its present observation. Full self-knowledge is `identityChannel`; a deterministic channel is a finite partition (`ofFunction`); a fully opaque sender has a kernel independent of the future action (`IsOpaque`, including `opaquePointChannel`).

1. **Data-processing ceiling on cheap talk (`cheapTalk_le_selfKnowledge`, `best_cheapTalk_eq_selfKnowledge`, `opaque_cheapTalk_uninformative`, `opaque_channel_cheapTalk`):**
   A cheap-talk message is a function of the sender's observation, so it induces a coarser partition of the future action. Its mutual information with the action cannot exceed that of the sender's observation; forwarding the observation achieves the bound when interests align. A fully opaque sender—deterministic or stochastic—leaves every cheap-talk message independent of the action. In `parity_short_of_the_action` and `parity_cheapTalk_le`, a uniform action on `Fin 4` observed only through its parity caps every cheap-talk message at $\log 2$ nats against an action entropy of $\log 4$.
2. **Sunk-cost commitments shift the future (`chosen`, `commitment_improves_prediction`, `cost_controls_improvement`, `commitment_needs_no_selfKnowledge`):**
   A sunk cost attached to breaking alters the sender's optimal choice when an unobserved later circumstance (calm or tempted, each with probability $1/2$) arrives. Below the temptation threshold, action entropy is $\log 2$; at or above it, keeping dominates and action entropy drops to $0$. The entropy drop depends only on the cost and temptation—not on the sender's self-knowledge channel—so it operates identically when the sender is fully opaque.
3. **Revelation vs. commitment separation (`revelation_needs_selfKnowledge`, `commitment_needs_no_selfKnowledge`):**
   An informative cheap-talk message requires a self-knowledge partition that distinguishes at least two actions; a sunk-cost commitment does not.

---

## 3. Commitments as Physical Records (`Unification/Signalling/Record.lean`)

[`Unification/Signalling/Record.lean`](../lean/mathlib/Unification/Signalling/Record.lean) connects action-narrowing commitments to the Landauer accounting in `Unification.Landauer` and `Unification.TimeFromReversibleWhole`:

- **`CommitmentRecord`** is the explicit named hypothesis identifying a commitment that narrows a uniform distribution over $n$ actions to a surviving set of size $n - m$ with a `ThermodynamicProcess` satisfying the Clausius inequality.
- **`commitment_record_nats` and `commitment_record_bits`:** ruling out $m$ of $n$ actions writes $\ln(n / (n - m))$ nats ($\ln(n / (n - m)) / \ln 2$ bits).
- **`commitment_record_at_least`:** via `TimeFromReversibleWhole.shannonEntropy_le_log_support`, any posterior supported on a surviving subset of size $n - m$ carries at least $\ln(n / (n - m))$ nats of information, since the uniform distribution maximizes remaining entropy.
- **`commitment_write_heat`, `precommitment_erasure_heat`, `survivor_erasure_heat`, `erasure_floor_gap`:** the Landauer write price is $k_B T \ln(n / (n - m))$, equal to the gap between erasing the uncommitted distribution and erasing the survivor distribution.
- **`binary_record_matches_commitment`:** ruling out one of two actions writes $\ln 2$ nats, matching the sunk-cost commitment drop with unit temptation.

Nothing in this module asserts that a social ritual or contract is literally a clean overwrite of a physical register; that physical identification is carried strictly by the explicit hypothesis `CommitmentRecord`.

---

## 4. Applied Regimes and What Stays CONJECTURE

The theorems separate two distinct mechanisms: **revelation** of a type the sender already knows, and **commitment** that constrains what the sender will later do. Determining which mechanism governs a given real-world practice—costly public rites, administrative outlays, institutional prose registers, social affiliation displays, or biological fate decisions—remains **CONJECTURE** and is empirically underdetermined unless separating tests are run.

| Domain | Signal sent by an individual | Formal core | Status |
|---|---|---|---|
| Price-insulation outlays | Spending to keep contested prices unpinned (`Games/Papers/PaddingHoldupInsurance.lean`) | `commitment_improves_prediction`; `equalCost_no_strict_separating` | L0 (empirical attribution open) |
| Formal institutional prose | Register whose production cost collapses under generative text tools | `equalCost_no_strict_separating`, `equalCost_pooling_equilibrium`, `unpaid_separating_equilibrium`, `separating_of_differential` | L0 (regime split open) |
| High-cost social affiliation | Public costly displays offered by one individual to peers | `separating_of_differential` | L0 |
| Public costly rites and taboos | Public sacrifice or observance constraining future conduct under temptation | `revelation_needs_selfKnowledge`, `commitment_needs_no_selfKnowledge`, `commitment_record_nats` | L0 in Lean; L1 field candidates below |
| Filtered deep-time traces | Coordinated capacities leaving sparse surviving records | `commitment_record_at_least` (lower bound on information written; origin date remains underdetermined) | L0 |
| Biological decisions | Cell fate or animal action under interior variation not captured by a boundary readout | `cheapTalk_le_selfKnowledge`, `parity_short_of_the_action`, `commitment_improves_prediction` | **CONJECTURE** (L0) |

---

## 5. Empirical Contact Candidates (L0 in Lean)

All three `Unification/Signalling/` modules are **L0** in Lean (no measured interval enters as a hypothesis). Published field studies provide **L1** candidates for future rational-interval anchoring:

- **Commune ritual requirements and longevity:** R. Sosis & E. R. Bressler (2003), *Cross-Cultural Research* **37**(2), 211–239, DOI `10.1177/1069397103037002003`; R. Sosis & C. Alcorta (2003), *Evol. Anthropol.* **12**, 264–274, DOI `10.1002/evan.10120`.
- **Public religious participation and reputation:** E. A. Power (2017), *Evolution and Human Behavior* **38**(1), 82–91, DOI `10.1016/j.evolhumbehav.2016.07.003`.
- **Ritual commitment and anonymous cooperation:** M. Soler (2012), *Evolution and Human Behavior* **33**(4), 346–356, DOI `10.1016/j.evolhumbehav.2011.11.004`.
- **Ornament receiver preference and offspring performance:** M. Petrie, T. Halliday & C. Sanders (1991), *Animal Behaviour* **41**(2), 323–331; M. Petrie (1994), *Nature* **371**, 598–599 (receiver benefit side; certifying an L2 handicap requires an explicit measured metabolic or predation cost interval).
