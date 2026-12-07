# Alignment Games — Readout Bounds, Coordinate Projections, and Dimensional Asymmetry

**Scope:** Alignment framed as games between dimensionally asymmetric agents, together with what [`lean/mathlib/Unification/Alignment/Readout.lean`](../lean/mathlib/Unification/Alignment/Readout.lean) proves and what remains explicit **CONJECTURE**.

Agents in these games are individuals. An AI system is a mechanism (a readout, an update map, a deployed policy); an organization is the set of individuals who run that mechanism.

---

## 1. Premises (CONJECTURE)

Author's statement of the thesis:

> No mechanism running on clocked linear algebra will ever match a biological system for complexity, and it should not be possible to build an interpretable mechanism that is not self-maintaining at the molecular level and approach biological complexity.

Two explicit premises—both recorded as **CONJECTURE** (not derived below, and not taken as hypotheses by any cardinality theorem in `Readout.lean`):

1. **CONJECTURE.** A mechanism whose update is clocked linear algebra on a faithful finite readout does not reach the complexity a biological system maintains of itself.
2. **CONJECTURE.** An interpretable mechanism that is not self-maintaining at the molecular level does not approach biological complexity.

In this framing:
- **Interpretability** is the existence of a faithful low-dimensional readout: in the finite form formalized in `Readout.lean`, behaviour is determined by a map into $k$ distinguishable states, and the next readout is a function of the current one.
- **Complexity** is what a system maintains of itself. In embodied biological dynamics, a controller state that lumps histories which still differ under intervention omits part of the mechanism (I. Todd, *Minds and Machines* **36**(3), 2026, DOI `10.1007/s11023-026-09801-z`). Variation inside a maintained state is part of that maintenance.
- **Clocked linear algebra** is a mechanism whose step is a matrix update on a registered finite-width state.

---

## 2. Four Game-Theoretic Strands Under the Premises

### (a) Signalling and self-knowledge

Under the premises, an interpretable mechanism can read its own register and report it via cheap talk (Crawford & Sobel 1982, DOI `10.2307/1913390`). A person lacks a faithful finite readout of what they maintain, so cheap talk carries at most a coarse cut; what the person can do is commit via a costly physical record that binds later actions (Spence 1973, DOI `10.2307/1882010`; see [COSTLY_SIGNALLING.md](COSTLY_SIGNALLING.md) and `Unification/Signalling/SelfOpaque.lean`). Identifying the informed sender with a readout-bounded mechanism and the self-opaque sender with a living individual is **CONJECTURE**.

### (b) The observer trichotomy

A low-dimensional observation map applied to a high-dimensional agent falls into three distinct statistical regimes depending on the map:
1. **Pure (concentrated):** a tame function of many independent coordinates concentrates near a point (Talagrand 1995, *Publ. Math. IHÉS* **81**, 73–205, DOI `10.1007/bf02699376`).
2. **Gaussian:** typical low-dimensional linear projections are approximately Gaussian under stated hypotheses (Diaconis & Freedman 1984, *Ann. Stat.* **12**(3), 793–815, DOI `10.1214/aos/1176346703`).
3. **Mixed:** pure actions contingent on an unread signal induce a correlated mixture over actions (Aumann 1974, DOI `10.1016/0304-4068(74)90037-8`).

In the alignment reading (**CONJECTURE**), the Gaussian regime is where a low-dimensional model is confidently wrong: it fits a spread-out law that is a property of the projection map rather than the maintained state, and plays against its own projection.

### (c) Engine, not camera

A mechanism trained on a single game holds that game in its readout and plays it, whereas individuals can switch between rule sets across contexts (see [ENGINE.md](ENGINE.md) and `Unification/Engine/Performativity.lean`, `GameChoice.lean`). Deployed at scale by the individuals who operate it, a readout-bounded mechanism acts as an engine (MacKenzie 2006, DOI `10.7551/mitpress/9780262134606.001.0001`), pushing other individuals into the game the readout can score (**CONJECTURE**).

### (d) Legible-layer tightening and Goodhart reversal

Tightening a low-dimensional legible layer raises the kept proxy in the short run while drawing down the unmeasured reservoir that sustains the target (see [STATE_FORMATION.md](STATE_FORMATION.md) and `Unification/StateFormation/`). `Readout.lean` proves the finite coordinate-projection form of this reversal (`projection_goodhart`, `feasible_maximiser_misses_target`, `monotone_proxy_blocks_goodhart`). Applying that boom–bust dynamic to alignment objectives used over people is **CONJECTURE**.

---

## 3. What `Unification/Alignment/Readout.lean` Proves

All theorems compile under Lean `v4.36.0` / Mathlib with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Declarations | Status |
| --- | --- | --- |
| Autonomous faithful readout into $k$ states: distinguishable futures over any horizon $\le k$, sharp at the identity readout on `Fin k` | `FaithfulReadout.readout_iterate`, `behaviour_of_readout`, `faithful_futures`, `behaviours_card_le`, `futures_card_le`, `bound_sharp` | **Proved** |
| $k$-cell observation blocks of length $n$: at most $k^n$; full alphabet exponential rate $(1/n)\log(k^n) = \log k$; any factor map distinguishes at most $k^n$ blocks with log-count $\le n \log k$ | `alphabet_card`, `block_count_le`, `alphabet_rate`, `factor_blocks_le` | **Proved** |
| Coordinate-projection Goodhart: if the dropped coordinate falls by strictly more than the kept coordinate rises, proxy rises while target falls; on a three-point feasible set the proxy maximiser strictly misses the target optimum; a nondecreasing target of the proxy admits no such step | `projection_goodhart`, `feasible_maximiser_misses_target`, `monotone_proxy_blocks_goodhart` | **Proved** |
| Biological reach premises 1 and 2 | `biologicalReach` (`ClaimStatus.conjecture`), `biologicalReach_is_conjecture` | **CONJECTURE** |

The cardinality lemmas state what a faithful finite readout implies for the number of distinguishable behaviours; they do not prove whether any living individual has or lacks such a readout.

---

## 4. Relation to the Alignment Literature

- **Principal–agent and incomplete contracting:** B. Holmstrom (1979), *Bell J. Econ.* **10**(1), 74, DOI `10.2307/3003320`; L. Hurwicz (1977), in *Studies in Resource Allocation Processes*, Cambridge Univ. Press, 3–38, DOI `10.1017/cbo9780511752940.002`; R. B. Myerson (1981), *Math. Oper. Res.* **6**(1), 58–73, DOI `10.1287/moor.6.1.58`; D. Hadfield-Menell & G. K. Hadfield (2019), *AIES 2019*, 417–422, DOI `10.1145/3306618.3314250` (arXiv:`1804.04268`).
- **Off-switch and cooperative inverse reinforcement learning:** D. Hadfield-Menell, A. Dragan, P. Abbeel & S. Russell (2017), *IJCAI 2017*, 220–227, DOI `10.24963/ijcai.2017/32` (arXiv:`1611.08219`); same authors (2016), *Cooperative Inverse Reinforcement Learning*, arXiv:`1606.03137`.
- **Goodhart's Law:** C. A. E. Goodhart (1984), DOI `10.1007/978-1-349-17295-5_4`; D. Manheim & S. Garrabrant (2018), *Categorizing Variants of Goodhart's Law*, arXiv:`1803.04585`.
- **Mechanistic interpretability:** C. Olah et al. (2020), *Distill* **5**(3), DOI `10.23915/distill.00024.001`; N. Elhage et al. (2022), *Toy Models of Superposition*, arXiv:`2209.10652`.
- **Related published work:** I. Todd (2025), *BioSystems* **258**, 105608, DOI `10.1016/j.biosystems.2025.105608`; I. Todd (2026), *BioSystems* **260**, 105704, DOI `10.1016/j.biosystems.2026.105704`; I. Todd (2026), *Minds and Machines* **36**(3), DOI `10.1007/s11023-026-09801-z`.

Where the dimensional-asymmetry angle differs: standard principal–agent, off-switch, and CIRL frameworks assume the human party knows a reward function that the mechanism is uncertain about, and mechanistic interpretability studies a network whose behaviour is already given by a forward pass. Under the conjectures above, the target is the high-dimensional self-maintaining state of a living individual, which does not live inside the mechanism's readout space: the legible side reveals its register, while the high-dimensional side commits via physical records.
