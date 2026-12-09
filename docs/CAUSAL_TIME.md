# Atemporal Causation and Random Roots Grounding Time

[`lean/mathlib/Unification/CausalTime.lean`](../lean/mathlib/Unification/CausalTime.lean) formalises an atemporal, order-theoretic and structural account of how temporal ordering emerges along measurement records from acyclic causal dependence and exogenous variation at causal roots, without presupposing a global background clock.

## The Premise (`THESIS`)

The formalisation is motivated by two ontological premises:

> "if something is injecting new information via stochasticity into a system, if time emerges from measurement, then whatever it is that introduces the randomness is upstream of the thing being measured. That is time. Which is to say that it shouldn't be that hard to kind of logically, not prove, but strongly suggest that math and randomness are upstream causally of time."

> "The whole point that we're arguing ontologically is that causation is not a temporal relation."

Within the `nine-fourths` programme, measurement is formalised as a block-diagonalising cut ([`Unification/MeasurementAsErasure.lean`](../lean/mathlib/Unification/MeasurementAsErasure.lean)), and the relational bulk is taken to lie upstream of spacetime and its registered clocks ([`Unification/Simultaneity.lean`](../lean/mathlib/Unification/Simultaneity.lean), [`Unification/Clocks.lean`](../lean/mathlib/Unification/Clocks.lean), [`Unification/Metatime.lean`](../lean/mathlib/Unification/Metatime.lean), [`Unification/BitFromIt/TimeRoot.lean`](../lean/mathlib/Unification/BitFromIt/TimeRoot.lean)).

> **Formal limit (honesty boundary):** These results show that the atemporal account is consistent and sufficient to induce linear record time, partial-order relativity of simultaneity, and an information-refinement arrow. **They cannot rule out a rival ontology in which time is fundamental.**

---

## Quick Verification

```sh
cd lean/mathlib
nice -n 10 lake build Unification.CausalTime
lake env lean Unification/CausalTime.lean
```

Every theorem in `Unification.CausalTime` compiles under Lean 4.36.0 / Mathlib v4.36.0 with zero `sorry`, zero `admit`, zero `native_decide`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Status and Label Table

Status labels follow the repository fidelity standard:

- **PROVED** — unconditional Lean theorem in `Unification.CausalTime` whose statement matches the claim.
- **DEFINITION** — construction, embedding, or definitional unpacking (`rfl`, `Iff.rfl`) rather than a derived theorem.
- **NAMED PREMISE** — external published theorem entered as an explicit structure interface, never proved here and never posited as a global axiom.
- **THESIS** — ontological or physical reading outside formal type theory.

| # | Claim | Lean Declaration | Status | Scope / Notes |
| --- | --- | --- | --- | --- |
| 1 | In a finite acyclic causal graph `(V, edge)`, transitive ancestry `Ancestor := Relation.TransGen edge` is a strict partial order; `CausalLe` is antisymmetric and forms a `PartialOrder V`; `Ancestor` is well-founded | `CausalGraph.isStrictOrder_ancestor`, `CausalGraph.causalLe_antisymm`, `CausalGraph.ancestor_iff_causalLe_and_ne`, `CausalGraph.ancestor_iff_causalLe_not_causalLe`, `CausalGraph.ancestor_wellFounded` | **PROVED** | Uses Mathlib `Relation.TransGen`, `Relation.ReflTransGen`, and `Finite.wellFounded_of_trans_of_irrefl`. No temporal coordinate appears in `CausalGraph`. |
| 1b | Every finite acyclic causal graph induces a locally finite `CausalSet V` | `CausalGraph.causalPartialOrder`, `CausalGraph.toCausalSet` | **DEFINITION** | Links directly to `Unification.Rivals.CausalSetTheory.CausalSet` (local finiteness via `Set.toFinite`). |
| 2 | Exogenous (root) nodes (`IsRoot`) are precisely the minimal elements of the causal strict partial order; every node lies downstream of at least one root; every nonempty graph has a root | `CausalGraph.isRoot_iff_minimal`, `CausalGraph.exists_root_causalLe`, `CausalGraph.nonempty_root` | **PROVED** | Nothing in the graph is causally upstream of a root. |
| 2b | Structural Causal Model (SCM) root factorisation: deterministic structural equations on endogenous nodes plus exogenous root values uniquely determine every downstream node; each node depends only on roots in its causal past; any exogenous root process `U` determines the full solution `X = M.eval ∘ U` | `StructuralCausalModel.eval_isSolution`, `StructuralCausalModel.solution_unique`, `StructuralCausalModel.scm_root_factorisation`, `StructuralCausalModel.eval_depends_only_on_ancestral_roots`, `StructuralCausalModel.scm_exogenous_process_factorisation` | **PROVED** | Constructed by well-founded recursion on `G.Ancestor`. Mathematics (structural equations) plus random roots determine everything downstream. |
| 3 | `CausalRecord.chained` assumes distinct observation nodes are causally comparable. Packaging that field as a `LinearOrder`, and the two `Iff.rfl` unpackings, are definitions | `CausalRecord.linearOrder`, `CausalRecord.orderEmbedding`, `CausalRecord.lt_iff_ancestor` | **DEFINITION** | `le_total` is `chained`. `orderEmbedding.map_rel_iff'` and `lt_iff_ancestor` are `Iff.rfl`. `ofCausalPath` is **DEFINITION**. |
| 3b | The ancestor-respecting linear order on a record is unique, and along a causal path the index order is `Ancestor` | `CausalRecord.linearOrder_lt_unique`, `causalPath_order_iff` | **PROVED** | These two are the order claim. `causalPath_strictMono` is the path step used by `causalPath_order_iff`. |
| 3c | A finite linear order has a unique order-isomorphism onto `Fin k` | `CausalRecord.exists_unique_fin_enumeration` | **PROVED** | Corollary of the induced linear order. The statement is `∃! _e, True` and does not mention `Ancestor`. |
| 4 | Partial-order relativity of simultaneity: (a) no two causally consistent linear time extensions (nor any two `CausalRecord`s) can reverse causally related events; (b) any two causally unrelated events in any finite acyclic graph admit linear time extensions ordering them oppositely; (c) a three-event witness has one causal edge beside an incomparable pair | `causally_related_never_reversed`, `records_agree_on_shared_events`, `unrelated_events_orderable_oppositely`, `two_event_unrelated_witness` | **PROVED** | General existence uses Mathlib `extend_partialOrder` (Szpilrajn 1930). `two_event_unrelated_witness` is `causalEdgeBesideUnrelated`: edge `0 → 1` on `Fin 3`, with `0` and `2` ordered oppositely and both extensions keeping `0 < 1`. |
| 4b | Finite 1+1 Minkowski configurations form a `CausalGraph` under `minkowskiCausalLt`; every subluminal Lorentz boost preserves that precedence; a rest-frame simultaneous, spatially separated pair is causally unrelated and flips time order | `boost_preserves_minkowskiCausalLt`, `minkowski_spacelike_flips` | **PROVED** | cf. Einstein 1905, via `Simultaneity.boost` and `Simultaneity.simultaneous_order_flips`. `minkowski_boost_respects_ancestor` is the time-coordinate projection. `minkowskiFiniteCausalGraph` is **DEFINITION**. |
| 4c | No boost-invariant global central clock exists | `Simultaneity.no_central_clock` | **PROVED** | Unconditional import from `Unification.Simultaneity`. It does not depend on a choice of spacelike pair. |
| 5 | Information-refinement arrow: any refining σ-algebra sequence (`ℱ n ≤ ℱ (n + 1)`) is monotone; cumulative observations form a monotone filtration; strictly refining steps are irreversible | `refiningSequence_monotone`, `strictlyRefiningSequence_strictMono`, `strictlyRefining_irreversible`, `cumulativeSigma_monotone` | **PROVED** | Arrow arises from information inclusion (`MeasurableSpace` lattice order). |
| 5b | Block-diagonalising cut refinement (`Unification.MeasurementAsErasure`): `blockSigma blk₁ ≤ blockSigma blk₂` holds iff `blk₂` refines `blk₁`; refining cuts absorb coarser pinches; purity is antitone while Rényi-2 and von Neumann entropies are monotone along refinement | `blockSigma_le_iff_blockRefines`, `pinch_comp_of_blockRefines`, `pinchDensity_entropy_mono_of_blockRefines` | **PROVED** | Directly reuses `MeasurementAsErasure.pinch`, `pinchDensity`, `purity_pinch_le`, `renyi2Entropy_pinch_ge`, and `vonNeumann_pinch_ge`. |
| 5c | A single refining record makes inclusion total. An order-embedding of inclusion into `ℕ` likewise makes inclusion total. Without either, two records on `Bool × Bool` are incomparable | `single_record_gives_linear_order`, `clock_synced_gives_linear_order`, `two_record_incomparable_sigma`, `two_record_no_linear_refinement`, `two_cut_incomparable` | **PROVED** | `HasOrderReflectingClock` is the order-embedding `a.1 ≤ b.1 ↔ τ a ≤ τ b`. `clock_synced_gives_linear_order` unpacks that embedding into totality. |
| 6 | In past- and future-distinguishing spacetimes, a bijection that preserves continuous timelike curves in both directions is a homeomorphism | `MalamentTimelikeTopologyPremise` | **NAMED PREMISE** | Malament 1977, DOI `10.1063/1.523436` (*The class of continuous timelike curves determines the topology of spacetime*). Interface only, **not** proved here. Not a conformal-isometry claim. |
| 7 | Atemporal causation and random roots are ontologically upstream of spacetime and physical time | — | **THESIS** | Consistent with and supported by Results 1–5; cannot rule out fundamental-time rivals. |

---

## 1. Results 1–5 in Plain Language

### 1.1 Causal order without time (`CausalGraph`)
A directed acyclic graph `(V, edge)` specifies direct causal dependence without mentioning clocks, coordinates, or real parameters. Its transitive closure `Ancestor := Relation.TransGen edge` is strictly irreflexive and transitive (`isStrictOrder_ancestor`), and its reflexive-transitive closure `CausalLe` is antisymmetric (`causalLe_antisymm`), producing a `PartialOrder V` (`causalPartialOrder`) and a locally finite causal set (`toCausalSet`, matching `Unification.Rivals.CausalSetTheory.CausalSet`). Because `V` is finite, `Ancestor` is well-founded (`ancestor_wellFounded`), supporting recursion from upstream roots to downstream events.

### 1.2 Random roots and structural factorisation (`StructuralCausalModel`)
A node is exogenous (`IsRoot v`) when no edge enters it. `isRoot_iff_minimal` proves this is equivalent to having no strict causal ancestor anywhere in the graph: nothing in the causal graph is upstream of a root. Every node in a finite acyclic graph lies downstream of at least one root (`exists_root_causalLe`).

Given deterministic structural equations `eq` for all non-root nodes, `scm_root_factorisation` proves there exists a unique reduced-form map `Φ` (realised by `StructuralCausalModel.eval`) taking any assignment `ω` of root values to the unique solution `x = Φ ω` of all structural equations. Furthermore, `eval_depends_only_on_ancestral_roots` proves causal-past locality: a node `v`'s value depends only on the exogenous variation at roots `r` with `CausalLe r v`. For any exogenous sample space `Ω` driving the roots via `U : Ω → Root → Val`, every global solution `X` factors uniquely as `X = M.eval ∘ U` (`scm_exogenous_process_factorisation`). In this structural sense, the mathematics (structural equations) together with the random roots determine everything downstream.

### 1.3 Records inherit linear order from causation (`CausalRecord`)
A `CausalRecord G` is a set of observation nodes any two distinct elements of which are causally comparable (`chained`). No integer index enters that definition, and comparability is an assumption of the record, not a theorem. `CausalRecord.linearOrder` packages `(G.CausalLe, G.Ancestor)` as a `LinearOrder` (**DEFINITION**). `CausalRecord.linearOrder_lt_unique` proves that this is the only linear order on the record that respects `Ancestor`, and `causalPath_order_iff` proves that along a causal path the index order is `Ancestor`. `CausalRecord.exists_unique_fin_enumeration` is a corollary of that finite linear order: there is a unique order-isomorphism onto `Fin k`. Its statement does not mention `Ancestor`.

### 1.4 Relativity of simultaneity from partial orders and `Unification.Simultaneity`
When the causal graph is only partially ordered, a global linear time must be chosen as a `LinearTimeExtension` respecting `G.Ancestor`. Two halves hold:

- **Impossibility for causally related events (`causally_related_never_reversed`, `records_agree_on_shared_events`):** no two linear time extensions and no two causally consistent records can reverse `G.Ancestor u v`.
- **Existence for causally unrelated events (`unrelated_events_orderable_oppositely`, `two_event_unrelated_witness`):** whenever `u` and `v` are causally incomparable, there exist causally consistent linear time extensions ordering `u < v` and `v < u`. The concrete witness `causalEdgeBesideUnrelated` has a causal edge `0 → 1` on `Fin 3` beside the incomparable pair `0`, `2`; both extensions keep `0 < 1`.

In 1+1 Minkowski space the Lorentz boost is Einstein's 1905 transformation (Zur Elektrodynamik bewegter Körper, *Annalen der Physik* 322, 891–921), reused from `Unification.Simultaneity`. Future light-cone precedence `minkowskiCausalLt` turns any finite event set into a `CausalGraph` (`minkowskiFiniteCausalGraph`, **DEFINITION**). Every subluminal boost preserves `minkowskiCausalLt` (`boost_preserves_minkowskiCausalLt`, cf. Einstein 1905). `minkowski_boost_respects_ancestor` is only the time-coordinate projection of that fact. Rest-frame simultaneous, spatially separated events are causally unrelated and reverse time order across opposite boosts (`minkowski_spacelike_flips`, via `Simultaneity.simultaneous_order_flips`). No boost-invariant global central clock exists (`Simultaneity.no_central_clock`), an unconditional import that does not depend on the pair.

### 1.5 Arrow from refinement and block-diagonalising cuts
Along any measurement sequence whose σ-algebras only refine (`ℱ n ≤ ℱ (n + 1)`), `refiningSequence_monotone` and `cumulativeSigma_monotone` yield a monotone chain ordered by information inclusion, and strict refinement is irreversible (`strictlyRefining_irreversible`).

Connecting directly to `nine-fourths`'s existing formalisation of measurement as block-diagonalisation ([`Unification/MeasurementAsErasure.lean`](../lean/mathlib/Unification/MeasurementAsErasure.lean)), `blockSigma_le_iff_blockRefines` proves that σ-algebra inclusion `blockSigma blk₁ ≤ blockSigma blk₂` is equivalent to block-partition refinement `BlockRefines blk₁ blk₂`. Along any refining pair of cuts, the finer pinch absorbs the coarser pinch (`pinch_comp_of_blockRefines`), purity is non-increasing, and both Rényi-2 and von Neumann entropies are non-decreasing (`pinchDensity_entropy_mono_of_blockRefines`).

Information inclusion alone yields a partial order. Totality on a family `S` needs an extra hypothesis: either every state lies on one refining record (`IsSingleRecordFamily`, sufficient in `single_record_gives_linear_order`), or inclusion order-embeds into `ℕ` (`HasOrderReflectingClock`: `a.1 ≤ b.1 ↔ τ a ≤ τ b`). `clock_synced_gives_linear_order` unpacks that embedding into totality. Without either hypothesis, two independent refining records on `Bool × Bool` measuring `Prod.fst` and `Prod.snd` each refine strictly from `⊥`, yet yield incomparable σ-algebras and incomparable block-diagonalising cuts (`two_record_incomparable_sigma`, `two_record_no_linear_refinement`, `two_cut_incomparable`).

---

## 2. Connections to Existing `nine-fourths` Modules

- [`Unification/Simultaneity.lean`](../lean/mathlib/Unification/Simultaneity.lean): imported directly for Lorentz boosts, order reversal of spacelike events (`simultaneous_order_flips`), and `no_central_clock` (`IsEmpty GlobalCentralClock`).
- [`Unification/Rivals/CausalSetTheory.lean`](../lean/mathlib/Unification/Rivals/CausalSetTheory.lean): imported directly so every `CausalGraph` constructs a locally finite `CausalSet` (`CausalGraph.toCausalSet`).
- [`Unification/MeasurementAsErasure.lean`](../lean/mathlib/Unification/MeasurementAsErasure.lean): imported directly for block-diagonalising cuts (`pinch`, `pinchDensity`), purity, Rényi-2 entropy, and von Neumann entropy monotonicity under cut refinement.
- [`Unification/Clocks.lean`](../lean/mathlib/Unification/Clocks.lean) & [`Unification/BitFromIt/TimeRoot.lean`](../lean/mathlib/Unification/BitFromIt/TimeRoot.lean): prove the gauge-theoretic counterpart — without a supplied central clock, off-diagonal pair entries are not shift-invariant and only closed loop products survive.
- [`Unification/Metatime.lean`](../lean/mathlib/Unification/Metatime.lean): separates upstream change between ticks (`SilentChange`) and non-surjective injective wholes (`InjectiveWhole.HasIntrinsicForwardArrow`) from registered clock counts (`RegisteredClock`).
- [`Unification/StationaryWholeClock.lean`](../lean/mathlib/Unification/StationaryWholeClock.lean): formalises Page–Wootters relational conditioning on a cyclic clock `ZMod c` and shows that reading the clock is a block-diagonalising registration cut.
- [`Unification/ThermalTime.lean`](../lean/mathlib/Unification/ThermalTime.lean): formalises the arithmetic of Connes–Rovelli thermal time and the Tolman–Ehrenfest rate law.

---

## 3. Situating the Premise in the Literature

1. **Structural Causal Models (Pearl 2009):** Pearl's SCM framework represents causal structure by a directed acyclic graph plus structural equations driven by exogenous root variables. Here those inputs are *exogenous variation* or *random roots*: generative inputs at roots. Section 2 formalises the reduced-form factorisation theorem: structural equations plus exogenous roots uniquely determine every endogenous variable.
2. **Causal Set Theory (Bombelli, Lee, Meyer & Sorkin 1987; Malament 1977):** Causal set theory treats a locally finite partial order as fundamental ("Order + Number = Geometry"). Malament (1977) proves that, in past- and future-distinguishing spacetimes, the class of continuous timelike curves determines the topology (`MalamentTimelikeTopologyPremise`, **NAMED PREMISE**). That paper does not state that causal bijections are conformal isometries. Here, finite acyclic causal graphs induce causal sets (`CausalGraph.toCausalSet`), while the structural-equation layer and random roots sit upstream of the order.
3. **Thermal Time (Connes & Rovelli 1994; Rovelli & Smerlak 2011):** In the thermal time hypothesis, a generally covariant theory has no preferred external time; instead, a statistical state induces a modular automorphism flow (formalised arithmetically in `Unification/ThermalTime.lean`). Both accounts treat time as state- or record-derived rather than fundamental, though thermal time derives a continuous 1-parameter flow from a faithful state on an operator algebra, whereas `CausalTime.lean` derives discrete/partial order from acyclic dependence and information refinement.
4. **Page–Wootters Relational Time (Page & Wootters 1983):** A stationary total state (`H Ψ = 0`) encodes evolution relationally through correlations between a clock subsystem and the rest (formalised for finite cyclic clocks in `Unification/StationaryWholeClock.lean`). Like the causal-record analysis here, time appears along correlations/records rather than as an external parameter; unlike a purely unitary stationary state, the SCM root account explicitly isolates exogenous variation at causal roots and shows how refining block-diagonalising cuts generate an irreversible arrow.
5. **Indeterminism and Finite-Information Reals (Gisin 2020, 2021):** Gisin argues against completed infinite-precision real numbers in favour of finite-information reals generated sequentially through objective indeterminism, treating indeterminism and the passage of time as **co-constitutive** (time passes as new random bits come into being). The premise explored here shifts the priority: exogenous variation at causal roots and mathematical structure are placed **causally upstream** of time, with temporal ordering emerging along measurement records downstream of the roots.
6. **Algorithmic Randomness as Timeless Incompressibility (Martin-Löf 1966; Chaitin 1975):** Defining randomness via Martin-Löf tests or prefix-free Kolmogorov–Chaitin incompressibility requires **no clock and no temporal process** — a sequence is algorithmically random by a timeless mathematical property. This supports the consistency of treating exogenous variation at causal roots as an atemporal primitive upstream of record time.

---

## 4. What These Results Do Not Show

These theorems show that an atemporal causal order, exogenous variation at minimal roots, and refining block-diagonalising cuts are **mathematically consistent and sufficient** to derive:

- strict causal order without time,
- unique downstream determination from equations plus random roots,
- linearly ordered measurement records inheriting causal order,
- partial-order and Minkowskian relativity of simultaneity, together with the imported absence of a central clock, and
- an information-refinement arrow (with linear time requiring a single-record or clock hypothesis).

**They cannot rule out a rival ontology in which time is fundamental.** A fundamental-time ontology can equally embed a causal DAG inside a pre-existing time coordinate (via any `LinearTimeExtension`), and formal type theory cannot adjudicate between the two metaphysical readings.

---

## References (Crossref-Verified DOIs)

- **Bombelli, L., Lee, J., Meyer, D., & Sorkin, R. D. (1987).** Space-time as a causal set. *Physical Review Letters*, 59(5), 521–524. DOI: [`10.1103/PhysRevLett.59.521`](https://doi.org/10.1103/PhysRevLett.59.521)
- **Chaitin, G. J. (1975).** A Theory of Program Size Formally Identical to Information Theory. *Journal of the ACM*, 22(3), 329–340. DOI: [`10.1145/321892.321894`](https://doi.org/10.1145/321892.321894)
- **Connes, A., & Rovelli, C. (1994).** Von Neumann algebra automorphisms and time-thermodynamics relation in generally covariant quantum theories. *Classical and Quantum Gravity*, 11(12), 2899–2917. DOI: [`10.1088/0264-9381/11/12/007`](https://doi.org/10.1088/0264-9381/11/12/007)
- **Einstein, A. (1905).** Zur Elektrodynamik bewegter Körper. *Annalen der Physik*, 322(10), 891–921. DOI: [`10.1002/andp.19053221004`](https://doi.org/10.1002/andp.19053221004)
- **Gisin, N. (2020).** Mathematical languages shape our understanding of time in physics. *Nature Physics*, 16, 114–116. DOI: [`10.1038/s41567-019-0748-5`](https://doi.org/10.1038/s41567-019-0748-5)
- **Gisin, N. (2021; online 2019).** Indeterminism in Physics, Classical Chaos and Bohmian Mechanics: Are Real Numbers Really Real? *Erkenntnis*, 86, 1469–1481. DOI: [`10.1007/s10670-019-00165-8`](https://doi.org/10.1007/s10670-019-00165-8)
- **Malament, D. B. (1977).** The class of continuous timelike curves determines the topology of spacetime. *Journal of Mathematical Physics*, 18(7), 1399–1404. DOI: [`10.1063/1.523436`](https://doi.org/10.1063/1.523436)
- **Martin-Löf, P. (1966).** The definition of random sequences. *Information and Control*, 9(6), 602–619. DOI: [`10.1016/S0019-9958(66)80018-9`](https://doi.org/10.1016/S0019-9958(66)80018-9)
- **Page, D. N., & Wootters, W. K. (1983).** Evolution without evolution: Dynamics described by stationary observables. *Physical Review D*, 27(12), 2885–2892. DOI: [`10.1103/PhysRevD.27.2885`](https://doi.org/10.1103/PhysRevD.27.2885)
- **Pearl, J. (2009).** *Causality: Models, Reasoning, and Inference* (2nd ed.). Cambridge University Press. DOI: [`10.1017/CBO9780511803161`](https://doi.org/10.1017/CBO9780511803161)
- **Rovelli, C., & Smerlak, M. (2011).** Thermal time and Tolman–Ehrenfest effect: 'temperature as the speed of time'. *Classical and Quantum Gravity*, 28(7), 075007. DOI: [`10.1088/0264-9381/28/7/075007`](https://doi.org/10.1088/0264-9381/28/7/075007)
- **Szpilrajn, E. (1930).** Sur l'extension de l'ordre partiel. *Fundamenta Mathematicae*, 16, 386–389. DOI: [`10.4064/fm-16-1-386-389`](https://doi.org/10.4064/fm-16-1-386-389)
