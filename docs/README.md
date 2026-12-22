# Documentation Index

Explanatory guides to the Lean 4 + Mathlib formalisation in `Whole/`, `Unification/`, and `Speculative/`. Every mathematical claim in these files cites the exact Lean theorem name(s) that verify it, and separates proved mathematics from named physical principles, external inputs, and open hypotheses (`P`, `H1`, `H2`).

Every route through the library ends at [`Unification.Spine.emergent_spacetime`](../lean/mathlib/Unification/Spine.lean), and earlier bundles are steps toward it.

> **Compact standalone companion:** For a fast, Mathlib-only entry point (`3,335` lines, `S0`–`S11`, `65` core + `18` domain audited Lean theorems, pure-`std` Rust evaluators, and an 8-page plain-English Field Guide PDF), see **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)**.

| Document | Scope | Primary Lean modules |
| --- | --- | --- |
| [`dimensional-unification`](https://github.com/todd866/dimensional-unification) | Standalone distilled physics unification spine (`S0`–`S11`), 6 granular science bridges (`domains/`), Rust evaluators, Field Guide PDF, and 4 publication tracks | External repo (`Mathlib v4.36.0` only) |
| [JACOBSON.md](JACOBSON.md) | Machine-checked formalization of the logical structure of the derivation of Einstein's field equation from local Rindler horizon thermodynamics (Jacobson 1995), coordinate curvature and focusing from the metric, the past-horizon sign check, verification commands, and extensions | `Unification/Jacobson.lean`, `Unification/Geometry.lean`, `Unification/Chain.lean` |
| [MAP.md](MAP.md) | Dependency diagram of the full library from `Whole/` through the clock theorem and each bridge to `Unification.Chain.unification` and `Unification.Quantum.quantum_from_nine_fourths`, plus a complete table of premises, hypotheses, and named principles against the theorems that use them | `Whole/*.lean`, `Unification/*.lean`, `Unification/Quantum/*.lean`, `Speculative/*.lean` |
| [SIGNIFICANCE.md](SIGNIFICANCE.md) | What each result proves, why it matters, what was not known or not machine-checked before, and a plain accounting of what the formalisation does not show | `Whole/*.lean`, `Unification/*.lean`, `Unification/Quantum/*.lean` |
| [USES.md](USES.md) | Concrete ways to use the library — separating-test assays with clocked/unclocked controls, coordinate GR in Lean, teaching finite-dimensional quantum mechanics from records, Landauer/bandwidth bounds, entanglement witnesses, and open research/formalisation problems | `Whole/SeparatingTest.lean`, `Unification/Geometry.lean`, `Unification/Jacobson.lean`, `Unification/Quantum.lean`, `Unification/Landauer.lean`, `Unification/Triads.lean`, `Unification/InfiniteWhole.lean` |
| [H2.md](H2.md) | Positive sustaining cost assumed in `Hinge.H2Coherent`, zero entropy-drop charge on reachable inputs (`coherence_no_erasure_on`), encoding assumptions at overflow, closed-loop steering and open-loop replay | `Unification/Hinge.lean`, `Unification/Coherence.lean`, `Unification/CodeOrigin.lean`, `Unification/Spine.lean` |
| [Prime clocks and the Riemann hypothesis](PRIME_CLOCKS.md) | Rational frequency dimension, finite returns, zero-wave amplitudes, and relative error in the weighted prime count | `Unification/PrimePhaseCycles.lean`, `PrimeBalance.lean`, `PrimeZeroModes.lean`, `PrimeRecordResolution.lean` |
| [Thermodynamics of clock records](CLOCK_THERMODYNAMICS.md) | Hidden cycle dissipation from signed turns and elapsed time, erasure with retained phase records, and a work test for two prime-gas preparations. Built with Lean 4.36.0. | `ClockTickDirection`, `ClockHiddenCurrent`, `ClockMixerReset`, `ClockPassivity` |
| [Scale and nested clocks](SCALE.md) | Cell counts at a given resolution, joint periods of ideal oscillators, and clock-invariant readouts | `Unification/Scale.lean` |
| [Clock-invariant patterns and ingression](PLATONIC.md) | Levin’s hypotheses as model statements about loop polynomials, thresholded writes and heat bounds | `Speculative/Platonic.lean` |
| [Regenerative memory](REGENERATION.md) | A lineage question for planarians, partial origin records and a lower bound on changed loop patterns under a fixed reader | `Speculative/Regeneration.lean` |
| [Local pattern recovery](LOCAL_RING.md) | Sharp error limits for two reversible detectors on the same 31-site ring | `Speculative/Regeneration/LocalRing.lean` and `PhaseReadout.lean` |
| [Reversible clock wave](WAVE_CLOCK.md) | When identical local rules can align phases, why winding obstructs agreement and how much hidden storage is necessary | `Speculative/Regeneration/WaveClock.lean` and `ClockCapacity.lean` |
| [Games and evolutionary stability](GAMES.md) | Finite normal-form games, von Neumann minimax, replicator dynamics, ESS, potential games, cyclic RPS regimes, shared Lyapunov bridge to `Unification`, and eight strategic models | `Games.lean`, `Games/*.lean`, `Games/Papers/*.lean` |
| [Costly signalling](COSTLY_SIGNALLING.md) | Classical separating/pooling and cheap-talk bridges, self-opaque senders, sunk-cost commitments, and Landauer write accounting | `Unification/Signalling/*.lean` |
| [Bandwidth saturation](SATURATION.md) | General channel-saturation lemma, kink geometry, proportional-observer inference error, ideal 3D Bose–Einstein condensation bridge, and saturation vs. handicap signalling signatures | `Unification/Saturation.lean` |
| [Atemporal causation and random roots](CAUSAL_TIME.md) | Acyclic causal partial orders, SCM root factorisation, linearly ordered measurement records, partial-order and Minkowskian relativity of simultaneity, information-refinement arrow on σ-algebras and block-diagonalising cuts, two-record counterexample, and Malament conformal bridge (named premise) | `Unification/CausalTime.lean` |
| [Biological anthropology](ANTHRO.md) | Multilevel Price equation, nested `Finpartition` chains, scaling-ratio sensitivity, error management theory, and recognition heuristics | `Unification/Anthro/*.lean` |
| [Camera vs. engine economics](ENGINE.md) | Public prediction fixed points, Aumann correlated equilibrium performativity, identification failure, exit-bounded extraction, enclosure, and seasonal switching | `Unification/Engine/*.lean` |
| [State formation](STATE_FORMATION.md) | Short-run and sustainable yield, continuous Hopf conditions, the discrete determinant crossing and scalar proxies for critical slowing down ([simulation report](STATE_FORMATION_SIM.md)) | `Unification/StateFormation/*.lean` |
| [Alignment games](ALIGNMENT_GAMES.md) | Faithful finite readout cardinality bounds, block rates, coordinate-projection Goodhart reversal, and explicit biological-reach conjectures | `Unification/Alignment/Readout.lean` |
| [Complexity as dimensionality](COMPLEXITY_DIMENSION.md) | Finite vs. infinite problem sources, fixed-vs.-growing dimension scaling, conjugate tracking with single readout registration, and overlap-gap shattering vs. convex walkability | `Unification/Complexity/*.lean` |
| [Moonshine and the nine-fourths question](MOONSHINE.md) | Graded dimension series, $j$-function coefficients, McKay identities, super-polynomial partition growth, and graded cascade counts | `Unification/Moonshine/*.lean` |
| [Rival ontologies scoreboard](RIVALS.md) | Nine rival ontological proposals (Hilbert-space fundamentalism, wave-function realism, Bohm's implicate order, spacetime from entanglement, causal sets, constructor theory, Wolfram/Tegmark, amplituhedron, and Kaluza–Klein / string compactification) compiled into a shared five-axis Lean interface and compared against Nine-Fourths | `Unification/Rivals/*.lean` |
| [The mind upstream of mathematics](UPSTREAM.md) | Plain-English guide to flattening resistance ("ghosts" and "like sees like"), Gödel–Kleene open-ended extenders, the subtraction-method residue audit ([RESIDUE.md](RESIDUE.md)), and the turbulence computing-vs-coupling cost asymmetry ([TURBULENCE_TURING_TEST.md](TURBULENCE_TURING_TEST.md)) | `Unification/Upstream/*.lean` |
| [High-dimensional games simulation](HIGHD_GAMES_SIM.md) | Galla–Farmer learning phase boundary, observer resolution ladder, single-coordinate RPS exploitability, and reversible internal wholes with silent metatime | `rust/highd-games/` |

## Illustrated guides

[Black holes](../guides/blackholes/README.md) · [Collapse](../guides/collapse/README.md) · [Entanglement](../guides/entanglement/README.md) · [Metatime](../guides/metatime/README.md) · [Orch OR](../guides/orchor/README.md) · [Record price](../guides/record-price/README.md)

## Verification convention

All theorems cited from `Whole/`, `Unification/`, and `Speculative/` are checked under the spine's pinned Lean toolchain (currently `v4.36.0`) with zero `sorry`, zero `admit`, zero `native_decide`, and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. The RH companions use the toolchains pinned in their respective packages. The full spine check runs from the Mathlib Lean project directory.

```bash
./verify.sh
```

Individual modules (each ending with `#print axioms` for its theorems) can be checked directly with, for example, `lake env lean Unification/Jacobson.lean` or `lake env lean Unification/Chain.lean`.
