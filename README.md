# Nine fourths

[![Verify](https://github.com/todd866/nine-fourths/actions/workflows/verify.yml/badge.svg)](https://github.com/todd866/nine-fourths/actions/workflows/verify.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/pulse/lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**How can a population of oscillators produce a single event that a cell could remember?**

This repository holds the machine-checked Lean 4 mathematics behind *Pulses of dimensional expansion and collapse: intelligence, time and the record of a high-dimensional universe* (Ian Todd, submitted to *BioSystems*, 5 December 2026, BIOSYS-D-26-02095).

- **The version under review:** [submitted manuscript (PDF)](docs/papers/pulse-submitted/pulse-submitted.pdf), with the code exactly as submitted at the tag [`biosystems-submitted-2026-12-05`](https://github.com/todd866/nine-fourths/tree/biosystems-submitted-2026-12-05).
- **Where the work is now:** the [R1 working draft](https://todd866.github.io/nine-fourths/papers/pulse-r1/) ([PDF](docs/papers/pulse-r1/pulse-r1.pdf), [folder](docs/papers/pulse-r1)). New passages are marked, and each new statement is labelled theorem, hypothesis or reading.

## What is here

| Folder | What it holds |
|---|---|
| [`lean/pulse`](lean/pulse/README.md) | The paper's Lean project. It stands alone on Mathlib |
| [`lean/core`](lean/core/EXPLAINED.md) | The clock theorem the paper cites (`ClockTheorem`), with Lean's standard library only |
| [`lean/rh-bridge`](lean/rh-bridge/README.md) | The grain squeeze in the Riemann hypothesis proof, built against that proof |
| [`docs/papers`](docs/papers/README.md) | The submitted paper and the revision in progress |
| [`checks`](checks/verify_weil_control.py) | The interval-arithmetic check of the 27-state control |

## Paper and proof, section by section

Every statement the paper labels **Theorem** is a declaration in [`lean/pulse`](lean/pulse/README.md), a
self-contained Lean 4.36.0 / Mathlib v4.36.0 project; the paper's appendix names each one. Statements labelled
**Reading** interpret a checked result, and statements labelled **Hypothesis**, above all that a whole does its
arithmetic at exponent nine fourths, are proposals about physical and biological systems, not checked results.
Lean checks that each conclusion follows from its stated premises; whether a tissue meets those premises is a
biological question.

| Paper section | Lean modules |
|---|---|
| The pulse; the three beats | `DimensionalPulse`, `PulseCycle`, `PulseInstances` |
| Information: collision and code, records of records, dephasing, shared correlations, the grain | `CollisionDimension`, `AliasingCode`, `DataProcessingCount`, `Pinching`, `DephasingRecord`, `MonogamyCHSH`, `TsirelsonBound`, `RecordCopy`, `GrainEntropy` |
| Time: clocks, locking, slips | `TwoOscillatorLock`, `PhaseSlipPeriod`, `RecurrenceDepth`, `ClockEntropyCost`, `GraphConsensus` |
| The primes and the Riemann hypothesis | `PrimePulse`, `PrimeClockGap`, `PrimonGas`, `PrimeGasControl`, `TimeRecordMobius` |
| The grain squeeze in the Riemann hypothesis proof | [`lean/rh-bridge`](lean/rh-bridge/README.md): `rh_cap_is_hadamard`, `rh_floor_is_grain`, `rh_star_is_squeeze` (builds against the proof itself) |
| Laws and minds as two sectors of one pulse; the forced prime rate; no re-entry; structure before the clock; a pulse that expands and collapses forces a log clock; oscillators give order, recording gives direction; time is metatime registered at a cut; Page-Wootters as the reversible special case (added after submission) | `FixedSector`, `PulseSectors`, `PrimeRateForced`, `NoReentry`, `StructureBeforeClock`, `NestedPulseClock`, `OscillatorArrow`, `MetatimeArrow`, `PageWootters`, `Ingression` in [`lean/pulse`](lean/pulse/README.md) |
| Prediction and observability of the pulse's records, in the low-dimensional corner (added after submission) | `PulseDynamics` (a collapsed record has its own update exactly when its collision classes are preserved by the dynamics; otherwise grouping states by their full future history is the coarsest repair), `PathProductGeometry` (actual path products have rank-one slices; their records are exactly the matrices of rank at most the inner width, so once the hidden width reaches the record width every matrix is reachable), `PathProductDynamics` (two exact records fix every hidden slice only when the hidden width is at most the record width and the rates are known and distinct); notes in [`writeups/pulse-dynamics-geometry`](https://github.com/todd866/nine-fourths/blob/full-library-2026-12-23/writeups/pulse-dynamics-geometry/README.md) |

The tag for the submitted version holds every declaration the manuscript's appendix cites, and continuous integration passed on it. Work added since is marked "added after submission", and the submitted paper does not rely on it.

The Riemann hypothesis itself is not proved here. It has two machine-checked proofs by others, and `lean/rh-bridge` builds against one of them, [lsernau/grh-lean](https://github.com/lsernau/grh-lean).

## Check it yourself

You need [elan](https://github.com/leanprover/elan), and Python 3 with `mpmath` for the last line.

```sh
(cd lean/pulse && ./verify.sh)     # builds, scans for sorry and axioms, audits every cited declaration
ELAN_TOOLCHAIN="$(cat lean/pulse/lean-toolchain)" bash lean/core/verify.sh
python3 checks/verify_weil_control.py
```

Lean checks that each conclusion follows from its stated premises, using only its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Whether a tissue meets those premises is a biological question.

## Where the rest went

Until December 2026 this repository also held a much larger library: fluids and Navier–Stokes, prime clocks, thermodynamics, relativity, matrix multiplication, cell biology and games. All of it is kept at the tag [`full-library-2026-12-23`](https://github.com/todd866/nine-fourths/tree/full-library-2026-12-23), and every earlier tag and commit still works. The physics has its own short repository, [Dimensional Unification](https://github.com/todd866/dimensional-unification), and [42](https://github.com/todd866/42) builds on a pinned version of the library.

## Licence

Code and proofs: [Apache 2.0](LICENSE). Text: CC BY 4.0. See [CITATION.cff](CITATION.cff) for citation metadata.
