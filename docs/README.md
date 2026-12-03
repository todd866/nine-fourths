# Documentation Index

Explanatory guides to the Lean 4 + Mathlib formalisation in `Whole/`, `Unification/`, and `Speculative/`. Every mathematical claim in these files cites the exact Lean theorem name(s) that verify it, and separates proved mathematics from named physical principles, external inputs, and open hypotheses (`P`, `H1`, `H2`).

| Document | Scope | Primary Lean modules |
| --- | --- | --- |
| [JACOBSON.md](JACOBSON.md) | Machine-checked formalization of the logical structure of the derivation of Einstein's field equation from local Rindler horizon thermodynamics (Jacobson 1995), coordinate curvature and focusing from the metric, the past-horizon sign check, verification commands, and extensions | `Unification/Jacobson.lean`, `Unification/Geometry.lean`, `Unification/Chain.lean` |
| [MAP.md](MAP.md) | Dependency diagram of the full library from `Whole/` through the clock theorem and each bridge to `Unification.Chain.unification` and `Unification.Quantum.quantum_from_nine_fourths`, plus a complete table of premises, hypotheses, and named principles against the theorems that use them | `Whole/*.lean`, `Unification/*.lean`, `Unification/Quantum/*.lean`, `Speculative/*.lean` |
| [SIGNIFICANCE.md](SIGNIFICANCE.md) | What each result proves, why it matters, what was not known or not machine-checked before, and a plain accounting of what the formalisation does not show | `Whole/*.lean`, `Unification/*.lean`, `Unification/Quantum/*.lean` |
| [USES.md](USES.md) | Concrete ways to use the library — separating-test assays with clocked/unclocked controls, coordinate GR in Lean, teaching finite-dimensional quantum mechanics from records, Landauer/bandwidth bounds, entanglement witnesses, and open research/formalisation problems | `Whole/SeparatingTest.lean`, `Unification/Geometry.lean`, `Unification/Jacobson.lean`, `Unification/Quantum.lean`, `Unification/Landauer.lean`, `Unification/Triads.lean`, `Unification/InfiniteWhole.lean` |
| [H2.md](H2.md) | Restatement of Hypothesis H2 (`Hinge.H2Coherent`): expensive sustained coherence (`coherence_no_erasure`), code compression at overflow `⌊log_k|B|⌋ + 1`, closed-loop steering vs open-loop replay, proved theorems, and empirical scope (helium replay control) | `Unification/Hinge.lean`, `Unification/Coherence.lean`, `Unification/CodeOrigin.lean`, `Unification/Spine.lean` |
| [Scale and nested clocks](SCALE.md) | Cell counts at a given resolution, joint periods of ideal oscillators, and clock-invariant readouts | `Unification/Scale.lean` |
| [Clock-invariant patterns and ingression](PLATONIC.md) | Levin’s hypotheses as model statements about loop polynomials, thresholded writes and heat bounds | `Speculative/Platonic.lean` |

## Illustrated guides

[Black holes](../guides/blackholes/README.md) · [Collapse](../guides/collapse/README.md) · [Entanglement](../guides/entanglement/README.md) · [Metatime](../guides/metatime/README.md) · [Orch OR](../guides/orchor/README.md)

## Verification convention

All theorems cited from `Whole/`, `Unification/`, and `Speculative/` are checked under Lean `v4.34.1` with zero `sorry`, zero `admit`, zero `native_decide`, and no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. From the Mathlib Lean project directory:

```bash
./verify.sh
```

Individual modules (each ending with `#print axioms` for its theorems) can be checked directly with, for example, `lake env lean Unification/Jacobson.lean` or `lake env lean Unification/Chain.lean`.
