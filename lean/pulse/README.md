# The pulse, in Lean

This project holds the Lean statements behind the pulse: the cycle of a whole that **multiplies** (relations compose
with relations and its matrix grows), **compresses** (shared indices are summed and histories collide in a small
record, so the collision classes form a code), and **resyncs** with its neighbourhood (with no central clock, only
closed loops survive local clock shifts). It runs on Lean 4.36.0 with Mathlib v4.36.0, separately from the older
`lean/mathlib` project.

- `Unification/DimensionalPulse.lean`: the pulse; collapse forces collisions; the code is the collision classes;
  pulses compose; aliasing, beats and the integer grain as instances.
- `Unification/PulseCycle.lean`: multiply and compress as one contraction (the shared-index sum is onto, and its
  kernel has dimension m·p·(n−1)); resync (closed-cycle sums are unchanged by local origin shifts, one averaging step
  does not widen the phase spread); composition; the shape is unchanged by relabelling or nonzero rescaling.
- `Unification/PrimePulse.lean`: the integers as a pulse. The lift is the prime-exponent vector, the record is
  log n; the record is injective (no collisions), distinct records are separated by an amount set by their height,
  any finite readout collides, and the Boltzmann sum of the records is the Riemann zeta function for β > 1.
- `Unification/PulseInstances.lean`: aliasing, the Gram-determinant grain, clock entropy and CHSH sharing as pulses.
- `Unification/PredictivePulse.lean` (added after submission): finite-window predictive closure, repeated-weight
  observable groups and their exact recurrence, the sharp worst-case observation horizon on actual path tensors,
  a finite-precision separation obstruction, and the irrational-oscillator boundary. Both default import roots
  include it. The six-module contribution and proposed manuscript addition are described in
  [`writeups/pulse-finite-memory`](../../writeups/pulse-finite-memory/README.md); it introduces no H1 premise.
- The remaining modules are the checked results these use and that the BioSystems paper cites: collisions and
  dimension, data processing, pinching and dephasing, Adler locking and phase slips, recurrence depth, CHSH monogamy
  and Tsirelson's bound, no-copying, the cost of clock resolution, the integer grain, prime clocks and the primon gas,
  graph consensus.

Check it yourself:

```
lake exe cache get
lake build
```

`Audit.lean` prints the axioms of every cited declaration. The audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`, or none. The physical hypothesis that a whole computes at exponent nine fourths
is not proved here; see the top-level README.
