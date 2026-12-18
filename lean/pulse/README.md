# The pulse, in Lean

This project holds the Lean statements behind the pulse: the cycle of a whole that **multiplies** (relations compose
with relations and its matrix grows), **compresses** (shared indices are summed and histories collide in a small
record, so the collision classes form a code), and **resyncs** with its neighbourhood (with no central clock, only
closed loops survive local clock shifts). It runs on Lean 4.36.0 with Mathlib v4.36.0, separately from the older
`lean/mathlib` project.

- `Unification/DimensionalPulse.lean`: the pulse; collapse forces collisions; the code is the collision classes;
  pulses compose; aliasing, beats and the integer grain as instances.
- `Unification/PulseCycle.lean`: multiply and compress as one contraction (for a nonempty shared index the sum is onto, and its
  kernel has dimension m·p·(n−1)); resync (closed-cycle sums are unchanged by local origin shifts, one averaging
  step does not widen the phase spread, `consensusStep_spread_le`); composition; the shape is unchanged by
  relabelling or nonzero rescaling.
- [PredictiveLift](Unification/PredictiveLift.lean) asks when a finite record can evolve
  autonomously and predict every reading. This is possible exactly when there are
  finitely many distinct complete future reading sequences, including tick zero.
  For the reversible shift $z \mapsto z+1$ on the integers, a light flashes at zero.
  Predicting ticks $0$ through $k$ requires exactly $k+2$ record values. There is
  one for each possible flash time and one for no flash. The encoder can use the
  hidden initial state. The current light alone does not determine the delay.
  This extension uses no physical hypothesis and adds no premise to the paper.
- `Unification/PrimePulse.lean`: the integers as a pulse. The lift is the prime-exponent vector, the record is
  log n; the record is injective (no collisions), distinct records are separated by an amount set by their height,
  any finite readout collides, and the Boltzmann sum of the records is the Riemann zeta function for β > 1.
- `Unification/PulseInstances.lean`: aliasing, the Gram-determinant grain, clock entropy and CHSH sharing as pulses.
- The remaining modules are the checked results these use and that the BioSystems paper cites: collisions and
  dimension, data processing, pinching and dephasing, Adler locking and phase slips, recurrence depth, CHSH monogamy
  and Tsirelson's bound, no-copying, the cost of clock resolution, the integer grain, prime clocks and the primon gas.

## Added after submission

The submission is frozen. The declarations below were added afterwards and no cited statement was changed.

| Declaration | What it says |
| --- | --- |
| `Unification.Turbulence.k41_scale_of_dissipation` | **Conditional on the dissipation estimate.** Given a velocity scale `U`, an integral scale `L` and a viscosity `ν`, all positive: if the energy dissipation rate is `ε = U³ / L`, and `η` is the Kolmogorov length `(ν³ / ε)^(1/4)`, then `L / η = (U L / ν)^(3/4)`. The side law of Kolmogorov 1941 follows from the dissipation estimate instead of being assumed. |
| `Unification.Turbulence.KolmogorovScaling.ofDissipation` | Builds a `KolmogorovScaling` from `(U, L, ν)` and the dissipation estimate. Its side-law field is the theorem above, so the side law is a consequence of `ε = U³ / L`. Its record-cell count is `(U L / ν)^(9/4)` (`ofDissipation_recordCells`). |
| `Unification.PrimeGasControl.factor_zero_weight` | At every zero of the control factor, the weight `16⁻ˢ` is `-1/2` or `-1/8`. This holds for all zeros, not only the two exhibited points. |
| `Unification.PrimeGasControl.factor_zero_re` | Every zero of the control factor lies on one of the two vertical lines `Re s = 1/4` or `Re s = 3/4`. Taking the modulus of the weight fixes the real part. |
| `Unification.TimeRecordMobius.coefficient_sum_abs_lower` | For any integer sequence whose coefficient at `16^k` is the reciprocal-control coefficient, one of the two neighbouring partial sums (through `16^k` and through `16^k − 1`) has magnitude at least `8^k / 2`. The bound is on the magnitude. |

The heat bound for a turbulent record is conditional: it assumes each record cell dissipates the Landauer floor and
that the record holds at least the Kolmogorov cell count.

Check it yourself:

```
lake exe cache get
lake build
```

`Audit.lean` prints the axioms of every cited declaration. The audited declarations use only `propext`,
`Classical.choice` and `Quot.sound`, or none. The physical hypothesis that a whole computes at exponent nine fourths
is not proved here; see the top-level README.
