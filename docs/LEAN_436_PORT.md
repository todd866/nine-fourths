# Lean 4.36 port

The library now pins Lean `v4.36.0`, Mathlib `v4.36.0` at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and Physlib at
`1b49d81f276190985bdbfa272af364e2db43965d`. Physlib's own manifest
pins the same Mathlib commit. Lake exposes Physlib's libraries, including
`QuantumInfo`, through the project dependency.

The port reused the Lean 4.36 worktree cache and wrote newly built
artifacts to a worktree-local Lake cache. The manifest was refreshed
against the copied dependency repositories. The pre-port counts come from
the theorem and lemma inventory at `a61e585`, using the same source
parser as the verifier.

| Tier | Before | After |
| --- | ---: | ---: |
| Whole | 299 | 299 |
| Unification | 3,770 | 3,818 |
| Speculative | 32 | 32 |

## Build status

These results describe the original port. See the [main catch-up](#main-catch-up)
for the merged library.

`lake build Whole Unification Speculative Audit` passed under
`heavy-slot`. All 152 project modules built, including 25 under
`Whole`, 122 under `Unification`, four under `Speculative`, and
`Audit`. There are zero blocked modules.

The regenerated proof graph covers all 152 modules and 5,333
declarations. The reference linter checked 690 qualified references and found
zero missing declarations and zero forbidden axiom dependencies.

`verify.sh` exited 0. Its final four lines were

```text
Build completed successfully (18849 jobs).
axiom audit: 299/299 unique Whole theorems use only propext, Classical.choice, Quot.sound
unification audit: 3818 unique theorems use only propext, Classical.choice, Quot.sound
speculative audit: 32 unique theorems use only propext, Classical.choice, Quot.sound
```

## Theorem statements

The port preserves the pre-port theorem statements. The `Effect`
abbreviation is now marked noncomputable so Lean 4.36 can elaborate its
matrix order instance. Its type and body are the same.

The proof fixes use the new Mathlib signatures for ceiling logarithms,
interval inclusion, endomorphism composition, and finite-dimensional
closedness and completeness. The vorticity-equation proof uses congruence
for subtraction explicitly to avoid elaborating the full nested sum.
Three derivative proofs use higher per-declaration heartbeat limits.

## Physlib bridges

The lemmas below are in `Unification.Physlib.Upstream`. Names in the
table are relative to the port namespace.

| Area | Bridge lemmas |
| --- | --- |
| Lorentz geometry | `minkowskiMatrix_eq_upstream`, `dual_eq_upstream`, `LorentzGroup_eq_upstream`, `γ_eq_upstream`, `boostMatrix_eq_upstream`, `boostMatrix_mem_upstream`, `minkowskiProduct_eq_upstream`, `Causality.properTime_eq_upstream` |
| Hermitian matrices and probabilities | `HermitianMat_eq_upstream`, `trace_eq_upstream`, `Prob_eq_upstream`, `ProbDistribution_eq_upstream`, `H₁_eq_upstream`, `Hₛ_eq_upstream` |
| Mixed states and entropy | `MState.upstream_tr`, `MState.upstream_nonneg`, `MState.toUpstream_mat`, `MState.exp_val_complex_eq_upstream`, `MState.spectrum_eq_upstream`, `MState.traceLeft_eq_upstream`, `MState.traceRight_eq_upstream`, `Sᵥₙ_eq_upstream`, `qConditionalEnt_eq_upstream`, `qMutualInfo_eq_upstream` |
| Channels | `MatrixMap.tracePreserving_iff_upstream`, `MatrixMap.completelyPositive_iff_upstream`, `CPTPMap.toUpstream_map`, `CPTPMap.apply_eq_upstream`, `CPTPMap.ofUnitary_eq_upstream`, `CPTPMap.isUnitary_upstream`, `choiMatrix_eq_upstream` |
| Partial quantum operators | `QuantumOperators.isSymmetric_iff_upstream`, `QuantumOperators.isEigenvector_iff_upstream`, `QuantumOperators.expectedValue_eq_upstream`, `QuantumOperators.centered_eq_upstream`, `QuantumOperators.variance_eq_upstream`, `QuantumOperators.covariance_eq_upstream`, `QuantumOperators.centeredCommutatorExpectation_eq_upstream`, `QuantumOperators.rawCommutatorExpectation_eq_upstream` |
| Thermodynamics | `Temperature.toReal_eq_upstream`, `Temperature.β_eq_upstream`, `Temperature.ofβ_eq_upstream` |
| Orbital mechanics | `VisViva.speedCircular_eq_upstream`, `VisViva.periodTwoBody_eq_upstream`, `VisViva.reflexRadius_eq_upstream`, `VisViva.reflexSpeed_eq_upstream`, `VisViva.specificOrbitalEnergy_eq_upstream`, `VisViva.speedEscape_eq_upstream` |

The mixed-state and channel conversions construct the respective
upstream structures. The Choi bridge swaps the input and output
indices on both axes. The Minkowski product and proper time bridges use
the coordinate formula for the upstream Lorentz vector.

## Main catch-up

Ian Todd approved switching main to Lean 4.36 on 4 December 2026. The
port incorporates main at `29c31dd` with the Lean, Mathlib and Physlib
pins above and reuses the built Lake cache from `lean436c`.

The merge adds these 15 modules under `Unification`:

- `BathLeak`, `NotFiniteRecord`, and `Polya`
- `ConvexIntegration.EulerReynolds` and `ConvexIntegration.GeometricLemma`
- `EntanglementEquilibrium`, `MeasuredSpacetime`, and `Unruh`
- `HelicityGalerkin`, `S3Kappa`, and `TernaryS3`
- `MetatimeBlowup` and `MetatimeClock`
- `PseudoRiemannian.Basic` and `PseudoRiemannian.LeviCivita`

The merge also incorporates main's updates to `Chain`,
`ConvexIntegration.InverseDivergence`, and `S3ClosureGeneral`.
The catch-up preserves every theorem statement. `EulerReynolds` supplies an
explicit derivative for the inner function in the complex chain rule.
`InverseDivergence` applies congruence directly to the scalar coefficient.
`HelicityGalerkin` raises the heartbeat limit locally for the helicity and
planar enstrophy conservation proofs.

`lake build Whole Unification Speculative Audit` completed 18,882 jobs
with the cloned cache. The build covered 167 project modules, including
25 under `Whole`, 137 under `Unification`, four under `Speculative`,
and `Audit`.

The regenerated proof graph contains 6,314 declarations. The reference
linter checked 757 qualified references with zero missing declarations
and zero disallowed dependencies.

`verify.sh` exited 0. Its final four lines were

```text
Build completed successfully (18879 jobs).
axiom audit: 299/299 unique Whole theorems use only propext, Classical.choice, Quot.sound
unification audit: 4574 unique theorems use only propext, Classical.choice, Quot.sound
speculative audit: 32 unique theorems use only propext, Classical.choice, Quot.sound
```

## Main catch-up at `6af6f3a`

This catch-up takes main from `29c31dd` through `6af6f3a` with the same
Lean, Mathlib, and Physlib pins and the cloned build cache from `lean436d`.

It adds `Unification.Curvature`, `Unification.Curvature.FlatnessFloor`,
`Unification.GravityRecord`, and `Unification.ConvexIntegration.OneStep`
to the `Unification` library. The update to `Unification.Geometry` adds
the covariant curvature symmetries, the normal-point Bianchi identities,
and the frame formula for the Einstein tensor. The corresponding paper
and documentation updates come from main.

`GravityRecord.Evaporation.mass_cube` supplies an explicit interval inclusion
to the continuity proof used by the mean value theorem. In
`FlatnessFloor.normalAt_alone_not_rnc_bound`, the coordinate smoothness
proof supplies the `Fin 1`-indexed codomain family to `contDiff_apply`.
Every theorem statement matches main.

`lake build Whole Unification Speculative Audit` completed 18,890 jobs.
The build covered 171 project modules, including 25 under `Whole`,
141 under `Unification`, four under `Speculative`, and `Audit`.

The regenerated proof graph contains 6,621 declarations. The reference
linter checked 762 qualified references with zero missing declarations
and zero disallowed dependencies.

`verify.sh` exited 0. Its final four lines were

```text
Build completed successfully (18887 jobs).
axiom audit: 299/299 unique Whole theorems use only propext, Classical.choice, Quot.sound
unification audit: 4812 unique theorems use only propext, Classical.choice, Quot.sound
speculative audit: 32 unique theorems use only propext, Classical.choice, Quot.sound
```

## Main catch-up at `2289fe1`

This catch-up brings main from `6af6f3a` through `2289fe1` into the
Lean 4.36 port using the built Lake cache from `lean436e` and the same
Lean, Mathlib, and Physlib pins.

It adds six modules to the `Unification` library.

- `S3Model.Quaternions`, `S3Model.Frame`, and `S3Model.Harmonic`
- `MeasurementCentre`
- `ThermalTime`
- `ClockComparison`

The catch-up also includes main's documentation hygiene pass, the dimpulse
Python study, and the Zeitlin note updates.

All six new Lean modules compiled as written. The catch-up required no
proof repairs or theorem-statement changes.

`lake build Whole Unification Speculative Audit` completed 18,902 jobs.
The build and verification used `LAKE_CACHE_DIR` pointing to the cloned
`.lake/artifact-cache` because the toolchain's cache was read-only in the
worker sandbox. All five dimpulse tests passed.

The regenerated proof graph covers 177 modules and 7,045 declarations.
The reference linter checked 764 qualified references with zero missing
declarations and zero disallowed dependencies.

`verify.sh` exited 0. Its final four lines were

```text
Build completed successfully (18899 jobs).
axiom audit: 299/299 unique Whole theorems use only propext, Classical.choice, Quot.sound
unification audit: 5173 unique theorems use only propext, Classical.choice, Quot.sound
speculative audit: 32 unique theorems use only propext, Classical.choice, Quot.sound
```
