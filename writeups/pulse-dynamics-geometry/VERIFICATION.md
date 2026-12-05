# Verification of the pulse extension

Verified on 5 December 2026. The initial extension check used repository base
`15a6d9bbd9fe2f3b1041aa736a12845390ac5eff`. The completed shared-root integration
check used base `f46bcd2865139cd45c44833792f4bc97e93a2dfc`, including the subsequent
`MetatimeArrow` and `PageWootters` contributions.

## Environment

- Lean 4.36.0, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- The repository's existing `lean/pulse/lakefile.toml`, `lean-toolchain`, and dependency manifest were used without modification.
- The actual `Unification.PulseCycle` dependency and its transitive imports were built. No replacement definitions or stub modules were used for the integrated checks.

## Checks and result

The existing base module built successfully with:

```sh
cd lean/pulse
lake build Unification.PulseCycle
```

Each of the three new proof modules was checked against the actual base imports while developing the proofs. The extension-specific check, from the repository root, was:

```sh
bash writeups/pulse-dynamics-geometry/verify.sh
```

Result: **exit status 0**. The final two lines were:

```text
Build completed successfully (7727 jobs).
Pulse extension: 40 audited declarations; only standard Lean axioms.
```

The job count includes cached dependencies and intermediate build facets; it is not a count of new theorems. The build emits nonfatal import-style warnings concerning Lean's newer module system. These are not proof failures.

The verifier checks every local `#print axioms` entry: 14 in `PulseDynamics.lean`, 17 in `PathProductGeometry.lean`, and 9 in `PathProductDynamics.lean`. The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`, or none. It also rejects unfinished proof placeholders, explicit new axiom declarations, and the proof shortcuts excluded by the repository's existing verification policy.

## Shared-root integration check

Both `Pulse.lean` and `Audit.lean` now import `Unification.PulseExtensions`. After rebasing onto `f46bcd2865139cd45c44833792f4bc97e93a2dfc` and adding these imports, the default build was run from `lean/pulse`:

```sh
lake build
```

Result: **exit status 0**, with `Build completed successfully (8245 jobs).` The default targets are `Pulse` and `Audit`.

The source scan and axiom checks were also applied across the full pulse project, using the existing verifier's prohibited-token and allowed-axiom policies. The completed checks reported:

```text
Full default pulse build passed; source scan passed across 97 Lean files.
260 shared Audit.lean declarations accounted for; 1544 unique audited declarations in the full build; only standard Lean axioms.
```

The audit check additionally required output for every explicit `#print axioms` entry in the shared `Audit.lean`. The 1544 count includes existing declarations and cached audit output; it is not the number of new theorems. The extension-specific verifier was rerun after integration and again passed all 40 local audits.

Dependency caches were fetched for the transitive Mathlib imports of `Pulse` and `Audit`, followed by the full default build and the source/axiom checks above. The unfiltered cache-fetch step of `lean/pulse/verify.sh` was not rerun.

The existing source scan initially matched the English word `admit` in a `MetatimeArrow.lean` doc comment. That single word was changed to `support`, and the final build and scan were rerun successfully. No theorem statement or proof in that upstream module changed.

## Compiled results

| Result | Main Lean declaration |
|---|---|
| Full lift/evolution/collapse diagram equivalence | `Pulse.DynamicalEquiv` |
| Reindexing gives full diagram equivalence | `Pulse.reindexDynamicalEquiv` |
| Full equivalence transports records, orbits and return times | `DynamicalEquiv.map_recordAt`, `map_orbit`, `periodic_iff` |
| SameShape, even agreement of all records, does not imply conjugacy | `Pulse.sameShape_does_not_imply_dynamicalEquiv`, `hidden_all_records_eq` |
| Autonomous quotient step exists exactly for forward-invariant partitions | `PulseDynamics.exists_quotientStep_iff` |
| History equivalence is the largest forward-invariant relation respecting current observations | `PulseDynamics.historyCode_greatest` |
| Predictive quotient dynamics is conjugate to shifting attained histories | `PulseDynamics.historyCodeEquivRange_step` |
| Complete history agreement recovers conjugacy under observability | `PulseDynamics.conjugates_of_history_eq` |
| Actual tensors are exactly those with rank-at-most-one slices, equivalently vanishing slice minors | `PathProductGeometry.isRealizable_iff_slice_rank`, `isRealizable_iff_slice_minors` |
| Actual records are exactly rank-at-most-n matrices | `PathProductGeometry.mem_range_realizedContract_iff_rank` |
| Correct surjectivity threshold | `PathProductGeometry.realizedContract_surjective_iff` |
| Constrained collision quotient is equivalent to the rank-bounded record subtype | `PathProductGeometry.realized_code_equiv_rank` |
| Nonzero slices identify factor descriptions exactly up to diagonal scalar gauge | `PathProductGeometry.pathProducts_eq_iff_scale_gauge` |
| Actual tensor collisions exist for inner width at least two | `PathProductGeometry.realizedContract_not_injective` |
| One inner slice has injective contraction on tensors | `PathProductGeometry.realizedContract_inner_one_injective` |
| Actual tensor carrier is generally not a vector subspace | `PathProductGeometry.realizable_not_add_closed` |
| Slice weighting preserves actual realizability | `PathProductDynamics.weightedStep_isRealizable` |
| Instantaneous code is forward invariant exactly for equal slice weights | `PathProductDynamics.realized_code_forwardInvariant_iff` |
| Moment records equal the actual observation history | `PathProductDynamics.realized_history_eq_momentRecord` |
| Distinct weights make the first n records injective | `PathProductDynamics.first_n_records_injective` |
| The constrained system is observable for distinct weights | `PathProductDynamics.realized_history_injective` |
| Two records determine all slices under explicit cancellation hypotheses | `PathProductDynamics.two_records_determine_pathProducts_of_inverses` |
| Two records determine all actual slices when the initial record has rank n | `PathProductDynamics.two_records_determine_realizable` |

The declarations are in the `Unification` namespace; `Pulse` here is `Unification.DimensionalPulse.Pulse`.

## Mathematical extensions not claimed as compiled

The detailed note gives proofs, but this contribution does not encode the following in Lean:

- The full-rank actual fibre as the right-coset space `GL_n/D_n`, its homogeneous-space dimension, and finite-field cardinality.
- The dimension `n(m+p−1)` of the realizable variety, differential-rank formulas, generic fibre dimensions, or singular-stratum classifications.
- Intrinsic spectral-projector reconstruction from two records, the repeated-weight centralizer classification, and the finite-history recurrence.
- The general linear-systems Cayley–Hamilton specialization of the predictive quotient.
- Any numerical stability guarantee, topological or smooth conjugacy, physical identification, H1 hypothesis, or complexity exponent.

These boundaries are mathematical scope statements, not unfinished Lean proofs: the delivered Lean files contain no placeholders for these further results.

## Integration

The aggregate root `Unification.PulseExtensions` imports all three modules and is included by both shared roots, `Pulse.lean` and `Audit.lean`. The default `lake build` therefore compiles the extension. Its 40 explicit local axiom audits remain in the extension modules and are checked by the separate verifier; importing the aggregate root does not add those 40 print commands to `Audit.lean` itself.

Existing-source changes comprise the two shared-root imports and the one-word doc-comment correction described above. The existing H1 files are unchanged. The new declarations do not assume H1; their existing base import graph can transitively include unrelated project modules.
