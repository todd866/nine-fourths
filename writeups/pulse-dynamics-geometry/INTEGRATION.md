# Adding this contribution to the proof spine

**Branch:** [proof/pulse-dynamics-geometry](https://github.com/todd866/nine-fourths/tree/proof/pulse-dynamics-geometry).

The contribution belongs in the existing **`lean/pulse` project**, which pins Lean and Mathlib 4.36. It is an extension of `PulseCycle`, with no H1 hypothesis added or changed.

## Integration already included

This branch contains the proof modules, mathematical notes, verifier and both shared-root imports. No files need to be downloaded, copied or patched to complete the integration on this branch.

Both `lean/pulse/Pulse.lean` and `lean/pulse/Audit.lean` already import `Unification.PulseExtensions` immediately after `Unification.PulseCycle`. The aggregate root imports all three extension modules, so the default pulse build includes their proofs and the shared audit dependency graph includes the extension. The modules retain their 40 local axiom audits.

An additional Lean file in the pulse project can access the whole extension through:

```lean
import Unification.PulseExtensions
```

The branch was rebased onto main commit `f46bcd2865139cd45c44833792f4bc97e93a2dfc`, retaining the concurrent `PageWootters` and `MetatimeArrow` additions. A maintainer can integrate this branch through the repository's normal merge workflow; no separate import patch is required.

## Verification

From a checkout of this branch, the extension-specific check is:

```sh
bash writeups/pulse-dynamics-geometry/verify.sh
```

The existing full pulse check is:

```sh
bash lean/pulse/verify.sh
```

Use the project's pinned Lean toolchain. On a fresh checkout, run `lake exe cache get` from `lean/pulse` before the extension-specific check; the full pulse script includes that dependency-cache step. The existing GitHub Verify workflow runs `lean/pulse/verify.sh` for pulse changes. See [VERIFICATION.md](VERIFICATION.md) for completed checks and their exact scope.

## Where it belongs mathematically

Use these as three connected parts of the pulse branch:

| Existing or new part | What it establishes |
|---|---|
| `DimensionalPulse` and `PulseCycle` | The pulse interface, one-record collision code, and ambient contraction |
| `PulseDynamics` | Full diagram equivalence; the precise condition for a collision quotient to support dynamics; the predictive quotient from complete histories |
| `PathProductGeometry` | The correct nonlinear carrier for matrix path products and its exact rank-bounded record space |
| `PathProductDynamics` | How actual hidden slice dynamics affect future records, and when those records recover the slices |

The dependency direction is from the existing pulse interface to these refinements. The new results do not need to become premises of the H1 branch.

## The theorem to cite in the narrative

For a generic pulse statement, cite `PulseDynamics.exists_quotientStep_iff`:

> The collision code admits an autonomous update exactly when equal present records remain equal after one state update.

For the matrix pulse, cite `PathProductDynamics.two_records_determine_realizable`:

> For actual path products with full inner rank and distinct known slice weights, the present matrix record and the next weighted matrix record uniquely determine the ordered path slices.

This theorem concerns two whole matrices. Its hypotheses must be supplied for any particular model; it is not a universal claim that any high-dimensional system can be reconstructed from two observations.

## Connecting a concrete model

For each proposed application, identify the actual state carrier, state update and observation map. Then:

1. To compare dynamics across descriptions, construct `Pulse.DynamicalEquiv` and prove its lift, evolve and collapse equations.
2. To claim an autonomous record-level model, prove `PulseDynamics.ForwardInvariant` for the actual observation code.
3. If current records are insufficient, use the complete-history equivalence and its canonical quotient. Distinguish observable state from hidden state that no allowed observation separates.
4. For a matrix path model, work on `PathProductGeometry.RealizableTensor`, rather than assigning independent variables to every path entry.
5. Apply two-record recovery only after proving the full-inner-rank and distinct-known-weight hypotheses. The first-n-record theorem provides a more general sufficient bound for the weighted slice model.

This gives the new branch a concrete role in the proof spine: it specifies which changes of description preserve dynamics, which compressions support prediction, and which hidden distinctions become observable over time.
