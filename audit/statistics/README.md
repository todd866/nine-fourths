# Statistics Audit Registry

## What this registry is

`registry.json` is a machine-readable catalogue of formal statistical blind spots proved in
[`lean/mathlib/Unification/StatAudit/`](../../lean/mathlib/Unification/StatAudit.lean).
Every entry corresponds to a machine-checked theorem of the shared form

```lean
BlindSpot stat P
```

defined in `Unification.StatAudit.Basic`: two explicitly constructed systems `a` and `b`
that yield the exact same value of a statistic (`stat a = stat b`) while one satisfies a
target property (`P a`) and the other violates it (`¬ P b`). By
`Unification.StatAudit.BlindSpot.not_decidable_by_stat`, no predicate applied to the
statistic alone can decide `P` across all systems, and no deterministic post-processing of
the statistic can remove the blind spot.

Each entry in `registry.json` contains:

- `id`: stable identifier matching `Unification.StatAudit.blindSpotIndex`.
- `statistic`: the summary statistic or observable evaluated.
- `cannot_decide`: the property of interest that the statistic cannot separate.
- `lean_theorem`: fully qualified Lean theorem proving the blind spot.
- `witness`: one-sentence summary of the explicit separating pair `(a, b)`.
- `trigger_phrases`: method or summary phrases that indicate the statistic is being used.
- `claim_patterns`: conclusion types that overreach what that statistic can support.

## How a checker should use it

1. **Detect candidate pairs:** scan a methods description, analysis pipeline, or report for
   any phrase in `trigger_phrases` combined with a conclusion matching `claim_patterns`.
2. **Surface the formal obstruction:** report the matching `statistic`, `cannot_decide`,
   `witness`, and `lean_theorem` so an analyst can see the exact counterexample pair on
   which the statistic is invariant.
3. **Check for closing evidence:** inspect whether the study supplies extra measurements or
   explicit structural assumptions that rule out the witness — for example, individual-level
   distributions or leave-one-out records beyond a group mean, time-ordered transition counts
   beyond a cross-sectional snapshot, nonlinear dependence checks beyond linear correlation,
   full-order joint tests beyond lower-order marginals, or an explicit sampling protocol for
   tail probabilities.

## Scope and limit

This registry establishes **what a statistical method alone cannot prove**, never that an
empirical claim is false. A conclusion flagged by an entry may still hold in reality, or
may be validly supported by additional observables, experimental controls, or explicit
domain assumptions that go beyond the cited statistic. The checker's job is to mark where
the statistic itself leaves a logical gap so that the missing assumption or measurement is
made explicit.

## Verification

Run the standard-library checker from the repository root to verify that every
`lean_theorem` in `registry.json` resolves to a declared theorem in the Lean sources and
matches `Unification.StatAudit.Index`:

```sh
python3 audit/statistics/check_registry.py
```
