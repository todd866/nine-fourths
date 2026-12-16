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
- `applies_when` and `does_not_apply_when` describe when the blind spot matters.
- `what_would_settle_it` describes the evidence needed to decide the property.
- `question` guides the auditor to the relevant claim and evidence.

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

## Audit one paper

From the repository root, generate a worksheet and an editable report template.
Choose a new path for the report template each time.

```sh
python3 audit/statistics/make_worksheet.py "Paper title" --json-template report.json > worksheet.md
```

Read the paper alongside the worksheet. Check whether each claim needs the property
and whether the paper already provides enough evidence. In `report.json`, keep the
registry ID, copy the claim's exact words and location, record the statistic used,
and set `claim_needs_property` to `true` or `false` when there is a relevant claim.
Assign a severity using the [severity scale](SEVERITY.md). If the authors already
state the relevant limitation, copy their words into `acknowledgment_quote`. Use
`not_applicable` for entries outside the scope of the paper. Those entries may
leave the quote and location blank when there is no relevant claim.

```sh
python3 audit/statistics/validate_report.py report.json
```

The validator checks registry IDs and required quotes and locations. Its finding
total includes only decisive and material findings.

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
