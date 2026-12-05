# Verification of the predictive pulse extension

Verified on 5 December 2026 against main commit
`7b8e3145e2bd455fd7a69171b3413c1146841297`.

## Environment and dependency scope

- Lean 4.36.0, release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- The existing project configuration, toolchain pin and dependency manifest are unchanged.
- The actual existing pulse, matrix geometry, observation-history and oscillator modules were used. No replacement interfaces or stub dependencies were introduced.
- Cached dependencies from the preceding full pulse build were reused. The added `Mathlib.Algebra.LinearRecurrence` dependency was fetched through Mathlib's cache tool. The unfiltered cache-fetch command in the existing full-project shell script was not rerun.

The pinned primary library sources include [linear recurrences](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/LinearRecurrence.lean), [Vandermonde matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean), and [ordered-ring power inequalities](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Pow.lean).

## Focused build and complete local audits

From the repository root:

```sh
bash writeups/pulse-finite-memory/verify.sh
```

Completed with **exit status 0**:

```text
Build completed successfully (8113 jobs).
Predictive pulse: 49 audited declarations; only standard Lean axioms.
```

The verifier requires output for every local `#print axioms` entry, rejects missing audit output, and checks the six contribution modules for prohibited proof shortcuts and explicit new axioms. Its audit counts are:

| Module | Local audited declarations |
|---|---:|
| `FinitePrediction` | 8 |
| `PathRecurrence` | 13 |
| `PathObservationHorizon` | 8 |
| `PathPrecision` | 11 |
| `PredictionBoundary` | 5 |
| `PredictivePulse` | 4 |
| **Total** | **49** |

Every audited declaration uses only `propext`, `Classical.choice` and `Quot.sound`, or a subset. All delivered proofs are complete Lean terms; there are no proposed results standing in for proof bodies.

## Default proof spine and shared audit

Both `Pulse.lean` and `Audit.lean` import `Unification.PredictivePulse`. Fourteen headline results are also explicitly printed in the shared `Audit.lean`.

The full default build, run from `lean/pulse`, completed with **exit status 0**:

```sh
lake build
```

```text
Build completed successfully (8259 jobs).
```

The repository's source-scan and allowed-axiom policies were then applied across the whole pulse project. The audit check additionally required output for every explicit shared audit entry:

```text
Source scan passed across 103 Lean files.
274 shared audit declarations accounted for; 1593 unique declarations in full-build audit output; only standard Lean axioms.
```

Job counts include cached dependencies and intermediate build facets. The 1593 count includes existing declarations in replayed audit output, not just this contribution. The build emits the project's existing nonfatal warnings about imports from Mathlib's newer module system; these are not proof errors.

## Mathematical and integration review

Independent reviews checked the positive-window qualification for forward invariance, the zero-window counterexample, empty state and observation carriers, repeated and zero weights, the geometry of aggregated blocks, the minimal-recurrence quantifiers, the sharp horizon's compatibility with full-inner-rank two-record recovery, and the rate/noise/decoder quantifier order.

The review caught and corrected an introductory qualification: minimal universal recurrence order requires both outer dimensions to be positive. The Lean theorem already carried those hypotheses. The final documentation also distinguishes a sufficient distinct-weight window from per-state necessity.

`PredictionBoundary` reuses the existing same-forward-orbit witnesses from `MetatimeArrow.record_step_not_autonomous`; it does not introduce a second oscillator proof. `PathPrecision`'s bounded-noise theorem fixes the known rates and common observation window before quantifying over decoders.

Changes to existing Lean files consist of the two aggregate imports, fourteen shared audit entries, and a documentation-only correction to the scope paragraph in `PathProductDynamics.lean`. Existing theorem statements and proofs are unchanged. H1 files and hypotheses are unchanged.

The mathematical methods are standard; this contribution verifies their composition with the pulse model's actual constrained carrier. It supplies no new computational exponent, physical identification, general exponential-conditioning law, or finite-bit-memory assumption.
