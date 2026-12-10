# Third-party notices

Code from other projects that is kept in this repository. Each entry names the source, the
licence and every file taken from it.

## google-deepmind/formal-papers (PaperLib)

- **Source.** <https://github.com/google-deepmind/formal-papers>, files under `PaperLib/`.
  Read at Lean v4.36.0 on the same Mathlib revision this repository pins (`fc4f59e577fe`), and
  retrieved on 2026-12-10.
- **Copyright.** The PaperLib contributors, 2026, where a file carries a notice.
- **Licence.** Apache License, Version 2.0 (<http://www.apache.org/licenses/LICENSE-2.0>).
- **Files.** Kept under `lean/mathlib/Unification/Vendor/PaperLib/`, with the upstream path after
  that prefix and the upstream namespaces unchanged. Each file opens with a comment saying whether
  it was changed.

| Upstream file | State here |
| --- | --- |
| `PaperLib/Analysis/AlmostPeriodic/Basic.lean` | unchanged, apart from the opening comment |
| `PaperLib/Analysis/Fourier/BohrAlmostPeriodic.lean` | unchanged, apart from the opening comment |
| `PaperLib/Dynamics/Ergodic/DyadicSolenoid.lean` | unchanged, apart from the opening comment |
| `PaperLib/Dynamics/Torus/KroneckerApprox.lean` | in part: see below |

**The partial file.** Upstream `KroneckerApprox.lean` imports `PaperLib.Dynamics.Torus.KroneckerClosure`,
which imports `TauCeti`, a library this repository does not depend on. Only the section on
rational linear independence is kept, with its four theorems and proofs unchanged. The two
declarations that section uses from the missing import, `UnitAddTorus.IsNonResonantModZ` and
`UnitAddTorus.isNonResonantModZ_iff`, are copied unchanged from `KroneckerClosure.lean`. The
sections on simultaneous approximation and on witnesses are left out. They rest on Kronecker's
orbit-density theorem for the torus, which upstream proves with the missing library.

**Not taken.** `PaperLib/Analysis/DirichletGroup/BohrProjection.lean` imports five further
PaperLib modules, and those import `TauCeti` as well, so it is not kept here. It is cited by name
only, in the module description of `lean/mathlib/Unification/PrimeTorusBridges.lean`.

**How they are used.** `lean/mathlib/Unification/PrimeTorusBridges.lean` ties them to the prime
clocks of `Unification.NestedTorus` and `Unification.PrimePeriodClocks`.

## Other vendored code

The vendored copies under `lean/mathlib/Vendor/` are listed in
[`lean/mathlib/Vendor/PaperLib/NOTICE`](lean/mathlib/Vendor/PaperLib/NOTICE).
