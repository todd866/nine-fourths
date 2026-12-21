# Third-party notices

The repository's own code is covered by [LICENSE](LICENSE). The following
adaptations retain their upstream notices and licences.

## harfe/fixed-point-theorems-lean4

[Source revision 93a3eed3364281a9dbf9652bb52356a8db65057c](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c/FixedPointTheorems)
is copyright 2026 harfe and licensed under [MIT](https://github.com/harfe/fixed-point-theorems-lean4/blob/93a3eed3364281a9dbf9652bb52356a8db65057c/LICENSE).
The full copyright and permission notice is reproduced in each file.

| Local file | Upstream file |
|---|---|
| [CubicalPrep](lean/mathlib/Vendor/Harfe/CubicalPrep.lean) | `FixedPointTheorems/cubical_sperner_prep.lean` |
| [CubicalSperner](lean/mathlib/Vendor/Harfe/CubicalSperner.lean) | `FixedPointTheorems/cubical_sperner.lean` |

Both files use a local namespace, scoped instances, adjusted imports,
normalised trailing whitespace and declaration audits. The combinatorial
proof supplies the fully labelled simplex used in [CubeCover](lean/mathlib/Unification/CubeCover.lean).

## google-research/symmetric-q-stability-lean

- Source: `https://github.com/google-research/symmetric-q-stability-lean`
  (release `v1.0.0`, Lean `v4.33.1`).
- Licence: Apache License 2.0 (SPDX: `Apache-2.0`). The source's licence covers the copies of
  its handwritten files under `browse/`. Copyright 2026 Google LLC.
- Paper: A. Javanmard, V. Mirrokni and D. P. Woodruff, *A Proof of the Symmetric q-Stability
  Conjecture for Boolean Functions on [1/2, 9]*, [arXiv:2612.11578](https://arxiv.org/abs/2612.11578).

| File in this repository | Source files | What was taken | Changes |
| --- | --- | --- | --- |
| `lean/mathlib/Unification/CubeFourier.lean` | `QStab/Basic/Defs.lean`, `QStab/Fourier/Basic.lean`, `QStab/Fourier/HCAux.lean` (the composition law only) | Definitions of the binary cube, uniform expectation, noise kernel and operator, Walsh characters and Fourier coefficients; the properties of the expectation and the operator, the Walsh expansion, Parseval's formula and the composition law | Lean v4.36 and current Mathlib; `Finset.abs_sum_le_sum_abs` with explicit arguments; `if_neg` replaced by `ite_eq_right`; one shorter proof in `E_comp_not` |
| `lean/mathlib/Unification/CubeInduction.lean` | `QStab/Fourier/HCAux.lean` (the split and the induction principle only), `QStab/Stage1/Compression.lean` (the two-point inequalities only) | Splitting one coordinate off a cube, transport along a relabelling, the empty cube, induction on finite cubes, and the two-point concavity inequalities | Lean v4.36 and current Mathlib; `Finite.induction_empty_option` with its current argument shape; separate namespace |
| `lean/mathlib/Unification/OneBitRecord.lean` | `YuHalf/Spec.lean` (the definitions only), `QStab/Fourier/Basic.lean` (the identification with the cube and the dictator lemmas) | The record's definitions (average, balanced, Boolean, bounded, dictator, noise kernel and operator), their identification with the cube on `Fin N`, and the criterion that a Boolean function with first-level coefficient `1` is a dictator | Lean v4.36 and current Mathlib; the cube's `IsDictator` stated with function equality; `if_neg` replaced by `ite_eq_right` |
| `lean/mathlib/Unification/CubeHypercontractive.lean` | `QStab/Fourier/Hypercontractive.lean` (in full), `QStab/Fourier/HCAux.lean` (the moment inequalities for the expectation, the inductive steps of Bonami's inequality, the level bound and the Rademacher combinatorics) | The fourth- and sixth-moment hypercontractivity inequalities and their level forms, the induction principle for Rademacher sums, and the exact second, fourth, sixth, eighth and tenth moments of a Rademacher sum with the Gaussian domination of its even moments | Lean v4.36 and current Mathlib; `if_true` and `if_false` replaced by `ite_true` and `ite_false`; the cube split, induction principle and composition law taken from `CubeInduction.lean` and `CubeFourier.lean` instead of being copied; one helper that duplicates `E_sum` left out |

Not taken: the source's headline propositions and theorems (its entropy inequality and equality
case), its numerical certificates, its build and gate scripts, and its private notes. The entropy
inequality and its equality case cited in `OneBitRecord.lean` are results of the source
repository and are not proved here; the hypercontractivity inequalities and Rademacher moments
listed for `CubeHypercontractive.lean` are proved here in full.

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
| `PaperLib/Analysis/Fourier/BohrAlmostPeriodic.lean` | unchanged, apart from the opening comment and one added closing `end` |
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

## Dependencies and other upstream material

Lean 4, Mathlib and Physlib are pinned in `lean/mathlib/lakefile.toml` and
`lean/mathlib/lake-manifest.json` and are used as dependencies, not copied. Other upstream
material is documented where it lives: the vendored libraries under `lean/mathlib/Vendor/` (with
their own headers), and the pins and ports described in `lean/mathlib/Bridges/PHYSLIB.md` and
`lean/mathlib/docs/FLT.md`.

The vendored copies under `lean/mathlib/Vendor/` are listed in
[`lean/mathlib/Vendor/PaperLib/NOTICE`](lean/mathlib/Vendor/PaperLib/NOTICE).
