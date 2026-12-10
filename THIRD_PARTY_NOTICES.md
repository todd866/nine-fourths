# Third-party notices

This repository is released under the Apache License 2.0 as described in the file `LICENSE`.
The files listed below contain adapted material from other Apache-2.0 sources. Each such file
says so at the top of its module docstring, names the source files, and marks its changes.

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

Not taken: the source's headline propositions and theorems, its numerical certificates, its
build and gate scripts, and its private notes. The entropy inequality and its equality case
cited in `OneBitRecord.lean` are results of the source repository and are not proved here.

## Dependencies and other upstream material

Lean 4, Mathlib and Physlib are pinned in `lean/mathlib/lakefile.toml` and
`lean/mathlib/lake-manifest.json` and are used as dependencies, not copied. Other upstream
material is documented where it lives: the vendored libraries under `lean/mathlib/Vendor/` (with
their own headers), and the pins and ports described in `lean/mathlib/Bridges/PHYSLIB.md` and
`lean/mathlib/docs/FLT.md`.
