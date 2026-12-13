# PR-06: Discharge `Whole.InverseModScalars` on odd/even tori and wire dependent `family_exponent_omega`

## Summary

This change discharges the `Whole.InverseModScalars` premise on the odd and even torus hardness theorems and on the five-point and seven-point centered-torus transfer theorems, and wires the dependent-module `ω`-exponent squeeze `Unification.BracketReductions.family_exponent_omega` (generalized over any commutative ring with `StrongRankCondition`) directly to the unconditional centered-torus and double-commutator torus Euler–Zeitlin, MHD, and screened QG families.

The `Whole` → `Unification` layer boundary is preserved strictly: all conditional theorems in `Whole/ZeitlinHardness.lean` remain intact without importing `Unification`, and every existing public declaration name and type signature is preserved unchanged.

## Changes (before / after `file:line`)

### `lean/mathlib/Whole/ZeitlinHardness.lean` (docstrings only)
| Declaration | Before | After | Change |
| --- | --- | --- | --- |
| `Whole.InverseModScalars` | `:61` | `:61` | Preserved unchanged. |
| `Whole.zeitlin_exponent` | `:202` | `:208` | Added docstring cross-reference to `Unification.BracketReductions.family_exponent_omega`, `family_exponent_omega_over`, `centered_torus_exponent_omega`, and `doubleComm_torus_exponent_omega`. |
| `Whole.odd_zeitlin_hardness` | `:384` | `:394` | Preserved conditional theorem; added docstring cross-reference to `Unification.CenteredKernel.centeredLaplacian_exists_inverseModScalars` and `Unification.BracketReductions.odd_centered_torus_hardness`. |
| `Whole.even_zeitlin_hardness` | `:403` | `:417` | Preserved conditional theorem; added docstring cross-reference to `Unification.CenteredKernel.centeredLaplacian_exists_inverseModScalars` and `Unification.BracketReductions.even_centered_torus_hardness`. |

### `lean/mathlib/Unification/TorusShellTransfer.lean`
Discharged `InverseModScalars ℂ (centeredLaplacian 5 ζ) inv` via `CenteredKernel.centeredLaplacian_exists_inverseModScalars` (`Unification/CenteredKernel.lean:123`):

| Declaration | Before | After | Change |
| --- | --- | --- | --- |
| `equal_shell_cancellation` | `:98` | `:98` | Preserved conditional theorem. |
| `unequal_shell_transfer` | `:106` | `:106` | Preserved conditional theorem. |
| `transfer_nonzero_on_five` | `:115` | `:115` | Preserved conditional theorem. |
| `shell_five_onset` | `:132` | `:132` | Preserved conditional theorem. |
| `canonicalInv` | — | `:151` | New canonical inverse modulo scalars for `centeredLaplacian 5 ζ`. |
| `canonicalInv_spec` | — | `:155` | Unconditional `InverseModScalars` witness for `canonicalInv`. |
| `equal_shell_cancellation_unconditional` | — | `:161` | Unconditional corollary discharging `InverseModScalars` on `equal_shell_cancellation`. |
| `unequal_shell_transfer_unconditional` | — | `:167` | Unconditional corollary discharging `InverseModScalars` on `unequal_shell_transfer`. |
| `transfer_nonzero_on_five_unconditional` | — | `:174` | Unconditional corollary discharging `InverseModScalars` on `transfer_nonzero_on_five`. |
| `shell_five_onset_unconditional` | — | `:182` | Unconditional corollary discharging `InverseModScalars` on `shell_five_onset`. |

### `lean/mathlib/Unification/TorusMatchedTransfer.lean`
Discharged `InverseModScalars ℂ (centeredLaplacian 7 ζ) inv` via `CenteredKernel.centeredLaplacian_exists_inverseModScalars` (`Unification/CenteredKernel.lean:123`):

| Declaration | Before | After | Change |
| --- | --- | --- | --- |
| `matched_coefficients` | `:142` | `:142` | Preserved conditional theorem. |
| `matched_transfer` | `:177` | `:177` | Preserved conditional theorem. |
| `matched_onset` | `:197` | `:197` | Preserved conditional theorem. |
| `matched_energy_ratios` | `:214` | `:214` | Preserved conditional theorem. |
| `canonicalInv` | — | `:230` | New canonical inverse modulo scalars for `centeredLaplacian 7 ζ`. |
| `canonicalInv_spec` | — | `:234` | Unconditional `InverseModScalars` witness for `canonicalInv`. |
| `matched_coefficients_unconditional` | — | `:240` | Unconditional corollary discharging `InverseModScalars` on `matched_coefficients`. |
| `matched_transfer_unconditional` | — | `:249` | Unconditional corollary discharging `InverseModScalars` on `matched_transfer`. |
| `matched_onset_unconditional` | — | `:257` | Unconditional corollary discharging `InverseModScalars` on `matched_onset`. |
| `matched_energy_ratios_unconditional` | — | `:268` | Unconditional corollary discharging `InverseModScalars` on `matched_energy_ratios`. |

### `lean/mathlib/Unification/BracketReductions.lean`
Discharged `InverseModScalars` on odd/even centered and double-commutator tori via `CenteredKernel.centeredLaplacian_exists_inverseModScalars` (`Unification/CenteredKernel.lean:123`) and `ZeitlinIntegrators.doubleCommTorus_exists_inverseModScalars` (`Unification/ZeitlinIntegrators.lean:478`), and wired the dependent-family `ω` squeeze:

| Declaration | Before | After | Change |
| --- | --- | --- | --- |
| `family_exponent_omega_over` | — | `:213` | Ring-polymorphic generalization (`[CommRing K] [StrongRankCondition K]`) of the dependent-family `ω` squeeze, supporting both `ℝ` and `ℂ`. |
| `family_exponent_omega` | `:212` | `:319` | Exact signature preserved; now delegates to `family_exponent_omega_over ℝ`. |
| `zeitlin_family_exponent_omega` | — | `:333` | Dependent-family `ω` squeeze wired directly from `∀ᶠ N, Whole.Hardness K (Δ N) (inv N) (N / 2)`. |
| `mhd_cost_bounds_of_restricts` | — | `:480` | Factored helper proving `mhdField` cost bounds from any `RestrictsToMatMul` witness. |
| `mhd_cost_bounds` | `:446` | `:503` | Exact signature preserved; delegates to `mhd_cost_bounds_of_restricts`. |
| `odd_centered_torus_hardness` | — | `:1125` | Unconditional odd-size `Whole.Hardness` discharging `Whole.odd_zeitlin_hardness`. |
| `even_centered_torus_hardness` | — | `:1135` | Unconditional even-size `Whole.Hardness` discharging `Whole.even_zeitlin_hardness`. |
| `centered_torus_hardness` | — | `:1147` | Unified unconditional `Whole.Hardness` for `centeredLaplacian N (exp (2πi/N))` across all `N ≥ 1`. |
| `odd_doubleComm_torus_hardness` | — | `:1167` | Unconditional odd-size `Whole.Hardness` for `doubleCommTorusLaplacian`. |
| `even_doubleComm_torus_hardness` | — | `:1177` | Unconditional even-size `Whole.Hardness` for `doubleCommTorusLaplacian`. |
| `mhd_centered_torus_cost_bounds` | — | `:1187` | Unconditional half-side MHD cost bounds on `centeredLaplacian`. |
| `mhd_doubleComm_torus_restricts_matmul` | — | `:1200` | Unconditional half-side MHD restriction on `doubleCommTorusLaplacian`. |
| `mhd_doubleComm_torus_cost_bounds` | — | `:1211` | Unconditional half-side MHD cost bounds on `doubleCommTorusLaplacian`. |
| `centered_torus_exponent_omega` | — | `:1223` | Unconditional complex `ω`-exponent transfer for centered-torus Euler–Zeitlin via `family_exponent_omega_over ℂ`. |
| `doubleComm_torus_exponent_omega` | — | `:1265` | Unconditional complex `ω`-exponent transfer for double-commutator torus Euler–Zeitlin via `family_exponent_omega_over ℂ`. |
| `mhd_centered_torus_exponent_omega` | — | `:1302` | Unconditional complex `ω`-exponent transfer for centered-torus 2D MHD. |
| `mhd_doubleComm_torus_exponent_omega` | — | `:1343` | Unconditional complex `ω`-exponent transfer for double-commutator torus 2D MHD. |
| `centered_qg_exponent_omega` | — | `:1380` | Unconditional complex `ω`-exponent transfer for screened centered-torus QG (`Re μ ≤ 0`). |

## Items intentionally kept conditional or untouched

- `Unification.TorusShellTransfer.field_two_eigenmodes` (`:69`) is stated for an arbitrary linear operator `Δ : Square N ℂ →ₗ[ℂ] Square N ℂ`, so `InverseModScalars` is a genuine hypothesis there and cannot be discharged without fixing `Δ`.
- `Unification.TorusMatchedTransfer.input_field` (`:128`) is a `private` helper used internally by `matched_coefficients`; all four public theorems in `TorusMatchedTransfer` (`matched_coefficients`, `matched_transfer`, `matched_onset`, `matched_energy_ratios`) now have unconditional corollaries.
- `Unification/CenteredKernel.lean` and `Unification/ZeitlinIntegrators.lean` already expose `centeredLaplacian_exists_inverseModScalars` (`:123`), `doubleCommTorus_exists_inverseModScalars` (`:478`), and `doubleComm_torus_hardness` (`:928`), so neither module required source edits.
- `Unification/Spine.lean`, `README.md`, and `docs/CATALOGUE.md` were left untouched per branch ownership rules; `tools/stats.py` and `tools/catalogue.py` can be refreshed on integration.

## Verification

- **Lean build:**
  `cd lean/mathlib && heavy-slot -- lake build Whole.ZeitlinHardness Whole Audit Unification.CenteredKernel Unification.ZeitlinIntegrators Unification.BracketReductions Unification.TorusShellTransfer Unification.TorusMatchedTransfer`
  — succeeded cleanly (`18327 jobs`), zero errors and zero warnings in the edited `Unification` modules.
- **Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`):** clean across all four edited Lean files.
- **Axiom audit (`propext`, `Classical.choice`, `Quot.sound` only, 100% theorem coverage):**
  - `Whole` (`Audit.lean`): `322/322`
  - `Unification/CenteredKernel.lean`: `9/9`
  - `Unification/ZeitlinIntegrators.lean`: `36/36`
  - `Unification/TorusShellTransfer.lean`: `19/19`
  - `Unification/TorusMatchedTransfer.lean`: `24/24`
  - `Unification/BracketReductions.lean`: `59/59`
- **Public-text leak check:** clean across all edited Lean files and `pr/PR.md`.
- **Prose / statement alignment check:** each new unconditional theorem statement matches its docstring and underlying conditional witness without omitting hypotheses or overclaiming scope.
