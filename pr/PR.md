# `lean/omega-bridge`: Discharge `ExternalOmegaNineFourths` and headline consumers against `openai/math`

## Summary

Extends the existing companion library `lean/omega-bridge` (without touching `lean/mathlib` or main-library CI) to construct `RootNineFourths.ExternalOmegaNineFourths`, prove the exact `9 / 4` asymptotic rank-exponent limit for both `Whole.separatedRank ℝ` and `Whole.recordMatrixRank`, and instantiate five headline consumers unconditionally in `ω`.

- **Added `lean/omega-bridge/OmegaBridge/Discharge.lean`**:
  - Proves exact representation identities bridging `OAI.LinearAlgebra.SpectralBooks.tensorRank (matrixTensor F n n n)`, `Whole.separatedRank F n`, and `Whole.recordMatrixRank n` (`rankAtMost_matrixTensor_iff_separated`, `tensorRank_matrixTensor_eq_separatedRank`, `recordRestriction_iff_separated`, `recordMatrixRank_eq_separatedRank`).
  - Constructs `externalOmegaNineFourths : ExternalOmegaNineFourths` (`c = 1`, `n₀ = 2`) from `OmegaBridge.formalOmega_lower_bound_via_lists` and `OAI.LinearAlgebra.SpectralBooks.rpow_formalOmega_le_tensorRank`.
  - Proves the exact asymptotic limits `tendsto_log_separatedRank_div_log` and `tendsto_log_recordMatrixRank_div_log` (`→ 9 / 4`) by pairing the lower bound with `SpectralBooks.square_exponent` and `FormalAdmissibleExponent.rank_growth`.
  - Instantiates five headline consumers unconditionally in `ω`:
    1. `k41RecordAdequacy_of_root_unconditional` (`Unification.RootNineFourths.k41RecordAdequacy_of_root`)
    2. `commutator_turbulent_record_exceeds_horizon_unconditional` (`Unification.RootNineFourths.commutator_turbulent_record_exceeds_horizon`, horizon leg of `Unification.CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`)
    3. `countermodel_drop_k41_dictionary_unconditional` (`Unification.CrossDomainInterlock.countermodel_drop_k41_dictionary`)
    4. `countermodel_d_no_premise_p_burgers_collapse_unconditional` (`Unification.Interlock.countermodel_d_no_premise_p_burgers_collapse`)
    5. `cut_clock_omega_nine_fourths_unconditional` (`Unification.Interlock.cut_clock_omega_nine_fourths_iff` and the `ω`-exponent leg of `Unification.CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`)
- **Added `lean/omega-bridge/check_sync.py`**:
  - Because `openai/math` fixes Lean `v4.34.1` (`fixedToolchain := true`) while `lean/mathlib` targets Lean `v4.36.0` (blocking direct import at `lean/mathlib/Whole/ZeitlinSide.lean:144`, where `Nat.strong_induction_on` uses Lean 4.36's `ind` rather than Lean 4.34's `h`), the 28 restated premise and interface declarations in `OmegaBridge/Discharge.lean` are mechanically verified token-for-token identical to `lean/mathlib/`.
- **Updated `lean/omega-bridge/OmegaBridge.lean`, `OmegaBridge/Audit.lean`, `README.md`, and `REPORT.md`**:
  - Exported `OmegaBridge.Discharge`, audited all 14 new discharge declarations alongside the existing 7 bridge theorems and 33 upstream theorems, and documented what is discharged, the pinned upstream commit (`231fff3d84657fd4e36282e32c099d048bbe6b68`, identical in `MatrixExponent`/`SpectralBooks` to `3344da59991ed94f9ba711217b29c1d760badfa6`), and the unrefereed status of `openai/math`.

## Verification

- `python3 lean/omega-bridge/check_sync.py`: `OK: 28/28 restated declarations in OmegaBridge/Discharge.lean are syntactically identical to lean/mathlib/`.
- `heavy-slot -- sh -c 'lake build OmegaBridge && lake env lean OmegaBridge/Audit.lean && lake env leanchecker --fresh OmegaBridge.Discharge'` (in a Lean `v4.34.1` overlay linked against cached `openai/math@231fff3d84657fd4e36282e32c099d048bbe6b68` artifacts):
  - `lake build OmegaBridge`: succeeded (9,522 jobs, 0 warnings/errors on `OmegaBridge`).
  - `OmegaBridge/Audit.lean`: all 54 audited declarations depend only on `[propext, Classical.choice, Quot.sound]` (zero custom axioms, zero `sorryAx`).
  - `leanchecker --fresh OmegaBridge.Discharge`: passed.
- `python3 tools/stats.py --check` and `python3 tools/catalogue.py --check`: passed after syncing generated counts/catalogue entries.
- Main library (`lean/mathlib`) and `.github/workflows/verify.yml`: untouched.

## Statement-fidelity check

Checked every public theorem in `OmegaBridge/Discharge.lean` against its docstring, `README.md`, and `REPORT.md`:
- `externalOmegaNineFourths` constructs `ExternalOmegaNineFourths` at `c = 1, n₀ = 2` (matching `ExternalOmegaNineFourths.of_unit`).
- Each unconditional consumer explicitly retains all non-`ω` physical/structural hypotheses (`PremiseP`, `ModeDictionary`, `KolmogorovScaling`, `PhysicalConstants`, K41 channel sandwiching) and claims discharge only of the external `ω` premise.
- `README.md` and `REPORT.md` explicitly mark `openai/math` as unrefereed and record the exact Lean `v4.34.1` / `v4.36.0` toolchain gap and `check_sync.py` verification.
