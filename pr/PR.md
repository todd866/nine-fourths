# PR-02: Deduplicate planar non-stretching helpers and 3D cross product across Fourier–Galerkin modules

## Summary

Consolidates duplicated helper lemmas and 3D cross-product definitions across the Fourier–Galerkin fluid modules while preserving every public declaration name and theorem signature:

1. **Planar non-stretching algebra & geometry deduplication (`Unification.RecordAnomalyD` → `Unification.PlanarNoStretching`)**
   - Promoted the 41 shared `private` Fourier-algebra and planar-frame lemmas in `lean/mathlib/Unification/RecordAnomalyD.lean` (plus added `cDot_smul_left`) to public declarations in `Unification.RecordAnomalyD`.
   - Deleted the duplicated `section Algebra`, `section Geometry`, and `private lemma recompose_ortho` blocks from `lean/mathlib/Unification/PlanarNoStretching.lean` (`-386` lines), reusing `Unification.RecordAnomalyD` directly.

2. **Canonical 3D cross product (`Unification.BracketClassification.cross3`)**
   - Added 13 polymorphic `{K : Type*} [CommRing K]` algebraic lemmas for `cross3` (`cross3_apply_zero`, `cross3_apply_one`, `cross3_apply_two`, `cross3_antisymm`, `cross3_self`, `cross3_zero_right`, `cross3_add_left`, `cross3_add_right`, `cross3_neg_left`, `cross3_neg_right`, `cross3_smul_left`, `cross3_smul_right`, `cross3_sum_right`) to `lean/mathlib/Unification/BracketClassification.lean`.
   - Replaced the duplicate `def cross3` in `lean/mathlib/Unification/RecordAnomaly.lean` and `lean/mathlib/Unification/HelicityGalerkin.lean` with `@[deprecated Unification.BracketClassification.cross3 +typeChanged (since := "2026-12-13")] abbrev cross3`, routed internal uses to `BracketClassification.cross3` (zero deprecation warnings, definitionally identical public signatures), and delegated 7 duplicate `cross3_*` lemmas in `RecordAnomaly.lean` and 12 duplicate `cross3_*` lemmas in `HelicityGalerkin.lean` to `BracketClassification.cross3_*`.

## File:Line Before / After

| Module / Declaration | Before (`origin/main`) | After (`backlog-pr-02`) | Change |
| --- | --- | --- | --- |
| `Unification/RecordAnomalyD.lean` (`WaveVecD`, `TruncD`, `vortexStretching`, `IsPlanar`) | `:27`, `:49`, `:99`, `:583` (`865` lines) | `:27`, `:49`, `:99`, `:587` (`869` lines) | Promoted shared vector/triad (`:104–259`) and planar-frame/span (`:604–851`) lemmas from `private` to public; added `cDot_smul_left` (`:117`). |
| `Unification/PlanarNoStretching.lean` (private algebra/geometry clone) | `:61–408`, `:492–520` (`1098` lines) | deleted (`712` lines) | Deleted 386 lines of duplicated private lemmas; reuses `Unification.RecordAnomalyD` via existing import/open. |
| `Unification/PlanarNoStretching.lean` (`triForm_eq_zero_of_isPlanar`, `stretching_zero_of_isPlanar`, `stretching_dichotomy`) | `:941`, `:1014`, `:1068` | `:555`, `:628`, `:682` | Public names and signatures unchanged. |
| `Unification/BracketClassification.lean` (`cross3` and polymorphic lemmas) | `:77` (`2057` lines) | `:77–140`, `#print axioms` `:2054–2066` (`2131` lines) | Canonical `cross3` augmented with 13 polymorphic `[CommRing K]` algebraic lemmas. |
| `Unification/RecordAnomaly.lean` (`cross3`, `cross3_*`, `vorticity`, `curl_navierQuad_eq`, `stretching_zero_2d`) | `:947`, `:988–1012`, `:1406` (`1971` lines) | `:948–950`, `:990–1017`, `:1418` (`1984` lines) | Imported `Unification.BracketClassification`; aliased `cross3` with `@[deprecated ... +typeChanged] abbrev`; delegated 7 `cross3_*` lemmas; all public theorem signatures unchanged. |
| `Unification/HelicityGalerkin.lean` (`cross3`, `cross3_*`, `enstrophy`, `planar_stretchTerm_eq_zero`, `planar_enstrophy_conserved`) | `:61`, `:64–108`, `:843`, `:951`, `:1039` (`1076` lines) | `:62–64`, `:66–113`, `:868`, `:981`, `:1069` (`1106` lines) | Imported `Unification.BracketClassification`; aliased `cross3` with `@[deprecated ... +typeChanged] abbrev`; delegated 12 `cross3_*` lemmas; all public theorem signatures unchanged. |
| `Unification/CasimirNoAnomaly.lean` (`ViscousEulerArnold`, `compactType_no_dissipative_anomaly`, `zeitlin_headline_from_compactType`, `doubleCommTorus_from_compactType`) | `:247`, `:446`, `:1167`, `:1301` (`2215` lines) | unchanged (`:247`, `:446`, `:1167`, `:1301`) | Unmodified; rebuilt and verified against updated `RecordAnomaly`. |

## Skipped Steps and Rationale

1. **Delegating `RecordAnomaly.zeitlin_no_dissipative_anomaly` (`:548`) and `RecordAnomaly.doubleCommTorus_no_dissipative_anomaly` (`:919`) to `CasimirNoAnomaly` (`:1167`, `:1301`) — skipped (import cycle).**
   - `lean/mathlib/Unification/CasimirNoAnomaly.lean:1` directly imports `Unification.RecordAnomaly`, and both specialization endpoints (`CasimirNoAnomaly.zeitlin_headline_from_compactType` at `:1167` and `CasimirNoAnomaly.doubleCommTorus_from_compactType` at `:1301`) depend directly on `RecordAnomaly.ViscousZeitlin` (`:311`), `RecordAnomaly.doubleCommTorusSystem` (`:891`), `RecordAnomaly.doubleCommTorusInv` (`:880`), `RecordAnomaly.hsInner` (`:90`), and `RecordAnomaly.traceFree` (`:136`).
   - Importing `Unification.CasimirNoAnomaly` from `Unification.RecordAnomaly` would create a direct module import cycle (`RecordAnomaly → CasimirNoAnomaly → RecordAnomaly`).
   - Conversely, delegating `CasimirNoAnomaly`'s endpoints to `RecordAnomaly` would defeat their purpose of proving the Zeitlin and double-commutator torus specializations from the abstract theorem `compactType_no_dissipative_anomaly`.
   - Meanwhile, `RecordAnomaly.zeitlin_no_dissipative_anomaly` (17 lines) and `RecordAnomaly.doubleCommTorus_no_dissipative_anomaly` (3 lines) are already minimal corollaries of `ViscousZeitlin.dissipationRate_le_of_trace_zero` / `dissipationRate_le_of_inv_one` inside `RecordAnomaly.lean`.

2. **Distinct planar theorems left untouched (`RecordAnomaly.stretching_zero_2d` and `HelicityGalerkin.{enstrophy, planar_stretchTerm_eq_zero, planar_enstrophy_conserved}`).**
   - `RecordAnomaly.stretching_zero_2d` (`:1418`) operates on 3D `Triads.Truncation` (`IsPlanar2D`), which `RecordAnomalyD` and `PlanarNoStretching` import rather than vice versa.
   - `HelicityGalerkin.enstrophy` (`:868`, `∑ |k × û(k)|²`, twice `RecordAnomaly.galerkinEnstrophy`), `planar_stretchTerm_eq_zero` (`:981`), and `planar_enstrophy_conserved` (`:1069`, ODE conservation along `PlanarTrajectory`) establish distinct statements on `Triads.Truncation`. All public names and signatures are preserved unchanged.

## Untouched Protected Files

- `lean/mathlib/Unification/Spine.lean` — not edited.
- `README.md` — not edited.

## Verification

- **Build (all 6 target modules + 3 downstream dependents):**
  ```sh
  cd lean/mathlib && heavy-slot -- lake build \
    Unification.BracketClassification Unification.RecordAnomaly \
    Unification.RecordAnomalyD Unification.PlanarNoStretching \
    Unification.CasimirNoAnomaly Unification.HelicityGalerkin \
    Unification.ClosureRigidity Unification.OnsagerFlux Unification.NotFiniteRecord
  ```
  Result: `Build completed successfully (7679 jobs)`, zero new warnings.
- **Forbidden shortcut scan (`sorry|admit|axiom|native_decide`):** clean across all 6 target modules.
- **Per-theorem axiom audit (`verify.sh` harness, `propext`, `Classical.choice`, `Quot.sound` only):**
  - `Unification/BracketClassification.lean`: `78/78` clean
  - `Unification/RecordAnomalyD.lean`: `79/79` clean
  - `Unification/PlanarNoStretching.lean`: `41/41` clean
  - `Unification/RecordAnomaly.lean`: `113/113` clean
  - `Unification/HelicityGalerkin.lean`: `91/91` clean
  - Total: `402/402` theorems/lemmas clean.
- **Leak check:** clean across modified files and `pr/PR.md`.
