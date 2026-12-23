# omega-bridge: grain squeezes and premise discharge against `openai/math`

A small companion Lean library, `OmegaBridge`, that builds **against** the unrefereed machine-checked proof
that the matrix-multiplication exponent is `9/4`, in [openai/math](https://github.com/openai/math) at pinned
commit `231fff3d84657fd4e36282e32c099d048bbe6b68` (whose `OAI.LinearAlgebra.MatrixExponent` and
`OAI.LinearAlgebra.SpectralBooks` subtrees are identical to commit `3344da59991ed94f9ba711217b29c1d760badfa6`;
Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`). None of the upstream proof files are
copied or changed; the bridge calls its theorems directly.

**Epistemic status:** `openai/math` is an **unrefereed** upstream development. Its Lean theorems pass the
Lean `v4.34.1` kernel using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and
`lean/mathlib` remains completely independent of it; the main package takes the lower
bound as a named input. Our own proof of it now lives in the private workshop repository, with the last public
copy in [`OmegaNetworks/Closed.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2026-12-23/lean/mathlib/Unification/OmegaNetworks/Closed.lean) (tag `before-slimming-2026-12-23`). This
bridge is a separate checkable formalization.

## What it shows

Full statements, step-by-step verdicts, toolchain-gap notes, and axiom audits are in [REPORT.md](REPORT.md):

- **Grain squeezes (`OmegaBridge/Lower.lean`, `OmegaBridge/Upper.lean`):**
  - `omega_lower_is_squeeze`: for any exact division-free circuit multiplying two `n × n` matrices (`n ≥ 2`),
    the rank of the matrix-multiplication tensor lies between `n^(9/4)` (the **floor**) and twice the
    circuit's multiplication count (the **cap**).
  - `compressed_list_is_squeeze`: in the decisive step of the lower bound, the size of one exact
    list-distinctness network is held between a hardness floor and a compression cap; the upstream iteration
    makes the cap fall below the floor, which is the contradiction.
  - `formalOmega_lower_bound_via_lists`: the division-free exponent is at least `9/4` over every field, by
    that route.
  - `determinant_is_squeeze`, `tripling_is_squeeze`: in the upper-bound construction, a tag floor and a
    degeneration cap hold the same character value.
- **Premise discharge and unconditional consumer instantiations (`OmegaBridge/Discharge.lean`):**
  - `tensorRank_matrixTensor_eq_separatedRank` and `recordMatrixRank_eq_separatedRank`: exact natural-number
    identities equating `OAI`'s coordinate tensor rank `tensorRank (matrixTensor F n n n)` with
    `Whole.separatedRank F n` over every field `F`, and `Whole.recordMatrixRank n` with
    `Whole.separatedRank ℝ n`.
  - `externalOmegaNineFourths`: constructs `RootNineFourths.ExternalOmegaNineFourths` with unit constant
    `c = 1` and threshold `n₀ = 2` directly from `formalOmega_lower_bound_via_lists` and
    `rpow_formalOmega_le_tensorRank`.
  - `tendsto_log_separatedRank_div_log` and `tendsto_log_recordMatrixRank_div_log`: prove the exact
    asymptotic rank-exponent limit `Real.log (recordMatrixRank n) / Real.log n → 9 / 4`.
  - Five headline consumers from `Unification.RootNineFourths`, `Unification.Interlock`, and
    `Unification.CrossDomainInterlock` instantiated unconditionally in `ω`:
    1. `k41RecordAdequacy_of_root_unconditional` (`RootNineFourths.k41RecordAdequacy_of_root`)
    2. `commutator_turbulent_record_exceeds_horizon_unconditional`
       (`RootNineFourths.commutator_turbulent_record_exceeds_horizon` / horizon leg of
       `CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`)
    3. `countermodel_drop_k41_dictionary_unconditional`
       (`CrossDomainInterlock.countermodel_drop_k41_dictionary`)
    4. `countermodel_d_no_premise_p_burgers_collapse_unconditional`
       (`Interlock.countermodel_d_no_premise_p_burgers_collapse`)
    5. `cut_clock_omega_nine_fourths_unconditional`
       (`Interlock.cut_clock_omega_nine_fourths_iff` and the `ω`-exponent leg of
       `CrossDomainInterlock.k41_root_fluid_horizon_interlock_bundle`)

Because `openai/math` fixes Lean `v4.34.1` (`fixedToolchain := true`) while `lean/mathlib` targets Lean
`v4.36.0` (blocking direct imports at `lean/mathlib/Whole/ZeitlinSide.lean:144`), the nine-fourths premise
and interface declarations are restated verbatim in `OmegaBridge/Discharge.lean` and checked for syntactic
identity against `lean/mathlib/` by [`check_sync.py`](check_sync.py).

The same squeeze shape appears in the Riemann hypothesis proof ([`../rh-bridge`](../rh-bridge/README.md)). Each proof
has to produce both of its inequalities on its own: the shared shape gives no implication between the two results.
Every bridge theorem, and every upstream result it calls, depends only on `propext`, `Classical.choice` and
`Quot.sound`.

## A direct application to the resolved Fourier vertex

[ResolvedSide.lean](ResolvedSide.lean) imports the actual
[Whole.RecordMatch](../mathlib/Whole/RecordMatch.lean) module without
importing the Zeitlin files. It checks the rank definitions by reduction
and supplies the rank exponent in the three-dimensional recovery theorem.
The [reader guide](../../docs/RESOLVED_SIDE.md) describes the K41 input
and the freedom of the encoders.

With the upstream dependencies built, run
`python3 lean/omega-bridge/check_resolved.py /path/to/openai-math`
from the repository root. This separate check accepts the original pin
above and the December revision
`0a7d702ba75db81ba09de7600adeefcd637588c1`. The two revisions have
identical MatrixExponent and SpectralBooks source trees, Lean version and
Lake manifest. The check compiles the local sources in a temporary
directory and audits both new declarations.

## Build and verify

```sh
# 1. Verify syntactic identity of all restated nine-fourths definitions against lean/mathlib/
python3 lean/omega-bridge/check_sync.py

# 2. Build and audit OmegaBridge against the pinned openai/math checkout (Lean 4.34.1)
git clone https://github.com/openai/math && cd math && git checkout 231fff3d84657fd4e36282e32c099d048bbe6b68 && cd lean
cp -R /path/to/nine-fourths/lean/omega-bridge/OmegaBridge /path/to/nine-fourths/lean/omega-bridge/OmegaBridge.lean .
printf '\nlean_lib OmegaBridge where\n  globs := #[`OmegaBridge, `OmegaBridge.+]\n' >> lakefile.lean
lake exe cache get
lake build OmegaBridge
lake env lean OmegaBridge/Audit.lean
lake env leanchecker --fresh OmegaBridge.Discharge
```

This accompanies the cycle's arithmetic in *Pulses of dimensional expansion and collapse* (submitted to
*BioSystems*, 5 December 2026); the bridge postdates the submission.
