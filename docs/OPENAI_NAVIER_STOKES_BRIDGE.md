# OpenAI's Navier–Stokes blowup in emergent time

OpenAI's Lean repository [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler) at commit `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538` proves Fefferman's Clay statements (C) and (D). The relevant theorems are `NavierStokes.Comparator.navier_stokes_breakdown_R3` and `..._periodic`. The repository uses Lean `v4.34.0-rc2` and Mathlib `85e3a25e`, and is licensed Apache 2.0. For every viscosity `ν > 0` it gives smooth, decaying data for which no global smooth solution exists. Their witness is an explicit flow that blows up at a finite coordinate time.

`external/openai-navier-stokes/` is a separate Lake project on Lean 4.34. It imports OpenAI's library at that commit and proves that **this specific flow is a global solution of the Navier–Stokes equation written in emergent time**. Unlike `lean/mathlib/Unification/EmergentNavierStokes.lean`, it needs no Leray hypothesis. OpenAI's construction already contains the blowup rate needed for the result, and the bridge extracts it.

## What is proved

The objects are OpenAI's compact whole-space flow `(u, p, f)`. They are extracted from `ActualCandidateAssembly.selected_witness` exactly as `R3CompactCandidate.selected_compact_candidate` does, and satisfy `R3CompactCandidate.Properties u p f`. That means: smooth on `[0, 1) × ℝ³`, supported in a fixed compact set, zero at `t = 0`, divergence-free, solving the viscosity-one Navier–Stokes equation on `(0, 1)`, with unbounded speed as `t → 1⁻`.

For viscosity `ν`, OpenAI's statement (C) uses the force `fν = rescaledForce ν f`, that is `fν(t, x) = ν² f(ν t, x)`. The matching flow is `uν(t, x) = ν u(ν t, x)` on `[0, 1/ν)` (`rescale ν ν u`), with pressure `pν = rescale (ν²) ν p`.

| Lean name | Statement |
| --- | --- |
| `EmergentTime.sigma_bijective` | Let `w` be continuous and positive on `[0, T)`, and suppose `∫₀ᵗ w → ∞` as `t → T⁻`. Then the inverse `σ` of `t ↦ ∫₀ᵗ w` maps `[0, ∞)` strictly increasingly onto `[0, T)`, with `σ 0 = 0` and `σ' = 1/w(σ)` |
| `EmergentTime.emergent_pointwise` | If `∂ₜ u(t, x) = G(t, x)` on `(0, T)`, then `∂_τ u(σ τ, x) = G(σ τ, x)/w(σ τ)` for all `τ > 0` and all `x` |
| `EmergentTime.cube_clock_diverges` | The Premise P clock `w = κ (L M/ν)³ + w₀` has `∫₀ᵗ w → ∞` whenever `M(t) ≥ A (T − t)^{-α}` on a final interval, with `α ≥ 1/3` |
| `Flow.speed_continuousOn` | For a compactly supported field that is continuous on `[0, T) × ℝ³`, the peak speed `M(t) = sup_x ‖u(t, x)‖` is continuous on `[0, T)` |
| `Flow.rescaled_equation` | `uν` solves the viscosity-`ν` equation `∂ₜ uν = −(uν·∇)uν + νΔuν − ∇pν + fν` on `(0, 1/ν) × ℝ³` |
| `Flow.openai_flow_emergent` | For every `ν > 0`, the statement-(C) data admit no global smooth finite-energy solution. Under any power lower bound `M(t) ≥ A(1/ν − t)^{-α}` near `1/ν` with `α ≥ 1/3`, the flow `uν` is global in emergent time |
| `Flow.openai_flow_emergent_leray` | The same, under Leray's bound `A (1/ν − t)^{-1/2} ≤ M(t)` on `[0, 1/ν)` |
| `Rate.selected_compact_candidate_origin` | Near `t = 1`, `u(t, 0) = j (1 − t)^{-(1/2 + h)} e₃` with `0 < j` and `0 < h ≤ 1/1000` |
| `Rate.selected_compact_candidate_rate` | `c (1 − t)^{-β} ≤ ‖u(t, 0)‖` on some `[t₀, 1)`, with `c > 0` and `β > 1/2` |
| `Unconditional.openai_flow_emergent_unconditional` | **For every `ν > 0` and every Premise P clock** (`κ, L, w₀ > 0`), `σ` is a strictly increasing bijection `[0, ∞) → [0, 1/ν)`. Along it, `uν(σ τ, x)` solves `∂_τ = (−(uν·∇)uν + νΔuν − ∇pν + fν)(σ τ, x) / w(σ τ)` for every `τ > 0` and every `x`. The same data admit no global smooth finite-energy solution (statement (C)) |
| `Unconditional.openai_emergent_solution` | The same in closed form for `v = uν ∘ σ`, `q = pν ∘ σ`, `g = fν ∘ σ`: `∂_τ v = (−(v·∇)v + νΔv − ∇q + g) / (κ (L sup_y ‖v(τ, y)‖/ν)³ + w₀)` for all `τ > 0`, with `v(0, ·) = 0` and `div v = 0` for `τ ≥ 0` |

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The check script audits each one.

### The rate

OpenAI only states that the speed of the flow is unbounded (`SpeedUnboundedAtOne`). The construction proves more. For `t ≥ 3/4` the time switch equals 1 (`TimeLocalization.activatedVelocity_eq_late`). Near the origin the spatial cutoff equals 1 (`MixedPeriodicAssembly.cutVelocity_eventuallyEq`). As `t → 1⁻`, the diagonal sum agrees with the slow base at the origin (`GermCandidateAssembly.origin_eventually_base`). On the axis, the slow base has the closed form `((1 − t)^{-(1/2+h)} j) e₃` (`FinalSlowBase.origin`). This gives the exact speed `‖u(t, 0)‖ = j (1 − t)^{-(1/2+h)}`, faster than Leray's `(1 − t)^{-1/2}`. Then `3(1/2 + h) > 1`, so `∫ w` diverges. The constants `j` and `h` come from a `Classical.choice` of profile (`FinalSlowBase.actualProfile`), so they are not numerals. Their signs and the bound `h ≤ 1/1000` are proved.

## OpenAI declarations used

`R3CompactCandidate.Properties`, `R3CompactCandidate.of_localized_fields`, `ActualCandidateAssembly.selected_witness`, `GermCandidateAssembly.origin_eventually_base`, `FinalSlowBase.origin`, `TimeLocalization.activatedVelocity_eq_late`, `MixedPeriodicAssembly.cutVelocity_eventuallyEq`, `SpatialLocalization.zero_mem_plateau`, `compact_candidate_excludes_global_solution`, `ComparatorBridge.normalized_solution_Rn`, `ComparatorBridge.rescale_*`, `CompactSpatialForceDecay.forceConditionDecay`, `ProblemStatement.unbounded_speed_excludes_uniform_bound`, and the comparator definitions `Comparator.NavierStokesExistenceAndSmoothnessRn`, `ForceConditionDecay` and `InitialVelocityConditionDecay`. The statement-(C) data are written as `(fun _ => 0, toComparator (rescaledForce ν f))`. These are the data that `navier_stokes_breakdown_R3` uses internally through `option_C_of_compact_candidate`.

## What is assumed

- **Premise P** fixes the clock: `w(t) = κ (L sup_x ‖uν(t, x)‖ / ν)³ + w₀`, with `κ, L, w₀ > 0` free. This is the programme's physical input, not a theorem.
- The emergent-time equation is the pointwise time reparametrisation of the classical equation. Spatial operators act on `v(τ, ·) = uν(σ τ, ·)`, so they are unchanged.
- The flow enters every statement through an existential `∃ u p f`, because OpenAI's `selected_witness` is a theorem and its witness has no name. In each proof the witness is the term that `selected_compact_candidate` extracts. The statements also pin it down: it satisfies `R3CompactCandidate.Properties`, and its force is the one for which statement (C) has no global solution.
- Nothing else is assumed. The Leray hypothesis in `Flow.openai_flow_emergent_leray` is superseded by `Unconditional`.

The theorem does not contradict OpenAI's result. Their flow still blows up at the coordinate time `1/ν`, and statement (C) still holds. What changes is the time parameter: with time counted by Premise P registrations, the same history is defined for every `τ ∈ [0, ∞)`.

## Building

The project lives in `external/openai-navier-stokes/`. It contains `lean-toolchain`, `lakefile.toml` (requiring `NavierStokesAndEuler` from git at `8937a8f4`), `lake-manifest.json` and the sources `OpenAIBridge/*.lean`.

From scratch (fetches OpenAI's repository and Mathlib, downloads the Mathlib cache, then compiles about 600 of OpenAI's modules):

```sh
tools/check-openai-bridge.sh
# equivalently: cd external/openai-navier-stokes && lake exe cache get && lake build
```

Against an already built copy of OpenAI's project (its `.lake` holding the built packages):

```sh
OPENAI_NS_PREBUILT=/path/to/NavierStokesAndEuler tools/check-openai-bridge.sh
```

This builds in a scratch directory (`$XDG_STATE_HOME/openai-bridge-check`, or set `OPENAI_BRIDGE_SCRATCH`) with a path require and `srcDir` pointing at the committed sources. It neither edits the committed lakefile nor writes into the prebuilt copy's sources.

The script fails if the build fails or if any audited theorem uses an axiom beyond the standard three. `lean/mathlib` is untouched. The bridge does not build on Lean 4.36, and nine-fourths' `verify.sh` does not include it.

Related: `docs/EMERGENT_NAVIER_STOKES.md` (the abstract theorem on Lean 4.36), `docs/METATIME_BLOWUP.md`.
