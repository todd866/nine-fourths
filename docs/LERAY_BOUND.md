# Leray's lower bound

Leray (1934, *Acta Math.* 63:193, §34) proved that a smooth solution of the three-dimensional Navier–Stokes equations that first loses regularity at `T` obeys

    ‖u(t)‖_∞ ≥ c √(ν / (T − t))    for 0 ≤ t < T,

with `c > 0` universal. `LerayRegistration` takes this bound as the field `LerayBlowup.leray`, and `EmergentNavierStokes.navierStokes_emergent_global` takes it as the hypothesis `hLeray`. The modules under `lean/mathlib/Unification/Leray/` derive it.

Some of the analysis is proved and some is assumed. The assumed part is one named hypothesis structure, `MildOseen`: the Duhamel formula and the Oseen-kernel bound. It is a structure, not an axiom. Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

## The argument

1. **(A) Continuation.** Suppose that from any time `t₀` and any level `B ≥ M(t₀)`, `M(t) = ‖u(t)‖_∞` stays at most `2B` for a time `c₀ ν / B²`. If `M(t₀)² (T − t₀) < c₀ ν`, a single level then covers all of `[t₀, T)`, so `M` stays bounded and the solution does not blow up at `T`. Hence `M(t₀) ≥ √(c₀ ν / (T − t₀))`.
2. **(B4) Bootstrap.** The doubling estimate in (A) follows from the integral inequality

       M(t) ≤ M(t₀) + F (t − t₀) + (C/√ν) ∫_{t₀}^t M(s)² (t − s)^{-1/2} ds.        (★)

   Let `s★` be the first time with `M = 2B`. Before `s★`, `M < 2B`, so (★) gives `M(s★) ≤ B + B/2 + (C/√ν) · 4B² · 2√(s★ − t₀) < 2B` once `B² (s★ − t₀) < c₀ ν` with `c₀ = 1/(256 C²)`. The force term is at most `B/2` once `B³ ≥ 2 F c₀ ν`.
3. **(B1) Heat kernel.** `G_s(z) = (4πs)^{-3/2} exp(−‖z‖²/(4s))` has unit mass, so convolution with it is an `L∞` contraction. Its gradient has `L¹` norm at most `2√2/√s`.
4. **(B2) Duhamel formula and (B3) Oseen bound.** These are assumed, as `MildOseen`. The Duhamel formula is `u(t) = e^{ν(t−t₀)Δ} u(t₀) − ∫ e^{ν(t−s)Δ} P∇·(u⊗u)(s) ds + ∫ e^{ν(t−s)Δ} P f(s) ds`. The Oseen bound is `‖e^{τΔ} P ∇·(v⊗v)‖_∞ ≤ C τ^{-1/2} ‖v‖_∞²`. Together with (B1), they give (★).

## What Lean proves

| Module | Name | Statement |
| --- | --- | --- |
| `Reduction` | `lower_bound_of_doubling` | Doubling estimate with floor `B★`, and `M` unbounded near `T` ⟹ `√(c₀ν/(T−t₀)) ≤ M t₀` wherever `B★²(T−t₀) < c₀ν` |
| `Reduction` | `lower_bound_of_doubling_all` | The same on all of `[0, T)` when the estimate holds for every floor `B★ > 0` |
| `Bootstrap` | `doubling_of_integralBound` | (★) with `M ≥ 0` continuous ⟹ the doubling estimate, `c₀ = 1/(256C²)`, for every floor with `2Fc₀ν ≤ B★³` |
| `Bootstrap` | `leray_of_integralBound` | (★) and `M` unbounded near `T` ⟹ `∃ t₁ < T, ∀ t ∈ [t₁, T), √(c₀ν/(T−t)) ≤ M t` |
| `Bootstrap` | `leray_of_integralBound_unforced` | With `F = 0`: the bound on all of `[0, T)` |
| `HeatKernel` | `integral_heatKernel` | `∫ G_s = 1` for `s > 0` |
| `HeatKernel` | `norm_heatConv_le` | `‖g‖ ≤ K` everywhere ⟹ `‖∫ G_s(x−y) g(y) dy‖ ≤ K` |
| `HeatKernel` | `integral_norm_fderiv_heatKernel_le` | `∫ ‖∇G_s‖ ≤ 2√2/√s` |
| `HeatKernel` | `norm_gradConv_le` | `‖F‖ ≤ K` ⟹ `‖∫ ∇G_s(x−y) F(y) dy‖ ≤ 2√2 K/√s` (the Oseen bound without the projector `P`) |
| `Solution` | `speed_continuousOn` | For the solution class, `t ↦ ‖u(t)‖_∞` is continuous on `[0, T)` |
| `Mild` | `integralBound_of_mild` | `MildOseen` ⟹ (★) for `M = ‖u(·)‖_∞` |
| `Mild` | `leray_lower_bound` | `MildOseen` and `‖u(t)‖_∞` unbounded as `t → T⁻` ⟹ `√(c₀ν/(T−t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)` |
| `Mild` | `leray_lower_bound_unforced` | With force bound `F = 0`: `(1/(16C)) √(ν/(T−t)) ≤ ‖u(t)‖_∞` for every `t ∈ [0, T)` |
| `Emergent` | `Solution.lerayBlowup` | Such a solution is a `LerayRegistration.LerayBlowup` with `A = √(c₀ν)`. Leray's field is now proved from `MildOseen` |
| `Emergent` | `navierStokes_emergent_global_of_mild` | `navierStokes_emergent_global` with `hLeray` replaced by `MildOseen` (with `F = 0`) and blowup of a `Solution` whose peak speed is the clocked state norm |

## The solution class

`Leray.Solution ν T` holds a velocity `u`, a pressure `p` and a force `f` on `[0, T) × ℝ³`. The velocity and pressure are jointly `C^∞` on `[0, T) × ℝ³`. The force is `C^∞` and bounded. The fields satisfy `∂ₜu + (u·∇)u − νΔu + ∇p = f` for `0 < t < T` and `∇·u = 0`. One compact set contains the support of every slice `u(t)`. This is the class of OpenAI's September 2026 construction, with the singular time `T` in place of `1`, the force allowed to be any smooth bounded field, and the energy, zero-initial-data and pressure-support conditions dropped (they are not used). Blowup means that `‖u(t)‖_∞` is unbounded on every `[t₀, T)` (`UnboundedNear`).

## What is assumed

`MildOseen S` is the hypothesis for steps (B2) and (B3). It has three parts:

- `oseen_bound`: an operator `O` with `‖O τ v‖_∞ ≤ C τ^{-1/2} ‖v‖_∞²` for `τ > 0` (B3).
- `force_bound`: a force term `Φ` with `‖Φ τ s‖_∞ ≤ F` (`e^{τΔ} P f(s)`).
- `duhamel`: for `0 ≤ t₀ < t < T`, `u(t, x) = (G_{ν(t−t₀)} ∗ u(t₀))(x) − ∫_{t₀}^t O(ν(t−s), u(s))(x) ds + ∫_{t₀}^t Φ(ν(t−s), s)(x) ds` (B2).

The operators `O` and `Φ` are data, so `MildOseen` asserts that the Duhamel remainder splits into a part with the Oseen bound and a part with the force bound. In the true theorem, `O` is convolution with the gradient of the Oseen kernel, the kernel of `e^{τΔ}P`, and `C` is universal. Two limits apply:

- The Navier–Stokes equations in `Solution` are not used directly. They enter only through `MildOseen`, which (B2) would derive from them.
- For a general bounded force, `P f` need not be bounded in `L∞`, so `force_bound` can fail. It holds for the compactly supported forces of OpenAI's class. With `f = 0`, `Φ = 0` and `F = 0` are admissible once (B2) is proved. Until then the unforced theorems take `H.F = 0` as a hypothesis.

## What remains

- **(B2)** Show that a solution in the class satisfies the Duhamel formula. Differentiate `s ↦ e^{ν(t−s)Δ} u(s)`, use the equation, move derivatives onto the kernel by integrating by parts (compact support makes this legitimate), and remove the pressure with `P`. Alternatively, keep the pressure and bound `∇p` through the Poisson equation `−Δp = ∂ᵢ∂ⱼ(uᵢuⱼ) − ∇·f`.
- **(B3)** Bound the Oseen kernel. The kernel of `∂ₖ e^{sΔ} P` satisfies `|K(x, s)| ≤ C (|x| + √s)^{-4}`, so its `L¹` norm is `C' s^{-1/2}`. In closed form, `e^{sΔ}P` has kernel `δⱼₗ G_s − ∂ⱼ∂ₗ Φ_s`, where `Φ_s(r) = −erf(r/(2√s)) / (4πr)` is the Newton potential of `G_s`. The bound without the projector, `‖e^{sΔ}∇·F‖_∞ ≤ 2√2 ‖F‖_∞/√s` for each component, is already proved (`norm_gradConv_le`).
- Then construct `MildOseen` for every `Solution` (with `F = 0` when `f = 0`). `Solution.lerayBlowup` and `navierStokes_emergent_global_of_mild` then hold with no hypothesis beyond blowup.

## Sources

The heat kernel definition and its derivative formula are ported from OpenAI's Navier–Stokes formalisation, `NavierStokes/R3/HeatKernel.lean` (Apache License 2.0), and the file header of `Leray/HeatKernel.lean` says so. The solution class follows its `NavierStokes/R3/ProblemStatement.lean`. Leray's argument follows Robinson, Sadowski and Silva, "Lower bounds on blow up solutions of the three-dimensional Navier–Stokes equations in homogeneous Sobolev spaces", *J. Math. Phys.* 53:115618 (2012).

Related: `docs/EMERGENT_NAVIER_STOKES.md`, `docs/METATIME_BLOWUP.md`.
