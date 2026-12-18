# Leray's lower bound

Leray (1934, *Acta Math.* 63:193, §34) proved that a smooth solution of the three-dimensional Navier–Stokes equations that first loses regularity at `T` obeys

    ‖u(t)‖_∞ ≥ c √(ν / (T − t))    for 0 ≤ t < T,

with `c > 0` universal. `LerayRegistration` takes this bound as the field `LerayBlowup.leray`, and `EmergentNavierStokes.navierStokes_emergent_global` takes it as the hypothesis `hLeray`. The modules under `lean/mathlib/Unification/Leray/` derive it.

One step is still assumed: the Duhamel formula (B2). It enters as the named hypothesis structure `Duhamel`, not as an axiom. The continuation argument (A), the bootstrap (B4), the heat-kernel bounds (B1) and the Oseen bound (B3) are proved. Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

## The argument

1. **(A) Continuation.** Suppose that from any time `t₀` and any level `B ≥ M(t₀)`, `M(t) = ‖u(t)‖_∞` stays at most `2B` for a time `c₀ ν / B²`. If `M(t₀)² (T − t₀) < c₀ ν`, one level covers all of `[t₀, T)`. Then `M` stays bounded and the solution does not blow up at `T`. Hence `M(t₀) ≥ √(c₀ ν / (T − t₀))`.
2. **(B4) Bootstrap.** The doubling estimate in (A) follows from the integral inequality

       M(t) ≤ M(t₀) + F (t − t₀) + (C/√ν) ∫_{t₀}^t M(s)² (t − s)^{-1/2} ds.        (★)

   Let `s★` be the first time with `M = 2B`. Before `s★`, `M < 2B`, so (★) gives `M(s★) ≤ B + B/2 + (C/√ν) · 4B² · 2√(s★ − t₀) < 2B` once `B² (s★ − t₀) < c₀ ν` with `c₀ = 1/(256 C²)`. The force term is at most `B/2` once `B³ ≥ 2 F c₀ ν`.
3. **(B1) Heat kernel.** `G_s(z) = (4πs)^{-3/2} exp(−‖z‖²/(4s))` has unit mass, so convolution with it is an `L∞` contraction. Its gradient has `L¹` norm at most `2√2/√s`.
4. **(B3) Oseen bound.** With `P = I − ∇Δ⁻¹∇·` and `Δ⁻¹ e^{τΔ} = −∫_τ^∞ e^{σΔ} dσ`, the nonlinear term is

       e^{τΔ} P ∇·(v⊗v) = Σₖ ∂ₖG_τ ∗ (vⱼvₖ) + ∫_τ^∞ Σₗₖ ∂ⱼ∂ₗ∂ₖG_σ ∗ (vₗvₖ) dσ.

   The first kernel has `L¹` norm `≲ τ^{-1/2}`. The second has `L¹` norm `≲ σ^{-3/2}`, and `∫_τ^∞ σ^{-3/2} dσ = 2τ^{-1/2}`. So `‖e^{τΔ}P∇·(v⊗v)‖_∞ ≤ 30√2 τ^{-1/2} ‖v‖_∞²`. This route needs no closed form for the Oseen kernel and no error function.
5. **(B2) Duhamel formula.** This step is assumed. It states `u(t) = e^{ν(t−t₀)Δ} u(t₀) − ∫_{t₀}^t O_{ν(t−s)}[u(s)] ds + ∫_{t₀}^t e^{ν(t−s)Δ} P f(s) ds`, with `O_τ` the operator of step 4. With (B1) and (B3) it gives (★) with `C = 30√2`.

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
| `HeatKernel` | `norm_gradConv_le` | `‖F‖ ≤ K` ⟹ `‖∫ ∇G_s(x−y) F(y) dy‖ ≤ 2√2 K/√s` |
| `Oseen` | `transportIntegrand_eq`, `pressureIntegrand_eq` | The two integrands of `oseenOp` are `(∇G_τ(z)·v) v` and the third derivative `D³G_σ(z)[v, v, ·]` |
| `Oseen` | `norm_oseenOp_le` | `‖v‖ ≤ K` everywhere, `τ > 0` ⟹ `‖oseenOp τ v x‖ ≤ 30√2 τ^{-1/2} K²` |
| `Solution` | `speed_continuousOn` | For the solution class, `t ↦ ‖u(t)‖_∞` is continuous on `[0, T)` |
| `Mild` | `integralBound_of_mild` | `MildOseen` ⟹ (★) for `M = ‖u(·)‖_∞` |
| `Mild` | `leray_lower_bound`, `leray_lower_bound_unforced` | `MildOseen` and blowup ⟹ Leray's bound near `T`; with `F = 0`, `(1/(16C)) √(ν/(T−t)) ≤ ‖u(t)‖_∞` on `[0, T)` |
| `Duhamel` | `Duhamel.toMildOseen` | The Duhamel formula with `oseenOp` gives `MildOseen` with `C = 30√2` |
| `Duhamel` | `leray_lower_bound_of_duhamel` | `Duhamel` and `‖u(t)‖_∞` unbounded as `t → T⁻` ⟹ `√(c₀ν/(T−t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`, `c₀ = 1/(256·1800)` |
| `Duhamel` | `leray_lower_bound_of_duhamel_unforced` | With force bound `F = 0`: `(1/(480√2)) √(ν/(T−t)) ≤ ‖u(t)‖_∞` for every `t ∈ [0, T)` |
| `Emergent` | `Solution.lerayBlowup`, `Solution.lerayBlowupOfDuhamel` | Such a solution is a `LerayRegistration.LerayBlowup` with `U = ‖u(·)‖_∞`. Leray's field is proved, not assumed |
| `Emergent` | `navierStokes_emergent_global_of_duhamel` | `navierStokes_emergent_global` with `hLeray` replaced by `Duhamel` (with `F = 0`) and blowup of a `Solution` whose peak speed is the clocked state norm |

## The solution class

`Leray.Solution ν T` holds a velocity `u`, a pressure `p` and a force `f` on `[0, T) × ℝ³`:

- `u` and `p` are jointly `C^∞` on `[0, T) × ℝ³`; `f` is `C^∞` and bounded.
- They satisfy `∂ₜu + (u·∇)u − νΔu + ∇p = f` for `0 < t < T`, and `∇·u = 0`.
- One compact set contains the support of every slice `u(t)`.

This follows the class of OpenAI's September 2026 construction, with three changes. The singular time is `T` instead of `1`. The force may be any smooth bounded field. The energy, zero-initial-data and pressure-support conditions are dropped, because no proof uses them. Blowup means that `‖u(t)‖_∞` is unbounded on every `[t₀, T)` (`UnboundedNear`).

## What is assumed

`Duhamel S` is the hypothesis for step (B2). It has two parts:

- `force_bound`: a force term `Φ` (the role of `e^{τΔ} P f(s)`) with `‖Φ τ s‖_∞ ≤ F`.
- `duhamel`: for `0 ≤ t₀ < t < T`, `u(t, x) = (G_{ν(t−t₀)} ∗ u(t₀))(x) − ∫_{t₀}^t oseenOp (ν(t−s)) u(s) x ds + ∫_{t₀}^t Φ(ν(t−s), s)(x) ds`.

`oseenOp` is a fixed, explicit operator. `Φ` is data, so `Duhamel` asserts that once the free heat flow and the Oseen term are subtracted, the remainder is a time integral of terms bounded by `F`. The earlier and weaker `MildOseen` also leaves the operator `O` and the constant `C` free, and assumes the Oseen bound. `Duhamel.toMildOseen` discharges that bound.

Three limits apply:

- The Navier–Stokes equations in `Solution` are not used directly. They enter only through `Duhamel`, which (B2) would derive from them.
- `oseenOp` is defined by its kernel formula. The theorems `transportIntegrand_eq` and `pressureIntegrand_eq` show that the integrands are the stated heat-kernel derivatives. That the operator equals `e^{τΔ} P ∇·(v⊗v)` is part of (B2): the derivatives move from `v⊗v` onto the kernel, and the `σ`-integral represents `Δ⁻¹`.
- For a general bounded force, `P f` need not be bounded in `L∞`, so `force_bound` can fail. It holds for the compactly supported forces of OpenAI's class. With `f = 0`, `Φ = 0` and `F = 0` would be admissible once (B2) is proved. Until then the unforced theorems take `D.F = 0` as a hypothesis.

## What remains

(B2): show that every `Solution` satisfies `Duhamel`. The steps are:

1. Prove `∂_σ G_σ = ΔG_σ`, and differentiate `s ↦ ∫ G_{ν(t−s)}(x−y) u(s, y) dy` under the integral. Compact support gives the domination.
2. Substitute the equation for `∂ₛu` and integrate by parts in `y` to move `∇·(u⊗u)`, `Δu` and `∇p` onto the kernel. Mathlib has `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`.
3. Remove the pressure. Taking the divergence of the equation gives `Δp = ∇·f − ∂ᵢ∂ⱼ(uᵢuⱼ)`. Then `G_τ ∗ ∇p = −∫_τ^∞ ∇G_σ ∗ Δp dσ`, which needs `G_σ ∗ p → 0` as `σ → ∞` (true for decaying `p`, for example the compactly supported pressure of OpenAI's class). This produces the `σ`-integral in `oseenOp` and the force term `Φ`.
4. Integrate in `s` from `t₀` to `t`, and take the limit `s → t` using `G_τ ∗ g → g` as `τ → 0` for continuous compactly supported `g`.

With (B2) done, `leray_lower_bound_of_duhamel_unforced` and `navierStokes_emergent_global_of_duhamel` hold for every unforced `Solution` with no hypothesis beyond blowup. Steps 1, 2 and 4 are standard. Step 3 needs the most new machinery.

## Sources

The heat kernel definition and its derivative formula are ported from OpenAI's Navier–Stokes formalisation, `NavierStokes/R3/HeatKernel.lean` (Apache License 2.0); the file header of `Leray/HeatKernel.lean` credits it. The solution class follows its `NavierStokes/R3/ProblemStatement.lean`. Leray's argument follows Robinson, Sadowski and Silva, "Lower bounds on blow up solutions of the three-dimensional Navier–Stokes equations in homogeneous Sobolev spaces", *J. Math. Phys.* 53:115618 (2012).

Related: `docs/EMERGENT_NAVIER_STOKES.md`, `docs/METATIME_BLOWUP.md`.
