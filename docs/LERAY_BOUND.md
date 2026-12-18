# Leray's lower bound

Leray (1934, *Acta Math.* 63:193, §34) proved that a smooth solution of the three-dimensional Navier–Stokes equations that first loses regularity at `T` obeys

    ‖u(t)‖_∞ ≥ c √(ν / (T − t))    for 0 ≤ t < T,

with `c > 0` universal. `LerayRegistration` takes this bound as the field `LerayBlowup.leray`, and `EmergentNavierStokes.navierStokes_emergent_global` takes it as the hypothesis `hLeray`. The modules under `lean/mathlib/Unification/Leray/` derive it.

For a forced solution whose force has compact spatial support, uniformly in time (`Solution.CompactForce`), nothing is assumed beyond the solution class, that condition on the data `f`, and blowup. OpenAI's force, compactly supported in space-time, is in this class. The continuation argument (A), the heat-kernel bounds (B1), the Duhamel formula (B2), the Oseen bound (B3), the bootstrap (B4) and the force bound are all proved. `leray_lower_bound_forced_unconditional` gives `√(c₀ν/(T − t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)`, `c₀ = 1/(256·1800)`, and `navierStokes_emergent_global_forced` is the emergent-time theorem for these solutions. The class is inhabited by a non-zero solution (`exists_forced_solution`), so these are not statements about an empty class.

For an unforced solution (`f = 0`) the same holds on all of `[0, T)` with `c = 1/(480√2)` (`leray_lower_bound_unconditional`, `navierStokes_emergent_global_unconditional`). **Restriction:** the unforced class is expected to contain only `u = 0`, so these two may be vacuous; see "Limits" below. They are kept as a step.

Every theorem below depends only on `propext`, `Classical.choice` and `Quot.sound`.

## The argument

1. **(A) Continuation.** Suppose that from any time `t₀` and any level `B ≥ M(t₀)`, `M(t) = ‖u(t)‖_∞` stays at most `2B` for a time `c₀ ν / B²`. If `M(t₀)² (T − t₀) < c₀ ν`, one level covers all of `[t₀, T)`. Then `M` stays bounded and the solution does not blow up at `T`. Hence `M(t₀) ≥ √(c₀ ν / (T − t₀))`.
2. **(B4) Bootstrap.** The doubling estimate in (A) follows from the integral inequality

       M(t) ≤ M(t₀) + F (t − t₀) + (C/√ν) ∫_{t₀}^t M(s)² (t − s)^{-1/2} ds.        (★)

   Let `s★` be the first time with `M = 2B`. Before `s★`, `M < 2B`, so (★) gives `M(s★) ≤ B + B/2 + (C/√ν) · 4B² · 2√(s★ − t₀) < 2B` once `B² (s★ − t₀) < c₀ ν` with `c₀ = 1/(256 C²)`. The force term is at most `B/2` once `B³ ≥ 2 F c₀ ν`.
3. **(B1) Heat kernel.** `G_s(z) = (4πs)^{-3/2} exp(−‖z‖²/(4s))` has unit mass, so convolution with it is an `L∞` contraction. Its gradient has `L¹` norm at most `2√2/√s`.
4. **(B3) Oseen bound.** With `P = I − ∇Δ⁻¹∇·` and `Δ⁻¹ e^{τΔ} = −∫_τ^∞ e^{σΔ} dσ`, the nonlinear term is

       e^{τΔ} P ∇·(v⊗v) = Σₖ ∂ₖG_τ ∗ (vⱼvₖ) + ∫_τ^∞ Σₗₖ ∂ⱼ∂ₗ∂ₖG_σ ∗ (vₗvₖ) dσ.

   The first kernel has `L¹` norm `≲ τ^{-1/2}`. The second has `L¹` norm `≲ σ^{-3/2}`, and `∫_τ^∞ σ^{-3/2} dσ = 2τ^{-1/2}`. So `‖e^{τΔ}P∇·(v⊗v)‖_∞ ≤ 30√2 τ^{-1/2} ‖v‖_∞²`. This route needs no closed form for the Oseen kernel and no error function.
5. **(B2) Duhamel formula.** `u(t) = e^{ν(t−t₀)Δ} u(t₀) − ∫_{t₀}^t O_{ν(t−s)}[u(s)] ds + ∫_{t₀}^t Φ(ν(t−s), s) ds`, with `O_τ` the operator of step 4 and `Φ` the force term (`Φ = 0` when `f = 0`). With (B1) and (B3) it gives (★) with `C = 30√2`. The proof has four steps.
   - (i) Fix `t` and `x`. Then `Ψ(s) = ∫ G_{ν(t−s)}(x − y) u(s, y) dy` has `Ψ'(s) = ∫ G (∂ₛu − νΔu)`. Differentiating the kernel gives `−ν ∂_σG = −ν ΔG`, and two integrations by parts move `Δ` onto `u`. All boundary terms vanish because `u(s)` has compact support.
   - (ii) With `∇·u = 0`, `(u·∇)u = Σₖ ∂ₖ(uₖ u)`. Moving `∂ₖ` onto `G` gives the transport term of `O_τ`.
   - (iii) The pressure. With `f = 0`, the equation gives `∇p = −∂ₛu − (u·∇)u + νΔu`. This vanishes off the support set `K`, so `∇p(s)` has compact support and no decay hypothesis on `p` is needed. Write `h(σ) = G_σ ∗ ∇p`. Then `h(τ) = −∫_τ^∞ h'(σ) dσ` because `h(σ) → 0`. Pair `h'(σ) = ΔG_σ ∗ ∇p` with a vector `w`. Move one derivative onto `∂_w p`, use the symmetry of the Hessian of `p`, and move `∂_w` back. This gives `∇(∂_w G_σ) ∗ ∇p`. Substitute the equation. The `∂ₛu` term is the time derivative of `∇(∂_w G) ∗ u = (∂_w G) ∗ ∇·u = 0`. The `Δu` term moves onto the kernel and becomes a divergence, so it vanishes. The `(u·∇)u` term gives `−∂³G_σ ∗ (u ⊗ u)`. So `G_τ ∗ ∇p` is the pressure part `∫_τ^∞ ∂³G_σ ∗ (u ⊗ u) dσ` of `O_τ`.
   - (iii′) The pressure with a force of compact spatial support `L`. Off `K ∪ L` the equation gives `∇p = 0`, so `∇p(s)` again has compact support. In the pairing of step (iii), `∇p = f − (∂ₛu + (u·∇)u − νΔu)`. The velocity terms are as before; the force adds `∫ ∇(∂_w G_σ)(x − y) · f(s, y) dy = ⟨G_σ ∗ ∇(∇·f), w⟩` (two integrations by parts). So `G_τ ∗ ∇p = (pressure part of O_τ) − ∫_τ^∞ G_σ ∗ ∇(∇·f) dσ`, and the force term of the Duhamel formula is `e^{τΔ} f + ∫_τ^∞ e^{σΔ} ∇(∇·f) dσ = e^{τΔ} P f`. The velocity has cancelled. Its sup norm is at most `‖f‖_∞ + ∫_0^∞ min(A, (4πσ)^{-3/2} B) dσ`, with `A = sup ‖∇(∇·f)‖` and `B` its `L¹` norm. Both are uniform in `s ∈ (0, T)` because `f` is smooth on the compact set `[0, T] × L`.
   - (iv) The rescaled form `Ψ(s) = ∫ G_1(w) u(s, x − √(ν(t − s)) w) dw` is continuous on the closed interval `[t₀, t]` and equals `u(t, x)` at `s = t`. The fundamental theorem of calculus applies directly, with no limit `ε → 0`. The integrand is a derivative, hence measurable, and the Oseen bound dominates it by `C (t − s)^{-1/2}`.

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
| `HeatCalculus` | `dir_comm`, `heatKernelTime_eq_laplacian` | Directional derivatives of a `C^∞` function commute; `∂_σG_σ = Σᵢ ∂ᵢ∂ᵢG_σ` |
| `HeatCalculus` | `conv_ibp` | `A ∈ C¹`, `W ∈ C¹` with compact support ⟹ `∫ A(x−y) ∂_vW(y) dy = ∫ ∂_vA(x−y) W(y) dy` |
| `HeatCalculus` | `hasDerivAt_integral_bilin` | Differentiation under the integral of `s ↦ ∫ B(k(s,y), w(s,y)) dy` when `w(s)` vanishes off one compact set |
| `HeatCalculus` | `heatConv_eq_scaled`, `tendsto_heatConv_atTop` | `∫ G_τ(x−y) g(y) dy = ∫ G_1(w) g(x − √τ w) dw`; `G_σ ∗ g → 0` as `σ → ∞` for integrable `g` |
| `KernelIdentities` | `conv_fderiv_eq_div` | `∫ ∇φ(x−y)·V(y) dy = ∫ φ(x−y) ∇·V(y) dy` for `V ∈ C¹` with compact support |
| `KernelIdentities` | `conv_transport` | Divergence-free `v` ⟹ `∫ G_τ(x−y) (v·∇)v(y) dy` is the transport part of `oseenOp τ v` |
| `KernelIdentities` | `conv_laplacian_eq_zero`, `conv_advection` | Divergence-free `v` ⟹ `∫ ∇φ(x−y)·Δv(y) dy = 0` and `∫ ∇φ(x−y)·(v·∇)v(y) dy = ∫ D²φ(x−y)[v, v] dy` |
| `SolutionCalculus` | `hasDerivAt_ut`, `ut_eq_zero`, `gradient_p_eq` | `∂ₛu` exists and is continuous on `(0, T) × ℝ³`, vanishes off `K`; `∇p = f − ∂ₛu − (u·∇)u + νΔu` |
| `Pressure` | `hasCompactSupport_gradient_p` | `f = 0` ⟹ `∇p(s)` has compact support for `s ∈ (0, T)` |
| `Pressure` | `heatConv_gradient_p` | `f = 0`, `s ∈ (0, T)`, `τ > 0` ⟹ `∫ G_τ(x−y) ∇p(s, y) dy = ∫_τ^∞ ∫ pressureIntegrand σ (x−y) (u(s, y)) dy dσ` |
| `DuhamelProof` | `Solution.hasDerivAt_heatConv_u` | `f = 0` ⟹ `d/ds ∫ G_{ν(t−s)}(x−y) u(s, y) dy = −oseenOp (ν(t−s)) (u(s)) x` for `t₀ < s < t` |
| `DuhamelProof` | `Solution.duhamel_formula_unforced` | `f = 0`, `0 ≤ t₀ < t < T` ⟹ `u(t, x) = ∫ G_{ν(t−t₀)}(x−y) u(t₀, y) dy − ∫_{t₀}^t oseenOp (ν(t−s)) (u(s)) x ds` |
| `DuhamelProof` | `Solution.duhamelOfUnforced` | `f = 0` ⟹ `Duhamel S` with `Φ = 0`, `F = 0` |
| `DuhamelProof` | `leray_lower_bound_unconditional` | `f = 0` and blowup ⟹ `(1/(480√2)) √(ν/(T−t)) ≤ ‖u(t)‖_∞` for every `t ∈ [0, T)` |
| `OseenContinuity` | `FieldFamily.continuousAt_oseenOp` | For a field family continuous on `I × ℝ³`, zero off a compact set and bounded, `s ↦ oseenOp (τ(s)) (v(s)) x` is continuous where `τ` is continuous and positive |
| `DuhamelForced` | `Solution.forceTerm_eq_zero_of_unforced` | `f = 0`, `s ∈ (0, T)`, `τ > 0` ⟹ `forceTerm τ s x = 0` |
| `DuhamelForced` | `Solution.duhamel_formula_forced`, `Solution.duhamel` | `ForceBound` ⟹ the Duhamel formula with `Φ = forceTerm`, as `Duhamel S` |
| `DuhamelForced` | `leray_lower_bound_forced` | `ForceBound` and blowup ⟹ `√(c₀ν/(T−t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)` |
| `Emergent` | `Solution.lerayBlowupUnforced`, `navierStokes_emergent_global_unconditional` | An unforced `Solution` that blows up at `T` is a `LerayBlowup`; `navierStokes_emergent_global` for it with no analytic hypothesis (restriction: the unforced class is expected to be `{u = 0}`) |
| `ForceRegularity` | `Solution.compactForce_of_hasCompactSupport` | `f` compactly supported on `ℝ × ℝ³` (OpenAI's class) ⟹ `CompactForce` |
| `ForceRegularity` | `Solution.exists_bound_forceGradDiv` | `CompactForce` ⟹ `‖∇(∇·f)(s, y)‖ ≤ A` for all `s ∈ (0, T)`, `y`, and it vanishes off `L` |
| `ForceBound` | `Solution.heatConv_gradient_p_deriv_forced` | `CompactForce`, `σ > 0` ⟹ `∫ ∂_σG_σ(x−y) ∇p(s,y) dy = ∫ G_σ(x−y) ∇(∇·f)(s,y) dy − ∫ pressureIntegrand σ (x−y) (u(s,y)) dy` |
| `ForceBound` | `Solution.heatConv_gradient_p_forced` | `CompactForce`, `τ > 0` ⟹ `G_τ ∗ ∇p(s) = ∫_τ^∞ (pressure) dσ − ∫_τ^∞ G_σ ∗ ∇(∇·f)(s) dσ` |
| `ForceBound` | `Solution.forceTerm_eq` | `CompactForce` ⟹ `forceTerm τ s x = ∫ G_τ(x−y) f(s,y) dy + ∫_τ^∞ ∫ G_σ(x−y) ∇(∇·f)(s,y) dy dσ` (`= e^{τΔ} P f(s)`) |
| `ForceBound` | `Solution.forceBound_of_compactForce` | `CompactForce` ⟹ `ForceBound` |
| `ForceBound` | `leray_lower_bound_forced_unconditional`, `leray_lower_bound_of_hasCompactSupport` | `CompactForce` (or a space-time compact force) and blowup ⟹ `√(c₀ν/(T−t)) ≤ ‖u(t)‖_∞` on some `[t₁, T)` |
| `EmergentForced` | `EmergentNavierStokes.navierStokes_emergent_global_of_eventually` | `navierStokes_emergent_global` with Leray's bound only on some `[t₁, T)` |
| `EmergentForced` | `navierStokes_emergent_global_forced`, `navierStokes_emergent_global_of_hasCompactSupport` | The emergent-time theorem for a `Solution` with compact force that blows up at `T`; no analytic hypothesis |
| `ForcedExample` | `exists_forced_solution` | For `ν, T > 0` there is a `Solution ν T` with `CompactForce` and `u ≢ 0` (stationary, `p = 0`, `f` the residual; it does not blow up) |

## The solution class

`Leray.Solution ν T` holds a velocity `u`, a pressure `p` and a force `f` on `[0, T) × ℝ³`:

- `u` and `p` are jointly `C^∞` on `[0, T) × ℝ³`; `f` is `C^∞` and bounded. The forced theorems add `CompactForce`: one compact set `L` holds the support of every `f(s)`, `0 < s < T`.
- They satisfy `∂ₜu + (u·∇)u − νΔu + ∇p = f` for `0 < t < T`, and `∇·u = 0`.
- One compact set contains the support of every slice `u(t)`.

This follows the class of OpenAI's September 2026 construction, with three changes. The singular time is `T` instead of `1`. The force may be any smooth bounded field. The energy, zero-initial-data and pressure-support conditions are dropped, because no proof uses them. Blowup means that `‖u(t)‖_∞` is unbounded on every `[t₀, T)` (`UnboundedNear`).

## What is assumed

For forced solutions: the solution class, `CompactForce` (a condition on the data `f`), and blowup (`UnboundedNear S.speed T`). For unforced solutions: the class, `f = 0`, and blowup.

`Solution.ForceBound S`, that `‖forceTerm τ s x‖ ≤ F` for `τ > 0` and `s ∈ (0, T)`, is a theorem under `CompactForce` (`forceBound_of_compactForce`). It stays a named structure so that `leray_lower_bound_forced` can be used for any force for which it is known. The force term is

    forceTerm τ s x = ∫ G_τ(x − y) (f − ∇p)(s, y) dy + ∫_τ^∞ ∫ pressureIntegrand σ (x − y) (u(s, y)) dy dσ.

Both terms are defined with no decay hypothesis on `p`. Outside `K` the equation gives `∇p = f`, so `f − ∇p = ∂ₛu + (u·∇)u − νΔu` has compact support. In the standard theory, `∇p` splits into the pressure `∇p_u` of `u` and the gradient part `Q f` of the force. Then the first term is `e^{τΔ}(P f − ∇p_u)` and the second is `e^{τΔ}∇p_u`, so `forceTerm τ s = e^{τΔ} P f(s)`, the heat-propagated projected force. For a compact force Lean proves this identification in the form `forceTerm τ s = e^{τΔ} f(s) + ∫_τ^∞ e^{σΔ} ∇(∇·f(s)) dσ` (`forceTerm_eq`), with no decay hypothesis on `p` and no uniqueness theorem for the pressure: both pieces of `∇p` are handled at once, because `∇p(s)` itself has compact support. Read off the definition alone, `ForceBound` is not automatic, because `f − ∇p` contains `∂ₛu` and `Δu`, which can grow as `t → T`; `forceTerm_eq` shows that growth cancels against the pressure part. The bound is uniform up to `T` from the data, not from the equation: it uses only `f` on `[0, T] × L`.

The force term is set to `0` at `s = 0`, where the equation is not imposed (`Solution.forceTerm₀`); this changes no Duhamel integral.

The weaker layers `Duhamel` and `MildOseen` remain as hypothesis structures. Every unforced `Solution` satisfies `Duhamel`, and so does every forced one with compact force.

## Limits

- The class requires one compact set to contain the support of every slice `u(t)`, `0 ≤ t < T`. That is the class of OpenAI's construction. It is what makes `∇p(s)` compactly supported, and it lets the pressure step avoid any decay hypothesis on `p`.
- **The unforced class is expected to be trivial.** If `f = 0` and `u(t)` vanishes off `K` for every `t ∈ [0, T)`, the vorticity `ω = ∇×u` vanishes on the open set `ℝ³ ∖ K`. It solves the linear parabolic system `∂ₜω + (u·∇)ω − (ω·∇)u = νΔω` with smooth coefficients, so unique continuation for parabolic equations (Saut and Scheurer, *J. Differential Equations* 66 (1987) 118) gives `ω = 0`. A divergence-free, curl-free, compactly supported field is harmonic and zero. So `leray_lower_bound_unconditional` and `navierStokes_emergent_global_unconditional` are expected to be vacuous. This is not formalised. With a force the argument fails, because `∇×f` enters the vorticity equation as a source; `exists_forced_solution` exhibits a non-zero member. That member is stationary and does not blow up: it shows the class is not empty, not that it contains a blowup. A blowup in the class is the content of OpenAI's construction, which is not formalised here.
- `oseenOp` is defined by its kernel formula. The pressure step proves that, for a solution slice, `G_τ ∗ ∇p` equals its pressure part. The identity `oseenOp = e^{τΔ} P ∇·(v ⊗ v)` for an arbitrary field `v` is not stated.
- The forced bound holds on some `[t₁, T)`, not on all of `[0, T)`: before `t₁` the force can hold the speed down, and `u` may vanish. The forced emergent-time theorem therefore goes through `navierStokes_emergent_global_of_eventually`, where the registrar's count diverges because its rate on `[t₁, T)` is that of a `LerayBlowup` started at `t₁`.

## What remains

- Formalise the unique-continuation argument above, to replace the restriction on the unforced theorems by a theorem (`Solution.Unforced → u = 0`).
- `ForceBound` for forces without compact spatial support (bounded `f` with bounded derivatives). There `∇p(s)` need not decay, and the split `∇p = ∇p_u + Qf` needs a uniqueness theorem for the pressure (Liouville for a harmonic gradient).
- Make the force-bound constant explicit in `‖f‖_{W^{2,∞}}` and `|L|`.

## Sources

The heat kernel definition and its derivative formula are ported from OpenAI's Navier–Stokes formalisation, `NavierStokes/R3/HeatKernel.lean` (Apache License 2.0); the file header of `Leray/HeatKernel.lean` credits it. The solution class follows its `NavierStokes/R3/ProblemStatement.lean`. The proof of (B2) and of the force bound (`HeatCalculus`, `KernelIdentities`, `SolutionCalculus`, `Pressure`, `DuhamelProof`, `OseenContinuity`, `DuhamelForced`, `ForceRegularity`, `ForceBound`, `EmergentForced`, `ForcedExample`) is new and ports nothing. Leray's argument follows Robinson, Sadowski and Silva, "Lower bounds on blow up solutions of the three-dimensional Navier–Stokes equations in homogeneous Sobolev spaces", *J. Math. Phys.* 53:115618 (2012).

Related: `docs/EMERGENT_NAVIER_STOKES.md`, `docs/METATIME_BLOWUP.md`.
