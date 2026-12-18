# Navier–Stokes in emergent time

Every Navier–Stokes blowup theorem is posed with time as a primitive parameter on `ℝ³ × [0, ∞)`. That includes Fefferman's Clay statements (C) and (D) and OpenAI's September 2026 construction. In this programme time is not given; it is the count of registered events, and the rate of registration depends on the state. `Unification/EmergentNavierStokes.lean` writes the equations in that time and proves that the blowing-up history is global there.

## The equation

Let `u` solve the clocked equation `du/dt = F(u)` on `[0, T★)`. Let registered time advance at the rate `w(u) > 0` that a registrar must write to follow the state, so `τ(t) = ∫₀ᵗ w(u(s)) ds`. In `τ` the same history obeys

    dv/dτ = F(v) / w(v).

Premise P fixes the clock: resolving the box of side `L` down to the viscous scale `ν/‖u‖_∞` costs `κ (L ‖u‖_∞ / ν)³` writes per unit time, plus a floor `w₀ > 0`.

## What Lean proves

| Name | Statement |
| --- | --- |
| `regTime_hasDerivAt`, `regTime_strictMonoOn` | Registered time advances at the clock rate and strictly increases with coordinate time |
| `regTime_surj` | If registered time diverges at `T★`, every registered time `τ ≥ 0` is reached before `T★` |
| `sigma_strictMonoOn`, `sigma_hasDerivAt` | The change of clock `σ` from registered to coordinate time is strictly increasing with derivative `1/w(u(σ τ))` |
| `emergent_global` | For any vector field `F` on a normed space, if registered time diverges then `v = u ∘ σ` solves `dv/dτ = F(v)/w(v)` for every `τ > 0`, and `σ` maps `[0, ∞)` strictly increasingly onto `[0, T★)` |
| `navierStokes_emergent_global` | Under the Premise P clock, Leray's lower bound `‖u(t)‖ ≥ A (T★ − t)^{-1/2}` makes registered time diverge, so every such solution is a global solution of the emergent-time equation |

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Premises

- `F` is arbitrary. Navier–Stokes enters only through Leray's lower bound, a 1934 theorem stated here as a hypothesis on `‖u(t)‖`; it is derived in `Unification/Leray/` (next item). With `E` given the sup norm, `‖u‖` is `‖u‖_∞`.
- `Leray.navierStokes_emergent_global_unconditional` removes that hypothesis for an unforced smooth solution with compact support uniform in time: Leray's bound is proved there, including the Duhamel formula, the Oseen bound and the pressure step, and the only premises are the solution class, `f = 0` and blowup. `Leray.navierStokes_emergent_global_of_duhamel` is the earlier form, which takes the Duhamel formula (`Leray.Duhamel`) as a hypothesis. See `docs/LERAY_BOUND.md`.
- `F` is arbitrary. Navier–Stokes enters only through Leray's lower bound, a 1934 theorem stated here as a hypothesis on `‖u(t)‖`, since it is not yet formalised. With `E` given the sup norm, `‖u‖` is `‖u‖_∞`.
- `Leray.navierStokes_emergent_global_of_duhamel` replaces that hypothesis with the Duhamel formula (`Leray.Duhamel`) for a smooth compactly supported solution, from which Leray's bound is proved. The Oseen bound and the rest of Leray's argument are proved. See `docs/LERAY_BOUND.md`.
- Premise P is the programme's physical input: a registrar must resolve the flow down to the viscous scale.

## Reading

A finite-time blowup is a property of the clocked equation. In the time the programme admits, the same history is a global solution, defined for every registered time. Near the singular instant the emergent velocity is the clocked velocity divided by a rate that grows like `‖v‖³`, so the flow never reaches the coordinate instant `T★`. The clocked solution remains correct inside its own frame, which is why OpenAI's Lean proof stands as mathematics. What the programme denies is that its time parameter is physical time.

For OpenAI's actual flow the Leray hypothesis is not needed: `docs/OPENAI_NAVIER_STOKES_BRIDGE.md` proves, on Lean 4.34 against OpenAI's library, that its speed at the origin is `j (1 − t)^{-(1/2+h)}` and that the flow is global in emergent time unconditionally.

Related: `docs/METATIME_BLOWUP.md` (registration demand, degrees of freedom, hand-over to the prime-oscillator sector).
