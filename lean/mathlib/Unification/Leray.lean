import Unification.Leray.Reduction
import Unification.Leray.Bootstrap
import Unification.Leray.HeatKernel
import Unification.Leray.Solution
import Unification.Leray.Mild
import Unification.Leray.Emergent

/-!
# Leray's lower bound for the three-dimensional Navier–Stokes equations

Aggregates the modules toward Leray's 1934 bound `‖u(t)‖_∞ ≥ c √(ν / (T − t))` for a smooth
solution that loses regularity at `T`:

1. `Unification.Leray.Reduction` — (A) the continuation argument: a short-time doubling
   estimate gives the bound. Proved.
2. `Unification.Leray.Bootstrap` — (B4) the mild integral inequality gives the doubling
   estimate, with `c₀ = 1/(256 C²)`. Proved.
3. `Unification.Leray.HeatKernel` — (B1) the heat kernel on ℝ³: unit mass, `L∞` contraction,
   `∫ ‖∇G_s‖ ≤ 2√2 / √s`. Proved.
4. `Unification.Leray.Solution` — the solution class (smooth, compact support uniform in time)
   and continuity of `‖u(t)‖_∞`. Proved.
5. `Unification.Leray.Mild` — (B2) the Duhamel formula and (B3) the Oseen bound as the named
   hypothesis `MildOseen`; Leray's bound proved from it.
6. `Unification.Leray.Emergent` — `LerayRegistration.LerayBlowup` and
   `navierStokes_emergent_global` with Leray's bound derived from `MildOseen`.

See `docs/LERAY_BOUND.md`.
-/
