import Unification.Leray.Reduction
import Unification.Leray.Bootstrap
import Unification.Leray.HeatKernel
import Unification.Leray.Solution
import Unification.Leray.Mild
import Unification.Leray.Oseen
import Unification.Leray.Duhamel
import Unification.Leray.HeatCalculus
import Unification.Leray.KernelIdentities
import Unification.Leray.SolutionCalculus
import Unification.Leray.Pressure
import Unification.Leray.DuhamelProof
import Unification.Leray.OseenContinuity
import Unification.Leray.DuhamelForced
import Unification.Leray.Emergent
import Unification.Leray.ForceRegularity
import Unification.Leray.ForceBound
import Unification.Leray.EmergentForced
import Unification.Leray.ForcedExample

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
6. `Unification.Leray.Oseen` — (B3) the Oseen operator written through heat-kernel
   derivatives, and `‖O_τ[v]‖_∞ ≤ 30√2 τ^{-1/2} ‖v‖_∞²`. Proved.
7. `Unification.Leray.Duhamel` — (B2) the Duhamel formula with that operator as the hypothesis
   structure `Duhamel`; Leray's bound proved from it, with `c = 1/(480√2)` when unforced.
8. `Unification.Leray.HeatCalculus`, `KernelIdentities`, `SolutionCalculus`, `Pressure`,
   `DuhamelProof` — (B2) proved for unforced solutions: `Solution.duhamelOfUnforced` constructs
   `Duhamel S` with `Φ = 0`, and `leray_lower_bound_unconditional` needs only blowup. The
   unforced class is expected to be `{u = 0}` (unique continuation), so this is a step, not the
   result.
9. `Unification.Leray.OseenContinuity`, `DuhamelForced` — continuity of `oseenOp` in time
   along a solution, and (B2) for forced solutions: `Solution.duhamel` constructs `Duhamel S`
   with `Φ = Solution.forceTerm` from the named hypothesis `Solution.ForceBound`, a uniform
   bound on that term; `leray_lower_bound_forced`.
10. `Unification.Leray.Emergent` — `LerayRegistration.LerayBlowup` and
   `navierStokes_emergent_global` with Leray's bound derived from `MildOseen` or `Duhamel`, and
   `navierStokes_emergent_global_unconditional` for unforced solutions with no analytic
   hypothesis.
11. `Unification.Leray.ForceRegularity`, `ForceBound` — for a force with compact spatial
   support (`Solution.CompactForce`; OpenAI's space-time compact force is one), the force term is
   `e^{τΔ} f + ∫_τ^∞ e^{σΔ} ∇(∇·f) dσ = e^{τΔ} P f` (`Solution.forceTerm_eq`), bounded up to `T`
   (`Solution.forceBound_of_compactForce`); `leray_lower_bound_forced_unconditional`.
12. `Unification.Leray.EmergentForced` — `navierStokes_emergent_global_forced`: forced blowup is
   global in the registrar's count, with hypotheses on the force and blowup only.
13. `Unification.Leray.ForcedExample` — `exists_forced_solution`: the forced class contains a
   non-zero (stationary, non-blowing-up) solution.

See `docs/LERAY_BOUND.md`.
-/
