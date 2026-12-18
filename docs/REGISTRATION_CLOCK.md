# One registration clock, four limits

`Unification/RegistrationClock.lean` puts quantum mechanics, thermodynamics, static general relativity and the emergent-time Navier–Stokes equation on one clock. The clock is not given. It is the count of registration events made by local systems, each at its own temperature. The module proves that this one count is the modular parameter of the local Gibbs state (QM), carries Landauer's heat and the arrow of time (thermodynamics), and is the uniform Killing clock of a static field, with proper time as its local reading (GR). It also shows that a Navier–Stokes registration rate is the same kind of count.

## The clock

At each place `x` a registering system sits in a bath at temperature `T(x) > 0`, inverse temperature `β(x) = 1/(k_B T(x))`. The clock advances by **ticks**. A tick is one write-and-reset cycle of a one-bit memory cell in that bath (`Landauer.BitRegistrationCycle`). The structure `RegistrationClock` holds `ħ`, `k_B`, the field `T` and the sequence of cycles at each place.

| Quantity | Definition |
| --- | --- |
| `tickDuration x` | `ħ β(x) = ħ / (k_B T(x))`: proper time of one tick |
| `tickRate x` | `k_B T(x) / ħ`: ticks per unit proper time |
| `ticks x τ` | `τ / (ħ β(x))`: ticks counted over proper time `τ`; by definition `ThermalTime.modularTime ħ β(x) τ` |
| `properTimeOfTicks x s` | `s · ħ β(x)` |
| `tickHeat x i`, `heat x n` | heat of the `i`-th tick, and of the first `n` ticks |
| `registrar x` | the ticks at `x` as a `Registration.Registrar ℕ` |

## Premises

These are interpretations. The module takes them as definitions and does not derive them.

1. **A tick is a registration event.** Registered time at `x` is the number of one-bit write-and-reset cycles completed there.
2. **A tick lasts one thermal time.** Its duration in local proper time is `ħβ(x)`. That is Kim's evolution time `ħβθ` at `θ = 1` (`MarkovTick`) and the Connes–Rovelli thermal time of one unit of modular parameter.
3. **Thermal time is physical time.** The modular parameter of a state is read as elapsed time. This is the Connes–Rovelli hypothesis. In finite dimension the identity behind it is a theorem (`ModularTime.modular_flow_is_time_evolution`). Reading it as *the* time is a premise.
4. **Equilibrium.** Each place carries one Gibbs temperature, and the QM statement is about a Gibbs state `e^{−β(x)E}/Z`.
5. **Static field.** The GR statements take a lapse `N > 0` with `dτ = N dt`, and Tolman–Ehrenfest equilibrium `T(x) N(x) = T∞` (`StaticRegistrationClock`).

The second law enters only through the Clausius field of `Landauer.ThermodynamicProcess`, inside each cycle.

## The four limits

| Limit | Theorem | What it says | What it assumes | Source |
| --- | --- | --- | --- | --- |
| QM | `qm_limit`, `qm_limit_ticks`, `gibbs_stationary` | For `ρ = e^{−βE}/Z`, the modular flow at parameter `−s` is `A ↦ e^{itE/ħ} A e^{−itE/ħ}` at `t = ħβs`, the proper time of `s` ticks. Evolution over proper time `τ` is the modular flow at minus the tick count `τ/(ħβ)`. The Gibbs state is stationary. | Gibbs state of a finite-dimensional Hamiltonian (any `E`; Hermitian is not needed for the identity). Premises 2–3. | Connes–Rovelli 1994; Kim 2026 |
| QM, `ħ` explicit | `modularFlow_rescale` | `ModularTime` works with `ħ = 1`. The flow computed there for `(E/ħ, ħβ)` is the modular flow of the same density matrix `e^{−βE}/Z`. | none | — |
| Thermo | `tickHeat_ge`, `heat_ge` | Every tick delivers at least `k_B T ln 2`; `n` ticks at least `n k_B T ln 2`. | Second law (Clausius) in each cycle | Landauer 1961 |
| Thermo: arrow | `heat_strictMono`, `heatAlong_strictMono`, `properTimeOfTicks_strictMono` | Heat delivered is strictly increasing in the tick count, at one place or along any sequence of places. | as above | Landauer 1961 |
| Thermo: stretch | `heatAlong_ge` | Along ticks at places `p 0, p 1, …`, heat is at least `k_B ln 2 · Σ T(p i)`. | as above | Landauer 1961 |
| Thermo: action per tick | `landauer_action_per_tick`, `tickAction_ge`, `minAction_along`, `actionAlong_ge`, `heat_mul_tickDuration_ge` | The Landauer minimum times the tick duration is exactly `k_B T ln 2 · ħβ = ħ ln 2`, at every place. Along any `n` ticks, `Σ Q_i δτ_i ≥ n ħ ln 2`. | as above, premise 2 | Landauer 1961; Connes–Rovelli 1994 |
| Thermo: attained | `saturatingCycle_totalHeat`, `saturating_heat` | A cycle with free copy and reset at exactly `k_B T ln 2` exists, so the bound is sharp and the structures are inhabited. | none | Bennett 1982 |
| GR | `ticks_properTime`, `ticks_uniform` | With `T N = T∞`, the ticks counted over the proper time `N(x) t` of Killing time `t` are `k_B T∞ t / ħ` at every place. | Static field, Tolman–Ehrenfest | Tolman–Ehrenfest 1930; Rovelli–Smerlak 2011 |
| GR: local reading | `properTime_eq_local_reading` | Proper time at `x` is the local tick duration `ħβ(x)` times the global tick count. | as above | Rovelli–Smerlak 2011 |
| GR: dilation is tick rate | `uniform_iff_tolman`, `tickRate_eq_div_lapse`, `tickRate_eq_localTemperature`, `properTime_ratio` | For any registration clock and any lapse, the tick counts over one Killing interval agree everywhere exactly when `T · N` is constant. The tick rate per proper time is `k_B T∞ / (ħ N)`, which is `ThermalTime.localTemperature / ħ`. `dτ = N dt` is the statement that the local tick rate varies as `1/N`. | Lapse only (the equivalence); static field (the rest) | Tolman–Ehrenfest 1930; Rovelli–Smerlak 2011 |
| GR: mass and energy set the rate | `tickRate_deeper`, `temperature_deeper`, `schwarzschild_tickRate_strictAnti` | Where the lapse is smaller the local registration rate `k_B T/ħ` is higher. Outside a Schwarzschild mass it rises strictly toward the horizon. | Static field; Schwarzschild lapse `√(1 − r_s/r)` for the last | Tolman–Ehrenfest 1930 |
| NS | `ThermalRegistrar.toClock`, `toClock_ofClock`, `registration_emergent_global` | A registrar following the state `u` at temperature `T(u)` ticks at `k_B T(u)/ħ` per coordinate time. That is an `EmergentNavierStokes.Clock`, so `emergent_global` applies. Every such clock arises this way, at `T(u) = ħ w(u)/k_B`. | Equilibrium at each state; divergence of registered time | Kim 2026 |
| NS: ceiling | `tickRate_ceiling` | A registrar at temperature `T` whose ticks last at least `ħβ` ticks at most `k_B T/ħ` per unit time, the thermal bandwidth. | Premise 2 as a lower bound on tick duration | Kim 2026 |
| Capstone | `registration_clock_bridge` | In a static field at Tolman equilibrium: the global count `k_B T∞ t/ħ` is, at every place and up to the sign convention, the modular parameter whose flow is evolution over the local proper time `N(x) t`; each tick costs `k_B T ln 2`, heat is strictly increasing and the action per tick is `ħ ln 2`; the count is uniform and proper time is its local reading; a thermal registrar whose ticks diverge makes a clocked solution global. | All of the above | all |

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## On "ħ ln 2 per unit thermal time"

What is uniform across places is the action per tick. The minimum heat of a tick, `k_B T(x) ln 2`, changes from place to place. So does the tick duration `ħβ(x)`. Their product is `ħ ln 2` everywhere (`landauer_action_per_tick`). Equivalently, the minimum heat per tick is `ħ ln 2` times the tick rate `k_B T/ħ`, and the minimum dissipated power is `ħ ln 2 · (k_B T/ħ)²`. Measured per tick, the price of registration is one fixed quantum of action, `ħ ln 2`, wherever the clock sits. Measured per unit proper time, it is not uniform: deeper in a gravitational field the clock ticks faster and each tick costs more.

## Conventions

- Signs. `qm_limit` uses the usual modular sign: `σ_{−s}` is evolution forward by `ħβs`. Connes and Rovelli reverse the sign (their footnote 3), so in their convention the tick count and the modular parameter are equal, not opposite.
- Units. `ħ` and `k_B` are explicit and positive. `ThermalTime` sets `k_B = 1`; `tickRate_eq_localTemperature` converts. `thermalTickRate kB T ħ` is the same expression as `thermalBandwidth` on the `reversible-handover` branch, which is not yet on `main`.

## What is not claimed

- **No Einstein equations.** The GR limit is kinematic: a given static lapse and Tolman–Ehrenfest equilibrium. The dynamical step, deriving the field equations from registration by a Jacobson-type argument (horizon heat balance), remains a **CONJECTURE**, labelled as such in `Unification/MeasuredSpacetime.lean`. Nothing here strengthens it.
- **No non-equilibrium.** Each place has one Gibbs temperature. A registrar out of equilibrium, a time-dependent field, or a moving clock whose ticks are not at Tolman equilibrium is outside the statements. `heatAlong_ge` and `actionAlong_ge` allow a sequence of places but still assume each tick is at its place's equilibrium temperature.
- **No infinite-dimensional modular theory.** The QM identity is the finite-dimensional one of `ModularTime`. The type III setting where the thermal-time hypothesis was stated is not formalised.
- **Readings are readings.** That a tick is a registration event, that it lasts `ħβ`, and that thermal time is physical time are premises.

## References

- A. Connes and C. Rovelli, "Von Neumann algebra automorphisms and time-thermodynamics relation in generally covariant quantum theories", *Classical and Quantum Gravity* **11** (1994) 2899–2917, [doi:10.1088/0264-9381/11/12/007](https://doi.org/10.1088/0264-9381/11/12/007).
- C. Rovelli and M. Smerlak, "Thermal time and Tolman–Ehrenfest effect: 'temperature as the speed of time'", *Classical and Quantum Gravity* **28** (2011) 075007, [arXiv:1005.2985](https://arxiv.org/abs/1005.2985).
- R. C. Tolman and P. Ehrenfest, "Temperature equilibrium in a static gravitational field", *Physical Review* **36** (1930) 1791–1798, [doi:10.1103/PhysRev.36.1791](https://doi.org/10.1103/PhysRev.36.1791).
- R. Landauer, "Irreversibility and heat generation in the computing process", *IBM Journal of Research and Development* **5** (1961) 183–191.
- C. H. Bennett, "The thermodynamics of computation — a review", *International Journal of Theoretical Physics* **21** (1982) 905–940.
- I. Kim, "Global Markov property of quantum Gibbs states", December 2026 (`hexagonmath:2612.03328`); see [GLOBAL_MARKOV.md](GLOBAL_MARKOV.md).

Related: [THERMAL_TIME.md](THERMAL_TIME.md), [GLOBAL_MARKOV.md](GLOBAL_MARKOV.md), [EMERGENT_NAVIER_STOKES.md](EMERGENT_NAVIER_STOKES.md), [GRAVITY_WRITES.md](GRAVITY_WRITES.md), [JACOBSON.md](JACOBSON.md).

## How to check it

From `lean/mathlib`, build `Unification.RegistrationClock`. The module ends with a `#print axioms` line for each of its 47 theorems. It is imported by `Unification.lean`, so `./verify.sh` audits it.

## The places as a family of clocks

Each place keeps its own count, and none is given over all of them ([REGISTRATION_CORE.md](REGISTRATION_CORE.md)). `placeCount` is the count at one place as a `RegistrationCore.TickCount`, with Killing time as the label of the history. `places_share` proves that the counts at any two places in a static field share a clock, at the ratio of their redshifted temperatures `T·N`. `static_places_share` proves that at Tolman–Ehrenfest equilibrium the ratio is one, so the whole static field is a single class of `sharedClock_equivalence`. Gravitational time dilation is then the difference between that shared count and each place's own proper time.
