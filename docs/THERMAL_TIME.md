# Thermal time and the Tolman–Ehrenfest law

This note describes `Unification/ThermalTime.lean`, a small module that states the thermal-time reading of the Tolman–Ehrenfest law and checks its arithmetic in Lean 4 with Mathlib.

The law itself is old and ordinary thermodynamics: a gas in equilibrium in a gravitational field is not at one temperature. It is hotter lower down, and `T · √(g₀₀)` is the same at every height (Tolman 1934; Tolman and Ehrenfest 1930). What is newer is the reading. Connes and Rovelli (1994) propose that a system's statistical state fixes its time flow. Rovelli and Smerlak (2011) apply that proposal and get the law with almost no machinery: the local temperature is the rate at which thermal time passes per unit of proper time, so temperature is the speed of time.

## The idea in plain words

A clock at rest in a static gravitational field runs slow compared with a clock far from the mass. A light signal climbing out is redshifted. If the same physical process is a clock, and it runs slow for a distant observer, then whatever rate the process has is tied to the time it keeps.

Rovelli and Smerlak put this the other way round. Start from a state of equilibrium, `e^(−βH)`, where `H` is the Hamiltonian for the time of the static observer. The proposal of Connes and Rovelli says the state has a time flow of its own, its thermal time, and for a Gibbs state that flow is the ordinary Hamiltonian flow with its parameter rescaled by `β`. An observer keeping proper time does not see the same rescaling everywhere, because proper time and the time of the static observer are in the ratio of the lapse `N = √(g₀₀)`. So the local rate of thermal time per unit proper time is `T∞ / N`, with `T∞ = 1/β` the rate on the Killing clock. Call that rate the local temperature and the law follows: `T∞ / N` times `N` is `T∞`, a constant.

## References

The three identifiers below were resolved against registry records on 4 December 2026. The book was not checked.

- R. C. Tolman and P. Ehrenfest, "Temperature equilibrium in a static gravitational field", *Physical Review* **36** (1930) 1791–1798, [doi:10.1103/PhysRev.36.1791](https://doi.org/10.1103/PhysRev.36.1791). The DOI record was read back: title, authors, volume, pages and date as given.
- R. C. Tolman, *Relativity, Thermodynamics and Cosmology* (Oxford University Press, 1934). Standard source for the law in this form. Not checked for this note.
- A. Connes and C. Rovelli, "Von Neumann algebra automorphisms and time-thermodynamics relation in generally covariant quantum theories", *Classical and Quantum Gravity* **11** (1994) 2899–2917, [doi:10.1088/0264-9381/11/12/007](https://doi.org/10.1088/0264-9381/11/12/007). The DOI record was read back: title, authors, volume, issue and pages as given.
- C. Rovelli and M. Smerlak, "Thermal time and Tolman–Ehrenfest effect: 'temperature as the speed of time'", *Classical and Quantum Gravity* **28** (2011) 075007, [arXiv:1005.2985](https://arxiv.org/abs/1005.2985), [doi:10.1088/0264-9381/28/7/075007](https://doi.org/10.1088/0264-9381/28/7/075007). The arXiv record gives the journal reference and DOI. The DOI record gives the pages as the article number `075007`.

## What is taken from the literature

None of the following is proved in Lean. Each is a definition or an input, and the module says so where it is used.

1. **The thermal time hypothesis.** The time flow of a system in a state `ρ` is the modular flow of `ρ`. This is a hypothesis about where time comes from, put forward by Connes and Rovelli for generally covariant quantum theories. It is not established physics.
2. **Thermal time of a Gibbs state.** For `ρ = e^(−βH)/Z` the modular flow is the Hamiltonian flow with a rescaled parameter. Rovelli and Smerlak state it in their equation (5), in the classical Poisson-bracket form, with `ħ = 1`: the flow of `−ln ρ` is `(1/kT)` times the flow of `H`. In the quantum form with `ħ` written out, the Killing time `t` is `ħ β θ` for the modular parameter `θ`, with the sign convention of Connes and Rovelli (see Conventions below). The module takes this as its definition of modular time and does not construct a modular operator.
3. **Static spacetime as a lapse.** A static metric has Killing time `t` and proper time `τ` with `dτ = N dt`, `N = √(g₀₀) > 0`. The module uses only this, as a function `N` on a set of points. There is no metric, no Killing equation and no Einstein equation in the module.
4. **Local temperature as a rate.** Rovelli and Smerlak's equation (8): the local temperature is the rate of thermal time per unit proper time. This is the module's definition of `localTemperature`.
5. **The Unruh temperature of the Rindler state.** The Gibbs state of the Rindler wedge at boost `κ` has `1/β = ħκ/(2π)`. This comes from `Unification/Unruh.lean`, where it is an equivalence under the supplied `RindlerModeReading`, not a derivation from a field.
6. **Surface gravity as a boost.** The Schwarzschild horizon has surface gravity `c⁴/(4GM)`, and the temperature at infinity is the Unruh temperature of the boost `c³/(4GM)`, divided by `k_B`. The identity of the resulting temperature with the Hawking temperature is checked in Lean. That the horizon radiates at that temperature, and that its surface gravity is that number, are inputs.

## Conventions

- `k_B = 1`, as in `Unification/Unruh.lean`, `Unification/Landauer.lean` and `Unification/Chain.lean`. The Gibbs weights there have exponent `−β ħ ω`, so `β` is an inverse temperature and `1/β = ħκ/(2π)` for the Unruh state.
- Two time parameters appear, and they differ by `ħ`. The modular parameter `θ` satisfies `t = ħ β θ`. That sign is a convention, and it is not the usual one. The modular group is normally defined with the opposite sign of `t`. Connes and Rovelli reverse it (their footnote 3) so that the flow runs with Hamiltonian time, and the relation above is in their convention. In the usual sign the same modular parameter is `−t / (ħ β)`. Rovelli and Smerlak work with `ħ = 1`, where `θ` and `t/β` are the same number. The module calls `t/β` the thermal time, because that is the quantity whose rate against proper time is a temperature when `ħ` is kept. In their units the two coincide, and `thermalTime_eq_hbar_mul` records the relation.

## What Lean proves

Everything named below is in `Unification/ThermalTime.lean`, in the namespace `Unification.ThermalTime`. Most rows are theorems. Four rows name definitions that the theorems refer to: `modularTime`, `thermalTime`, `killingTemperature`, `properTime` and `localTemperature`. The proofs are arithmetic: linear functions, division, one derivative of a linear function, and two limits through `Unification/BlackHole.lean`. No physics is derived.

The file has 33 theorems (two of them private helpers) and 7 definitions: `killingTemperature`, `modularTime`, `thermalTime`, `properTime`, `thermalTimeOfProper`, `localTemperature` and `rindlerLapse`. It has no `sorry`, `admit`, `native_decide` or extra assumption. Each of the 40 declarations has a `#print axioms` line, and every line reports only Lean's three standard assumptions (`propext`, `Classical.choice`, `Quot.sound`).

### Thermal time of a Gibbs state

| Name | Statement |
| --- | --- |
| `modularTime`, `thermalTime` | `θ = t / (ħ β)` and `ϑ = t / β` |
| `killingTemperature` | `T∞ = 1 / β` |
| `killingTime_eq_scale` | `(ħ β) · θ = t`: Killing time is modular time scaled by `ħ β` |
| `modularTime_eq`, `thermalTime_eq_hbar_mul` | `θ = ϑ / ħ` and `ϑ = ħ θ` |
| `thermalTime_eq_killingTemperature` | `ϑ = T∞ · t` |

### Temperature as the speed of time

| Name | Statement |
| --- | --- |
| `properTime` | `τ = N x · t` |
| `thermalTimeOfProper_eq` | Thermal time written as a function of proper time agrees with thermal time as a function of Killing time |
| `thermalTimeOfProper_hasDeriv` | Along a static worldline, thermal time is linear in proper time with slope `T∞ / N x` |
| `localTemperature`, `localTemperature_eq` | `localTemperature` is defined as that derivative. It equals `T∞ / N x` |
| `localTemperature_one_div` | A Gibbs state of temperature `θ` is locally at `θ / N x` |
| `thermalTime_rate` | The derivative is the local temperature at every starting proper time, not only at zero |
| `localTemperature_pos` | `β > 0` and `N x > 0` give a positive local temperature |
| `thermalTime_eq_rate_mul_proper` | Thermal time elapsed equals local temperature times proper time elapsed |

### Tolman–Ehrenfest and its converse

| Name | Statement |
| --- | --- |
| `tolmanEhrenfest` | `localTemperature x · N x = T∞` |
| `tolmanEhrenfest_of_temperature` | The same for a Gibbs state of temperature `θ`: `localTemperature x · N x = θ` |
| `tolmanEhrenfest_constant` | There is a `T₀` with `localTemperature x · N x = T₀` at every point |
| `lapse_eq_killingTemperature_div` | `N x = T∞ / localTemperature x` |
| `localTemperature_strictAnti` | Where the lapse is smaller, the temperature is higher |
| `globalThermalTime_of_tolman` | **Converse.** If clocks `T x` satisfy `T x · N x = T₀ > 0` at every point (which forces each `T x` to be nonzero), there is one thermal time for the whole Killing time, `θ(t) = T x · τ_x(t)` at every point `x`, and `θ t₁ = θ t₂` exactly when `t₁ = t₂` |
| `equal_thermal_readings_iff` | Under the same hypothesis, two clocks that have counted the same thermal time have lived the same Killing time |
| `same_reading_iff_constant` | All local clocks agree for equal Killing times if and only if `T · N` is constant |
| `temperatureField_iff_gibbs` | A field `T` is the local-temperature field of some inverse temperature `β > 0` exactly when `T · N` is a positive constant, which is then `1 / β` |

The first four rows are one division each. The content of the module is in the converse rows. A field of local thermal clocks whose rates multiply by the lapse to one *positive* constant is a single global time. A constant of zero is not enough: the clocks still agree, because `same_reading_iff_constant` holds and every reading is zero, but they read no time. With `N > 0` the rates are `T ≡ 0`, and `globalThermalTime_of_tolman` needs `T₀ > 0` before `θ t₁ = θ t₂` gives `t₁ = t₂`.

The last row is about rate fields, not about states. `localTemperature N ħ β` depends on `β` alone: no Hamiltonian, state or equilibrium condition is in the module. The theorem says only that a positive-constant field is the local-temperature field of some `β`, and that is all its witnesses give: `ħ = 1` and `β = 1/T₀`. The name carries "gibbs" for the reading.

### Rindler: the measurer temperature

The lapse of Rindler coordinates is `N x = a x / c²`, which is `a x` in units `c = 1`. Its reference slice `N = 1` is at `x = c²/a`, where the observer of proper acceleration `a` sits.

| Name | Statement |
| --- | --- |
| `rindlerLapse_reference` | `N (c²/a) = 1` |
| `rindler_localTemperature` | With `1/β = ħ(a/c)/(2π)`, the local temperature at distance `x` from the horizon is `ħ c / (2π x)`. The acceleration has cancelled |
| `rindler_localTemperature_strictAnti` | That temperature falls with distance |
| `measurer_rindlerLapse` | A measurer of resolution `ℓ` has `a = c²/ℓ`, so it sits on the reference slice of its own Rindler coordinates |
| `measurer_temperature_is_tolman_scaled` | Its Rindler Gibbs state has local temperature `ħ c / (2π x)` at every `x` |
| `measurer_temperature_eq_rindler_localTemperature` | At `x = ℓ` that is the measurer temperature `ħ c / (2π ℓ)` of `Unification/MeasuredSpacetime.lean` |

So the measurer temperature is not a separate formula. It is the local temperature of one Gibbs state, the Rindler state at boost `a/c`, read on the slice where the measurer's own proper clock is the Killing clock. Further out the same state is colder, `ħ c / (2π x)`, and that is the Tolman–Ehrenfest law for the uniform gravitational field.

The temperature `ħ c / (2π x)` does not depend on the acceleration. `rindler_localTemperature` holds for every `a > 0`, so two Rindler observers with different accelerations, who sit at different distances from the same horizon, get the same number for the temperature at a point.

That is a cancellation of `a` in a scalar formula, and it is all Lean shows. Each acceleration has its own lapse `N x = a x / c²` and its own `1 / β`, so the two observers are two different pairs `(N, β)` with separately normalised Killing times. Nothing in the module identifies their states, and the cancellation does not establish that. That the two describe one state of the wedge, with a temperature field rather than one temperature per observer, is literature input here, like items 5 and 6 above, and is not formalised.

### Not hollow: two lapses with a varying temperature

- **Rindler.** `rindlerLapse_nonconstant`: `N 1 ≠ N 2`. `rindler_localTemperature_strictAnti`: the temperature falls strictly with distance.
- **Schwarzschild.** `N r = √(1 − r_s/r)` is `BlackHole.redshift`. `schwarzschild_localTemperature` gives `T_loc = T∞ / N r`. `schwarzschild_localTemperature_strictAnti` says it is strictly hotter toward the horizon, `schwarzschild_localTemperature_gt` that it exceeds `T∞` at every radius outside, `schwarzschild_localTemperature_tendsto_atTop` that it tends to `T∞` at infinity, and `schwarzschild_localTemperature_tendsto_horizon` that it diverges at the horizon. That is why the Killing temperature is called `T∞`.
- **Hawking.** `hawking_eq_unruh_surfaceGravity`: the Hawking temperature of `Unification/BlackHole.lean` is the Unruh temperature at boost `c³/(4GM)`, divided by `k_B`. Putting `T∞` equal to `ħc³/(8πGM k_B)` turns the Schwarzschild rows into the standard statement that a static observer at radius `r` measures `T_H / √(1 − r_s/r)`.

## Place in the programme

Ian Todd's programme builds clocks from what a system does. A clock is not a parameter supplied from outside; it is something a system has because it does something regular, and what it registers is what it does. This module is the bridge from that view to temperature.

On the thermal-time reading, the step is short. A system in a state has a flow, because the state singles one out. A system in equilibrium has a flow that is a rescaled Hamiltonian flow. A clock built from what the system does therefore registers thermal time, and how much thermal time it registers per unit of proper time is its temperature. Temperature stops being a parameter put beside the clock and becomes the clock's rate.

The converse theorems carry the part that matters for clocks made of several parts. If each local clock has a rate, and the rates and the lapse multiply to one positive constant, then the local clocks keep one time. A constant is also what agreement needs. `same_reading_iff_constant` is an equivalence, so for a field whose `T · N` is not constant both sides are false: some two local clocks disagree. The condition is sharp in that sense.

The Rindler rows connect this to the rest of the repository. The measurer of `Unification/MeasuredSpacetime.lean` has a temperature set by its resolution, `ħ c / (2πℓ)`. Here that temperature is one value of a field. It is the value on the slice where the measurer sits, of the temperature field of a Gibbs state defined on the whole wedge. The temperature a measurer has is what a single equilibrium state looks like from where the measurer is.

## Status

- **Thermal time is a hypothesis.** That a state's modular flow is the time flow of physics is a proposal of Connes and Rovelli. It is not established physics. The Tolman–Ehrenfest law does not depend on it. The law was known long before, and Rovelli and Smerlak's point is that the proposal gives it a short derivation, not that the law proves the proposal.
- **The modular flow is not constructed.** Lean is given the relation `t = ħ β θ` as a definition. No von Neumann algebra, no modular operator and no statement of Tomita–Takesaki appears in the module.
- **The spacetime is a lapse.** Nothing in the module uses a metric, a Killing vector or a field equation. `N` is a positive function. Rindler and Schwarzschild enter as named choices of `N`.
- **The Unruh temperature is conditional.** In `Unification/Unruh.lean` it is an equivalence under a supplied mode reading. This module inherits that.
- **The horizon is not reached.** The Schwarzschild temperature diverges as `r → r_s` from outside. The module says nothing about the horizon or inside it.

## One registration clock

[REGISTRATION_CLOCK.md](REGISTRATION_CLOCK.md) builds on this module. It counts ticks of duration `ħβ` and proves that, at Tolman–Ehrenfest equilibrium, ticks per Killing time are the same everywhere and proper time is the local reading of that count (`RegistrationClock.lean`).

## How to check it

Build `Unification.ThermalTime`. The module ends with a `#print axioms` line for each of its 40 declarations. The theorems use no assumptions beyond the three standard ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

The module is imported by `lean/mathlib/Unification.lean`, so the repository audit covers every theorem in it.
