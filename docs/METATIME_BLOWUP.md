> an infinite dimensional system doesn't blow up, it just stops registering measurable change in its 3d shadow.

Ian Todd, 4 December 2026. The formal result is conditional. If cumulative registration demand diverges before a coordinate-time endpoint, so does the time required to meet it at any fixed positive rate cap. The behaviour of the infinite-dimensional system is a premise of the programme.

`Unification.lean` imports `Unification/MetatimeClock.lean` and `Unification/MetatimeBlowup.lean` (Lean 4.34.1, pinned Mathlib).

## One clock

A positive continuous rate `g` defines `τ(t) = ∫₀ᵗ g`. An ODE `u' = F(u)` becomes `dv/dτ = F(v) / g(τ⁻¹)` in the new time. The clock tends to infinity as `t → T*⁻` if the integral diverges.

At full rate, `work = r_max · ownTime`. Flooring the work gives a completed-write count within one write of that product. With the additional hypothesis `ownTime′ = demand rate / r_max`, `counting_tracks_demand` integrates this derivative from the reset at zero and bounds the difference between the write count and cumulative demand by one write.

For unit-amplitude demand rate `(T* − t)^{−α}`, the full-rate clock integrates this rate divided by `r_max`. For `α > 0` it has the following asymptotics as `t → T*⁻`.

- `α > 1` gives `τ(t) ~ (T* − t)^{1−α} / ((α − 1) r_max)`.
- `α = 1` gives `τ(t) ~ −log(T* − t) / r_max`.
- `0 < α < 1` gives `τ(t) → T*^{1−α} / ((1 − α) r_max)`.

Giga–Kohn time `−log(T* − t)` is the unit-demand `α = 1` clock after rescaling by `r_max` and subtracting `log T*` (Giga–Kohn 1985, *Comm. Pure Appl. Math.* 38:297). Identifying a clock of this form with physical registered time is a modelling premise.

### Schwarzschild infall

For the supplied radial infall equations `dr/dτ = −√(2M/r)` and `dt/dτ = 1/(1 − 2M/r)` with `r → 2M` (Misner–Thorne–Wheeler, *Gravitation*, §25.5; Carroll, *Spacetime and Geometry*, §5.4), external time satisfies `t = −(1/(2κ)) log(T* − τ_proper) + O(1)`, where the surface gravity is `κ = 1/(4M)` in units `G = c = 1`. Using the near-horizon approximation to proper distance `ρ = 2 √(2M(r − 2M))` gives `t = −(1/κ) log ρ + O(1)`. If the boost parameter in `Jacobson.HorizonGeometry` is identified with this surface gravity, its Unruh temperature is `ħκ/(2π)`.

## Demand and rate

1. **Time requirement.** `registeredTime` is `D(t)/r_max` for cumulative demand `D`. For a registrar starting with zero work and completing at most `r_max` units of work per unit of its own time, this is a lower bound on the time needed to meet that demand. For monotone demand, this requirement is unbounded exactly when `D(t) → ∞` as `t → T*⁻`. Bounded demand yields a uniform bound on the full-rate requirement. Actual completion also depends on how much work the registrar performs.
2. **Write-rate models.** `WriteRate.max_write_rate` bounds the reciprocal transition time by `2ΔE/(πħ)` for the modelled evolution with zero overlap. `finite_energy_absorbed` uses this positive scalar as the rate cap with divergence of demand supplied as a hypothesis. For finite memory with uniform cell resets, `finite_power_bounds_erasure` bounds a sustained write rate by `P/(k_B T ln 2)` when average heat dissipation per unit time is eventually bounded by `P`.
3. **Mode-count model.** For a supplied scale `ℓ(t) = c (T* − t)^{1/2}`, `modeCount_demand` rewrites the proxy `(L/ℓ(t))³` as `(L/c)³ (T* − t)^{−3/2}`. Its integral diverges for positive `L` and `c`. Treating this proxy as writes per unit coordinate time is a modelling input, even under Premise P that each resolved distinction is one recorded event. The supplied scale is a self-similar profile hypothesis for the model (Leray 1934, Nečas–Růžička–Šverák 1996, Tsai 1998). With the modelled demand exponent `d/2`, dimension two gives the logarithmic case.
4. **Examples.** For `D(t) = log T* − log(T* − t)`, the modelled requirement is unbounded. `divergent_demand_full_rate` also supplies a separate witness that a full-rate clock exists. For `D(t) = t`, the requirement is bounded above by `T*/r_max`.

## Change of amplitude

`shadow_slows` proves that the ratio of the input power law `(T* − t)^{−1/2}` to the unit-demand clock rate `dτ/dt = (T* − t)^{−α}/r_max` tends to zero for `α > 1/2`. If that input power law represents an amplitude `u(t)`, the chain rule instead gives its registered-time derivative as
`du/dτ = (r_max/2)(T* − t)^{α−3/2}`.
This derivative tends to zero for `α > 3/2` and equals `r_max/2` at `α = 3/2`.

## Without a self-similar profile

The mode-count model above assumes the self-similar scale `ℓ(t) = c (T* − t)^{1/2}`. Leray's self-similar blow-up is ruled out under natural integrability conditions (Nečas–Růžička–Šverák 1996, Tsai 1998), so `Unification/LerayRegistration.lean` replaces the profile with two bounds that every finite-time singularity of a smooth three-dimensional Navier–Stokes solution satisfies, whatever its shape.

- **Leray (1934).** `‖u(t)‖_∞ ≥ A (T* − t)^{−1/2}`, with Leray's `A = c √ν`. With Premise P read as "resolve the box of side `L` down to the scale `ν/‖u‖_∞` where the local Reynolds number is one, at `κ > 0` writes per cell per unit time", the write rate is at least `K (T* − t)^{−3/2}` with `K = κ (L A / ν)³` (`rate_ge`). Cumulative demand is at least `2K ((T* − t)^{−1/2} − T*^{−1/2})` (`demand_ge_power`) and diverges (`demand_diverges`).
- **Beale–Kato–Majda (1984).** `∫₀^{T*} ‖ω‖_∞ dt = ∞`. If the write rate is at least `κ ‖ω‖_∞`, cumulative demand diverges with no rate assumed beyond the criterion (`bkm_demand_diverges`).

Then every positive write-rate cap, including the Mandelstam–Tamm rate of a finite energy spread, leaves every finite registered-time budget exceeded before `T*` (`never_registered`, `never_registered_finite_energy`). At a positive heat per write and finite power, so are every finite heat budget and running time (`heat_unbounded`).

Both bounds enter `Unification/LerayRegistration.lean` as premises, the way the spine enters Malament's theorem. Leray's bound is now proved in this library for forced solutions with compactly supported force (`leray_lower_bound_forced_unconditional`, `Unification/Leray/ForceBound.lean:423`, lean/mathlib CI; docs/EXTERNAL_RESULTS.md); Beale–Kato–Majda is a published theorem not yet formalised. Premise P is the programme's modelling input.

## Finite only in assumed time

Every blowup theorem for Navier–Stokes is posed on `ℝ³ × [0, ∞)`, with time a primitive coordinate given before any measurement. That includes Fefferman's Clay statements (C) and (D) and OpenAI's September 2026 construction. This programme's thesis is that time is not primitive but counts registered events. The two settings therefore answer different questions.

`global_in_registered_time` makes the difference exact. Under Premise P, registered time is strictly increasing in coordinate time (`registeredTime_strictMonoOn`) and maps `[0, T★)` onto `[0, ∞)`. Every registered time is reached exactly once before `T★`, and the singular instant sits at registered time `+∞`. Reparametrised by the only time the programme admits, the flow is global: it never blows up.

**Clocked model, unclocked reality.** A blowup theorem describes a clocked system: one global time parameter `t` on `ℝ³ × [0, ∞)`. Inside that frame it can be exactly right. The programme's claim is that reality is unclocked, and that the clocked three-dimensional model is a finite-dimensional shadow of it. The singular time is where that shadow stops being adequate. Under Premise P, the number of degrees of freedom the model must carry, `(L ‖u‖_∞ / ν)³` resolved cells (`modeCount`), is at least `(L A/ν)³ (T★ − t)^{−3/2}` (`modeCount_ge`) and diverges as `t → T★⁻` (`modeCount_tendsto`). No model with a fixed number of degrees of freedom stays adequate up to `T★` (`no_fixed_dimension`). Along registered time, the history continues for every `τ` (`global_in_registered_time`), but past some `τ₀` every registered instant needs more than any given `n` degrees of freedom (`dimension_grows_in_registered_time`). What happens next is a question for a description with unboundedly many degrees of freedom, not for the three-dimensional clocked one. Spacetime itself is downstream of that description: the three-dimensional clocked model is its shadow. The Lean does not construct the higher-dimensional continuation. It shows only that the three-dimensional clocked model with any fixed budget cannot be it.

So a blowup theorem is correct about the continuum model and makes no claim about emergent time. OpenAI's Lean proof builds and passes Comparator (Lean and nanoda kernels) against Formal Conjectures' (C) and (D) (checked locally on 18 December 2026). The conclusion here does not dispute that proof. It says that the proof's "finite time" is the assumed coordinate `t`, and that the step from coordinate time to physical time is exactly what the programme denies. The load-bearing physical input is Premise P: a registrar must resolve the flow down to the viscous scale `ν/‖u‖_∞`. Leray's bound and BKM are mathematics. The Leray and BKM premises carry over to a smooth bounded force, with force-dependent constants. Euler has no viscous scale, so only the BKM route applies to Euler blowups (OpenAI's, and Alpöge and Buckmaster's).
## Hand-over to the prime-oscillator sector

`Unification/BlowupHandover.lean` connects the mode demand to the programme's higher-dimensional model, the prime-rooted oscillators. `HilbertSpine.OrbitSector` lifts each oscillator state to a real, divergence-free field in the same Fourier space that the Galerkin models use. Mode `n` turns at `log n`, a sum of prime frequencies. The quadratic Galerkin term vanishes between any two lifted fields, and one time sequence returns every state.

- `prime_sector_modes`: for every `n` the sector holds a physical field with `n` active modes, energy `2n`, and zero advection under every truncation, rate and time.
- `handover`: at every coordinate time `t < T★`, the sector holds such a field with at least `modeCount F L t` active modes. The demand itself diverges, its dynamics is the log-frequency rotation, and it recurs.

The clocked three-dimensional model runs out of degrees of freedom at the blowup. The prime-oscillator description supplies any number of them at finite energy, with none of the coupling that concentrates energy. It recurs instead of blowing up. This is a capacity statement. It does not map a particular blowing-up flow into the sector or construct its continuation there.

`Unification/NavierStokesSubstrate.lean` replaces the energy-`n` witness with a finite-energy one and builds a bounded, global substrate trajectory behind the blowup (`substrate_global`). [NAVIER_STOKES_ONTOLOGY.md](NAVIER_STOKES_ONTOLOGY.md) follows the whole chain from premise to theorem.
