an infinite dimensional system doesn't blow up, it just stops registering measurable change in its 3d shadow.

The sentence is Ian Todd, 4 Dec 2026. Lean proves the shadow half: a finite-rate record of a history on `[0, T*)` never reaches the singular time `T*`. The whole half, that the infinite-dimensional system itself does not blow up, is the programme's starting assumption. It is not a theorem of these files.

The formalisation is `Unification/MetatimeClock.lean` and `Unification/MetatimeBlowup.lean` (Lean 4.34.1, pinned Mathlib). Neither file is imported by `Unification.lean`. Every printed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## One clock

A positive continuous rate `g` defines `τ(t) = ∫₀ᵗ g`. An ODE `u' = F(u)` becomes `dv/dτ = F(v) / g(τ⁻¹)` in the new time, and `τ(t) → ∞` as `t → T*⁻` exactly when `∫ g` diverges.

The registered clock is that change with rate `(registration demand) / r_max`. When writes run at full rate, `Metatime.RegisteredClock.count` stays within one write of `r_max · τ`. The continuum clock is the counting clock read finely.

One integral decides the clock. Demand rate proportional to `(T* − t)^{−α}` gives:

- `α > 1`: `τ ~ (T* − t)^{1−α}`, which diverges;
- `α = 1`: `τ ~ −log(T* − t)`;
- `α < 1`: `τ` tends to a finite limit.

Absorption holds exactly for `α ≥ 1`.

Three instances of that theorem:

- Giga–Kohn time `−log(T* − t)` is the `α = 1` clock (Giga–Kohn 1985, Comm. Pure Appl. Math. 38:297). Blow-up analysts use this change of time as a technique. The claim here, not proved, is that the registered clock is the physical one.
- Schwarzschild radial infall from rest at infinity uses `dr/dτ = −√(2M/r)` and `dt/dτ = 1/(1 − 2M/r)` (Misner–Thorne–Wheeler, *Gravitation*, §25.5; Carroll, *Spacetime and Geometry*, §5.4; `G = c = 1`). External time is `t = −(1/(2κ)) log(T* − τ_proper) + O(1)`, with surface gravity `κ = 1/(4M)`. The factor `1/κ` belongs to proper distance from the horizon, `ρ = 2 √(2M(r − 2M))`: `t = −(1/κ) log ρ + O(1)`. The same `κ` is the Unruh temperature `T = ħκ/(2π)` in `Jacobson.HorizonGeometry.unruh_temp`. The frozen star is standard. What is new is that it is this clock.
- Three-dimensional blow-up demand has `α = 3/2`.

## Layers

1. **Abstract absorption.** A coordinate-time history demands a cumulative count `D(t)`, monotone on `[0, T*)`. A registrar completes writes at rate at most `r_max < ∞` in its own time, so the registered time needed up to `t` is at least `D(t)/r_max`. If `D(t) → ∞` as `t → T*⁻`, then for every registered time `τ` some `t < T*` is still unregistered. If `D` stays bounded, one finite `τ` covers the whole history. Absorption happens exactly when demand diverges.

2. **Write rate.** `WriteRate.max_write_rate` gives `r_max = 2ΔE/(πħ)`. Finite energy spread means finite rate, so the theorem applies to any finite-energy registrar. `RecordPrice.record_rate_heat` gives the heat form: a finite-memory registrar that must reset, run at power `P` and temperature `T`, cannot erase faster than `P/(k_B T ln 2)`.

3. **Blow-up demand.** The input profile has active scale `ℓ(t) = c (T* − t)^{1/2}`. In a domain of size `L` and dimension `d = 3`, the demanded rate is the active mode count `(L/ℓ)^3`, proportional to `(T* − t)^{−3/2}`. The integral of that rate diverges, so `D(t) → ∞` and the history is absorbed. In general the demand rate is proportional to `(T* − t)^{−α}`, and absorption holds exactly for `α ≥ 1`. The scale `ℓ ∝ (T* − t)^{1/2}` gives `α = d/2`, hence `α = 3/2` in three dimensions and `α = 1` in two. The two-dimensional integral diverges only logarithmically. Two-dimensional Navier–Stokes is globally regular, so this is a consistency remark, not a prediction, and that regularity theorem is not proved here.

3b. **Smaller is slower.** In coordinate time the profile speeds up, `|u| ~ (T* − t)^{−1/2}`. The registered clock has `dτ/dt = (demand rate)/r_max`, so the profile's change per unit registered time is `r_max (T* − t)^{α − 1/2}`, which tends to 0 for `α > 1/2`. Three-dimensional mode counting (`α = 3/2`) dilates more strongly than the Giga–Kohn clock (`α = 1`). The Giga–Kohn clock is the registered clock of demand exponent 1, up to `log T*` and the factor `r_max`.

4. **Non-vacuity.** `D(t) = log T* − log(T* − t)` diverges, and `constantRateClock` meets the rate bound, so absorption is inhabited. `D(t) = t` is bounded and is finished by registered time `T*/r`.

## Inputs

Premise P, as used here: each resolved distinction is one recorded event.

The self-similar scaling is an input. Leray (1934) introduced self-similar profiles. Nečas–Růžička–Šverák (1996) and Tsai (1998) rule out exact Leray self-similar blow-up in some classes, so `ℓ(t) = c (T* − t)^{1/2}` is a hypothesised profile, not a theorem about Navier–Stokes.

## What is not claimed

Nothing about whether the Navier–Stokes equations blow up. That is the Clay problem. The theorem is conditional: if a history demands a divergent record, the registered record never reaches the singular time.

## Registration rate, not a molecular cutoff

The cutoff is the registrar's rate. It scales with the energy spread `ΔE` and, for a finite memory that must reset, with the power `P`. The mean free path does not set it.
