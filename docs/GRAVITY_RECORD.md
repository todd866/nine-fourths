# Gravity's own record

Ian Todd's reading (4 December 2026) starts from "Gravity is upstream of measurement" and "The only time gravity can measure anything is at the event horizon." Both sentences are hypotheses of this programme. They are not consequences of general relativity, and neither says that an infalling clock stops. The same day's addendum raised the questions of wavelength coupling and outgoing gravitational radiation.

The formalisation is `lean/mathlib/Unification/GravityRecord.lean` (Lean 4.34.1, pinned Mathlib), imported by `Unification.lean`.

## The reading

The model assigns an area-based cap `A / (4 ħ G)` (`recordCap`). Jacobson's `newtonG` gives `recordCap ħ (newtonG ħ η) A = η A`, so `η` is the cap per unit area. The local, observer-dependent measurer's horizon carries a record assumed to satisfy the cap. The Schwarzschild horizon's entropy in nats equals its cap. The reading identifies that entropy with gravity's own record. The equality of the entropy with the cap is proved (`bhEntropy_eq_recordCap`). That the entropy is a record made by gravity is the hypothesis.

## Two kinds of horizon

| | Measurer's horizon (`MeasurerHorizon`) | Event horizon (`EventHorizon`) |
| --- | --- | --- |
| What it is | A local Rindler horizon, as in `Jacobson.HorizonGeometry` | The Schwarzschild horizon of a mass `M` |
| Carries | A boost `κ > 0` and an area `A` | `A = 16 π G² M² / c⁴` and the standard asymptotically normalized `κ = c⁴ / (4 G M)` |
| Temperature | `ħ κ / (2π)`, observer-dependent | `ħ κ / (2π c) = k_B T_H(M)`, fixed by `M` at that normalization |
| Record | Assumes `record ≤ A / (4 ħ G)` | `bhEntropy pc M = k_B · cap` |

`EventHorizon.asMeasurer` uses the Schwarzschild data to construct a `MeasurerHorizon` whose record equals the cap. For a `MeasurerHorizon`, `boosted` rescales the boost and temperature by the same factor and preserves the record. `EventHorizon.kappa_rescale_iff` says `λ κ = κ ↔ λ = 1` by cancellation of positive `κ`. The same cancellation applies to the measurer's positive boost parameter.

## What is proved

- **Horizon saturation.** `bhEntropy_eq_recordCap` uses `BlackHole.bhEntropy_eq_area` and `horizonArea_eq` to identify the entropy in nats with `recordCap ħ (G / c³) A = A c³ / (4 G ħ)` at the horizon.
- **Matching area.** For a measurer, `saturated_iff` states `record = cap ↔ 4 ħ G · record = A`. For a fixed Schwarzschild mass, `sphere_saturates_iff` compares the same hole entropy `S(M)` to each sphere's cap in entropy units. Equality holds at exactly one positive radius, `r = r_s`.
- **The exterior time of an infalling clock.** Here `t` is Schwarzschild coordinate time and `τ` is the infaller's proper time. `T★` is finite: the radius reaches `2 M` there. `RadialInfall.coordinateTime_tendsto_atTop` turns `MetatimeClock`'s `t = −(1/(2κ)) log(T★ − τ) + O(1)` into `t → +∞` as `τ → T★⁻`. `clock_diverges_where_record_saturates` combines this with convergence of the infaller's radius to `2 M` and the sphere's area to the horizon area. In natural units, `2 M` is the unique radius whose cap matches the hole's fixed entropy. The theorem places two limits at the same radius. It does not stop the clock: `τ` arrives at `T★` in finite proper time, and proper time is what the infaller's clock reads. The divergence is in the exterior time `t`, which is the exterior record. An interpretation about where gravity measures would require a model of what the spheres record, and it is a hypothesis of the programme.
- **Long waves scatter.** With `x = ω r_s = 2 π r_s / λ`, `GreybodyFilter.long_wavelength_tendsto` gives absorption probability tending to `0` as `λ → +∞`. `not_uniform_coupling` rules out one positive constant at every frequency.
- **Four-dimensional evaporation.** Under `dM/dt = −α/M²` (`Evaporation`), `mass_cube` gives `m³ = M₀³ − 3αt`, `lifetime` gives `t_evap = M³ / (3α)`, and `evapTime_entropy_three_halves` gives `t_evap = S^{3/2} / (3α (4π)^{3/2})` in natural units.
- **The exponents agree only at `D = 4`** (`exponents_agree_iff_four`), and `t ∝ S^{(D−1)/(D−2)}` (`rpow_entropyExponent`).

## What the horizon does and does not do

General relativity says one thing about the event horizon, and this programme hypothesises another. The two are stated side by side so that neither is read as the other.

**What general relativity says.** The event horizon is a causal boundary. It closes the exterior record. A station outside receives only the pulses an infaller emitted before crossing, finitely many for any positive proper period (`receivedPulse_iff`, `receivedPulses_finite`), and an outgoing radial ray that reaches the exterior must have started outside the horizon (`outgoingRadialNull_start_exterior`). The arrival times at the station grow without bound as the emission approaches the crossing (`infall_arrivalTime_along_worldline_tendsto_atTop`). The infaller's own clock does not stop. It reaches the horizon at a finite proper time and has a positive interval of proper time beyond it (`infall_horizonCrossing`), and pulses scheduled after the crossing still occur, inside the horizon (`infall_localPulse_after_crossing`, `infall_localPulses_continue`). The horizon does not stop the infaller's local dynamics. A distant observer who watches the infaller's signals arrive ever more slowly is reading the exterior record. A clock frozen at the horizon is that observer's view, not a fact about the clock. These theorems are in `Unification.ClockComparison`. The finite proper time of collapse goes back to Oppenheimer and Snyder. [J. R. Oppenheimer and H. Snyder, “On Continued Gravitational Contraction,” Physical Review 56 (1939), 455–459.](https://doi.org/10.1103/PhysRev.56.455)

**What this programme hypothesises.** Ian Todd's reading (4 December 2026) is that gravity is upstream of measurement and that the event horizon is where gravity's own record saturates the per-area budget `A / (4 ħ G)`. This is a hypothesis of the programme, not a consequence of general relativity. Its link to the theorems is that the horizon closes the exterior record at the radius where the budget saturates (`clock_diverges_where_record_saturates`, `sphere_saturates_iff_natural`). That is a reading of the theorems, not the theorems. The reading is about what gravity registers. It does not say that the horizon measures the infaller, and it does not stop the infaller's clock.

## What is input

Event horizons are global and teleological: the boundary of the causal past of future null infinity, defined by the whole future of the spacetime. The Lean uses the Schwarzschild exterior and does not formalise that definition. Jacobson's equation is his (1995, `Unification.Jacobson`); the entropy, temperature and area are Bekenstein's and Hawking's (`Unification.BlackHole`). The table lists the model's assumptions and their sources.

| Input | Where | Source, and what was checked on 4 December 2026 |
| --- | --- | --- |
| A measurer's record is at most its cap | `MeasurerHorizon.record_le_cap` | The model assumes this inequality. Bousso's conjecture concerns entropy on a light sheet generated by surface-orthogonal null geodesics with nonpositive expansion. [Bousso, JHEP 07 (1999) 004](https://arxiv.org/abs/hep-th/9905177). |
| Perfect absorption of waves that reach the surface | `PerfectAbsorber.absorbs` | The model assumes `reaches w → absorbed w`. The rule is conditional on arrival and gives no wavelength coverage guarantee. |
| Low-frequency absorption probability tends to `0` | `GreybodyFilter.low_frequency` | Page, [doi:10.1103/PhysRevD.13.198](https://doi.org/10.1103/PhysRevD.13.198) (resolved; abstract read; body not opened); Unruh, [doi:10.1103/PhysRevD.14.870](https://doi.org/10.1103/PhysRevD.14.870) (resolved; not opened); Kanti, [arXiv:0802.2218](https://arxiv.org/abs/0802.2218) (text read: the barrier reflects some modes and transmits others; eq. (59) vanishes in the flat limit). |
| Area non-decreasing in a classical process | `KerrNewman.AreaLawTransition` | Hawking, [doi:10.1103/PhysRevLett.26.1344](https://doi.org/10.1103/PhysRevLett.26.1344), "Gravitational Radiation from Colliding Black Holes". Resolved on Crossref; body not opened. |
| Energy conservation at fixed irreducible record, with strict amplification as a separate condition | `FixedRecordScattering`, `IsSuperradiant` | Starobinsky's 1973 paper treats amplification on reflection from a rotating black hole. [Sov. Phys. JETP 37, 28](https://jetp.ras.ru/cgi-bin/e/index/e/37/1/p28?a=list). |
| Gravity is upstream of measurement, and the event horizon is where its record saturates the cap | Not formalised | Ian Todd's reading (4 December 2026). A hypothesis of this programme. `Unification.ClockComparison` proves that the horizon is a causal boundary and that the infaller's proper time continues through crossing. It does not prove the reading. |
| `dM/dt = −α/M²` | `Evaporation.m_deriv` | `BlackHole.evaporation_at_landauer_bound` fixes the energy per bit, `k_B T_H ln 2`, not a rate in time. Page's abstract gives a total power `2 × 10⁻⁴ ħ c⁶ G⁻² M⁻²` for `M ≫ 10¹⁷ g`, which by my arithmetic is `t_evap ≈ 1.7 × 10³ G² M³ / (ħ c⁴)`. |
| Emission into all fields, gravitons one channel | `pageSpectrum` | Page's abstract, same paper: "81% is in neutrinos, 17% is in photons, and 2% is in gravitons". Rounded, and massless channels only. |

## Leaving

**(a) Classical.** Under the area-law assumption, `classical_leaves_record_intact` gives nondecreasing irreducible mass and an upper bound on signed energy loss `E₁ − E₂`. In `FixedRecordScattering`, the entropy and irreducible mass are fixed, and the signed wave gain equals the hole's energy loss. The gain is at most the initial rotational and electrostatic free energy (`gain_le_free`). For `S₁ > 0`, that bound is attained exactly when the remnant is static and uncharged (`gain_eq_free_iff`). If the outgoing wave has strictly more energy than the incoming wave (`IsSuperradiant`), the hole loses energy (`gain_pos`).

**(b) Quantum.** Hawking evaporation acts on all fields. `EmissionSpectrum.one_channel`: one channel's share is at most the whole and the others carry the rest. `page_graviton_is_smallest_channel`: in Page's split the graviton is the smallest of three.

## Dimension, as a lead

With `D` spacetime dimensions, `n = D − 4`:

1. **Horizon radius.** The Gauss law gives `r_s^{D−3} ∝ G_D M` (Tangherlini, [doi:10.1007/BF02784569](https://doi.org/10.1007/BF02784569), resolved on Crossref, not opened; Kanti eq. (10): `r_H ∝ M^{1/(n+1)}`).
2. **Entropy.** The horizon is a `(D−2)`-sphere and `S = A / (4 G_D)`, so `S ∝ M^{(D−2)/(D−3)}`.
3. **Temperature.** `T_H ∝ 1/r_s ∝ M^{−1/(D−3)}` (Kanti eq. (18)).
4. **Power.** Stefan–Boltzmann in `D` dimensions: energy density ∝ `T^D`, so `P ∝ A T^D ∝ M^{(D−2−D)/(D−3)} = M^{−2/(D−3)}`. This step is my derivation, not checked against a text.
5. **Lifetime.** `t_evap ∝ M^{1 + 2/(D−3)} = M^{(D−1)/(D−3)}` (Kanti eq. (19): `τ ∝ M^{(n+3)/(n+1)}`, the same). Hence `t_evap ∝ S^{(D−1)/(D−2)}`.

At `D = 4` this is `3/2`. The blow-up demand exponent of `MetatimeBlowup` is `d / 2 = (D−1)/2`, with `d` the number of spatial directions. The two are equal exactly when `D − 2 = 2`, that is `D = 4`.

In the lifetime-versus-entropy exponent, the denominator `D − 2` comes from the dimension of the horizon cross-section. In the blow-up demand exponent, the denominator `2` comes from parabolic scaling `ℓ ∝ (T★ − t)^{1/2}`. The equality at `D = 4` compares the scaling of lifetime with entropy to the scaling of a demand rate with remaining time.

For a rate comparison, continue the mass-loss model in step 4 to `M(T) = 0`. For `D > 3`, set `p = (D−1)/(D−3)` and write `dM/dt = −C_D M^{−2/(D−3)}` with constant `C_D > 0`. Then `d(M^p)/dt = −p C_D`, so `M^p = p C_D (T − t)`. Substituting into the entropy law gives

- `M ∝ (T − t)^{(D−3)/(D−1)}`
- `S ∝ (T − t)^{(D−2)/(D−1)}`
- `|dS/dt| ∝ (T − t)^{−1/(D−1)}`

At `D = 4` this recovers `mass_cube` and `hasDerivAt_entropy`, which gives `dS/dt = −8π α / m` for the four-dimensional rate constant `α`. The near-end rate exponent is `1/3` in that model. For every `D > 3`, the exponent `1/(D−1)` is below the divergence threshold `1` of `MetatimeClock.powerClock_tendsto_atTop_iff`. If this rate is used as the clock demand, its integral to `T` is finite.

Using `|dS/dt|` as a registration demand is an interpretation. The extrapolation to `T` extends the semiclassical model past its regime of validity as `M` approaches the Planck mass.
