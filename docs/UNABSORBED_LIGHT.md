# Does "light never absorbed does not gravitate" survive the observations?

Branch `unabsorbed-light`. Inputs: [ONTOLOGY.md](ONTOLOGY.md) premises 14 to 18; [REGISTRATION_HEAT_LOG.md](archive/REGISTRATION_HEAT_LOG.md) §L, §M, §N; `RegistrationHeat/RadiationHorizon.lean`. Scripts: [`analysis/unabsorbed_light/`](../analysis/unabsorbed_light/README.md). New Lean: `RadiationHorizon` §6 (`Expansion.*`).

## Summary

Section N proved that, with the horizon's ledger charging a crossing pattern by the registrations its matter absorber makes of it, the curvature a stream sources is `f` times its stress, `f` the fraction eventually absorbed (`area_law_iff_fraction`). This page asks what that does to the expansion of the early universe and compares the result with measured values.

1. **The ledger fixes only the null–null equation, so it fixes `Ḣ`, not `H²`.** On a flat homogeneous expansion it reads `Ḣ = −4πG Σ fᵢ(ρᵢ + pᵢ)`. While the fractions are fixed, `3H² − 8πG Σ fᵢρᵢ` is a constant. Where a species stops being charged the constant jumps by `8πG ρ` of that species at that point (`Expansion.stop_one_jump`, proved). The Friedmann equation written with `f·ρ` is a different law: it agrees with the null–null equation exactly where `Σ ḟᵢρᵢ = 0` (`Expansion.naive_nullNull_iff`, proved). Both are computed below; the null–null one ("R") is the one section N implies.
2. **The decisive species is the neutrino, not the photon.** Photons scatter on free electrons until last scattering, so whether they gravitate before `z ≈ 1100` turns on whether a scattering is an absorption. Neutrinos are never absorbed again after `T ≈ 1.5 MeV` (later absorption probability below `10⁻²⁰`). Nucleosynthesis (`T ≈ 1` to `0.07 MeV`) and the microwave background (`z ≈ 1000` to `3400`) both measure their gravitating energy.
3. **If free-streaming neutrinos do not gravitate (classifications B, C, C′), the ledger conflicts with the data.** Predicted `Y_p = 0.195` against `0.2453 ± 0.0034` (−15σ). The gravitating radiation at the CMB is equivalent to `N_eff ≈ −0.2`, against `2.99 ± 0.17` (−19σ). The neutrino free-streaming phase shift is predicted to be absent. If in addition the photon bath never gravitates (C), there is no matter–radiation equality at all, and `Y_p = 0.086`.
4. **Only classification A is compatible with the background observables.** In A, scattering counts as absorption and every neutrino is charged its full energy. Nucleosynthesis is then exactly standard. The damping-tail proxy gives `N_eff ≈ 3.30` (+1.8σ). Two costs remain. Keeping `θ*` fixed needs `H₀` lower by 4.1%. A superhorizon proxy for the early integrated Sachs–Wolfe effect gives +51%. Neither is settled at background level, and the ledger does not fix the perturbation equations (§2(d)). A needs two readings that the premises do not decide, and the second runs against §M: there the matter part of a moving pattern is `m²/E`, which is `10⁻¹⁶` of a neutrino's energy during nucleosynthesis.
5. **The smallest change that removes the conflict** is to let the horizon's own record register what crosses it. This is premise 18 applied at every local horizon, with D¹²'s arrivals extended to light. Then `f = 1` for everything that crosses and the expansion is the standard one. The change contradicts no proved theorem. It retires the CONSEQUENCE paragraph of §N(c) ("light that is never absorbed does not gravitate"), which is a reading, and §L(f)'s answer, which was derived under the emitter ledger. **Settled by the premises (lead's reading, 19 December 2026):** premise 1 says "Clock rates depend on mass and energy", with no restriction to absorbed energy, and premise 6 makes the horizon's entropy the registrations the outside can no longer make, the absorption of a crossing pattern among them. So `f = 1`, and the absorbers' ledger is not the programme's. See REGISTRATION_HEAT §N(f).

## 1. What the ontology classifies as unabsorbed light

The deciding statements are §L's `record_blind_iff` (the record is blind to the unread part exactly when the read sector's history is the same with it and without it), the absorption witness `Witness.absorb` (absorption is the read sector taking up the light's content: a swap, after which the count has advanced by one bit), and §M's `countRate_eq_zero_iff_tied` (the record keeps no count of a pattern exactly when none of its energy is tied up). Section N's ledger charges a crossing pattern `f · e`, with `e` its energy and `f` the fraction of crossing patterns absorbed beyond the cut (`Absorbers.ledger`).

**Scattering (Thomson, Compton).** A scattering is not blind: the scattering electron's history depends on the pattern. Its momentum changes, and the baryons' acoustic motion before last scattering is that dependence, measured. So `record_blind_iff` says scattering is an interaction with the record. It does not say the scattering is an absorption in the witness's sense, where the whole content of the light enters the read sector. In elastic (Thomson) scattering the pattern's frequency in the electron's frame and much of its polarisation leave with the outgoing pattern; the CMB's polarisation is made this way. What the electron takes up is the momentum transfer, and the energy it registers per scattering is the recoil and Doppler exchange: a fraction about `4kT_e/m_ec² − hν/m_ec²` of the photon energy, about `2 × 10⁻⁶` at `z = 1100` and of order one at `T ≈ 0.1 MeV`. Two readings are consistent with the premises:
- *A-reading:* a scattering is an absorption followed by a new emission. The whole pattern is charged (`f = 1` per scattering).
- *C-reading:* only the energy the electron registers is charged; a scattered pattern is otherwise unabsorbed.
**The premises do not decide between them.** `record_blind_iff` decides only that scattering is not blind. The witness fixes what absorption is for a swap. Nothing in §L or §M says whether an elastic exchange that leaves the pattern's frequency and phase on the outgoing pattern is a swap.

**Photons in the bath before last scattering.** A-reading: `f = 1` for `z ≳ 1100`, since the Thomson optical depth to the future is `≫ 1`. C-reading: `f = 1` only while true absorption (double Compton, bremsstrahlung, and pair processes above `T ≈ 20 keV`) outruns the expansion, that is for `z ≳ 2 × 10⁶` (thermalisation, recalled), and `f ≈ 0` from there to last scattering. Both readings give `f = 1` during nucleosynthesis: at `T ≈ 1 MeV` pair processes and inelastic Compton exchange are fast.

**The microwave background after last scattering.** A-reading: `f(z) = 1 − e^{−τ(z)}`, `τ(z)` the Thomson depth from `z` to the end of the future. Computed: `f(z*) = 0.67`, `f(z = 10) = 0.054` (reionisation, `τ ≈ 0.054`), `f(0) = 8.1 × 10⁻⁴`. C-reading: only true absorption, which is negligible at the spectrum's peak. The estimate (not computed) is `f < 10⁻³`, mostly free–free absorption of the low-frequency tail and dust.

**Can absorption in the far future make `f` large?** No. With the observed `Λ`, electron density falls as `a⁻³` while the expansion becomes exponential, so the Thomson depth from today to the end of the future converges: computed `τ_future = 8.1 × 10⁻⁴`. Without `Λ`, in a matter-dominated future, it still converges, to about `2 × 10⁻³`. Only a recollapse would absorb everything. The ledger itself is consistent with future absorption: §N(c) charges a crossing by its eventual absorber, and `no_scheduled_absorption` says only that no whole schedules one step of absorption for all histories. That fixes nothing about `f`. The bound on `f` comes from the observed electron density and expansion.

**Starlight.** Inside galaxies, dust absorbs and re-emits a sizeable part (recalled: the infrared background is comparable to the optical one), so for that part `f ≈ 1`. Light that escapes has `f ≪ 1`, the sky being dark. The extragalactic background has `Ω ≈ 10⁻⁸` (recalled), so its `f` affects no observable here.

**Neutrinos.** Before `T ≈ 1.5 MeV` they are absorbed and re-emitted by weak processes faster than the expansion. The probability that a neutrino present at `T` is absorbed again is `f_ν(T) = 1 − exp(−(T/T_dec)³/3)`, since the weak rate over the expansion rate is `(T/T_dec)³` in the radiation era. Results are given for `T_dec = 1.0`, `1.5` and `2.5 MeV`. After decoupling, the probability of capture on matter is below `10⁻²⁰` (estimate). Whether a neutrino is light in premise 15's sense is a separate question:
- *It keeps a count.* Its flavours oscillate, so its mass eigenstates have phases that advance along it, and it is not timeless. Under §M's `CountRatioIsProperRate` (a NAMED HYPOTHESIS), a pattern with `|v| < 1` keeps a count, and by `countRate_eq_zero_iff_tied` some of its energy is tied up.
- *How much is tied up.* §M's `energy_momentum` (COMPARISON) gives `tied × E = m²`, so the tied fraction is `(m/E)²`. For the heaviest neutrino (`m ≈ 0.05 eV`, recalled) this is `≈ 3 × 10⁻¹⁶` at `T ≈ 1 MeV`, `≈ 0.008` at `z*` (mean energy `≈ 0.58 eV`), and `≈ 1` today.
- *Whether the untied part gravitates.* **Not determined by the premises.** Premise 15 defines light as what is not measured. §M's split of a moving pattern into tied and free rests on a named hypothesis and depends on the frame in which the record is at rest. Nothing says whether the free part of a pattern that does keep a count is charged like light (only if absorbed) or like matter (always). Classification A takes the second answer and B the first.

**Gravitational waves.** A ripple of spacetime's main mode (premise 16). Whether it is a pattern the record does not register (light) or part of the record's geometry is **not determined by the premises**. If it is light, `f ≈ 0`: absorption by matter is negligible. Numerically irrelevant either way: the stochastic background is `Ω_GW ≲ 10⁻⁸` (recalled, pulsar timing).

**Bound field energy inside matter** (the Coulomb energy of nuclei, about 0.1 to 1% of nuclear masses, recalled). Tied up, `f = 1`. It is part of the composite pattern's own energy, its rest energy (`energy_eq_action_mul_fullRate`, READING), and the record registers it as the measured inertial mass of the nucleus. It is not a free pattern.

## 2. From the ledger to an expansion rate

**(a) What the ledger fixes.** `area_law_iff_fraction` is a null–null statement: `f (2π/ħ ln 2) k·T k = σ k·R k` on every crossed generator. With several species, the null–null equation is `k·R k = 8πG Σᵢ fᵢ k·Tᵢ k`. On a comoving null vector of a flat homogeneous expansion, `k·R k = −2Ḣ (k⁰)²` and `k·Tᵢ k = (ρᵢ + pᵢ)(k⁰)²` (COMPARISON: standard FRW geometry; the repository does not build it on main). So

  `Ḣ = −4πG Σᵢ fᵢ (ρᵢ + pᵢ)`   (`Expansion.NullNull`, NAMED HYPOTHESIS)

Here `H` is the expansion rate along the comoving label. In the standard derivation (COMPARISON, Jacobson) the null–null equation fixes the field equation up to a term `Λ g`, and the conservation of `T` makes `Λ` constant. Here `Σ fᵢ Tᵢ` is not conserved when an `fᵢ` changes, so that step does not go through.

**(b) Proved (Lean, `RadiationHorizon` §6, all on `propext`, `Classical.choice`, `Quot.sound`).**

| Result | Statement | Status |
| --- | --- | --- |
| `lambdaEff_hasDerivWithinAt_zero`, `lambdaEff_const` | With `ρ̇ᵢ = −3H(ρᵢ + pᵢ)` and `NullNull` for fixed fractions on `[a, b]`, `3H² − 8πG Σ fᵢρᵢ` is constant on `[a, b]`. | THEOREM |
| `lambda_jump` | Fractions `f₁` on `[a, t_d]` and `f₂` on `[t_d, b]`: the constant after minus the constant before is `8πG Σ (f₁ᵢ − f₂ᵢ) ρᵢ(t_d)`. | THEOREM |
| `stop_one_jump` | One species charged in full before `t_d` and not after: the jump is `8πG ρ_γ(t_d)`. | THEOREM |
| `naive_nullNull_iff` | If `3H² = 8πG Σ fᵢρᵢ + Λ` holds identically, then where `H ≠ 0` the null–null equation holds exactly when `Σ ḟᵢρᵢ = 0`. | THEOREM |

**(c) What the jump means, in numbers.** Light that stops being charged leaves its density at that point in the expansion as a constant term. One boundary value has to be chosen:
- *Fixed early* (no constant term before): the late constant term is larger than the observed `Λ` by `ρ_γ(z*)/ρ_Λ = 1.1 × 10⁸` for photons at last scattering (classification A), and by `3 × 10³⁵` for neutrinos at `T = 1.5 MeV` (B). Both are excluded outright.
- *Fixed late* (`H₀` and today's `Λ` as observed, which is how the scripts integrate the null–null equation, closure "R"): the expansion before the change carries a negative constant term `−8πG ρ(t_d)`. For photons at last scattering this lowers `H(z*)` by 5.6%.

Both are the same family. `Λ` is the one integration constant, and the data fix it late.

**(d) The perturbations are not fixed by the ledger (derived; not formalised).** The null–null equation at every point and for every null vector gives `R_ab − 8πG S_ab = φ g_ab` with `S = Σ fᵢTᵢ`. The contracted Bianchi identity then requires `8πG ∇ᵃS_ab = −∂_b ψ` for a scalar `ψ`: the divergence of the charged stress must be a gradient, and `ψ` is then fixed up to a constant. In a homogeneous expansion this holds. With `f` varying from point to point (the future Thomson depth depends on the electron density along each future path), it is one extra scalar condition at every point on how `f` may vary. The ledger does not supply that condition, and for a generic `f` it fails, so no metric solves the equation. This is an **internal mismatch of §N's ledger with the field equation it is meant to source**, separate from the data: a fraction that depends on later absorption gives a source whose divergence is generically not a gradient. For the comparisons below it means that only background quantities are determined. The early ISW and the phase shift are given as proxies.

**(e) The naive closure.** `3H² = 8πG Σ fᵢρᵢ + Λ` is computed too, because it is the "modified Friedmann equation with `f·ρ_γ`". By `naive_nullNull_iff` it is not what §N sources while `f` changes; it would be sourced by a ledger that charges energy density rather than null flux.

## 3. The numbers

### Method: computed and recalled

**Computed here** (`run_all.py`; Python with numpy, scipy, CAMB 2.0.5):
- *Nucleosynthesis* (`bbn.py`). Neutron–proton weak rates in the Born approximation, normalised to `τ_n = 879.4 s`. Photon temperature from entropy conservation through e⁺e⁻ annihilation, with instantaneous neutrino decoupling for the temperatures. Expansion from f-weighted γ, e±, ν under each closure. `Y_p = 2X_n` at `T_D = 0.078 MeV`. The code's standard `Y_p` is 0.2529, high by 0.006 as expected without Coulomb and radiative corrections. Only differences are used, added to the precision standard value 0.2470 (recalled). Check: the code gives `ΔY_p = +0.0125` and `−0.0145` for `ΔN_eff = ±1`, against the recalled `0.013`.
- *Expansion from today to `z = 10⁷`* (`cosmo.py`). f-weighted photons and three massless neutrino species, baryons, CDM, Λ, at Planck's `ω_b = 0.02237` and `ω_c = 0.1200` (recalled). Closure R integrates `dE²/dz = 3 Σ fᵢ(1 + wᵢ)ωᵢ(z)/(1 + z)` up from `E(0) = h`. The photon fraction `f_γ = 1 − e^{−τ}` is integrated jointly, with `τ` from CAMB's standard opacity and the computed `H(z)`.
- *Check against CAMB, standard case.* `r_s = 144.38` against `144.45 Mpc`, `z_eq = 3403.1` against `3402.9`, `H(z)` agreeing to `2 × 10⁻⁵`, `θ*` to 0.06%. `h` was refitted to `100θ* = 1.04110` (0.6805 with massless neutrinos). Shifts are quoted against the code's own standard run.
- *Proxies.*
  - Damping: `r_D/r_s` at `z*` (diffusion length over sound horizon), mapped to `N_eff` by its slope when `N_eff` is varied at fixed `z_eq` (`ω_c` rescaled; slope `0.00519` per unit `N_eff`). This is the direction along which Planck's `N_eff` is measured.
  - Early ISW: the superhorizon potential `Φ/ζ = 1 − (H/a)∫da/H`, its change from `z*` to `z = 30`, relative to standard.
  - Phase shift: the free-streaming fraction of the gravitating radiation at `z = 3 × 10⁴`, relative to standard (the phase shift is proportional to it; recalled, Bashinsky and Seljak).

**Not modified, stated:**
- CAMB's Fortran sources. There is no compiler on the worker, so no perturbation-level Boltzmann run with f-weighted sources. The ledger does not define the perturbations anyway (§2(d)).
- The ionisation history's response to a changed `H` (recombination freeze-out depends on `H`; ignored).
- `z*` is held at CAMB's 1089.89.
- The extra neutrino heating from e± (`N_eff = 3.044` against 3).
- Massive-neutrino effects after `z ≈ 100`. In every classification the tied fraction `(m/E)² → 1` late, and `Ω_ν ≈ 0.0014` changes nothing here.
- D/H. Its sensitivity to the expansion rate is weaker than `Y_p`'s and in the same direction for these cases (recalled).

**Recalled, not looked up**, with confidence:

| Quantity | Value | Source | Confidence |
| --- | --- | --- | --- |
| `Y_p` measured | 0.2453 ± 0.0034 | Aver et al. 2021 (another determination, Izotov et al. 2014, 0.2551 ± 0.0022, would worsen B and C) | moderate |
| `Y_p` standard BBN at Planck `ω_b` | 0.2470 | PRIMAT, PArthENoPE | high |
| `N_eff` | 2.99 ± 0.17 | Planck 2018 TT,TE,EE+lowE+lensing+BAO | high |
| `z_eq` | 3402 ± 26 | Planck 2018 (derived assuming standard radiation) | high |
| `100θ*` | 1.04110 ± 0.00031 | Planck 2018 | high |
| `τ_reion` | 0.054 ± 0.007 | Planck 2018 | high |
| Early-ISW amplitude | 0.988 ± 0.027 | Kable, Addison & Bennett 2020 | low in the digits |
| Phase-shift amplitude / standard | ≈ 1, ± ~0.3 | Follin et al. 2015; Baumann, Green & Wallisch | low |
| `H₀` local | 73.04 ± 1.04 | SH0ES 2022 | high |
| `T₀`, `ω_γ` | 2.7255 K, 2.4728 × 10⁻⁵ | FIRAS | high |

Tensions are `(predicted − measured)/σ_measured`. Beyond about 5σ this is a linear extrapolation of a Gaussian and indicates scale only: the statement is "excluded".

### Classifications

| | Photons | Neutrinos after `T ≈ 1.5 MeV` |
| --- | --- | --- |
| STD | `f = 1` | `f = 1` |
| **A** | scattering is absorption: `f = 1 − e^{−τ(z)}` (1 before last scattering, 0.054 after reionisation, 8 × 10⁻⁴ today) | massive ⇒ charged in full, `f = 1` |
| **B** | as A | free-streaming ones not charged: `f_ν(T) = 1 − exp(−(T/T_dec)³/3)`, then `≈ 0` |
| **C** | the bath never gravitates, `f = 0` at all `z` (literal reading of the brief) | as B |
| **C′** | only true absorption counts: `f = 1` at `z ≳ 2 × 10⁶` (nucleosynthesis included), `0` after | as B. Equals B in nucleosynthesis and C at the CMB |
| C+ν | as C | as A (shows which species carries which effect) |

### Results (closure R, which §N implies; naive closure after the slash where it differs)

| Class | Observable | Predicted | Measured (recalled) | Tension |
| --- | --- | --- | --- | --- |
| STD | `Y_p` | 0.2470 | 0.2453 ± 0.0034 | +0.5σ |
| STD | `N_eff` (damping) | 3.044 | 2.99 ± 0.17 | +0.3σ |
| **A** | `Y_p` | 0.2470 (expansion exactly standard) | 0.2453 ± 0.0034 | +0.5σ |
| A | gravitating radiation beyond photons at `z*` (in `N_eff` units) | −0.29 / 1.57 | — | (enters the damping row) |
| A | `N_eff` (damping proxy, `z_eq` refitted) | 3.30 / 3.13 | 2.99 ± 0.17 | +1.8σ / +0.8σ |
| A | `z_eq` at Planck `ω_m` | 3420 / 3403 | 3402 ± 26 | +0.7σ / 0σ |
| A | `r_s` at fixed parameters | +1.07% / +0.08% | 144.43 ± 0.26 Mpc (in standard fits) | absorbed by `h` (next row) |
| A | `h` needed to keep `θ*` | −4.1% (`H₀` 67.4 → 64.6) / +0.9% (68.0) | 73.04 ± 1.04 (local) | −8.1σ / −4.9σ (standard: −5.5σ) |
| A | early ISW (superhorizon proxy) | 1.51 / 1.38 | 0.988 ± 0.027 | +19σ / +14σ **if the proxy held** (see below) |
| A | phase-shift amplitude | 1.00 | ≈ 1 ± 0.3 | 0σ |
| **B** | `Y_p` (`T_dec` = 1.0 / 1.5 / 2.5 MeV) | 0.1970 / 0.1953 / 0.1947 (naive 0.1986 / 0.1959 / 0.1948) | 0.2453 ± 0.0034 | −14.2 to −14.9σ |
| B | expansion rate at `T_D`, ratio to standard | 0.769 | — | (`N_eff^BBN` ≈ −0.6, extrapolated) |
| B | `N_eff` (damping proxy, `z_eq` refitted) | −0.25 / −0.53 | 2.99 ± 0.17 | −19σ / −21σ |
| B | `z_eq` at Planck `ω_m` | 5762 / 5756 | 3402 ± 26 | +91σ. Refitting needs `ω_c = 0.061`, and then `θ*` needs `H₀ ≈ 49` |
| B | phase-shift amplitude | 0 | ≈ 1 ± 0.3 | −3.3σ (low-confidence measurement) |
| **C** | `Y_p` | 0.0860 / 0.1171 | 0.2453 ± 0.0034 | −47σ / −38σ |
| C | gravitating radiation at all `z < 2 × 10⁶` | none (`N_eff`-equivalent −4.40) | 2.99 ± 0.17 | no equality; −43σ linear |
| C | `z_eq` | none (matter-dominated back to the last true absorption) | 3402 ± 26 | contradiction, no number |
| C | early ISW (proxy) | 0.0004 | 0.988 ± 0.027 | −37σ |
| C′ | `Y_p` | as B: 0.1953 | 0.2453 ± 0.0034 | −14.7σ |
| C′ | CMB rows | as C | | as C |
| C+ν | `Y_p` | 0.2107 / 0.2156 | 0.2453 ± 0.0034 | −10.2σ / −8.7σ |
| C+ν | `N_eff` (damping proxy, `z_eq` refitted) | −2.90 | 2.99 ± 0.17 | −35σ |
| C+ν | phase-shift amplitude | 2.45 | ≈ 1 ± 0.3 | +4.8σ |
| all | (e) local: any laboratory or solar-system test of free radiation as a source | none exists | — | not tested |

**On the early-ISW proxy for A.** Under A the superhorizon potential rises slightly across last scattering (`Φ/ζ` from 0.6333 at `z = 1500` to 0.6352 at `z*`, where the standard one falls from 0.6290 to 0.6241), and then decays to 0.6005 at `z = 30` (standard 0.6012). The net change from `z*` to `z = 30` is −0.0347`ζ` against −0.0229`ζ`: 1.51 times standard. The source loses the photons' share (15% of the density at `z*`) within `Δz ≈ 100`. The proxy shows that this is an order-one change in the potentials after last scattering. It cannot give the observed amplitude at `ℓ ≈ 100` to `300`, and the perturbation equations it would need are not fixed (§2(d)). The row is a pointer to the decisive test, not a measured exclusion.

**(e) Local tests.** No laboratory or solar-system measurement bears on whether free radiation is a source.
- Kreuzer (1968, recalled: active and passive mass of fluorine and bromine equal to `5 × 10⁻⁵`) and lunar laser ranging (Bartlett and van Buren 1986, recalled: about `4 × 10⁻¹²`) test bound electrostatic energy. That is tied up and has `f = 1` in every classification.
- Radiation inside stars is continually absorbed (`f = 1`), and at the solar centre it is `3 × 10⁻⁹` of the rest energy (computed from `aT⁴` at `1.57 × 10⁷ K`).
- Sunlight in flight inside 1 AU carries `1.1 × 10⁻¹⁸` of the Sun's mass (computed), about eight orders below the precision of the solar `GM`.
- Light deflection and gravitational redshift treat light as something acted on, not as a source.

The question is decided only by cosmology.

## 4. Verdict

**Which classification survives.** Only A is compatible with nucleosynthesis and with the background CMB observables: `Y_p` as standard, `N_eff` from the damping proxy within 1.8σ. A has two costs. Keeping `θ*` needs `H₀` 4% lower, which worsens the existing local-`H₀` tension from 5.5σ to 8.1σ. The potentials after last scattering also change at order one, and only a perturbation calculation can turn that into a tension; the ledger does not yet define one. B, C, C′ and C+ν each conflict with nucleosynthesis (8.7 to 47σ) and with the CMB's gravitating radiation (19σ or more).

**The exact statement of the conflict.** Section N's ledger charges a crossing pattern only for its later absorption by matter, so the curvature it sources is `Σ fᵢ Tᵢ`. Neutrinos are not absorbed again after `T ≈ 1.5 MeV` (`f_ν < 10⁻²⁰`). The data need their energy to source the expansion in two places:
- from `T ≈ 1` to `0.07 MeV`: `Y_p = 0.2453 ± 0.0034` allows the expansion rate there to differ from standard by about 2% per σ, and `f_ν ≈ 0` lowers it by 23% (ratio 0.769);
- at `z ≈ 1000` to `3400`: `N_eff = 2.99 ± 0.17` of gravitating radiation beyond the photons, and `f_ν ≈ 0` gives about 0.

So either free-streaming neutrinos are not light in premise 15's sense and are charged in full (A's reading, not decided by the premises, and in tension with §M's tied fraction `(m/E)²`), or the ledger is contradicted at 15σ (`Y_p`) and 19σ (`N_eff`). The photons are a smaller and cleaner case. With scattering counted as absorption, they gravitate in full until last scattering and only the post-recombination potentials are affected. If scattering is not counted, the CMB has no matter–radiation equality.

**The smallest change that removes it, and what it touches.**

1. **The horizon's record registers what crosses it** (recommended). Premise 18 says that at a horizon the exchange that leaves no record becomes a measurement. Read at every local horizon, which is where the field equation is derived, it makes the horizon's record the registrar of crossing light. Concretely, D¹²'s `LostRegistrars.arrivals`, now the emitters' lost ticks, is extended to light arriving at its boost energy at the floor. In §N's terms this is `Absorbers` with the absorber the horizon's record, `D = 1` and `f = 1`.
   - *Supplied by:* `exists_absorbers`, which gives it for `f = 1`.
   - *Gives:* `flux_all` (`flux_is_lost_heat` on the whole cone) and `area_law_iff_fraction` with `f = 1`, the standard source. Every row above then reads as STD.
   - *Leaves standing:* `unabsorbed_flux_fails` (a theorem about the emitter ledger, which this retires for light); §L's `record_blind_iff`, `light_adds_no_ticks` and `light_adds_no_heat` (about the main 3+1 record, untouched); `emitter_not_timeless` and `timeless_terms_vanish` (light is still no emitter and keeps no count of its own; its charge is the horizon's registration). The §6 theorems remain true, with no jump.
   - *Contradicts* no theorem. It overturns two readings. One is the CONSEQUENCE of §N(c), "light that is never absorbed does not gravitate". The other is §L(f)'s answer that the horizon counts light only through absorption beyond the cut, which was derived under the emitter ledger. It also removes §2(d)'s integrability problem, since with `f = 1` the source is conserved.
   - *Owner's decision:* whether premise 18's measurement at a horizon applies to light crossing a local horizon.
2. **Charge at emission by matter.** Every relic photon and neutrino was emitted by matter, so `f = 1` and the data are met. No theorem is contradicted. It sits badly with D″'s meaning of the ledger ("registrations the outside can no longer make"): an emission's registrations were made outside, before the crossing.
3. **Keep the ledger and adopt A's readings.** Scattering is absorption, and a pattern that keeps any count is charged its whole energy. This keeps "never-absorbed light does not gravitate" for photons after reionisation (`Ω_γ f ≈ 4 × 10⁻⁸` today, unobservable). It leaves A's open costs (`H₀`, post-recombination potentials) and the integrability condition of §2(d) at last scattering. It conflicts with no theorem, but it is opposite to §M's `energy_momentum` reading, where the matter part of a moving pattern is `m²/E`.

`docs/ONTOLOGY.md` is not edited. Premises are the owner's.

## Assumptions, in one place

- §N's ledger, with `σ` normalised to `8πG` and the flat FRW null–null contraction `k·R k = −2Ḣ(k⁰)²` (COMPARISON), gives the expansion. Only the null–null part is used.
- Densities of each species change only by the expansion (`ρ̇ = −3H(ρ + p)`): the energy of a species is conserved apart from exchange, which does not change the totals used here.
- Fractions:
  - Thomson depth from CAMB's standard ionisation history, with no feedback of the changed `H` on recombination;
  - neutrino re-absorption probability `1 − exp(−(T/T_dec)³/3)` with `T_dec` from 1 to 2.5 MeV;
  - C′'s thermalisation redshift `2 × 10⁶` (recalled).
- Proxies (damping ratio mapped along the `N_eff` direction, superhorizon potential, free-streaming fraction) stand in for a Boltzmann calculation the ledger does not yet define.
- Measured values are from memory (table above), as the brief asked; none was looked up.
