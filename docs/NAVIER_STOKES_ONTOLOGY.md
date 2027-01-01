# Navier–Stokes blowup from premise to theorem

This page follows one chain: from a clocked Navier–Stokes blowup to a bounded, global trajectory of the prime-oscillator substrate whose readout is the blowing-up flow. Each step names its Lean theorem and its assumptions. The detailed notes are [METATIME_BLOWUP.md](METATIME_BLOWUP.md), [EMERGENT_NAVIER_STOKES.md](EMERGENT_NAVIER_STOKES.md) and [GLOBAL_MARKOV.md](GLOBAL_MARKOV.md).

## The premises

The programme takes these as given.

- Reality is unclocked. Time emerges from registration and measurement.
- "High-dimensional" means many degrees of freedom. Spacetime is downstream of a higher-dimensional substrate.
- The substrate is modelled by prime-rooted oscillators: the ℓ² state space `State` of `PrimeOrbitStates`, in which mode `n` turns at the frequency `log n`, a sum of prime frequencies `log p` (`evolve`, `rotation`, `evolve_isometry`).
- The clocked three-dimensional Navier–Stokes flow is a shadow of the substrate. Blowup is the point where the clocked model needs the higher-dimensional description.

Three mathematical or physical inputs enter the Lean as named hypotheses.

- **Leray's bound** (1934): a smooth solution that blows up at `T★` has `‖u(t)‖_∞ ≥ A (T★ − t)^{-1/2}`. It is a published theorem, not yet formalised here; the formalisation is on branch `leray-bound`. With a smooth bounded force it holds with force-dependent constants.
- **The Leray energy inequality**: the kinetic energy `‖u(t)‖₂²` stays below some `E₀ > 0` on `[0, T★)`. For a smooth finite-energy solution without forcing this is the energy identity, and `E₀` is the initial energy. With forcing, the force must be bounded in `L²` on `[0, T★)`. It enters as the structure `EnergyBound`.
- **Premise P**: a registrar must resolve the flow down to the viscous scale `ν/‖u‖_∞`, at a write rate of at least `κ (L ‖u‖_∞/ν)³` per unit coordinate time. This is the programme's physical input.

## Which inputs would the unforced example supply?

The [Workshop comparison](https://github.com/todd866/workshop/blob/64d5d6be8635ff9e9fd3828106bf91d50c55854c/checks/cut-readout/README.md#a-fluid-estimate-that-supplies-a-missing-hypothesis) takes the whole-space estimates in [Paper IV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/388.md) as hypotheses. For a smooth finite-energy unforced trajectory at fixed positive viscosity, the energy identity gives the energy bound. With `r = √(T★ − t)`, the terminal profile has squared L² mass at least `m c r` in a ball of radius `c r` about the singular site. The squared L² error is at most `A² r`. Choosing `c = 4A²/m` leaves a positive multiple of `r` inside a volume proportional to `r³`. Hence the peak speed is at least a constant times `1/r` near the endpoint.

**Premise P remains an extra assumption.** With fixed `L`, its proposed rate diverges. If the box shrinks with `L = c r`, the upper speed estimate makes `(L ‖u‖_∞/ν)³` bounded. Neither calculation establishes how often a physical detector must write or how much heat it releases. The linked Lean checks cover scalar implications. Identifying the PDE trajectory with the abstract state space below remains a separate step.

## The chain

**1. The clocked blowup.** OpenAI's earlier forced Lean construction of a finite-time blowup builds and passes Comparator against Formal Conjectures' statements (C) and (D) ([METATIME_BLOWUP.md](METATIME_BLOWUP.md)). It is a theorem about the clocked equation on `ℝ³ × [0, ∞)`, with time a coordinate given before any measurement. Nothing below disputes it. In the Lean, a clocked solution is `EmergentNavierStokes.ClockedSolution`: a curve `u` with `du/dt = F(u)` on `[0, T★)` for an arbitrary vector field `F`.

**2. Registration and emergent time.** Registered time is `τ(t) = ∫₀ᵗ w(u(s)) ds` for the Premise P clock `w`. Leray's bound makes it diverge as `t → T★⁻` (`LerayRegistration.demand_diverges`). In `τ` the history solves `dv/dτ = F(v)/w(v)`, and the inverse clock `σ` is a strictly increasing bijection of `[0, ∞)` onto `[0, T★)` (`EmergentNavierStokes.emergent_global`, `navierStokes_emergent_global`). The blowup sits at `τ = +∞`. *Assumes*: Leray's bound, Premise P.

**3. Degrees of freedom grow.** Two counts diverge as `t → T★⁻`.

- Premise P's count of resolved cells, `modeCount = (L ‖u‖_∞/ν)³ ≥ (L A/ν)³ (T★ − t)^{-3/2}` (`LerayRegistration.modeCount_ge`, `modeCount_tendsto`, `no_fixed_dimension`).
- The capacity count. The three-dimensional peak is a coherent readout, the sum of the mode amplitudes. By Cauchy–Schwarz, a state on `n` modes has `peak² ≤ n ‖x‖²` (`NavierStokesSubstrate.peak_sq_le`). So a substrate state of energy at most `E₀` that carries the peak `U(t)` has at least `U(t)²/E₀ ≥ A²/(E₀ (T★ − t))` active modes (`required_modes`), and this diverges (`requiredModes_tendsto`). The spread state attains the bound (`spread_extremal`).

*Assumes*: Leray's bound and Premise P for the first count; Leray's bound and the energy inequality for the second.

**4. The prime-oscillator substrate.** `BlowupHandover.handover` showed that the prime sector holds fields with as many active modes as the clocked model demands, with zero Galerkin advection and simultaneous return. Its witness `firstModes n` has energy `n`, which diverges. That is the wrong picture of a finite-energy flow. `NavierStokesSubstrate` replaces it with `spread E n`, amplitude `√(E/n)` on each of `n` modes: energy `E`, exactly `n` active modes, peak `√(n E)` (`spread_norm_sq`, `spread_active`, `spread_peak`). The log-frequency evolution keeps the energy, the active modes and the peak (`evolve_isometry`, `evolve_activeOn`, `peak_evolve`).

The capstone is `NavierStokesSubstrate.substrate_global`. From a clocked solution with Leray's bound, the energy bound and the Premise P clock it gives, together:

- the emergent solution `v = u ∘ σ` of step 2;
- a substrate trajectory `Φ τ = evolve τ (spread E₀ (N τ))`, defined at every real `τ`, with `‖Φ τ‖² = E₀` for every `τ`;
- exactly `N τ` active modes, with `N τ` at least the Premise P count and `‖u(σ τ)‖²/E₀`;
- `peak (Φ τ) ≥ ‖u(σ τ)‖`, so the substrate can carry the clocked peak, and every substrate state that does so within the flow's energy needs at least `‖u(σ τ)‖²/E₀` modes;
- `N τ → ∞` and `‖u(σ τ)‖ → ∞` as `τ → ∞`.

So the three-dimensional blowup is the readout of a substrate trajectory that is bounded in energy and global in registered time, with no singular `τ`. The divergence lives in the clocked peak and in the count of active degrees of freedom, and in both only as `τ → ∞`. *Assumes*: Leray's bound, the energy inequality, Premise P.

This is a representation and consistency theorem. It does not derive the Navier–Stokes dynamics from the substrate dynamics.

**5. Coherence.** The coherent peak is a limit, never a state the substrate holds. For positive amplitudes on three distinct primes, the readout `a p^{-iτ} + b q^{-iτ} + c r^{-iτ}` reaches its capacity `a + b + c` only at `τ = 0` (`coherent_only_at_zero`, `readout_lt_capacity`). The proof uses the `ℚ`-linear independence of the prime logarithms (`PrimePhaseCycles.modeEnergy_linearIndependent`). Two primes are not enough: they realign periodically (`PrimePhaseCycles.pairwise_beat`). Along one sequence of return times `τ_k → ∞` the readout tends to its capacity (`coherent_peak_approached`, from `OrbitSector.simultaneous_return`).

For the spread state the readout is a Dirichlet mode sum. Divided by the peak and with the overall phase `N^{-iτ}` removed, it is the hard-edge discrete coherence `Σ_{j ≤ N} (j/N)^{-iτ}/N` of `CoherenceEdgeLaw` (`spread_readout_coherence`). Given that module's `MellinExpansion` premise for the hard edge, the normalised readout misses the continuum coherence `φ̃(1 − iτ)` by at least `(‖ζ(iτ)‖ − err)/N` (`spread_readout_floor`, from `CoherenceEdgeLaw.zeta_floor`). At finite `N` the readout carries the discreteness of its modes. *Assumes*: `MellinExpansion` for the hard edge.

**6. Thermal time.** `MarkovTick` places Kim's global Markov theorem in the programme ([GLOBAL_MARKOV.md](GLOBAL_MARKOV.md)). The evolution time in Kim's bound is the modular parameter of thermal time (`kimEvolution_time`). The screening length is at most linear in `βJ` (`decayLength_le`), and a nonlocal record costs Landauer free energy (`landauer_nonlocal`). Temperature sets a spatial registration horizon, as registration demand sets the temporal horizon in steps 2–3. This link is a parallel, not a composition: no theorem here feeds the Markov bounds into `substrate_global`. *Assumes*: Kim's Theorems 1 and 2 as premises on real numbers.

## Theorems

| Theorem | Module | Statement | Hypotheses |
| --- | --- | --- | --- |
| `demand_diverges` | `LerayRegistration` | Premise P demand diverges at `T★` | Leray, Premise P |
| `global_in_registered_time` | `LerayRegistration` | registered time maps `[0, T★)` onto `[0, ∞)` | Leray, Premise P |
| `modeCount_ge`, `modeCount_tendsto`, `no_fixed_dimension` | `LerayRegistration` | resolved cells `≥ (L A/ν)³ (T★ − t)^{-3/2} → ∞` | Leray |
| `dimension_grows_in_registered_time` | `LerayRegistration` | past some `τ₀`, more than `n` degrees of freedom | Leray, Premise P |
| `emergent_global` | `EmergentNavierStokes` | `v = u ∘ σ` solves `dv/dτ = F(v)/w(v)` for all `τ > 0` | divergent registered time |
| `navierStokes_emergent_global` | `EmergentNavierStokes` | a blowing-up solution is global in emergent time | Leray, Premise P |
| `handover` | `BlowupHandover` | the prime sector holds every demanded mode count, advection-free | Leray |
| `peak_sq_le`, `peak_le`, `modes_needed_of_energy` | `NavierStokesSubstrate` | `peak² ≤ #modes · ‖x‖²`, so `#modes ≥ P²/E` | none |
| `spread_norm_sq`, `spread_active`, `spread_peak`, `spread_extremal` | `NavierStokesSubstrate` | energy `E`, `n` modes, peak `√(nE)`, bound attained | none |
| `evolve_activeOn`, `peak_evolve` | `NavierStokesSubstrate` | evolution keeps active modes and peak | none |
| `required_modes`, `requiredModes_tendsto` | `NavierStokesSubstrate` | `#modes ≥ U²/E₀ ≥ A²/(E₀(T★ − t)) → ∞` | Leray, energy inequality |
| `substrate_global` | `NavierStokesSubstrate` | bounded global substrate trajectory behind the blowup | Leray, energy inequality, Premise P |
| `coherent_only_at_zero`, `readout_lt_capacity` | `NavierStokesSubstrate` | three primes align only at `τ = 0` | none |
| `coherent_peak_approached` | `NavierStokesSubstrate` | readout tends to capacity along return times | none |
| `spread_readout_coherence`, `spread_readout_floor` | `NavierStokesSubstrate` | spread readout is the hard-edge coherence; ζ floor | `MellinExpansion` |
| `zeta_floor`, `coherence_exact` | `CoherenceEdgeLaw` | discrete coherence misses the continuum by `≥ (‖ζ(it)‖ − err)/N` | `MellinExpansion` |
| `kimEvolution_time`, `decayLength_le`, `landauer_nonlocal` | `MarkovTick` | thermal tick, screening length, Landauer cost | Kim's theorems |

Every theorem listed depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What is not shown

- The Navier–Stokes dynamics is not derived from the substrate dynamics. `Φ` is built from the flow's peak speed and the energy bound; the substrate's own evolution is the uncoupled log-frequency rotation.
- Leray's bound and the energy inequality are hypotheses. A blowup theorem that supplies them, such as a formalised Leray bound from branch `leray-bound`, would discharge them.
- `peak` is the coherent capacity, an upper bound for the point readout. The theorem matches the clocked peak speed by capacity, `peak (Φ τ) ≥ ‖u(σ τ)‖`; it does not identify a particular spatial point of the flow with a particular phase alignment.
- Premise P is a physical premise of the programme, not a theorem.
