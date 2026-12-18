# Premise P from the bath model: which clock diverges

`navierStokes_emergent_global` ([EMERGENT_NAVIER_STOKES.md](EMERGENT_NAVIER_STOKES.md)) shows that a Navier–Stokes flow obeying Leray's lower bound is global in registered time, but it *assumes* the clock: Premise P, `w = κ (L ‖u‖_∞/ν)³ + w₀`. A referee can reply that the clock was chosen to make the result true. This note asks what the oscillator bath model ([OSCILLATOR_NAVIER_STOKES.md](OSCILLATOR_NAVIER_STOKES.md)) gives instead, if a tick is an irreversible registration event: something leaving the resolved shadow for the bath and not coming back (`PrimeArrow`).

The answer depends on what is counted. Counting energy fails. Counting channels works, provided the precision of a channel is relative to the state and not a fixed energy.

Lean: [`EnergyClock`](../lean/mathlib/Unification/OscillatorNavierStokes/EnergyClock.lean), [`ChannelCount`](../lean/mathlib/Unification/OscillatorNavierStokes/ChannelCount.lean), [`RegistrationClock`](../lean/mathlib/Unification/OscillatorNavierStokes/RegistrationClock.lean), all imported from `Unification.OscillatorNavierStokes`. No `sorry`; `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

## 1. Obstruction: a clock that counts energy quanta converges

Let the clock count the energy the bath gains in quanta of a fixed size `ε₀ > 0` (a Landauer-style cost per tick): `w_E = (d/dt bath energy) / ε₀`.

| Statement | Theorem |
| --- | --- |
| `∫₀ᵗ w_E = (B(t) − B(0)) / ε₀` along every solution of the whole | `energyClock_integral` |
| if the nonlinear term does no work, `∫₀ᵗ w_E ≤ (E_shadow(0) + B(0)) / ε₀` for every `t` | `energyClock_integral_le` |
| so `∫₀ᵗ w_E` does not tend to `+∞` along any nontrivial filter, in particular as `t → T★⁻` | `energyClock_not_tendsto`, `galerkin_energyClock_not_tendsto` |
| Markov limit: along a solenoidal real Galerkin Navier–Stokes solution, `∫₀ᵗ viscousLoss/ε₀ = (E(0) − E(t))/ε₀ ≤ E(0)/ε₀` | `navierStokes_energy_hasDerivAt`, `viscousClock_integral_le`, `viscousClock_not_tendsto` |

The continuum form is Leray's energy inequality `2ν ∫₀ᵗ ‖∇u‖² ≤ ‖u₀‖²`, which holds up to and through a singular time. **A finite-energy flow can register only finitely many events of fixed energy cost.** No clock that charges a fixed energy per tick can make a finite-time singularity global in registered time.

The same holds for a channel count with a fixed energy threshold. If a mode is "active" when its energy `|ûₖ|²` is at least a fixed `δ > 0`, then

    Σ_{active k} ν|k|² ≤ Σ_k ν|k|² |ûₖ|² / δ = viscousLoss / (2δ),

(`sum_filter_le_div`, `galerkin_thresholdClock_le`). So every clock bounded by it has registered time at most `E(0)/(2δ)` (`thresholdClock_integral_le`). A fixed threshold is an energy quantum `2δ` in disguise.

## 2. No divergence inside a fixed truncation

In a Galerkin truncation `T` every profile is registered by the whole of `T.K`, so the channel clock is at most the constant `ν Σ_{k ∈ T.K} |k|²` (`channelClock_le_truncation`, `galerkin_channelClock_le`). A clock it dominates registers at most `(ν Σ_{T.K} |k|² + w₀) t` by time `t` (`truncated_clock_integral_le`). This is consistent: Galerkin Navier–Stokes does not blow up. **Any divergence of a channel clock belongs to the continuum limit, where the number of channels is unbounded.**

## 3. The channel clock (B)

In the bath model every wavevector `k` has its own bath, which in the Markov limit drains the mode at the leak rate `γₖ = ν|k|²` (`viscousRate`; `viscousRate_eq_leak`). The channel clock counts the bath channels that must fire to register the state, each weighted by its leak rate.

**Definition** (`channelClock`). Let `a = (|ûₖ|)ₖ` be the amplitude profile. Its ℓ¹ readout is `Σₖ aₖ` (`readout`); on the torus it bounds the peak speed, `‖u‖_∞ ≤ Σₖ |ûₖ|`. A finite set `S` of modes *registers* `a` to relative precision `θ ∈ (0, 1)` if `Σ_{k ∈ S} aₖ ≥ θ Σₖ aₖ` (`Registers`). The channel clock is the least total leak rate of a registering set:

    w_C(a) = inf { Σ_{k ∈ S} ν|k|² : S registers a to precision θ }.

**Why this definition.** "Active" has to be precise to be a theorem, and the two obvious choices fail. With a fixed energy threshold the clock converges (§1). With the support (threshold zero), the count is infinite for every field with infinitely many nonzero Fourier coefficients, so it says nothing. A threshold relative to the state works. The registered channels are those needed to reproduce a fixed fraction of the state's coherent readout, the quantity that blows up. A summable profile always has such a finite set (`exists_registers`).

| Step | Statement | Theorem |
| --- | --- | --- |
| B1 capacity | a finite `S` carrying ℓ¹ amplitude `R ≥ 0` with energy `≤ E` has `\|S\| ≥ R²/E` (Cauchy–Schwarz) | `capacity` |
| B2 weak | `k ≠ 0 ⇒ \|k\|² ≥ 1`, so `Σ_S \|k\|² ≥ \|S\| − 1` | `one_le_waveNormSq`, `card_sub_one_le_sum_waveNormSq` |
| B2 packing | the box `max_j \|kⱼ\| ≤ r` holds `(2r+1)³` points, so `Σ_S \|k\|² ≥ (r+1)² (\|S\| − (2r+1)³)` | `card_box`, `packing` |
| B2 exponent | `Σ_S \|k\|² ≥ \|S\|^{5/3}/50 − 5` for every finite `S ⊂ ℤ³` | `sum_waveNormSq_ge_pow_five`, `sum_waveNormSq_ge` |
| B3 one state | `Σ_S ν\|k\|² ≥ ν((R²/E)^{5/3}/50 − 5)` | `registration_cost_ge` |
| clock bound | with `0 ≤ P ≤ Σₖ aₖ` and every finite `Σ_S aₖ² ≤ E₀`: `w_C ≥ ν(((θP)²/E₀)^{5/3}/50 − 5)` | `channelClock_ge` |
| Leray rate | if `P ≥ A(T★ − t)^{-1/2}`: the floor is `≥ K (T★ − t)^{-5/3} − 5ν`, `K = ν((θA)²/E₀)^{5/3}/50` | `channelFloor_ge_leray` |
| divergence | a rate `≥ K(T★ − t)^{-5/3} − C` has `∫₀ᵗ → ∞` as `t → T★⁻` | `integral_tendsto_of_ge_power` |
| energy from the bath | in every truncation, along a physical path of the Galerkin whole, `Σ_S aₖ² ≤` conserved total energy | `galerkin_channel_energy_le` |

**Continuity.** `w_C` is an infimum over finite sets and is not continuous in the state. The emergent-time theorem needs a continuous positive clock, so it uses the *channel floor* (`channelFloor`, `channelMinorantClock`):

    w_min(x) = ν · max(0, ((θ P(x)⁺)²/E₀)^{5/3}/50 − 5) + w₀,

a continuous function of a continuous readout functional `P`. It lies below `w_C + w₀` (`channelFloor_le_channelClock`), so a divergence of its registered time forces one for the channel clock itself.

**Capstone** (`bath_channel_clock_global`). Let `u` solve `du/dt = F(u)` on `[0, T★)` in any normed space. Assume along the path: a nonnegative summable mode profile; a continuous readout `P` at most its ℓ¹ readout; every finite mode-energy sum at most `E₀`; and `P(u(t)) ≥ A (T★ − t)^{-1/2}`. Then:

1. `w_min(u(t)) ≤ w_C(u(t)) + w₀`;
2. `w_min(u(t)) ≥ K (T★ − t)^{-5/3} − 5ν + w₀`;
3. the registered time `∫₀ᵗ w_min` diverges as `t → T★⁻`;
4. so does `∫₀ᵗ w` for every interval-integrable rate `w ≥ w_C + w₀`;
5. the flow is global in registered time: `σ` maps `[0, ∞)` strictly increasingly onto `[0, T★)` and `v = u ∘ σ` solves `dv/dτ = F(v)/w_min(v)` at every `τ > 0` (`EmergentNavierStokes.emergent_global`).

`navierStokes_channel_global` is the same statement with `P = ‖·‖`, next to `navierStokes_emergent_global`. **Premise P is not assumed.** The clock is read off the bath: its weights are the bath's leak rates, and its count is forced by Cauchy–Schwarz and the lattice.

### Hypotheses, named

- **Leray's lower bound** on `‖u(t)‖_∞` (Leray 1934; being formalised on branch `leray-bound`), transferred to the ℓ¹ readout by `‖u‖_∞ ≤ Σ|ûₖ|`. Both enter as path hypotheses (`hLeray`, `hread`).
- **Energy bound** `Σ_S |ûₖ|² ≤ E₀` (`hen`): the Leray–Hopf energy inequality in the continuum. In every truncation it follows from conservation of the whole (`galerkin_channel_energy_le`).
- **Summability** of `|ûₖ|` (`hsum`): true for a smooth solution before `T★`.
- **The ontological input** is stated in §5.

## 4. Exponents against Premise P

| Clock | Rate lower bound near `T★` | Registered time near `T★` | Diverges |
| --- | --- | --- | --- |
| energy quanta `ε₀` (§1) | none; total `≤ E/ε₀` | bounded | no |
| fixed threshold `δ` (§1) | `≤ viscousLoss/(2δ)`; total `≤ E(0)/(2δ)` | bounded | no |
| fixed truncation (§2) | `≤ ν Σ_{T.K} \|k\|²` | `O(t)` | no |
| unweighted channel count `\|S\|` | `≥ (θA)²/E₀ · (T★ − t)^{-1}` (`capacity`) | `≳ log 1/(T★ − t)` | yes, at the borderline (by `absorption_iff_exponent` at exponent 1; not packaged as its own theorem) |
| **channel clock `Σ_S ν\|k\|²`** | `≥ K (T★ − t)^{-5/3} − 5ν` | `≳ (T★ − t)^{-2/3}` | **yes** |
| Premise P `κ(L U/ν)³` | `≥ κ(LA/ν)³ (T★ − t)^{-3/2}` | `≳ (T★ − t)^{-1/2}` | yes |

In terms of the peak `U`, the channel floor grows like `ν (θ²/E₀)^{5/3} U^{10/3}`, while Premise P grows like `κ (L/ν)³ U³`. `channelFloor_ge_premise` proves that the floor exceeds the Premise P rate once `c₀ U^{1/3} ≥ κ(L/ν)³ + 1` and `U³ ≥ 5ν`, where `c₀ = ν(θ²/E₀)^{5/3}/50`. So the channel clock dominates a Premise P-type rate at large peak. The exponents are **10/3 against 3 in `U`, and 5/3 against 3/2 in `T★ − t`.**

The two clocks count different things. Premise P counts viscous-scale cells, `(LU/ν)³ = Re³`. The channel count `\|S\| ≥ (U/u_rms)²` does not involve `ν` at all; viscosity enters only through the weights `ν|k|²`. Without the weights the channel count gives exponent 1, exactly the borderline of `absorption_iff_exponent`. The divergence survives, but only logarithmically. The leak weights, through lattice packing (`|S|` points of `ℤ³` cannot all sit at small `|k|`), raise it to 5/3. The 5/3 is a worst case: it is attained when the registering modes fill a ball. A spectrum that fills the ball `|k| ≤ k_max ~ (T★ − t)^{-1/2}` would give `|S| ~ (T★ − t)^{-3/2}` and `w_C ~ (T★ − t)^{-5/2}`.

## 5. What is premise and what is theorem

The theorems are the statements above. The ontological input is one identification, and it is a **premise**:

> *A tick is a bath channel firing, weighted by its leak rate; and the channels that fire are those needed to register the state's coherent readout to a fixed relative precision θ.*

§1 shows that the "relative" is essential. If each firing cost a fixed energy, the clock would be an energy-cost clock and would converge. The channel clock lets the energy carried by one firing scale with the mode's own amplitude, so a mode with a tiny `|ûₖ|` still costs one channel. That a tick is "a channel firing, not an energy quantum" is not derived from the bath model. The bath model supplies the channels, their leak rates and the energy bound; the identification is the programme's.

## 6. Why the divergence belongs to the shadow, not to the whole

The whole is conservative with fixed energy, so its own orthogonalisation rate is bounded by Margolus–Levitin and Mandelstam–Tamm (`2E/(πħ)`, `mandelstamRate`), and the whole passes through only finitely many distinguishable states before `T★`. The divergence is therefore not a count of states of the whole. It is the number of distinct bath channels that the *shadow* must address to keep a fixed relative record of itself. That number is not limited by energy, because each channel can carry an arbitrarily small share of it. Counts of other information rates, such as an ε-entropy rate `Σ_{S} |ωₖ|` with advective frequencies `|k| U`, are not formalised here; with `Σ_S |k| ≳ |S|^{4/3}` they would also diverge.

## 7. A test that separates the clocks

The channel clock is computable from Fourier data, so it can be compared with Premise P on any direct numerical simulation of a near-singular or high-Reynolds transient (for example anti-parallel vortex tubes). At each time, compute the minimal set `S_θ` of modes carrying a fraction `θ` of `Σ|ûₖ|`, and the rate `W_θ = Σ_{S_θ} ν|k|²`. Then compare `W_θ` with `(L‖u‖_∞/ν)³`.

- Premise P predicts a clock rate that depends only on the peak. The channel clock depends on the energy and on the spectral spread. At fixed `‖u‖_∞` it scales at least as `E^{-5/3}`, and a broadband state ticks faster than a concentrated one.
- Along a Leray-scaling approach (`‖u‖_∞ ~ (T★ − t)^{-1/2}`, bounded energy), the channel clock predicts an exponent of `W_θ` between `5/3` (the proved floor) and `5/2` (a filled ball). Premise P gives `3/2`. A measured exponent below `5/3` would contradict the theorems and point to a numerical error. A measured exponent near `3/2` for `(L‖u‖_∞/ν)³` with a larger exponent for `W_θ` separates the two clocks.

## Not proved here

- Leray's lower bound and the ℓ¹ readout bound are hypotheses.
- The channel clock is defined on an abstract mode profile. The continuum Navier–Stokes solution is not constructed as a limit of Galerkin wholes; the Galerkin statements (`galerkin_channel_energy_le`, `galerkin_channelClock_le`) hold truncation by truncation.
- The constants 50 and 5 in `sum_waveNormSq_ge` are not optimised. The exponent 5/3 is the one the packing argument gives.
