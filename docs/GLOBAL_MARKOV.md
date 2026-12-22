# Kim's global Markov theorem and registration

Isaac Kim, "Global Markov property of quantum Gibbs states", December 2026 (`hexagonmath:2612.03328`). Kim states that the main proofs were found by ChatGPT Astra 6.3 and that he checked them. The theorem settles the global Markov conjecture of Kuwahara (2024). This note places the result in the programme. `Unification/MarkovTick.lean` checks the arithmetic of that placement. The paper's analytic steps are a separate formalisation, now on main: Sections 2 and 3 are proved in `Unification/GlobalMarkov.lean` and its submodules in the lean/mathlib CI, and Theorems 1-2 stay premises of `MarkovTick.lean` (docs/EXTERNAL_RESULTS.md).

## What the paper proves

Take a lattice spin system with finite-range interactions of strength `J`, a Gibbs state `σ = e^{−βH}/Z`, and a partition into `A`, a buffer `B` and `C`, with `A` and `C` a distance `r` apart.

1. **Theorem 1.** `I(A:C|B)_σ ≤ M(1+βJ)|∂A| (βJ/(1+βJ))^{c r}`. Conditional mutual information decays exponentially in `r`, in every dimension and at every finite temperature. The prefactor is linear in the boundary size, and that is optimal.
2. **Theorem 2.** For every state `ρ`, `I(A:C|B)_ρ ≤ D(ρ‖σ) +` the same tail.
3. **Proposition 1.** The error of the Markov entropy decomposition is at most `∫ π/sinh²(πθ) · log‖e^{−iβθH}‖_{A:C|B} dθ`. The ordered norm measures how far the evolution is from a product `U_AB U_BC`, and a strengthened Lieb–Robinson bound controls it.

A static property of equilibrium is thus bounded by real-time dynamics, through analyticity on the strip.

## Where it sits in the programme

**The thermal clock fixes the spatial record structure.** In Proposition 1 the evolution time is `βθ`. With `ħ = 1` that is Killing time, and `θ` is exactly the modular parameter of `ThermalTime` (`kimEvolution_time`). This uses the Connes–Rovelli reading the library already carries. The weight `π/sinh²(πθ)` is concentrated on `|θ| ≲ 1`. So what a Gibbs state lets distant regions share is fixed by its own clock run for about one tick. This is the first theorem we know of in which the thermal-time flow, rather than a chosen external time, sets a static locality property for arbitrary local Hamiltonians.

**The screening length is one tick's light cone.** Written as `exp(−r/ξ)`, the tail has `ξ ≤ (1+βJ)/c` (`decayLength_le`): at most a lattice spacing plus a length linear in `βJ`. With the Lieb–Robinson velocity `v ~ J`, that length is `v · ħβ`, the distance the dynamics carries a signal in one modular tick, `ħ/k_BT`. A region records about the far world only what its boundary layer of that width records. This is a spatial registration horizon set by temperature, in the same sense in which `MetatimeBlowup` sets a temporal one.

**Nonlocal records cost Landauer heat.** `D(ρ‖σ) = ΔF/T` is the excess free energy at `k_B = 1`. Theorem 2 then reads `ΔF ≥ T(I − tail)` (`landauer_nonlocal`). Each bit of conditional correlation between `A` and `C` that the buffer does not carry costs at least `T ln 2` of free energy above equilibrium (`landauer_bits`). This is the library's Landauer floor (`Landauer`, `ThresholdFromLandauer`) applied to a shared record across a buffer, which is the content of `SharedEvent`.

**Markov means recoverable.** By Fawzi–Renner, small `I(A:C|B)` means that `C`'s correlations with `A` can be rebuilt from `B` alone by a recovery channel. The buffer is a sufficient record. The area-law prefactor `|∂A|` says that the record capacity of a region's interface scales with its boundary, not its volume.

**What zero temperature loses.** As `βJ → ∞` the ratio `βJ/(1+βJ)` tends to one and the screening is lost. That matches topologically ordered ground states, such as the toric code, which keep long-range conditional mutual information with zero correlation functions. In the programme's terms, a state with no thermal clock has no screening length.

## What is checked and what is not

`MarkovTick.lean` takes Theorems 1 and 2 as premises on real numbers. It proves the identification of the evolution time, the decay of the tail with distance, its exact vanishing at `βJ = 0`, the exponential form with the decay-length bound, and the two Landauer inequalities. All of these depend only on the standard axioms. It does not prove Kim's theorems, and the reading `v ~ J` for the Lieb–Robinson velocity is the paper's physical comparison, not a statement in Lean. Whether the modular-tick reading extends to the continuum (type III algebras, where the thermal-time hypothesis was first stated) is open.

## Lean companion

The formalisation of Kim's Proposition 1 (the ordered norm, the strip function and the Poisson-kernel step) is described in [GLOBAL_MARKOV_LEAN.md](GLOBAL_MARKOV_LEAN.md), with module `Unification.GlobalMarkov`.
