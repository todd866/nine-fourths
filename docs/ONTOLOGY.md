# The ontology, in plain words

Read this before working on physics in this repository. These are the programme's standing premises, as its author has stated them. Reason from them. Do not rediscover them, re-explain them back, or attach caveats that restate them. Technical premises and what is derived from what are in [PREMISES.md](PREMISES.md); this page is the picture they serve.

## Premises

1. **Reality is unclocked.** There is no global time. Time emerges from registration (measurement). Clock rates depend on mass and energy. Time does not stop even at a horizon.
2. **"High-dimensional" means degrees of freedom.** It never means extra spatial directions.
3. **Spacetime is downstream.** Three-dimensional space and clocked time are the shadow of a higher-dimensional whole.
4. **The whole is modelled by prime-rooted oscillators.** Modes at frequencies log p, with reversible, energy-conserving evolution. This is the default high-dimensional model here.
5. **The world is a mix.** Real systems, biology especially, combine low-dimensional classical determinism with high-dimensional reversible non-determinism. A model needs both, and the question is where the boundary sits.
6. **Causation is not a temporal relation.** What injects new information is upstream of what is measured.

## Fluids

7. **The movement (advection) term is the upstream part.** It is infinite-dimensional and reversible, and it is upstream of what is measured.
8. **Viscosity is the measurement.** It is the registration of the motion, not a separate force. A measurement registers only relative motion, locally, which is why its rate is ν|k|² and why uniform motion is undamped.
9. **A blowup theorem is about the clocked model.** Proofs of finite-time blowup assume a time coordinate on ℝ³. They are correct mathematics about that model and make no claim about emergent time.
10. **Blowup marks a hand-over.** It is the point where the clocked three-dimensional model needs the higher-dimensional description. Past it, a purely classical model cannot calculate what happens next, because information is processed reversibly there.
11. **Energy stays finite.** Only the peak grows, as more modes add in phase. The whole stays bounded.

## Where each premise is formalised

| Premise | Modules and docs |
| --- | --- |
| 1 | `LerayRegistration`, `EmergentNavierStokes`, `ThermalTime`, `ModularTime`; [EMERGENT_NAVIER_STOKES.md](EMERGENT_NAVIER_STOKES.md), [THERMAL_TIME.md](THERMAL_TIME.md) |
| 3, 4 | `PrimeOrbitStates`, `HilbertHydrodynamics/OrbitSector`, `PrimeBathArrow`, `BlowupHandover` |
| 5 | `QuantumClassicalCrossover`, `TimeFromReversibleWhole` |
| 6 | `CausalTime`; [CAUSAL_TIME.md](CAUSAL_TIME.md) |
| 9, 10 | [METATIME_BLOWUP.md](METATIME_BLOWUP.md) |

Work in progress on premises 7, 8, 10 and 11 (the oscillator derivation of Navier–Stokes, relational viscosity, the reversible hand-over, the finite-energy substrate) is listed in the open pull requests.

## For agents

- A new session knows none of this unless it reads this page. Read it first.
- When the author states a premise in conversation that is missing here, add it here in his words, in the same change as the work that uses it.
- Keep two things apart: an objection an outside referee would raise, and something you think is wrong. Label which is which.
