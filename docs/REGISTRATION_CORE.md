# The registration core

`Unification/RegistrationCore.lean` states once the objects that the programme's time modules share. It exists because the library had grown several separate notions of time (the clock gauge, merged-bit time, registered time, thermal time, cascade time, the metatime clock), each a partial model of one argument. This page gives the whole argument and says which parts the core now carries. Premises are in [ONTOLOGY.md](ONTOLOGY.md).

## The model

1. **The whole.** Infinitely many prime-rooted oscillators, evolving reversibly and conserving energy, with no clock and no positions.
2. **The shadow.** A finite cut of the whole: the low-dimensional, classical, deterministic part. Space and the fluid live here.
3. **Registration.** The only irreversible thing. The shadow records a relative, local difference, exports the unrecorded distinctions to the whole, and pays heat.
4. **Time.** A count of registrations. Any system has two counts: what it registers of itself (inside) and what another system registers of it (outside). The two systems share time only to the extent that they register each other.
5. **Movement and viscosity.** Movement is the whole's reversible dynamics seen in the shadow. Viscosity is the registration of that movement.
6. **Hand-over.** When movement outruns registration, the shadow's classical description stops predicting. Nothing singular happens in the whole.
7. **Instances.** A fluid core near blowup, a neural assembly between commits, a horizon and a thermal state are the same structure with different numbers.

## What the core proves

A history is parametrised by a preordered set `P`. The parameter is a label: every definition is unchanged by a monotone surjective relabelling (`unending_reparam_iff`, `ends_reparam_iff`, `Shares.reparam`). That is how "reality is unclocked" enters the mathematics.

| Object or theorem | Statement |
| --- | --- |
| `TickCount P` | The cumulative count of one system's registrations along the history. Its time is that count. |
| `Unending`, `Ends` | The count exceeds every number; the count is bounded. |
| `SharedClock A B` | Each count advances at a rate bounded above and below by the other's. Symmetric (`SharedClock.symm`). |
| `ends_of_budget` | A count whose ticks are each paid at a fixed price from a nonnegative budget ends. |
| `no_shared_clock` | An unending count and an ending count share no clock. |
| `dilation_unbounded` | From any moment, the unending count advances by any amount while the ending count advances by at most a fixed amount. |
| `two_clocks` | The three together: an unending inside count, an outside count paid from a budget. |

`two_clocks` is point 4 and point 6 as one theorem. The outside count of a finite-energy system ends; if its inside count is unending, the two decorrelate, and inside time per outside tick is unbounded. Both earlier readings of a blowup, "registered time stops" and "registered time diverges", are this theorem seen from the two sides.

## Instances so far

| Instance | Where | Status |
| --- | --- | --- |
| Fluid, inside count | `fluidCount`, `fluidCount_unending`, `fluid_two_clocks` (from `EmergentNavierStokes`) | Proved, given divergent registered time |
| Thermal clock | `thermalCount`, `thermal_shares`: two thermal clocks share a clock at ratio `τ₁/τ₂` | Proved |
| Registered clock | `workCount`, `ownTimeCount`, `work_le_rate_ownTime` (from `Metatime`) | Proved |

## Still to refit

Each is a separate change. Until it is done, the module named keeps its own notion of time.

- **Fluid, outside count.** The energy-priced clock (bath energy gained, divided by a fixed price) satisfies the budget hypothesis of `two_clocks`. It is proved on the `premise-p` branch (`energyClock_integral_le`); wire it in when that lands.
- **Fluid, inside count without an assumed clock.** The channel clock on `premise-p` gives divergence from the bath model; use it for `hdiv`.
- **Discrete cut time.** `TimeFromReversibleWhole.updateCutTime` (merged bits) as a `TickCount ℕ`.
- **The commit law.** A neural assembly between commits: the wait for `M` incommensurate oscillators to align, from `TimeInfiniteD`. This is the instance behind *Coherence Time* (BioSystems 263, 105755).
- **Static gravity.** Thermal counts at two heights with Tolman–Ehrenfest: the branch `registration-clock`.
- **Horizon.** An infalling clock and a distant one as an unending and an ending count.
- **Clock gauge.** `Clocks.shiftAction`: say how loop products relate to counts.
- **The spine.** Add an emergent-time clause to `Spine.emergent_spacetime`.

## What is not claimed

The core does not show that any physical system has an unending inside count or a budgeted outside count. Those are the instance theorems. The core fixes what the words mean so that the instances cannot disagree about them.
