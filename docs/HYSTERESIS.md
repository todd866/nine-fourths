# Hysteresis and the record

This is the picture everything is placed in. One commitment runs through it: **reversible space is programmed by hysteresis.** A loop that closes writes nothing; that closed orbit is space, and it costs no time. A loop that fails to close writes a registration, and the region it encloses is what gets written. The same quantity is read as time, heat, mass, geometry, or quantum weights.

The spine of the repository is the assumption that a high-dimensional whole leaves a low-dimensional record (README, "One assumption, and the two nine-fourths"). Hysteresis is how that assumption acts: programmability is which reversible loops stay open, which close, and which registrations stick.

> **Standalone Lean 4 distillation:** See [`S4_ReversiblePrograms.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/S4_ReversiblePrograms.lean) and [`S5_CrossDomainCascade.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/S5_CrossDomainCascade.lean) in **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)** for the compact Myhill–Nerode `2^n` state bounds, bidirectional anchor–substrate entanglement, tick-triggered tape dilation, and local-clock differential proper time.

---

## 1. Time

**Reading.** Change comes before time (premise 0). A reversible whole can change with no clock running. Each irreversible identification of degrees of freedom is one tick. Time is the count of loops that did not close.

**Lean.** `tick_iff_collapse` and `change_without_time` in `lean/mathlib/Unification/RegistrationCoreCuts.lean` (`RegistrationCore`).

**Status.** Proved on main.

---

## 2. Heat

**Reading.** Each unit written is priced at Landauer’s floor: \(k_B T \ln 2\) per bit registered (premises 0, 13, 22). Heat is not a separate substance; it is the thermodynamic name for paying to keep distinctions in the record.

**Lean.** `landauer_bit_erasure` in `lean/mathlib/Unification/Landauer.lean`; `collapse_heat_ge` and `cut_tick_iff_heat` in `lean/mathlib/Unification/RegistrationHeat/Collapse.lean`.

**Status.** Proved on main.

---

## 3. Mass

**Reading.** A durable pattern that keeps circling in the reversible substrate without being erased must keep resetting its low-dimensional anchor (premise 32). Mass is that upkeep rate: energy intake per tick needed to hold the loop open.

**Lean.** `EnergyIsTickCost` in `lean/mathlib/Unification/RegistrationHeat/Balance.lean`; `capacity_tick_cost` in `lean/mathlib/Unification/RegistrationHeat/LostCapacity.lean`.

**Status.** Proved with named assumptions (`EnergyIsTickCost` as hypothesis; theorems recover it on the capacity ledger and for tied-up patterns in `MatterHorizon.lean`). Premise 32 as physics reading is not a single main-line theorem.

---

## 4. Space, distance, gravity

**Reading.** Space is exchange that leaves no record until something forces a measurement (premises 3, 18). Bulk swap is reversible; only where exchange cannot be undone does the record gain an area. Gravity is that record feeding back into the link geometry that defines space. Einstein’s equation is read as heat balance on those links.

**Lean.** Reversible exchange, no tick: `desc_count_zero_of_recoverable`, `registers_iff_cannot_undo` in `lean/mathlib/Unification/RegistrationHeat/ExchangeSpace.lean` and `HorizonCollapse.lean`. Link geometry: `toLinkLapse`, `metric_eq` in `lean/mathlib/Unification/RegistrationHeat/LinkCurvature.lean`; `energy_density_of_links` there. Field equation: `field_equation_of_links` in `lean/mathlib/Unification/RegistrationHeat/WholeField.lean` (`newtonG` in `lean/mathlib/Unification/Jacobson.lean`). OpenAI's companion papers measure tensors by prices, where the distance between two sites is the price of a wire they share, and every wire runs at rate \(3/4\) at the maximum (openai/math, *The matrix multiplication exponent is nine fourths*, `background.tex:19-47`, `contact.tex:692-710`).

**Status.** Link counting and `field_equation_of_links` proved on main under its three hypothesis groups (see §9). Distance as wire price is reading from the companion paper, not formalised in nine-fourths.

---

## 5. Quantum

**Reading.** Superposition is a loop not yet forced to one branch. Measurement is the hysteresis step: pinching, fold, or collapse that identifies amplitudes. Born weights are the record’s law of outcomes. A perfect reversible copy that still closes registers nothing.

**Lean.** Not yet forced: `heldMat_eq_diagonal`, `heldMat_weight`, `heldMat_phase_blind` in `lean/mathlib/Unification/RegistrationHeat/FoldDecoherence.lean`. Measurement step: `quantum_tick_iff_collapse` in `lean/mathlib/Unification/RegistrationHeat/Collapse.lean`; `heldMat_eq_pinch`, `loss_entropy_eq_modEnergy` in `FoldDecoherence.lean`. Born: `toCQ_law_prob` in `lean/mathlib/Unification/RegistrationHeat/EntangledMemory.lean`; `marginal_bornRule`, `born_of_blind` in `lean/mathlib/Unification/Quantum/BornFromHeat.lean`. Copies: `firstFold_count_zero`, `firstFold_heat_zero`, `copy_recoverable` in `FoldDecoherence.lean`; `copyRecord_heat` in `lean/mathlib/Unification/RegistrationHeat/QuantumClausius.lean`.

**Status.** Tick–collapse–heat link proved on main. Weights and decoherence structure proved in the named modules. Full “measurement = one hysteresis step” for all systems is reading plus partial models, not one capstone theorem.

---

## 6. Arrow

**Reading.** Metatime is order without a count (first fold, ONTOLOGY folds §2). The arrow of time in the record is a loop that does not close: before and after with no shared clock.

**Lean.** `HasIntrinsicForwardArrow` in `lean/mathlib/Unification/Metatime.lean` (`InjectiveWhole.HasIntrinsicForwardArrow`; witness `growingHistoryWhole`).

**Status.** Proved on main for the constructed whole; competition among programs for substrate (premise 29) is not formalised.

---

## 7. Why 3+1

**Reading.** Premise 30: an entangled whole running reversibly at \(9/4\) efficiency, coupled to an irreversible record, is most cheaply shadowed by three space directions plus one count of change. The count alone does not choose three space dimensions; it needs the light-cone reading of how record steps pack the width.

**Lean.** `coincidence_iff_dim`, `recordTimeExp`, `matchingDim` in `lean/mathlib/Unification/CancellationMeet.lean`. Light-cone form: `lightCone_iff_dim`, `lightCone_nine_fourths_iff` in `lean/mathlib/Unification/NineFourthsTime.lean`; packing law `SaturatesPacking` in `lean/mathlib/Unification/MeshBridge.lean`.

**Status.** Proved on main given hypotheses on whole exponent \(9/4\) and record arithmetic cost; spatial dimension \(3\) also uses the light-cone packing reading (ONTOLOGY premise 30 table). **Checked in Lean but not yet in the repository (22 Dec 2026):** in a record made of k chains, width exponent \(3/4\) needs at least four chains, and with four the chains grow at equal rates; a record whose kinds of step commute is a product of chains. OpenAI's three tensor arms do not match four chains by any exact count: the shared \(3/4\) is a numerical parallel only.

---

## 8. Constants as exchange rates

**Reading.** \(k_B\) prices entropy per temperature. \(\hbar\) prices action per phase. \(G\) prices linkage of stress to geometry. \(c\) prices lightlike exchange in the static record. They are ratios between kinds of registration, not floats chosen separately.

**Lean.** `PhysicalConstants` (`G`, `c`, `ħ`, `kB` as positive inputs) in `lean/mathlib/Unification/BlackHole.lean`. `newtonG` from \(\hbar\) and \(\eta\) in `lean/mathlib/Unification/Jacobson.lean`. Landauer heat uses `ThermalBath.kT` in `Landauer.lean`.

**Status.** \(k_B\), \(c\), \(\hbar\) formalised as inputs; \(G\) tied through `newtonG` and the field-equation display, not derived from first principles. Exchange-rate interpretation is reading.

---

## 9. Open

1. **Horizon area per bit.** What each horizon crossing writes per unit area is the physical identification behind `AreaIsCountAt` in `lean/mathlib/Unification/RegistrationHeat/CountMetric.lean`. Lean gives the test (`AreaIsCountAt` ↔ `NullCount`); the numeric map is not supplied on main.

2. **`field_equation_of_links` inputs.** Three hypothesis groups in `WholeField.lean` (docstring at `field_equation_of_links`): (i) `S`, the links' count through each surface element of a four-dimensional chart, so four dimensions are put in; (ii) `links`, what leaves the links no longer crosses the ball's sphere, which also assumes the ball has the same volume in every rest frame and one \(\Lambda\) for every point; (iii) `balanced`, link and matter heats balance in the limit.

3. **No shared budget between kinds of step.** Taking one kind of registration step never disables another. With independent undoing (which reversibility gives) it forces a product of chains; nothing in the premises supplies it yet. Checked in Lean outside the repository.

4. **Three legs.** OpenAI's tripod has three arms because matrix multiplication has two inputs and one output. No premise in `ONTOLOGY.md` says an elementary registration has three legs; premises 17 and 30 and the \(n^3\) record count are the nearest.

---

## Grep check (origin/main, lean)

All backticked declaration names in this file were checked with `git grep -n -w NAME origin/main -- lean` on 22 Dec 2026. Failures: none.