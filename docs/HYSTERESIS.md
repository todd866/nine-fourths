# Hysteresis and the record

This is the picture everything is placed in. One commitment runs through it: **reversible space is programmed by hysteresis.** A loop that closes writes nothing; that closed orbit is space, and it costs no time. A loop that fails to close writes a registration, and the region it encloses is what gets written. The same quantity is read as time, heat, mass, geometry, or quantum weights.

The spine of the repository is the assumption that a high-dimensional whole leaves a low-dimensional record (README, "One assumption, and the two nine-fourths"). Hysteresis is how that assumption acts: programmability is which reversible loops stay open, which close, and which registrations stick.

> **Standalone Lean 4 distillation:** See [`S4_ReversiblePrograms.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/S4_ReversiblePrograms.lean) and [`S5_CrossDomainCascade.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/S5_CrossDomainCascade.lean) in **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)** for the compact Myhill–Nerode `2^n` state bounds, bidirectional anchor–substrate entanglement, tick-triggered tape dilation, and local-clock differential proper time.

---

**Where the Lean is.** On 23 December 2026 the heat and gravity modules (`RegistrationHeat/`), `RecordDimension/` and `Quantum/BornFromHeat.lean` left this library. They are in the [workshop](https://github.com/todd866/workshop) under the same paths; the links below open them here at the tag `before-slimming-2-2026-12-23`. "Proved in the workshop" means proved there and no longer checked by this repository.

---

## 1. Time

**Reading.** Change comes before time (premise 0). A reversible whole can change with no clock running. Each irreversible identification of degrees of freedom is one tick. Time is the count of loops that did not close.

**Lean.** `tick_iff_collapse` and `change_without_time` in `lean/mathlib/Unification/RegistrationCoreCuts.lean` (`RegistrationCore`).

**Status.** Proved on main.

---

## 2. Heat

**Reading.** Each unit written is priced at Landauer’s floor: \(k_B T \ln 2\) per bit registered (premises 0, 13, 22). Heat is not a separate substance; it is the thermodynamic name for paying to keep distinctions in the record.

**Lean.** `landauer_bit_erasure` in `lean/mathlib/Unification/Landauer.lean`; in the workshop, `collapse_heat_ge` and `cut_tick_iff_heat` in [`Collapse.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/Collapse.lean).

**Status.** The floor for one bit is proved on main; the law for every step of a finite cut is proved in the workshop.

---

## 3. Mass

**Reading.** A durable pattern that keeps circling in the reversible substrate without being erased must keep resetting its low-dimensional anchor (premise 32). Mass is that upkeep rate: energy intake per tick needed to hold the loop open.

**Lean.** In the workshop: `EnergyIsTickCost` in [`Balance.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/Balance.lean); `capacity_tick_cost` in [`LostCapacity.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/LostCapacity.lean).

**Status.** Proved in the workshop with named assumptions (`EnergyIsTickCost` as hypothesis; theorems recover it on the capacity ledger and for tied-up patterns in [`MatterHorizon.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/MatterHorizon.lean)). Premise 32 as physics reading is not a single main-line theorem.

---

## 4. Space, distance, gravity

**Reading.** Space is exchange that leaves no record until something forces a measurement (premises 3, 18). Bulk swap is reversible; only where exchange cannot be undone does the record gain an area. Gravity is that record feeding back into the link geometry that defines space. Einstein’s equation is read as heat balance on those links.

**Lean.** In the workshop. Reversible exchange, no tick: `desc_count_zero_of_recoverable`, `registers_iff_cannot_undo` in [`ExchangeSpace.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/ExchangeSpace.lean) and [`HorizonCollapse.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/HorizonCollapse.lean). Link geometry: `toLinkLapse`, `metric_eq` in [`LinkCurvature.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/LinkCurvature.lean); `energy_density_of_links` there. Field equation: `field_equation_of_links` in [`WholeField.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/WholeField.lean) (`newtonG` is on main, in `lean/mathlib/Unification/Jacobson.lean`). OpenAI's companion papers measure tensors by prices, where the distance between two sites is the price of a wire they share, and every wire runs at rate \(3/4\) at the maximum (openai/math, *The matrix multiplication exponent is nine fourths*, `background.tex:19-47`, `contact.tex:692-710`).

**Status.** Link counting and `field_equation_of_links` proved in the workshop under its three hypothesis groups (see §9). Distance as wire price is reading from the companion paper, not formalised in nine-fourths.

---

## 5. Quantum

**Reading.** Superposition is a loop not yet forced to one branch. Measurement is the hysteresis step: pinching, fold, or collapse that identifies amplitudes. Born weights are the record’s law of outcomes. A perfect reversible copy that still closes registers nothing.

**Lean.** In the workshop. Not yet forced: `heldMat_eq_diagonal`, `heldMat_weight`, `heldMat_phase_blind` in [`FoldDecoherence.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/FoldDecoherence.lean). Measurement step: `quantum_tick_iff_collapse` in [`Collapse.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/Collapse.lean); `heldMat_eq_pinch`, `loss_entropy_eq_modEnergy` in `FoldDecoherence.lean`. Born: `toCQ_law_prob` in [`EntangledMemory.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/EntangledMemory.lean); `marginal_bornRule`, `born_of_blind` in [`BornFromHeat.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/Quantum/BornFromHeat.lean). Copies: `firstFold_count_zero`, `firstFold_heat_zero`, `copy_recoverable` in `FoldDecoherence.lean`; `copyRecord_heat` in [`QuantumClausius.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/QuantumClausius.lean).

**Status.** Tick–collapse–heat link proved in the workshop. Weights and decoherence structure proved in the named modules. Full “measurement = one hysteresis step” for all systems is reading plus partial models, not one capstone theorem.

---

## 6. Arrow

**Reading.** Metatime is order without a count (first fold, ONTOLOGY folds §2). The arrow of time in the record is a loop that does not close: before and after with no shared clock.

**Lean.** `HasIntrinsicForwardArrow` in `lean/mathlib/Unification/Metatime.lean` (`InjectiveWhole.HasIntrinsicForwardArrow`; witness `growingHistoryWhole`).

**Status.** Proved on main for the constructed whole; competition among programs for substrate (premise 29) is not formalised.

---

## 7. Why 3+1

**Reading.** The \(n^3\) triples the whole runs through are the record of one reversible exchange (premise 18 applied to the record). The record is the most efficient one (premise 30): it uses the fewest kinds of step and keeps them in balance, and its thrift keeps pace with the whole, so the width the record can hold at one stage grows as \(n^{9/4}\). From the record's own order, with no space put in: total count \(n^3\) and width \(n^{9/4}\) need at least four kinds of step; balance makes it exactly four, and then one kind is the count of change and three are space. That each step moves only to a neighbour, which the light-cone reading used to supply, is now derived from locality.

**Lean.** In the workshop, in [`RecordDimension/`](https://github.com/todd866/nine-fourths/tree/before-slimming-2-2026-12-23/lean/mathlib/Unification/RecordDimension): a record whose kinds of step commute is a product of chains (`commutingSteps_orderIso_prodGrid`, `crossingStepSys_orderIso_prodGrid` in `Chains.lean`); a local exchange cannot clear a ball faster than its diameter, and every thrifty local exchange on a cube meets the packing law (`local_thrifty_box_satisfiesPacking` in `Packing.lean`); a fat record, or one blind to direction and convex, has lattice dimension three (`nine_fourths_fat_dim_eq_three`, `nine_fourths_hyperoctahedral_convex_dim_eq_three`). In `Bridge.lean`: the product of chains is a box in \(\mathbb{Z}^k\) whose steps are unit local moves (`image_gridEmbed_eq_gridBox`); count \(n^3\) and width \(n^{9/4}\) force \(k \ge 4\) with no balance assumed (`order_route_four_le_k`); on balanced (fat) boxes the order route and the packing route give the same \(k = 4 = 3+1\) (`two_routes_agree_on_fat_gridBox`); seven unequal chains reach the same width exponent (`seven_chains_maxLevel_counterexample`), so balance is needed for exactly four.

**Status.** Proved in the workshop, from premises 18 and 30 and thrift keeping pace with the whole; no light-cone or packing law is assumed. OpenAI's three tensor arms do not match the four kinds of step by any exact count: the shared \(3/4\) is a numerical parallel only.

**Not yet joined to the field equation.** Four joints remain between this and `field_equation_of_links`:

1. *Heat drives geometry*: the registration heat of a crossing is what changes the links' count.
2. *The derived 3+1 into the chart*: `field_equation_of_links` takes a four-dimensional chart as given. A dimension-generic version of its link count exists outside the repository and matches the derived \(3+1\) by dimension only; the map from the record's lattice to the continuum chart (scaling, coarse-graining the count) is not built.
3. *The field equation's limit assumptions*: `balanced` is now replaced by the weaker `spent` (nothing is wasted in the limit; `Spent.spent_and_links_not_balanced` shows the gap is real). `links` still assumes one ball volume in every rest frame and one \(\Lambda\) at every point, and `S` is still assumed smooth.
4. *From count to area*: a thrifty record writes \(\log_2|S|\) bits for each boundary link it cannot close, so the count lives on the boundary, not the volume (checked outside the repository). A lattice boundary count is not yet a metric area: that needs a continuum limit.

---

## 8. Constants as exchange rates

**Reading.** \(k_B\) prices entropy per temperature. \(\hbar\) prices action per phase. \(G\) prices linkage of stress to geometry. \(c\) prices lightlike exchange in the static record. They are ratios between kinds of registration, not floats chosen separately.

**Lean.** `PhysicalConstants` (`G`, `c`, `ħ`, `kB` as positive inputs) in `lean/mathlib/Unification/BlackHole.lean`. `newtonG` from \(\hbar\) and \(\eta\) in `lean/mathlib/Unification/Jacobson.lean`. Landauer heat uses `ThermalBath.kT` in `Landauer.lean`.

**Status.** \(k_B\), \(c\), \(\hbar\) formalised as inputs; \(G\) tied through `newtonG` and the field-equation display, not derived from first principles. Exchange-rate interpretation is reading.

---

## 9. Open

1. **Horizon area per bit.** What each horizon crossing writes per unit area is not derived. It enters the field equation as the inputs in item 2. A metric built from the record's own counts was tried: in four or more dimensions its area matches the count only where there is no matter (`CountMetric.no_matter`, in commit `4bf32980`).

2. **`field_equation_of_links` inputs.** Three hypothesis groups in [`WholeField.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2-2026-12-23/lean/mathlib/Unification/RegistrationHeat/WholeField.lean), in the workshop (docstring at `field_equation_of_links`): (i) `S`, the links' count through each surface element of a four-dimensional chart, so four dimensions are put in (§7, joint 2); (ii) `links`, what leaves the links no longer crosses the ball's sphere, which also assumes the ball has the same volume in every rest frame and one \(\Lambda\) for every point; (iii) `spent`, nothing is wasted in the limit (weaker than the former `balanced`).

3. **No shared budget between kinds of step.** Taking one kind of registration step never disables another. With independent undoing (which reversibility gives) it forces a product of chains (`commutingSteps_orderIso_prodGrid`); nothing in the premises supplies the commuting yet.

4. **Three legs.** OpenAI's tripod has three arms because matrix multiplication has two inputs and one output. No premise in `ONTOLOGY.md` says an elementary registration has three legs; premises 17 and 30 and the \(n^3\) record count are the nearest.

---

## Grep check

All backticked declaration names in this file were checked with `git grep -n -w NAME origin/main -- lean` on 22 Dec 2026, with no failures. Since 23 December the names marked "in the workshop" are found at the tag `before-slimming-2-2026-12-23` and not on main.