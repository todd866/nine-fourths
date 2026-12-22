# Thermodynamics of registration: one heat law for a collapse and for a horizon

> **Frozen working log, 22 December 2026.** Written section by section as the work went on. The current state is one page: [REGISTRATION_HEAT.md](../REGISTRATION_HEAT.md). Names here are those of commit `0cb3d970`; some have been removed since, and several assumptions listed under different names turned out to be one.

Premises are in [ONTOLOGY.md](../ONTOLOGY.md) (0, 1, 6 and 13 here) and the shared model in [REGISTRATION_CORE.md](../REGISTRATION_CORE.md). Time is a `RegistrationCore.TickCount`. This page joins that count to heat: the only place heat is paid is where a count advances, and the law that charges it is the same in a finite quantum cut and at a local Rindler horizon.

Lean: `Unification/RegistrationHeat/Law.lean` (the structure and the law), `RegistrationHeat/Collapse.lean` (finite cut and quantum history), `RegistrationHeat/Capacity.lean` (a record of finite capacity), `RegistrationHeat/Oscillator.lean` (the heat of dephasing from the prime oscillators), `RegistrationHeat/QuantumBound.lean` (the quantum form, and Clausius proved), `RegistrationHeat/CutRecord.lean` (the record is a finite cut's memory; correlated labels), `RegistrationHeat/WholeRecord.lean` (the capacity of the record of the bilinear whole), `RegistrationHeat/QuantumCut.lean` (the quantum corollaries of both), `RegistrationHeat/KrausBound.lean` (Kraus instruments; the multi-step bound of a quantum history), `RegistrationHeat/QuantumClausius.lean` (classical strong subadditivity; the record of a quantum history; Clausius without the mutual-information term; the link to the horizon cut), `RegistrationHeat/RankRecord.lean` (the record of a rank-optimal whole), `RegistrationHeat/RelEntConvex.lean` (joint convexity of quantum relative entropy; the entropy a unitary-then-pinching step produces is convex in the state), `RegistrationHeat/KrausConvex.lean` (the entropy any instrument produces is convex in the state: `KrausGainConvex` proved), `RegistrationHeat/QuantumStretch.lean` (the stretch bound; two records of one history; a prior correlated through a state; the horizon's quantum step without `start_zero`, realised on the witness), `RegistrationHeat/EntangledMemory.lean` (a memory that starts entangled with the system: the law unchanged, the conditional form corrected, a Bell-pair counterexample, the horizon's step), `RegistrationHeat/ClockCost.lean` (premise 13 as a theorem), `RegistrationHeat/Horizon.lean` (lost registrations, Unruh rate, Jacobson), `Unification/RegistrationHeat.lean` (registration clock ledger and the one law), `RegistrationHeat/Pencil.lean` (a pencil's bits as its emitters' lost registrations, the heat law derived, the area law split), `RegistrationHeat/AreaCut.lean` (lost registrations across a lattice cut), `RegistrationHeat/Balance.lean` (the horizon balance: matter and geometry counts, Einstein's equation as their equality), `RegistrationHeat/Saturation.lean` (the horizon as a record: the balance as saturation less merging, the finite-record obstruction), `RegistrationHeat/Witness.lean` (the capstones' hypotheses inhabited), `RegistrationHeat/MergingHorizon.lean` (the merging record on the horizon: the stored fraction, the two branches, the area exponents), `RegistrationHeat/EmitterRecord.lean` (the horizon record built from the emitters' ticks: one bit per tick at most, `labels_are_lost` on one pencil, the stored fraction from the write map, the capacity per gained registrar, the bath), `RegistrationHeat/Weighted.lean`, `WitnessCovariant.lean`, `WitnessExtended.lean` (D⁶), `Geometry/FieldRegion.lean`, `Geometry/SmoothRegion.lean`, `Geometry/ConformalFRW.lean`, `RegistrationHeat/FieldCapstone.lean`, `WitnessContinuum.lean`, `WitnessMetric.lean` (D⁸: the field step on admissible fields, a continuum region, a curvature computed from a metric), `RegistrationHeat/LeastCost.lean` (premise 13 applied to the horizon family: the forced heat, the least-heat selection, the readout cost with the clock), `RegistrationHeat/LightSubstrate.lean` and `RegistrationHeat/LightRecord.lean` (§L: light as the substrate pattern the record does not measure), `RegistrationHeat/MatterSubstrate.lean` and `RegistrationHeat/MatterHorizon.lean` (M: matter as the energy the record's cut ties up), `RegistrationHeat/Ringdown.lean` (Q: ringdown, a horizon that has not finished measuring), `RegistrationHeat/ModularFlow.lean` and `RegistrationHeat/EntropyFirstLaw.lean` (T: the record's time is its modular flow; the 2π and saturation), `Quantum/BornFromHeat.lean` (S: the weights of a registration, fixed by the record's blindness to what it does not read), `Quantum/BlindCycle.lean` (S′: the cycle form is the count form; a non-blind rule that satisfies it), `RegistrationHeat/LapseRate.lean` and `Geometry/StaticEinstein.lean` (AB: the lapse is the clock rate).

## The law

`RegistrationHeat P` is a count `N : TickCount P` in bits, constants `k_B, T, ħ > 0`, and a cumulative heat `Q : P → ℝ` with two fields:

* `clausius`: for `p ≤ q`, `T · k_B ln 2 · (N q − N p) ≤ Q q − Q p`. Per tick it is Landauer's floor `k_B T ln 2`; summed over the count it is `δQ ≥ T dS` with `dS = k_B ln 2 · ΔN`.
* `paid_only_registered`: where the count does not advance, no heat is exported (premise 13).

| Theorem | Statement | Status |
| --- | --- | --- |
| `landauer_sum_eq_clausius` | `k_B T ln 2 · ΔN = T · (k_B ln 2 · ΔN)`. Landauer per tick summed over the count and Clausius are one identity. | THEOREM |
| `heat_eq_zero_iff`, `heat_pos_iff`, `no_registration_no_heat_no_time` | Between two moments, no heat is exported exactly when the count does not advance. No registration, no heat, no time, and conversely. | THEOREM |
| `landauer_action` | Landauer's floor times the thermal tick `ħ/(k_B T)` is `ħ ln 2` at every temperature. | THEOREM |
| `Reversible`, `Reversible.heat_eq` | The equality case `δQ = T dS`. | Definition, THEOREM |
| `SpeedLimit` | Margolus–Levitin: a registration using energy `E` takes at least `πħ/(2E)`. | NAMED HYPOTHESIS |
| `speedLimit_energy_ge`, `landauer_dominates_iff` | Under it, a registrar making `ν` registrations per unit time pays at least `max(k_B T ln 2, πħν/2)` per registration, and the Landauer floor dominates exactly when `ν ≤ (2 ln 2/π) · k_B T/ħ`. | THEOREM |

READING. The thermal rate `k_B T/ħ` is where the two floors cross, up to the constant `2 ln 2/π ≈ 0.44`. The speed limit does not force the rate to be exactly `k_B T/ħ`; in the registration clock that rate is a premise (`RegistrationClock.tickDuration`), and in the Unruh case below it is a theorem.

## A. The quantum side: a tick is a collapse, and a collapse is where heat is paid

**Finite cut.** At step `k`, branch `o`, the update `m ↦ C.u m o` sends the compatible memory states `A` to their image. `Implements` says a `Landauer.ThermodynamicProcess` (whose only physical field is the second law) carries the uniform distribution on `A` to its image.

| Theorem | Statement | Status |
| --- | --- | --- |
| `shannonEntropy_le_log_card_of_support`, `shannonEntropy_push_uniformOn_le`, `shannonEntropy_push_uniformOn_of_injOn` | A merge cannot leave more entropy than `log |f A|`; an injective update leaves it at `log |A|`. | THEOREM |
| `collapse_heat_ge` | Landauer per tick: every implementing process exports at least `k_B T ln 2 × stepMergedBitsAt`. | THEOREM |
| `collapse_free_iff` | Some implementing process exports zero heat exactly when the update is injective on `A`. | THEOREM |
| `cut_step_heat_ge` | At every step some realised branch forces every implementation to pay at least `k_B T ln 2 ×` the advance of `cutCount`. | THEOREM |
| `collapseEntropy_eq_zero_iff`, `cut_no_tick_iff_no_entropy` | A step removes no entropy from the memory on a branch exactly when it merges nothing there; the count does not advance at a step exactly when no realised branch removes entropy. Zero ticks ⇔ zero entropy produced. | THEOREM |
| `cut_tick_iff_heat` | The count advances at a step exactly when some realised branch cannot be done without heat. With `tick_iff_collapse`: tick ⇔ collapse ⇔ heat. | THEOREM |
| `cutHeat` | The cut's Landauer ledger, a `RegistrationHeat ℕ`. | Definition |

**Quantum history.** At each step the state is conjugated by a unitary `U k` and pinched onto blocks `blk k` (`MeasurementAsErasure.pinchDensity`). The pinching is the partial trace of one unitary system–pointer interaction, so the whole loses nothing; the entropy below is produced in the shadow.

| Theorem | Statement | Status |
| --- | --- | --- |
| `QuantumHistory.entropyCount` | Von Neumann entropy produced since the start, in bits, is a `TickCount` (pinching never lowers it, unitaries preserve it: `vonNeumann_pinch_ge`, `vonNeumann_unitaryConj`). | Definition (monotonicity proved) |
| `quantum_tick_iff_collapse` | The count advances at step `k` exactly when the state before the pinching has a nonzero entry between two different blocks. | THEOREM |
| `quantum_no_tick_iff` | It does not advance exactly when that state is already block-diagonal. | THEOREM |
| `quantum_change_without_time` | With one block at every step, the state is conjugated by `U k` at every step and the count is zero throughout. | THEOREM |
| `quantumHeat`, `quantumHeat_reversible`, `quantumHeat_eq`, `quantum_heat_pos_iff` | The reversible ledger `heat = T k_B × ΔS_vN`; heat is exported at step `k` exactly when there was coherence across blocks. §A2 proves it is the floor of every implementation whose labels enter a full record. | Definition, THEOREM |

### A1. From the oscillators up

The whole is the prime torus with its reversible flow; a cut keeps a finite set `s` of prime phases; collapse is the Haar average over the discarded phases (`PrimeCollapse.collapse_primeChar`). A system's modes `ι` are coupled to the whole through characters `κ i`. The **label** of a mode is the part of its character on the discarded phases, `modeLabel s κ i = dropPart s (κ i)`. No density matrix, spectral theorem or von Neumann entropy is used in this subsection: the inputs are the torus, Shannon entropy and the second law of `Landauer.ThermodynamicProcess`.

| Theorem | Statement | Status |
| --- | --- | --- |
| `collapse_coupledModes`, `collapse_coupledModes_apply` | Collapsing onto `s` keeps the amplitude of every pair of modes with the same label and kills every pair with different labels: the collapse is the pinching onto the label blocks, then the retained phases. The blocks are fixed by which primes the cut keeps. `collapse_dephases` is the one-qubit case. | THEOREM |
| `labelDist`, `labelInfo`, `labelInfo_le_log_card` | With mode weights `w`, the label is a random variable; its entropy is the information the collapse adds to the record, at most `ln` (number of labels). | Definition, THEOREM |
| `collapse_adds_at_most_label` | For any joint distribution of a configuration and its label, `H(config, label) − H(config) ≤ H(label)`. | THEOREM |
| `shannonEntropy_push_le`, `shannonEntropy_le_add_marginals` | Coarse-graining never raises entropy; subadditivity. | THEOREM |
| `TripleCoupling`, `TripleCoupling.nonempty` | The `n × n × n` whole: three disjoint families of `n` primes outside the cut, mode `(i, j, k)` coupled through `p_i q_j r_k`. Such a coupling exists for every `n` and every finite cut. | NAMED HYPOTHESIS (inhabited) |
| `TripleCoupling.label_injective`, `collapse_kills_cross`, `labelInfo_uniform` | The `n³` modes have `n³` distinct labels (unique factorisation); the collapse kills every amplitude between distinct triples; with equal weights the label carries `3 ln n`. | THEOREM |
| `absorb_heat_ge`, `absorb_heat_ge_label` | A second-law process that takes (record content, arriving label) to the record after it has absorbed the label exports at least `k_B T (H(joint) − H(record after))`, hence at least `k_B T (H(label) − ln \|R\|)`, whatever the record held. | THEOREM |
| `not_injective_of_card_lt`, `not_injective_of_exponent_lt` | Pigeonhole: a record with fewer states than labels merges distinct labels; no readout of the `n³` triples into at most `n^w` cells is injective for `w < 3`, `n ≥ 2`. | THEOREM |
| `unregisteredBits_ge_of_card_le`, `readout_elapsed_ge_exponent`, `readout_heat_ge_exponent` | Into at most `n^w` cells: at least `(3 − w) log₂ n` bits unregistered; the readout cut's count advances by at least that; every process implementing the readout pays at least `k_B T ln 2 · (3 − w) log₂ n` (`collapse_heat_ge`). | THEOREM |
| `TripleCoupling.forced_merge` | The above for the triple-coupled modes: the collapse separates the `n³` triples, the label carries `3 ln n`, and absorbing it into a record of at most `n^w` states costs at least `k_B T (3 − w) ln n` per collapse. At `w = 9/4`: `(3/4) ln n`. | THEOREM |
| `RecordHistory`, `RecordHistory.fresh` | A record of states `R` receiving one label per step, each step a second-law process. `fresh`: the arriving label is independent of the record's content. §A3 removes both the given `R` and `fresh`. | Definition, NAMED HYPOTHESIS (special case of §A3) |
| `RecordHistory.heat_ge` | Between steps `p ≤ q`: heat `+ k_B T ×` (record's entropy gain) `≥ k_B T ×` (label information that arrived). | THEOREM |
| `heat_ge_sub_capacity`, `heat_ge_of_full` | The heat falls short of `k_B T ×` label information by at most `k_B T ln \|R\|` over any stretch, however long; once the record is full (entropy `ln \|R\|`), not at all. | THEOREM |
| `heat_ge_triples` | Uniform labels on the `n³` triples into a record of at most `n^w` states: `t` steps export at least `k_B T (3t − w) ln n`. | THEOREM |

READING. Each collapse adds a label: the class of modes the discarded phases tell apart. The record is low-dimensional, so it cannot hold the labels apart; it holds at most `ln |R|`, and everything beyond is merged. A merge is logically irreversible and the second law charges `k_B T` per merged nat. So the heat is forced by counting, not by a premise that a pointer is reset. For the `n × n × n` whole read into `n^{9/4}` cells, `3 ln n` arrives per collapse and at least `(3/4) ln n` is merged at each one; along a history with fresh labels all but a one-time `(9/4) ln n` is merged.

### A2. The quantum form, and Clausius proved

This subsection uses the standard formalism: density matrices, the spectral theorem and von Neumann entropy (`MeasurementAsErasure`).

| Theorem | Statement | Status |
| --- | --- | --- |
| `specEntropy_mul_conjTranspose`, `specEntropy_diagonal`, `vonNeumann_pinch_id` | `X Xᴴ` and `Xᴴ X` have the same spectral entropy (`Matrix.charpoly_mul_comm'`); a pinching to single basis states leaves the Shannon entropy of the diagonal. | THEOREM |
| `vonNeumann_pinch_sub_le` | `S(Pρ) − S(ρ) ≤ H(p)`, `p = blockDist`. Proof: `X` with columns `√λⱼ Π_b vⱼ` has `X Xᴴ = Pρ`; `Xᴴ X` has diagonal `r(j, b) = λⱼ ‖Π_b vⱼ‖²` with marginals `λ` and `p`; `S(Pρ) = S(Xᴴ X) ≤ H(r) ≤ H(λ) + H(p)`. | THEOREM |
| `QuantumHistory.entropyCount_step_le` | The quantum count advances at a step by at most the label information of its pinching, in bits. | THEOREM |
| `torus_collapse_entropy_le` | A state coupled to the prime whole through `κ` and collapsed onto `s` is the label pinching conjugated by the retained phases; its entropy exceeds `S(ρ)` by at most `labelInfo s κ`. The quantum bound is an instance of §A1 with the torus's blocks. | THEOREM |
| `RecordedQuantumHistory` | A `QuantumHistory` whose pinching labels (`blockDist`) are the labels of a `RecordHistory`. | Definition (uses `fresh`) |
| `quantum_clausius` | Between steps `p ≤ q`: heat `+ k_B T ×` (record's entropy gain) `≥ k_B T ΔS_vN`. | THEOREM |
| `quantum_clausius_sub_capacity` | Heat `≥ k_B T (ΔS_vN − ln \|R\|)`. | THEOREM |
| `quantum_clausius_of_full`, `quantum_heat_law` | Once the record is full, heat `≥ T k_B ΔS_vN`, the heat of `quantumHeat`: `δQ ≥ T dS`, from the second law. | THEOREM |

What the proof uses about the pointer. No reset to a standard state is assumed. Each step is a second-law process that takes (record content, label) to the record after absorbing the label (the label's carrier left at a fixed state, `slot`, because the label is now in the record). In this subsection two conditions enter: `fresh` (the label is independent of the record's content), used for the history bounds only, not for the per-collapse bound `absorb_heat_ge_label`, and removed in §A3 and §A5; and, for the exact Clausius relation over a stretch, that the record is full at its start. Without the second condition the exact obstruction is the record's entropy gain, `k_B T (H(rec_q) − H(rec_p))`, which lies in `[−k_B T ln |R|, k_B T ln |R|]`: a record can take up to `log₂ |R|` bits without paying for them yet. The proved statement in that case is `δQ + T dS_record ≥ T dS_produced`.

### A3. The record is a finite cut's memory, and labels may be correlated

Oscillator side only: Shannon entropy, the second law, and `TimeFromReversibleWhole.FiniteCut`. No density matrix is used.

**Conditional entropy.** For a joint distribution `J` of (record content, label), `condEntropy J = −Σ J(r, b) ln (J(r, b) / J₁(r))`, the standard `H(label | record)`; `mutualInfo J = H(label) − H(label | record)`.

| Theorem | Statement | Status |
| --- | --- | --- |
| `shannonEntropy_eq_add_condEntropy` | Chain rule: `H(record, label) = H(record) + H(label \| record)`. | THEOREM |
| `condEntropy_nonneg`, `condEntropy_le`, `mutualInfo_nonneg` | `0 ≤ H(label \| record) ≤ H(label)`. | THEOREM |
| `condEntropy_eq_iff_indep` | `H(label \| record) = H(label)` exactly when the joint is the product of its marginals. `fresh` is exactly the case of equality. | THEOREM |
| `CorrRecordHistory` | A record of states `R` receiving one label per step with an arbitrary joint law `joint k` of (record content, label); each step a second-law process; no independence assumed. | Definition |
| `CorrRecordHistory.heat_ge` | Between steps `p ≤ q`: heat `+ k_B T ×` (record's entropy gain) `≥ k_B T Σₖ H(labelₖ \| recordₖ)`. | THEOREM |
| `heat_ge_sub_capacity`, `heat_ge_of_full`, `heat_unbounded` | The deficit is at most `k_B T ln \|R\|`; none once the record is full; if every label adds at least `ε > 0` nats beyond what the record holds, the heat exceeds every bound. | THEOREM |
| `RecordHistory.toCorr`, `toCorr_condInfo`, `condEntropy_eq_iff_fresh` | A `RecordHistory` is the case in which every joint is a product; then `Σ H(label \| record) = Σ H(label)` and the mutual information is zero, so `RecordHistory.heat_ge` is the special case. A step is fresh exactly when equality holds. | THEOREM |
| `cutJoint`, `cutMem`, `cutMem_succ` | For a `ForwardWhole`, a `FiniteCut` with finite memory `M` and finite observations, an initial memory, and a finitely supported law of the whole's state: the law of (memory, observation) at step `k`, and the memory's law at `k + 1` is its image under the cut's own update `C.u`. | Definition, THEOREM |
| `CutRegistrar` | At every step a second-law process on (memory, observation carrier) takes `cutJoint k` to the updated memory, with the carrier at `slot`. The only physical assumption. | NAMED HYPOTHESIS |
| `CutRegistrar.toHistory`, `heat_ge`, `heat_ge_sub_capacity` | The cut's registrations form a `CorrRecordHistory` whose record is the memory: heat `≥ k_B T (Σₖ H(obsₖ \| memₖ) − ln \|M\|)`. The capacity is `\|M\|` by the definition of a cut. | THEOREM |
| `CutRegistrar.heat_unbounded` | A finite cut whose observations keep adding `ε > 0` nats beyond its memory pays without bound. | THEOREM |
| `CutRegistrar.step_heat_ge_merged` | Each step exports at least `k_B T ×` the entropy the update removes from (memory, observation), which is never negative. | THEOREM |
| `labelCut`, `labelCut_label_eq` | A cut observing `labelBlock s κ` of the mode the whole presents: its observation at step `k` has the law `labelDist s κ` of that mode's law. The cut's labels are the collapse labels of `collapse_coupledModes`. | Definition, THEOREM |
| `labelCut_triple_heat_ge` | For the triple-coupled whole with uniform modes and labels independent of the memory, `t` steps export at least `k_B T (3t ln n − ln \|M\|)`; with `\|M\| ≤ n^w`, at least `k_B T (3t − w) ln n`. | THEOREM |

So "the environment is a record of finite capacity" is no longer an assumption: a registration is made by a finite cut, the record is its memory, and its capacity is `|M|`. What remains assumed about the physical process is `CutRegistrar`: one second-law process per step, from the actual joint law of (memory, observation) to the updated memory. Which mode the whole presents at each step (`mode`) and the law of the whole's state are data of the instance, not hypotheses about the cut.

### A4. The capacity of the record of the bilinear whole

| Theorem | Statement | Status |
| --- | --- | --- |
| `decomp_separated`, `separated_decomp` | A `NineFourthsTime.Decomp K n ι` (the whole's terms, cancellation allowed) and a `Whole.Separated` computation of the matrix product with the same terms give each other. | THEOREM |
| `separatedRank_le_card`, `exists_rankOptimal` | Every whole over `K` has at least `R(n) = Whole.separatedRank K n` terms; some whole has exactly `R(n)`. | THEOREM |
| `WholeRecord` | The record registers each history (index triple) in the one term that covers it, and every term registers some history. `UniformCover` with `T > 0` implies it (`UniformCover.wholeRecord`). | NAMED HYPOTHESIS |
| `WholeRecord.registrations_eq` | The record of the whole has exactly one cell per term. | THEOREM |
| `WholeRecord.cells_ge` | Over `ℝ`, `n ≥ 1`: at least `R(n) ≥ n^{9/4}` cells. No record of a whole over `ℝ` has cell exponent below `9/4`. | THEOREM |
| `TripleCoupling.absorb_heat_ge_card` | Absorbing the uniform triple label into a record of `\|R\|` states costs at least `k_B T (3 ln n − ln \|R\|)`. | THEOREM |
| `rankRecord_heat_ge` | Into a record with one state per term of a whole with `R(n)` terms: at least `k_B T ln (n³/R(n))`, with `(3/4 − ε) ln n − ln C_ε ≤ ln (n³/R(n)) ≤ (3/4) ln n`. | THEOREM |
| `log_bestTicks_div_log_tendsto`, `log_bestTicks_tendsto_of_matMulExponent` | `ln (n³/R(n)) / ln n → 3/4`; under `MatMulExponent ω`, `→ 3 − ω`. | THEOREM |
| `productReadout_not_wholeRecord` | For `n ≥ 2` and every whole over `ℝ` with `WholeRecord`: the product readout `C_ij` has fewer cells than the whole's record, and it puts two histories that the whole registers in different terms into one cell. | THEOREM |
| `productRecord_heat_ge`, `rankRecord_floor_lt_product` | Into the `n²` cells of the product readout the forced heat is `k_B T ln n`; for `n ≥ 2` that exceeds `k_B T ln (n³/R(n))`. | THEOREM |

What is forced and what is a reading. Forced, given `WholeRecord`: cells `=` terms `≥ R(n) ≥ n^{9/4}`, so `w ≥ 9/4` for every whole over `ℝ`. Forced for the cheapest whole, the one with `R(n)` terms: cells `≤ R(n)`, the cell exponent is `9/4` in the limit and the forced heat per collapse is `k_B T (3/4 + o(1)) ln n`. At a finite `n` the record has `R(n)` cells, not `n^{9/4}`; `n^{9/4} ≤ R(n)` is all the library gives exactly. Two readings remain, neither a theorem here: that the whole is the cheapest one (premise 13: the whole pays only for what is registered), and that a physical registration records the whole's terms rather than the job's output. The product readout answers the second question one way only: it is a record of the output, not of the whole's terms, and it merges terms the whole keeps apart.

A record that cannot cancel and computes the job by itself (`ZeroSumFree`) needs `n³` terms (`card_triples_le_rank`). The record of the whole registers the whole's terms and leaves the cancellation in the whole.

### A5. Quantum corollaries of A3

Standard formalism: `vonNeumann_pinch_sub_le` and its Kraus form (`KrausBound.lean`). No strong subadditivity of quantum entropy is used.

| Theorem | Statement | Status |
| --- | --- | --- |
| `CorrRecordedQuantumHistory`, `quantum_clausius_corr` | The pinching labels of a `QuantumHistory` are the labels of a `CorrRecordHistory`. Between steps `p ≤ q`: heat `+ k_B T ΔH(record) ≥ k_B T (ΔS_vN − Σₖ I(labelₖ; recordₖ))`. | Definition, THEOREM |
| `quantum_clausius_corr_sub_capacity` | Heat `≥ k_B T (ΔS_vN − Σₖ I(labelₖ; recordₖ) − ln \|R\|)`. | THEOREM |
| `RecordedQuantumHistory.toCorr`, `toCorr_sharedInfo` | With fresh labels the mutual-information term is zero: §A2 is the special case. | THEOREM |
| `CutRecordedQuantumHistory`, `cut_quantum_clausius` | A quantum history whose labels are a finite cut's observations (`CutRegistrar`): heat `≥ k_B T (ΔS_vN − Σₖ I(obsₖ; memₖ) − ln \|M\|)`. | Definition, THEOREM |
| `cut_quantum_heat_law` | With each observation independent of the memory: heat `≥ k_B T (ΔS_vN − ln \|M\|)`, in bits `k_B T ln 2 (Δ entropyCount − log₂ \|M\|)`. The capacity is the cut's memory; `n^w` is the case `\|M\| ≤ n^w`. | THEOREM |

| `KrausFamily`, `vonNeumann_kraus_sub_le` | For any Kraus operators (`Σ_b K_bᴴ K_b = 1`): `S(Σ_b K_b ρ K_bᴴ) − S(ρ) ≤ H(p)`, `p(b) = tr(K_b ρ K_bᴴ)`. The `X Xᴴ` proof of `vonNeumann_pinch_sub_le` with Kraus operators in place of projectors; no strong subadditivity. | THEOREM |
| `QuantumHistory.seqOp`, `seqOp_complete`, `state_mat_eq_seq` | The first `t` steps of a quantum history are one instrument with operators `Π_{b_{t−1}} U_{t−1} ⋯ Π_{b₀} U₀`, complete, giving the state after `t` steps. `seqDist t` is the sequential (Lüders) law of the outcomes. | Definition, THEOREM |
| `QuantumHistory.entropy_le_seqDist` | `S(ρ_t) − S(ρ₀) ≤ H(b₀, …, b_{t−1})`. | THEOREM |
| `seqDist_init`, `seqDist_last`, `seqDist_succ`, `seqDist_eq_sum` | Marginals are consistent; the outcome of step `t` has the block distribution of `pre t`; `H(b₀ … b_{t−1}) = Σ_{k<t} H(b_k \| b₀ … b_{k−1})`. | THEOREM |
| `QuantumHistory.entropy_le_sum_condEntropy` | `S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k \| b₀ … b_{k−1})`, each term at most `H(b_k)`. A record that keeps every outcome needs no freshness. | THEOREM |

Formerly NOT SHOWN here: the statement without the mutual-information term for a record of fixed capacity with correlated labels. It is proved in §A6 (`QuantumCutRecord.quantum_clausius`), and §A6 proves that the term cannot be dropped in `CorrRecordedQuantumHistory`, where the joint law of record and label is a free input (`mutualInfo_term_needed`).

### A6. A record of fixed capacity fed by the history's own collapses: Clausius without the mutual-information term

Lean: `RegistrationHeat/QuantumClausius.lean`, `RegistrationHeat/RankRecord.lean`. Standard formalism for the quantum side (`vonNeumann_kraus_sub_le` through `entropy_le_sum_condEntropy`); Shannon entropy and the second law for the record.

**The model.** A `QuantumHistory` (unitary, then pinching onto the blocks the cut distinguishes, at every step) is registered by a finite cut with memory `M`. The labels `b₀ b₁ …` of its collapses have their sequential law `seqDist`. The memory's prior content is drawn from `ν`, uncorrelated with the system (the joint law is `ν ⊗ seqDist`: the record has not registered the system before the history starts), and at step `k` the memory absorbs `b_k` by the cut's update `u k`. So the memory at step `k` is `cutMemAt u k m₀ (b₀ … b_{k−1})`, and the joint law of (memory, label) at every step is derived (`recJoint`), not supplied. This removes the free input of `CorrRecordHistory` named in §A5 (i).

| Theorem | Statement | Status |
| --- | --- | --- |
| `sum_pushDist_mul` | An expectation under `f₊ p` is an expectation under `p`. | THEOREM |
| `condEntropy_le_push` | `H(b \| a) ≤ H(b \| f a)` for every joint law of `(a, b)` and every `f`. Gibbs's inequality, termwise, as in `condEntropy_eq_iff_indep`. | THEOREM |
| `shannonEntropy_strong_subadditivity` | Classical strong subadditivity: `H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)`, in the repository's `shannonEntropy`. | THEOREM |
| `pushDist_prod_map_snd` | `(id × g)₊ (p ⊗ q) = p ⊗ g₊ q`. | THEOREM |
| `cutMemAt`, `recLaw`, `recJoint`, `recFullJoint` | The memory as a function of (prior content, earlier labels); its law at step `k`; the law of (memory, label); the law of ((prior content, earlier labels), label). | Definition |
| `fstDist_recJoint`, `sndDist_recJoint`, `recLaw_succ`, `recLaw_zero` | The memory marginal is `recLaw k`; the label marginal is the block distribution of the pinching of step `k`; the memory's law at `k + 1` is the image of (memory, label) under `u k`; at `k = 0` it is `ν`. | THEOREM |
| `condEntropy_seqJoint_le_recJoint` | `H(b_k \| b₀ … b_{k−1}) ≤ H(b_k \| memory_k)`. The memory is a function of (prior content, earlier labels); the prior content is uncorrelated with the labels, so conditioning on it adds nothing; then `condEntropy_le_push`. | THEOREM |
| `QuantumCutRecord` | At every step one second-law process on (memory, label carrier) takes `recJoint k` to the updated memory, the carrier left at `slot`. The same physical input as `CutRegistrar`. | NAMED HYPOTHESIS |
| `QuantumCutRecord.toHistory`, `toCorr` | Its registrations are a `CorrRecordHistory` and a `CorrRecordedQuantumHistory` whose record is the memory. | Definition |
| `entropy_le_condInfo` | `S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k \| memory_k)`. | THEOREM |
| `QuantumCutRecord.quantum_clausius` | From the start to step `t`: heat `+ k_B T ΔH(memory) ≥ k_B T ΔS_vN`. No mutual-information term; the labels may be correlated with the memory. | THEOREM |
| `quantum_clausius_sub_capacity` | Heat `≥ k_B T (ΔS_vN − (ln \|M\| − H(ν)))`, hence `≥ k_B T (ΔS_vN − ln \|M\|)`. | THEOREM |
| `quantum_clausius_of_full` | With the memory full at the start, `H(ν) = ln \|M\|`: heat `≥ k_B T ΔS_vN`, in bits `k_B T ln 2 · Δ entropyCount`. `δQ ≥ T dS` for a fixed-capacity record with correlated labels. | THEOREM |
| `heat_ge_outcomes` | Over any stretch `[p, q)`: heat `+ k_B T ΔH(memory) ≥ k_B T (H(b₀ … b_{q−1}) − H(b₀ … b_{p−1}))`. | THEOREM |

**Which term cannot be removed, and where it is nonzero.**

| Theorem | Statement | Status |
| --- | --- | --- |
| `copyJoint`, `copyRecord`, `QuantumHistory.repeated` | A record that holds a copy of each label before it arrives; the history that pinches onto the same blocks at every step with no unitary. | Definition |
| `repeated_blockDist` | Repeating one pinching leaves its block distribution as at the start. | THEOREM |
| `mutualInfo_term_needed` | For every state with an entry between two different blocks there is a `CorrRecordedQuantumHistory` with heat `+ k_B T ΔH(record) < k_B T ΔS_vN` over the first step, and `Σ I(label; record) > 0`. | THEOREM |
| `coherentPair`, `mutualInfo_term_needed_qubit` | `\|+⟩⟨+\|` (every entry `1/2`) pinched in `{\|0⟩, \|1⟩}`: the same, explicitly. | Definition, THEOREM |

So the exact term is `Σₖ I(labelₖ; recordₖ)` of `quantum_clausius_corr`, and it is removable exactly in the sense proved: when the correlation between record and label is made by the history itself (the record's content is a function of earlier labels and of a prior content uncorrelated with the system). In `CorrRecordedQuantumHistory` the joint law is free, and a record correlated with a label before the collapse that produces it absorbs that label at no heat; that is where the term is nonzero. *My view:* such a joint law is not the law of any state of system and record whose system part is `ρ₀` with coherence; that is a reading, not a theorem here.

**The quantum step the horizon side consumes.** `HorizonCut.heat_ge` (§D‴) takes, on each null generator, the bits `L.bits k` with `ln 2 · bits = Σ H(label | record)` (`labels_are_lost`) and gives heat `≥ k_B T ln 2 (bits − σ δA)`.

| Theorem | Statement | Status |
| --- | --- | --- |
| `QuantumHorizonCut` | For every null generator, the record of the pencil (`HorizonCut.pencil`) is the memory of a `QuantumCutRecord` on `ℂ^V`, from the start of its history (`start_zero`, `realises`). | NAMED HYPOTHESIS |
| `QuantumHorizonCut.entropy_le_bits` | On every null generator, the von Neumann entropy produced by the pencil's quantum history is at most `ln 2 · L.bits k`. | THEOREM |
| `QuantumHorizonCut.heat_ge` | Saturated at the start of the pencil: heat `≥ k_B T (ΔS_vN − ln 2 · σ δA)`. `HorizonCut.heat_ge` with `entropy_le_bits`. | THEOREM |
| `QuantumHorizonCut.entropy_le_area` | Under `RegistrationBalance`: `ΔS_vN ≤ ln 2 · σ δA` on every null generator. | THEOREM |
| `entropy_le_area_of_einstein` | With the hypotheses of `balance_iff_einstein` (connected region, reversible emitters, one `σ`) and every horizon record a quantum cut's memory: Einstein's equation with some `Λ` and coupling `2π/(ħ σ ln 2)` implies `ΔS_vN ≤ ln 2 · σ δA` at every point and on every null generator. | THEOREM |

The types match: a `PencilRecord`'s state types and bath are those of the `QuantumCutRecord`, and the link is an equality of `CorrRecordHistory` values. What does not match is the interval: `QuantumCutRecord.quantum_clausius` is from the start of the history, so `QuantumHorizonCut` asks that each pencil start at step `0` of its history (`start_zero`). Saturation at that start is `H(ν) = ln 2 × registrars held`, which the model allows, since `ν` is free.

**The record of a rank-optimal whole** (`RankRecord.lean`).

| Theorem | Statement | Status |
| --- | --- | --- |
| `schoolbook_wholeRecord` | The schoolbook whole (`n³` terms) satisfies `WholeRecord` for every `n`. | THEOREM |
| `rankOptimal_wholeRecord_one` | `R(1) = 1`, and the schoolbook whole is a rank-optimal whole with `WholeRecord`. | THEOREM |
| `strassenReal`, `strassenReal_wholeRecord` | Strassen's seven terms over `ℝ` satisfy `WholeRecord`: each of the eight histories in one term, term `0` holding two. | Definition, THEOREM |
| `strassenReal_cells` | Its record has `7` cells; the library gives `5 ≤ R(2) ≤ 7`. | THEOREM |
| `rankOptimal_wholeRecord_two_iff`, `rankOptimal_wholeRecord_two` | Strassen's whole is rank-optimal exactly when `R(2) = 7`; given `R(2) = 7` (an input), a rank-optimal whole over `ℝ` at `n = 2` has `WholeRecord` and `R(2)` cells. | THEOREM |
| `termWeight`, `slice_eq`, `card_termWeight_ne_zero_ge`, `card_ge_sq_add_kills` | Toward `R(2) ≥ 7`, the substitution step over any field: the slice of the tensor at an invertible `A₀` is `A₀ᵀ ⊗ 1`, of rank `n²`, a sum of one rank-one matrix per term with `u_t(A₀) ≠ 0`; so every whole has at least `n² + #{t : u_t(A₀) = 0}` terms. | Definition, THEOREM |

### NOT SHOWN (A6)

* The von Neumann form over a stretch `[p, q)` with `p > 0`: `S(ρ_q) − S(ρ_p) ≤ Σ_{k∈[p,q)} H(b_k | memory_k)`. The memory at `p` is correlated with the earlier labels, and the needed `S(ρ_q) − S(ρ_p) ≤ H(b_p … b_{q−1} | b₀ … b_{p−1})` is not proved. Proved instead: the statement from the start, and the stretch form in the labels' Shannon entropy (`heat_ge_outcomes`). This is why `QuantumHorizonCut` carries `start_zero`. §A7: a theorem with no hypothesis (`entropy_stretch_le`, from the joint convexity of quantum relative entropy proved in `RelEntConvex.lean`); `QuantumHorizonStretch` drops `start_zero`.
* A prior memory content correlated with the system. The model takes `ν ⊗ seqDist`; `mutualInfo_term_needed` shows a record correlated with a label before its collapse breaks the bound, and nothing here states the bound for prior correlations made by an earlier quantum history. §A7: proved for a prior that is the record of an earlier stretch (`QuantumContinuation`) and for a prior correlated through a classical–quantum state (`CQCutRecord`), both theorems with no hypothesis on the entropy.
* That `QuantumHorizonCut` is inhabited with nonzero bits (as for `HorizonCut` in §D‴). §A7: impossible on the witness with one fixed `V` (`not_quantumHorizonCut`); with `V` depending on the generator the witness is realised with equality (`WitnessData.quantumStretch`).
* `R(2) ≥ 7` (Winograd 1971) is not in the library; the library proves `R(2) ≥ 5` from `n^{9/4} ≤ R(n)`. What remains, exactly: by `card_ge_sq_add_kills` it would follow from an invertible `A₀` at which three `A`-forms of every whole over `ℝ` vanish. Strassen's whole has such an `A₀` (checked by exhaustive search over its forms, not in Lean); that every whole, in particular a hypothetical six-term one, has one is not shown, and the case analysis of Winograd or Hopcroft–Kerr is not formalised. For `n ≥ 3` the library knows `R(n)` only between `n^{9/4}` and `C_ε n^{9/4+ε}`; no whole with exactly `R(n)` terms is exhibited, and nothing shows that a rank-optimal whole can be chosen with each history in one term. `WholeRecord` for a rank-optimal whole is therefore a theorem at `n = 1`, a theorem given `R(2) = 7` at `n = 2`, and open for `n ≥ 3`. The heat floor of the cheapest whole (`rankRecord_heat_ge`) does not use `WholeRecord`; only `WholeRecord.cells_ge` does.

### A7. Over a stretch, with a correlated prior, and on the horizon

Lean: `RegistrationHeat/QuantumStretch.lean`, `RegistrationHeat/RelEntConvex.lean`, `RegistrationHeat/KrausConvex.lean`. Standard formalism on the quantum side.

**Where the stretch bound comes from, and what it needs.** At step `k` the state is the mixture of its branches, `ρ_k = Σ_b p(b) σ_b` over the outcomes `b = b₀ … b_{k−1}` (`mixDensity_branch`); step `k` is one instrument (`stepKraus`: the unitary, then the block projectors). Each branch satisfies `S(K σ_b) − S(σ_b) ≤ H(b_k | branch b)` (`vonNeumann_kraus_sub_le`), and `Σ_b p(b) H(b_k | branch b) = H(b_k | b₀ … b_{k−1})` (`condEntropy_seqJoint_eq_branch`). What joins the branches is that the entropy the step produces is convex in the state, and it is exactly what overlapping branches need: when the branches are orthogonal the mixture's spectrum is the union of theirs and nothing more is used. For a general instrument that convexity is the concavity of the conditional von Neumann entropy (comparison: equivalent to quantum strong subadditivity, Lieb–Ruskai 1973). The convexity is proved here for every instrument (`krausGainConvex`, `KrausConvex.lean`); the stretch results use only the step of a history, a unitary followed by a pinching (`stepKraus_gainConvex`), which has the shorter proof that follows. The entropy a pinching produces is a relative entropy, `S(Pρ) − S(ρ) = D(ρ ‖ Pρ)` (`vonNeumann_pinch_sub_eq_relEnt`); `P` is linear; and `D` is jointly convex (`quantumRelEnt_mix_le`, the table below). So the stretch bound is a theorem with no hypothesis.

**Joint convexity of relative entropy** (`RelEntConvex.lean`; every row a THEOREM, no hypothesis). With `ρ = Σ p_i u_i u_iᴴ`, `σ = Σ q_j v_j v_jᴴ` and `ker σ ⊆ ker ρ`, `D(ρ ‖ σ) = ∫₀¹ Σ_{ij} |⟨u_i, v_j⟩|² p_i (p_i − q_j) / ((1 − u) p_i + u q_j) du`, and for each `u ∈ (0, 1)` the integrand is a decreasing affine function of a harmonic form that is a minimum of functions linear in the pair `(ρ, σ)`. A minimum of linear functions is concave, so the integrand, and with it `D`, is jointly convex.

| Theorem | Statement | Status |
| --- | --- | --- |
| `integral_relKern` | `∫₀¹ x (x − y) / ((1 − u) x + u y) du = x log x − x log y` for `x, y > 0`. | THEOREM |
| `harm_le`, `harm_eq` | `a b / (a + b) ‖z + w‖² ≤ a ‖z‖² + b ‖w‖²` for `a, b ≥ 0`, with equality at `z = b c / (a + b)`, `w = a c / (a + b)`. | THEOREM |
| `trace_quad_left`, `trace_quad_right` | `Re tr(Xᴴ ρ X) = Σ_{ij} p_i ‖(Uᴴ X V)_{ij}‖²`, `Re tr(Y σ Yᴴ) = Σ_{ij} q_j ‖(Uᴴ Y V)_{ij}‖²`. | THEOREM |
| `relPhi_le`, `relPhi_attained` | `Φ_{α,β}(ρ, σ) = Σ_{ij} \|⟨u_i, v_j⟩\|² (α p_i)(β q_j) / (α p_i + β q_j) = min_X (α Re tr(Xᴴ ρ X) + β Re tr((1 − X) σ (1 − X)ᴴ))` for `α, β ≥ 0`. | THEOREM |
| `relPhi_mix_ge` | `Σ_a w(a) Φ(ρ_a, σ_a) ≤ Φ(Σ w ρ, Σ w σ)`. | THEOREM |
| `quantumRelEnt_eq_sum`, `ker_entry` | `D(ρ ‖ σ) = Σ_{ij} \|⟨u_i, v_j⟩\|² (p_i log p_i − p_i log q_j)`; if `ker σ ⊆ ker ρ` and `q_j = 0`, then `p_i \|⟨u_i, v_j⟩\|² = 0`. | THEOREM |
| `quantumRelEnt_eq_integral`, `relInt_eq` | The integral formula; for `u ∈ (0, 1)` the integrand is `(1 − Φ_{1−u,u}(ρ, σ) / ((1 − u) u)) / (1 − u)`. | THEOREM |
| `relInt_mix_le`, `ker_mix` | The integrand is jointly convex; `ker σ_a ⊆ ker ρ_a` for all `a` gives `ker(Σ w σ) ⊆ ker(Σ w ρ)`. | THEOREM |
| `quantumRelEnt_mix_le` | `D(Σ w ρ ‖ Σ w σ) ≤ Σ_a w(a) D(ρ_a ‖ σ_a)` whenever `ker σ_a ⊆ ker ρ_a` (comparison: Lindblad–Uhlmann joint convexity). | THEOREM |
| `pinch_gain_convex`, `unitary_pinch_gain_convex` | `S(P(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(P σ_a) − S(σ_a))`, and the same with a unitary before the pinching. | THEOREM |

**Every instrument** (`KrausConvex.lean`; every row a THEOREM, no hypothesis). The general convexity reduces to joint convexity through the dilation `V x = Σ_b K_b x ⊗ e_b`: `S(K ρ) − S(ρ) = D(V ρ Vᴴ ‖ K ρ ⊗ 1/|β|) − ln |β|`, and both arguments are linear in `ρ`.

| Theorem | Statement | Status |
| --- | --- | --- |
| `spectralMap_eq_of_conj` | If `A = W diag(d) Wᴴ` with `W` unitary, `g(A) = W diag(g ∘ d) Wᴴ`: the spectral map does not depend on the eigenbasis (Lagrange interpolation on the joint spectrum). | THEOREM |
| `dil_isometry`, `vonNeumann_dilState`, `ptrB_dilState` | `Vᴴ V = 1`; `S(V ρ Vᴴ) = S(ρ)`; `tr_β (V ρ Vᴴ) = K ρ`. | THEOREM |
| `spectralMap_prodState`, `trace_mul_kronecker_one` | `g(τ ⊗ 1/\|β\|) = g(· / \|β\|)(τ) ⊗ 1`; `tr(Ω (M ⊗ 1)) = tr(tr_β Ω · M)`. | THEOREM |
| `kraus_gain_eq_relEnt`, `ker_prodState_le` | `S(K ρ) − S(ρ) = D(V ρ Vᴴ ‖ K ρ ⊗ 1/\|β\|) − ln \|β\|`; `ker(K ρ ⊗ 1/\|β\|) ⊆ ker(V ρ Vᴴ)`. | THEOREM |
| `krausGainConvexFor`, `krausGainConvex` | For every Kraus family: `S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(K σ_a) − S(σ_a))` (comparison: concavity of the conditional von Neumann entropy, equivalent to quantum strong subadditivity, Lieb–Ruskai 1973). | THEOREM |
| `mix_kraus_sub_le'` | For every Kraus family: `S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) H(p_a)`. | THEOREM |

| Theorem | Statement | Status |
| --- | --- | --- |
| `mixDensity` | The mixture `Σ_a w(a) σ_a` of density matrices (`RelEntConvex.lean`). | Definition |
| `KrausGainConvexFor K α` | For the Kraus family `K`, every law `w` on `α` and states `σ_a`: `S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(K σ_a) − S(σ_a))`. A proposition about `K`. | Definition |
| `KrausGainConvex ι β α` | `KrausGainConvexFor K α` for every Kraus family on `ℂ^ι` with outcomes in `β`. Proved for every family, `krausGainConvex` (`KrausConvex.lean`, table below); the stretch results need only the step case. | Definition; THEOREM |
| `mix_kraus_sub_le` | Given `KrausGainConvexFor K α`: `S(K(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) H(p_a)`. | THEOREM |
| `QuantumHistory.stepKraus_gainConvex` | Every step instrument of a quantum history satisfies `KrausGainConvexFor`, for every finite `α` (from `unitary_pinch_gain_convex`). | THEOREM |
| `condEntropy_eq_sum_of_cond` | `J(a, b) = w(a) P_a(b)` ⇒ `H(b \| a) = Σ_a w(a) H(P_a)`. | THEOREM |
| `stepKraus`, `state_succ_eq_kraus`, `branch`, `mixDensity_branch`, `krausDist_branch`, `condEntropy_seqJoint_eq_branch` | Step `k` as one instrument; the branch states; `ρ_k` is their mixture with the outcomes' law; the outcome of step `k` in branch `b` has law `p(b, c)/p(b)`; `H(b_k \| b₀ … b_{k−1})` is the branch average of its entropy. | Definition, THEOREM |
| `QuantumHistory.step_entropy_le` | `S(ρ_{k+1}) − S(ρ_k) ≤ H(b_k \| b₀ … b_{k−1})`. | THEOREM |
| `QuantumHistory.entropy_stretch_le` | `S(ρ_q) − S(ρ_p) ≤ Σ_{k∈[p,q)} H(b_k \| b₀ … b_{k−1}) = H(b_p … b_{q−1} \| b₀ … b_{p−1})`. | THEOREM |
| `unpaid`, `unpaid_nonneg`, `unpaid_zero` | `unpaid p = H(b₀ … b_{p−1}) − (S(ρ_p) − S(ρ₀)) ≥ 0`: the label information of the first `p` steps that did not become entropy; `unpaid 0 = 0`. | Definition, THEOREM |
| `entropy_stretch_le_add_unpaid` | Weaker form, proved without the convexity: `S(ρ_q) − S(ρ_p) ≤ H(b_p … b_{q−1} \| b₀ … b_{p−1}) + unpaid p`. | THEOREM |
| `QuantumCutRecord.entropy_stretch_le_condInfo`, `quantum_clausius_stretch` | `S(ρ_q) − S(ρ_p) ≤ Σ_{k∈[p,q)} H(b_k \| memory_k)` and `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN` over the stretch. The memory at `p` is correlated with the system through the earlier outcomes. | THEOREM |
| `quantum_clausius_stretch_of_full` | Memory full at `p`: `heat ≥ k_B T (S(ρ_q) − S(ρ_p))`. | THEOREM |
| `quantum_clausius_stretch_unpaid` | Weaker form: `heat + k_B T ΔH(memory) ≥ k_B T (ΔS_vN − unpaid p)`. | THEOREM |

So the heat law for a stretch is `δQ + T dS_record ≥ T dS_produced`, exactly and with no hypothesis on the entropy. The `unpaid` forms are weaker (`unpaid p ≥ 0`) and are kept because they need no convexity.

**Two records of one history** (task (b)). `QuantumContinuation Q p`: the memory of `Q` keeps registering the same history from step `p` on with a new update `u₂` and new second-law processes (NAMED HYPOTHESIS, the same input as `QuantumCutRecord`). Its content at `p` is the record of the first stretch. `compose` is the spliced `QuantumCutRecord` (`spliceU`, `cutMemAt_congr`); `compose_record_le`: up to `p` its memory is `Q`'s.

| Theorem | Statement | Status |
| --- | --- | --- |
| `quantum_clausius_composite` | No hypothesis: `heat₁[0, p) + heat₂[p, q) + k_B T (H(memory_q) − H(ν)) ≥ k_B T (S(ρ_q) − S(ρ₀))`. | THEOREM |
| `quantum_clausius_second` | `heat₂[p, q) + k_B T (H(memory_q) − H(memory_p)) ≥ k_B T (S(ρ_q) − S(ρ_p))`. No mutual-information term. | THEOREM |
| `quantum_clausius_second_unpaid` | Weaker form: the same with `− unpaid p` on the right. | THEOREM |

**A prior correlated with the system through a state.** `CQHistory`: with probability `ν(m)` the prior content is `m` and the system is in `ρ_m`, the classical–quantum state `Σ_m ν(m) |m⟩⟨m| ⊗ ρ_m`; fixed unitaries and blocks. `CQCutRecord` (NAMED HYPOTHESIS): a memory starting at `m`, updated by `u`, one second-law process per step from the derived law of (memory, outcome) (`memJoint`; its memory step is a theorem, `memJoint_succ`).

| Theorem | Statement | Status |
| --- | --- | --- |
| `CQHistory.mixDensity_law_branch` | The system's state after `k` steps is the mixture over (prior, outcomes) of the branches. | THEOREM |
| `CQHistory.step_entropy_le`, `entropy_le_condLabelInfo` | `S(ρ_t) − S(ρ₀) ≤ H(b₀ … b_{t−1} \| prior) = Σ_m ν(m) H_m(b₀ … b_{t−1})`. | THEOREM |
| `condEntropy_fullJoint`, `condEntropy_fullJoint_le_memJoint` | `H(b_k \| prior, b₀ … b_{k−1}) = Σ_m ν(m) H_m(b_k \| b₀ … b_{k−1}) ≤ H(b_k \| memory_k)`. | THEOREM |
| `CQCutRecord.quantum_clausius` | From the start, `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`, no mutual-information term, with the memory correlated with the system from the start. | THEOREM |

What cannot be removed for an arbitrary correlated prior: a correlation of record and label that no state of record and system produces. `mutualInfo_term_needed` (§A6) is that case, a free joint law with the record holding a copy of each label before the collapse that produces it; there the term `Σ I(label; record)` is nonzero and needed. A prior correlated through a classical–quantum state needs no such term. The §A6 reading ("such a joint law is not the law of any state of system and record with coherence") now has this theorem behind it: for every classical–quantum prior the bound holds, so a counterexample must come from outside that class.

**The horizon without `start_zero`** (task (d)).

| Theorem | Statement | Status |
| --- | --- | --- |
| `shannonEntropy_blockDist_le`, `QuantumCutRecord.condInfo_le_card` | A pinching on `ℂ^V` produces a label of entropy `≤ ln \|V\|`; a quantum cut absorbs `≤ (q − p) ln \|V\|` over `[p, q)`. | THEOREM |
| `QuantumHorizonStretch` | For every null generator `k`, the record of the pencil of `k` is the memory of a `QuantumCutRecord` on `ℂ^{V k}`; the pencil may start at any step and `V` may depend on `k`. | NAMED HYPOTHESIS |
| `QuantumHorizonCut.toStretch`, `toStretch_entropyProduced` | The §A6 structure (`V : Type`) is the case `V k = V`, `p = 0`, with the same entropy produced. | Construction, THEOREM |
| `QuantumHorizonStretch.entropy_le_bits` | `S(ρ_q) − S(ρ_p) ≤ ln 2 · L.bits k`. | THEOREM |
| `entropy_le_bits_of_start` | Pencil starting at `0`: the same, by the earlier route of §A6. | THEOREM |
| `entropy_le_bits_add_unpaid` | Weaker form: `S(ρ_q) − S(ρ_p) ≤ ln 2 · L.bits k + unpaid p`. | THEOREM |
| `QuantumHorizonStretch.heat_ge`, `entropy_le_area` | Saturated at the start, heat `≥ k_B T (ΔS_vN − ln 2 σ δA)`; under the balance, `ΔS_vN ≤ ln 2 σ δA`. | THEOREM |
| `QuantumHorizonStretch.bits_le` | `ln 2 · L.bits k ≤ (q − p) ln \|V k\|`. | THEOREM |
| `sqrtState`, `vonNeumann_sqrtState`, `appendQHist`, `appendQHist_entropy` | `\|ψ⟩`, `ψ = (√ν(i))ᵢ`, has entropy `0`; pinched in its own basis it produces exactly `H(ν)`. | Definition, THEOREM |
| `appendQuantum`, `appendQHist_recJoint`, `appendQuantum_toHistory` | The witness's appending record (§D⁗) is the record of a quantum cut: the joint law of (memory, outcome) of that history is the appending record's at every step. | Definition, THEOREM |
| `WitnessData.quantumStretch`, `quantumStretch_entropy` | The witness's horizon cut is realised by quantum cuts on `ℂ^β` (`β` the pencil's label type) on every null generator, and the entropy produced is exactly `ln 2 · bits = ln 2 σ δA(k) > 0`: the quantum step's bound is attained. | Definition, THEOREM |
| `WitnessData.not_quantumHorizonCut` | Obstruction: if the witness has a null generator, no `QuantumHorizonCut` of its cut on one fixed `ℂ^V` exists. Its pencils are one step, a step on `ℂ^V` carries `≤ ln \|V\|`, and its bits `t² σ δA(k)` on `t k` are unbounded on the null cone. | THEOREM |

So `start_zero` is removed, with no hypothesis on the entropy. The fixed `V` of §A6 is too strong for any horizon cut whose pencils have a bounded number of steps and unbounded bits; letting the system depend on the generator removes that.

### NOT SHOWN (A7)

* A prior correlated with the system other than through a classical–quantum state (for example entangled with it): not treated here. A free joint law of record and label needs the mutual-information term (`mutualInfo_term_needed`). §A8: for any joint state of system and memory the law holds with no correction (`EntangledCutRecord.quantum_clausius_stretch`); the conditional form needs the correlation the collapses export from system and memory, and a Bell pair shows it (`bell_conditional_uncorrected_fails`).
* `QuantumHorizonCut` with a fixed `V` inhabited with nonzero bits: impossible for the witness (`not_quantumHorizonCut`); not attempted for multi-step pencils.

### A8. A memory that starts entangled with the system

Lean: `RegistrationHeat/EntangledMemory.lean`. Standard formalism on the quantum side; Shannon entropy and the second law for the record.

**The model** (`EntangledHistory`). The system `ℂ^ι` and the memory `ℂ^M` start in any joint state `ω`: product, classically correlated or entangled. At step `k` the system is conjugated by `U k` and pinched onto `Π_b ⊗ 1`; the memory is not touched by the system's steps. As in §A, the pinching is the partial trace of one unitary interaction, so the whole loses nothing. The memory's basis `|m⟩` is its record basis: the cut's update `u k` acts on record states, so the first write reads the memory in that basis. Before that write, an entanglement of memory and system is content of the whole that no registration has collapsed.

**What the system's steps do to each side** (every row a THEOREM).

| Theorem | Statement | Status |
| --- | --- | --- |
| `EntangledHistory.joint`, `sys` | The history of system and memory together (`U k ⊗ 1`, blocks `Π_b ⊗ 1`), and the system's own history from `tr_M ω`. | Definition |
| `sysMarginal_state` | `tr_M ω_k` is the state of the system's own history at step `k`: whatever the memory holds, entangled or not, the system's steps do the same to the system. | THEOREM |
| `memMarginal_state` | `tr_S ω_k = tr_S ω` at every step. | THEOREM |
| `toCQ`, `cqState_toCQ_apply` | Reading the memory in its record basis gives the classical–quantum state `Σ_m ν(m) ρ_m ⊗ \|m⟩⟨m\|`, which is `ω` with every entry between two different record states set to zero. | Definition, THEOREM |
| `mixDensity_condState`, `sysMarginal_state_eq_cq` | Dephasing the memory leaves the system's state unchanged, at the start and at every step. | THEOREM |
| `toCQ_law_prob` | The law of (memory reading `m`, outcomes `b`) is the Born law of `ω` itself: `tr((K_b ⊗ \|m⟩⟨m\|) ω (K_b ⊗ \|m⟩⟨m\|)ᴴ)`, `K_b = Π_{b_{k−1}} U_{k−1} ⋯ Π_{b₀} U₀`. | THEOREM |
| `eq_cqState_of_dephased` | A memory with no coherence between its record states is classically correlated with the system: `ω` is its classical–quantum state. | THEOREM |

**The heat law.**

| Theorem | Statement | Status |
| --- | --- | --- |
| `EntangledCutRecord` | The memory absorbs the outcome of step `k` by `u k`; one second-law process per step from the derived law of (memory, outcome) to the updated memory. The same physical input as `QuantumCutRecord` and `CQCutRecord`. | NAMED HYPOTHESIS |
| `CQCutRecord.step_entropy_le_memJoint`, `entropy_stretch_le_condInfo`, `quantum_clausius_stretch` | Classical–quantum prior, over any stretch `[p, q)`: `S(ρ_q) − S(ρ_p) ≤ Σ_{k∈[p,q)} H(b_k \| memory_k)` and `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`. (§A7 had this from step `0` only.) | THEOREM |
| `EntangledCutRecord.sysEntropy_stretch_le` | Any joint start, over any stretch: `S(tr_M ω_q) − S(tr_M ω_p) ≤ Σ_{k∈[p,q)} H(b_k \| memory_k)`. | THEOREM |
| `EntangledCutRecord.quantum_clausius_stretch` | Any joint start, over any stretch: `heat + k_B T ΔH(memory) ≥ k_B T (S(tr_M ω_q) − S(tr_M ω_p))`. **No correction term.** | THEOREM |

So the answer to the question left open in §A7 is (i) for the inequality in the form the stretch theorem states: it holds for an entangled start, unchanged. The reason is the first table. The forced heat depends on the system's state and on the law of (memory, outcome), and both are those of the memory-dephased state, which is classical–quantum.

**The conditional form, and where it fails.** With `S(S|M) = S(ω) − S(tr_S ω)`, negative for an entangled `ω`, and `I(S:M) = S(tr_M ω) + S(tr_S ω) − S(ω)`:

| Theorem | Statement | Status |
| --- | --- | --- |
| `condVN`, `mutualVN`, `condVN_add_mutualVN` | `S(S\|M) + I(S:M) = S(tr_M ω)` at every step. | Definition, THEOREM |
| `condVN_stretch_le` | `ΔS(S\|M) ≤ H(b_p … b_{q−1} \| b₀ … b_{p−1})` over `[p, q)`: the labels' own information, with no credit for what the memory holds. | THEOREM |
| `quantum_clausius_conditional` | `heat + k_B T ΔH(memory) ≥ k_B T (ΔS(S\|M) − (I_p − I_q))`. The correction is the system–memory correlation the stretch's collapses export from system and memory; the whole keeps it, since each pinching is the partial trace of a unitary. It is the stretch theorem rewritten by the identity above, so it is exactly as sharp. | THEOREM |
| `bellState`, `bellRecord` | `Φ = \|ψ⟩⟨ψ\|`, `ψ = (\|00⟩ + \|11⟩)/√2`, pinched once in `{\|0⟩, \|1⟩}` on the system; a record that keeps its content, each step by the process that exports exactly `k_B T (H(initial) − H(final))`. | Definition |
| `bell_condEntropy_zero` | In that record the first label is a copy of the memory's reading: `H(b₀ \| memory₀) = 0`. | THEOREM |
| `bell_conditional_uncorrected_fails` | `heat + k_B T ΔH(memory) = 0 < k_B T ln 2 = k_B T ΔS(S\|M)`; `S(S\|M)` rises from `−ln 2` to `0`; `S(tr_M ω)` does not change; `I₀ − I₁ = ln 2`, the correction term exactly. | THEOREM |

So (ii) holds for the conditional count: without the term `I_p − I_q` it fails, and the counterexample is machine-checked. The exact correct statement is `quantum_clausius_conditional`. For a classical–quantum start the uncorrected conditional count is not proved here (it would follow from `S(Σ_m ν(m) ρ_m ⊗ |m⟩⟨m|) = H(ν) + Σ_m ν(m) S(ρ_m)`, not formalised); the machine-checked statements are the corrected form, valid for every start, and the Bell failure.

**The earlier laws are cases** (corollaries in Lean).

| Theorem | Statement | Status |
| --- | --- | --- |
| `cqState`, `memBlock_cqState`, `cqState_apply` | `Σ_m ν(m) ρ_m ⊗ \|m⟩⟨m\|` and its entries. | Definition, THEOREM |
| `CQHistory.toEntangled`, `toEntangled_memLaw`, `toEntangled_condState`, `toEntangled_law`, `toEntangled_memJoint`, `toEntangled_sysMarginal_state` | A classical–quantum history as a joint history: the same memory law, the same conditional states wherever `ν(m) ≠ 0`, the same law of (memory, outcome) and the same system state at every step. | Definition, THEOREM |
| `CQCutRecord.toEntangled`, `toEntangled_toHistory`, `quantum_clausius_stretch_of_entangled`, `quantum_clausius_of_entangled` | The classical–quantum record is an entangled-memory record with the same registrations; `CQCutRecord.quantum_clausius` (§A7) and its stretch form follow from `EntangledCutRecord.quantum_clausius_stretch`. | Definition, THEOREM |
| `QuantumCutRecord.prodCQ`, `prodCQ_memJoint`, `prodCQ_mixed`, `toCQRecord`, `toCQRecord_toHistory`, `quantum_clausius_stretch_of_entangled` | The product start `ρ₀ ⊗ ν` is the classical–quantum case with `ρ_m = ρ₀`; its law of (memory, outcome) is `recJoint`; `QuantumCutRecord.quantum_clausius_stretch` (§A7) follows from the entangled law. | Definition, THEOREM |

**On the horizon.**

| Theorem | Statement | Status |
| --- | --- | --- |
| `EntangledHorizonStretch` | For every null generator `k`, the record of the pencil of `k` is the memory of an `EntangledCutRecord` on `ℂ^{V k} ⊗ ℂ^R`, `R` the pencil's record states: the pencil's system may start in any joint state with the record. | NAMED HYPOTHESIS |
| `EntangledHorizonStretch.entropy_le_bits` | `S(tr_M ω_q) − S(tr_M ω_p) ≤ ln 2 · L.bits k` on every null generator. | THEOREM |
| `heat_ge`, `entropy_le_area` | Saturated at the start, heat `≥ k_B T (ΔS_vN − ln 2 σ δA)`; under the balance, `ΔS_vN ≤ ln 2 σ δA`. | THEOREM |
| `condProduced_le_bits` | `ΔS(S\|M) − (I_p − I_q) ≤ ln 2 · L.bits k`. | THEOREM |
| `QuantumHorizonStretch.toEntangled`, `toEntangled_entropyProduced` | The §A7 structure is the product case, with the same entropy produced. | Construction, THEOREM |

**What this means for the unification path.** The horizon heat law (§D′–D‴) charges the classical count of lost registrations, `ln 2 · bits = Σ H(label | record)`, and §A7 bounds by it the entropy produced in the state of what crosses. `EntangledHorizonStretch` proves the same bound, the same heat floor and the same balance bound when what crosses starts entangled with the record that stays. So the horizon heat law is not affected by that entanglement, given two things: the record reads its memory in a basis (its writes act on record states, which is what a registration is), and one second-law process per registration (`EntangledHorizonStretch`, the input already carried by §A7). What is not obtained is a bound on the conditional entropy of what crosses given what stays by the lost registrations alone. That quantity carries the exported correlation `I_p − I_q` (`condProduced_le_bits`), and the Bell pair shows `ln 2` of it with no bit lost (`bell_conditional_uncorrected_fails`). To identify the horizon's entropy with an entropy of what crosses given what stays, one would have to assume that its collapses export no correlation with what stays, `I_p = I_q`, or carry the term. Neither is shown or assumed here.

### Named hypotheses (A8)

`EntangledCutRecord`, `EntangledHorizonStretch`. Both say only that each registration is one second-law process; nothing about entropy is assumed.

### NOT SHOWN (A8)

* The bound with quantum side information: `S(tr_M ω_{k+1}) − S(tr_M ω_k) ≤ S(b_k | M)` with the memory left unread (comparison: it follows from the monotonicity of the Holevo quantity, equivalently strong subadditivity). Proved instead: the bound for the memory read in its record basis, which is what the record does.
* A record whose writes act coherently on the memory without reading it.
* `I_p ≥ I_q`, that a collapse of the system never creates correlation with the memory (comparison: monotonicity of relative entropy under the pinching `P ⊗ id`, which would follow from `quantumRelEnt_mix_le` with the pinching written as an average of unitary conjugations; not formalised).
* Whether a physical horizon pencil starts entangled with the record that stays.

### Referee objections (A8)

1. **The standard horizon entropy is an entanglement entropy** (referee). Entanglement entropy across a horizon (Bombelli–Koul–Lee–Sorkin 1986, Srednicki 1993) is the textbook candidate for the entropy in Jacobson's argument, and it is a conditional or reduced entropy of the kind that needs the correction here. *My view:* the area law of this programme is a count of lost registrations, not an entanglement entropy; the theorems say exactly how the two differ (by `I_p − I_q`), and the heat law is stated on the side that registrations pay for.

## B. A clock costs

A family of cuts `C i` of one whole, memory `M`, run for `t` steps. **MODEL** (`clockedBits`): a computer with one global clock writes every part's full register at every tick, `log₂ |M|` bits per part per tick.

| Theorem | Statement | Status |
| --- | --- | --- |
| `unclocked_le_clocked` | `Σᵢ cutCount (C i) t ≤ n · t · log₂ |M|`. | THEOREM |
| `clock_saving_ge` | If one cut is reversible, the clocked computer registers at least `t · log₂ |M|` bits more. | THEOREM |
| `clock_saving_unbounded` | With `|M| ≥ 2` the excess grows without bound. | THEOREM |
| `clock_costs` | With a persistently merging cut and a reversible cut: no count shares a clock with every cut, and the clocked computer's Landauer floor exceeds the family's by more than any bound. | THEOREM |

READING. The cost of a clocked simulation is not the cost of what it simulates; the difference is the price of registering parts that change without registering anything.

## C. Temperature is a tick rate

| Theorem | Statement | Status |
| --- | --- | --- |
| `RegistrationHeat.tickRate_mul_thermalTick`, `landauer_action` | The ledger's thermal tick is `ħ/(k_B T)`; its floor per tick times the tick is `ħ ln 2`. | THEOREM |
| `unruh_temperature_is_tick_rate` | A clock of proper acceleration `a` ticking at its Unruh thermal tick registers exactly `(T_U/ħ)(τ₂ − τ₁)` ticks between its own proper times `τ₁, τ₂` (`k_B = c = 1`). `T_U` is `ħ` times the accelerated count's tick rate. | THEOREM |
| `clockHeat`, `clockHeat_tickRate` | One place of a `RegistrationClock` as a ledger; its thermal rate is the clock's `tickRate`. The Landauer inequality comes from the second law in each write-and-reset cycle. | Definition, THEOREM |
| `clockHeat_tickRate_mul_lapse`, `clockHeat_tickRate_deeper` | At Tolman–Ehrenfest equilibrium, registration rate times lapse is `k_B T∞/ħ` at every place; deeper places register faster and pay more per tick. Gravity as a gradient of registration rate. | THEOREM |

## D. The relativity side

| Theorem | Statement | Status |
| --- | --- | --- |
| `Horizon.lostCount`, `lostCount_eq`, `lostCount_before`, `lostCount_after`, `lostCount_unending` | The registrations the outside never receives, inside count minus outside record, are a `TickCount`: zero up to the crossing, then tick for tick with the inside count, unending. | THEOREM |
| `rindler_lost_eq` | For a Rindler horizon this is the emitter's count minus the accelerated clock's latest reading, the record derived from light rays. | THEOREM |
| `schwarzschild_lost_eq` | For Schwarzschild, the infalling count minus the distant record from null rays. | THEOREM, uses `OutsideSignalsGlobal` |
| `NullEnergy` | `T_{ab} kᵃ kᵇ ≥ 0` along the generator. | NAMED HYPOTHESIS |
| `horizon_entropy_nonneg` | Under it, `η δA ≥ 0`. | THEOREM |
| `pencilHeat`, `pencilHeat_reversible` | One pencil as a ledger on the moments before and after it crosses: count `η δA / ln 2`, temperature `T_U`, heat `δQ`. Jacobson's Clausius relation is the registration heat law with equality. | Definition, THEOREM |
| `pencilHeat_T` | Its temperature is `ħ κ / 2π`, `ħ` times the tick rate of the Unruh count at acceleration `κ`. | THEOREM |
| `PencilRegistration.heat_law` | `δQ = T_U ln 2 × bits`. | Field; a THEOREM for the bits of section D′ (`LostRegistrars.heat_law`) |
| `PencilRegistration.area_law` | `ln 2 × (bits lost across the pencil) = η δA`: entropy proportional to area. | NAMED HYPOTHESIS (split in D′) |
| `PencilRegistration.toThermo`, `einstein_of_registration` | The registration heat law at `T_U` plus the area law give Jacobson's input and so `(2π/ħη) T = R + f G` for a unique `f` in `d ≥ 3`. | THEOREM |
| `registration_of_thermo` | Every `HorizonThermo` arises this way. So, given the geometric fields, Jacobson's Clausius input is equivalent to the registration heat law plus the area law. | Construction |

What `Jacobson.lean` assumes and concludes. `HorizonGeometry` carries symmetric `T, R`, constants `η, ħ, κ, c > 0`, the heat flux `δQ = κ c (k·Tk)`, the Unruh temperature `T_U = ħκ/2π` and the Raychaudhuri area change `δA = c (k·Rk)` (supplied from coordinate metrics by `Geometry`). `HorizonThermo` adds the Clausius relation `δQ = T_U η δA` for every null `k`. `jacobson_pointwise` concludes `∃! f, (2π/ħη) T = R + f G` for `d ≥ 3`; with conservation and the contracted Bianchi identity on a connected region, `jacobson_einstein_equation` gives Einstein's equation with a cosmological constant and `G_N = 1/(4ħη)`; `clausius_iff_einstein` is the converse.

Relation to earlier work. `Chain.bridge_three_einstein_of_registration_clausius` and `MeasuredSpacetime.registrationLedger_iff_ledger` already write the Clausius balance in bits, with the bits defined as `η δA / ln 2`, so the area law is built into the definition there. Here the count of lost registrations and the area law are separate, the temperature is tied to the registration core's Unruh count, and the same structure is instantiated by the quantum cut. `AreaFromCut` bounds crossing-bond entropy and also treats the identification with an area change as an input.

NOT SHOWN here; see D′. The pencil ledger above is first order and has two moments, not a history.

## D′. The pencil's bits are the registrations its emitters lose

Lean: `RegistrationHeat/Pencil.lean`, `RegistrationHeat/AreaCut.lean`.

**What is counted, per emitter.** An `Emitter` is a registration clock with its own ledger, ticking at its thermal tick `ħ/(k_B T)` in its own proper time, and the reading of its own clock at which it crosses. Its lost count is its own count made after that reading: exactly the registrations of it the outside can no longer make (`after_insideCount`: the part of the thermal count after the crossing is `lostCount`). An `EmitterFamily` reads each emitter's clock along the pencil's label, the affine parameter of the generator; the label orders moments on the horizon and is not a time.

### The count

| Theorem | Statement | Status |
| --- | --- | --- |
| `EmitterFamily.pencilCount`, `pencilCount_elapsed` | The sum of the emitters' lost counts read along the label is a `TickCount`; its increment over an interval is the sum of the emitters' increments, each on its own clock. No energy condition is used. | Definition, THEOREM |
| `emitter_elapsed_not_crossed`, `emitter_elapsed_crossing`, `emitter_elapsed_behind` | An emitter not across by the end of the interval contributes 0; one crossing inside it contributes `(own reading at the end − crossing reading)/τ₀`; one already behind contributes every tick of its own count over the interval. | THEOREM |
| `pencilBits_of_bifurcation` | If no emitter is behind at the start (the pencil starts at its bifurcation), the bits are the sum over the emitters crossing in the interval of their ticks after crossing. Only crossings count. | THEOREM |
| `pencilBits_uniform` | With a common tick `τ₀` and a common window `Δ` of own proper time after crossing: bits = (number crossing) × `Δ/τ₀`. | THEOREM |
| `pencilCount_unending` | If one emitter's clock reads past every bound along the label, the pencil's count exceeds every bound: that emitter's count runs on after its crossing and none of it reaches the outside. | THEOREM |

### The heat law, derived

| Theorem | Statement | Status |
| --- | --- | --- |
| `ledgerReparam`, `ledgerSum`, `ledgerSum_reversible` | A ledger read along a relabelled history is a ledger; ledgers at one `k_B` and one `T` sum to a ledger, reversible if each is. | Definition, THEOREM |
| `lostLedger`, `Emitter.lost_count`, `lostLedger_reversible` | The part of an emitter's own ledger after its crossing is a `RegistrationHeat` whose count is its lost count. The heat law for lost registrations is the emitter's own heat law, restricted. | Definition, THEOREM |
| `pencilLedger`, `pencilLedger_count` | The pencil's ledger: lost-heat ledgers read along the label and summed; its count is `pencilCount`. A `RegistrationHeat ℝ`, a history over the whole label. | Definition, THEOREM |
| `lostHeat_ge`, `lostHeat_eq` | Heat exported for lost registrations over an interval `≥ T ln 2 × bits`; `=` when every emitter is reversible. | THEOREM |
| `LostRegistrars.flux_is_lost_heat` | The energy flux `δQ` across the pencil of each null `k` is the heat its emitters, all at `T_U` with `k_B = 1`, export over the interval for their lost registrations. | NAMED HYPOTHESIS |
| `LostRegistrars.heat_ge`, `LostRegistrars.heat_law` | `δQ ≥ T_U ln 2 × bits` on every null `k`; with reversible emitters, `δQ = T_U ln 2 × bits`. | THEOREM |
| `LostRegistrars.toPencilRegistration` | These bits instantiate `PencilRegistration.bits`, with its `heat_law` proved; only `area_law` is still an input. | Construction |
| `LostRegistrars.thermalTick_eq` | An emitter at `T_U` with the horizon's `ħ` ticks once per `2π/κ` of its own proper time. | THEOREM |
| `LostRegistrars.pencilHeat_elapsed` | The two-moment ledger `pencilHeat` counts, between its moments, exactly the history's bits over the interval. | THEOREM |

### The null energy condition

| Theorem | Statement | Status |
| --- | --- | --- |
| `nullEnergy_of_lostHeat`, `LostRegistrars.nullEnergy` | If the flux across the pencil of `k` is the heat of lost registrations at `T_U`, then `k·T k ≥ 0`. The flux identification implies `NullEnergy`; it is no longer an extra hypothesis for these pencils. | THEOREM |
| `flux_ne_lostHeat` | Where `k·T k < 0`, no family of emitters at `T_U` and no interval has the flux as the heat of its lost registrations. | THEOREM |
| `area_law_fails_of_shrinking` | Where `δA < 0`, no count of registrations satisfies `ln 2 × bits = η δA` over any interval. | THEOREM |

READING. Where the null energy condition fails, the count of lost registrations is still a `TickCount`: monotone, because a registration is never undone. What fails is the identification of the flux with lost heat, and with it the area law. Monotonicity is carried by the count, not by the area.

### The area law

| Theorem | Statement | Status |
| --- | --- | --- |
| `deltaA_smul` | Rescaling a null generator by `t ≠ 0` multiplies `δA` by `t²`. | THEOREM |
| `integer_crossings_vanish` | If bits = `N k × b` with `N k` a natural number and one fixed `b > 0`, and the area law holds on every null `k`, then `N k = 0` and `δA = 0` on every null `k`. | THEOREM (obstruction) |
| `LostRegistrars.uniform_crossings_vanish` | The same for emitters with one tick and one window after crossing, the same for every generator: no emitter crosses any null pencil. | THEOREM (obstruction) |
| `cutFamily`, `cut_card`, `site_card` | MODEL (nearest-neighbour registration): registrars on a `w × h × (l + r + 2)` box; the outside registers the inside only through links crossing the plane; one emitter per crossing link. There are `w h` of them for every `l, r`; the box holds `w h (l + r + 2)` registrars. | Definition, THEOREM |
| `cut_bits`, `cut_bits_depth_free` | Under bifurcation, all crossing by the end, one tick `τ₀` and one window `Δ`: bits = `w h Δ/τ₀`, the same for every depth. Proportional to the cross-section, not to the volume. | THEOREM |
| `LostRegistrars.LostBitsPerArea σ` | bits = `σ δA` on every null `k`: `σ` lost bits per unit area change. | NAMED HYPOTHESIS |
| `area_law_of_density`, `density_of_area_law` | It gives the area law with `η = σ ln 2`; the area law is it with `σ = η/ln 2`. The density fixes `η`. | THEOREM |
| `einstein_of_lost_registrations` | Lost-registration bits, the flux identification, reversible emitters at `T_U` and the density give `(2π/ħη) T = R + f G` for a unique `f` in `d ≥ 3`, with `η = σ ln 2`. READING: with `jacobson_einstein_equation`, `G_N = 1/(4ħη) = 1/(4ħσ ln 2)`. | THEOREM |

What is proved about area against volume. Locality in the interval is proved: only emitters crossing in the interval count (`pencilBits_of_bifurcation`). On a lattice cut the number crossing is the cross-section, independent of depth (`cut_bits_depth_free`). What is not proved is that this cross-section count is Jacobson's area change `δA = c (k·R k)`; that identification is `LostBitsPerArea`, and `σ` is an input.

The obstruction is exact. A density counted in whole registrars with fixed bits each cannot give the area law on the whole null cone unless `δA = 0` there, because `δA` is quadratic in the generator's normalisation and a natural number cannot be. An area law that holds needs one of: the per-emitter window `Δ/τ₀` scaling as `t²` with the generator, real-valued counts of lost ticks (which `lostCount` already is), or the area law only on a finite fan (`AreaFromCut.FanCounts`, consistent with nonzero counts by `AreaFromCut.nonzero_fan_cells`).

## D″. The horizon balance: two registration counts, and Einstein's equation as their equality

Lean: `RegistrationHeat/Balance.lean`.

Two counts are kept apart, each with its own hypotheses, and no relation between them is built into either.

* **Matter side** (`LostRegistrars.bits`, D′): the registrations lost with the emitters that cross the pencil of a null generator `k`, each counted on its own clock after its own crossing. An increment of a `TickCount`, so never negative.
* **Geometry side** (`CrossSection.gained`): the change over the pencil of the number of registrars held on the horizon's cross-section. Signed.

**The balance** (`RegistrationBalance`): on every null generator the two are equal. In entropy units it is `ln 2 · bits = η δA` with `η = σ ln 2` (`balance_iff_area_law`).

### (a) The count over a pencil of extent ε

An emitter whose clock reads `r` per unit label, ticking every `τ₀`, crossing at label `s` of a pencil that ends at `ε`, loses `r (ε − s)/τ₀` ticks (`lostTicksAt`; for a linear clock this is `emitter_elapsed_crossing`, see `EmitterFamily.pencilBits_linear`).

| Result | Statement | Status |
| --- | --- | --- |
| `wedge_integral`, `continuumBits_eq` | Crossings at density `ν` per unit label on `[0, ε]`: `ν ∫₀^ε r (ε − s)/τ₀ ds = ν r ε²/(2τ₀)`. | THEOREM |
| `continuumBits_smul`, `continuumBits_smul_rates` | Extent `|t| ε`, or the same window read on the generator `t k` (density and clock rate per unit label each times `|t|`): the count is multiplied by `t²`, as `δA` is (`deltaA_smul`). | THEOREM |
| `pencilWeight`, `continuumBits_eq_weight` | With `n` crossings per unit label per unit cross-section `A`: bits `= (n r/τ₀) × A ∫₀^ε (ε − s) ds`. The second factor is Jacobson's pencil weight `c = ∫(−λ) dλ dA`, with `λ = s − ε`, so it is the weight that multiplies `k·R k` in `δA` and `k·T k` in `δQ`. | THEOREM |
| `ContinuumPencils.weight_eq` | The horizon's `c` is the continuum pencil's weight. | NAMED HYPOTHESIS |
| `ContinuumPencils.bits_eq_weight`, `area_law_iff` | The continuum count is `(n r/τ₀) c`. On a null `k`, bits `= σ δA` exactly when `n r/τ₀ = σ k·R k`: `c` cancels and the area law is a local statement. | THEOREM |
| `ContinuumPencils.Covariant`, `bits_smul`, `area_law_smul` | If `n r` scales as `t²` under `k ↦ t k`, the count is quadratic along every null ray, and the area law at `k` gives it at every `t k`. | Definition, THEOREM |
| `ContinuumPencils.exists_area_law` | For every horizon geometry with `k·R k ≥ 0` on the null cone and every `σ ≥ 0` there are covariant continuum pencils, with nonnegative density on the cone, whose count is `σ δA` on the whole null cone. For `σ > 0` the count is nonzero wherever `δA ≠ 0`. | THEOREM |
| `EmitterFamily.pencilBits_linear` | Starting at the bifurcation, all across by `q`, one tick `τ₀`, clocks reading `r` per label from crossing labels `s i`: bits `= ∑ r (q − s i)/τ₀`. | THEOREM |
| `sum_evenly_spaced`, `EmitterFamily.pencilBits_evenly_spaced` | `N` emitters crossing evenly spaced (midpoints of `N` equal parts of `[p, q]`) lose exactly `N r (q − p)/(2τ₀)` bits. | THEOREM |
| `evenly_spaced_eq_continuum` | At `N = ν (q − p)` this is the continuum count, and it is `N² · r/(2ντ₀)`. | THEOREM |
| `square_crossings_vanish`, `LostRegistrars.evenly_spaced_vanish` | Whole emitters, evenly spaced at one density `ν` per unit label, with one `r` and one `τ₀` for every generator: the area law on the whole null cone forces `N k = 0` and `δA = 0` on every null `k`. | THEOREM (obstruction) |

**Check of the lead's (a).** The quadratic scaling is true and is now a theorem, in the continuum and as an exact sum for evenly spaced crossings. It is consistent with the area law on the whole cone (`exists_area_law`), where integer crossings were not. What fails is the claim that the real-valued lost count is enough by itself. With whole emitters at a fixed density per unit label, the number crossing is tied to the extent, `N = ν ε`, and the evenly spaced sum is `N²` times a fixed amount. That is a natural number times a constant, so `integer_crossings_vanish` applies again (`evenly_spaced_vanish`). The obstruction goes away only when the number of crossings is real-valued, a density, so that the pencil's extent can be any real number. A finite family whose crossing labels are not evenly spaced is not covered by this obstruction.

### (b) The geometry count

| Result | Statement | Status |
| --- | --- | --- |
| `CrossSection` | For each pencil: a density `σ > 0`, an interval of label, the cross-section's area and the registrars it holds, along the label. | Structure |
| `CrossSection.density` | Registrars held `= σ ×` area. | NAMED HYPOTHESIS |
| `CrossSection.area_change` | Over the interval the area changes by Raychaudhuri's `δA = c (k·R k)`. | NAMED HYPOTHESIS |
| `CrossSection.gained`, `gained_eq` | The registrars gained over the interval are `σ δA` on every null `k`. | Definition, THEOREM |
| `CrossSection.lattice`, `lattice_gained` | MODEL: one registrar per site of spacing `a`. `density` holds with `σ = 1/a²`, and the count is the change in the number of sites. The area change is still the input. | Construction, THEOREM |

Sign convention. `gained > 0` means the cross-section holds more registrars at the end of the pencil than at the start. In the lead's wording these are registrars that the outside can no longer read through the cross-section. `δA ≥ 0` is what accompanies matter crossing under the null energy condition.

### (c) The balance and Einstein's equation

| Result | Statement | Status |
| --- | --- | --- |
| `RegistrationBalance L C` | `L.bits k = C.gained k` on every null `k`. | NAMED HYPOTHESIS (as an input) |
| `balance_iff_area_law` | The balance is `ln 2 · bits = (σ ln 2) δA`. | THEOREM |
| `clausius_of_balance`, `balance_of_clausius`, `balance_iff_clausius` | With reversible emitters and `flux_is_lost_heat`, the balance is exactly Jacobson's Clausius relation `δQ = T_U η δA` with `η = σ ln 2`. | THEOREM |
| `balance_iff_einstein_pointwise`, `einstein_unique_of_balance` | `d ≥ 3`, same hypotheses: the balance holds on every null generator exactly when `(2π/ħσ ln 2) T = R + f G` for some `f`, and then `f` is unique. | THEOREM |
| `balance_iff_einstein`, `balance_iff_einstein_standard`, `newtonG_density` | On a connected region with `SpacetimeHorizonField` (conservation, the contracted Bianchi identity, metric compatibility, connectedness), with matter and geometry counts at every point under the hypotheses above and one density `σ`: the balance at every point holds exactly when `R − ½(tr R) G + Λ G = 8π G_N T` at every point for some `Λ`, with `G_N = 1/(4ħσ ln 2)`. | THEOREM |
| `balance_iff_null_einstein` | Given the heat law, the balance is `(2π/ħσ ln 2) k·T k = k·R k` on the null cone: the null–null component of Einstein's equation. | THEOREM |
| `balance_density_unique` | Two geometry counts that balance the same matter count on a null `k` with `δA ≠ 0` have the same `σ`. | THEOREM |
| `geometryWithRicci`, `LostRegistrars.transport`, `balance_not_from_matter` | If the balance holds and some null pencil loses a nonzero number of bits, the geometry with the same matter, flux and temperature and curvature `2R` carries the same matter count with every hypothesis of `LostRegistrars`. No geometry count on it at the same density balances. | THEOREM |

Every hypothesis of the main theorem `balance_iff_einstein`, listed:
1. `d ≥ 3`.
2. `SpacetimeHorizonField`: Jacobson's geometric fields (`heat_flux`, `unruh_temp`, `raychaudhuri_area`) at every point, plus conservation, the contracted Bianchi identity, metric compatibility and connectedness.
3. At every point, `LostRegistrars`, with the named `flux_is_lost_heat`, emitters at `T_U` with `k_B = 1`, and `Reversible`.
4. At every point, `CrossSection`, with the named `density` and `area_change`, and one `σ > 0` for all points.

The equivalence is then a theorem: Einstein's equation holds exactly when the two registration counts balance.

**Does the balance follow from anything already here?** No. The proof of that is `balance_iff_null_einstein` together with `balance_not_from_matter`. Given the heat law, the balance has exactly the content of the null–null field equation. The matter side's hypotheses do not involve the curvature, so a geometry with different curvature satisfies all of them while the balance fails. The registration core gives a split of each emitter's count, `inside = outside record + lost` (`lostCount_eq`, with the record derived from light rays in `record_eq_outsideRecord`). It says nothing about where the lost part is held. The balance is the statement that the lost part is held on the horizon's cross-section, at `σ` registrars per unit area. It is a conservation law for registrations across a horizon: what the outside loses from crossing matter, the cross-section gains. READING: this matches the ontology's row that nothing is lost from the whole, only from the measured shadow, and locates where the lost registrations are held. The location and the density `σ` are the remaining physical input.

### (d) Where δA < 0 or the flux is negative

| Result | Statement | Status |
| --- | --- | --- |
| `CrossSection.gained_neg_of_shrinking` | Where `δA < 0` the geometry count is negative. | THEOREM |
| `balance_fails_of_shrinking` | There the two counts cannot balance: the matter count is never negative. | THEOREM |
| `balance_nullConvergence` | The balance implies `k·R k ≥ 0` on the null cone. (`k·T k ≥ 0` already follows from `flux_is_lost_heat` alone: `LostRegistrars.nullEnergy`.) | THEOREM |
| `flux_ne_lostHeat`, `area_law_fails_of_shrinking` (D′) | Where `k·T k < 0` no family at `T_U` has the flux as its lost heat; where `δA < 0` no count satisfies the area law. | THEOREM |

What each count does. The matter count stays a `TickCount` everywhere, because a registration is never undone. The geometry count follows the area and can go negative: a shrinking cross-section holds fewer registrars. So where the area shrinks, the balance as stated, a monotone count equal to a signed one, fails. A signed version would need registrations that return to the outside, and nothing in the registration core has them.

### (e) The flux identification and the boost weight

| Result | Statement | Status |
| --- | --- | --- |
| `EmitterFamily.lostHeat_linear` | Reversible emitters at `T`, `k_B = 1`, linear clocks: the lost heat over `[p, q]` is `∑ T ln 2 · r (q − s i)/τ₀`. Each share is weighted by `q − s i`, Jacobson's boost weight `−λ`. | THEOREM |
| `boostFlux` | `∑ κ E i (q − s i)`: the boost-weighted energy of the crossing emitters. | Definition |
| `FluxIsBoostEnergy` | `δQ` is that boost-weighted energy: the matter crossing the pencil is these emitters. | NAMED HYPOTHESIS |
| `EnergyIsTickCost` | `κ E = T ln 2 · r/τ₀`: boost energy times `κ` equals the Landauer cost per tick times ticks per unit label. | NAMED HYPOTHESIS |
| `lostTicks_eq_boost`, `energy_of_boostFlux` | Under `EnergyIsTickCost` the lost heat is `boostFlux`. Conversely, with one energy for all emitters and nonzero total weight, lost heat `=` boost flux forces `EnergyIsTickCost`. | THEOREM |
| `flux_is_lost_heat_of_boost` | `FluxIsBoostEnergy` and `EnergyIsTickCost`, together with reversibility, bifurcation, all across and linear clocks, give the field `flux_is_lost_heat` for the pencil. | THEOREM |
| `ContinuumPencils.flux_iff` | In the continuum, `δQ = T_U ln 2 · bits` on a null `k` exactly when `κ k·T k = T_U ln 2 · n r/τ₀`. `c` cancels, so the condition is the same for every extent. | THEOREM |

**Answer to (e).** The weighting is a theorem: lost ticks and Jacobson's boost-weighted flux carry the same weight `(end − crossing label)`, and in the continuum the same `c`. The identification is still a hypothesis, but it is reduced from an equation between two integrals over the pencil to two local statements: `FluxIsBoostEnergy` (the crossing matter is the emitters) and the per-emitter constant `EnergyIsTickCost`. With `T = T_U` and `τ₀ = ħ/T_U` (`thermalTick_eq`), `EnergyIsTickCost` reads `E = (ln 2/2π) T_U r` (`energyIsTickCost_unruh`, THEOREM).

### NOT SHOWN

* The balance itself. Given the rest, it is equivalent to the field equation.
* That the registrations lost from crossing matter are held on the cross-section. `lostCount_eq` does not locate them.
* `CrossSection.density` with a value of `σ` derived from the core, and `CrossSection.area_change` derived from a geometry of the cross-section along the label.
* That the named hypotheses can all hold at once with a nonzero crossing: a `LostRegistrars` and a `CrossSection` on one horizon geometry that balance with nonzero bits. `exists_area_law` gives this for the continuum count, not for a family of `Emitter` ledgers.
* A signed balance where `δA < 0`.
* `FluxIsBoostEnergy` and `EnergyIsTickCost` from a model of the matter.
* Unequal crossing densities along the pencil. The continuum results assume one density and one clock rate per pencil.

### Referee objections (D″)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **The balance is Einstein's equation restated** (referee). *My view:* yes, and it is proved as such (`balance_iff_null_einstein`). What the restatement adds is the form of the input: an equality of two counts, each defined without the other, so the field equation becomes a conservation law for registrations across a horizon, with `G_N` fixed by the density of registrars, `1/(4ħσ ln 2)`.
2. **Real-valued crossings are a continuum idealisation** (referee). `evenly_spaced_vanish` shows that whole emitters at a fixed density fail on the whole cone. The continuum count is the expected number of crossings. *My view:* the null cone's rescaling symmetry is what demands a density, and a density per unit label is how a count is read along a label that is not a time.
3. **The covariance hypothesis is chosen to make the scaling work** (referee). `Covariant` is what rescaling the generator does to a density and a clock rate per unit label (`continuumBits_smul_rates`). It is stated as a property of the pencils, not proved from a model of how the label is attached to the emitters.
4. **`σ` is an input** (referee). As in D′. The balance fixes it uniquely (`balance_density_unique`) but does not compute it. Bekenstein–Hawking would need `σ ln 2 = 1/(4ħG_N)`.
5. **Independence through doubling the curvature** (referee). `balance_not_from_matter` varies `R` with the matter held fixed. That shows the balance is not a consequence of the matter-side hypotheses. It does not show that no other premise of the programme implies it.

## D‴. The horizon as a record: the balance is saturation less merging

Lean: `RegistrationHeat/Saturation.lean`.

The proposal checked here: the horizon is a cut, the outside's record of what has crossed; its capacity is `ln 2` per registrar of the cross-section; the labels it absorbs are the matter's lost registrations; and the balance of D″ is the record's saturation. What is true is a little different from the proposal, and the differences are proved.

### (a) The record's ledger

A `HorizonRecord` is a `CorrRecordHistory` (§A3: labels with any joint law against the record, one second-law process per step) with a capacity `cap k` at each step and the field `entropy_le`: `H(record_k) ≤ cap k`. Over steps `[p, q)` three quantities are defined, none from the others: capacity growth `cap q − cap p`; information absorbed `condInfo = Σ H(label_k | record_k)`; information merged `mergedInfo = Σ (H(record, label)_k − H(record_{k+1}))`. The deficit is `cap k − H(record_k)`; `Saturated k` is deficit zero.

| Result | Statement | Status |
| --- | --- | --- |
| `HorizonRecord.ofStates`, `CutRegistrar.horizonRecord` | A record whose content at step `k` lies in a nonempty set `states k`, in particular a finite cut's memory, is a horizon record with `cap k = ln \|states k\|`; `entropy_le` is then proved. | Construction |
| `HorizonRecord.entropy_le` for a capacity that is not `ln` of a state count | The record's entropy is bounded by a real number (an entropy bound of Bekenstein's form). | NAMED HYPOTHESIS |
| `shannonEntropy_push_eq_iff_injOn`, `merged_eq_zero_iff_injOn`, `mergeFree_iff_injOn` | `H(f₊p) = H(p)` exactly when `f` is injective on the support of `p`. A step merges nothing exactly when the absorbing update is injective on the support of (record, label): the non-injective update of `tick_iff_collapse`, on the actual law. | THEOREM |
| `entropy_gain_eq` | `H(record_q) − H(record_p) = condInfo − mergedInfo`. Exact. | THEOREM |
| `growth_sub_info_eq` | `(cap q − cap p) − condInfo = deficit q − deficit p − mergedInfo`. Exact. | THEOREM |
| `heat_ge_merged` | The record's heat is at least `k_B T · mergedInfo`. | THEOREM |
| `growth_eq_info_of_saturated_mergeFree` | (i) Saturated at both ends and merge-free: capacity growth = information absorbed. | THEOREM |
| `growth_eq_info_iff` | Saturated at the start: capacity growth = information exactly when the end deficit equals the information merged. | THEOREM |
| `growth_eq_info_iff_saturated`, `growth_eq_info_iff_mergeFree` | Saturated at the start and merge-free: growth = information ⇔ saturated at the end. Saturated at both ends: growth = information ⇔ merge-free. | THEOREM |
| `merges_of_growth_lt`, `heat_ge_info_sub_growth` | (ii) Saturated at the start, growth < information: the record merges and exports at least `k_B T (information − growth) > 0`. | THEOREM |
| `unsaturated_of_growth_gt` | (ii) Saturated at the start, growth > information: the record is not saturated at the end, by at least the excess, whether or not it merges. | THEOREM |
| `balance_without_saturation` | A record (two states, a fair bit, an update that writes one value) saturated at the start whose capacity grows by exactly the information absorbed and which is neither saturated at the end nor merge-free. | THEOREM (counterexample) |

**Check of the lead's (ii).** The two inequalities are true as stated (`merges_of_growth_lt`, `unsaturated_of_growth_gt`). The iff "balance ⇔ saturated and merge-free" is false (`balance_without_saturation`): a record can merge exactly as much as it leaves unfilled. The true iff, given saturation at the start, is balance ⇔ deficit at the end = information merged. Either of the two conditions turns it into the other: with no merging, balance ⇔ saturated at the end; saturated at the end, balance ⇔ no merging.

### (b) The horizon cut

`HorizonCut L C`: for every null generator `k`, a horizon record of the pencil of `k` over an interval of steps, with two fields that are **NAMED HYPOTHESES**: `capacity_start`, `capacity_stop` (one bit per registrar: capacity `= ln 2 ×` the registrars the cross-section holds at each end) and `labels_are_lost` (information absorbed `= ln 2 ×` `L.bits k`). Saturation and merge-freedom are not fields. Their named forms are `HorizonSaturated` (saturated at both ends on every null pencil: the Bekenstein bound saturated, the horizon holds as much as its area allows) and `HorizonMergeFree` (no null pencil's record merges).

| Result | Statement | Status |
| --- | --- | --- |
| `HorizonCut.growth_eq` | Capacity growth `= ln 2 · σ δA` on every null generator. | THEOREM |
| `HorizonCut.balance_at_iff` | On a null `k`, the balance `bits = gained` is capacity growth = information absorbed. | THEOREM |
| `HorizonCut.balance_iff` | Saturated at the start of every null pencil: the balance holds exactly when on every null generator the end deficit equals the information merged. | THEOREM |
| `HorizonCut.balance_of_saturated_mergeFree` | (i) Saturated at both ends and merge-free on every null pencil: the balance holds. | THEOREM |
| `balance_iff_saturated_of_mergeFree`, `balance_iff_mergeFree_of_saturated` | Given one of the two conditions everywhere, the balance is the other. | THEOREM |
| `HorizonCut.heat_ge` | Saturated at the start: the record exports at least `k_B T ln 2 (bits − σ δA)`. | THEOREM |
| `HorizonCut.deltaA_eq_zero_of_finite` | If every null pencil's capacities are logarithms of natural numbers (finite records), `δA = 0` on every null generator. | THEOREM (obstruction) |
| `HorizonCut.balance_finite_trivial` | With finite records the balance holds only with zero bits and `δA = 0` on every null generator. | THEOREM (obstruction) |

**The obstruction is exact.** The proposal's record has `|M| = 2^{σA}` states. Capacity growth is then `ln b − ln a` for natural `a, b`: countably many values. `δA(t k) = t² δA(k)` (`deltaA_smul`) takes uncountably many as `t` varies. So finite records with one bit per registrar cannot carry the area on the whole null cone unless `δA ≡ 0`, which by the balance means nothing crosses. This is the record-side form of `integer_crossings_vanish`. What removes it, as in D″: a capacity that is a real number, not the logarithm of a count of states (`entropy_le` as a NAMED HYPOTHESIS), or the area law on a finite fan of generators only. With a real capacity every theorem of (a) and (b) holds unchanged; they never use that the capacity is a logarithm of a count.

### (c) Einstein's equation and the horizon record

| Result | Statement | Status |
| --- | --- | --- |
| `einstein_iff_deficit_eq_merged` | Under the hypotheses listed below and saturation at the start of every null pencil: Einstein's equation with some `Λ` and coupling `2π/(ħσ ln 2)` holds at every point exactly when, at every point and on every null generator, the record's end deficit equals the information it merged. | THEOREM |
| `einstein_of_saturated_mergeFree`, `einstein_of_horizonSaturated_mergeFree` | `HorizonSaturated` and `HorizonMergeFree` at every point give Einstein's equation. | THEOREM |
| `einstein_iff_saturated_of_mergeFree` | Merge-free everywhere: Einstein ⇔ saturated at the end of every null pencil. | THEOREM |
| `einstein_iff_mergeFree_of_saturated` | Saturated at both ends everywhere: Einstein ⇔ merge-free everywhere. | THEOREM |

Every hypothesis of `einstein_iff_deficit_eq_merged`:
1. `d ≥ 3`.
2. `SpacetimeHorizonField`: Jacobson's geometric fields at every point, conservation, the contracted Bianchi identity, metric compatibility, connectedness.
3. At every point `LostRegistrars` with the named `flux_is_lost_heat`, emitters at `T_U` with `k_B = 1`, `Reversible`.
4. At every point `CrossSection` with the named `density` and `area_change`, one `σ > 0` for all points.
5. At every point `HorizonCut` with the named `capacity_start`, `capacity_stop`, `labels_are_lost` (and, for a capacity that is not `ln` of a state count, the named `entropy_le`).
6. Saturation at the start of every null pencil (`SaturatedStart`, a NAMED HYPOTHESIS).

By `deltaA_eq_zero_of_finite`, if every record in 5 is finite the hypotheses hold only where `δA = 0` on the whole null cone. The capstone with nonzero crossing needs the real capacity of (b).

### (d) Where the area shrinks

| Result | Statement | Status |
| --- | --- | --- |
| `HorizonCut.heat_ge_of_shrinking` | Saturated at the start, `δA < 0` on a null `k`: the record merges and exports at least `k_B T ln 2 (bits + σ\|δA\|) > 0`. | THEOREM |

The inequality that holds in place of the balance, for every sign of `δA`, is `heat_record ≥ k_B T ln 2 (bits − σ δA)` (`heat_ge`). Where the area grows the floor can be zero; where it shrinks it is positive even with nothing crossing: a saturated record whose capacity falls has to merge, and the merge is paid. In the model nothing returns to the outside as registrations; what the record cannot keep is exported from it as heat, and the whole loses nothing (`erased_goes_to_whole`). READING: this has the form of horizon emission from a shrinking horizon. It is not a theorem here about any radiation spectrum.

### (e) σ

| Result | Statement | Status |
| --- | --- | --- |
| `couplingConstant_density` | The coupling at `η = σ ln 2` is `2π/((ħσ) ln 2)`. | THEOREM |
| `couplingConstant_rescale` | `ħ ↦ λħ`, `σ ↦ σ/λ` leaves it unchanged: the field equation fixes `ħσ`, not `σ`. | THEOREM |

No statement in the library fixes `σ`. `landauer_action` gives an action per tick, `ħ ln 2`, and `thermalTick_eq` gives the Unruh tick `2π/κ` of proper time; neither is an area. A density per unit area needs a length, and with `c = k_B = 1` the only constant left is `ħ`, an action. "One registrar per thermal cell" would give an area per registrar of order `(2π/κ)²`, which depends on `κ`; `balance_iff_einstein` needs one `σ` at every point while `κ` differs from one local horizon to the next. So `σ` stays an input. `σ ln 2 = 1/(4ħG_N)` is the Bekenstein–Hawking value, and it is an identification with `G_N`, not a derivation.

### Named hypotheses (D‴)

`HorizonCut.capacity_start`, `capacity_stop` (one bit per registrar), `HorizonCut.labels_are_lost` (the absorbed labels are the matter's lost bits), `HorizonRecord.entropy_le` when the capacity is not `ln` of a state count, `HorizonSaturated` (and its start form `SaturatedStart`), `HorizonMergeFree`.

### Which conditions follow from the core (the lead's (iii))

* **Merge-freedom does not follow from the reversibility of the whole.** A finite cut's update `C.u` is data of the cut for any `ForwardWhole`, a bijective one included; `arrow_at_the_cut` concludes, for a bijective whole and a cut with a rich history, that the cut's update has no left inverse: the whole is reversible and its cut merges. Here `mergingRecord` is saturated at its start, meets every hypothesis of a horizon record, and merges. The whole loses nothing whatever the record does; `HorizonMergeFree` says more, that the horizon's own record keeps what crosses. It is a new input.
* **Saturation does not follow either.** `mergingRecord` is unsaturated at step 1. `HorizonSaturated` is the statement that the cross-section's record is at its Bekenstein bound at both ends of every pencil.
* READING (not a theorem here; `HorizonRecord` is not connected to `cutCount`): by `tick_iff_collapse` a merge-free record makes no ticks. Under `HorizonMergeFree` the horizon's record of what crosses keeps no count of its own over the pencil, while the emitters' own counts run on (`lostCount_unending`). Time does not stop at the horizon; the horizon record does not register.

### NOT SHOWN (D‴)

* `HorizonSaturated` and `HorizonMergeFree` from anything else in the library.
* A physical record whose capacity is a real number that is not `ln` of a count of states. By `deltaA_eq_zero_of_finite` the capstone needs one wherever `δA ≠ 0`.
* ~~That all the hypotheses of the capstone can hold together with nonzero bits.~~ Shown in D⁗ (`capstone_inhabited`).
* `labels_are_lost` from the emitters: that the information the horizon record absorbs is the lost registrations, one bit each. On one pencil, done in D⁷ (`tick_labels_are_lost_iff`, given whole ticks); on every null pencil excluded for whole ticks (`tick_records_vanish`).
* A value of `σ`.

### Referee objections (D‴)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **Saturation plus merge-freedom is the balance with new names** (referee). *My view:* partly. `balance_iff` shows the balance is weaker than the pair: it is one equation, deficit = merged. The gain is that each side is now a property of one record with a second-law ledger, so the balance failing has a price, `heat_ge`, and the shrinking case has a definite floor instead of no statement.
2. **`labels_are_lost` carries the physics** (referee). It equates the record's absorbed information, a conditional entropy, with `ln 2` times the matter's lost ticks. Nothing here derives it.
3. **A real-valued capacity is not a finite cut** (referee). Correct, and proved: finite records fail on the whole null cone (`deltaA_eq_zero_of_finite`). The real capacity is the same step D″ took for the matter count (a density of crossings).
4. **Bekenstein saturation holds only for black holes in equilibrium** (referee). `HorizonSaturated` is asked at both ends of every local pencil. It is a named input with this content, not a consequence of the stationary case.

## D⁗. A witness: the capstones' hypotheses hold together

Lean: `RegistrationHeat/Witness.lean`.

A theorem whose hypotheses cannot hold together says nothing. D″ and D‴ listed as NOT SHOWN that the hypotheses of `balance_iff_einstein` and `einstein_of_horizonSaturated_mergeFree` can be inhabited at once with nonzero bits. They can, on the whole null cone, with whole emitters, in every dimension `d ≥ 3`.

**Verdict: (A).** The capstones' hypotheses, as defined, are jointly satisfiable on the whole null cone with a positive number of lost bits on every null generator (`capstone_inhabited`). Two facts bound what that says, and both are proved or stated below: the region is one point, and each pencil's emitter window depends on the generator as `t²` under `k ↦ t k`. If each whole emitter's lost bits are instead required to scale as `|t|` (covariant linear clocks), whole emitters cannot carry the area law on the whole cone (`covariant_whole_crossings_vanish`), and only a real-valued number of crossings can; for that version the claim would drop to (B), and a real-weighted `LostRegistrars` is not defined here. (Now defined and inhabited: D⁶, `capstone_inhabited_covariant`.)

### (a) The witness

| Part | Construction | Lean |
| --- | --- | --- |
| Emitter | A clock with `k_B = 1` at `T`, counting `τ / τ₀` registrations at its own proper time `τ`, `τ₀ = ħ / T`; heat `T ln 2 ×` count. Reversible. | `thermalLedger`, `thermalLedger_reversible`, `thermalEmitter` |
| Pencil family | One emitter, its clock reading the pencil's label. Crossing inside `[p, q]` it loses `(q − cross) / τ₀`. | `singleFamily`, `singleFamily_elapsed` |
| Matter | Dust at rest in the local frame, `T = ρ e₀ e₀`; `k·T k = ρ k₀²`, and `k₀ ≠ 0` for null `k`. | `dustT`, `dust_quad`, `null_time_ne_zero` |
| Curvature | `R = α T`, `α = 2π / (ħ σ ln 2)`; `δA(k) = c α ρ k₀² > 0` on every null `k`. | `WitnessData.horizon`, `horizon_deltaA`, `horizon_deltaA_pos` |
| Region | One point. `div` and `extDeriv` are the zero maps; conservation, the contracted Bianchi identity and metric compatibility are `0 = 0`, connectedness is "a function on one point is constant". | `WitnessData.field` |
| Matter count | For every null `k`, one whole thermal emitter at `T_U`, crossing at label `0`, on the interval `[0, τ₀ σ δA(k)]`. `flux_is_lost_heat` is proved: `κ c ρ k₀² = T_U ln 2 σ c α ρ k₀²`. | `WitnessData.lost`, `lost_reversible`, `lost_bits`, `lost_bits_pos` |
| Cross-section | Area `A₀ + s δA(k)` for label `s ∈ [0, 1]`, `σ` registrars per unit area. `density` and `area_change` are proved. | `WitnessData.crossSection`, `WitnessData.balance` |
| Horizon record | At step 0 the record holds a law of entropy `ln 2 σ A₀` with an empty slot; the label has entropy `ln 2 σ δA(k)`; the update writes the label into the slot (injective). Capacity `ln 2 σ ×` area at each end; `entropy_le`, `capacity_start`, `capacity_stop`, `labels_are_lost` are proved. | `appendRecord`, `WitnessData.pencilRecord`, `WitnessData.cut` |

### (b) Results

| Result | Statement | Status |
| --- | --- | --- |
| `exists_probDist_entropy` | For every `h ≥ 0` there is a law on finitely many states with Shannon entropy exactly `h` (the mixture of a point mass and the uniform law, by the intermediate value theorem). | THEOREM |
| `WitnessData.einstein_direct` | In the witness, `R − ½ (tr R) G + Λ G = (2π / ħ σ ln 2) T` with `Λ = ½ tr_G R`. | THEOREM |
| `WitnessData.lost_bits`, `lost_bits_pos` | The witness's bits on the pencil of `k` are `σ δA(k)`, positive on every null generator. | THEOREM |
| `WitnessData.balance` | The balance holds on every null generator. | THEOREM |
| `appendRecord_condInfo`, `appendRecord_mergeFree`, `appendRecord_saturated_zero`, `appendRecord_saturated_one` | The appending record absorbs `H(ν)`, merges nothing, and is saturated at both ends when its capacities equal its entropies. | THEOREM |
| `WitnessData.cut_saturated`, `cut_mergeFree` | `HorizonSaturated` and `HorizonMergeFree` hold in the witness. | THEOREM |
| `WitnessData.capstone_hypotheses` | For every choice of the data (`ρ, σ, ħ, κ, c > 0`, `A₀ ≥ 0`) and every `d ≥ 3`, all the hypotheses of `einstein_of_horizonSaturated_mergeFree` hold, with the balance and positive bits on every null generator; Einstein's equation follows from that capstone. | THEOREM |
| `capstone_inhabited` | There exist a horizon field, matter counts, cross-sections with one `σ > 0` and horizon cuts satisfying every hypothesis of `balance_iff_einstein` and `einstein_of_horizonSaturated_mergeFree`, with positive bits on every null generator, and Einstein's equation. | THEOREM |
| `constantCurvature_deltaA_zero`, `constantCurvature_bits_zero` | If `R = f G` (de Sitter-like), `δA = 0` on every null generator, and under the balance no null pencil loses a bit. Constant curvature cannot be the witness. | THEOREM |
| `covariant_whole_crossings_vanish` | If the bits of every null pencil are `N(k) b(k)` with `N(k)` natural, `b > 0` and `b(t k) = \|t\| b(k)`, and the area law holds on the whole cone, then `N ≡ 0` and `δA ≡ 0`. | THEOREM (obstruction) |
| `WitnessData.lost_bits_smul` | The witness's emitter loses `t²` times as much on `t k`: it is not covariant in the sense of `covariant_whole_crossings_vanish`. | THEOREM |

### (c) Where the earlier obstructions bite, exactly

* `integer_crossings_vanish`, `uniform_crossings_vanish` and `evenly_spaced_vanish` assume one per-emitter amount, or one clock rate and one density, for every generator. `LostRegistrars` gives every pencil its own interval and does not require that. The witness's window `τ₀ σ δA(k)` takes the generator's normalisation into the window, so one whole emitter per pencil suffices. The obstruction that remains is the covariant one: per-emitter bits scaling as `|t|` force `N(t k) = |t| N(k)`, which no natural number does for every `t`.
* `deltaA_eq_zero_of_finite` assumes that every capacity is `ln` of a natural number. The witness's records have finitely many states, but their capacity is the real number `ln 2 σ × area`, and `entropy_le` is proved from the chosen laws. The obstruction is to a capacity that is the logarithm of a state count, not to a record with finitely many states.

### Named hypotheses (D⁗)

None new. Every named hypothesis of D″ and D‴ is proved in the witness: `flux_is_lost_heat`, `density`, `area_change`, `capacity_start`, `capacity_stop`, `labels_are_lost`, `entropy_le`, `HorizonSaturated`, `HorizonMergeFree`, `RegistrationBalance`.

### NOT SHOWN (D⁗)

* ~~A witness on a region with more than one point, with `div` and `extDeriv` the derivatives of non-constant fields.~~ Done on a lattice with difference operators (D⁶, `capstone_inhabited_extended`) and on `ℝᵈ` with Fréchet derivatives (D⁸, `capstone_inhabited_continuum`, `capstone_inhabited_metric`).
* ~~A witness in which each emitter's lost bits scale as `|t|` and the matter count is a `LostRegistrars`.~~ Done with a weighted count (D⁶, `capstone_inhabited_covariant`); by `covariant_whole_crossings_vanish` it needed a real-weighted family of emitters.
* That a record whose capacity is `ln 2 σ × area`, not `ln` of its state count, is a physical record.
* Anything derived. The witness is a consistency proof: the window `τ₀ σ δA(k)`, the label entropy `ln 2 σ δA(k)` and `R = α T` are chosen to meet the hypotheses.

### Referee objections (D⁗)

1. **A one-point region makes conservation and Bianchi empty** (referee). Correct. `SpacetimeHorizonField` asks for a linear `div` and `extDeriv` with four identities; on one point the zero maps satisfy them. The witness shows the pointwise hypotheses are consistent; the field-level hypotheses are consistent only in this trivial way here.
2. **The emitter's window is tuned to `δA`** (referee). Correct, and stated: the witness is about consistency, not derivation. `covariant_whole_crossings_vanish` says which tuning a covariant whole-emitter count cannot have.

## D⁵. The merging record on the horizon

Lean: `RegistrationHeat/MergingHorizon.lean`.

The record of an unclocked whole merges ([MERGING_RECORD.md](../MERGING_RECORD.md)): a registration writes the cell of a class of histories, and what the cell does not separate stays in the reversible whole. D‴ and D⁗ used a merge-free horizon record. Here the horizon record merges, by the law that `MergingRecord` proves for the whole's record, and both sides of `einstein_iff_deficit_eq_merged` are computed.

### (a) The merging record and what one registration merges

`mergeRecord f μ₀ ν`: a `HorizonRecord` that holds `μ₀`, receives a history `x` with law `ν`, and writes the cell `f x`. The general partition statement is stated for equally weighted histories (`uniformHist`), with `fibre`, `written`, `registrations`, `unregisteredBits` of `MergingRecord`.

| Result | Statement | Status |
| --- | --- | --- |
| `mergeRecord_condInfo` | The record absorbs `H(ν)`: the whole history's information. | THEOREM |
| `mergeRecord_mergedInfo` | It merges exactly `H(ν) − H(f₊ν)`. | THEOREM |
| `mergeRecord_mergeFree_iff` | It merges nothing exactly when `f` is injective on the histories of positive weight. | THEOREM |
| `shannonEntropy_push_uniformHist` | Equally weighted histories: `H(f₊ν) = ln \|H\| − (1/\|H\|) Σ_c \|fibre c\| ln \|fibre c\|`. | THEOREM |
| `merged_uniformHist` | What is merged is the mean, over histories, of the log of the class each is merged into. | THEOREM |
| `merged_uniformHist_ge` | It is at least `ln 2 · unregisteredBits f`, the core's merged bits at the readout step (`readout_mergedBits_eq`). | THEOREM |
| `push_uniformHist_uniform` | Uniform classes of size `T` over `r` cells: the cells hold `ln r`, the registration merges `ln T`. | THEOREM |

### (b) The stored fraction

`HorizonRecord.MergesFraction θ`: merged `= (1 − θ) ×` absorbed, so the record keeps `θ` of what it absorbs (`entropy_gain_of_fraction`).

| Result | Statement | Status |
| --- | --- | --- |
| `mergeRecord_fraction_uniform` | For uniform classes, `θ = ln r / ln (r T)`. | THEOREM |
| `fraction_power`, `fraction_nine_fourths` | With `N^w` cells of `N^{3−w}` histories (`cellsAt`, `classAt`), `θ = w/3` for every `N > 1`; at `w = 9/4`, `θ = 3/4` exactly, independent of `N`. | THEOREM |
| `storedFraction_pow_two` | Counted in one-bit registrations of one-bit histories (`2^a` cells of `2^b` histories), `θ = a/(a + b)`; with `a = R(n)`, `a + b = n³`, `θ = R(n)/n³ = n^{−3/4}` at the power law. | THEOREM |
| `rankFraction_tendsto`, `rankFraction_ge` | For the library's `R(n)` (fewest terms of a whole over `ℝ`), `ln R(n) / ln n³ → 3/4`, and `≥ 3/4` for every `n ≥ 2` (from `n^{9/4} ≤ R(n)`). Its exact value at finite `n` is not determined. | THEOREM |

Two accountings, both instances of one theorem. **Information**: the label is which of `n³` histories crossed, `3 ln n` nats; the cell keeps `(9/4) ln n`; `θ = 3/4`. **Count**: each history is one registration of one bit; `R(n)` bits are kept; `θ = R(n)/n³`. The horizon record's `labels_are_lost` (absorbed nats `= ln 2 ×` lost bits) does not choose between them; the choice is what one lost registration of an emitter is, one history or one bit of one.

### (c) The merging law on the horizon

**NAMED HYPOTHESIS** `HorizonCut.MergingLaw θ`: on every null generator `k` the record merges the fraction `1 − θ k` of what it absorbs. It is a theorem for a pencil whose record is `mergeRecord` with uniform classes (b). It is stated as a hypothesis on the horizon because of the first obstruction below.

| Result | Statement | Status |
| --- | --- | --- |
| `entropyGain_eq`, `merged_eq` | The record keeps `θ ln 2 · bits` and merges `(1 − θ) ln 2 · bits`. No saturation, no balance. | THEOREM |
| `split_clausius` | With reversible emitters and `flux_is_lost_heat`: it keeps `θ δQ/T_U` and merges `(1 − θ) δQ/T_U`. The Clausius entropy of what crosses splits `θ : 1 − θ`. | THEOREM |
| `heat_ge_merging`, `heat_ge_flux` | The merged part is paid: heat `≥ k_B T (1 − θ) ln 2 · bits`; with the record's bath at `k_B T = T_U`, heat `≥ (1 − θ) δQ`. | THEOREM |
| `bits_eq_zero_of_log_nat` (obstruction) | With the heat law, if every null pencil's record absorbs `ln` of a natural number (uniform labels, as in `mergeRecord` with `uniformHist`), no null pencil loses a bit. | THEOREM |

The obstruction is exact. `bits (t k) = t² bits k` (`LostRegistrars.bits_smul`, from the heat law) takes uncountably many values along a null ray; `ln N` countably many. So the uniform-class record with an exact count of histories cannot sit on every null pencil with nonzero crossing; only the ratio `θ` can be carried there, by laws that are not uniform (the witness, (f)). This is the record-side twin of `deltaA_eq_zero_of_finite`.

### (d) What Einstein's equation says: three answers, by one modelling choice

The choice is what the cross-section's capacity follows: what the record holds (branch S, `HorizonSaturated`), or what crosses (branch D, saturated at the start only). Both are named hypotheses; both are inhabited (f).

| Result | Statement | Status |
| --- | --- | --- |
| `gained_of_saturated` | Branch S: the cross-section gains `θ · bits` registrars on each null pencil. | THEOREM |
| `bits_sub_gained`, `balance_fails_of_saturated` | Branch S: the balance fails by exactly `(1 − θ) · bits`; for `θ ≠ 1` and nonzero bits it fails. | THEOREM |
| `balance_rescaled` | Branch S, one `θ > 0`: the balance holds at the density `σ/θ`. | THEOREM |
| `einstein_of_saturated_merging`, `newtonG_merging` | (ii) Branch S, one `θ > 0` everywhere: Einstein's equation holds with `G_N = θ/(4ħσ ln 2)`. At `θ = 3/4`, `G_N = 3/(16 ħσ ln 2)`. | THEOREM |
| `not_einstein_of_saturated_merging` | Branch S, `θ ≠ 1`, nonzero bits somewhere: Einstein's equation with `G_N = 1/(4ħσ ln 2)` fails. | THEOREM |
| `no_balance_of_varying`, `not_einstein_of_varying` | (iii) Branch S with `θ k₁ ≠ θ k₂` for two null directions that lose bits at one point: no density balances, and Einstein's equation fails for every coupling. The null–null equation reads `k·R k = θ(k) (2π/ħσ ln 2) k·T k`. | THEOREM |
| `balance_at_iff_deficit`, `einstein_iff_deficit_merging` | (i) Branch D: Einstein's equation with `G_N = 1/(4ħσ ln 2)` holds exactly when every record ends short of its capacity by `(1 − θ) ln 2 · bits`, the merged information. | THEOREM |

**Verdict on (1).**
* (i) **Exact, at `σ`**, in branch D. The mechanism: the cross-section's capacity grows by everything that crosses, `ln 2 · σ δA = ln 2 · bits`; the record fills `θ` of it; the unfilled `1 − θ` is exactly the information the registration merged, exported as heat (`heat_ge_flux`), and kept by the whole (`erased_goes_to_whole`). The horizon is then never saturated after a crossing: it holds `θ` of its new capacity.
* (ii) **Rescaled coupling**, in branch S with one `θ`: `G_N = θ/(4ħσ ln 2)`, a factor `θ = 3/4` at the power law, `ln R(n)/ln n³` at finite `n` with uniform classes, `R(n)/n³` in the count accounting. The rescaling cannot be seen in the field equation: `σ` is an input and only `ħσ` enters (`couplingConstant_rescale`), so `G_N` fixes `θ⁻¹σ`, not `σ`.
* (iii) **Explicit failure**, in branch S when `θ` depends on the null direction (for instance uniform-class records of different `n` along different generators at one point whose fractions `ln R(n)/ln n³` differ; the library gives only their limit `3/4` and the bound `≥ 3/4`, or the count accounting, where `θ = R(n)/n³` is `n^{−3/4}` at the power law): the extra term is `bits − gained = (1 − θ k) bits`, and no coupling works.

The quantity that does not depend on the branch is the split of the Clausius entropy (`split_clausius`): the horizon record keeps `θ δQ/T_U` and merges `(1 − θ) δQ/T_U`. With Einstein's equation at `G_N`, `δQ/T_U = δA/(4ħG_N)` (`clausius_iff_einstein`), so the record keeps `θ δA/(4ħG_N)`: three quarters of the Bekenstein–Hawking entropy of what crossed, in either branch.

### (e) Saturation from the finite cut

| Result | Statement | Status |
| --- | --- | --- |
| `shannonEntropy_eq_log_card_iff` | A law supported on a nonempty `B` has entropy `ln \|B\|` exactly when it is uniform on `B`. | THEOREM |
| `HorizonRecord.ofStates_saturated_iff` | A finite cut's record (capacity `ln` of its count of states) is saturated exactly when it is uniform over its states. | THEOREM |
| `mergeRecord_support_one` | After the registration the merging record lives on `S₀ × (cells written)`, `\|S₀\| · r` states. | THEOREM |
| `mergeRecord_saturated_one_iff` | Saturated at the start, with capacity `ln \|S₀\| + ln r` after: saturated after the registration exactly when the written cells are equally likely. | THEOREM |
| `mergeRecord_saturated_of_uniform` | Equally weighted histories, uniform classes, a start uniform on `S₀`: saturated before and after. | THEOREM |
| `unequal_classes_unsaturated` | Three equally weighted histories into two cells (classes of sizes `1` and `2`), finite-cut capacities `ln 1` and `ln 2`: saturated before, not after, and not merge-free. | THEOREM (counterexample) |

**Verdict on (2).** For a finite cut whose capacity is its count of distinguishable states, the weakest hypothesis is exactly uniformity of the record over those states at both ends (an iff, so nothing weaker suffices). The merging law supplies it when every class carries the same weight. It does not follow from the registration core alone: unequal classes are a counterexample, and `Saturation.mergingRecord` (`balance_without_saturation`) is another. On the horizon, however, finite cuts on every null pencil force `δA ≡ 0` (`deltaA_eq_zero_of_finite`); with nonzero crossing the capacity is a real number, not `ln` of a count, and there `HorizonSaturated` has no reduction to uniformity: it stays a named hypothesis. Candidate premise for the author, in the report; ONTOLOGY.md is not edited.

### (f) σ and the area exponent

| Result | Statement | Status |
| --- | --- | --- |
| `nine_fourths_of_area` | `N^{9/4} = (N²)^{9/8}`: with the cut `N × N` cells, one job's registrations are `A^{9/8}`. | THEOREM |
| `histories_of_registrations` | With `R` registrations, `R^{4/3}` histories: registrations `= A` gives histories `= A^{4/3}`. | THEOREM |
| `not_area_law_of_exponent`, `not_area_law_of_log` | No exponent `≠ 1` and no logarithm is proportional to `A` on all `A > 0`. | THEOREM |
| `power_law_vanish`, `log_law_vanish` | With the heat law, `bits = b · gained^α` (`α ≠ 1`) or `bits = b ln gained` on every null pencil forces `δA = 0` on every null generator with `δA ≥ 0`. | THEOREM (obstruction) |

| Identification of `n` | Lost bits against registrars held | Area law | On a local horizon |
| --- | --- | --- | --- |
| I1. One job spans the cut, `n² = A` cells; lost bits are the job's registrations | `gained^{9/8}` | contradicted (`9/8`) | forces `δA = 0` (`power_law_vanish`) |
| I2. One job; the registrations are the cut's registrars; lost bits are its `n³` histories | `gained^{4/3}` | contradicted (`4/3`) | forces `δA = 0` |
| I3. One job; information accounting, `3 log₂ n` bits against `n²` or `R(n)` registrars | `b ln gained` | contradicted (log) | forces `δA = 0` (`log_law_vanish`) |
| I4. Many jobs of one fixed `n`, their number proportional to the area | `gained/θ` | compatible, not forced | Einstein with `G_N = θ/(4ħσ ln 2)` (branch S) or at `σ` (branch D) |

**Verdict on (3).** Nothing on the spine fixes `σ`: the counts `n³`, `R(n)`, `θ` are pure numbers and `σ` is per unit area; only `ħσ` enters (`couplingConstant_rescale`). The merging record does not force the area law. It is compatible with it only extensively (I4), where the area law is the statement that both counts add over the cut. Every identification in which one job's `n` is set by the cut's size gives an exponent `9/8`, `4/3` or a logarithm, and on a local Rindler horizon these are not deviations but impossibilities: the heat law makes both counts quadratic along null rays, and any law between them other than proportionality forces `δA = 0`.

### Named hypotheses (D⁵)

`HorizonCut.MergingLaw θ` (with `HorizonRecord.MergesFraction` its record form; a theorem for uniform classes on one pencil), and, as before, `HorizonSaturated` / `SaturatedStart` (the branch choice), `HorizonCut.capacity_start`, `capacity_stop`, `labels_are_lost`, `LostRegistrars.flux_is_lost_heat`, `CrossSection.density`, `area_change`. The witness proves every one of them for its data.

### Witness

| Result | Statement | Status |
| --- | --- | --- |
| `merging_saturated_inhabited` | Every `d ≥ 3`, every `0 < θ ≤ 1`: all named fields proved, `HorizonSaturated`, `MergingLaw θ`, positive bits on every null generator, Einstein's equation with `G_N = θ/(4ħσ ln 2)`, and for `θ < 1` failure at `σ`. | THEOREM |
| `merging_unsaturated_inhabited` | Every `d ≥ 3`, every `0 ≤ θ < 1`: all named fields proved, saturated at the start, `MergingLaw θ`, positive bits, end deficit `(1 − θ) ln 2 · bits > 0`, Einstein's equation at `σ`. | THEOREM |

The pencil record writes the first component of a history `(a, b)` whose components have entropies `θ h` and `(1 − θ) h`, `h = ln 2 σ δA(k)` (`exists_probDist_entropy`). These laws are chosen to meet the hypotheses: a consistency proof on a one-point region, as in D⁗.

### A checkable consequence

Hypotheses: the heat law (`flux_is_lost_heat`, reversible emitters at `T_U`), `labels_are_lost`, and `MergingLaw θ` with `θ = 3/4` (the information accounting at the power law `w = 9/4`).

1. **The horizon keeps three quarters.** On every null pencil the horizon record's Shannon entropy rises by `(3/4) δQ/T_U` and `(1/4) δQ/T_U` is merged (`split_clausius`). With Einstein's equation at `G_N` (`clausius_iff_einstein`), that is `(3/4) δA/(4ħG_N)`. In branch S the horizon's capacity is `(3/4) A/(4ħG_N)`; in branch D it is `A/(4ħG_N)`, and three quarters of each increase is filled by what crosses. Either way the information a horizon holds about what fell in is `3/4` of the Bekenstein–Hawking entropy of it, and at least `(1/4) δQ` leaves the record as heat when its bath is at `T_U` (`heat_ge_flux`).
2. **No running of `G` with one `θ`.** With one stored fraction the field equation keeps its form (ii); the merging law changes `G_N` only through `σ`, which is not measured independently. A direction-dependent `θ` breaks the field equation outright (iii). READING: so the observed field equation bounds the spread of `θ` across null directions at a point; with finite-`n` records (`rankFraction_tendsto`) that is a bound on the spread of `n`.
3. **No area-law exponent other than 1 locally** (f).

COMPARISON (not derived here). Logarithmic corrections to horizon entropy, `S = A/(4G) + c ln A` (with `c` depending on the theory and the ensemble), correct the thermodynamic entropy at subleading order. The merging law leaves the thermodynamic (Clausius) entropy at `A/(4G)` exactly and acts at leading order on a different quantity, the entropy the horizon's record holds. What would distinguish it: any determination of a horizon's fine-grained entropy, as opposed to its Clausius entropy. The semiclassical island computations give a fine-grained entropy of `A/(4G)` plus matter terms at late times; the merging law gives `(3/4)` of the Bekenstein–Hawking entropy of what crossed. These are in conflict at leading order if the horizon record is identified with the state those computations describe; that identification is not made in Lean. READING, not a theorem: a quarter of what falls in is returned as heat at the horizon as it falls, not at evaporation.

### NOT SHOWN (D⁵)

* `MergingLaw θ` with `θ = 3/4` from the emitters: that a horizon pencil's record is the merging record of `MergingRecord`. One pencil's uniform-class record gives it; uniform labels cannot sit on every null pencil (`bits_eq_zero_of_log_nat`).
* Which accounting (one history per lost registration, or one bit) is the physical one. It changes `θ` from `3/4` to `n^{−3/4}`. D⁷ (d): a lost registration is at most one bit; both accountings are consistent with the emitter model; the choice is the record's write map.
* Which branch holds. `HorizonSaturated` reduces to uniformity only for finite cuts, which the null cone excludes.
* A value of `σ`.
* Where the record's bath is, and so whether `(1/4) δQ` is emitted to the outside. Still not placed by the built record (D⁷ (f)).
* A region with more than one point in the witness; a `θ` varying from point to point under conservation and the contracted Bianchi identity.

### Referee objections (D⁵)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **`MergingLaw` is the result in disguise** (referee). The horizon theorems take `θ` as a named input. *My view:* the form of the input is the content: one dimensionless number per pencil, which the merging record fixes on one pencil (`mergeRecord_fraction_uniform`, `fraction_nine_fourths`), and which the null cone forbids from being carried by exact counts (`bits_eq_zero_of_log_nat`).
2. **The rescaling of `G` is unobservable** (referee). Correct, and stated: `σ` is an input. What is not a rescaling is the split `θ : 1 − θ` of the Clausius entropy, which holds in both branches.
3. **Three quarters contradicts microstate counts that reproduce `A/4G`** (referee). Those count states of the horizon (in branch S they would be `3/4`; in branch D they are `A/4G`). The theorem is about the record's entropy, not its count of states; in branch D they differ by exactly the merged part.
4. **The equal-weight prior** (referee). `θ = ln r/ln(rT)` uses equally weighted histories. With unequal weights `θ` changes (`merged_uniformHist` is the general formula for equal weights; `mergeRecord_mergedInfo` holds for any law).
5. **The witness is tuned** (referee). Correct; it is a consistency proof.
## D⁶. Covariant counts and an extended region

Lean: `RegistrationHeat/Weighted.lean`, `RegistrationHeat/WitnessCovariant.lean`, `RegistrationHeat/WitnessExtended.lean`.

D⁗ left two limits on `capstone_inhabited`: the region is one point, and each whole emitter's window grows as `t²` under `k ↦ t k`, while emitters whose lost count scales as `|t|` cannot carry the area law in whole numbers (`covariant_whole_crossings_vanish`). Both are removed here, separately and together.

**Answers.** The capstones' hypotheses are jointly satisfiable (i) with covariant clocks, (ii) on an extended region with non-constant fields, and (iii) with both at once. In (i) the number of crossings per pencil is real. In (ii) and (iii) the region is the lattice `ℤ × ℤ` with difference operators. The Fréchet derivative on `ℝ` cannot serve, because `SpacetimeDiffGeom` takes its operators on all functions (proved below). `R` is the trace-reversed `T`, not the Ricci tensor of a constructed metric.

### (a) The weighted count

`WeightedFamily` gives each emitter `i` a weight `w i ≥ 0`. The pencil's count is `Σ w i ×` (the lost count of `i`). It is a `TickCount`, and the weighted ledger is a `RegistrationHeat`: Clausius and `paid_only_registered` both survive nonnegative weights. `WeightedLostRegistrars` is `LostRegistrars` with weighted families. Its named hypothesis is the same `flux_is_lost_heat`, now with weighted heat.

What a weight counts: `w i` is the number of registrars that emitter `i` stands for, as a density per unit cross-section times the pencil's cross-section (the reading of `ContinuumPencils`). In ℕ the weight is a multiplicity of whole emitters (`expand_count`). There is also a formal equivalent, proved: a weight `w > 0` on one emitter gives the same lost count as one emitter with `ħ / w` in its ledger, which registers `w` times per original thermal tick (`Emitter.scale_lost`, `Emitter.scale_ħ`). Read that way a weight is a registration rate (premise 1). But that emitter no longer ticks at the horizon's `2π / κ`, and its count is not covariant. The covariant witness keeps every emitter at the horizon's `ħ` (`AtHorizonTick`), so its weights are not a change of `ħ`.

| Result | Statement | Status |
| --- | --- | --- |
| `countWSum_elapsed`, `ledgerWSum`, `ledgerWSum_reversible` | A weighted sum (weights `≥ 0`) of counts is a count; of ledgers at one temperature, a ledger; reversible if each is. | THEOREM |
| `Emitter.scale_lost`, `Emitter.scale_ħ` | Weight `w > 0` on an emitter = one emitter with `ħ / w`: lost count `w ×` the original's at every reading. | THEOREM |
| `WeightedFamily.pencilCount_elapsed`, `pencilBits_common` | Weighted bits are `Σ w i ×` each emitter's lost ticks; with one common loss `b`, (total weight) `× b`. | THEOREM |
| `WeightedFamily.lostHeat_ge`, `lostHeat_eq` | Clausius for the weighted pencil; equality with reversible emitters. | THEOREM |
| `ofFamily_count`, `ofFamily_lostHeat`, `expand_count`, `expand_lostHeat` | Weights `1` give the old count and heat; weights `m i ∈ ℕ` give the count and heat of the whole family with `m i` copies of each emitter. | THEOREM |
| `WeightedLostRegistrars.heat_ge`, `heat_law`, `nullEnergy` | `δQ ≥ T_U ln 2 · bits`; `=` with reversible emitters; the flux identification implies the null energy condition. | THEOREM |
| `WeightedLostRegistrars.einstein_of_lost_registrations` | Weighted bits, flux identification, reversible emitters, `σ` bits per unit area (named): `(2π/ħη) T = R + f G`, unique `f`, `d ≥ 3`. | THEOREM |
| `weighted_balance_iff_clausius`, `weighted_balance_iff_einstein` | The weighted balance is Clausius with `η = σ ln 2`; over a connected region, it holds everywhere exactly when Einstein's equation holds with some `Λ`. | THEOREM |
| `WeightedHorizonCut.balance_iff`, `balance_of_saturated_mergeFree` | Saturated at the start: balance ⇔ end deficit = merged information; saturated and merge-free ⇒ balance. | THEOREM |
| `weighted_einstein_iff_deficit_eq_merged`, `weighted_einstein_of_horizonSaturated_mergeFree` | The capstones with weighted matter counts. | THEOREM |
| `LostRegistrars.toWeighted`, `toWeighted_bits`, `heat_law_of_weighted`, `einstein_of_lost_registrations_of_weighted`, `balance_iff_einstein_of_weighted`, `einstein_iff_deficit_eq_merged_of_weighted`, `einstein_of_horizonSaturated_mergeFree_of_weighted` | The whole-emitter statements are the weighted ones at weight `1`. | THEOREM (corollaries) |
| `weight_density_law` | Bits `= W(k) b(k)`, `b > 0`, `b(t k) = \|t\| b(k)`, area law on the null cone ⇒ `W(t k) = \|t\| W(k)`. | THEOREM |
| `weight_eq_of_area` | Under the area law `W(k) = η δA(k) / (ln 2 · b(k))`: the weight is fixed by the geometry. | THEOREM |
| `WeightedLostRegistrars.density_law` | The same for a weighted matter count whose emitters all lose `b(k)` over the pencil: the total weight scales as `\|t\|`. | THEOREM |

**The density law is content.** A covariant per-emitter count forces the number of crossings per pencil to scale as the normalisation of the generator: `W(t k) = |t| W(k)`. This is the |t| of the label running `1/|t|` as fast (`continuumBits_smul_rates`). Whole numbers cannot do it (`covariant_whole_crossings_vanish`), and real weights can.

### (b) The covariant witness

`WitnessPoint H` is the data a horizon geometry must carry: `σ > 0`, `A₀ ≥ 0`, `δA ≥ 0` everywhere and `> 0` on the null cone, and `flux_eq`, `δQ = T_U ln 2 σ δA` on the null cone. `flux_eq` is the null–null component of the field equation, and every instance proves it from its `T` and `R`. On any `WitnessPoint`:

| Part | Construction | Lean |
| --- | --- | --- |
| Emitter | Thermal at `T_U`, `k_B = 1`, the horizon's `ħ`; ticks every `horizonTick = ħ / T_U = 2π / κ`; crosses at its reading `0`. | `horizonEmitter`, `horizonEmitter_ħ` |
| Clock | Reads `\|k₀\|` per unit label on `[0, 1]` for every generator; loses `covTicks k = \|k₀\| / horizonTick`. That `\|k₀\|` is the proper time per unit label of an emitter at rest in the frame is a reading. | `covFamily`, `cov_emitter_elapsed`, `covTicks_smul` |
| Weight | `covWeight k = σ δA(k) horizonTick / \|k₀\|`; bits `σ δA(k)`. | `cov_totalWeight`, `covLost_bits` |
| Record, cross-section | The appending record and the cross-section of D⁗, on `H`. | `pencilRecord`, `crossSection`, `covCut` |

| Result | Statement | Status |
| --- | --- | --- |
| `covTicks_pos`, `covTicks_smul` | The per-emitter loss is positive on the null cone and `covTicks(t k) = \|t\| covTicks(k)`. | THEOREM |
| `covLost_covariantClocks`, `covLost_atHorizonTick` | Every emitter of every pencil loses `covTicks k` and has the horizon's `ħ`. | THEOREM |
| `covWeight_smul` | The total weight scales as `\|t\|` on every null ray (the density law, satisfied). | THEOREM |
| `covBits_smul` | The bits scale as `t²`, as `δA` does. | THEOREM |
| `covLost` (`flux_is_lost_heat`), `covCut` (capacities, lost labels), `covCut_saturated`, `covCut_mergeFree`, `covBalance` | Every named hypothesis of the weighted capstone holds. | THEOREM |
| `region_capstone_whole`, `region_capstone_covariant` | On any region whose points carry `WitnessPoint`s with one `σ`, the whole-emitter and the covariant capstone hypotheses hold, with positive bits and Einstein's equation from the capstone. | THEOREM |
| `WitnessData.point`, `capstone_inhabited_covariant` | The one-point witness is a `WitnessPoint`; in every `d ≥ 3`, the weighted capstone's hypotheses hold with covariant clocks at the horizon's `ħ`, the total weight scaling as `\|t\|`, positive bits, and Einstein's equation. | THEOREM (i) |

### (c) The extended region

A region is `SpacetimeDiffGeom`. Its `div` and `extDeriv` are linear maps on all functions `M → ℝ`, and `connected_const` covers all of them. On `M = ℝ`, Mathlib's `deriv` meets neither demand: it is not additive (`deriv_not_additive`, from the step function and `id − step`), and it is zero everywhere on the step, which is not constant (`deriv_step`, `step_not_const`). So no linear map has `deriv` as its function or as a component (`no_linearMap_eq_deriv`, `no_extDeriv_component_deriv`). The smallest honest instance is therefore a lattice.

**The lattice.** Points `(m, n) ∈ ℤ × ℤ`, with `m` along the frame's timelike direction, `n` along a spatial direction `x^j`, and spacing `h > 0`. `extDeriv f = (Δ₀ f) e⁰ + (Δ₁ f) e^j` and `(div A)_b = −Δ₀ A_{0b} + Δ₁ A_{jb}`, with `Δ₀` the backward and `Δ₁` the forward difference quotient (`LatticeOperators`). `T(m, n) = ρ(n) e₀e₀ + g(n − m) ℓℓ`, with `ℓ = −e⁰ + e^j` null: static dust whose density varies along `x^j`, plus a null pulse along `+x^j`. `R = α (T − tr_G T/(d − 2) G)`, `α = 2π/(ħ σ ln 2)`. The instance `unitLattice` has `ρ(n) = 1 + n²`, `g(u) = 1` at `u = 0` and `0` elsewhere, and spacing and constants `1`.

| Result | Statement | Status |
| --- | --- | --- |
| `LatticeData.metric_compat` | `div (f G) = extDeriv f` for every field. | THEOREM |
| `LatticeData.conservation`, `space_term_ne_zero` | `div T = 0`. The two differences of the pulse cancel and the static density has zero timelike difference; the spatial term alone is nonzero where `g` changes. | THEOREM |
| `bianchi_of_traceReversed` | On any region with linear operators, metric compatibility and `div T = 0`, the trace-reversed `R` satisfies `div R = ½ extDeriv (tr_G R)` (`d ≥ 3`). | THEOREM |
| `trace_R`, `extDeriv_trace_R_ne_zero`, `div_R_ne_zero` | `tr_G R = 2 α ρ(n)/(d − 2)`; where `ρ` varies, both sides of the Bianchi identity are nonzero. | THEOREM |
| `LatticeData.connected` | `extDeriv f = 0` ⇒ `f` constant on `ℤ × ℤ`. | THEOREM |
| `T_ne_time`, `T_ne_space`, `R_ne_space` | `T` changes along both labels; `R` along `x^j`. | THEOREM |
| `LatticeData.point` | Every lattice point carries a `WitnessPoint` (`flux_eq` from `k·R k = α k·T k` on the null cone). | THEOREM |
| `capstone_inhabited_extended` | In every `d ≥ 3`: a horizon field on `ℤ × ℤ` with difference operators, non-constant `T`, `R`, `div R ≠ 0`, `extDeriv (tr R) ≠ 0`, and whole-emitter counts, cross-sections and cuts satisfying every hypothesis of `einstein_of_horizonSaturated_mergeFree`, with positive bits and Einstein's equation. | THEOREM (ii) |
| `capstone_inhabited_extended_covariant` | The same region with covariant weighted counts at the horizon's `ħ`, total weight scaling as `\|t\|`, and every hypothesis of `weighted_einstein_of_horizonSaturated_mergeFree`. | THEOREM (iii) |
| `no_linearMap_eq_deriv`, `no_extDeriv_component_deriv`, `deriv_not_additive`, `deriv_step` | The continuum obstruction above. | THEOREM (obstruction) |

### Named hypotheses (D⁶)

New: `WeightedLostRegistrars.flux_is_lost_heat`, `WeightedLostRegistrars.LostBitsPerArea`, `WeightedBalance`, and `WeightedHorizonCut`'s `capacity_start`, `capacity_stop`, `labels_are_lost`, `HorizonSaturated`, `HorizonMergeFree`. These are the D′–D‴ hypotheses with weighted bits. Every one is proved in the witnesses. `WitnessPoint.flux_eq` is a hypothesis of the construction only, and each instance proves it.

### NOT SHOWN (D⁶)

* That a non-integer weight is a count of registrations by a finite cut. No premise of `docs/ONTOLOGY.md` says what a fractional registrar is. The density reading uses the pencil's cross-section, a spacetime (downstream) area. The rate reading moves the emitter's tick off the horizon's.
* ~~That `R` is the Ricci tensor of a metric.~~ In the lattice witness `R` is the trace-reversed `T`. Done in D⁸ for the metric `e^{2x⁰} η`: `R` is its Ricci tensor and the Bianchi identity is the metric's (`capstone_inhabited_metric`).
* ~~A continuum region.~~ Done in D⁸: `FieldDiffGeom` takes its operators on submodules of admissible fields, and the instances on `ℝᵈ` use Fréchet derivatives of smooth fields.
* Anything derived. The clock rate `|k₀|`, the weights (then forced, `weight_eq_of_area`), the label entropy and `R` are chosen to meet the hypotheses. These are consistency proofs.
* That a record whose capacity is `ln 2 σ × area` is a physical record (as in D⁗).

### Referee objections (D⁶)

1. **A lattice is not spacetime** (referee). Correct. The operators are difference quotients, and the region's identities hold exactly for them. What the lattice shows is that the field-level hypotheses (conservation, Bianchi, metric compatibility, connectedness) can hold with non-constant fields at the same time as the pointwise ones, not trivially as `0 = 0`. The continuum version fails for a reason in the interface itself, which is stated and proved: the operators are taken on all functions.
2. **The weight is tuned** (referee). Correct, and forced: once the per-emitter count is covariant and the area law holds, `W(k)` is determined (`weight_eq_of_area`) and must scale as `|t|` (`weight_density_law`). What is open is what physical matter realises `W` as a count.
3. **`R` is built from `T`** (referee). Correct. Since the capstone is equivalent to Einstein's equation, any witness must have `R` and `T` related by it. The content of (ii) is that this relation, the conservation of a non-constant `T`, and the region's identities are mutually consistent on a region with more than one point.

## D⁷. The horizon record built from the emitters

Lean: `RegistrationHeat/EmitterRecord.lean`.

D‴ to D⁶ take the horizon's record as given: `labels_are_lost`, `MergingLaw θ`, and the branch (S: `HorizonSaturated`; D: `SaturatedStart` only). Here a record is built from the emitters' ticks and each of the three is checked against it.

### (a) The label of a tick

An emitter keeps its own count in a register of finite capacity. A tick is a registration: the register absorbs the label of the mode that ticked by one second-law process, with the label independent of what the register held (`TickStep`, the physical input of one step of `CutRegistrar`).

| Result | Statement | Status |
| --- | --- | --- |
| `TickStep` | Register law before and after, label law, one `ThermodynamicProcess` from (register ⊗ label) to (register after ⊗ carrier at `slot`). | Structure (the per-step input of `CutRegistrar`) |
| `TickStep.heat_ge` | The tick exports at least `k_B T (H(before) + H(label) − H(after))`. | THEOREM |
| `TickStep.FullBefore`, `heat_ge_label_of_full` | With the register full before the tick (entropy `ln \|R\|`): at least `k_B T H(label)`. | Definition, THEOREM |
| `TickStep.Tight`, `heat_eq_label_of_tight` | A tight tick whose register keeps its entropy exports exactly `k_B T H(label)`. | Definition, THEOREM |
| `tick_heat_eq` | A reversible ledger exports exactly `k_B T ln 2` over a stretch in which its count advances by one. | THEOREM |
| `Emitter.tick_label_le` | Reversible emitter, one tick of its count, a full register, and the tick's process carrying the ledger's heat for that tick: the label carries at most `ln 2`. | THEOREM |
| `Emitter.tick_label_eq` | The same with the tick tight and the register keeping its entropy: exactly `ln 2`. | THEOREM |
| `bool_entropy_eq_log_two_iff` | A two-way label carries `ln 2` exactly when it is fair. | THEOREM |
| `Emitter.card_le_two_of_uniform`, `triple_label_not_one_tick` | A uniform label on more than two classes is not the label of one tick; for `n ≥ 2`, the label of a triple-coupled mode (one of `n³` equally weighted triples, `3 ln n` nats) is not one tick. | THEOREM |

**One bit per lost registration.** The upper bound comes out of the model: a reversible emitter pays `k_B T ln 2` per tick, and a full register cannot absorb more than that pays for. Equality needs two further facts, both named in `Emitter.tick_label_eq`: the tick is tight (no entropy produced beyond the label's), and the register stays full. Two inputs are identifications, not consequences: that the tick's `ThermodynamicProcess` is the ledger's tick (`hheat`: its heat is the ledger's heat over that tick), and that the register is full before it (`FullBefore`).

### (b) The cell record

The record holds `μ₀` before the pencil and has one cell per arriving label, blank (`c₀`) at the start. At step `k < J` it writes `g k (label)` into cell `k` (`cellAbsorb`). The labels are independent, law `lab`, and independent of what the record holds (`cellLaw`: the joint law at step `k` is the record's law times `lab`). Every step is a tight second-law process (`cellHistory`). With a capacity bounding its entropy it is a `HorizonRecord` (`cellRecord`).

| Result | Statement | Status |
| --- | --- | --- |
| `cellLaw_blank` | Before step `k`, cells `j ≥ k` are blank almost surely. | THEOREM |
| `cellLaw_entropy_succ`, `cellLaw_entropy` | Each writing step adds `H(g_k₊ lab)`; after `k` steps the record holds `H(μ₀) + Σ_{j < min(k, J)} H(g_j₊ lab)`. | THEOREM |
| `cell_condInfo` | Over `[p, q)` the record absorbs `(q − p) H(lab)`. | THEOREM |
| `cell_mergedInfo` | Over the `J` writing steps it merges `Σ_j (H(lab) − H(g_j₊ lab))`. | THEOREM |
| `cell_mergesFraction_iff` | It merges the fraction `1 − θ` exactly when `Σ_j H(g_j₊ lab) = θ J H(lab)`. | THEOREM |
| `tickBlock_entropy`, `tickBlock_prob` | A label `uniformHist (Fin B → Bool)` is `B` independent fair ticks, `2^{−B}` per block, and carries `B ln 2`. | THEOREM |

### (c) `labels_are_lost` on one pencil

| Result | Statement | Status |
| --- | --- | --- |
| `tick_labels_are_lost_iff` | A cell record whose `J` labels are blocks of `B` fair ticks absorbs `ln 2 ×` the pencil's lost bits exactly when the pencil loses `J B` ticks. | THEOREM |
| `floor_tick_labels` | For a real lost count `bits ≥ 0`, the record of its `⌊bits⌋` whole fair ticks absorbs `I` with `I ≤ ln 2 · bits < I + ln 2`. | THEOREM |
| `tick_records_vanish` | With reversible emitters and the flux identification, a `HorizonCut` whose every null pencil absorbs a whole number of bits (`N ln 2`) has no null pencil that loses a bit. | THEOREM (obstruction) |

**Verdict on (1).** `labels_are_lost` is a THEOREM for one pencil of the built record, with one extra identification, exact: the pencil's lost count `L.bits k` is the number of whole ticks the record receives (`J B`). The lost count of `LostRegistrars` is the real `(own reading − crossing reading)/τ₀`; it is a whole number only when each window is a whole number of thermal ticks. On every null pencil at once, with the heat law, this cannot hold with nonzero bits (`tick_records_vanish`, the record-side twin of `integer_crossings_vanish`): `bits (t k) = t² bits k` is not a whole number for every `t`. The nearest true statement for a real count is `floor_tick_labels`: the record is short by less than one bit per pencil. On the whole cone `labels_are_lost` stays a NAMED HYPOTHESIS. The witnesses meet it with chosen laws whose entropy is `ln 2 ×` a real number; records of whole ticks cannot.

### (d) The stored fraction: which accounting

Both records below absorb the same thing, `ln 2` per fair tick, and both are `cellRecord`s. They differ only in the write map `g`.

| Result | Statement | Status |
| --- | --- | --- |
| `countWrite`, `countLaw_entropy` | Count accounting: `a + b` ticks, one per history; the cells of the first `a` are written, the rest left blank (their tick is merged). The record holds `H(μ₀) + min(k, a) ln 2` after `k` ticks. | Definition, THEOREM |
| `countRecord_fraction` | It merges the fraction `b/(a + b)`: `θ = a/(a + b)`, whatever its capacity. With `a = R(n)`, `a + b = n³`: `θ = R(n)/n³`. | THEOREM |
| `infoRecord_fraction` | Information accounting: each step absorbs one equally weighted history (for instance a block of ticks `Fin B → Bool`) and writes its class `f`: `θ = H(f₊ U)/H(U)`. | THEOREM |
| `infoRecord_fraction_uniform` | Uniform classes, `r` written, `T` histories each: `θ = ln r / ln (r T)` (`storedFraction`); `3/4` at the power law `w = 9/4` (`fraction_nine_fourths`), `ln R(n)/ln n³ → 3/4` with `R(n)` cells (`rankFraction_tendsto`). | THEOREM |

**Verdict on (2).** `MergingLaw θ` is a THEOREM for the built record on one pencil, with `θ` determined exactly by the record's write map: `θ = Σ_j H(g_j₊ lab) / (J H(lab))` (`cell_mergesFraction_iff`). The emitter model fixes the unit and the arrival: a tick carries at most one bit (a), and a history name with `n³ ≥ 8` equally weighted values is never one tick (`triple_label_not_one_tick`). Both accountings are consistent with that: in the count accounting a history is one tick and its content one bit; in the information accounting a history is named by `3 log₂ n` ticks (exactly, when `n` is a power of two). So the emitter model does not decide between `θ = R(n)/n³` and `θ = ln R(n)/ln n³`. The choice is the write map: R(n) one-bit cells, one per term, each keeping one history's tick (`countWrite`), or one cell of `R(n)` values written with the term of the arriving history (`infoRecord`). NAMED CHOICE: `RecordWriteMap` (the write map `g` of the horizon's cell record). D⁵'s question "is one lost registration one history or one bit of one" is answered in part: it is at most one bit; whether a history is one registration or several is the choice above.

### (e) The cross-section's capacity: branch S or D

| Result | Statement | Status |
| --- | --- | --- |
| `capPerTick`, `countRecordTick`, `countRecordTick_branchD` | One bit of capacity per arriving tick (a cell for every tick, written or blank): saturated at the start, capacity grows by exactly what is absorbed, `(a + b) ln 2`, the end deficit is `b ln 2`, and that is what was merged. Branch D's identity on one pencil. | Definition, THEOREM |
| `capPerCell`, `countRecordCell`, `countRecordCell_branchS` | One bit of capacity per written cell: saturated at every step; capacity grows by `a ln 2`, the fraction `a/(a + b)` of what is absorbed. Branch S on one pencil. | Definition, THEOREM |
| `HorizonCut.deficitStop_eq` | Merging law, saturated at the start: the end deficit is `ln 2 (gained − θ bits)`. | THEOREM |
| `HorizonCut.theta_bits_le_gained` | Hence `θ bits ≤ gained`. | THEOREM |
| `HorizonCut.balance_iff_one_tick` | If the cross-section gains `W > 0` registrars and the pencil loses `W ℓ` bits (`ℓ` lost ticks per gained registrar), the balance holds exactly when `ℓ = 1`. | THEOREM |
| `HorizonCut.saturated_iff_theta_ell`, `theta_le_inv_ell` | With the merging law and saturation at the start: saturated at the end exactly when `θ ℓ = 1`, and always `θ ℓ ≤ 1`. | THEOREM |
| `GainsCrossers` | The registrars the cross-section gains are the crossing emitters (weights `W`), each losing `b k` ticks: `gained = W`, `bits = W b`. The lattice-cut reading of `cutFamily` and `cut_bits` (one emitter per crossing link, `ℓ = Δ/τ₀`). | NAMED HYPOTHESIS |
| `gainsCrossers_not_covariant` | With the heat law and `GainsCrossers`, per-emitter losses that scale as `\|t\|` (the covariant clocks of D⁶) force zero bits on every null pencil. | THEOREM (obstruction) |

**Verdict on (3).** The model does not decide. Both branches are inhabited by the built record on one pencil, with the same arriving ticks and the same write map; they differ in whether the cross-section's capacity counts a registrar for every arriving tick (D: `countRecordTick_branchD`) or for every written cell (S: `countRecordCell_branchS`). On the whole null cone neither can be inhabited by tick records (`tick_records_vanish`). The fact that would decide is the number `ℓ` of lost ticks per registrar the cross-section gains: the balance at `σ`, and so Einstein's equation with `G_N = 1/(4ħσ ln 2)`, holds exactly when `ℓ = 1` (`balance_iff_one_tick`); saturation at the end holds exactly when `θ ℓ = 1`, and then the cross-section gains `θ · bits` (`gained_of_saturated`); with that on every null pencil and one `θ`, `einstein_of_saturated_merging` gives `G_N = θ/(4ħσ ln 2)`. In the lattice cut, `ℓ = Δ/τ₀`: the window of own proper time after crossing, in thermal ticks. With `θ < 1` the two are exclusive for nonzero bits, and `θ ℓ ≤ 1` always (`theta_le_inv_ell`). Under `GainsCrossers` the per-emitter loss must be invariant under `k ↦ t k`, not covariant (`gainsCrossers_not_covariant`), so the covariant witness of D⁶ is not a `GainsCrossers` model.

### (f) The bath

| Result | Statement | Status |
| --- | --- | --- |
| `pencil_heat_ge_flux` | A record on a null pencil that absorbs `ln 2 · bits` and merges the fraction `1 − θ`, with its bath at `k_B T = T_U`, reversible emitters and the flux identification: heat `≥ (1 − θ) δQ`. | THEOREM |
| `RecordBathAtUnruh` (the hypothesis `bath.kT = H.TU` of `pencil_heat_ge_flux`) | The horizon record's bath is at the Unruh temperature. | NAMED HYPOTHESIS |

**Verdict on (4).** The model does not place the record's bath. The cell record's steps are tight second-law processes into a bath that is a parameter; the emitters' ledgers are at `T_U` (`LostRegistrars.T_eq`), but nothing ties the record's cells to them, and nothing in the library locates a bath inside or outside the horizon. The consequence, as a theorem under the named bath: at least `(1 − θ) δQ` is exported by the record on each null pencil; with the count accounting at `n`, `(1 − R(n)/n³) δQ`; with the information accounting and uniform classes, `(1 − ln R(n)/ln n³) δQ`, a coefficient that tends to `1/4` (`rankFraction_tendsto`). Both are instances of `pencil_heat_ge_flux`. Whether that heat is part of `δQ` or in addition to it is not modelled: the emitters' lost heat and the record's merge heat are two ledgers, and no energy balance joins them.

### Summary: which hypotheses are now theorems of a built model

| Hypothesis | After D⁷ |
| --- | --- |
| At most one bit per lost tick | THEOREM (`Emitter.tick_label_le`), from the reversible ledger, a full register and the tick's process carrying the ledger's heat (two identifications, named above). |
| Exactly one bit per lost tick | THEOREM given a tight tick and a register that stays full (`Emitter.tick_label_eq`); these are NAMED. |
| `labels_are_lost` | THEOREM on one pencil of the cell record of fair ticks, iff the lost count is the whole number of ticks received (`tick_labels_are_lost_iff`). On every null pencil: impossible with whole ticks (`tick_records_vanish`); remains a NAMED HYPOTHESIS. |
| `MergingLaw θ` | THEOREM for the cell record on one pencil, `θ = Σ H(g_j₊ lab)/(J H(lab))`; `a/(a + b)` (count), `ln r/ln (r T)` (information). The write map is a NAMED CHOICE; the emitter model admits both. On every null pencil: remains NAMED. |
| Branch S or D | NOT DECIDED. Both inhabited on one pencil by the built record. Decided by `ℓ`, lost ticks per gained registrar: `ℓ = 1` gives the balance at `σ`; `θ ℓ = 1` gives S. `GainsCrossers` NAMED. |
| Bath at `T_U` | NAMED (`RecordBathAtUnruh`); its consequence `heat ≥ (1 − θ) δQ` is a THEOREM. |

### NOT SHOWN (D⁷)

* The cell record as a `CutRegistrar` of a `ForwardWhole` that presents the ticks. Its steps are tight second-law processes from the actual joint law to the updated memory, which is the content of `CutRegistrar` and `QuantumCutRecord`, but no whole is built whose cut observes the ticks.
* That the ticks of different emitters, or successive ticks of one, are independent. The cell record takes them independent; correlated ticks absorb less (`CorrRecordHistory.condInfo_le_labelInfo`), and `labels_are_lost` would then fail as a strict inequality.
* A `HorizonCut` on every null pencil built from emitter ticks with nonzero bits. Excluded for whole ticks (`tick_records_vanish`); with labels of real entropy it is the witnesses' chosen construction, not a derivation.
* Which write map the horizon realises (count or information accounting), and so the value of `θ`.
* `ℓ`, the lost ticks per registrar gained, from a model of the pencil's window; `GainsCrossers` from a model in which the cross-section grows.
* Where the record's bath is, and an energy balance joining the emitters' lost heat and the record's merge heat.

### Referee objections (D⁷)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **The one-bit bound assumes the register is full** (referee). Correct, and named (`FullBefore`). An emitter whose register has room can take a label larger than one bit at `k_B T ln 2` and pay later; the bound over a long history is then `heat_ge_sub_capacity`. *My view:* a registrar that keeps registering is full after finitely many ticks, which is the regime of an emitter that has been ticking before it crosses.
2. **Independent fair ticks are chosen** (referee). The independence is chosen (NOT SHOWN above). Fairness is not separately chosen: on a two-way label, one bit is fairness (`bool_entropy_eq_log_two_iff`), and one bit is what a tight tick of a reversible emitter delivers.
3. **The lost count is real, the record counts whole ticks** (referee). Correct: `tick_labels_are_lost_iff` needs the whole number, `floor_tick_labels` bounds the gap by one bit per pencil, and `tick_records_vanish` shows the whole cone cannot be covered by whole ticks. This is the same obstruction as `integer_crossings_vanish` and `deltaA_eq_zero_of_finite`, now on the label side.
4. **θ is put in by the write map** (referee). *My view:* yes, and that is the result: given the arrivals, `θ` is a function of the record's write map and nothing else (`cell_mergesFraction_iff`), so the question "what is θ" is exactly "what does the horizon's record write", which the emitter model does not answer.
5. **`GainsCrossers` is a reading of a static lattice** (referee). Correct: `cut_bits` has a fixed cross-section; that the cross-section gains its crossers is the reading of it as a growing one. It is named, and it is contradicted by covariant clocks (`gainsCrossers_not_covariant`).
## D⁸. A continuum region, and a curvature computed from a metric

Lean: `Geometry/FieldRegion.lean`, `Geometry/SmoothRegion.lean`, `Geometry/ConformalFRW.lean`, `RegistrationHeat/FieldCapstone.lean`, `RegistrationHeat/WitnessContinuum.lean`, `RegistrationHeat/WitnessMetric.lean`.

D⁶ left two things standing: the region was a lattice, because `SpacetimeDiffGeom` takes `div` and `extDeriv` on all functions and no derivative is defined there (`no_linearMap_eq_deriv`); and `R` was the trace-reversed `T`, chosen, not computed from a metric.

**Answers.** (1) The lattice is removed. The field-level step and every capstone are proved over a region whose operators act on a submodule of admissible fields, and the instances are smooth fields on `ℝᵈ` (or any open preconnected `U ⊆ ℝᵈ`) with Fréchet derivatives; the integration step (`extDeriv f = 0` ⇒ `f` constant, hence `Λ`) is the mean-value theorem on a connected open set. (2) "Curvature chosen, not computed from a metric" is removed fully, not to linear order, for one witness: `R` is the Ricci tensor of the metric `g = e^{2x⁰} η` on `ℝᵈ`, computed from the repository's `Geometry.ricci`; its contracted Bianchi identity is the metric's (`Geometry.contracted_bianchi_chart`); the field equation holds exactly at every point with `Λ = 0`; conservation of the matter is derived from it. What is still chosen there: the metric, and so the matter, which is the perfect fluid that solves the equation for it. The flat continuum witness keeps the trace-reversed `R`.

### (a) The field-level step on admissible fields

`FieldDiffGeom M d` has submodules `scalars ⊆ (M → ℝ)` and `tensors ⊆ (M → Matrix)`, with `T, R ∈ tensors`, traces of admissible tensors admissible, `f G` admissible for admissible `f`, and `div`, `extDeriv` linear on them. Conservation, the contracted Bianchi identity, metric compatibility and connectedness are asked only for admissible fields. What makes the step go through is that the scalar the null-cone algebra produces is admissible: if `α T = R + f G` pointwise, then `f = tr_G(α T − R)/d` (`scalar_mem_of_eq`).

| Result | Statement | Status |
| --- | --- | --- |
| `FieldDiffGeom.scalar_mem_of_eq` | `α T = R + f G` pointwise, `d ≠ 0` ⇒ `f ∈ scalars`. | THEOREM |
| `bianchi_determines_scalar`, `einstein_of_proportional_and_bianchi` | Jacobson's field step on admissible fields. | THEOREM |
| `field_jacobson_einstein_equation`, `field_clausius_iff_einstein` | Clausius at every local horizon ⇔ Einstein's equation with some `Λ`, over a `FieldHorizonField`. | THEOREM |
| `SpacetimeDiffGeom.toField`, `SpacetimeHorizonField.toField`, `clausius_iff_einstein_of_field` | The all-functions structures are the instances with both submodules `⊤`; `Jacobson.clausius_iff_einstein` is a corollary of the field version. | THEOREM (corollary) |
| `field_bianchi_of_traceReversed` | A conserved admissible `T` with metric compatibility gives the trace-reversed `R` the contracted Bianchi identity (`d ≥ 3`). | THEOREM |
| `field_conservation_of_einstein` | The converse direction: the Bianchi identity for `R`, `α T = R − ½ (tr_G R) G`, `α ≠ 0` ⇒ `div T = 0`. | THEOREM |
| `field_balance_iff_einstein`, `field_einstein_iff_deficit_eq_merged`, `field_einstein_of_horizonSaturated_mergeFree` and the three `field_weighted_*` | The D″–D⁶ capstones over a `FieldHorizonField`. | THEOREM |
| `balance_iff_einstein_of_field`, `einstein_of_horizonSaturated_mergeFree_of_field`, `weighted_einstein_of_horizonSaturated_mergeFree_of_field` | The all-functions capstones as corollaries at `toField`. | THEOREM (corollary) |
| `field_region_capstone_whole`, `field_region_capstone_covariant` | On any region of admissible fields whose points carry `WitnessPoint`s with one `σ`, every hypothesis of the capstones holds, with positive bits and Einstein's equation. | THEOREM |

### (b) Smooth fields with real derivatives

`SmoothRegion`: on an open set `U ⊆ ℝᵈ` in the frame's coordinates (`G = diag(−1, 1, …, 1)`), `scalars U` are the fields whose extension by `0` is `C^∞` on `U`, `tensors U` the matrix fields with such entries, `∂_b f(x) = fderiv ℝ f x (e_b)`, `extDeriv f = (∂_b f)_b`, `(div A)_b = Σ_a G^{aa} ∂_a A_{ab}`.

| Result | Statement | Status |
| --- | --- | --- |
| `SmoothRegion.metric_compat` | `div (f G) = extDeriv f` for every smooth `f`. | THEOREM |
| `SmoothRegion.connected` | On open preconnected `U`, smooth `f` with `extDeriv f = 0` is constant (Mathlib `IsOpen.exists_is_const_of_fderiv_eq_zero`). | THEOREM |
| `SmoothRegion.fieldGeom` | Smooth conserved `T` and smooth `R` with the Bianchi identity give a `FieldDiffGeom ↥U d`. | CONSTRUCTION |

### (c) The flat continuum witness

`ContinuumData`: `T(x) = ρ(x^j) e₀e₀ + g(x^j − x⁰) ℓℓ`, `ℓ = −e⁰ + e^j` null, on `ℝᵈ`: dust whose density varies smoothly along `x^j` plus a null pulse of smooth profile `g ≥ 0` along `+x^j`. `R = α (T − tr_G T/(d − 2) G)`, `α = 2π/(ħ σ ln 2)`. The instance `unitContinuum` has `ρ(s) = 1 + s²`, `g(s) = s²`, constants `1`.

| Result | Statement | Status |
| --- | --- | --- |
| `partial_entry` | `∂_c T_{ab} = [e₀e₀]_{ab} ρ′ δ_{cj} + ℓ_a ℓ_b g′ (δ_{cj} − δ_{c0})`. | THEOREM |
| `conservation`, `space_term` | `div T = 0`; the `∂_j` term of `(div T)_j` alone is `g′(x^j − x⁰)`, so conservation is a cancellation of nonzero terms. | THEOREM |
| `bianchi`, `trace_R`, `extDeriv_trace_R_ne_zero`, `div_R_ne_zero` | The Bianchi identity from conservation; `tr_G R = 2αρ/(d − 2)`; both sides nonzero. | THEOREM |
| `T_ne_space`, `T_ne_time`, `R_ne_space` | `T` changes along `x^j` and `x⁰`; `R` along `x^j`. | THEOREM |
| `capstone_inhabited_continuum`, `capstone_inhabited_continuum_covariant` | In every `d ≥ 3`, on `ℝᵈ` with real derivatives, non-constant smooth `T`, `R`, `div R ≠ 0`, `extDeriv (tr R) ≠ 0`: every hypothesis of `field_einstein_of_horizonSaturated_mergeFree` (resp. the weighted form with covariant clocks), positive bits, Einstein's equation. | THEOREM |

### (d) The metric witness: `g = e^{2x⁰} η`

`x⁰` is a chart label. COMPARISON (textbook FRW): the metric is the spatially flat Friedmann–Robertson–Walker metric with scale factor `a = e^{x⁰}`, `x⁰` read as conformal time; on the comoving observers' clocks `t = e^{x⁰}` and `a ∝ t`.

The order: the metric is given; the Christoffel symbols, Riemann, Ricci and scalar curvature are computed from it; the Bianchi identity is the metric's; the matter is the fluid that solves the field equation for that curvature; its conservation is derived. In the orthonormal frame `ê_a = e^{−x⁰} ∂_a`, `R̂ = e^{−2x⁰} R` and the operators are the frame components of the Levi-Civita divergence and of `df`. The field equation holds exactly at every point; no expansion about a point is used.

| Result | Statement | Status |
| --- | --- | --- |
| `gamma_eq` | `Γ^a_{bc} = δ_{b0} δ_{ac} + δ_{c0} δ_{ab} + δ_{a0} η_{bc}` (constants). | THEOREM |
| `ricci_eq`, `scalar_eq` | `R_{bt} = (d − 2)(η_{bt} + δ_{b0} δ_{t0})`; scalar curvature `(d − 1)(d − 2) e^{−2x⁰}`. | THEOREM |
| `frame_orthonormal`, `lift_Rhat`, `trace_Rhat` | `g(ê_a, ê_b) = η_{ab}`; `R̂` lifts to `Geometry.ricci`; `tr_η R̂` is the scalar curvature. | THEOREM |
| `ConformalFRW.bianchi` | `div R̂ = ½ extDeriv (tr R̂)`, from `Geometry.contracted_bianchi_chart` for the metric's own Ricci tensor. | THEOREM |
| `ConformalFRW.metric_compat`, `ConformalFRW.connected` | From `Geometry.div_scalar_metric`; mean-value theorem on `ℝᵈ`. | THEOREM |
| `fluidT`, `einstein_eq` | Perfect fluid at rest in the frame, `ρ = (d − 1)(d − 2) e^{−2x⁰}/(2α)`, `p = −(d − 2)(d − 3) e^{−2x⁰}/(2α)`; `α T̂ = R̂ − ½ (tr R̂) η` exactly, `Λ = 0`. COMPARISON: the Friedmann equations; `w = −1/3` in `d = 4`. | THEOREM |
| `ConformalFRW.conservation` | `div T̂ = 0`, derived from `einstein_eq` and `bianchi` (`field_conservation_of_einstein`). | THEOREM |
| `quad_Rhat`, `quad_Rhat_pos`, `quad_Rhat_null` | `k·R̂ k = (d − 2) e^{−2x⁰}(k·η k + k₀²)`, `> 0` on the null cone for `d ≥ 3`; there `k·R̂ k = α k·T̂ k`. The null energy condition holds strictly. | THEOREM |
| `Rhat_ne_time`, `fluidT_ne_time`, `div_Rhat_ne_zero`, `extDeriv_trace_ne_zero` | `R̂`, `T̂` change along `x⁰`; both sides of the Bianchi identity are nowhere `0 = 0`. | THEOREM |
| `MetricData.region`, `MetricData.point` | The `FieldHorizonField` over the metric region, with `δA(k) = c k·R̂ k` at each point; every point carries a `WitnessPoint` (`δA ≥ 0` and `> 0` on null `k` from the computed Ricci tensor). | CONSTRUCTION, THEOREM |
| `capstone_inhabited_metric` | In every `d ≥ 3`: a region on `ℝᵈ` whose `R` is at every point the Ricci tensor of `e^{2x⁰} η` in the frame, with trace its scalar curvature; non-constant `T`, `R`; `div R ≠ 0`, `extDeriv (tr R) ≠ 0`; whole-emitter counts, cross-sections with one `σ > 0` and horizon cuts satisfying every hypothesis of `field_einstein_of_horizonSaturated_mergeFree`; positive bits on every null generator; Einstein's equation with coupling `2π/(ħσ ln 2)`. | THEOREM |
| `capstone_inhabited_metric_covariant` | The same metric region with covariant weighted counts (total weight scaling as `\|t\|`) and every hypothesis of `field_weighted_einstein_of_horizonSaturated_mergeFree`. | THEOREM |

### Named hypotheses (D⁸)

None new. `FieldDiffGeom` and `FieldHorizonField` are interfaces: in the three instances every field is proved (`SpacetimeDiffGeom.toField`, `SmoothRegion.fieldGeom` with `ContinuumData`, `ConformalFRW.geom`). `WitnessPoint.flux_eq` is a hypothesis of the construction and each instance proves it. The capstones' D″–D⁶ hypotheses are unchanged and are proved in all three witnesses.

### NOT SHOWN (D⁸)

* ~~That `δA(k) = c k·R̂ k` comes from the metric's null congruences.~~ Done in D¹⁰: equilibrium congruences of `e^{2x⁰} η` through every point and every null `k`, `δA = −c dθ/dλ` along them, and `raychaudhuri_area` a theorem (`capstone_inhabited_metric_congruence`).
* That the matter comes from anything upstream of the field equation. `ρ` and `p` are read off from the computed curvature.
* A metric witness for a general metric. The frame region is built for this conformally flat metric, whose orthonormal frame is explicit; a `FieldDiffGeom` from an arbitrary `Geometry.Metric` with its own frame is not built.
* That `R` is a Ricci tensor in the flat continuum witness: there it is still the trace-reversed `T`.
* Anything derived in the pointwise data: the window `τ₀ σ δA(k)`, the label entropy `ln 2 σ δA(k)`, `σ` and `A₀` are chosen to meet the hypotheses, as in D⁗. That a record whose capacity is `ln 2 σ × area` is a physical record.

### Referee objections (D⁸)

1. **The metric is chosen and the matter read off from it** (referee). Correct. The capstone is equivalent to Einstein's equation, so any witness has `T` and `R` related by it. What changed from D⁶ is which side is computed: here `R` and its Bianchi identity come from a metric, and the conservation of `T` is a consequence, not an input.
2. **A `w = −1/3` fluid is not ordinary matter** (referee). In every `d ≥ 3`, `ρ > 0` and `ρ + p = (d − 2)/α > 0`, so the null energy condition holds strictly (`quad_Rhat_pos`, `quad_Rhat_null`). The witness uses `k·R̂ k ≥ 0` for every `k` (`quad_Rhat_nonneg`, from `k·R̂ k = (d − 2) e^{−2x⁰} Σ_{i≥1} k_i²`) and `> 0` on the null cone; nothing else about the matter. In `d = 4`, `ρ + 3p = 0`: the strong energy condition is marginal. The witness is a consistency proof, not a model of a matter content.
3. **Frame components are not covariant** (referee). The operators are the frame components of the Levi-Civita divergence and of `df` in an orthonormal frame (`frame_orthonormal`), so `G = η` in the interface is the metric in that frame. `lift_Rhat` and `trace_Rhat` state the link to the coordinate tensors.
4. **One metric** (referee). Correct: one exact solution, every `d ≥ 3`. It shows that the capstones' hypotheses hold together with a computed curvature on a continuum with real derivatives; it derives neither the metric nor the matter.

## D⁹. Does "the universe pays for no clock" select the horizon's record?

Lean: `RegistrationHeat/LeastCost.lean`.

D⁷ left three choices open: the write map (so `θ`), `ℓ` (lost ticks per registrar the cross-section gains), and the branch S or D. Premise 13 (ONTOLOGY.md) says: a clock is registration, registration has a thermodynamic cost, "the universe would not pay it unless it had to", and "only what is registered is paid for". It names the cost (registration) and the rule (nothing paid that need not be). It does not name the unit in which registrations are counted, or whether ordering the writes of a record that never ticks is a cost. So it is formalised twice.

* **Form H** (least forced heat): among the records of the family, the one realised is forced to export no more heat than any other, on every null pencil. `LeastForcedHeat S m`.
* **Form R** (least registrations, the clock counted): per readout of a history, the readout cut's own registrations plus one clock slot if its own count never advances (`readoutCost`); on a record, its own merged bits plus `c` clock registrations per step at which it does not tick (`recordCost`).

"Fewest cells" is not what the premise says: a cell is a registration only in the write-and-reset model (`MergingRecord.writeHeat_ge`). It is the existing reading "the whole is the cheapest one" (`R(n)` terms, §A4) and is not formalised here as a selection.

### (a) The family and its forced heat

`Member L`: a cross-section `C`, a `HorizonCut L C`, a stored fraction `θ` with `MergingLaw θ`, saturated at the start of every null pencil. `θ`, the write map behind it, `C` (so `ℓ` and the branch) and each pencil's bath are free. `forcedHeat θ k = k_B T (1 − θ k) ln 2 · bits k`.

| Result | Statement | Status |
| --- | --- | --- |
| `heat_ge_forcedHeat`, `forcedHeat_eq_merged`, `forcedHeat_nonneg` | The record exports at least its forced heat, which is `k_B T ×` the information merged, never negative. | THEOREM |
| `saturationFloor_le_forcedHeat` | Saturated at the start, the floor `k_B T ln 2 (bits − σ δA)` of `HorizonCut.heat_ge` is at most the forced heat: the merge floor is the larger. | THEOREM |
| `cell_heat_eq`, `heat_eq_forcedHeat_of_tight` | The cell record of D⁷ is tight: its heat is exactly `k_B T · mergedInfo` over every stretch. A tight record pays exactly its forced heat. | THEOREM |
| `forcedHeat_eq_perBit`, `forcedHeat_eq_flux` | Per crossing bit: `k_B T ln 2 (1 − θ)`. At `k_B T = T_U` with reversible emitters: `(1 − θ) δQ`. | THEOREM |
| `forcedHeat_congr` | Two cuts on the same matter count over any two cross-sections, same bath and same `θ` on a pencil: same forced heat. `ℓ`, `σ` and the branch do not enter it. | THEOREM |
| `forcedHeat_eq_zero_iff`, `forcedHeat_lt_iff` | On a pencil that loses bits: zero exactly when `θ = 1`; strictly falling in `θ` at one bath. | THEOREM |

The forced heat of each inhabited case, per crossing bit, in units of `k_B T ln 2`: the merge-free record (`θ = 1`, D⁗ witness) `0`; the information-accounting record at the power law (`θ = 3/4`) `1/4`; with `R(n)` cells and uniform classes `1 − ln R(n)/ln n³ → 1/4`; the count-accounting record `1 − R(n)/n³`. The same in branch S and D, and for every `ℓ`.

### (b) Form H as a selection

| Result | Statement | Status |
| --- | --- | --- |
| `LeastForcedHeat` | `m ∈ S` and no member of `S` has a lower forced heat on any null pencil. | Definition (the principle) |
| `least_of_one`, `Member.ofMergeFree`, `witness_least` | A member with `θ = 1` is selected in every family containing it; the D⁗ witness is such a member. | THEOREM |
| `least_mergeFree` | If `S` contains a member with `θ = 1`, every selected member merges nothing on every null pencil (`HorizonMergeFree`), and `θ k = 1` wherever bits cross. | THEOREM |
| `not_least_of_merging` | In such a family, a member with `θ k ≠ 1` on a pencil that loses bits is not selected: the records with `θ = 3/4`, `ln R(n)/ln n³`, `R(n)/n³` are excluded wherever bits cross. | THEOREM |
| `least_ell_le_one` | A selected member, cross-section gaining `W > 0` while `W ℓ` bits are lost: `ℓ ≤ 1`. | THEOREM |
| `least_saturatedStop_iff_balance` | For a selected member, saturated at the end ⇔ the balance, on every null pencil: branches S and D are one condition. | THEOREM |
| `slackRecord_facts` | On one pencil: the count record of `a ≥ 1` ticks, all written, with capacity slack `e ≥ 0`, is saturated at the start, absorbs `a ln 2`, merges nothing, exports zero heat, gains `a ln 2 + e` of capacity, and is saturated at the end iff `e = 0`. So `ℓ = 1` (`e = 0`) and `ℓ < 1` (`e > 0`) are both minimisers, at zero heat. | THEOREM |
| `least_balance_rescaled` | A member whose bits are `ℓ ×` the gain on every null pencil, one `ℓ > 0`, balances at the density `ℓ σ`. No selection used. | THEOREM |
| `einstein_iff_saturatedStop_of_least` | `d ≥ 3`, `SpacetimeHorizonField`, reversible `LostRegistrars` (named flux identification), at every point a family containing a member with `θ = 1` and a selected member of density `σ`: Einstein's equation with coupling `2π/(ħ σ ln 2)` ⇔ every selected record is saturated at the end of every null pencil. | THEOREM |

**Verdict, form H.** It selects (iii), the merge-free record, and nothing else among `θ`: wherever bits cross, `θ = 1`. With it the branches coincide (S ≡ D), the `R(n)` record and every `θ < 1` record are excluded, and the bath is not selected (at `θ = 1` the forced heat is zero at every bath). It does not select (i): `ℓ` is left anywhere in `(0, 1]`, with the same zero heat (`slackRecord_facts`), and the coupling is then `2π/(ħ σ ℓ ln 2)` (`least_balance_rescaled`, with `balance_iff_einstein`). Einstein's equation at `σ` needs `ℓ = 1`, which holds with or without the principle as `balance_iff_one_tick`, and which under form H is the same as saturation at the end. The selection is conditional on the family containing a merge-free member (a hypothesis of `least_mergeFree`); the witness supplies one.

### (c) The clock counted: form R

| Result | Statement | Status |
| --- | --- | --- |
| `clockSlots`, `readoutCost` | Per readout: the readout cut's tick at the readout step (`readout_elapsed_eq`), plus one slot if its count never advances. | Definition (the accounting) |
| `clockSlots_eq` | A slot is needed exactly when the readout is injective (`readoutCount_zero_iff`). | THEOREM |
| `readoutCost_of_injective`, `readoutCost_of_not_injective`, `readoutCost_uniform` | Separated: cost `1` (the clock slot). Merging: its unregistered bits, no clock. Uniform classes of size `T ≥ 2`: `log₂ T`. | THEOREM |
| `separated_le_uniform` | The separated readout with its clock costs no more than any uniform merging readout, and the same exactly when `T = 2`. | THEOREM |
| `readoutCost_ge`, `pairMerge_registrations`, `pairMerge_cost` | For `N ≥ 3` histories every readout costs at least `log₂ N − log₂ (N − 1) < 1`, with equality exactly when it writes `N − 1` cells; the readout merging one pair reaches it. | THEOREM |
| `logb_bestTicks_eventually_gt_one`, `rankReadout_cost_gt_separated` | For all large `n`, `log₂ (n³/R(n)) > 1`; then a readout of the `n³` histories into `R(n)` cells merges, costs `log₂ (n³/R(n))`, and costs strictly more than the separated readout with its clock. | THEOREM |
| `countRecord_step_merged` | The count record merges nothing at a written tick and one bit at a blank one. | THEOREM |
| `recordCost`, `countRecord_cost` | On a record: merged bits plus `c` clock registrations per step without a tick. The count record (`a` written, `b` merged) costs `b + c a`. | Definition, THEOREM |
| `countRecord_cost_flat`, `countRecord_cost_lt_iff` | At `c = 1` (one slot per write, `ClockedLayout.work_le`) the cost is `a + b` for every split: flat in `θ`. For `c < 1` writing more is strictly cheaper (minimiser `θ = 1`); for `c > 1` strictly dearer (minimiser `θ = 0`). | THEOREM |

**The tension, as a theorem with explicit quantities.** Per readout of `N` histories: the merge-free record pays no merge heat and one clock registration; the `R(n)` record pays no clock and `log₂ (n³/R(n)) = (3/4 + o(1)) log₂ n` bits. For large `n` the merge-free record with its clock is the cheaper of the two (`rankReadout_cost_gt_separated`). Neither is the cheapest: merging exactly one pair costs `log₂ (N/(N − 1)) < 1` (`pairMerge_cost`). In the count accounting at the library's clock the cost is the same, one registration per arriving tick, for every `θ` (`countRecord_cost_flat`).

COMPARISON (existing, a different accounting). Per job, with each class merged once (`MergingRegistrar`), the merging floor `N^w ln N^{3−w}` is below the separated record's write floor `N³ ln 2` at every `w` (`MergingRecord.mergeHeatAt_lt_separated`). The horizon record absorbs one label per step (`CorrRecordHistory`), which is the per-readout accounting above, not the per-job one.

**Verdict, form R.** (D¹¹ (b): these comparisons are per write; per job the order reverses, `perWrite_le_perJob_gt`.) Per readout: (v), something not among the inhabited cases, the readout that merges one pair; it is not the merge-free record and not the `R(n)` record, and the `R(n)` record eventually costs more than the merge-free record with its clock. In the count accounting: (iv), flat in `θ` at `c = 1`; the answer flips with `c`. So form R does not select the horizon's record either; what it selects depends on the write map (D⁷'s open choice) and on the price of a clock slot.

### (d) The hypotheses of the capstones after D⁹

For `einstein_of_horizonSaturated_mergeFree` and `einstein_iff_deficit_merging`.

| Hypothesis | Status |
| --- | --- |
| `d ≥ 3` | Given |
| `SpacetimeHorizonField` | NAMED; inhabited on a lattice (D⁶) |
| `LostRegistrars.flux_is_lost_heat` | NAMED; reduced to `FluxIsBoostEnergy`, `EnergyIsTickCost` (D″); inhabited |
| Reversible emitters | NAMED (a property of the emitters' ledgers); inhabited |
| `CrossSection.density`, `area_change`, one `σ` | NAMED; `σ` an input |
| `capacity_start`, `capacity_stop`, `entropy_le` for a real capacity | NAMED |
| `labels_are_lost` | THEOREM on one pencil for whole ticks (D⁷); NAMED on the cone |
| `SaturatedStart` | NAMED (a field of `Member`) |
| `HorizonMergeFree` | SELECTED by form H, given a merge-free member in the family (`least_mergeFree`); not selected by form R |
| `MergingLaw θ` | THEOREM on one pencil from the write map (D⁷); under form H `θ = 1` wherever bits cross |
| Write map | Under form H injective on the support; under form R per readout the one-pair merge; otherwise a NAMED CHOICE |
| `SaturatedStop` (end of `HorizonSaturated`) | Not selected; under form H equivalent to the balance, so to `ℓ = 1` |
| `ℓ` | Not selected; `ℓ ≤ 1` under form H; `ℓ = 1` NAMED (`GainsCrossers` with `b = 1`) |
| Bath at `T_U` | Not selected; irrelevant under form H (zero forced heat at every bath) |
| A merge-free member exists in the family | NAMED (hypothesis of `least_mergeFree`); THEOREM in the witness (`witness_least`) |

### NOT SHOWN (D⁹)

* That premise 13 fixes the accounting: per readout or per job, the unit of an entry (D⁷'s write map), the price `c` of a clock slot.
* ~~That ordering the writes of a merge-free horizon record needs a clock. `separated_record_needs_clock` shows the record's own count never advances; on the horizon the arrivals are ordered by the pencil's label, which is not a time. Whether a record with a blank symbol can keep them in order by an injective update until it is full, with no count of its own, is not proved here. Form H charges nothing for that order; form R charges one slot per write.~~ Refuted in D¹¹: the first-blank arrival cut keeps arrivals apart in order with count zero (`arrival_count_zero`, `arrival_record_inj`).
* `ℓ` from the premises. Form H leaves `(0, 1]`.
* A merge-free member on every null pencil built from whole ticks: excluded by `tick_records_vanish`; the witness uses labels of real entropy.
* The job-level minimiser of form R (each class merged once). D¹¹ (b): per job the `R(n)` record beats the separated record with its clock (`job_merging_lt_separated`); the minimiser itself is still not shown.

### Referee objections (D⁹)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **Form H ignores the clock** (referee). Correct; form R counts it, and the two disagree. *My view:* form H is the premise's "only what is registered is paid for" taken literally, since a merge-free record registers nothing (by `tick_iff_collapse`; a reading here, as `HorizonRecord` is not connected to `cutCount`); form R adds the claim that its order must be registered, which the premise does not state.
2. **The selection is conditional on a merge-free member** (referee). Correct and named. Without one in the family, `LeastForcedHeat` can select a record with `θ < 1`.
3. **The clock slot costs one registration** (referee). From `ClockedLayout.work_le` (one slot per write) and `clocked_heat_ge` (one registration per slot). In the count accounting `c` is kept as a parameter, and the answer changes at `c = 1`.
4. **Per readout is the wrong unit for the whole** (referee). The horizon record absorbs one label per step, so per readout is its accounting. Per job the comparison is `mergeHeatAt_lt_separated`, and the merging record wins it.
5. **ℓ < 1 leaves empty registrars on the cross-section** (referee). Correct: such a record is not saturated at the end. The premise as written does not charge for capacity that is not filled; a premise that did would select `ℓ = 1` under form H (candidate wording in the report).
## D¹⁰. The area change from the metric's own light rays

Lean: `Geometry/ChartFocusing.lean`, `Geometry/ConformalCongruence.lean`, `RegistrationHeat/WitnessCongruence.lean`.

D⁸ left `δA(k) = c k·R̂ k` as the definition of `δA` in `horizonAt`, with the field `raychaudhuri_area` holding by `rfl`. Two things stood in the way of deriving it. `Geometry.raychaudhuri_focusing` is proved only at a point where the chart is normal (`NormalAt`: `g(p) = η`, `∂g(p) = 0`), and the chart of `e^{2x⁰} η` is normal at no point (`not_normalAt`; its Christoffel symbols are nonzero constants, `gamma_eq`). And no equilibrium congruence of that metric had been constructed.

**Answers.** (1) Raychaudhuri focusing is now proved in any chart of any `Geometry.Metric`, Christoffel symbols kept. (2) For `e^{2x⁰} η`, at every point and for every null `k`, an equilibrium null congruence of the metric is constructed, and the area change read from it, `−c dθ/dλ`, is `c k·R̂ k` by that theorem. `capstone_inhabited_metric_congruence` restates `capstone_inhabited_metric` with `δA` read from these light rays; `raychaudhuri_area` is a theorem there. (3) In general: any region of admissible fields whose `R` is, point by point, the frame Ricci tensor of a metric chart that carries equilibrium congruences gets horizons with `δA` read from the light rays, and Clausius at every point is then equivalent to Einstein's equation. The existence of the congruences for a general metric is the one NAMED HYPOTHESIS, `EquilibriumCongruences`.

### (a) What `HorizonGeometry` assumes, field by field

| Field | Before (D⁸, `horizonAt`) | Here (`congruenceHorizon`) |
| --- | --- | --- |
| `T`, `T_symm` | the fluid fixed by the field equation | the same (matter side) |
| `R`, `R_symm` | `R̂ = e^{−2x⁰} R`, computed | `Eᵀ R(p) E` for an orthonormal frame `E` at `p`; equal to `R̂` (`frame_ricci`); symmetry a THEOREM (`PointFrame.ricci_symm`) |
| `η`, `ħ`, `κ`, `c` and positivity | constants | constants; `c` is the pencil weight `∫(−λ) dλ dA`, `= L²/2` for `λ ∈ [−L, 0]` and unit cross section (`integrated_area_chart`) |
| `deltaQ`, `heat_flux` | defined `κ c k·T k`, `rfl` | the same (matter side) |
| `TU`, `unruh_temp` | defined `ħκ/2π`, `rfl` | the same |
| `deltaA` | defined `c k·R̂ k` | `−c dθ/dλ (p)` along the equilibrium congruence of `k` through `p` (`congruenceDeltaA`) |
| `raychaudhuri_area` | `rfl` | THEOREM `deltaA_from_congruence`, from `raychaudhuri_focusing_chart` |

So of the geometric fields, only `deltaA` and `raychaudhuri_area` change status. `heat_flux` and `unruh_temp` remain definitions: they are the matter and temperature inputs of every Jacobson construction, handled in D′–D⁷ by the emitter counts.

### (b) Focusing in any chart

| Result | Statement | Status |
| --- | --- | --- |
| `expansion_transport_chart` | For every smooth velocity field `k`, on the whole chart: `∂_a A^a + Γ^a_{ab} A^b = k^i ∂_i θ + B^a_i B^i_a + R_{bt} k^b k^t`, with `A^a = k^i B^a_i`, `B^a_i = ∇_i k^a`, `θ = B^a_a`. | THEOREM |
| `metric_deformation_eq` | `2 g_{ab} k^a B^b_i = ∂_i (g_{ab} k^a k^b)`. | THEOREM |
| `ChartEquilibrium` | A congruence through `p` with tangent `u`: null and affinely geodesic on a neighbourhood of `p`, optical map zero on the screen `u^⊥/⟨u⟩` of `g(p)`. | Structure |
| `optical_cube_zero_chart`, `expansion_zero_chart` | At such a `p`, `B³ = 0` and `θ(p) = 0`. | THEOREM |
| `raychaudhuri_focusing_chart` | `dθ/dλ (p) = −R_{ab}(p) u^a u^b`, `R` the coordinate Ricci tensor `Geometry.ricci`. | THEOREM |
| `Equilibrium.toChart` | At a normal point the existing `Equilibrium` is a `ChartEquilibrium`; `raychaudhuri_focusing` is the special case. | CONSTRUCTION |

### (c) A local horizon from light rays, for any metric

| Result | Statement | Status |
| --- | --- | --- |
| `PointFrame`, `PointFrame.ricci`, `PointFrame.metricForm_frame` | An orthonormal frame `Eᵀ g(p) E = η`; `R̂ = Eᵀ R(p) E`; `g(p)(E û, E û) = η(û, û)`. | Structure, Definition, THEOREM |
| `EquilibriumCongruences m p F` | A `ChartEquilibrium` with tangent `E û` for every null `û`. | NAMED HYPOTHESIS (general metric); CONSTRUCTION for `e^{2x⁰} η` |
| `congruenceDeltaA`, `deltaA_from_congruence` | `δA(û) = −c dθ/dλ (p)`; on every null `û` it is `c û·R̂ û`. | Definition, THEOREM |
| `integrated_area_chart` | `∫₋L⁰ (θ(p) + λ dθ/dλ(p)) dλ = δA` with `c = L²/2 = ∫₋L⁰ (−λ) dλ`. | THEOREM |
| `congruenceHorizon`, `congruenceHorizon_deltaA` | A `HorizonGeometry` with that `R` and that `δA`; `raychaudhuri_area` is `deltaA_from_congruence`. | CONSTRUCTION, THEOREM |
| `congruenceField` | A `FieldHorizonField` from any `FieldDiffGeom` whose `R` is the frame Ricci tensor of metric charts with equilibrium congruences. | CONSTRUCTION |
| `congruence_clausius_iff_einstein` | For that region, `d ≥ 3`: `κ c k·T k = T_U η (−c dθ/dλ)` on every null generator at every point ⇔ Einstein's equation with some `Λ`, coupling `2π/(ħη)`. | THEOREM |

The field-level capstones of D⁸ (`field_balance_iff_einstein`, `field_einstein_of_horizonSaturated_mergeFree`, the `field_weighted_*` forms) take a `FieldHorizonField`, so each applies to a `congruenceField` under its own D″–D⁷ hypotheses, with `δA` read from the light rays.

### (d) The congruences of `g = e^{2x⁰} η`

`x⁰` is a chart label; the affine parameter `λ` of a ray is a label along it.

The construction. Gradients of null functions of `η` are null rays of `g`, with the affine label rescaled: if `η(dφ, dφ) = 0` near `p`, then `k = e^{−2x⁰} η^{-1} dφ` is null and affinely geodesic for `g` near `p`. Equilibrium asks more, a vanishing optical map on the screen at `p`. The wave used is `φ = −λ₀ (x⁰ + r̃)`, `r̃` the spatial coordinate distance to a focus `q` placed at unit coordinate distance from `p` along the ray, smoothed far from `p` so that the congruence is a smooth field on all of `ℝᵈ`. The rays converge on `q`; at unit distance their convergence cancels the term the conformal factor adds, on every screen vector.

| Result | Statement | Status |
| --- | --- | --- |
| `not_normalAt` | The chart is normal at no point: `∂₀ g₀₀ ≠ 0`. | THEOREM |
| `ev_deformation`, `ev_acceleration`, `ev_tangentSquare` | For `k = e^{−2x⁰} ℓ`: `B^a_i = e^{−2x⁰}(∂_i ℓ^a − δ_{i0} ℓ^a + δ_{ai} ℓ⁰ + δ_{a0} η_{ii} ℓ^i)`; `A^a = e^{−4x⁰}(ℓ·∂ ℓ^a + δ_{a0} η(ℓ, ℓ))`; `g(k, k) = e^{−2x⁰} η(ℓ, ℓ)`. From `gamma_eq`. | THEOREM |
| `null_geodesic_of_null_function` | `η(dφ, dφ) = 0` near `p` ⇒ `k` null and affinely geodesic for `g` near `p`. | THEOREM |
| `rdist`, `rdist_sq_germ`, `rdist_first`, `rdist_second` | `r̃ = √h(|x − q|²)` is smooth and positive on `ℝᵈ`, `r̃² = |x − q|²` near `p`; its first derivatives near `p` and second derivatives at `p` follow from that identity. | Definition, THEOREM |
| `wave_null` | `η(dφ, dφ) = 0` on a neighbourhood of `p`. | THEOREM |
| `cong_tangent`, `cong_deformation`, `cong_screen` | Tangent at `p`: `e^{−p⁰} û`, the frame vector `û`. The velocity gradient at `p` in closed form. `B v = 0` for every `v` with `η(û, v) = 0`: zero expansion, shear and twist. | THEOREM |
| `frame`, `frame_ricci` | `E = e^{−p⁰} 1` is orthonormal at `p`; `Eᵀ R(p) E = R̂(p)`. | CONSTRUCTION, THEOREM |
| `congruence` | `EquilibriumCongruences (metric d) p (frame p)` at every `p`. | CONSTRUCTION |
| `ConformalCongruence.deltaA_from_congruence`, `focusing_eq`, `expansion_at` | `−c dθ/dλ (p) = c û·R̂(p) û` for every null `û`; `θ(p) = 0`. | THEOREM |

### (e) The witness, restated

| Result | Statement | Status |
| --- | --- | --- |
| `MetricData.regionRays`, `regionRays_horizon` | `congruenceField` for the region of D⁸ with the congruences of (d). | CONSTRUCTION |
| `regionRays_deltaA`, `regionRays_deltaA_eq` | `δA(k) = −c dθ/dλ (x)` at every `x`, every null `k`; it equals `c k·R̂ k`. | THEOREM |
| `MetricData.pointRays` | A `WitnessPoint` at every point; `δA > 0` on the null cone now from focusing and `quad_Rhat_pos`. | CONSTRUCTION |
| `capstone_inhabited_metric_congruence` | In every `d ≥ 3`: everything `capstone_inhabited_metric` states, and in addition equilibrium null congruences of the metric through every point in every null direction, `θ = 0` there, and the horizon's area change on every null `k` equal to `−c dθ/dλ` along them. | THEOREM |
| `capstone_inhabited_metric_congruence_covariant` | The same with the covariant weighted counts of D⁶. | THEOREM |

### Named hypotheses (D¹⁰)

* `EquilibriumCongruences` for a general metric. Discharged for `e^{2x⁰} η` by `ConformalCongruence.congruence`.

### NOT SHOWN (D¹⁰)

* Equilibrium congruences for an arbitrary `Geometry.Metric` (D¹³: constructed for every metric `e^{2φ} η`; to first order for every metric). What is missing is a local construction of a null geodesic congruence with zero optical map at a given point and direction (for instance from the exponential map), smooth on the whole chart as the library's `Scalar` requires.
* The area beyond first order. `δA` is the integral over the pencil of the first-order expansion `θ(p) + λ dθ/dλ(p)` (`integrated_area_chart`); this is the order of Jacobson's construction. The cross-sectional area of the pencil transported along the rays, and a bound on the `O(λ²)` remainder of `θ`, are not formalised.
* `c` from anything: it is the pencil weight, a positive constant of the construction, as in every witness.
* ~~A `FieldDiffGeom` for an arbitrary metric (as in D⁸).~~ Done in D¹³ for every metric with an orthonormal frame field (`FrameRegion.geom`).
* The matter and the pointwise data, as in D⁸.

### Referee objections (D¹⁰)

1. **The congruence is tuned to the point** (referee). Correct: the focus sits at unit coordinate distance from `p` along the ray, and a different congruence is used at each point and each direction. That is what Jacobson's construction asks: a local Rindler horizon in equilibrium at each point, for each null generator. The theorem is that one exists for every point and direction, and that its focusing gives `c k·R̂ k`.
2. **First order only** (referee). As in Jacobson. The proved statement is the first-order one; NOT SHOWN above.
3. **The general case is a hypothesis** (referee). Correct: for a general metric the existence of the congruences is `EquilibriumCongruences`; everything downstream of it is proved for any metric.

## D¹¹. Does a merge-free horizon record need a clock, and what does the clock cost?

Lean: `RegistrationHeat/HorizonClock.lean`.

D⁹ left a tension. (1) The nine-fourths claim: a fully separated record of the job's `n³` histories needs a clock (`separated_record_needs_clock`), the universe pays for none (premise 13), and the unclocked record has `R(n)` cells. (2) At a horizon, least forced heat selects the merge-free record (`least_mergeFree`). (3) With one clock slot per readout, the separated record with its clock is cheaper per readout than the `R(n)` record for large `n` (`rankReadout_cost_gt_separated`). This section computes the clock's count from the library's definitions, redoes the comparison, and builds a horizon record that keeps its arrivals apart.

### (a) The clock's count

The library's clock is `ClockedLayout n V T`: `V` cells, `T` global ticks, each cell registering each tick (`ClockedEvents n V T = Triple n ⊕ (Fin V × Fin T)`). Premise 13's sentence, "a clocked computer doing a job pays that cost at every step for every part", is this count: `V` parts, `T` steps, `V · T` clock registrations.

| Result | Statement | Status |
| --- | --- | --- |
| `clockedEvents_card` | A clocked computer of the job registers `n³ + V · T` events: `n³` writes, `V · T` clock registrations. | THEOREM |
| `clock_least` | Every layout has `V · T ≥ n³` (`ClockedLayout.work_le`), and `n³` is attained, by `n³` cells at one tick (`oneTickLayout`) and by one cell over `n³` ticks (`oneCellLayout`). | THEOREM |
| `clock_per_write` | For `n ≥ 1`, at least one clock registration per write, exactly one exactly when `V · T = n³`. | THEOREM |
| `clockedBits_bool` | `ClockCost.clockedBits` for `V` one-bit parts over `T` steps is `V · T`: the same count. | THEOREM |
| `clockedBits_bool_strictMono` | At a fixed number of parts the count grows strictly with the number of steps. | THEOREM |

**The count.** The library supports one count, `V · T`, with two readings: per part per step (premise 13's sentence) and, at a fixed number of parts, growing with the running time. Its least value for separating the job is `n³`, one registration per write. `LeastCost.clockSlots` (one slot per readout) is that least value: the clock charge most favourable to the separated record, not an undercount.

### (b) The per-job comparison

A record of the job makes `registrations f` writes. Per job each class is merged once (`fibreBits`, accounting (A) of [MERGING_RECORD.md](../MERGING_RECORD.md) §4).

| Result | Statement | Status |
| --- | --- | --- |
| `logb_two_le_sub_one` | `log₂ s ≤ s − 1` for every whole number `s ≥ 1`. | THEOREM |
| `fibreBits_le_card_sub` | Every readout: `fibreBits f ≤ \|H\| − registrations f`. A class of `s` histories merges at most `s − 1` bits. | THEOREM |
| `job_separated_cost` | An injective readout of the `n³` histories merges nothing, writes `n³` cells, and every layout of it spends `≥ n³` clock registrations. | THEOREM |
| `job_merging_lt_separated` | Every merging readout of the `n³` histories, against every layout `L` of the separated record: merges plus writes `≤ n³`; merges `<` the clock of `L`; merges plus writes `< n³ + V · T`. | THEOREM |
| `rank_lt_cube_eventually` | `R(n) < n³` for all large `n`. | THEOREM |
| `rank_job_lt_separated` | A readout into `R(n) < n³` cells merges at most `n³ − R(n)` bits, below the clock of every layout. | THEOREM |
| `perWrite_le_perJob_gt` | Separated `f₁` and uniform-class `f₂` (`T ≥ 2`) of the same histories: per write `f₁` costs no more (`separated_le_uniform`); writes times cost per write is `fibreBits f₂` for `f₂` and `\|H\|` for `f₁`, and `f₂` costs strictly less. | THEOREM |
| `rank_perWrite_crossover` | Per write, for a readout into `R(n) < n³` cells: the separated readout with its clock is cheaper exactly when `n³/R(n) > 2`, equal exactly when `n³/R(n) = 2`. | THEOREM |

**Crossover.** Per job there is none: for every `n` at which the `R(n)` record merges (all large `n`), it costs at most `n³ − R(n)` bits of merging (with its writes, at most `n³`); the separated record costs at least `n³` clock registrations (with its writes, at least `2n³`). Per write the crossover is exactly `n³/R(n) = 2`. `rankReadout_cost_gt_separated` is true and compares costs per write; the `R(n)` record makes `R(n)` writes and the separated record `n³`. Multiplied out, the order reverses. So outcome (c) does not come out of the definitions: no definition carries a disagreement with the nine-fourths claim. The one-slot charge is the library's least clock, and D⁹'s comparison is per write, not per job.

**What per job does not select.** Least registrations per job does not single out `R(n)`: one cell for all `n³` histories merges `log₂ n³`, and for uniform classes with `R(n) ≥ 2` cells of `T ≥ 2` histories `log₂ (R(n) T) ≤ R(n) log₂ T` (arithmetic, not a Lean theorem here). `R(n)` is the record of the cheapest whole (`WholeRecord`, §A4), a reading of premise 13, unchanged here. What is proved is the comparison the nine-fourths claim needs: the separated record with its clock costs more than the `R(n)` record.

### (c) The horizon record: write at the first blank cell

The whole is a stream of arrivals `w : ℤ → α` under the shift (`arrivalWhole`, a `ReversibleWhole`); it presents arrival `k` at step `k`. `arrivalCut N` observes the current arrival and writes it at the first blank of `N` cells (`firstBlank`). The cell is `filled m`, read off the record's own content; the update is a `FiniteCut` update `M → O → M` and takes no step index.

| Result | Statement | Status |
| --- | --- | --- |
| `arrival_record_eq`, `arrival_cell_eq` | After `k` steps from blank the record holds the first `min k N` arrivals, cell `i` the `i`-th. | THEOREM |
| `arrival_record_inj` | For `k ≤ N`, two runs leave the same record exactly when they agree on every arrival so far: the record keeps arrivals apart. | THEOREM |
| `arrival_drops` | The record at every step depends only on the first `N` arrivals: once full it drops every further one. | THEOREM |
| `arrival_injOn` | At every step the update slice is injective on the memories it can meet (`compatibleMem`). | THEOREM |
| `arrival_count_zero` | The cut's count (`cutCount`) is zero at every label: while filling and once full. | THEOREM |
| `arrival_no_tick` | By `tick_iff_collapse` it never ticks. | THEOREM |
| `arrival_no_shared_clock` | It shares a clock with no unending count on the same labels. | THEOREM |
| `firstBlank_injOn_level`, `firstBlank_merged_eq_zero` | On the record ledger: a `HorizonRecord` whose update is the first-blank write, with every record of positive weight at `j < N` written cells and cell `j` blank, merges nothing at that step. | THEOREM |
| `firstBlank_merged_pos` | The same record, full, with one record arriving with two labels of positive weight, merges at that step. The core count does not advance there. | THEOREM |
| `sequential_job_no_clock` | If the whole presents the job's `n³` histories one per step, in any order, the arrival cut with `n³` cells holds every history in exactly one cell after `n³` steps, with count zero at every label. | THEOREM |

**Verdict on 2.**
* **Arrivals are kept apart with no count and no clock.** The first-blank update is injective on everything it meets until the record is full, so its count is zero (`arrival_count_zero`), and it keeps the arrivals in their order (`arrival_cell_eq`). The order it keeps is the order in which the whole presents them, the shift's iteration, which is metatime (an order with no count), not a registration. No clock is added: the update has no step input, and its count is zero.
* **What it is in the programme's sense.** It holds `N` distinctions and registers none of them: by the core's definition its time is zero, and it shares a clock with no unending count (`arrival_no_shared_clock`). It is the reversible side of the horizon. The registrations are the emitters', each paid for by the emitter that lost it (D′, D⁷); the record holds them without registering them again. This is now a theorem for the arrival cut, where D‴'s READING said it for `HorizonMergeFree` without a cut.
* **When it fills.** Full, the first-blank record drops what arrives (`arrival_drops`). The record ledger counts that as merged (`firstBlank_merged_pos`). The core count does not advance, because the core conditions on the observation: it counts memory states merged, and dropping an arrival merges none. So "no tick" does not imply "merge-free" on the ledger. A record that keeps every arrival needs a cell for each. On the horizon, with the cross-section's gain as its new cells, this is `θ ℓ ≤ 1` (`theta_le_inv_ell`): `θ = 1` needs `ℓ ≤ 1`.
* **The job.** `sequential_job_no_clock` shows that `separated_record_needs_clock` depends on the presentation. A separated record of the `n³` histories needs a clock when they are written at one readout step (`readoutCut`, `ClockedLayout`). It needs none when the whole presents them one per step.

### (d) Outcome

| Result | Statement | Status |
| --- | --- | --- |
| `horizon_clock_outcome` | (1) For all large `n`, every readout of the job into `R(n)` cells merges and merges fewer bits than the clock of every layout of the separated record. (2) For every `N`, the first-blank cut keeps the first `N` arrivals apart with count zero at every label. (3) In a family with a merge-free member, every member selected by least forced heat has `θ = 1` wherever bits cross. | THEOREM |

**Outcome (a), with its hinge named.** At the horizon, arrivals come one per step (`CorrRecordHistory`: one label per step). A merge-free record keeps them apart with no count and no clock, and least forced heat selects `θ = 1`. For a job written at one readout step, the separated record needs `≥ n³` clock registrations, and every merging record, `R(n)` included, costs less per job. The two do not conflict: a job's histories are written at one step and a horizon's arrivals one per step. (b) fails: the horizon record needs no clock, so no clock cost exceeds the merge heat. (c) fails: per job the separated record is dearer. The hinge is the presentation. The same separated record of the job needs no clock if the whole presents the histories in sequence (`sequential_job_no_clock`). In that case its merge floor is zero, below the `R(n)` record's `fibreBits > 0` (accounting (A)); only a per-write charge (accounting (C), `writeHeat_ge`) keeps `R(n)` ahead, at merges plus writes `≤ n³` against `n³` writes. NAMED CHOICE (a modelling fact of the library, not a structure): the job's histories are written at one readout step (`readoutCut`); the horizon's arrive one per step.

| | Clock count | Per job | At the horizon | `θ` at the horizon | Coupling |
| --- | --- | --- | --- | --- | --- |
| This section | `V · T ≥ n³`; least `n³`, one per write (`clock_least`, `clock_per_write`); premise 13's "every step, every part" | separated `≥ n³` (clock) or `≥ 2n³` (with writes); `R(n)` record `≤ n³ − R(n)` (merges) or `≤ n³` (with writes); no crossover; per write the crossover is `n³/R(n) = 2` | merge-free first-blank record: no count, no clock, zero merge until full; any `θ < 1` record pays `k_B T (1 − θ) ln 2` per bit | `1` (form H, given a merge-free member) | `σ` unchanged: `G_N = 1/(4ħσℓ ln 2)`, `= 1/(4ħσ ln 2)` at `ℓ = 1`; branches S and D coincide |
| If (b) had held | — | — | clocked record dearer than merging | `3/4` | branch S: `G_N = 3/(16ħσ ln 2)`, `σ` rescaled by `3/4` |

### Named hypotheses and choices (D¹¹)

The module adds no hypothesis structure. Its theorems use: `ClockedLayout` (the library's clock model, `TimeFromCancellation` §7); `fibreBits` as the per-job merge (MergingRecord accounting (A)); the shift whole and the arrival cut (constructions); for §(d)(3), the hypotheses of `least_mergeFree`. NAMED CHOICE: the presentation (one readout step for a job, one arrival per step at the horizon).

### NOT SHOWN (D¹¹)

* That a job's histories are written at one step. This is the library's model of the job (`readoutCut`), not derived from the whole. If they come in sequence, the separated record needs no clock (`sequential_job_no_clock`), and the nine-fourths record is ahead only under a per-write charge.
* ~~That the arrivals at a horizon are the emitters' lost registrations in the order of the pencil.~~ D¹²: the arrivals are the whole ticks of the pencil's lost count (`LostRegistrars.arrivals`), and the ledger's records are the arrival cut's memories (`arrival_support_core`). Exact `labels_are_lost` on the cone stays excluded (`tick_labels_vanish`).
* A first-blank record with a real capacity on every null pencil. The arrival cut is finite, so `deltaA_eq_zero_of_finite` and `tick_records_vanish` apply to it as to every finite record. (D¹²: not needed for Einstein's equation; `einstein_of_arrival_cells`.)
* ~~`ℓ`. The arrival cut fixes its cells, `N`. Whether the cross-section gains one cell per arrival (`ℓ = 1`, Einstein at `σ`) is not decided.~~ D¹²: under the named `CellsAreRegistrars`, `ℓ = 1` exactly on every null pencil (`ell_eq_one_of_cells`).
* The per-job minimiser of least registrations (one cell is cheaper than `R(n)` cells, (b)), and a principle that selects `R(n)` from premise 13 rather than from the cheapest whole.
* A general theorem that ledger merge-freedom (`HorizonRecord.MergeFree`) implies a zero core count. The converse is false (`firstBlank_merged_pos` with `arrival_count_zero`).

### Referee objections (D¹¹)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **The fill count is a clock** (referee). The cut reads `filled m` to choose a cell, and `filled m` equals the number of arrivals. *My view:* it is a count of what the record holds, read from its content, and it is not a registration. The core charges registrations as merged states, and the update merges none (`arrival_injOn`). A clock in the library's sense is `ClockedLayout`'s `V · T`, each part registering each tick. The arrival cut has no such part.
2. **The shift supplies the order** (referee). Correct, and that is the claim: the order is the whole's presentation (metatime), which costs nothing because the whole is reversible (`change_without_time`). The job's readout has no such order, and its clock is the price of imposing one.
3. **Per job is the wrong unit for the horizon** (referee). Agreed: at the horizon the unit is the arrival. There the comparison is not per write against per job but merge against none, and the merge-free record wins it at every bath (`forcedHeat_eq_zero_iff`).
4. **Full records drop arrivals for free** (referee). Not for free on the ledger (`firstBlank_merged_pos`). They are free only in the core count, which conditions on the observation. *My view:* the ledger is the right charge for a record of arrivals, since the label is part of what crosses. The core count measures the record's own collapses, and those are none.
5. **The comparison uses accounting (A)** (referee). With writes charged (C) as well, the `R(n)` record is still at most `n³` against `2n³` for the clocked separated record (`job_merging_lt_separated`).

## D¹². The balance from the first-blank horizon record

Lean: `RegistrationHeat/ArrivalBalance.lean`.

D¹¹ built `arrivalCut N`, a finite cut of the reversible shift that writes each arrival at the first blank of `N` cells, with count zero at every label. It uses one cell per arrival. That is not yet `ℓ = 1`: nothing tied its arrivals to `LostRegistrars`, or its cells to `CrossSection.gained`. Here both ties are made, and what follows for the balance, the heat, saturation and Einstein's equation is proved.

**Verdicts.**
1. **Arrivals are lost ticks.** The arrivals of the pencil of `k` are the whole ticks of its lost count over its interval (`LostRegistrars.arrivals`). They are presented in the order of the label. On the ledger, the first-blank record absorbs `ln 2` per fair tick, and `labels_are_lost` on one pencil holds exactly when the lost count is a whole number (`arrival_labels_are_lost_iff`). It always holds to within less than one bit (`arrival_labels_within_one_bit`). Exact `labels_are_lost` on every null pencil forces zero bits (`tick_labels_vanish`).
2. **Exact or up to one bit.** The balance holds **exactly** on the whole cone. The error is less than one tick on every pencil, while bits and `σ δA` both scale as `t²` along each null ray. A defect that is quadratic and bounded along a ray is zero (`quadratic_bounded_vanish`). What is only approximate is the information ledger (`labels_are_lost`, saturation against `ln 2 σ A`), and Einstein's equation does not use it on this route.
3. **ℓ = 1.** With the named `CellsAreRegistrars` (the cross-section gains the cells the record fills, to within one registrar), `ℓ = 1` holds on every null pencil (`ell_eq_one_of_cells`), and so does the balance and Einstein's equation at `σ` (`einstein_of_arrival_cells`). Given the heat law, `CellsAreRegistrars` with the arrivals is **equivalent** to the balance (`cells_iff_balance`). It carries the content of the balance.
4. **Saturation.** Against its own capacity, the record is full at every step (`tick_saturated`): its prior content plus `ln 2` per filled cell, which is the logarithm of a whole number (`ownCap_eq_log`). Against `ln 2 × σ ×` area, it is full at the end exactly when the gain is a whole number of cells. That is excluded on the cone (`tick_real_saturation_vanish`), and it is not needed.

### (a) The first-blank record on the ledger

`arrivalRecord N μ₀ lab`: a `HorizonRecord` on `M₀ × (Fin N → Option α)` whose update at every step is `fbAbsorb N`, the prior part kept and the arrival written by `HorizonClock.firstBlank` (no step index). Arrivals are independent of what the record holds, law `lab`; every step is a tight second-law process.

| Result | Statement | Status |
| --- | --- | --- |
| `fbAbsorb_eq_cellAbsorb` | On every (record, arrival) of positive weight at step `k`, the first-blank write is D⁷'s write of cell `k` (while `k < N`) and keeps the record once full. | THEOREM |
| `arrival_eq_cell_ledger` | Its joint laws, absorbed and merged information and heat are those of `cellRecord` with cells filled by the arrival. | THEOREM |
| `arrival_condInfo`, `arrival_record_entropy` | Over `[p, q)` it absorbs `(q − p) H(lab)`; after `k` steps it holds `H(μ₀) + min(k, N) H(lab)`. | THEOREM |
| `arrival_mergedInfo`, `arrival_mergeFree`, `arrival_heat_eq` | Over `J` steps it merges `(J − min(J, N)) H(lab)`: nothing with room, one label per arrival once full. It exports exactly `k_B T ×` that. | THEOREM |
| `arrival_filled` | Every record of positive weight after `k` steps has `min(k, N)` cells filled. | THEOREM |
| `arrival_support_core` | Every record of positive weight after `k` steps holds the memory that `arrivalCut N`, a cut of the reversible shift, holds after `k` steps for some stream. With `arrival_count_zero` (D¹¹), the cut's own count is zero. | THEOREM |

### (b) The arrivals are the pencil's lost ticks

| Result | Statement | Status |
| --- | --- | --- |
| `wholeTicks`, `wholeTicks_sub_lt` | The whole numbers a `TickCount` passes over `[p, q]`, `⌊A(q)⌋ − ⌊A(p)⌋`; within less than one of `A.elapsed p q`. | Definition, THEOREM |
| `wholeTicks_eq_iff`, `wholeTicks_add` | Exact exactly when the fractional parts at the two ends agree. Additive along the label: the ticks of `[p, r]` are those of `[p, q]` followed by those of `[q, r]`. | THEOREM |
| `LostRegistrars.arrivals`, `arrivals_sub_lt` (and the weighted forms) | The pencil's arrivals: the whole ticks of its lost count, `(L.family k).pencilCount`, over its interval; within one tick of `L.bits k`. | Definition, THEOREM |
| `WeightedLostRegistrars.bits_smul` | The weighted count is quadratic along null rays (from its heat law). | THEOREM |
| `tickRecord`, `tick_condInfo`, `tick_mergedInfo`, `tick_heat`, `tick_mergeFree` | The record of fair ticks with `N` cells and its own capacity. It absorbs `J ln 2`, merges `(J − min(J, N)) ln 2`, and exports `k_B T ln 2` per dropped arrival; with room, nothing. | Definition, THEOREM |
| `tick_core`, `tick_least` | Its records are the core cut's memories, with count zero. With room it exports no heat, so no record pays less. | THEOREM |
| `arrival_labels_are_lost_iff` | Run for `J` arrivals, it absorbs `ln 2 ×` the lost bits exactly when the pencil loses `J` whole ticks. | THEOREM |
| `arrival_labels_within_one_bit` | Run for the pencil's arrivals, it absorbs `ln 2 × bits` to within less than `ln 2`. | THEOREM |
| `tick_labels_vanish` | Reversible emitters, the flux identification, exact `labels_are_lost` for tick records on every null pencil: no null pencil loses a bit. | THEOREM (obstruction) |
| `quadratic_int_vanish` | A function quadratic along null rays that takes whole values on the null cone is zero there. | THEOREM |

**What the weighted form on the whole cone requires.** Exact `labels_are_lost` on every null pencil requires each record to absorb `ln 2 ×` a real number that scales as `t²`. A record of whole fair ticks absorbs `ln 2 ×` a whole number, so it cannot (`tick_labels_vanish`). The witnesses meet it with labels of real entropy, chosen. The nearest true statement is `arrival_labels_within_one_bit`. Its effect on the field equation is nil: (c) reaches the balance without `labels_are_lost`.

### (c) Cells are registrars: the balance, exactly

**NAMED HYPOTHESIS** `CellsAreRegistrars C c`: on every null generator, `|C.gained k − c k| < 1`, where `c k` is the number of cells the pencil's record fills (`min(J, N)` by `tick_filled`). In physical terms, the cross-section gains a registrar exactly when a blank cell of the horizon's record is filled, and `σ δA` is that whole count to within one. `CellsAreRegistrarsExact` asks for equality.

| Result | Statement | Status |
| --- | --- | --- |
| `quadratic_bounded_vanish` | A function quadratic along every null ray and bounded along every null ray is zero on the cone. | THEOREM |
| `CrossSection.gained_smul` | `gained (t k) = t² gained k`. | THEOREM |
| `count_balance_iff` | Two counts quadratic along null rays, each within one of a whole count: they are equal on the cone exactly when the whole counts differ by a bounded amount along every null ray. | THEOREM |
| `balance_iff_bounded_mismatch` | Reversible emitters, flux identification, `CellsAreRegistrars C c`: the balance ⇔ `J − c` is bounded along every null ray. | THEOREM |
| `balance_of_cells`, `ell_eq_one_of_cells` | With `c = J` (one cell gained per arrival): the balance holds exactly on every null generator, and `ℓ = 1` wherever the gain is positive. | THEOREM |
| `cells_of_balance`, `cells_iff_balance` | The balance gives `CellsAreRegistrars C J`; given the heat law the two are equivalent. | THEOREM |
| `mismatch_grows` | Where the balance fails on `k`, the mismatch on `t k` exceeds `t² \|bits − gained\|(k) − 2`. | THEOREM |
| `one_pencil_balance` | One pencil, whole lost count `J`, room, gain exactly the filled cells: `labels_are_lost` exactly, merge-free, zero heat, the balance and `ℓ = 1`. | THEOREM |
| `cellsExact_vanish` | `CellsAreRegistrarsExact` on every null pencil forces `δA = 0` and zero gain there. | THEOREM (obstruction) |
| `arrivals_pos_along_ray` | On every null ray that loses bits, some pencil has at least one arrival. | THEOREM |

### (d) What fails without it: spare cells and drops

| Result | Statement | Status |
| --- | --- | --- |
| `balance_iff_spare_bounded` | Records with `N ≥ J` cells, the cross-section gaining all of them, filled or blank (`CellsAreRegistrars C N`): the balance ⇔ the spare cells `N − J` are bounded along every null ray. | THEOREM |
| `spare_cells` | One pencil, whole `J < N`, gain `N`: the balance fails; bits `= ℓ ×` gain with `ℓ = J/N < 1`; zero heat; against `ln 2 ×` registrars held, the record ends `(N − J) ln 2` short. | THEOREM |
| `balance_iff_drops_bounded`, `balance_iff_heat_bounded` | The cross-section gaining the filled cells `min(J, N)`: the balance ⇔ the dropped arrivals `J − min(J, N)` are bounded along every null ray ⇔ the heat the records export is bounded along every null ray. | THEOREM |
| `dropped_arrivals` | One pencil, whole `J > N`, gain `N`: the balance fails (`ℓ = J/N > 1`); the record merges `(J − N) ln 2 > 0`; with reversible emitters, the flux identification and the bath at `T_U`, `heat · J = (J − N) δQ`; it is full against its own capacity. | THEOREM |

**Dropping.** A full record drops what arrives. The dropped ticks are lost from the record, not from the whole: the record pays `k_B T ln 2` for each (`tick_heat`), and the balance fails by the number dropped. On the cone, a bounded number of drops along each ray does not matter. The balance fails exactly when the drops grow without bound along some ray, and then they grow as `t²`, carrying the fraction `(J − N)/J` of the flux as heat.

### (e) Capacity and saturation

| Result | Statement | Status |
| --- | --- | --- |
| `ownCap`, `tick_saturated` | Own capacity `H(μ₀) + min(k, N) ln 2`: the record is full against it at every step. | Definition, THEOREM |
| `ownCap_eq_log` | With the prior part uniform on `M₀`, the own capacity is `ln (\|M₀\| · 2^{min(k, N)})`, the logarithm of a whole number. | THEOREM |
| `tick_blank_gap` | A cell has three values (two arrivals and blank), so the cell part has `3^N` states. Against `H(μ₀) + ln 3^N` the record is short by at least `N ln (3/2)` at every step. | THEOREM |
| `tick_real_deficit` | Full against the cross-section at the start (`H(μ₀) = ln 2 × registrars held`), after `J` arrivals it is short of `ln 2 ×` registrars held at the end by `ln 2 (gained − min(J, N))`. | THEOREM |
| `tick_real_saturated_iff` | Full against the cross-section at the end ⇔ the gain is exactly the filled cells. | THEOREM |
| `tick_real_saturation_vanish` | Full against the cross-section at both ends of every null pencil forces `δA = 0` on the cone. | THEOREM (obstruction) |
| `tick_real_deficit_lt` | With `min(J, N) ≤ gained < min(J, N) + 1`, the deficit against the cross-section is in `[0, ln 2)`. | THEOREM |

**Reconciliation with `deltaA_eq_zero_of_finite`.** The first-blank record's legitimate capacity is its own: the prior content plus `ln 2` per filled cell. That is the logarithm of a whole number, not the logarithm of its full state count, which counts blank as a third value and is never reached (`tick_blank_gap`). Taken as the cross-section's capacity at both ends of every pencil, it is exactly the finite case of `deltaA_eq_zero_of_finite`, so `δA = 0` (`tick_real_saturation_vanish`). The real number `ln 2 · σ · A` is the cross-section's count, not the record's capacity. Under `CellsAreRegistrars` the two agree to within less than one bit per pencil. So `HorizonSaturated` with the real capacity is not a theorem for this record: it holds on a pencil exactly when the gain is whole. It is also not needed, because (c) gives the balance without saturation.

### (f) Einstein's equation

| Result | Statement | Status |
| --- | --- | --- |
| `einstein_of_arrival_cells` | `d ≥ 3`; `SpacetimeHorizonField`; at every point reversible `LostRegistrars` and a `CrossSection` at one `σ`; `CellsAreRegistrars C J` at every point. Then `R − ½(tr R) G + Λ G = (2π/ħσ ln 2) T` for some `Λ`: `G_N = 1/(4ħσ ln 2)`. | THEOREM |
| `einstein_iff_bounded_mismatch` | The same, any whole cell count `c`: Einstein's equation at `σ` ⇔ at every point `J − c` is bounded along every null ray. | THEOREM |
| `weighted_einstein_of_arrival_cells` | The same with weighted matter counts (arrivals = whole ticks of the weighted count). | THEOREM |
| `arrival_capstone` | Records with room on every pencil, the cross-section gaining their filled cells to within one: Einstein's equation, and on every null pencil the balance, `ℓ = 1`, a record that merges nothing, exports no heat, is full against its own capacity, and absorbs `ln 2 × bits` to within one bit. | THEOREM |
| `arrival_inhabited`, `arrival_inhabited_metric` | The one-point witness of D⁗ and the metric region `e^{2x⁰} η` of D¹⁰ (light-ray `δA`, non-constant fields) satisfy `CellsAreRegistrars` with the arrivals at every point, with positive bits on every null generator. | THEOREM |

**The strongest end-to-end statement** is `arrival_capstone`. It uses:
1. `d ≥ 3`;
2. `SpacetimeHorizonField` (Jacobson's geometric fields, conservation, the contracted Bianchi identity, metric compatibility, connectedness), NAMED and inhabited (D⁶, D⁸, D¹⁰);
3. `LostRegistrars.flux_is_lost_heat`, NAMED; emitters at `T_U`, `k_B = 1`, reversible;
4. `CrossSection.density` and `area_change`, NAMED, with one `σ` (an input);
5. `CellsAreRegistrars`, NAMED.

It also uses three constructions: the arrivals as whole ticks presented in the order of the label (the presentation, D¹¹'s named choice); fair independent ticks; and the first-blank write.

**Which identification carries the content.** `CellsAreRegistrars` carries the balance: given 3, it is equivalent to it (`cells_iff_balance`). `flux_is_lost_heat` carries the matter side (the heat law), and `density` with `σ` carries the coupling. So this is not a derivation of Einstein's equation from the premises. It is an exact reduction: Einstein's equation at `σ` holds exactly when, at every point and along every null ray, the cells the cross-section gains and the registrations that cross it differ by a bounded whole number (`einstein_iff_bounded_mismatch`). Least forced heat is not used. The record with room pays zero heat and no record pays less (`tick_least`), which agrees with form H. `Member` cannot host it on the cone, because `Member` needs exact `labels_are_lost` (`tick_labels_vanish`).

### Named hypotheses (D¹²)

`CellsAreRegistrars` (and its exact form `CellsAreRegistrarsExact`, excluded on the cone). Constructions, not hypotheses: the arrivals (`wholeTicks`), the fair independent ticks of the ledger, the first-blank write.

### NOT SHOWN (D¹²)

* `CellsAreRegistrars` from a model of the cross-section. What is missing is a model in which the cross-section's registrars *are* the record's cells, so that `C.held` counts filled cells; the library's `CrossSection` takes `held = σ × area` as a field.
* The phase of each pencil's count at its start (where between two whole ticks it stands). `wholeTicks` is within one for every phase. An ensemble over phases is not formalised.
* Correlated ticks. As in D⁷, correlated arrivals absorb less, and `labels_are_lost` within one bit would need the correlation bounded.
* That the ledger's law over records is the push-forward of a law over streams of the shift. `arrival_support_core` gives one direction (every record of positive weight is a core memory). The full equality of laws is not built.
* A value of `σ`.

### Referee objections (D¹²)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **`CellsAreRegistrars` is the balance renamed** (referee). Correct, and proved (`cells_iff_balance`). *My view:* the gain is that the balance is now a statement about whole numbers to within one per pencil. The D‴ to D⁷ obstructions (`deltaA_eq_zero_of_finite`, `tick_records_vanish`) excluded exact whole counts on the cone. They do not exclude this, and records with whole cells suffice.
2. **A uniform error bound on every pencil is strong** (referee). The bound is "less than one registrar" on every pencil, small or large. *My view:* it is what "a registrar is gained when a cell is filled" says once the gain is read as the real `σ δA`. A whole count and a real number quadratic along the ray can agree to within one on every pencil; they cannot agree exactly (`cellsExact_vanish`).
3. **The scaling argument compares different records** (referee). Correct: the pencil of `t k` has its own record and its own whole count. The theorem uses only that each is within one of a quantity that is quadratic along the ray.
4. **Fair independent ticks are chosen** (referee). As in D⁷. One bit per tick is `Emitter.tick_label_eq` under its named conditions.
5. **The blank symbol is free** (referee). It is not free on the capacity: counting it gives `ln 3` per cell and a record that is never full (`tick_blank_gap`). The record's own capacity counts only what it can be filled with.
## D¹³. Light rays and a field region for every metric `e^{2φ} η`; focusing for every metric

Lean: `Geometry/FrameRegion.lean`, `Geometry/JetCongruence.lean`, `Geometry/ConformallyFlat.lean`, `RegistrationHeat/WitnessFrame.lean`.

D¹⁰ derived `δA` from the light rays of one metric, `e^{2x⁰} η`. For a general metric it left two gaps: the equilibrium congruences (`EquilibriumCongruences`, a NAMED HYPOTHESIS) and the field region (`FieldDiffGeom` existed only for that one metric). `x⁰` and the affine parameter `λ` of a ray are labels, as in D¹⁰.

**Answers.**

1. **Every metric `e^{2φ} η`, exactly.** For every metric given in the chart as `g = e^{2φ} η` with smooth `φ` on all of `ℝᵈ`, an exact equilibrium null congruence is constructed at every point and for every null direction: null and affinely geodesic on a neighbourhood of the point, with zero expansion, shear and twist there. For this class `EquilibriumCongruences` is a theorem. The metric has a field region whose `R` is its own Ricci tensor in the frame `e^{−φ} ∂_a`, with Bianchi from the metric. On it, Clausius with `δA` read from these light rays at every point and null frame direction holds exactly when Einstein's equation holds with some `Λ` (`conformal_clausius_iff_einstein`). The registration capstones hold over it under strict null convergence (`capstone_conformal`), and that hypothesis holds for `φ = x⁰` (`capstone_conformal_x0`).
2. **Every metric, to first order in the congruence.** For every `Geometry.Metric`, at every point and for every nonzero null `u`, there is a congruence that is null and affinely geodesic to first order at the point, with zero optical map there (`jetCongruence`). The proof of Raychaudhuri focusing uses exactly these conditions, so `dθ/dλ(p) = −R_{ab} u^a u^b` holds for it (`raychaudhuri_focusing_jet`). Two such congruences at `(p, u)` have the same focusing rate, and an exact light-ray congruence, where one exists, has that rate too (`focusing_independent`, `focusing_exact_eq_jet`). The rate is fixed by the metric at `p`. The congruence is exactly null and geodesic only to first order: an exact one for an arbitrary metric is NOT SHOWN, and `EquilibriumCongruences` remains the named hypothesis for that case. Route (i) of the brief, a quadratic phase in normal coordinates, also gives only a first-order congruence: a quadratic `S` makes `g^{ab} ∂_a S ∂_b S` vanish with its first derivatives at `p`, not on a neighbourhood (a remark; no theorem states it). The construction here works in the given chart and needs no change of chart.
3. **A field region for every metric with an orthonormal frame field** (`FrameRegion.geom`). `div` and `extDeriv` are the Levi-Civita divergence and the real differential, in frame components. Metric compatibility, the contracted Bianchi identity (`Geometry.contracted_bianchi_chart`) and connectedness are proved from the metric. With it, `frame_clausius_iff_einstein`: for every metric on `ℝᵈ` with an orthonormal frame field, and every smooth conserved symmetric `T̂`, Clausius with `δA = −c dθ/dλ` along first-order equilibrium congruences at every point and null frame direction ⇔ `R̂ − ½ (tr R̂) η + Λ η = (2π/ħη) T̂` for some `Λ`, with `R̂` the metric's own Ricci tensor. `capstone_frame` and `capstone_frame_covariant` state the registration capstones over it.
4. **What generality the statement now has.** "Einstein's equation ⇔ the Clausius/registration balance with the area change taken from the metric's own light rays" is proved:
   * for **every metric of the form `e^{2φ} η`** in the given chart, `φ` smooth on all of `ℝᵈ`, with exact light rays. A metric that is conformally flat only locally, or only after a change of chart, is not covered.
   * For **all smooth metrics on the chart `ℝᵈ` that carry an orthonormal frame field**, the light-ray statement is NOT SHOWN. What is proved is the same equivalence with `δA` read from congruences that are null and geodesic to first order at each point (`frame_clausius_iff_einstein`). Their `δA` equals the light-ray `δA` wherever an exact congruence exists (`focusing_exact_eq_jet`); for these metrics that equivalence has the same content as Clausius with `δA = c k·R̂ k`.
   What is still chosen: the constant `c` (the pencil weight, `L²/2` for `λ ∈ [−L, 0]`); the order (first order in `λ`, the integral of `θ(p) + λ dθ/dλ(p)`); the frame field for a general metric (constructed for conformally flat metrics); the matter `T̂` (supplied conserved; in the capstones defined from `R̂`, so the field equation holds by construction and what the capstones show is that the registration hypotheses are inhabited together with it); and, for the capstones, strict null convergence. The chart is all of `ℝᵈ`, because `Geometry.Metric` is a metric on the whole chart.

### THEOREM (D¹³)

| Result | Statement |
| --- | --- |
| `FrameRegion.FrameField`, `co_mul_E`, `E_mul_co`, `E_eta_Et` | A smooth `E` with `Eᵀ g E = η` everywhere (NAMED HYPOTHESIS, data). The coframe `Θ = η Eᵀ g` satisfies `ΘE = EΘ = 1`, and `E η Eᵀ = g⁻¹`. |
| `lift_eta`, `metric_compat` | The coordinate tensor of `f η` is `f g`. `divF (f η) = extDerivF f`, from `Geometry.div_scalar_metric`. |
| `Rhat`, `lift_Rhat`, `trace_Rhat`, `bianchi` | `R̂ = Eᵀ Ric(g) E`, whose coordinate tensor is `Ric(g)`. `tr_η R̂` is the scalar curvature. `divF R̂ = ½ extDerivF (tr R̂)`, from `contracted_bianchi_chart`. |
| `connected`, `geom` | Zero frame differential ⇒ constant (`E` invertible, then the mean value theorem). A `FieldDiffGeom (ℝᵈ) d` for any smooth conserved `T̂`. |
| `einsteinT_conserved`, `einsteinGeom`, `quad_einsteinT` | With `T̂ = α⁻¹(R̂ − ½ (tr R̂) η)`, conservation is derived. On the null cone `k·R̂ k = α k·T̂ k`. |
| `JetEquilibrium`, `ChartEquilibrium.toJet` | At `p`: `g(k,k)` and the acceleration vanish with their first derivatives, and the optical map vanishes on the screen. Every exact equilibrium congruence is one. |
| `raychaudhuri_focusing_jet`, `expansion_zero_jet` | `θ(p) = 0`, `dθ/dλ(p) = −R_{ab} u^a u^b`, any metric, any chart. |
| `focusing_independent`, `focusing_exact_eq_jet` | The focusing rate at `(p, u)` is the same for every first-order or exact equilibrium congruence. |
| `jetField`, `jetCongruence`, `jetCongruence_deformation` | For every metric, `p` and null `u ≠ 0`: `k^a = u^a − Γ^a_{ib}(p) u^b y^i + ½ Q^a_{ij} y^i y^j`, with `A^b_j = −Γ^b_{jc}(p) u^c` and `Q^a_{ij} u^i = −u^i(∂_j Γ^a_{ib} u^b + Γ^a_{ib} A^b_j)` at `p`. It is a `JetEquilibrium` whose optical map vanishes at `p`. |
| `jetCongruences`, `jetDeltaA_eq`, `jetHorizon`, `jetField'`, `jet_clausius_iff_einstein` | At every point with a frame: first-order congruences for every null frame direction, `δA = −c dθ/dλ = c û·R̂ û`, the horizon and region built from them, and Clausius ⇔ Einstein over the region. |
| `frame_clausius_iff_einstein`, `frame_clausius_iff_einstein'` | Every metric with a frame field, any choice of first-order congruences (or the constructed ones): Clausius with `δA` from those congruences, on every null frame direction, ⇔ Einstein for the metric's Ricci tensor. |
| `ConformallyFlat.metric`, `gamma_eq` | `g = e^{2φ} η` for any smooth `φ`. `Γ^a_{bc} = δ^a_b ∂_c φ + δ^a_c ∂_b φ − η_{bc} η^{aa} ∂_a φ`, computed from `Geometry.gamma`. |
| `ev_deformation`, `ev_acceleration`, `ev_tangentSquare`, `null_geodesic_of_null_function` | For `k = e^{−2φ} ℓ`, the velocity gradient, acceleration and norm. If `η(df, df) = 0` near `p`, then `k = e^{−2φ} η^{-1} df` is null and affinely geodesic for `g` near `p`. |
| `Nw`, `sw`, `s_germ`, `s_first_at`, `s_second_at`, `s_grad_germ`, `wave_null` | `s = N/(1 + √(1 + κN))` with `N = 2m·ȳ + κ|ȳ|²`. Near `p`, `2s + κs² = N`, so `|∇s| = 1` and `f = −λ(x⁰ + s)` is null. At `p`, `∇s = m` and `∂_i∂_j s = κ(δ_{ij} − m_i m_j)` on spatial indices. One formula covers spherical (`κ ≠ 0`) and plane (`κ = 0`) wavefronts. |
| `cong_tangent`, `cong_screen` | With `κ = (∂φ(p)·û)/û⁰`: the tangent is `e^{−φ(p)} û`, and `B v = (κ v⁰ − ∂φ(p)·v) k(p)` for every `v ⊥_η û`. Expansion, shear and twist vanish. |
| `frameField`, `congruences`, `deltaA_from_congruence`, `expansion_at` | `e^{−φ} ∂_a` is an orthonormal frame field. `EquilibriumCongruences (metric φ) x _` at every `x`. `−c dθ/dλ = c û·R̂ û` and `θ = 0` there. |
| `conformal_clausius_iff_einstein` | Every metric `e^{2φ} η` (smooth `φ` on `ℝᵈ`): Clausius with `δA` from its exact light rays, on every null frame direction, ⇔ Einstein's equation with some `Λ`. |
| `capstone_frame`, `capstone_frame_covariant`, `capstone_conformal` | The D⁸/D¹⁰ capstone conclusions (whole-emitter or covariant counts, saturated merge-free cuts, balance, positive bits, Einstein's equation with coupling `2π/(ħσ ln 2)`) over any metric with a frame field and over every metric `e^{2φ} η`, under strict null convergence. `T̂` is defined from `R̂`, so the field equation holds by construction; the content is that the registration hypotheses are inhabited together. |
| `metric_x0_eq`, `Rhat_x0`, `strictNullConvergence_x0`, `capstone_conformal_x0` | For `φ = x⁰` the metric is that of `ConformalFRW`, the hypothesis holds, and `capstone_conformal` is inhabited. |

### Named hypotheses (D¹³)

| Name | Where | Status |
| --- | --- | --- |
| `EquilibriumCongruences` (exact) | general metric | still a hypothesis. A THEOREM for every conformally flat metric (`ConformallyFlat.congruences`). For every metric the first-order version is a THEOREM (`jetCongruences`). |
| `FrameRegion.FrameField` | general metric | NAMED HYPOTHESIS (data). Constructed for every conformally flat metric (`ConformallyFlat.frameField`), and in D¹⁴ for every metric in `TimeSplit`. |
| `StrictNullConvergence` | capstones | `k·R̂ k > 0` on the null cone at every point. A THEOREM for `φ = x⁰` (`strictNullConvergence_x0`). |

### NOT SHOWN (D¹³)

* Exact equilibrium null congruences for an arbitrary metric. The obstruction is a local solution of the eikonal equation `g^{ab} ∂_a S ∂_b S = 0` with prescribed second derivatives at `p` (equivalently, the geodesic flow smooth in its initial data), smooth on the chart. It is not formalised in the repository. The nearest true statement is `jetCongruence` with `focusing_exact_eq_jet`: congruences null and geodesic to first order exist, and their focusing rate is the one any exact congruence would have.
* An orthonormal frame field for an arbitrary metric. It is an input of `FrameRegion`, and the signature of the metric is not assumed elsewhere.
* A region on an open subset `U ⊊ ℝᵈ`: `Geometry.Metric` is a metric on the whole chart `ℝᵈ`.
* A closed form of the Ricci tensor of `e^{2φ} η`. `R̂ = Eᵀ Ric(g) E` is computed by `Geometry.ricci` and used as it is.
* The area beyond first order, and `c` from anything, as in D¹⁰.
* The matter from anything upstream of the field equation, as in D⁸.

### Referee objections (D¹³)

1. **A first-order congruence is not a congruence of light rays** (referee). Correct, and the theorems say so: `jetCongruence` is null and geodesic to first order at `p` only. What is proved is that `dθ/dλ(p)` depends only on those first-order conditions (`raychaudhuri_focusing_jet`), so every exact congruence through `(p, u)` has the same rate (`focusing_exact_eq_jet`). For conformally flat metrics the rays are exact.
2. **The frame field is assumed** (referee). Correct for a general metric. It is constructed for every conformally flat metric. The pointwise focusing statements need only a frame at the point (`PointFrame`); the field region needs the frame field.
3. **Conformally flat is a small class** (referee). In `d = 4` it contains every spatially flat FRW metric written in conformal coordinates whose scale factor is smooth and positive for every value of the conformal label (COMPARISON, textbook). In every `d` it contains every metric `e^{2φ} η` with smooth `φ`. It excludes every metric not of the form `e^{2φ} η` in the given chart (in `d ≥ 4`, every metric with nonzero Weyl tensor); for those, exact rays are NOT SHOWN.

## D¹⁴. The frame field from the metric: smooth Gram–Schmidt, and a metric outside `e^{2φ} η` with every capstone hypothesis proved

Lean: `Geometry/FrameGramSchmidt.lean`, `Geometry/StaticRicci.lean`, `RegistrationHeat/WitnessSplit.lean`.

D¹³ proved Clausius ⇔ Einstein (`frame_clausius_iff_einstein`) and the capstones (`capstone_frame`) for any `Geometry.Metric` given together with an orthonormal frame field `FrameRegion.FrameField`, and constructed the frame field only for `e^{2φ} η`. Here the frame field is built from the metric's components for an open class of metrics, and the two results are restated with no frame in their hypotheses. `x⁰` is a coordinate label, as in D¹⁰ and D¹³.

**Answers.**

1. **The class** (`TimeSplit`, on `ℝ^{n+1}`), as inequalities on the components at every point: `g₀₀ < 0` (`∂₀` is `g`-timelike), and `∑_{k,l ≥ 1} v_k (g_{kl} − g_{k0} g_{0l}/g₀₀) v_l > 0` for every nonzero `v` on the directions `∂₁, …, ∂ₙ` (the Schur complement of `g₀₀` is positive definite). Every metric with `g₀₀ < 0` and positive definite block `g_{kl}` (`k, l ≥ 1`) is in it (`TimeSplit.of_spatial`: the Schur complement is `g_{kl} + b_k b_l/|g₀₀|`), and so is every diagonal metric `diag(−e^{2f₀}, e^{2f₁}, …, e^{2f_n})` with smooth `f_a` (`diag_timeSplit`). Remark (arithmetic, no theorem states it): the class is larger than the first, for example `g₀₀ = −1, g₀₁ = 2, g₁₁ = −1` has Schur complement `3 > 0` while `g₁₁ < 0`.
2. **The frame field is a construction** (`FrameGramSchmidt.frameField`), chosen from an existence theorem proved by Gram–Schmidt on `∂₀, ∂₁, …` in that order (the Lean statement records existence, not that the chosen frame is the Gram–Schmidt one): the first frame vector is `∂₀/√(−g₀₀)`; the others are a frame of the Schur complement, shifted to indices `≥ 1`, minus their `g`-projection on `∂₀` (`stepMat`). The algebra of one step is `step_apply`: `Lᵀ h L = diag(sign h₀₀, L'ᵀ S L')`. Smoothness on all of `ℝ^{n+1}` is proved from the smoothness of the components: division by the nowhere-zero `g₀₀` and `1/√` of a positive smooth function. Induction on the size gives a smooth Cholesky frame `Lᵀ h L = 1` for every smooth family of symmetric positive definite matrices on a normed space (`cholesky`); one Lorentzian step gives `Lᵀ g L = η` (`lorentz`). No hypothesis beyond the class is used.
3. **Clausius ⇔ Einstein with no frame anywhere** (`split_clausius_iff_einstein`). For every metric in `TimeSplit` with `n + 1 ≥ 3`, and every symmetric coordinate tensor `T` (smooth components) with `∇^a T_{ab} = 0`: Clausius `(κc) T(v, v) = (ħκ/2π) η (−c dθ/dλ)`, with `θ` the expansion of the first-order equilibrium congruence `jetCongruence` of `v`, for every nonzero `g`-null coordinate vector `v` at every point, holds exactly when `Ric − ½ R g + Λ g = (2π/ħη) T` for some `Λ`. Every object in the statement is a coordinate object of the metric. The same holds for any metric with any frame field (`coord_clausius_iff_einstein`); the frame enters only the proof, through `einstein_frame_iff` (the field equation in the frame is the field equation in coordinates) and the bijection `k ↦ E k` between `η`-null and `g`-null vectors. As in D¹³, `δA` is read from congruences null and geodesic to first order at the point; exact light rays are still proved only for `e^{2φ} η`.
4. **Strict null convergence is a property of the metric** (`strictNullConvergence_iff`): for any frame field, the frame hypothesis `StrictNullConvergence F` of D¹³ is equivalent to `NullConvergence m`: `Ric(v, v) > 0` for every nonzero `g`-null `v`. `capstone_split`: for every metric in `TimeSplit` with `NullConvergence`, the conclusions of `capstone_frame` hold over its Gram–Schmidt frame.
5. **A metric not of the form `e^{2φ} η` with every capstone hypothesis proved.** `g = −e^{|x|²} (dx⁰)² + ∑_{i≥1} (dx^i)²`, `|x|²` the coordinate radius squared on `x¹, …, xⁿ` (`staticMetric`). Its components do not depend on `x⁰`. It is in `TimeSplit` (`static_timeSplit`) and, for `n ≥ 1`, is not `e^{2φ} η` in the chart for any smooth `φ` (`static_not_conformal`: at `x¹ = 1`, `g₀₀ = −e` while `g₁₁ = 1`). Its Christoffel symbols and Ricci tensor are computed from `Geometry.gamma` and `Geometry.ricci` for every `U` with `∂₀U = 0` and metric `−e^{2U} (dx⁰)² + |dx|²` (`StaticRicci.ev_gamma`, `ricci_eq`): `R_{bt} = δ_{b0} δ_{t0} e^{2U} (ΔU + |∇U|²) − ∂_b∂_t U − ∂_b U ∂_t U` (with `N = e^U`: `R₀₀ = N ΔN`, `R_{ij} = −∂_i∂_j N/N`). For `U = ½|x|²` and every null `v`, `Ric(v, v) ≥ (n − 1) |v_s|²` with `v_s = (v¹, …, vⁿ)` (`static_ricci_null`, by Cauchy–Schwarz on the `−(v_s·x)²` term), so strict null convergence holds for `n ≥ 2` (`static_null_pos`). Hence `capstone_static_holds`: for every `MetricData` on `ℝ^{n+1}` (`n + 1 ≥ 3`) the registration conclusions of the capstone (reversibility, saturation, merge-freeness, balance, positive bits, Einstein's equation) hold over this metric with no hypothesis left. As in D¹³, the capstone's matter is `T̂ = α⁻¹ (R̂ − ½ (tr R̂) η)`, defined from `R̂`, so the field equation holds there by construction; what is shown is that all the registration hypotheses are inhabited together with it, now for a metric outside the conformally flat class.

### THEOREM (D¹⁴)

| Result | Statement |
| --- | --- |
| `schur`, `stepMat`, `step_apply` | For symmetric `h` with `h₀₀ ≠ 0` and `s² h₀₀ = ε`: `Lᵀ h L` is `ε` at `(0,0)`, zero on the rest of row and column `0`, and `L'ᵀ S L'` on indices `≥ 1`, with `S = H − b bᵀ/h₀₀`. |
| `qf_schur`, `qf_cons`, `schur_pos_of_pos`, `schur_pos_of_neg` | `vᵀ S v = vᵀ H v − (b·v)²/h₀₀`; positive definite `h` has `h₀₀ > 0` and positive definite `S`; `h₀₀ < 0` with positive definite `H` gives positive definite `S`. |
| `cholesky` | Every smooth family of symmetric positive definite `n × n` matrices on a normed space has a smooth `L` with `Lᵀ h L = 1`. |
| `lorentz` | Every smooth symmetric family with `h₀₀ < 0` and positive definite Schur complement has a smooth `L` with `Lᵀ h L = η`. |
| `TimeSplit`, `TimeSplit.of_spatial`, `frameField` | The class; it contains `g₀₀ < 0` with positive definite block `g_{kl}` (`k, l ≥ 1`); a `FrameRegion.FrameField` for every metric in it, chosen from `lorentz`. |
| `conj_inj`, `frameT`, `frameT_div`, `frameT_symm`, `einstein_frame_iff` | `Eᵀ A E = Eᵀ B E ⇒ A = B`; the frame components `Eᵀ T E` of a conserved symmetric coordinate tensor are smooth, conserved (`divF = 0`) and symmetric; `R̂ − ½ (tr R̂) η + Λη = α Eᵀ T E` at `x` ⇔ `Ric − ½ R g + Λ g = α T` at `x`. |
| `coord_clausius_iff_einstein` | Any metric with a frame field, `d ≥ 3`: Clausius on every nonzero `g`-null `v` along `jetCongruence` ⇔ `Ric − ½ R g + Λ g = (2π/ħη) T` for some `Λ`, everything in coordinates. |
| `split_clausius_iff_einstein` | The same for every metric in `TimeSplit`, no frame supplied. |
| `diagMetric`, `diagMetric_const`, `diag_not_conformal`, `diag_timeSplit`, `diagFrame` | `diag(−e^{2f₀}, e^{2f₁}, …)`; with all `f_a = φ` it is `e^{2φ} η` (`rfl`); with `f₀(x) ≠ f_i(x)` at one point, `i ≠ 0`, it is not `e^{2φ} η` for any `φ`; it is in `TimeSplit`. |
| `staticMetric`, `static_timeSplit`, `static_not_conformal` | `−e^{|x|²} (dx⁰)² + |dx|²` is in `TimeSplit` and, for `n ≥ 1`, not `e^{2φ} η`. |
| `StaticRicci.ev_gamma`, `gamma_eq`, `D_gamma`, `ricci_eq` | For `−e^{2U} (dx⁰)² + |dx|²` with `∂₀U = 0`: `Γ^a_{bc} = δ_{a0} δ_{b0} ∂_c U + δ_{a0} δ_{c0} ∂_b U + δ_{b0} δ_{c0} e^{2U} ∂_a U`, and the Ricci tensor above. |
| `static_form`, `static_ricci_null`, `static_null_pos` (`n ≥ 2` for strictness) | For `U = ½|x|²`: `g(v, v) = −e^{|x|²} (v⁰)² + |v_s|²`; on the null cone `Ric(v, v) ≥ (n − 1)|v_s|²`; for `n ≥ 2`, `Ric(v, v) > 0` for every nonzero null `v`. |
| `NullConvergence`, `strictNullConvergence_iff`, `nullConvergence_x0` | `Ric(v, v) > 0` on nonzero `g`-null `v` (NAMED HYPOTHESIS); equivalent to `StrictNullConvergence F` for every frame field `F`; it holds for `e^{2x⁰} η`, `d ≥ 3`. |
| `capstone_split`, `capstone_static`, `nullConvergence_static`, `capstone_static_holds` | The capstone conclusions for every metric in `TimeSplit` under `NullConvergence`; for `staticMetric` `NullConvergence` is a theorem, so the capstone holds with no hypothesis. |

### Named hypotheses (D¹⁴)

| Name | Where | Status |
| --- | --- | --- |
| `FrameRegion.FrameField` | general metric | A CONSTRUCTION for every metric in `TimeSplit` (`FrameGramSchmidt.frameField`), and for `e^{2φ} η` (D¹³). Still data for a metric outside `TimeSplit`. |
| `NullConvergence` | `capstone_split` | `Ric(v, v) > 0` on the null cone. A THEOREM for `−e^{|x|²} (dx⁰)² + |dx|²` with `n ≥ 2` (`nullConvergence_static`) and for `e^{2x⁰} η` (`nullConvergence_x0`). |
| `EquilibriumCongruences` (exact) | general metric | Unchanged from D¹³: a THEOREM for `e^{2φ} η`; for every other metric, including every metric in `TimeSplit` not of that form, only the first-order version is a THEOREM. |

### NOT SHOWN (D¹⁴)

* A frame field for a metric outside `TimeSplit`, for example a Lorentzian metric with `g₀₀ ≥ 0` somewhere (where `∂₀` is not timelike). Gram–Schmidt in another coordinate order, or after a change of chart, is not formalised. That the Schur condition is equivalent to "Lorentzian with `g₀₀ < 0`" is not proved here.
* Exact light-ray congruences for `staticMetric`, or for any metric in `TimeSplit` not of the form `e^{2φ} η`: the obstruction of D¹³ (a local eikonal solution with prescribed second derivatives) is unchanged. `δA` for these metrics is read from first-order congruences, whose focusing rate equals that of any exact congruence (`focusing_exact_eq_jet`).
* That `staticMetric` is not conformally flat after a change of chart (its Weyl tensor is not computed). What is proved is that it is not of the form `e^{2φ} η` in the given chart, which is the class of D¹³.
* `NullConvergence` for metrics in `TimeSplit` other than `staticMetric` and `e^{2x⁰} η`.
* A frame field or region on an open `U ⊊ ℝᵈ`, as in D¹³.

### Referee objections (D¹⁴)

1. **`TimeSplit` depends on the chart** (referee). Correct: it is stated on the components in the given chart, as the brief asks. A metric outside it may enter it after a change of chart; that is not formalised.
2. **The example was chosen to make the capstone hold** (referee). It was chosen to have every hypothesis checkable, and they are all proved from `Geometry.ricci`. What it shows is that the registration capstones are inhabited for a metric outside the conformally flat class of D¹³; it is not a claim about which metrics occur.
3. **The capstone matter is read off from the field equation** (referee). Correct, as in D⁸ and D¹³. `split_clausius_iff_einstein` is the statement with arbitrary conserved matter `T`.
## D¹⁵. The horizon's cut as a cut of the record whose dimension is derived

Lean: `RegistrationHeat/RecordGeometry.lean`.

The question (author, 18 December 2026, on `CellsAreRegistrars` being the one statement still assumed): why a three-dimensional geometry? `CancellationMeet` derives the record's dimension: a record that cannot cancel does `n^m` registrations, packs them at unit speed in `D` dimensions into `V = n^{mD/(D+1)}` cells with crossing time `T = V^{1/D} = n^{m/(D+1)}`, and has the whole's count `n^w` exactly when `D = w/(m − w)`, which is `3` at `m = 3`, `w = 9/4` (`coincidence_iff_dim`). D⁵ (f) took the record's `n` to be the linear size of the horizon's cut. By the packing law the linear size is the crossing time `T`, not `n`. This section builds the smallest lattice model of a `D`-dimensional unit-speed record, counts what its cut holds and what crosses it, and puts the counts into the vocabulary of `ArrivalBalance`.

A step is the record's own count: one registration per cell per step. `T` is the number of those steps a signal needs to cross the record. It is not a background time.

**Verdicts.**
1. **What crosses a cut.** Per step, at most one registration crosses each cell of the cut, so at most `T^{D−1}` cross. Over a crossing time at most `T^D = V` cross. A record sweeping across the cut attains both bounds exactly: one crossing per cut cell per step for `T` steps, and each registration crosses once. These are theorems at every `D`.
2. **D⁵ with the linear size `T`.** The cut has `T^{D−1} = n^{m(D−1)/(D+1)}` cells: `n^{3/2}` at `m = D = 3`, not `n²`. A cut of `n²` cells is a five-dimensional record (`cutExp_three_eq_two_iff`). Registrations held against cut cells: `V = A^{D/(D−1)}`, so `A^{3/2}` at `D = 3`. That is not an area law in any dimension `D > 1`, and on a local horizon it forces `δA = 0` (the D⁵ obstruction, with exponent `D/(D−1)` in place of `9/8`). Registrations crossing per step against cut cells: one per cell, an area law with constant `1`, in every dimension. Neither count selects `D`.
3. **`CellsAreRegistrars` is not a theorem of the lattice record.** "Each cut cell is crossed once per step" says the crossings per step equal the registrars the cut *holds*. `CellsAreRegistrars` says the crossings over a pencil equal the registrars the cut *gains*. A cut of fixed size gains nothing. As a `CrossSection` it exists only where `δA = 0` on the cone, and it misses the sweep's `T^D` crossings by all of them. A cut that gains one registrar per cell per step doubles at every step. The identification of the record's crossings with the cross-section's registrars is a named hypothesis, `CrossingsAreRegistrars`. Given the heat law, holding it for some crossing count is **equivalent** to the balance and to `CellsAreRegistrars C L.arrivals`. It restates the hypothesis; it does not replace it.
4. **The horizon side selects no dimension.** The `t²` in `quadratic_bounded_vanish` is the degree of the quadratic forms `δA = c k·Rk` and `δQ = κc k·Tk` in the generator `k`. It is the same in every dimension. It is not the scaling of a two-dimensional cut. The balance, `CellsAreRegistrars` and Einstein's equation are inhabited in every spacetime dimension `d ≥ 3` (`arrival_inhabited`, which takes any such `d`). Under an added reading, "the ray parameter is the record's linear size", the cut's cells `T^{D−1}` are quadratic along the ray exactly when `D = 3`. The crossings over a crossing time, `T^D`, are quadratic exactly when `D = 2`. No `D` makes both quadratic. So `D = 3` comes from the record side (`coincidence_iff_dim`) and from nowhere on the horizon side.
5. **σ.** One registrar per cell of side `a` gives `σ = 1/a²` and `G_N = a²/(4ħ ln 2)`. With cells of unit size in units of the step at unit speed, `σ = 1` and `G_N = 1/(4ħ ln 2)` in those units. Matching Newton's constant needs `a = 2 √(ħ G ln 2) = 2 √(ln 2) ℓ_P ≈ 1.67 ℓ_P` (with `c = 1`). That is a step of about `1.67` Planck times, and it is supplied, not derived.

### (a) The lattice record and its cut

Cells `Fin D → Fin T`. For crossings, a site is `ℤ × (Fin e → Fin T)` with `D = e + 1`: a position along the crossing axis and `e` coordinates across it. `UnitSpeed p`: the axis position changes by at most one per step. `OnePerCell S p`: no two signals share a site at any step. `crossings S p j s`: the signals that pass from below `j` to `j` or beyond between steps `s` and `s + 1`.

| Result | Statement | Status |
| --- | --- | --- |
| `card_cell` | A `D`-dimensional record of linear size `T` has `T^D` cells. | THEOREM |
| `card_cut`, `sum_card_cut`, `cut_disjoint` | The cut at one axis position has `T^{D−1}` cells. The `T` cuts are disjoint and hold `T^D` cells together. | THEOREM |
| `UnitSpeed.lands` | A unit-speed signal that passes the cut at `j` is on the cut at the next step. | THEOREM |
| `crossingsAt_le_one`, `crossings_eq_sum` | With unit speed and one registration per cell per step, each cut cell is crossed at most once per step; the crossings are the sum over cut cells. | THEOREM |
| `crossings_le` | At most `T^{D−1}` registrations cross the cut per step. | THEOREM |
| `crossings_window_le`, `crossings_crossingTime_le` | At most `n T^{D−1}` over `n` steps; at most `T^D = V` over a crossing time. | THEOREM |
| `sweep`, `sweep_unitSpeed`, `sweep_onePerCell` | The record's `T^D` cells, cell `(a, y)` at axis position `a + s` at step `s`: unit speed, one per cell. | Definition, THEOREM |
| `sweep_crosses_iff`, `sweep_crosses_once` | Cell `(a, y)` crosses the cut at `T` exactly at step `T − 1 − a`, and at no other step. | THEOREM |
| `sweep_one_per_cell`, `sweep_crossings` | For each of the first `T` steps, exactly one crossing into each cut cell: `T^{D−1}` per step. None afterwards. | THEOREM |
| `sweep_per_cell_total` | Each cut cell is crossed exactly `T` times in one crossing time. | THEOREM |
| `sweep_total` | `T^D` registrations cross in one crossing time: every cell of the record, once. | THEOREM |
| `sweep_saturates_packing` | `V = T^D` cells crossing in `T` steps saturate the `D`-dimensional packing law (`MeshBridge.SaturatesPacking`). | THEOREM |

`MeshBridge`'s mesh is three-dimensional (`Coord3D`), and its packing law is real analysis with no lattice. So the `D`-dimensional lattice is built here. It is the smallest model with cells, one registration per cell per step, and signals moving one cell per step.

At `D = 3` and `T = n^{3/4}`, each cut cell is crossed `n^{3/4}` times in one crossing time. That is the count of ticks between the whole's `n^{9/4}` and the record's `n³`.

### (b) The exponents: D⁵ redone with the linear size `T`

| Result | Statement | Status |
| --- | --- | --- |
| `cutExp`, `cut_rpow` | `(n^{m/(D+1)})^{D−1} = n^{m(D−1)/(D+1)}`. | Definition, THEOREM |
| `cutExp_three_three` | At `m = D = 3`: crossing time `n^{3/4}`, cut `n^{3/2}`. | THEOREM |
| `cutExp_three_eq_two_iff` | With `m = 3`, the cut has `n²` cells exactly when `D = 5`. | THEOREM |
| `cutExp_add_timeExp` | Cut cells times crossing time is the volume: `m(D−1)/(D+1) + m/(D+1) = mD/(D+1)`. | THEOREM |
| `crossingTime_flux_eq_whole_iff` | The crossings through one cut over one crossing time are `n^w` exactly when `w < m` and `D = w/(m − w)`. | THEOREM |
| `volume_eq_cut_pow`, `volume_rpow_cut` | `V = A^{D/(D−1)}` for `D > 1`. | THEOREM |
| `record_not_area_law` | For every `D > 1`, no `σ` makes `A^{D/(D−1)} = σ A` for all `A > 0`. | THEOREM |
| `record_law_vanish` | With the heat law, bits `= b · gained^{D/(D−1)}` on every null pencil with `δA ≥ 0` forces `δA = 0` there. | THEOREM (obstruction) |

| Count against cut cells `A = T^{D−1}` | Law | `D` selected |
| --- | --- | --- |
| Registrations held, `V = T^D` | `A^{D/(D−1)}` (`A^{3/2}` at `D = 3`); not an area law, forces `δA = 0` on a horizon | none: fails at every `D > 1` |
| Crossings per step | `≤ A`, `= A` at saturation | none: holds at every `D` |
| Crossings over one crossing time | `≤ A T = V`, `= V` at saturation | `D = w/(m − w)` if this is to be the whole's count; that is `coincidence_iff_dim` again |
| D⁵'s I1: one job, `n² = A` | `A^{9/8}` | the cut of a `D = 5` record at `m = 3`, not of the `D = 3` record |

### (c) In the vocabulary of `ArrivalBalance`

| Result | Statement | Status |
| --- | --- | --- |
| `nat_within_one_iff` | Two whole numbers within less than one are equal. | THEOREM |
| `fixedCut`, `fixed_gained_zero` | The cut of a record of fixed size as `CrossSection.lattice` (constant sites): it gains no registrar on any pencil. | Definition, THEOREM |
| `fixed_area_change_iff`, `fixed_deltaA_zero` | Its `area_change` field holds exactly when `δA = 0` on every null generator. | THEOREM (obstruction) |
| `fixed_cells_iff` | `CellsAreRegistrars (fixedCut …) c` holds exactly when `c = 0` on the cone. | THEOREM |
| `fixed_misses_sweep` | On every pencil the fixed cut misses the sweep's crossings over one crossing time by exactly `T^D`, so not to within one for `T ≥ 1`. | THEOREM (counterexample) |
| `fixed_balance_iff` | Against a fixed cut the balance holds exactly when no bit crosses any null pencil. | THEOREM |
| `gain_eq_cells_iff_doubling` | A cut of `A s` cells that gains `A s` registrars at every step (one per cell, the saturated crossing count) satisfies `A s = 2^s A 0`, and conversely. | THEOREM |
| `bounded_doubling_zero` | A bounded cut that doubles at every step is empty. | THEOREM |
| `CrossingsAreRegistrars L C X` | The cross-section gains the record's crossing count `X` to within one registrar, and `X` is the arrivals to within a bounded number along every null ray. | NAMED HYPOTHESIS |
| `balance_of_crossings`, `crossings_of_balance`, `exists_crossings_iff_balance` | With the heat law: `CrossingsAreRegistrars L C X` for some `X` ⇔ the balance. | THEOREM |
| `crossings_iff_cells`, `crossings_arrivals_iff_cells` | ⇔ `CellsAreRegistrars C L.arrivals`. With `X` the arrivals the two are the same statement. | THEOREM |
| `lattice_grows_along_ray`, `lattice_record_grows_along_ray` | If the arrivals of the pencil of `t k` are crossings of a unit-speed, one-per-cell record with `(T t)^{D−1}` cut cells over `n t` steps, then `n t · (T t)^{D−1} > t² bits k − 1`. | THEOREM |
| `einstein_of_crossings` | `d ≥ 3`, `SpacetimeHorizonField`, reversible `LostRegistrars`, a `CrossSection` at one `σ`, and `CrossingsAreRegistrars` at every point: Einstein's equation with coupling `2π/(ħ σ ln 2)`. | THEOREM |

**The exact mismatch.** The lattice record's identity is a flux through a cut: crossings per step equal the cut's cells. `CrossSection.gained` is an area *change*, `σ δA`. Read as a gain, the flux identity says the cut's area grows by its own size at every step (`gain_eq_cells_iff_doubling`). A record of fixed linear size has a fixed cut, so it gains nothing and balances only where nothing crosses (`fixed_balance_iff`). The nearest true statement is the flux bound (`crossings_le`, attained by `sweep_one_per_cell`), together with what it implies on a ray (`lattice_record_grows_along_ray`). Whatever carries a ray's arrivals across a lattice cut must have steps × cut cells growing at least as `t²` along the ray.

The null cone is not the obstruction. `CrossSection` takes `area`, `held` and `start`/`stop` as functions of the generator. A lattice of sites per pencil fits it (`CrossSection.lattice`), with `δA` the real quadratic form of `HorizonGeometry`. The obstruction is held against gained, and it holds on a single pencil.

**Replaced or restated.** Restated. `CrossingsAreRegistrars` is the weakest form of the identification that gives the balance: for some count `X`, gained ≈ `X` to within one, and `X` ≈ arrivals to within a bounded number per ray. Given the heat law, holding it for some `X` is equivalent to `CellsAreRegistrars C L.arrivals` (`crossings_iff_cells`). It is neither weaker nor stronger. The lattice adds a constraint on `X` (at most steps × cut cells, attained by the sweep). It adds nothing to the gain.

The inputs of `einstein_of_crossings`, all still in place: `d ≥ 3`; `SpacetimeHorizonField`, NAMED and inhabited (D⁶, D⁸, D¹⁰, D¹³); `LostRegistrars.flux_is_lost_heat`, NAMED, with emitters at `T_U`, `k_B = 1`, reversible; `CrossSection.density` and `area_change`, NAMED, with one `σ` as an input; `CrossingsAreRegistrars` (≡ `CellsAreRegistrars`), NAMED. The presentation of arrivals as whole ticks in the order of the label is D¹¹'s named choice; it enters through `LostRegistrars.arrivals`.

### (d) The dimension, from the horizon side

| Result | Statement | Status |
| --- | --- | --- |
| `horizon_quadratic_every_dim` | For every `d`, along every null ray the lost bits, the gain and `δA` scale as `t²`. | THEOREM |
| `pow_quadratic_iff` | For `b ≠ 0`, `b t^e = t² b` for all `t > 0` exactly when `e = 2`. | THEOREM |
| `cut_quadratic_iff` | Reading "ray parameter = linear size": cut cells `b T^{D−1}` are quadratic along the ray exactly when `D = 3`. | THEOREM (under the reading) |
| `crossingTime_quadratic_iff` | Same reading: crossings over a crossing time `b T^D` are quadratic exactly when `D = 2`. | THEOREM (under the reading) |
| `cut_and_crossingTime_not_both` | No `D` makes both quadratic. | THEOREM |

The `t²` has one source: the bits and the gain are values of quadratic forms in `k` (`deltaA_smul`, `LostRegistrars.bits_smul`). The dimension of the cut enters both through the shared pencil weight `c = ∫(−λ) dλ dA` of `HorizonGeometry`, and it cancels from the balance. So `quadratic_bounded_vanish`, `count_balance_iff`, `balance_iff_bounded_mismatch` and `einstein_iff_bounded_mismatch` hold for every `d`, and `arrival_inhabited` inhabits them for every `d ≥ 3`. The balance is consistent in every dimension. It does not select one.

The reading "ray parameter = linear size" is not in the model. Under it, the horizon's `t²` matches the cut's cells at `D = 3` and the crossings over a crossing time at `D = 2`. Which count is the pencil's lost count depends on the pencil's interval: one step, or one crossing time. The library leaves that interval free (`LostRegistrars.start`, `stop`).

One dimensional fact holds exactly without the reading. The cut of a `D`-dimensional record has dimension `D − 1`, and a horizon cross-section in a `(D + 1)`-dimensional spacetime has dimension `D − 1` too. `CrossSection.lattice` takes area `a²` per site, which is the case `D = 3`. For other `D` the area per site would be `a^{D−1}`, and `G_N` would carry units of length^{D−1}. That general-`D` lattice cross-section is not built.

### (e) σ

| Result | Statement | Status |
| --- | --- | --- |
| `lattice_sigma` | `CrossSection.lattice` with spacing `a` has `σ = 1/a²`. | THEOREM |
| `lattice_newtonG` | `G_N = 1/(4ħσ ln 2) = a²/(4ħ ln 2)`. | THEOREM |
| `unit_newtonG` | Cells of unit side in units of the step at unit speed: `σ = 1`, `G_N = 1/(4ħ ln 2)`. | THEOREM |
| `spacing_of_newtonG` | `G_N = G` exactly when `a = 2 √(ħ G ln 2)`. | THEOREM |

The length to be supplied is the cell side `a`, equivalently the duration of one step at unit speed. `G` fixes it at `2 √(ln 2) ℓ_P`. `couplingConstant_rescale` still applies: only `ħσ` enters, so this is a statement about `a²/ħ`.

### Named hypotheses (D¹⁵)

`CrossingsAreRegistrars` (equal in strength to `CellsAreRegistrars` given the heat law). The reading "ray parameter = linear size" is used only in `cut_quadratic_iff` and `crossingTime_quadratic_iff`, and only as the form of their statements. It is not a hypothesis of any other theorem.

### NOT SHOWN (D¹⁵)

* `CellsAreRegistrars` from the lattice record. It is not a theorem of it, and (c) gives the exact obstruction: flux through a cut against growth of the cut.
* ~~A model in which the cross-section's area grows by the registrations that cross it.~~ D¹⁶: the growing record's cut gains one cell per absorbed registration (`gain_eq`). That its count is the cross-section's `σ δA` is the named `AreaIsCount`, equal in strength to the balance (`cells_iff_area_is_count`).
* That the pencil's interval is one step or one crossing time. Which one decides between `D = 3` and `D = 2` under the linear-size reading.
* A selection of `D = 3` from the horizon side. The record side gives it (`coincidence_iff_dim`).
* The cell side `a`, equivalently the step's duration, and so `σ`.
* A lattice `CrossSection` for record dimension `D ≠ 3` (area `a^{D−1}` per site).

### Referee objections (D¹⁵)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **The sweep is chosen to saturate** (referee). Correct. It shows the flux bound is attained. The bound itself (`crossings_le`) holds for every unit-speed, one-per-cell family.
2. **Unit speed along one axis only** (referee). The bound uses only the axis coordinate. Transverse moves of any size are allowed, and the count does not change.
3. **The doubling theorem is arithmetic** (referee). Correct. It is the per-step identity read as a gain. *My view:* it shows exactly what would be needed for the flux identity to become `CellsAreRegistrars`. The cut would have to gain as many registrars as it has cells at every step. No nonempty cut of bounded size does that (`bounded_doubling_zero`); a cut that does grows as `2^s`.
4. **`CrossingsAreRegistrars` is `CellsAreRegistrars` renamed** (referee). Correct, and proved (`crossings_iff_cells`). It is stated so that the identification the lattice would need is one named hypothesis, and so that its strength can be compared.
## L. Light from the substrate

Lean: `RegistrationHeat/LightSubstrate.lean` (the unmeasured pattern on the prime torus; a whole split by what its record reads; absorption; what arrives), `RegistrationHeat/LightRecord.lean` (timeless ⇒ null as a corollary; the horizon's count; the phase field on the lattice).

Premises 14 and 15 of [ONTOLOGY.md](../ONTOLOGY.md) are the input. Light is defined as they state it: a pattern of the substrate that the main record does not measure. Nothing here starts from a null ray, a metric or a stress tensor; where those appear (§L3, §L4) they are corollaries or COMPARISONS and are labelled. The matter side (premise 16) is the parallel section M and is not built here.

### (a) What light is in the model

* **On the substrate.** The whole is the prime torus with its reversible flow; the record is a finite cut `s`, and registration is the collapse onto `s` (the Haar average over the discarded phases). A pattern `χ_k` is **unmeasured** by the cut when it reaches a prime outside `s` (`Unmeasured`). The collapse annihilates it exactly then (`collapse_eq_zero_iff_unmeasured`); a measured pattern is kept with unit modulus (`norm_collapse_of_measured`). Every observable of the record times an unmeasured pattern collapses to zero (`record_reads_no_light`): the record reads nothing of the pattern, whatever else it reads.
* **On any whole with a finite-cut record.** The record reads the whole through a map `π` onto its read sector (`pull C π`); the unread part of the state is the light. This is the form used for counts and heat.

That light is such a pattern is premise 15, used as a definition. What is derived is what follows from it.

### (b) THEOREM (L1–L2): timeless, unpaid, carried whole, and blind to the record until absorbed

| Result | Statement | Status |
| --- | --- | --- |
| `free_flow_readBy` | Along the free flow two states with the same kept phases keep the same kept phases at every label: the unmeasured phases never enter what the cut reads. | THEOREM |
| `light_phase_carried`, `light_flow_injective` | From every state the pattern's phase advances by `exp(i (b − a) ω_k)` between labels `a` and `b`; the flow is injective. What the pattern carries does not depend on what it passes. | THEOREM |
| `Closed`, `recordAtF_pull` | When the read sector's next state is a function of its present state (`Closed W π TR`), the record's state along every history is the record of the read sector alone. | Definition, THEOREM |
| `light_adds_no_ticks`, `light_adds_no_heat` | With `Closed` and `π` onto, the record's count on the whole is the count of the read sector alone, and so is its Landauer ledger. The unread part adds no tick and no heat. | THEOREM |
| `record_blind_iff` | **The exact condition.** From two states, every record that reads through `π` (any finite memory, any update) keeps the same history ⇔ every Boolean probe record does ⇔ the read sector's history is the same from both. | THEOREM |
| `closed_blind` | `Closed` gives that condition for any two states with the same read part. | THEOREM |
| `skew_snd_injective`, `skew_injective` | In a skew product `(r, l) ↦ (TR r, TL r l)` with every `TL r` injective, the unread part after any number of steps fixes the unread part at the start; with `TR` injective too, the whole loses nothing. | THEOREM |
| `count_zero_iff_no_collapse` | Over a stretch, a cut's count does not advance ⇔ no step of the stretch merges a realised memory state. | THEOREM |
| `unregistered_count_zero`, `unregistered_heat_zero` | A cut that reads a pattern without merging keeps count zero and exports no heat over every stretch. | THEOREM (premise 0 applied to premise 15: restated, not derived) |

On the four parts of the brief: (a) **timeless** is `unregistered_count_zero` and, for the record, `light_adds_no_ticks`; the first restates premises 0 and 15 through `tick_iff_collapse`, the second is derived. (b) **No heat, no clock** is `light_adds_no_heat` and `unregistered_heat_zero`, through `paid_only_registered` (premise 13). (c) **Reversible, arrives whole** is `light_phase_carried`, `light_flow_injective` and `skew_snd_injective`. (d) **Non-interaction** is `record_blind_iff`, with `Closed` as the sufficient condition on the coupling and equality of read histories as the necessary and sufficient one.

### (c) THEOREM (L3): absorption

Absorption is a step at which the read sector takes up the unread part: the unmeasured amplitude becomes part of what the record reads, and the record registers it.

| Result | Statement | Status |
| --- | --- | --- |
| `cutCount_eq_of_reads_agree` | If two wholes give the record the same observations up to step `ka`, their counts agree up to `ka + 1`. With the second whole the one in which the light never reaches the read sector, the record's count up to absorption is the count without the light. | THEOREM |
| `Witness.free`, `Witness.absorb`, `absorb_bijective` | `Ω = Bool × Bool`, read sector the first factor (the registered mode), the second the light. Free whole: the identity. Absorbing whole: the swap, a bijection; the registered mode takes up the light and its old content leaves the record. | Definition, THEOREM |
| `free_count_zero` | In the free whole the overwrite record's count is zero at every step. | THEOREM |
| `counts_agree_until`, `absorb_count_one`, `absorb_count_two` | The two counts agree at steps `0` and `1` (zero); after the absorbing step the absorbing count is one bit. The count advances at absorption and not before. | THEOREM (machine-checked witness) |
| `absorb_heat_ge` | At the absorbing step some realised branch makes every implementing process export at least `k_B T ln 2`; the free record exports nothing over any stretch. | THEOREM |

### (d) What arrives: rate, energy, resonance

| Result | Statement | Status |
| --- | --- | --- |
| `received_over_emitted` | The same `N` cycles over `ΔE` emitter ticks and `ΔA` absorber ticks give received rate / emitted rate `= ΔE / ΔA`. | Arithmetic. The physical input is that the cycles arrive whole (L1–L2). |
| `bitCost_eq_hbar_rate` | The price of one registration is `ħ ln 2 ×` the thermal tick rate. | THEOREM (restatement of `landauer_action`). COMPARISON: `E = ħ ω`, with the registration rate in place of `ω / 2π` and `ln 2` in place of `2π`. |
| `overlap`, `overlap_resonant` | The reading of an arriving pattern `χ_k` by an absorber mode `χ_m`: the mean over labels `[0, T]` of `χ_k · conj χ_m` along the flow. On resonance (`k = m`) it is `1` for every `T > 0`. | Definition, THEOREM |
| `overlap_off_resonance` | Off resonance the frequencies differ (`frequency_injective`: unique factorisation) and `‖overlap‖ ≤ 2 / (|ω_k − ω_m| T)`. | THEOREM |
| `overlap_tendsto` | The long-label limit is `1` on resonance and `0` off it (`flow_orthogonal`). | THEOREM |

READING. "Tends to be absorbed" is the resonance statement: the absorber's mode reads the arriving pattern with weight `1` when their log-frequencies match exactly and with weight falling as `1 / (|Δω| T)` otherwise. Taking the overlap as the absorption amplitude is the modelling step; the theorems are about the overlap.

### (e) Timeless ⇒ null, as a corollary (COMPARISON in the record's kinematics)

INPUT: the record's flat `1+1` kinematics of `RegistrationCoreKinematics`. A uniformly moving pattern is represented there by a worldline `x = x₀ + v t` with `|v| ≤ 1` and own count `inertialCount v`. The bound `|v| ≤ 1` and the form of the count are inputs from that module, not derived from the substrate here.

| Result | Statement | Status |
| --- | --- | --- |
| `timeless_iff_signal_speed` | Over a stretch of positive length such a pattern keeps count zero ⇔ `|v| = 1`. The record's unit signal speed is the speed of what keeps no count. | THEOREM |
| `timeless_iff_null_interval` | Between two of its events its count is zero ⇔ the interval is zero. | THEOREM |
| `doppler_count_ratio` | Emitter at rest, absorber at `v`, cycles exchanged along the record's rays: emitter ticks / absorber ticks between the receptions of two cycles `= (1 − v)/√(1 − v²)`, whose square is `(1 − v)/(1 + v)`. | COMPARISON (relativistic Doppler, as a ratio of two counts) |
| existing: `lightlike_count`, `light_no_shared_clock`, `photon_change_without_ticks` | The converse direction and the clock statements. | THEOREM |

### (f) What light contributes at a horizon

| Result | Statement | Status |
| --- | --- | --- |
| `emitter_not_timeless` | No `Emitter` keeps count zero over every stretch. An unabsorbed pattern is not an emitter of any pencil. | THEOREM |
| `timeless_heat_zero`, `timeless_terms_vanish` | A ledger whose count does not advance exports no heat; in a weighted sum of ledgers' heat the members that keep no count contribute nothing. | THEOREM |
| `streamTensor`, `streamTensor_contract`, `streamTensor_nonneg`, `streamTensor_traceless` | The rank-one form `n (Gk)(Gk)ᵀ`, `n ≥ 0`: `T(k′, k′) = n g(k, k′)² ≥ 0` for every `k′`, and zero Minkowski trace for null `k`. | COMPARISON (the form of the Maxwell plane-wave stress tensor) |

**Answer to the brief's question.** `flux_is_lost_heat` charges the heat of registrations the outside can no longer make, summed over the pencil's emitters. A pattern that crosses unabsorbed is not an emitter and has zero count, so under that hypothesis it adds nothing to `δQ`. The horizon's count of light is therefore the count of light **absorbed beyond the cut**: the registrations of the registrars that take it up, which are lost to the outside like any other. `T(k′, k′) ≥ 0` for that contribution holds because it is a count (`nullEnergy` for the weighted family). The `k ⊗ k` form and tracelessness of a stream's absorption count are NOT SHOWN; the comparison above proves only that the rank-one null form has both properties.

### Named hypotheses (L)

None new. The inputs are premise 15 (as the definition `Unmeasured` and as the choice of `π`), `Closed` (a condition stated in each theorem that uses it, with `record_blind_iff` giving the exact condition), the record's kinematics in (e), the existing `flux_is_lost_heat` in (f), and the overlap as the absorption amplitude in (d).

### (g) The phase field (lattice)

Premise 15 read on phases: only differences of registered phases are registered, so each registered mode's phase origin is unmeasured. On `ℤ^d` with values in any additive commutative group (`ℝ`, or the circle):

| Result | Statement | Status |
| --- | --- | --- |
| `regauge`, `curv` | A change of phase origins `θ` acts on a link field `A` by `A ↦ A + θ(x + e_μ) − θ(x)`; `curv A x μ ν` is the loop phase around a plaquette. | Definition |
| `curv_gauge` | The loop phase does not depend on the phase origins. | THEOREM |
| `curv_pure_gauge` | A link field made only of origin changes has zero loop phase. | THEOREM |
| `cube_identity` | Around every elementary cube the oriented sum of the loop phases of its faces is zero, for every link field: the lattice `dF = 0`. | THEOREM |
| existing: `Clocks.shiftInvariant_iff_factors_through_cycles`, `Clocks.entry_not_shiftInvariant` | On pair data: a function of the pair phases that does not depend on the origins is a function of the loop products; a single pair phase is not. | THEOREM |

READING. The link phase is the phase an unmeasured pattern carries from one registered mode to the next; the loop phase is what the record registers. That identification is a reading: no theorem here builds the links from `LightSubstrate`. `PrimeGauge` and `PrimeTransport` fix one phase convention along each line of prime coordinates and do not supply a link field with curvature, so the lattice statements are proved directly.

### NOT SHOWN (L)

* A dynamics for the absorption step from the oscillators alone. The swap witness shows the count advances by one bit at absorption and not before; that physical absorption is a step of this kind is not derived.
* Why the absorber is matter (premise 16) rather than any registered mode; that is the parallel section M.
* That `|v| ≤ 1` in the record's kinematics follows from the substrate. It is an input of (e).
* The `k ⊗ k` form of a stream's absorption count, and its normalisation against the Maxwell stress tensor.
* The sourced half `d*F = J`. It needs a dynamics for the links; no action is assumed.
* Polarisation, spin 1, why the phase group is `U(1)`.
* Physlib's `Electromagnetism` and Lorentz modules are not used; the comparisons above are self-contained.

### Referee objections (L)

1. **Unabsorbed radiation gravitates** (referee). A radiation-filled universe expands as radiation-dominated whether or not the photons are ever absorbed, and Jacobson's derivation charges `T(k, k)` of the radiation crossing the horizon. Under `flux_is_lost_heat` as stated, light crossing unabsorbed adds nothing to `δQ` (`timeless_terms_vanish`, `emitter_not_timeless`). Either the horizon's ledger must count absorptions anywhere beyond the cut along the generator (so that light that is eventually absorbed is charged when it crosses), or the identification of `δQ` with lost heat fails for radiation. Which one holds is decided in §N(c): with the ledger as stated the pricing fails for radiation (`unabsorbed_flux_fails`); with a ledger that counts absorptions beyond the cut it holds exactly when all of it is absorbed (`flux_iff_absorbed`). *My view:* this is the sharpest place where the programme's horizon ledger and the stock one can differ; it should be settled before the horizon sections are read as covering radiation.
2. **The definition does the work** (referee). `Unmeasured` and the read sector are premise 15 put into a definition. Correct, and labelled. What is not definitional: the exact non-interaction condition (`record_blind_iff`), the invariance of the record's count and heat (`light_adds_no_ticks`, `light_adds_no_heat`), the absorption witness, the resonance bound, and the kinematic corollary.
3. **The swap is a toy** (referee). Yes: it is a machine-checked witness that the count advances at absorption and not before, not a model of a material absorber.

## D¹⁶. A record that grows by what it absorbs, and the geometry its counts define

Lean: `RegistrationHeat/GrowingRecord.lean`.

D¹⁵ left one statement assumed for Einstein's equation, `CellsAreRegistrars` (≡ `CrossingsAreRegistrars` ≡ the balance, given the heat law), and found that a lattice record of fixed size does not give it: a fixed cut gains nothing (`fixed_misses_sweep`). Its NOT SHOWN asked for a model in which a cut grows by the registrations that cross it. Here the record grows. A registration that arrives and is absorbed (premises 15 and 16: absorbed amplitude becomes tied up in the record) writes one new cell next to where it was absorbed. An arrival that is not absorbed (light, premise 15: not measured) writes nothing. Distances, cut sizes and clock periods are defined by counting alone: the distance between two cells is the least number of steps of a signal that moves at most one cell per step, the size of a cut is its number of cells, and a clock's period is the number of steps of a signal sent to the next cell and back. A step is one cell passed. It is the signal's own count, not a background time.

**Verdict.** The horizon statement is **not derived**. The growth rule makes "the cut gains exactly the registrations absorbed on it" a theorem, and with the heat law it gives a discrete focusing law: the count gain on every null pencil is within one cell of `(2π c/ħ ln 2) k·T k`. What it does not give is that this count is the area the horizon theorems use. That identification is a NAMED HYPOTHESIS, `AreaIsCount`. Given the heat law, it is equivalent to the balance and to `CellsAreRegistrars C L.arrivals` (`area_is_count_iff_balance`, `cells_iff_area_is_count`). The growth rule alone is strictly weaker than the balance (`growth_rule_not_balance`, a machine-checked counterexample). So the assumed statement has moved. Before, it read "the cross-section gains one registrar per filled cell". Now it reads "the horizon's area is the count of the growing record's cells". The content is the same.

### (a) The chain: a `1 + 1` record

`pos g j = j + Σ_{i<j} g i` is where old cell `j` sits once `g i` new cells have been inserted after each old cell `i`. The grown chain is a chain. `UnitSpeed p` says a signal moves at most one cell per step, and `Reach x y n` says some unit-speed signal goes from `x` to `y` in exactly `n` steps.

| Result | Statement | Status |
| --- | --- | --- |
| `pos_sub`, `card_newCells` | Between old cells `a ≤ b` lie `b − a` old links and exactly `Σ_{a≤i<b} g i` inserted cells. | THEOREM |
| `steps_isLeast` | The least number of steps from cell `x` to cell `y` is `\|y − x\|` (graph distance on the chain). | THEOREM |
| `chain_steps` | In the grown chain, between old cells `a ≤ b` the least number of steps is `(b − a) + Σ_{a≤i<b} g i`. | THEOREM |
| `delay_eq_inserted` | The delay against the chain with nothing inserted is exactly the number of cells inserted on the path. COMPARISON: Shapiro delay. | THEOREM |
| `growth`, `growth_insert_unabsorbed`, `growth_insert_absorbed`, `sum_growth` | The rule as a definition: the cells inserted after old cell `j` are the registrations absorbed there, one each. An unabsorbed registration changes nothing. An absorbed one adds one cell at its link and none elsewhere. Inserted cells over links `< n` = registrations absorbed there. | Definition, THEOREM |
| `clock_period`, `clock_slower_iff`, `clock_ticks_le` | A clock that sends a signal to the next old cell and back has period `2(1 + g j)` steps of the signal, least in both directions. It is slower exactly where more was absorbed. In the same number of signal steps no clock completes more round trips than one where nothing was absorbed. COMPARISON: gravitational time dilation. | THEOREM |
| `chain_cut_card` | Every cut of a chain is one cell. In `1 + 1` absorption lengthens paths and never changes a cut. | THEOREM |

Premise 1 ("clock rates depend on mass and energy") is a theorem of this model, with "mass and energy" read as the count of absorbed registrations at the clock's place. The clock rate is compared in the steps of a signal, the only count in the model; no clock is shared by the places. The `1 + 1` chain has no cut to grow, which matches the `d ≥ 3` that Jacobson's step needs.

### (b) Slabs

A slab of dimension `D = e + 1`: sites `ℤ × (Fin e → Fin T)` as in `RecordGeometry`, unit speed along the axis, transverse moves unrestricted. Growth uniform across the slab inserts whole layers normal to the axis, `g j` layers after old axis position `j`.

| Result | Statement | Status |
| --- | --- | --- |
| `card_layerCells` | Between old positions `a ≤ b` the slab has `(Σ g) · T^e` inserted cells, one per absorbed registration. | THEOREM |
| `slab_steps` | At every transverse position the least number of steps from old position `a` to `b` is `(b − a) + Σ g`. | THEOREM |
| `slab_reached_iff`, `slab_reached_card` | The bundle of axis paths reaches the far cut by step `s` at every transverse position exactly when `s ≥ (b − a) + Σ g`. The far-cut cells reached are `T^e` or `0`: uniform growth delays and never focuses. | THEOREM |
| `normal_cut_card` | A cut normal to the growth direction holds `T^e` cells whatever was absorbed. | THEOREM |
| `parallel_cut_gain` | A cut containing the growth direction (transverse coordinate fixed) gains `(Σ g) · T^{e−1}` cells: exactly the inserted cells lying on it. | THEOREM |

The dichotomy is exact. A cell inserted next to its absorbing cell lies either in a given cut or across it. Across it, it lengthens the paths that cross the cut and leaves the cut as it was. That is the mismatch "growth changes volume and not the cut" (`normal_cut_card` against `card_layerCells`). In the cut, it adds to the cut and delays nothing that crosses it. For layer growth, which of the two happens depends on the cut's direction (0 cells for the normal cut, `Σ g · T^{e−1}` for each parallel cut). That is lattice anisotropy.

**Growth that varies across the slab** (a bundle of fibres, one per transverse cell `z`, fibre `z` grown by `gY z` absorbed registrations; `fibre_steps` gives each fibre's crossing time `L + gY z` from §(a)).

| Result | Statement | Status |
| --- | --- | --- |
| `fibre_reached_card` | After `L + m` steps the bundle has reached exactly the far-cut cells whose fibre absorbed at most `m`. | THEOREM |
| `shortfall_eq` | It falls short of the whole cut by the fibres that absorbed more than `m`. | THEOREM |
| `sum_shortfall`, `sum_shortfall_total` | Summed over the steps `L, …, L + M − 1`, the shortfall is `Σ_z min(gY z, M)`; once `M` exceeds every fibre's count, it is exactly the number of registrations absorbed. | THEOREM |
| `shortfall_le_absorbed` | At the flat crossing time the shortfall is the number of fibres that absorbed anything. That is at most the number absorbed, with equality exactly when no fibre absorbed more than one. | THEOREM |
| `routeCost`, `straight_least_iff` | Crossing from transverse cell `y` via fibre `z` costs `dY y z + L + gY z + dY z y'`. The straight fibre is a least route from `y` back to `y` exactly when no fibre is shorter by more than its detour. | Definition, THEOREM |
| `deflected` | If fibre `y` absorbed more than fibre `z` plus the detour there and back, the straight crossing is not a shortest one. COMPARISON: Fermat's principle in a gravitational lens. | THEOREM |

The exact discrete statement about a bundle of parallel shortest paths is this. The far-cut cells it has reached after `L + m` steps are the fibres that absorbed at most `m` (`fibre_reached_card`). The shortfall summed over steps is the absorbed count (`sum_shortfall_total`). At one step it counts fibres, not registrations (`shortfall_le_absorbed`). That is a delay profile, a lens, and not a change in the bundle's cross-section: in this model parallel paths stay on their fibres and never converge. Convergence of a bundle (focusing of its cross-section) in a lattice with inserted cells is NOT SHOWN.

### (c) The statement on the horizon

`GrowingCut L`: on each pencil, the cut's cells at the start and the registrations absorbed (at most the arrivals). The growth rule: `stop = start + absorbed`. `gain_eq`: the cut gains exactly what it absorbs.

| Result | Statement | Status |
| --- | --- | --- |
| `GrowingCut`, `stop`, `gain_eq`, `gain_add_unabsorbed` | The rule; gain = absorbed exactly; gain + unabsorbed = arrivals. | Definition, THEOREM |
| `BoundedUnabsorbed` | Along every null ray the unabsorbed arrivals are bounded. A reading of premise 15 ("it tends to be absorbed by matter"). | NAMED HYPOTHESIS |
| `AllAbsorbed.bounded`, `ofArrivals` | The record that absorbs every arrival satisfies it. | THEOREM, construction |
| `bits_eq_countForm` | With reversible emitters and the flux identification, the bits lost across a null pencil are `(2π c/ħ ln 2) k·T k`. | THEOREM |
| `count_focusing` | **The discrete focusing law.** With every arrival absorbed, the count gain is within one cell of `(2π c/ħ ln 2) k·T k` on every null generator. COMPARISON: Raychaudhuri `δA = c k·R k` with `R(k, k) = (2π/ħσ ln 2) T(k, k)` at `σ = 1`. | THEOREM |
| `count_form_near`, `count_form_unique` | With boundedly many unabsorbed arrivals, the count is within a bounded distance of that form along every null ray, and it is the only function quadratic along null rays that is. The count fixes its quadratic form on the null cone. | THEOREM |
| `exact_count_vanish`, `count_lattice_vanish` | A `CrossSection` that gains exactly the count, for instance the unit lattice whose sites are the record's cells, forces `δA = 0` and no absorption on the cone. | THEOREM (obstruction) |
| `unit_lattice_sigma` | The unit lattice has `σ = 1`: one registrar per cell, per unit of count-area. This is D¹⁵'s `σ = 1/a²` at `a = 1`. | THEOREM |
| `AreaIsCount G C` | The cross-section's `σ δA` and the count gain differ by a bounded number along every null ray. | NAMED HYPOTHESIS |
| `area_is_count_of_cells` | `CellsAreRegistrars C absorbed` gives `AreaIsCount`. | THEOREM |
| `area_is_count_iff_balance`, `cells_iff_area_is_count` | With the heat law and `BoundedUnabsorbed`: `AreaIsCount` ⇔ the balance ⇔ `CellsAreRegistrars C L.arrivals`. | THEOREM |
| `area_is_count_iff_pointwise` | For `d ≥ 3`, the same ⇔ `(2π/ħσ ln 2) T = R + f η` for some `f`. | THEOREM |
| `growth_rule_not_balance` | For every `d ≥ 3`: reversible emitters with positive bits on every null generator, a cross-section, and a growing record that absorbs every arrival, with the balance failing and `AreaIsCount` failing. | THEOREM (counterexample) |
| `growth_heat_zero_iff` | Writing `J` absorbed fair ticks into `N` new cells exports no heat exactly when `J ≤ N`. | THEOREM |
| `einstein_of_growing_record` | `d ≥ 3`, `SpacetimeHorizonField`, reversible `LostRegistrars`, a `CrossSection` at one `σ`, a growing record with `BoundedUnabsorbed` and `AreaIsCount` at every point: Einstein's equation with coupling `2π/(ħσ ln 2)`. The proof goes through `einstein_of_arrival_cells`. | THEOREM |
| `einstein_iff_area_is_count` | Same without `AreaIsCount`: Einstein's equation at `σ` ⇔ `AreaIsCount` at every point. | THEOREM |
| `growing_inhabited` | The one-point witness of D⁗ with the record that absorbs every arrival satisfies every hypothesis, with positive bits. | THEOREM |

**The exact mismatch.** The record's count is a whole number on every pencil. The theorems' area change is `δA = c k·R k`, a real quadratic form. An exact whole count cannot be such a form on the cone unless it is zero (`exact_count_vanish`). The nearest true statement has two parts. `count_focusing` puts the count within one cell of a quadratic form, `(2π c/ħ ln 2) T(k, k)`, from the heat law alone. `count_form_unique` makes that form unique. Whether the geometry's `σ δA` *is* that form is not decided by the record: it is `AreaIsCount`, which is the balance.

**Does premise 13 select one cell per absorbed registration?** Half of it. Fewer new cells than absorbed registrations merge labels and export heat (`growth_heat_zero_iff`, from `tick_heat`). Least forced heat (form H, D⁹) excludes that. More new cells than absorbed registrations, blank spare cells, cost nothing (`tick_mergeFree`), so form H does not exclude them. This is D⁹'s `ℓ ∈ (0, 1]` again (`slackRecord_facts`). So "at least one new cell per absorbed registration" is selected by least forced heat. "No new cell without an absorbed registration" is the model's rule, a NAMED choice. With spare cells counted as area, the balance holds exactly when they are bounded along every ray (`balance_iff_spare_bounded`, D¹²). The first-blank rule of D¹¹ and D¹² (`arrival_count_zero`) is this rule for a record with no fixed capacity: there is always a blank cell, so nothing is ever dropped.

### (d) What was assumed, what replaces it, and in which strength

| | Statement | Content |
| --- | --- | --- |
| Before (D¹², D¹⁵) | `CellsAreRegistrars C L.arrivals`: the cross-section's `σ δA` is within one of the arrivals on every null pencil. | Equivalent to the balance, given the heat law (`cells_iff_balance`). |
| Growth rule alone | `GrowingCut`: the record's cut gains one cell per absorbed registration, none otherwise. | Strictly weaker than the balance: it holds where the balance fails (`growth_rule_not_balance`). It says nothing about `δA`. |
| Growth rule + heat law + absorption | The count gain is within one cell of `(2π c/ħ ln 2) T(k, k)` (`count_focusing`). | A theorem about the record only. |
| Growth rule + `BoundedUnabsorbed` + `AreaIsCount` | The geometry's `σ δA` is the record's count, to within a bounded number per ray. | Equivalent to `CellsAreRegistrars C L.arrivals` and to the balance, given the heat law (`cells_iff_area_is_count`). Neither weaker nor stronger. |

The circularity is not gone. The rule turns the count side into a theorem. What remains is the identification of the metric's area change with the count. It is one named hypothesis of the same strength as before, now stated as `AreaIsCount`. The inputs of `einstein_of_growing_record`: `d ≥ 3`; `SpacetimeHorizonField` (NAMED, inhabited D⁶, D⁸, D¹⁰, D¹³, D¹⁴); `LostRegistrars.flux_is_lost_heat` with reversible emitters at `T_U`, `k_B = 1` (NAMED); `CrossSection.density` and `area_change` with one `σ` (NAMED; `σ = 1` per cell for the unit lattice, `unit_lattice_sigma`, but the cross-section of the theorem is not that lattice, `count_lattice_vanish`); `BoundedUnabsorbed` (NAMED, a reading of premise 15); `AreaIsCount` (NAMED); the growth rule (the model's rule); the arrivals as whole ticks in the order of the label (D¹¹'s named choice). No continuum limit is taken: every count is a whole number and every theorem is exact.

### Named hypotheses (D¹⁶)

`AreaIsCount` (equal in strength to `CellsAreRegistrars C L.arrivals` given the heat law and `BoundedUnabsorbed`) and `BoundedUnabsorbed`. The growth rule ("one new cell per absorbed registration, none otherwise") is the model's rule, not a structure. Its lower half is selected by least forced heat; its upper half (no spare cells) is a named choice.

### NOT SHOWN (D¹⁶)

* `AreaIsCount` from the record. The record fixes the count and its quadratic form on the null cone. It does not fix that the geometry's `σ δA` is that form.
* A geometry built from the counts in which the area change is the Ricci form of a metric with the contracted Bianchi identity. Here the count fixes `R(k, k)` on the null cone only, that is `R` up to `f η` (`area_is_count_iff_pointwise`). The trace part `f` is not seen by the count.
* Focusing of a bundle's cross-section (convergence of parallel shortest paths) in a lattice with inserted cells. Uniform layer growth does not focus (`slab_reached_iff`). Fibres give a delay profile and deflection (`fibre_reached_card`, `deflected`), not convergence.
* A metric from the delays (`delay_eq_inserted`, `clock_period`) and a comparison of its light-ray `δA` (D¹⁰, D¹³) with the count gain.
* The direction dependence of the count gain in a lattice beyond the axes (cuts normal to non-axis directions are staircases).
* `σ` in physical units, as in D¹⁵: the cell side must be supplied.

### Referee objections (D¹⁶)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **"One cell per absorbed registration is the balance in other words"** (referee). Not as proved. The rule alone holds where the balance fails (`growth_rule_not_balance`): it is a statement about the record, and the balance is a statement relating the record to `δA`. The rule together with `AreaIsCount` is the balance (`cells_iff_area_is_count`), so the content sits in `AreaIsCount`, not in the rule. *My view:* the objection is right about the combination and wrong about the rule. The derivation now fails at exactly one identification, "the horizon's area is the record's count", which reads as premise 3 (spacetime is downstream of the whole) applied to areas. Whether the author holds that as a premise is the author's decision; it is not proved here.
2. **The growth rule is put in by hand** (referee). Half of it is selected by least forced heat (`growth_heat_zero_iff`); the other half, no spare cells, is named.
3. **The fibre model forbids transverse moves inside the slab** (referee). Correct, it is the model's choice. With transverse moves at the two cuts, shortest routes go round fibres that absorbed much (`deflected`). Transverse moves inside the slab are not modelled.
4. **The step is a global clock** (referee). *My view:* it is the count of cells a signal passes, one signal at a time. The clock comparisons are between round trips of signals, and no count is shared by the places.
5. **`AreaIsCount` with a bounded error is weaker than `CellsAreRegistrars` with error one** (referee). It looks weaker. Given the heat law the two are equivalent, because a quadratic function bounded along a ray is zero (`quadratic_bounded_vanish`).

## D¹⁷. The metric the record's counts define, and whether its area is the count

**22 December 2026:** `CountMetric.lean` is no longer in the library; nothing in the field equation uses it. It is in commit `4bf32980`.

Lean: `Geometry/SingleRicci.lean`, `RegistrationHeat/CountMetric.lean`.

D¹⁶ moved the assumed statement to `AreaIsCount`: the geometry's `σ δA` on a horizon pencil is the growing record's count gain. There the geometry was given separately. Here it is built from the record's counts, its `δA` is computed with the library's light-ray machinery, and the two sides are compared.

**Verdict.** Outcome (c). In the metric the record's counts define, `AreaIsCount` holds at a point only where the record holds no matter, for every `d ≥ 4` (`no_matter`), and Einstein's equation with the record's matter as source forces that matter to vanish everywhere (`einstein_forces_no_matter`). The obstruction is the tensor structure. The count form `κ m (k⁰)²` weighs every null direction alike. In the count metric the focusing along the fibres equals the sum of the focusings across them (`ricci_form`), and the two agree only when `(n − 1) κ m = 0`, with `n = d − 2` the number of transverse directions (`nullCount_iff`). For `d = 3` the test is a field equation, `∂_y² ρ = −κ m (1 + ρ)` (`field_equation_d3`). For uniform layer growth the count metric is flat and the test holds only without matter (`layer_nullCount_iff`). For the explicit density `ρ₀ = ½ |y|²` every null direction is defocused and the test fails at every point (`rho0_not_nullCount`).

### (a) What the lattice counts fix

Both counts of D¹⁶ are counts of signal steps. They fix one function, the signal's cone, and not a clock rate and a length separately.

| Result | Statement | Status |
| --- | --- | --- |
| `cell_clock_period` | A clock whose arm is one cell has period `2` everywhere, whatever was absorbed anywhere. | THEOREM |
| `old_clock_eq_cells` | The one-way count `1 + g j` of the clock at old link `j` (`clock_period`) is the number of cells on its arm, `pos g (j + 1) − pos g j`. Its period is that many one-cell periods. | THEOREM |
| `naive_cone_mismatch` | Taking `N = 1/(1 + r)` from the old-link clock and `h = 1 + r` from the step length gives a cone `\|k⁰\| = (1 + r)² \|k¹\|`. It agrees with the lattice's `\|k⁰\| = (1 + r) \|k¹\|` (`chain_steps`) only for `r = 0`. | THEOREM |

So D¹⁶'s `clock_slower_iff` says that a clock with a longer arm has a longer period. A clock of fixed size in cells runs the same everywhere. The COMPARISON with gravitational time dilation in D¹⁶ is therefore a comparison with the delay of a light clock, not with the rate of a small clock.

### (b) The count metric

**DEFINITION of the smooth model.** The lattice sum over old cells is replaced by an integral of a smooth density `ρ ≥ 0` of absorbed cells per old unit of length along the growth axis `x¹`. This is the definition of the smooth model, not a limit theorem. Lengths are counted in cells and the label `x⁰` in signal steps. These are the record's own units, and in them the one-cell clock fixes `g₀₀ = −1`. Along the axis there are `1 + ρ` cells per old unit (`chain_steps`, `fibre_steps`). Across it the cells are unchanged (`normal_cut_card`). With `y ∈ ℝⁿ` the transverse coordinates, `d = n + 2`:

`countMetric ρ = −(dx⁰)² + (1 + ρ)² (dx¹)² + |dy|²`.

Which lattice theorem fixes each component: `g₀₀ = −1` by `cell_clock_period` with steps as the label's unit; `g₁₁ = (1 + ρ)²` by `chain_steps`/`fibre_steps` (cells per old unit); `g_{yy} = 1` by `normal_cut_card` (cuts normal to the growth keep their cells). The old-link clock cannot serve as the unit: its period depends on the orientation of its arm (`2 (1 + g)` along the growth, `2` across it). Two densities are treated. A **fibre-grown** record (`ρ` independent of `x⁰` and `x¹`, varying across the bundle as in `fibre_reached_card`) and **uniform layer growth** (`ρ` a function of `x¹` alone, as in `card_layerCells`).

| Result | Statement | Status |
| --- | --- | --- |
| `metricForm_eq` | `g(k, k) = −(k⁰)² + (1 + ρ)² (k¹)² + \|k_y\|²`. | THEOREM |
| `axial_null_iff` | `(k⁰, k¹, 0)` is null exactly when `(k⁰)² = (1 + ρ)² (k¹)²`: the continuum `chain_steps`. | THEOREM |

### (c) Its curvature, from the library

| Result | Statement | Status |
| --- | --- | --- |
| `SingleRicci.ev_gamma_diag` | For every diagonal metric `diag(η_aa e^{2f_a})`: `Γ^a_{bc} = δ_{ac} ∂_b f_a + δ_{ab} ∂_c f_a − η_aa η_bc e^{2f_b − 2f_a} ∂_a f_b`. | THEOREM |
| `SingleRicci.ricci_eq` | For `g = η + (e^{2V} − 1) η_jj (dx^j)²` with `∂_j V = 0`: `R_{bt} = −η_jj δ_bj δ_tj e^{2V} Σ_a η_aa (∂_a²V + (∂_a V)²) − ∂_b∂_t V − ∂_b V ∂_t V`. With `j = 0` it is `StaticRicci.ricci_eq`. | THEOREM |
| `SingleRicci.ricci_layer` | If `V` depends on `x^j` alone, `Ric = 0`. | THEOREM |
| `ricci_form` | Fibre growth, every `k`: `R(k, k) = −(1 + ρ) (Δ_y ρ) (k¹)² − (k_y · ∂²_y ρ · k_y)/(1 + ρ)`. | THEOREM |

### (d) The test

The count side. The record's matter is its absorbed cells (premise 16), at rest in the step count, of density `m ≥ 0`. As a tensor it is dust, `T = m δ_{a0} δ_{b0}` (`dust`, `dust_form`: `T(k, k) = m (k⁰)²`). The theorems allow any `m` and use no relation between `m` and `ρ`. By `count_focusing` the count gain on a pencil is `(2π c/ħ ln 2) T(k, k)`. The area side is `σ δA` with `δA = −c dθ/dλ` along the count metric's first-order equilibrium congruence (`jetCongruence`), which is `σ c R(k, k)` (`raychaudhuri_focusing_jet`). D¹⁶'s `AreaIsCount`, given the heat law, is the pointwise identity on the null cone (`area_is_count_iff_pointwise`). In the count metric that is `AreaIsCountAt`.

| Result | Statement | Status |
| --- | --- | --- |
| `AreaIsCountAt`, `areaIsCountAt_iff` | `σ δA = (2π c/ħ ln 2) m (k⁰)²` on every nonzero null `k` at `x` ⇔ `NullCount κ m x`: `R(k, k) = κ m (k⁰)²` on the cone, `κ = 2π/(ħ σ ln 2)`. | Definition, THEOREM |
| `cone_iff` | A form `−E (tr Q) (k¹)² − k_y·Q·k_y` equals `c (k⁰)²` on the cone `(k⁰)² = E (k¹)² + \|k_y\|²` exactly when `Q = −c δ` and `(n − 1) c = 0`. | THEOREM |
| `nullCount_iff` | `NullCount κ m x` ⇔ `∂_a∂_b ρ = −κ m (1 + ρ) δ_ab` and `(n − 1) κ m = 0`. | THEOREM |
| `no_matter` | `d ≥ 4`, `κ ≠ 0`: `AreaIsCount` at `x` forces `m(x) = 0`. | THEOREM (obstruction) |
| `einstein_forces_no_matter` | `d ≥ 4`, `κ ≠ 0`: if `Ric − ½ R g + Λ g = κ T` with `T = dust m` for some `Λ`, then `m = 0` everywhere. | THEOREM (obstruction) |
| `field_equation_d3` | `d = 3`: `AreaIsCount` at `x` ⇔ `∂_y² ρ = −κ m (1 + ρ)`. | THEOREM |
| `layer_nullCount_iff` | Uniform layer growth: `Ric = 0` everywhere, and `AreaIsCount` at `x` ⇔ `κ m(x) = 0`. | THEOREM |
| `unit_hessian_defocuses` | Where `∂²_y ρ = δ`: `R(k, k) = −n (1 + ρ) (k¹)² − \|k_y\|²/(1 + ρ)`, and on the cone `R(k, k) ≤ −(k⁰)²/(1 + ρ)` (`n ≥ 1`). | THEOREM |
| `rho0`, `hess_rho0`, `rho0_not_nullCount` | `ρ₀ = ½ \|y\|²` (`≥ 0`, `∂₀ρ₀ = ∂₁ρ₀ = 0`, `∂²_y ρ₀ = δ`): `AreaIsCount` fails at every point for every `κ m ≥ 0`, on `k = (1, 0, e₁)`. | THEOREM (counterexample) |

**The worked instance, every quantity.** `d = 4` (`n = 2`), `ρ₀ = ½ (y₁² + y₂²)`. The metric is `−(dx⁰)² + (1 + ρ₀)² (dx¹)² + dy₁² + dy₂²`. The nonzero Ricci components are `R₁₁ = −(1 + ρ₀) Δ_y ρ₀ = −2 (1 + ρ₀)` and `R_{y_a y_b} = −δ_ab/(1 + ρ₀)`. On the null vector `k = (1 + ρ₀, 1, 0)` along the fibres, `R(k, k) = −2 (1 + ρ₀)`. On `k = (1, 0, e₁)` across them, `R(k, k) = −1/(1 + ρ₀)`. The count side is `κ m (k⁰)² ≥ 0` on both. Along the fibres the ratio `R(k, k)/(k⁰)²` is `−2/(1 + ρ₀)`; across them it is `−1/(1 + ρ₀)`. No `m` matches either: the sign is wrong and the ratio of the two is `n = 2`, not `1`.

**Why the structure is wrong.** `nullCount_iff` reads off two conditions. The transverse focusing must be isotropic, `∂²_y ρ = −κ m (1 + ρ) δ`. And the focusing along the fibres, `−(Δ_y ρ)/(1 + ρ)` per `(k⁰)²`, which is the sum of the `n` transverse ones, must equal each of them. Inserting cells along one axis makes the axial focusing the trace of the transverse focusing. Isotropic matter needs it to equal one diagonal entry.

### (e) COMPARISON (standard general relativity, not used and not formalised)

In the weak static field `g = −(1 + 2Φ)(dx⁰)² + (1 − 2Φ)|dx|²` with dust, `R(k, k) = 8πG m (u·k)²` and `ΔΦ = 4πG m`. A light signal's delay comes half from `g₀₀` and half from the spatial part. Its density is the potential of the matter, so it extends outside the matter. The count metric differs in both respects. Its `g₀₀` does not respond to the matter (`cell_clock_period`): no count in the model registers at a rate other than one cell per step. Its delay sits where the absorption was (`growth`: the new cell is written next to its absorbing cell), and outside the matter there is none. Reading the count metric's delay as `−2Φ` (`ρ ↔ −2Φ`) and asking for the Newtonian equation gives `Δρ = −8πG m`, with `G = a²/(4ħ ln 2)` as in D¹⁵ (`κ = 8πG` at `σ = 1/a²`). That is a Poisson equation for the inserted-cell density with the absorbed cells as source. The growth rule writes one cell per absorbed registration where it was absorbed, so the two densities are the same count, `m = ε ρ` with `ε` the energy tied up per absorbed cell. Then the equation is `Δρ + 8πG ε ρ = 0`, which has no nonnegative solution on `ℝ³` other than `0` (standard; not formalised).

### (f) What this does to the circularity

Neither (i) nor (iii). The assumed statement is no longer "the horizon's area is the record's count" in other words. In the geometry the record's counts define it is false wherever there is matter (`d ≥ 4`), as a theorem. So D¹⁶'s chain cannot close by identifying the metric with the count metric. Something the model does not have is needed. It is (ii), with two parts, both about where the record's counts go:

1. **A clock component.** A count whose rate per signal step is lowered near matter, so that `g₀₀ ≠ −1`. In the model the only clock is a signal's round trip, and in cells it runs the same everywhere. Premise 1 ("clock rates depend on mass and energy") asks for this. The record reproduces it only for clocks whose arm spans inserted cells. For the matter section (M): matter must keep its own count, and that count's rate per step must fall around it, not only where it is.
2. **A placement law.** The cells written by absorption must spread with the profile of a potential of the absorbed density (to first order, `Δ(inserted) ∝ −absorbed`), instead of sitting next to the absorbing cell. The growth rule of D¹⁶ is local. What is needed is a rule that writes the cells non-locally. Whether premise 17 (no separate parts, one whole entangled with itself) supplies such a rule is the open question it raises.

Given both, the test becomes the static Einstein equations for the two profiles. That is a pair of field equations, not an identity. Its first-order form is the Newtonian `ΔΦ = 4πG m` with `G = a²/(4ħ ln 2)`, which would be a checkable consequence. It is NOT SHOWN here.

### Named hypotheses (D¹⁷)

None as structures. The count side's identification, "the record's matter is its absorbed cells, at rest in the step count, as dust of density `m`" (`dust`), is a definition of the count form. The theorems hold for every `m ≥ 0` and do not relate `m` to `ρ`. The units (cells for length, steps for the label) are part of the smooth model's definition.

### NOT SHOWN (D¹⁷)

* A limit theorem from the lattice sums to the integral: the smooth model is a definition.
* Growth that varies along and across the fibres at once (`ρ(x¹, y)`); isotropic insertion (no lattice theorem for it here). For the isotropic smooth model `−(dx⁰)² + h² |dx|²`, `h³ = 1 + ρ`, the standard computation requires the spatial metric to be an Einstein space with `Ric = κ m h²δ`, so `κ m` constant (Schur) and the space of constant curvature, which a nonnegative bounded-below `ρ` on `ℝ³` allows only for `m = 0`. Not formalised.
* A conformal rescaling `Ω² countMetric` with `Ω` a function of `ρ`. The counts do not supply `Ω`, and whether some `Ω` satisfies the test is not decided.
* For `d = 3`, that `∂_y² ρ = −κ m (1 + ρ)` with `κ m ≥ 0` on all of `ℝ` forces `κ m = 0` (a concave positive function on `ℝ` is constant): elementary, not formalised.
* The clock component and the placement law of §(f), and the field equations they would give.
* Conservation of `dust m` in the count metric (`∇_a T^{ab} = 0`; true for dust at rest in an ultrastatic metric, standard), which `split_clausius_iff_einstein` would need to run Clausius ⇔ Einstein here.

### Referee objections (D¹⁷)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **"`g₀₀ = −1` is a choice of units, so the result is gauge"** (referee). The counts fix only the cone (`naive_cone_mismatch`, `old_clock_eq_cells`). The metric with the cone and no further input is fixed up to a conformal factor, and the record's units fix that factor to `1`. A different factor is a different physical claim (some count other than cells and steps), not a gauge. *My view:* that missing count is the clock component of §(f).
2. **"Dust is the wrong matter for the record"** (referee). The count side needs only `T(k, k)` on the cone. Any matter whose `T(k, k)` is a multiple of `(k⁰)²` on the cone (energy density plus pressure the same in every direction) gives the same obstruction. Matter whose energy density plus pressure along the fibres is the sum of the transverse ones, the relation `ricci_form` imposes, is not excluded by this argument. *My view:* absorbed cells carry no stress in the model, so that matter is not the record's.
3. **"The fibre model is special"** (referee). It is the case the lattice theorems treat with growth varying across the slab. The layer case is flat. The mixed and isotropic cases are NOT SHOWN.

## M. Matter from the substrate

Lean: `RegistrationHeat/MatterSubstrate.lean` (§1 to §3a), `RegistrationHeat/MatterHorizon.lean` (§3b and §4).

Premises 14 and 16 of [ONTOLOGY.md](../ONTOLOGY.md) are the input: matter is a pattern of the oscillatory substrate whose amplitude is mostly tied up in spacetime, and it causes the curvature in spacetime's main oscillatory mode. Everything below starts from the prime torus with its reversible flow and a finite cut `s` of it, the record. No metric, null ray or stress tensor is used until §3b, and there only to state what the horizon theorems need.

**The model.** A pattern is a finite family of modes of the whole, mode `i` the character `χ_{κ i}` of the torus with amplitude `a i`. Mode `i` turns at the signed frequency `ω_i = Σ_p (κ i)_p log p` along the whole's flow; its energy is `ω_i ‖a i‖²`, frequency times action. Mode `i` is **registered** by the cut `s` when every prime of `κ i` is in `s`. **Tied-up energy** is the energy of the registered modes, **free energy** the energy of the others. One **tick** is one full turn of a mode's phase, the mode's own return to alignment; the record counts the turns of the modes whose phase it can read.

### (a) Tied-up energy: what the record's collapse keeps

| Result | Statement | Status |
| --- | --- | --- |
| `collapse_pattern`, `energy_registeredPart` | The record's collapse (the Haar average over the phases it discards) sends the pattern to the pattern of its registered modes. The tied-up energy is the energy of what survives the collapse. | THEOREM |
| `registered_iff_readable` | A mode is registered exactly when its phase is a function of the record's state (`primeChar_factors_iff`). | THEOREM |
| `tied_add_free`, `tied_nonneg`, `free_nonneg`, `frequency_pos_of_nonneg` | Tied plus free is the pattern's energy; both are `≥ 0` for modes of positive frequency, which every nonzero exponent vector without negative entries has (the modes `n ≥ 2`, at `log n`). | THEOREM |
| `tied_sumElim` | Tied-up energy is additive over joined patterns. | THEOREM |
| `pattern_flow`, `tied_flowAmp`, `free_flowAmp` | Along the whole's own flow each mode keeps its action; tied and free are each conserved. | THEOREM |
| `entry_eq_zero_of_energyConserving`, `character_eq_of_entry` | A reversible evolution of the amplitudes (`Uᴴ U = 1`) that conserves the energy form (`Uᴴ D U = D`) connects only modes of equal frequency, hence of equal character (`frequency_injective`). | THEOREM |
| `energy_conserved`, `tied_conserved`, `free_conserved` | Every such evolution conserves the energy, the tied-up energy and the free energy, each separately. | THEOREM |
| `tied_mono`, `absorb`, `tied_eq_energy` | When the cut grows from `s` to `S ⊇ s`, the tied-up energy gains exactly what the free energy loses; a cut reading every mode ties up all of it. | THEOREM |
| `swap_moves_split` | The swap of the oscillator `3` with the oscillator `2` under the cut `{2}` is unitary and moves tied-up energy from `0` to `log 2`. It does not conserve the energy. | THEOREM (counterexample) |

**Verdict on "the split moves, the total does not".** In this model the split does **not** move under reversible evolution. Distinct characters have distinct frequencies, so an evolution that conserves the energy cannot carry amplitude between a registered and an unregistered mode (`tied_conserved`). The split moves only when the cut changes, that is, by registration (`absorb`): the record reads a new prime and the modes built on it become tied up. The total is conserved in both cases. READING: this is premise 15's "does not interact with the main 3+1 record until it does": a free pattern stays free under the whole's reversible change and becomes matter only where a record reads it. The counterexample shows the energy hypothesis is what blocks a reversible transfer.

### (b) The count a pattern keeps; rest and motion

| Result | Statement | Status |
| --- | --- | --- |
| `turnRate`, `countRate`, `recordCount`, `fullRate` | The record's turns per label of a mode (`ω/2π` if it reads the phase, `0` if not); of a pattern (summed over the modes it carries); as a `TickCount`; the pattern's own rate (all its modes read). | Definition |
| `countRate_eq_zero_iff_tied` | **The dividing statement.** For modes of positive frequency, the record keeps no count of a pattern exactly when none of its energy is tied up. | THEOREM |
| `tied_eq_action_mul_count` | With one action `J` per mode, tied-up energy `= 2πJ ×` the record's count rate: the price of one tick is the action `2πJ`. | THEOREM |
| `count_not_proportional` | Without a fixed action the count is not proportional to the tied-up energy: doubling the amplitudes keeps the count and quadruples the energy. The fixed action is an input. | THEOREM (obstruction) |
| `countRate_le_fullRate`, `countRate_eq_fullRate_iff` | The record counts a pattern at most at the pattern's own rate, and at that rate exactly when it reads every mode the pattern carries. | THEOREM |
| `energy_eq_action_mul_fullRate` | The pattern's own energy is `2πJ` times its own count rate. READING: the rest energy is the energy of the pattern's own count. | THEOREM |
| `CountRatioIsProperRate` | The ratio of the record's count to the pattern's own count is the proper rate `√(1 − v²)` of a clock moving at `v`. | NAMED HYPOTHESIS |
| `recordCount_eq_inertialCount` | Under it the record's count is `Kinematics.inertialCount v`, so the dilation, reciprocity and twin theorems apply. | THEOREM (COMPARISON) |
| `energy_momentum` | Under it, with `m` the own energy, `E = m/√(1 − v²)` and `p = Ev`: `E² = m² + p²`, and tied-up energy times `E` is `m²`. | THEOREM (COMPARISON) |
| `no_count_lightlike` | Under it, a pattern with modes and no count in the record has `|v| = 1`, the case of `lightlike_count`. | THEOREM (COMPARISON) |

What is derived and what is restated. The dividing statement and the energy-per-tick identity are derived from the model. `E² = m² + p²` is a corollary of defining `E` and `p` from the two counts and `v`; the velocity itself is not derived from the substrate (`CountRatioIsProperRate` names how it is read off two counts).

### (c) Tying up a pattern lowers the record's own count rate

The record's own count is its fold count (`FoldClock.foldCount`, [FOLDS.md](../FOLDS.md)). With one fold shape `φ` on every prime the cut reads (`prodBump`):

| Result | Statement | Status |
| --- | --- | --- |
| `foldRate_prodBump`, `shapeRate_pos` | A cut reading `|s|` primes folds at rate `(∫ φ)^|s|`, with `∫ φ > 0`. | THEOREM |
| `tieCut`, `tied_tieCut` | The cut `s` together with the primes of the pattern's modes ties up the pattern's whole energy. | Definition, THEOREM |
| `foldRate_tieCut`, `foldRate_tieCut_lt` | Tying the pattern up multiplies the record's fold rate by `(∫ φ)^n`, `n` the primes it adds; strictly lower when the pattern had free energy and `∫ φ < 1`. | THEOREM |
| `card_support_mul_log_two_le`, `card_new_le` | For modes with no negative exponent and action `J`, `n log 2 ≤ (free energy)/J`: the rate falls at most exponentially in the energy that becomes tied up. | THEOREM |
| `lowering_not_monotone` | The mode `2¹⁰` carries more energy than `2·3` and adds fewer primes: the lowering counts primes, not energy. | THEOREM (obstruction) |

This is premise 1 (clock rates depend on mass and energy) and premise 16 (matter causes the curvature of the main oscillatory mode) as far as the model reaches: the record's own count runs slower where it reads the primes of the matter it ties up, by a factor fixed by the primes and bounded by the energy. The model has no positions, so this is the count rate of a cut, not a lapse field on a region, and no curvature tensor follows from it here.

### (d) The flux identification for matter built from patterns

| Result | Statement | Status |
| --- | --- | --- |
| `energyIsTickCost_iff_action` | For emitters whose energy is (action per tick) × (ticks per label), `EnergyIsTickCost` at the Unruh temperature holds exactly when the action per tick is `ħ ln 2/2π`. | THEOREM |
| `landauer_tick_action` | `ħ ln 2/2π` is the Landauer action (floor `k_B T ln 2` times thermal tick `ħ/k_B T`, `landauer_action`) over `2π`. | THEOREM |
| `tied_energyIsTickCost_iff` | For patterns with fixed action `J` whose ticks are the turns the record counts, `EnergyIsTickCost` holds exactly when `2πJ = ħ ln 2/2π`. | THEOREM |
| `one_quantum_ticks` | A mode with one quantum (energy `ħω`) satisfies `EnergyIsTickCost` only if its emitter registers `4π²/ln 2 ≈ 57` ticks per turn. | THEOREM (COMPARISON) |
| `MatterPencils` | Continuum pencils whose crossings are patterns (`N` per unit volume, action `act` per tick, one tick per `τ₀` of own label, own label `ℓ·k` per pencil label), on a geometry whose `T` is the matter they make, `T = N (act/τ₀) ℓℓ`. | Structure (`T_eq`, `n_eq`, `r_eq` are its inputs, with D″'s `weight_eq`) |
| `MatterPencils.covariant` | Its count is quadratic along every null ray: D″'s `Covariant` holds. | THEOREM |
| `MatterPencils.T_as_count` | `k·T k = act · (n r/τ₀)`: the null–null stress is the action per tick times the density of ticks that cross. | THEOREM |
| `MatterPencils.flux_iff_action`, `flux_all_iff` | `δQ = T_U ln 2 · bits` (the continuum `flux_is_lost_heat`) holds on a crossed null pencil, or on the whole cone, exactly when `act = ħ ln 2/2π`. | THEOREM |
| `MatterPencils.area_law_iff` | The area law is `N (ℓ·k)²/τ₀ = σ k·R k`. | THEOREM |
| `MatterPencils.doubled`, `balance_not_from_patterns` | The same patterns on the geometry with `2R` carry the same `T` and the same count; on a crossed pencil the area law cannot hold on both. | THEOREM (obstruction) |

**Verdict on `flux_is_lost_heat`.** For matter built from patterns, `FluxIsBoostEnergy` is no longer separate: the matter that crosses is the matter that makes `T`, and `T(k,k)` is a count (`T_as_count`). `EnergyIsTickCost` is exactly isolated: it is the statement that one tick of a tied-up pattern carries action `ħ ln 2/2π`, the Landauer action over `2π`. That value is not derived from the substrate. If a tick is one turn of a mode carrying one quantum of action, it fails by the factor `4π²/ln 2` (`one_quantum_ticks`).

**Verdict on `CellsAreRegistrars`.** Matter as tied-up amplitude does not give it. Given the heat law, `CellsAreRegistrars` is the balance (`cells_iff_balance`), and the balance for these patterns is `N (ℓ·k)²/τ₀ = σ k·R k`. The left side is fixed by the patterns and the right by the curvature, and the patterns' hypotheses do not involve the curvature (`balance_not_from_patterns`). §(a) says where the energy of a crossing pattern goes in the model: nothing leaves the whole, and the outside record's tied-up energy falls by the pattern's energy only if the outside cut stops reading its primes. Which cut then reads them, and whether it is the cross-section's, is not in the model: the substrate's modes have no positions, and no cut is built for the cross-section. So the balance stays assumed.

### (e) A non-circular instance: patterns against the metric witness

The matter is given first: patterns at rest, each with conserved tied-up energy `E` (§(a)), `N₀` per unit coordinate volume of `g = e^{2x⁰} η`, so `N₀ E e^{−(d−1)x⁰}` per unit frame volume (`patternFluid`, equal to `matterT` with `ℓ = ê₀`: `patternFluid_eq_matterT`).

| Result | Statement | Status |
| --- | --- | --- |
| `patternFluid_eq_fluidT_three` | In `d = 3` the witness's fluid has no pressure, and the patterns are that fluid at every point exactly when `α N₀ E = 1`. | THEOREM |
| `einstein_of_patterns_three` | Then `α T̂ = R̂ − ½ (tr_η R̂) η` holds at every point, with `R̂` computed from the metric. | THEOREM |
| `no_patterns_fit` | In every `d ≥ 4`, no finite family of patterns (any energies `≥ 0`, any covectors, at rest or moving) has the witness's stress tensor at any point: patterns have no negative pressure, the witness's fluid has `p = −(d−2)(d−3) e^{−2x⁰}/(2α) < 0`. | THEOREM (obstruction) |
| `null_balance_forces_three` | Even the null–null part, all the horizon balance uses: if `α k·T̂ k = k·R̂ k` holds at every point on `k = e₀ + e₁` for conserved patterns at rest, then `d = 3`. | THEOREM (obstruction) |

So the existing metric geometry fits matter built from patterns in `d = 3` and not in `d = 4`. The exact reason in `d = 4` is that the witness's matter has `w = p/ρ = −1/3` (COMPARISON, textbook FRW: a universe whose scale factor is linear in the comoving count), and a family of tied-up patterns has `p ≥ 0`. No geometry in the repository has dust in `d = 4` (COMPARISON: that would be the matter-dominated FRW metric, `a ∝ (x⁰)²` in conformal coordinates).

### Named hypotheses (M)

`CountRatioIsProperRate` (b); the structure inputs `MatterPencils.T_eq`, `n_eq`, `r_eq` with D″'s `ContinuumPencils.weight_eq` (d); a fixed action per mode, where it is used (b, c, d). The owner's premises 14 and 16 are used as the reason for the definitions (matter = the energy the record's cut ties up); nothing in the proofs assumes them.

### NOT SHOWN (M)

* The action per tick `ħ ln 2/2π` from the substrate. It is what `EnergyIsTickCost` needs and what the Landauer action over `2π` is; no theorem here fixes a mode's action.
* Velocity from the substrate. `CountRatioIsProperRate` names it; nothing derives the ratio of counts from the modes.
* Positions, a lapse field or a curvature tensor from the fold-rate lowering of (c).
* That the energy a crossing pattern takes out of the outside record is held on the horizon's cross-section (`CellsAreRegistrars`).
* ~~A geometry in `d = 4` whose matter is tied-up patterns.~~ Done in O, on the half-space `x⁰ > ε` of the chart; no profile on all of `ℝ` carries it (`no_global_dust_light`).
* Spin, charge and statistics. Light beyond the dividing statement.

### Referee objections (M)

1. **The energy is put in by hand as `ω ‖a‖²`** (referee). It is the generator of the whole's flow on the pattern, the one energy the model has; tied-up energy is that generator on the collapsed pattern (`energy_registeredPart`).
2. **A unitary need not commute with the frequency matrix** (referee). Correct, and then it does not conserve energy: `swap_moves_split`. In the prime model the frequencies are rationally independent, so energy conservation alone pins the split.
3. **The tick is chosen as one turn** (referee). It is the mode's own return to alignment, the single-mode case of `FoldClock`'s fold. `energyIsTickCost_iff_action` is stated for any action per tick, so a different number of ticks per turn changes only which action per turn is required; `one_quantum_ticks` gives the number of ticks per turn that one quantum of action would need.
4. **The `d = 3` fit is in the wrong dimension** (referee). Yes: the programme's record is `3+1`, and there the witness does not fit (`no_patterns_fit`). The fit in `d = 3` shows the check is not empty.

## N. The action of a tick; radiation at a horizon

Lean: `RegistrationHeat/TickAction.lean` (what a tick is; the budget bound; `EnergyIsTickCost` in invariant form), `RegistrationHeat/RadiationHorizon.lean` (radiation at the horizon; absorption; delayed absorption).

Two open points from L and M meet here. M found that `flux_is_lost_heat` for matter built from patterns holds exactly when a tick carries the action `ħ ln 2 / 2π`, and that with one tick per turn of a one-quantum mode it fails by `4π²/ln 2`. L found that light crossing a horizon unabsorbed adds nothing to `δQ`. The tick used below is the programme's: a registration, a merge of histories by a finite record (`tick_iff_collapse`), priced at Landauer's floor `k_B T ln 2`. Standard physics appears only as labelled COMPARISON.

### (a) A turn of a mode is not a registration

| Result | Statement | Status |
| --- | --- | --- |
| `overwrite_merge_uniform`, `overwrite_count_eq` | For an overwrite record of a whole whose step is onto (every reversible whole), the bits merged at every step after the first are the bits merged at step `1`; after `t + 1` steps the count is `t` times that number. The number is fixed by the read map. | THEOREM |
| `Turn.exact_count` | One registered mode's phase, read at quarter turns (`Fin 4`, `v ↦ v + 1`, reversible). The record that reads the quarter exactly keeps count zero at every step: the mode turns and nothing is registered. | THEOREM (witness) |
| `Turn.half_count`, `Turn.bits_per_turn_depend_on_record` | The record of the same mode that reads only which half of the turn it is in merges one bit per step: `0` bits per turn for the first record, `4` for the second. | THEOREM (witness) |
| `actionPerTurn_free` | On one set of modes, the tied-up energy per unit of the record's count rate takes every positive value (rescale the amplitudes: the count does not move, `countRate_smul`). | THEOREM |
| existing: `CommitLaw.inside_per_commit` | For an assembly that commits when its `M` read oscillators align within `η`, the turns per commit converge to `(L/2π)/(η/π)^{M−1}`, `L = ∑ log p`: set by the tolerance and the number of primes read. | THEOREM (existing). READING: a commit is a registration. |

Rung: `overwrite_merge_uniform`, `overwrite_count_eq`, `no_scheduled_absorption` and `no_delayed_count` hold for every whole (any state space, the prime torus included); the `Turn` and `Delay` wholes are finite witnesses. What they show is about the readout (a record of finite memory), which is what transfers to the infinite-dimensional modes; they say nothing about the state of a mode.

So M's "one tick = one full turn" counts reversible change, which registers nothing (premise 0). The bits a mode's turn produces depend on the record that reads it (its resolution; for commits, `η` and `M`), never on the mode's amplitude. **Answer to "fixed, free or bounded":** free as a property of the mode, set by the record, and bounded above by the energy that pays for it, (b).

### (b) What the energy fixes: a bound, saturated exactly by `flux_is_lost_heat`

| Result | Statement | Status |
| --- | --- | --- |
| `bits_le_budget` | A record whose heat over a stretch is drawn from a budget `E` registers at most `E / (k_B T ln 2)` bits over it. | THEOREM (from the heat law's `clausius` field) |
| `bits_eq_budget_iff` | Equality exactly when all of `E` leaves as heat and every bit is paid at the floor. | THEOREM |
| `unruh_floor_bits`, `bits_le_boostCharge` | At `T = ħκ/2π` (`k_B = 1`), for boost energy `κK` with `K` the boost charge (energy × label, an action), the bound is `(2π / ln 2) · K / ħ` bits. `κ` cancels. | THEOREM |
| `energyIsTickCost_iff_bits` | **M's condition in invariant form.** At `T_U`, `EnergyIsTickCost` holds exactly when each emitter's lost ticks after its crossing equal `(2π / ln 2) · K/ħ`, `K = E (q − s)` its boost charge over the stretch. Neither `κ`, `r` nor `τ₀` remains: it is the saturated bound. | THEOREM |
| `turn_is_one_bit_iff` | For a tied-up mode with action `J` per radian, M's condition `2πJ = ħ ln 2/2π` says one turn carries exactly one floor bit: `(2π / ln 2)(2πJ/ħ) = 1`. | THEOREM |
| `four_pi_sq_decomp`, `one_quantum_turn_charge`, `one_quantum_bits_per_turn`, `one_quantum_ticks_iff_bits` | `4π²/ln 2 = (2π) · (2π / ln 2)`: one turn of a one-quantum mode has boost charge `2πħ`; at `2π/ln 2` floor bits per `ħ` of boost charge it is worth `4π²/ln 2` bits. The tick rate `one_quantum_ticks` requires is the floor-bit rate `(2π / ln 2) · (energy per label)/ħ`. | THEOREM (the decomposition is arithmetic; its content is `energyIsTickCost_iff_bits`) |

**Verdict on (A).** `one_quantum_ticks` is not a discrepancy in the pricing. The tick that `flux_is_lost_heat` charges is one bit at Landauer's floor at `T_U`, not one turn; a turn of a one-quantum mode holds `4π²/ln 2` of them, the turn's `2π` of phase times the `2π/ln 2` bits per `ħ` of boost charge. In invariant form M's condition is: **bits = (2π / ln 2) × (boost charge in units of ħ)**, equivalently action `ħ ln 2/2π` per bit. "One quantum of boost action registers `2π/ln 2` bits" is derived in this form: it is the budget bound `bits_le_boostCharge` at equality. **What remains free.** No numerical constant: `2π/ln 2` is fixed by `T_U = ħκ/2π` and `ln 2` per bit. What the model does not supply is the equality: that the registrations of what crosses use all of its boost energy as heat, every bit at the floor. That is what `EnergyIsTickCost` now says, and it stays a NAMED HYPOTHESIS. The `2π` of `T_U` is itself an input (`HorizonGeometry.unruh_temp`), not derived from the substrate here.

COMPARISON (no proof uses it): Bisognano–Wichmann gives the wedge-restricted vacuum the modular Hamiltonian `2πK/ħ`, i.e. entropy `2πK/ħ` nats for boost charge `K` at equilibrium: `(2π/ln 2) K/ħ` bits, the saturated case.

### (c) Radiation at the horizon (decides L's referee objection 1)

`StreamPencils`: continuum pencils (D″) crossed by patterns at density `N`, energy `e` each along a covector `ℓ`, on a geometry whose matter is the stream, `T = N e ℓℓ`. For `ℓ` the lowered null vector of `k_L` this is L's `streamTensor` (`T_eq_stream`), nonnegative on every vector and traceless (`stream_nonneg`, `stream_traceless`).

| Result | Statement | Status |
| --- | --- | --- |
| `unabsorbed_bits_zero`, `unabsorbed_flux_fails` | If the ledger charges each crossing its own registrations after the crossing (the emitter clock of D″, `r`), light keeps none (`r = 0`, `unregistered_count_zero`), its count is zero, and `δQ = T_U ln 2 · bits` fails on every generator the stream crosses. | THEOREM (obstruction) |
| `unabsorbed_no_focus`, `unabsorbed_not_einstein` | With that ledger and the area law (`σ ≠ 0`), the stream does not focus the horizon (`k·R k = 0`), and `α k·T k = k·R k` fails for every `α ≠ 0`. | THEOREM (obstruction) |
| `Absorbers` | The ledger charges instead the registrations each crossing pattern's absorber makes of it beyond the cut. Inputs: the fraction `f` absorbed beyond the cut; the absorber reads the energy it receives and the horizon's temperature on its own clock, both the outside's values divided by one count ratio `D > 0` (the content of `received_over_emitted`); and the **NAMED HYPOTHESIS** `ledger`: the count per crossing is `f · e_A/(t_A ln 2)`, the absorber's registrations at the floor (the saturated case of (b)). `AbsorbedBeyond` is `f = 1`. | Structure, NAMED HYPOTHESIS |
| `absorbed_bits_rate` | The count ratio cancels: bits per crossing `f κ e (ℓ·k)/(T_U ln 2)`, whatever the absorber's motion. | THEOREM |
| `T_as_absorbed_count` | `f · k·T k = (ħ ln 2/2π) · (n r/τ₀)`: the stress the ledger sees is `ħ ln 2/2π` per absorption bit, the same action per bit as matter (`MatterPencils.flux_iff_action`). | THEOREM |
| `Absorbers.covariant` | The absorption count is quadratic along every null ray. | THEOREM |
| `flux_iff_absorbed`, `flux_all` | On every generator the stream crosses, `flux_is_lost_heat` holds **exactly when `f = 1`**; under `AbsorbedBeyond` it holds on the whole cone, with no condition on any action. | THEOREM |
| `area_law_iff_fraction` | The area law reads `f (2π/(ħ ln 2)) k·T k = σ k·R k`: the curvature the ledger sources is `f` times the stream's stress. | THEOREM |
| `exists_absorbers` | Every geometry whose matter is a stream carries such a ledger, for every `f`. | THEOREM (consistency) |

**Verdict on (B).** Both halves of the brief's alternative are proved, each under its ledger. (ii) With the programme's ledger as it stands (lost registrations of the crossing patterns themselves), no charge falls on light at all, and `flux_is_lost_heat` fails for radiation: machine-checked (`unabsorbed_flux_fails`). (i) With the ledger that counts absorptions beyond the cut at the floor, `flux_is_lost_heat` holds for radiation exactly in the fraction absorbed: it holds iff `f = 1`, and the null rank-one traceless form carries over. The candidate resolution is consistent and exact, but it is a NAMED HYPOTHESIS (`ledger`, `AbsorbedBeyond`), not derived from the substrate: nothing in the model says that the outside record's loss of a pattern it never read is its absorber's count.

**CONSEQUENCE (labelled; what the programme predicts that differs from the standard account).** The horizon's Clausius relation charges radiation only for the registrations its absorption makes. With the absorbers' ledger the area change, and so the curvature of the field equation derived from it, is sourced by `f T_rad`, `f` the fraction of the radiation eventually absorbed beyond the cut (`area_law_iff_fraction`); with the ledger as it stands, by none of it (`unabsorbed_no_focus`). Either way, under this ledger light that is never absorbed does not gravitate. (Premise 1 rules this ledger out as the programme's; see (f). The theorems stand as statements about the absorbers' ledger.) COMPARISON: general relativity sources curvature with all of `T_rad`. READING: whether a pattern is charged when it crosses depends on its later absorption; this is premise 7 (what injects information is upstream of what is measured), not a signal running backwards along a clock. Worked out in (f) and [UNABSORBED_LIGHT.md](../UNABSORBED_LIGHT.md). The original note: radiation that is never absorbed after it last registers with matter (most CMB photons after decoupling) would contribute to the expansion only through the fraction ever absorbed. COMPARISON (standard values): just after decoupling the photons' energy density is about a fifth of matter's, so the expansion history and the growth of structure from decoupling into the matter era would differ from the standard account.

### (d) Absorption: light becomes matter

| Result | Statement | Status |
| --- | --- | --- |
| `absorption_bookkeeping` | When the absorber's cut grows `s ⊆ S`: the energy moved `ΔE = tied S − tied s = free s − free S ≥ 0`, tied + free unchanged; the absorber's ledger pays at least `k_B T ln 2` per bit; if its heat is drawn from `ΔE` (`hpaid`, NAMED HYPOTHESIS), it gains at most `ΔE/(k_B T ln 2)` bits, with equality exactly at saturation. | THEOREM |
| `one_bit_threshold` | Under `hpaid`, one bit gained needs `ΔE ≥ k_B T ln 2`. | THEOREM |
| `moved_smul` | Rescaling the pattern by `c` multiplies `ΔE` by `‖c‖²` with the same modes registered: the count does not fix the energy. | THEOREM |
| existing: `LightSubstrate.Witness.*` | Swap witness: count `0` before, `1` bit after the absorbing step, at least `k_B T ln 2` exported. | THEOREM |

In M's energy form the split moves with nothing exported (`absorb`); with `hpaid` the heat of the registration leaves the moved energy, so the matter retains `ΔE − Q` and the bath `Q ≥ k_B T ln 2 · bits`. Which source pays (the absorbed light, the absorber's own free energy, or a bath) is not fixed by the model.

### (e) Delayed absorption

| Result | Statement | Status |
| --- | --- | --- |
| `Delay.step_bijective` | The delay line `Bool × Bool × Fin (d + 2)` (registered bit, light bit, and an unread stage that fixes where the swap happens; a swap at stage `d`) is reversible. | THEOREM |
| `Delay.read_before`, `Delay.read_after` | Along each history from stage `0`, the registered bit keeps its value for `d` steps and is the light bit after step `d`. | THEOREM |
| `Delay.count` | The record's count over its ensemble merges one bit at every step after the first: every step is the absorbing step of some history. | THEOREM |
| `no_scheduled_absorption` | In no whole does every history first reach a set at the same step `d ≥ 1`. A common schedule would be a clock in the whole (premise 1). | THEOREM (obstruction) |
| `no_delayed_count` | An overwrite record of a reversible whole with count zero after two steps keeps count zero for ever. | THEOREM (obstruction) |

So L's next step "count zero for `d` steps, then one bit" is false for the record's count (`cutCount` ranges over the whole's states, and an unclocked whole does not schedule an absorption for all of them). The nearest true statement holds per history of the read sector (`read_before`, `read_after`).
### (f) The expansion the ledger sources; the observations

The ledger of (c) fixes only the null–null equation. On a flat homogeneous expansion that is `Ḣ = −4πG Σ fᵢ(ρᵢ + pᵢ)` (`Expansion.NullNull`, NAMED HYPOTHESIS; the contraction `k·R k = −2Ḣ(k⁰)²` is a COMPARISON with FRW geometry).

| Result | Statement | Status |
| --- | --- | --- |
| `Expansion.lambdaEff_const` | While the fractions are fixed, `3H² − 8πG Σ fᵢρᵢ` is constant. | THEOREM |
| `Expansion.lambda_jump`, `Expansion.stop_one_jump` | Where the fractions change it jumps by `8πG Σ (f₁ − f₂)ρ`; for one species that stops being charged, by `8πG ρ` of that species at that point. | THEOREM |
| `Expansion.naive_nullNull_iff` | The Friedmann equation with `f·ρ` agrees with the null–null equation exactly where `Σ ḟᵢρᵢ = 0`. | THEOREM |

[UNABSORBED_LIGHT.md](../UNABSORBED_LIGHT.md) compares the result with nucleosynthesis and the microwave background. If neutrinos that are never absorbed again (after `T ≈ 1.5 MeV`) are charged like light, the ledger gives `Y_p = 0.195` against `0.2453 ± 0.0034` and gravitating radiation equivalent to `N_eff ≈ −0.2` against `2.99 ± 0.17`. Only the classification in which scattering is absorption and every neutrino is charged in full meets the background observables, and the premises decide neither reading. The smallest change that removes the conflict is that the horizon's own record registers what crosses it (premise 18 at every local horizon), which gives `f = 1` and contradicts no theorem above.

**Settled by the premises (lead's reading, 19 December 2026).** Premise 1: "Clock rates depend on mass and energy." Energy enters without qualification, so energy that is never absorbed changes clock rates like any other, and `f = 1`. Premise 6 gives the ledger that does this: when the outside count stops, the horizon's entropy is the registrations the outside can no longer make, and the absorption of a crossing pattern is one of them whether or not anything beyond the cut absorbs it. The sentence "light that is never absorbed does not gravitate" in (c) is therefore retired as the programme's reading; (c)'s theorems remain true of the absorbers' ledger, and the measured values above are what that ledger would have cost. That ledger is section AC: the lost registrations of an unread pattern are counted in full (`capacity_of_stream`), and the count agrees with the absorbers' ledger exactly when `f = 1` (`capacity_eq_absorbers_iff`).


### Named hypotheses (N)

`Absorbers.ledger` (the horizon's count of a crossing pattern is its absorber's registrations at the floor) and `AbsorbedBeyond` (`f = 1`) in (c); `hpaid` (the registration's heat is drawn from the absorbed energy) in (d). `Expansion.NullNull` (the null–null equation on a flat homogeneous expansion) in (f). `EnergyIsTickCost` is not new: (b) restates it as the saturated budget bound.

### NOT SHOWN (N)

* That registrations of what crosses saturate the budget bound (all of the boost energy as heat at the floor). This is the remaining content of `EnergyIsTickCost` and of `Absorbers.ledger`.
* The `2π` of `T_U` from the substrate.
* That the outside record's loss of an unread pattern is its absorber's count (`ledger`), or a value of `f` for any physical radiation.
* A record's count that is zero for `d` steps and then advances: impossible for `cutCount` of a reversible whole with an overwrite record (`no_delayed_count`); open for records with memory.
* Which energy pays the heat of an absorption.

### Referee objections (N)

1. **The ledger for light is chosen to make the pricing work** (referee). Partly: `ledger` is a named hypothesis and is labelled. What is not chosen: that the count ratio cancels (`absorbed_bits_rate`), the exact `iff f = 1`, and the obstruction for the ledger the programme had (`unabsorbed_flux_fails`).
2. **Bisognano–Wichmann already gives `2π/ln 2`** (referee). As a COMPARISON, yes. Here it is the saturated Landauer bound at `T_U`; the bound is proved, the saturation is the hypothesis.
3. **The quarter-turn witness is a discretisation** (referee). Yes; it shows that one mode's turns fix no count. `CommitLaw.inside_per_commit` gives the continuous case for commits.
## P. Space as unrecorded exchange; the horizon as its measurement

Premise 18 (author, 19 December 2026): the spatial portion of spacetime is energy swapped around in a mode of oscillation that does not leave a record; at a black hole event horizon it does, the exchange there is a dimensional collapse to a measurement, and the result is an area in place of a three-dimensional volume. Lean: `RegistrationHeat/ExchangeSpace.lean`, `RegistrationHeat/HorizonCollapse.lean`. No record cells are placed in the bulk: modes on either side of a cut hold states and exchange them, and the only record is the cut's. Premise 18 is the input; what follows says what the model then forces.

### (a) Exchange, and the exact condition for leaving no record

A cut sees the whole through `π : Ω → R` (its description, `R` finite); `descRecord π` is the record that holds the cut's current description and nothing else. `Recoverable T π`: the cut's description before a step is a function of its description after it, so the cut can undo the step from what it holds. `OneWay T π`: two states the cut tells apart are not told apart after the step. THEOREMS: `recoverable_iff_not_oneWay`; `desc_tick_iff_oneWay` (for a whole whose step is onto, every reversible whole among them, the description record ticks at step `k + 1` exactly when the step is one-way); `desc_count_zero_iff` (its count is zero at every step exactly when the step is not one-way).

The exchange `exchange σ` moves the content of mode `j` to mode `σ j` (modes of any index type, finite or infinite, each in one of finitely many states `S`). It is a bijection; a swap is its own inverse (`swap_involutive`); with one energy function for all modes the energy is conserved (`energy_conserved`, `region_energy_conserved`). THEOREMS, "the spatial portion leaves no record": for every permutation that maps a finite region `Q` onto itself, however many modes it moves and whatever energy it carries, the record of `Q`'s description has count zero at every step and exports no heat (`region_count_zero`, `region_heat_zero`); a cut whose modes the exchange does not move keeps, for every record that reads it, the count it would keep if nothing moved (`outside_adds_no_ticks`, from `light_adds_no_ticks`), and two states that differ only off the cut give every such record the same history (`outside_blind`, from `record_blind_iff`). Exact condition: an exchange keeps no count for the cut's description exactly when the cut can undo it; both partners of every exchange it reads in the cut, or neither, suffice.

### (b) Which modes can exchange

THEOREM `exchange_conserves_iff`: when each mode has its own energy function (ground state at zero), an exchange conserves the energy of every configuration exactly when it moves content only between modes with the same energy function. `no_exchange_of_injective`: if no two modes share one, the identity is the only energy-conserving exchange. In the prime oscillators every character has its own frequency (`PrimeDuality.frequency_injective`); section M's `tied_conserved` is the same fact for unitaries. So the exchange of premise 18 moves energy among copies of one frequency, never between distinct prime characters, and a cut that keeps a set of primes, which registers all copies of a character or none, is never crossed by it. The cut a horizon makes divides copies of one mode, not primes. A construction of such copies from the prime oscillators is NOT SHOWN.

### (c) THEOREM: a one-way exchange is a registration

* `oneWay_kept_by_whole`: two states a one-way step merges for the cut remain distinct in the whole (injective step): they differ only beyond the cut. The merge is a dimensional collapse of the cut's description (premise 0, `tick_iff_collapse`); nothing is lost from the whole.
* `oneWay_registers`: a one-way step makes the description record tick at every step after the first, and on some realised branch every implementing process exports heat, at least `k_B T ln 2` per bit counted (`cut_tick_iff_heat`, `cut_step_heat_ge`).
* `registers_iff_cannot_undo`: the description record's count is zero throughout exactly when the cut can undo the step; otherwise it ticks at every step after the first.
* `finite_whole_returns`: a whole with finitely many states returns every state after a common period, so nothing is lost forever (`LostForever`) for any cut. A horizon needs a whole with infinitely many states.

What "one-way" means in the model, exactly: `OneWay` per step for the cut's description; `LostForever` (told apart now, never again) for the horizon. They differ, and (e) shows the difference matters.

### (d) THEOREM: the count, and why it is an area

For a finite region `Q` held by the cut and an exchange `σ`, `crossCount σ Q` is the number of exchange links that carry content out of `Q`. `card_compat_exchange`: at each step after the first, the descriptions the record must merge are those that agree on every mode whose content stays in `Q`, `|S|^crossCount` of them. `stepMergedBits_exchange`: the record merges exactly `crossCount σ Q · log₂ |S|` bits a step. **Bits registered per step = crossing links × bits per link**, with no locality assumed; `count_exchange` gives `t · crossCount · log₂ |S|` up to step `t + 1`, and `tick_iff_crossing` says it ticks exactly when some link carries content out.

On `ℤ^D` with the box `[0, N)^D`: if the exchange is `Local` (each content moves at most one step in each direction), at most `N^D − (N − 2)^D ≤ 2D N^(D−1)` links cross (`crossCount_le_boundary`, `crossCount_le_area`). The conveyor attains `N^(D−1)` (`crossCount_conveyor`); a non-local jump by `N` empties the box at once, `N^D` (`crossCount_jump`). `area_not_volume` collects the three: at `D = 3`, at most `6 N²`, exactly `N²` for the conveyor, `N³` for the jump, in units of `log₂ |S|`.

So "an area instead of a 3D volume" is a theorem from two inputs: locality of the exchange (the jump shows it is needed) and the dimension `D` of the exchange graph. The record's `d = 3` is derived elsewhere (`CancellationMeet.coincidence_iff_dim`); that the exchange graph has the same dimension is NOT SHOWN. The `D − 1` is then a theorem: the record of a cut is indexed by what crosses it, and with local exchange only the boundary layer crosses.

The nine-fourths arithmetic (`conveyor_crossing_time`, `nine_fourths_reading`): under the conveyor the box registers its whole content, `N^D log₂ |S|`, over `N` steps, one face a step. With D¹⁵'s linear size `N = n^{3/4}` at `D = 3`: `n^{3/2}` per step at the face, `n^{9/4}` over a crossing time of `n^{3/4}` steps. This matches D¹⁵'s `T² = n^{3/2}` cut and `T³ = n^{9/4}` crossings per crossing time, now with nothing registered in the bulk. The linear size `n^{3/4}` remains D¹⁵'s reading.

### (e) One-way forever forces every finite record; two-way does not

`forced_count_ge` (THEOREM): if what arrives at the cut is independent of what the record holds (`FreshInflow`), every finite record that keeps its latest observation (`KeepsLatest`) has count at least `Σ_{k<t} log₂ |obs_k| − log₂ |M|` by step `t`. For the inflow whole (layers `r ∈ ℤ`, content of layer `r + 1` moves to `r`, the cut reading layer `0`): what crosses never returns (`inflow_lostForever`), and every such record of any finite memory has count `≥ t · |Y| · log₂ |S| − log₂ |M|` for a horizon of `|Y|` links with `|S|` states each (`horizon_count_ge`), unending (`horizon_unending`); the layer's own description record merges exactly `|Y| log₂ |S|` bits a step and pays at least `k_B T ln 2` per bit (`horizon_desc_heat`).

Against it, `swap_dichotomy`: for a swap of the cut's mode with a mode beyond it (two-way across the cut), the description-only record ticks every step, but a record with one more slot, which still keeps its latest observation, has count zero at every step (`twoWay_buffer_count_zero`, for every whole that returns after two steps). So: two-way exchange need not be registered by a finite record; exchange that is one-way forever must be, by every finite record that keeps what the cut sees, at the rate links × bits per link. This is the model's form of "unless you're at a horizon". The general statement (a record can avoid ticks whenever what leaves returns, at any delay) is NOT SHOWN beyond period two.

### (f) Consequences for the unification path

**(1) `AreaIsCount` / `CellsAreRegistrars` for the model's horizon: not supplied.** The model's horizon record is a count whose size is the number of crossing links, by theorem: cells exist only on the horizon. But what it gives is a rate fixed by the links the horizon holds (`horizon_desc_heat`: `|Y| log₂ |S|` per step), the held-not-gained situation of D¹⁵ again, now with the bulk unregistered. `fixed_rate_not_gain` (THEOREM): reading the step count as the parameter along a null generator, a horizon registering at a fixed rate per step stays within a bounded distance of a `CrossSection`'s gain (`σ δA`, quadratic along the ray) only if that generator does not focus and the rate is zero. So `einstein_iff_bounded_mismatch` and `einstein_of_arrival_cells` cannot be applied with the model's count as `c`. Remaining inputs: (i) a horizon whose link number grows by what crosses it (a gain, which D¹⁶'s growth rule supplies for the record but `growth_rule_not_balance` shows is not enough); (ii) the geometric `δA = c k·R k`, still supplied by `HorizonGeometry` from a metric not built from the exchange; (iii) the identification of the record's step with the ray parameter.

**(2) Event horizon or every record's own horizon.** Every theorem above is quantified over the cut `π`: what makes a cut register is that content crosses it and does not return to it (`LostForever`, `FreshInflow`). Nothing in the model refers to a horizon shared by all outside records. An accelerated record loses access to what crosses its own horizon in the kinematics (`rindler_receives_iff`, `rindler_two_clocks`: the same capped `outsideRecord` as `Schwarzschild.record_eq_outsideRecord`), so if the substrate content beyond it never returns to that record, (c) and (e) apply and it registers. **Reading used: cut-relative.** On it, premise 18's "black hole event horizon" is the case in which the one-way cut is the same for every outside record, and the local theorems (a horizon through every point for the record accelerated there) stand. That the accelerated record's cut is `LostForever` in the substrate is NOT SHOWN: it needs the exchange graph to carry the record's worldline. **The choice is the author's.** If only event horizons register, the local derivation of Einstein's equation at every point loses its registrations, and what replaces it is NOT SHOWN.

### Inputs (P)

Premise 18. Locality of the exchange (`Local`) and the dimension `D` of the exchange graph. `FreshInflow` and `KeepsLatest` are conditions in theorem statements, satisfied by the inflow whole and the description record (`inflow_fresh`, `keepsLatest_desc`); they are not hypotheses about nature. Section P adds no named hypothesis structure.

### NOT SHOWN (P)

A construction of exchange (copies of one frequency) from the prime oscillators; that the exchange graph has the record's dimension 3; that a black hole event horizon or an accelerated record's horizon is a `LostForever` cut of the substrate; avoidance of ticks for returning content at delays other than two; `CellsAreRegistrars` or `AreaIsCount` for the model's horizon; the geometric `δA` from the exchange.

### Referee objections (P)

1. **A permutation of mode contents is not a field** (referee). The exchange is the simplest energy-conserving reversible transfer; a unitary that moves amplitude between degenerate modes is the quantum form, and (b) shows energy conservation forces degeneracy in either form. The theorems of (a), (c), (d) use only that the step is a bijection of the whole.
2. **The description record is one choice of record** (referee). (e) answers for horizons: under fresh inflow every finite record that keeps its latest observation is forced, not only the description record. For two-way exchange the buffer record shows the count is not forced.
3. **Locality is put in** (referee, and stated in (d)). It is; the jump shows the area fails without it. In this programme the exchange is what space is, so adjacency is one-step exchange; the lattice dimension is the further input.

## O. A 3+1 geometry with matter given first

Lean: `Geometry/ConformalTime.lean` (the curvature of `e^{2f(x⁰)} η` and a singularity statement), `RegistrationHeat/WitnessDust.lean` (the matter, the field equation, the horizon theorems).

Section M ends with the obstruction: patterns fit the metric witness `e^{2x⁰} η` in `d = 3` (`einstein_of_patterns_three`) and not in `d ≥ 4` (`no_patterns_fit`). Here the order is reversed. The matter is fixed first, by counting patterns of the substrate (§M(a): each pattern's tied-up energy is conserved), and a metric in `d = 4` is then checked against it. The metric's Ricci tensor is computed by the library (`Geometry.gamma`, `Geometry.ricci`); `T̂` is never defined from it. `x⁰` is a chart label; what any registering system counts along it is read from the metric.

### (a) The matter

| Result | Statement | Status |
| --- | --- | --- |
| `stream`, `isoMix` | A stream is a family of patterns with one covector `ℓ = ê₀ + s v êᵢ`, stress `matterT w ℓ` (§M(d)); `isoMix w v` is six equal streams, `±v` along each axis. | Definition |
| `isoMix_eq` | **The mixture identity.** `isoMix w v = p η + (ρ + p) ê₀ê₀` with `ρ = 6w`, `p = ρ v²/3`: no momentum density, no shear. | THEOREM |
| `mix_pressure_bounds` | For `w ≥ 0`, `v² ≤ 1`: `0 ≤ p ≤ ρ/3`. | THEOREM |
| `isoMix_rest` | At rest the streams are dust: `matterT (6w) ê₀`, `p = 0`. | THEOREM |
| `isoMix_light`, `matterT_eq_streamTensor` | At `v = 1` each stream's covector is null and the mixture is traceless; each term is section L's rank-one form `streamTensor w (η ℓ)`. | THEOREM |
| `dustT` | `N₀` patterns per coordinate cell at rest, energy `E` each (read as the conserved tied-up energy of §M(a); a parameter here, linked to §M through `dustPencils`, `E = act/τ₀`); a cell has frame volume `e^{3f}`, so `T̂ = N₀ E e^{−3f} ê₀ê₀`. | Definition |
| `lightT` | A MODEL of light, not derived from the substrate. Null patterns in the six directions delivering `R₀ e^{−f}` per coordinate cell to matter at rest that absorbs them: frame density `R₀ e^{−4f}`, as six null streams. The factor `e^{−f}` per pattern is an input. | Definition |
| `counts_per_cell` | `ρ_dust e^{3f} = N₀ E` and `ρ_light e^{4f} = R₀` at every point, by construction (the conservation law from the metric is `dust_conserved`). | THEOREM |

### (b) The metric and its curvature

`g = e^{2f(x⁰)} η` for any smooth `f` on all of `ℝ` (a `Profile`); `ConformalFRW` is `f = id`. COMPARISON: spatially flat FRW in conformal coordinates, scale factor `a = e^{f}`.

| Result | Statement | Status |
| --- | --- | --- |
| `gamma_eq`, `ricci_eq` | `Γ^a_{bc} = (δ_{b0} δ_{ac} + δ_{c0} δ_{ab} + δ_{a0} η_{bc}) f'`; `R_{bt} = (f'' + (d − 2) f'²) η_{bt} + (d − 2)(f'² − f'') δ_{b0} δ_{t0}`. | THEOREM |
| `Rhat_eq`, `einsteinL_00`, `einsteinL_ii` | In the frame `e^{−f} ∂_a`: `R̂ − ½ tr R̂ η + Λη` has energy entry `½ (d − 1)(d − 2) e^{−2f} f'² − Λ`, spatial entry `−(d − 2) e^{−2f}(f'' + ½ (d − 3) f'²) + Λ`, nothing else. | THEOREM |
| `null_Rhat` | `k·R̂ k = (d − 2) e^{−2f}(f'² − f'')(k⁰)²` on null `k`. | THEOREM |
| `dust_conserved` | The frame divergence of `dustT`, computed from the Levi-Civita connection of the metric, is zero everywhere, for **every** profile. The count per cell is the metric's conservation law; the field equation is not used. | THEOREM |

### (c) The field equation, and where it holds

Profile `f = log a`, `a(t) = A t² + B t`, on `t > ε > 0`, `A, B ≥ 0`, `A + B > 0`. COMPARISON: textbook dust (`A`) plus radiation (`B`) in conformal time; `B = 0` is `a ∝ (x⁰)²`.

| Result | Statement | Status |
| --- | --- | --- |
| `exists_profile` | For every such `A, B, ε` there is a smooth `f` on all of `ℝ` equal to `log a` on `t > ε` and constant on `t ≤ ε/2`. | THEOREM |
| `profile_jet` | On the region, `f' = a'/a` and `f'' = 2A/a − a'²/a²` for every smooth `f` equal to `log a` there: the curvature at a point of the region does not see the profile outside it. | THEOREM |
| `einstein_dust_light` | If `α N₀ E = 12A` and `α R₀ = 3B²`, then `R̂ − ½ (tr_η R̂) η = α (T̂_dust + T̂_light)` at every point with `x⁰ > ε`. | THEOREM |
| `dust_region_iff` | Dust alone, `a = t²`: the field equation with `Λ` holds at every point of the region exactly when `Λ = 0` and `α N₀ E = 12`. | THEOREM |
| `null_convergence_region` | On the region, `k·R̂ k > 0` for every null `k` (its value is `(12A/a³ + 4B²/a⁴)(k⁰)²`). | THEOREM |
| `no_global_nonneg_matter` | **Singularity for the class, `d ≥ 4`.** If `R̂ − ½ (tr_η R̂) η + Λη = α T` at every point of `ℝᵈ`, `α > 0`, with `T₀₀ ≥ 0` and `T₁₁ ≥ 0` everywhere, then `Λ = 0`, `f` is constant and `T = 0`. | THEOREM |
| `glued_flat` | Where a profile is constant (`t ≤ t₁`), `R̂ = 0` at every `x⁰ < t₁`: there dust with `α N₀ E ≠ 0` fails the field equation with `Λ = 0`, and `k·R̂ k = 0`. | THEOREM |
| `no_global_dust_light` | So for every profile: the field equation with dust and light (`N₀ E, R₀ ≥ 0`) at every point of `ℝ⁴` forces `N₀ E = 0`, `R₀ = 0`, `Λ = 0`, `f` constant. | THEOREM |

The singularity theorem's proof, in words. For `Λ > 0`, non-negative energy gives `|(e^{−f})'| ≥ (2Λ/((d − 1)(d − 2)))^{1/2}` everywhere, and no positive function on `ℝ` has a derivative bounded away from zero. For `Λ ≤ 0`, non-negative pressure makes `u = e^{(d − 3)f/2}` positive with `u'' ≤ 0` on all of `ℝ`, and such a function is constant. COMPARISON: the Friedmann statement that the scale factor reaches `0` or diverges at a finite conformal label; Hawking–Penrose is a related coordinate-free result, not this one. In `d = 3` the statement fails (`f = −e^{t}` has positive energy and pressure on all of `ℝ`; arithmetic, not formalised).

READING (premise 10). The theorem is about the chart: a profile that carries patterns covers only part of the label line `x⁰`, and the glued profile of `exists_profile` is where the matter-first equation stops holding. It makes no claim about what registers where the chart ends.

### (d) The horizon theorems for this instance

| Result | Statement | Status |
| --- | --- | --- |
| `clausius_region` | With `α = 2π/(ħη)` and the matter of (c), Clausius `δQ = T_U η δA` holds at every point of the region on every null direction, `δA` read along the metric's exact light rays (`ConformallyFlat.cong`). | THEOREM |
| `clausius_not_global` | For every profile and dust with `N₀ E > 0`, Clausius along those light rays fails at some point and direction of `ℝ⁴` (`conformal_clausius_iff_einstein` with `dust_conserved`, then `no_global_dust_light`). | THEOREM |
| `horizonAt`, `dustPencils` | The horizon geometry at a point (matter `T̂_dust(x)`, curvature `R̂(x)`, weight `c = pencilWeight A ε`) and section M's `MatterPencils` on it: `N = N₀ e^{−3f}` at rest, action `act` per tick, energy `act/τ₀` per pattern. `T_eq`, `n_eq`, `r_eq` and `weight_eq` hold by construction. | Definition |
| `horizonAt_deltaA_rays` | Its `δA` is the one read from the exact light rays. | THEOREM |
| `dust_flux_iff` | With `N₀ ≠ 0`: `flux_is_lost_heat` (`δQ = T_U ln 2 · bits`) on every null `k` at the point exactly when `act = ħ ln 2/2π`, at every point and for every profile (it does not use the field equation). | THEOREM |
| `dust_area_iff` | On the dust region, dust alone (`α N₀ act/τ₀ = 12`), the area law `bits = σ δA` on a null `k` exactly when `σ α act = 1`. | THEOREM |
| `sigma_iff` | With `act = ħ ln 2/2π` and `α = 2π/(ħη)`: `σ α act = 1` exactly when `σ = η/ln 2`. | THEOREM |

Which registration hypotheses are now theorems for this instance, and which remain named:

* `FluxIsBoostEnergy`: not separate (as in §M): the matter that crosses is the matter that makes `T`.
* `EnergyIsTickCost`, hence `flux_is_lost_heat`: still exactly the named condition `act = ħ ln 2/2π` (`dust_flux_iff`). Nothing here fixes a pattern's action per tick.
* Clausius on the region: a THEOREM (`clausius_region`), because the field equation holds there.
* The balance (the area law at density `σ`): a THEOREM on the region exactly at `σ = η/ln 2`, given the action per tick (`dust_area_iff`, `sigma_iff`). `CellsAreRegistrars` is equivalent to the balance given the heat law (`cells_iff_balance`); that equivalence is not instantiated for this instance in Lean.
* `NullConvergence`: a THEOREM pointwise on the region (`null_convergence_region`). On the glued profile of `exists_profile` it fails where `f` is constant (`glued_flat`: `R̂ = 0` there), so the global strict form used by the capstones of `WitnessSplit` does not hold for that metric.
* `weight_eq`, `T_eq`, `n_eq`, `r_eq`: satisfied by the construction of the instance, not by a theorem about the substrate.

### What this does and does not do for the circularity

It removes the circularity of the earlier consistency models for the curvature (the densities still use the metric's cell volume `e^{3f}`): `T̂` is built from counts (`N₀`, `E`, `R₀`) and is conserved by the metric's own connection, `R̂` is computed, and the field equation between them is a theorem. It is one consistent matter-first instance in `3 + 1`.

It is not a derivation. The profile `log (A t² + B t)` was chosen because it passes (COMPARISON: it is the textbook solution), and its scale is set by the matter (`12A = α N₀ E`, `3B² = α R₀`). Nothing in the substrate selects this metric, the coupling `α`, the action per tick, or `σ`. Clausius holds on the region because the field equation does; for dust alone the balance holds exactly at the chosen values `act = ħ ln 2/2π` and `σ = η/ln 2`. This is Jacobson's argument run from the field equation back to the registration statements, not the registration statements producing the field equation.

### Named hypotheses (O)

None new. Used where stated: `EnergyIsTickCost` as the condition `act = ħ ln 2/2π` (§M), the light model's factor `e^{−f}` per null pattern (an input of `lightT`), and the choice of profile on the region.

### NOT SHOWN (O)

* Light from the substrate (`lightT` is a model). The factor `e^{−f}` in the energy light delivers to matter at rest, from the substrate or from the metric's null congruences; and the conservation of `lightT` computed from the connection (it follows on the region from the field equation and the Bianchi identity, not formalised for this tensor).
* A metric whose profile the patterns select, rather than one checked against them.
* `cells_iff_balance` instantiated for this instance; the cross-section's registrars.
* Moving or mixed-speed matter with `0 < v < 1` against a metric (the mixture identity is proved, the geometry is checked only for dust and light).
* Static matter-first geometries (`StaticRicci`): not attempted.
* What registers past the end of the chart.

### Referee objections (O)

1. **The metric was solved for, then checked** (referee). Yes. The theorem shows the check is not empty: dust fixes `Λ = 0` and `α N₀ E = 12` on the region (`dust_region_iff`), and no profile on all of `ℝ` passes (`no_global_dust_light`).
2. **The region is a half-space** (referee). Proved necessary in this class: with non-negative energy and pressure no profile smooth on all of `ℝ` carries nonzero matter (`no_global_nonneg_matter`). *My view:* this is premise 10's case: the end of the chart is where the clocked `3 + 1` description ends, not an event the record registers.
3. **`e^{−f}` for light is put in by hand** (referee). Correct; it is listed as an input. For dust nothing is put in beyond the count per cell and the conserved energy per pattern, and the metric's conservation law agrees with that count (`dust_conserved`).

## Q. Ringdown: a horizon that has not finished measuring

Lean: `RegistrationHeat/Ringdown.lean`.

Premise 18 is the input: the spatial portion of spacetime is energy swapped around in a mode of oscillation that leaves no record; at a horizon the exchange is measured, a dimensional collapse, and the record is an area. The reading tested here is the lead's, not the author's: a ringing horizon is one whose exchange with the outside is not yet one-way. Near it one exchange mode still swings reversibly; at each label a part of it is registered at the horizon (count, heat, area), a part leaves as exchange that nothing reads (light, section L: no count, no heat, carried whole), and the rest swings on. Standard physics (quasinormal modes, the membrane paradigm, the area theorem) appears only as COMPARISON, with its source, and is not proved here.

**Verdicts.**
1. **The reading holds in the model, exactly.** The mode's normal modes carry the complex rate `ω = ±Ω − iγ` exactly at every label, with no shift of `Ω` when both sites are registered alike; the mode's energy falls per label by exactly the sum of the registered and escaped fractions; initial energy = registered + escaped + still swinging at every label; registered : escaped is `r : e` at every label. The extent of measurement is `θ = r/(r + e) = γ_reg/(γ_reg + γ_esc)`.
2. **When only the horizon side is registered** the frequency is shifted and the decay halved, and a horizon that registers too much per swing does not ring (`oneSite_ringing_needs`).
3. **`θ` is not D⁵'s stored fraction.** It enters the balance algebra the same way (one `θ` rescales; a `θ` that depends on the direction admits no constant), but its complement is unpaid light, while D⁵'s complement is merged information paid as heat. The two agree only at `θ = 1`.
4. **Whether Einstein's equation needs the horizon to be settled depends on when the matter side is charged.** Charged with the programme's own heat law (`flux_is_lost_heat`: the registrations the outside can no longer make), only registered energy is charged, and the balance holds at every label of the ringing; the area lags its settled value by exactly `θ ×` the energy still swinging. Charged with the energy that reached the horizon's exchange, the mismatch is exactly the swinging plus the escaped energy. With the escaped part removed (section L), it is `θ ×` the swinging energy, unbounded along every ray that rings at every finite label, finite summed over labels, and zero only when settled.
5. **Ticks space the real parts, not the imaginary parts.** A record that reads in whole thermal ticks (`δ = ħ/k_B T = 2π/κ` at the Unruh temperature) cannot tell `ω` from `ω + mκ`. The aliases are spaced by `κ` along the real (reversible) direction and share one decay rate. Under the NAMED HYPOTHESIS `ThermalMonodromy` the spacing moves to the imaginary parts, `(n + ½)κ` for a negative monodromy, and the real part is `(k_B T/ħ) ln |μ|`.
6. **ln 2, not ln 3.** With one quantum paying one cell (NAMED `OneQuantumOneCell`), the programme's one-bit cell gives a real part of `(k_B T/ħ) ln 2`. The standard asymptotic real part is `(k_B T/ħ) ln 3`. This is a discrepancy, stated in (e).
7. **Viscosity.** `η/s = θ ħ/(4π k_B)` for every `σ` and `κ`. It is the membrane value `ħ/(4π k_B)` exactly when all the shear is registered.

### (a) The model

The exchange mode is two sites `a` (horizon side) and `b`, with complex amplitudes and energy `|a|² + |b|²` in units of the mode's quantum. The swing `swing φ` is the reversible exchange `a ↦ cos φ a − i sin φ b`, `b ↦ −i sin φ a + cos φ b`, with `φ = Ω δ` per label step `δ`. The label is the model's parameter, not a time. At each label the mode meets a fresh horizon cell and a fresh outgoing mode, both resonant with it. A coupling that conserves energy connects only modes of equal frequency (`MatterSubstrate.entry_eq_zero_of_energyConserving`). The cell takes amplitude `√r`, the outgoing mode `√e`, and the mode keeps `√s`, `s = 1 − r − e`. The horizon reads a cell's energy and discards its phase. The outgoing mode is read by nothing: premise 15, used as a definition, as in L.

| Result | Statement | Status |
| --- | --- | --- |
| `energy_swing`, `swing_neg_swing`, `swing_injective` | The swing conserves energy and is undone by `swing (−φ)`. | THEOREM |
| `step_energy`, `step_injective` | One label of the whole (mode, cell, outgoing) conserves energy and is injective: the whole loses nothing. | THEOREM |
| `read_not_injective` | The horizon's read of a cell (its energy) is not injective: registration identifies cells of different phase, a dimensional collapse. | THEOREM |
| `sym_swing`, `anti_swing` | The swing multiplies `a + b` by `e^{−iφ}` and `a − b` by `e^{iφ}`. | THEOREM |
| `modeAt_energy`, `cellAt_energy`, `outAt_energy` | After `n` labels the mode holds `sⁿ E₀`; the cell written at label `k` holds `r s^k E₀`, the outgoing mode `e s^k E₀`. | THEOREM |
| `sym_modeAt_exact`, `anti_modeAt_exact` | For `s > 0`, `δ > 0`: after `n` labels the normal modes are `exp(−i ω n δ)` times their start, with `ω = Ω − iγ` and `ω = −Ω − iγ`, where `γ = −ln s/(2δ)`. Exact, and with no shift of `Ω`. | THEOREM |
| `modeEnergy_succ` | With `γ_reg = r/(2δ)` and `γ_esc = e/(2δ)` (half the fraction registered or escaped per label, per unit label), the mode's energy falls in one label by exactly `2δ(γ_reg + γ_esc)` of itself. | THEOREM |
| `gamma_bounds` | `γ_reg + γ_esc ≤ γ ≤ (γ_reg + γ_esc)/s`. The log rate and the sum of the rates differ by at most the factor `1/s`, and agree as the fraction lost per label goes to zero. | THEOREM |
| `extent_eq` | `γ_reg/(γ_reg + γ_esc) = r/(r + e)`. | THEOREM |

**The exact form.** The model gives `ω = ±Ω − i(−ln(1 − 2δ(γ_reg + γ_esc)))/(2δ)`. That is `Ω − i(γ_reg + γ_esc)` up to the factor bounded in `gamma_bounds`. The real part is unshifted because the coupling scales the whole mode and commutes with the swing.

**Why the decay is one-way and exactly exponential.** `BathLeak` couples one mode to a finite bath; what the mode loses returns (`shadow_regain_is_return`, `exact_return_lattice`), and a permanent leak needs a continuum limit that module does not take. Here the decay is exactly geometric at every label with no limit, because every label brings a fresh cell and a fresh outgoing mode. The one-way character is the growth of what the mode meets. READING: on the horizon side this is D¹⁶'s growing record, one new cell per registration.

### (b) One registering site: the frequency shift

When only the horizon side `a` is registered, one label is `oneSite φ q`: the swing, then `a ↦ q a` with `q = √s`.

| Result | Statement | Status |
| --- | --- | --- |
| `oneSite_charpoly` | Every eigenvalue `λ` satisfies `λ² − (1 + q) cos φ · λ + q = 0`. | THEOREM |
| `oneSite_ringing` | A ringing (non-real) eigenvalue has `|λ|² = q = √s` and `2 Re λ = (1 + √s) cos φ`. Each ringing normal mode decays at half the two-site rate, and its angle per label `φ'` has `cos φ' = (1 + √s) cos φ/(2 s^{1/4})`. | THEOREM |
| `shift_factor_ge_one` | `2√q ≤ 1 + q`, so `|cos φ'| ≥ |cos φ|`: registration at one side pulls the swing angle toward a multiple of `π`. | THEOREM |
| `oneSite_ringing_needs` | Ringing requires `(1 + √s)² cos² φ < 4√s`. Otherwise every eigenvalue is real and the mode does not ring. | THEOREM |

READING. A horizon that registers too large a fraction per swing does not ring. It takes the mode up without returning it.

### (c) Bookkeeping, the ledger, settling

| Result | Statement | Status |
| --- | --- | --- |
| `bookkeeping` | At every label `n`: `E₀ = registered(n) + escaped(n) + swinging(n)`. | THEOREM |
| `registered_eq`, `escaped_eq`, `registered_closed` | `registered(n) = r Σ_{k<n} s^k E₀`, `escaped(n) = e Σ_{k<n} s^k E₀`; `(r + e) registered(n) = r (E₀ − swinging(n))`. | THEOREM |
| `registered_escaped_ratio` | `e · registered(n) = r · escaped(n)` at every label. | THEOREM |
| `modeEnergy_tendsto`, `registered_tendsto`, `escaped_tendsto` | With `r + e > 0`: swinging `→ 0`, registered `→ θ E₀`, escaped `→ (1 − θ) E₀`, `θ = r/(r + e)`. | THEOREM |
| `swing_hasSum` | The swinging energy summed over all labels is `E₀/(r + e)`. | THEOREM |
| `registered_succ` | Between labels `n` and `n + 1` the registered energy grows by `r ×` the energy then swinging. | THEOREM |
| `horizonCount`, `horizonLedger` | The horizon's count, registered energy over a price per bit, is a `TickCount`; with heat `T k_B ln 2 ×` the count it is a reversible `RegistrationHeat` (`ofCount`). | Definition |
| `horizon_heat_eq_registered_iff` | The heat this ledger exports is the registered energy exactly when the price per bit is the Landauer floor `k_B T ln 2`. The escaped energy enters no count and no heat. | THEOREM |

The cells the horizon gains are its count (one cell per bit: D¹⁶'s growth rule). At `σ` cells per unit area the area gained by label `n` is `registered(n)/(price · σ)`. In section M's terms the registered energy is energy tied up at the horizon. The identification with `MatterSubstrate`'s `tied` for prime-torus patterns is not built (NOT SHOWN).

### (d) Pencils, the balance, and when the horizon is settled

`RingdownPencils d`: on each null pencil `k` of a local horizon, energy `E₀ k` reaches the horizon's exchange (quadratic along null rays, the scaling the heat law gives every count, `LostRegistrars.bits_smul`), with fractions `r k`, `e k` that are constant along each ray. `energies_eq`: the pencil's energies are those of model (a).

There are three ways to charge the matter side of the balance.

| Charge | Mismatch at label `n` (charge − registered) | Result |
| --- | --- | --- |
| Registered energy only: what `flux_is_lost_heat` charges, the registrations the outside can no longer make. Swinging energy is still exchangeable with the outside; escaped energy reaches it. | `0` at every label, by construction (the charge is the registered energy) | Balanced throughout the ringing. The area lags its settled value by exactly `θ × swinging(n)` (`mismatch_eq`), and approaches it at twice the amplitude decay rate. |
| What does not escape, `θ E₀` (section L: unabsorbed light charges nothing) | `θ × swinging(n)` (`mismatch_eq`) | `→ 0` (`mismatch_tendsto`); summed over labels `θ E₀/(r + e)` (`mismatch_hasSum`); quadratic along null rays (`mismatch_smul`); **unbounded along the ray of every pencil that rings** at every finite label (`ringing_unbounded`), and so not bounded on the cone (`not_bounded_of_ringing`, through D¹²'s `quadratic_bounded_vanish`) |
| All that reached the horizon, `E₀` | `swinging(n) + escaped(n)` (`mismatch_full_eq`) | settled value `(1 − θ) E₀`, quadratic along rays, zero only when `θ = 1` |

| Result | Statement | Status |
| --- | --- | --- |
| `settled_gain_eq` | The settled gain is `θ ×` the full charge `E₀`. This is the form of D⁵'s `gained_of_saturated`, with the ringdown's `θ`. | THEOREM |
| `settled_rescaled` | One `θ₀ > 0` on a pencil: the full charge is the settled gain over `θ₀` (the form of D⁵'s `balance_rescaled`). | THEOREM |
| `settled_no_constant_of_varying` | Two ringing pencils with different `θ`: no single constant relates the settled gain to the full charge on both (the form of D⁵'s `no_balance_of_varying`). | THEOREM |

**Stated precisely.** On the route of D¹² and D¹⁶, Einstein's equation at `σ` holds exactly when, at every point, the registrations charged and the cells gained differ by an amount bounded along every null ray (`einstein_iff_bounded_mismatch`). For a ringdown:
* With the programme's own charge (lost registrations), the mismatch is zero at every label. Ringing does not break the balance. What ringing does is delay the area: the area at label `n` is short of its settled value by `θ × swinging(n)`.
* With a charge made when energy reaches the horizon's exchange, net of what escapes, the mismatch at every finite label is `θ × swinging(n)`, quadratic along rays and nonzero on every pencil that rings. So it is not bounded, and the reduction gives Einstein's equation only for the settled horizon (the label limit). The lead's reading that "the unregistered remainder along a ray is bounded" is **false at every finite label**. The nearest true statements are that its sum over labels is finite (`mismatch_hasSum`) and that it tends to zero (`mismatch_tendsto`).
* With the full charge `E₀`, the settled horizon is balanced only at `θ = 1`. One `θ` rescales the charge, which is D⁵'s branch S. A direction-dependent `θ` admits no constant.

**`θ` against D⁵.** D⁵'s `MergesFraction θ` splits what the record absorbs into the part kept (`θ`) and the part merged (`1 − θ`), and the merged part is paid: heat `≥ k_B T ln 2` per bit (`heat_ge_merging`). The ringdown's `1 − θ` is not absorbed by the horizon at all. It leaves unread and pays nothing: the horizon ledger's heat is the registered energy only (`horizon_heat_eq_registered_iff`). So `θ_ring` is D⁵'s `θ` in the balance algebra (the three theorems above have the same form), and it is not D⁵'s `θ` in the heat. The two agree only at `θ = 1`. The composition with `einstein_iff_bounded_mismatch` is not built in Lean: there the cell counts are whole numbers, and here the counts are real.

COMPARISON (standard, not proved here). In general relativity the horizon area grows during ringdown at second order in the perturbation, as the square of the mode's amplitude, so it approaches its final value at twice the amplitude decay rate (Hawking and Hartle, Commun. Math. Phys. 27, 283 (1972), for the tidal heating of a horizon; the area theorem, Hawking, Phys. Rev. Lett. 26, 1344 (1971)). The model's area deficit `θ s^n E₀/price` decays at rate `2γ` per unit label, the same structure.

### (e) Ticks, temperature, and the quasinormal spectrum

| Result | Statement | Status |
| --- | --- | --- |
| `same_record_iff` | A record that reads `e^{−iωt}` at whole ticks of length `δ` gets the same factor per tick from `ω₁` and `ω₂` exactly when `ω₁ − ω₂ = m · 2π/δ` for an integer `m`. | THEOREM |
| `same_record_im` | Such frequencies have the same imaginary part. | THEOREM |
| `alias_spacing_unruh` | At the Unruh thermal tick `δ = ħ/T_U = 2π/κ` (`k_B = 1`, `Unruh.unruhTemperature`) the spacing `2π/δ` is `κ`. | THEOREM |
| `gamma_mul_tick` | With the label step the thermal tick of a ledger, `γ = (k_B T/ħ)(−½ ln s)`: the decay rate is the tick rate times half the log of the fraction lost per tick. | THEOREM |
| `ThermalMonodromy μ τ ω` | Continued one thermal tick `τ` along the measurement axis (fold premise 2: the real coordinate is the measurement axis), the mode `e^{ωt}` returns multiplied by `μ`: `e^{ωτ} = μ`. | NAMED HYPOTHESIS (a reading) |
| `monodromy_re` | Under it, `Re ω = ln ‖μ‖/τ`. | THEOREM |
| `monodromy_neg_iff`, `half_offset_unruh` | `e^{ωτ} = −m` (`m > 0`) ⇔ `Re ω = ln m/τ` and `Im ω = (2n + 1)π/τ` for some integer `n`. At `τ = 2π/κ` this is `Re ω = κ ln m/2π = (k_B T/ħ) ln m` and `Im ω = (n + ½)κ`. | THEOREM |
| `model_monodromy` | For the model's `ω = Ω − iγ`: the monodromy `−m` holds ⇔ `Ωτ = ln m` and `γτ = (2n + 1)π`. Along the measurement axis the swing frequency sets the modulus and the decay sets the phase. | THEOREM |
| `survival_of_offset` | If `γτ = (2n + 1)π`, the fraction surviving one tick is `s = e^{−2π(2n+1)}`. | THEOREM |
| `OneQuantumOneCell ħ k_B T ω_R m` | One quantum `ħ ω_R` of the real part pays exactly one registered cell of `m` states at the Landauer floor: `ħ ω_R = k_B T ln m`. | NAMED HYPOTHESIS |
| `oneQuantum_iff_modulus` | It is the statement `e^{ω_R ħ/(k_B T)} = m`: the monodromy's modulus is the cell's number of states. | THEOREM |
| `bit_cell_iff`, `bit_cell_ne_three` | With the programme's one-bit cell (`σ = 1/a²`, `a² = 4ħG ln 2`, D¹⁵), `ħ ω_R = k_B T ln 2`, which excludes `ħ ω_R = k_B T ln 3`. | THEOREM |

**Answer to "are the decay rates of successive modes spaced by κ?"** In the substrate model, no. The model has one complex rate per normal mode. A record that reads in whole thermal ticks sees it only modulo `κ` in the real part (`same_record_iff`, `alias_spacing_unruh`), so its copies are spaced by `κ` along the reversible direction and share one decay rate. The decay rate is fixed by the fraction lost per tick (`gamma_mul_tick`). The spacing moves to the decay axis only under `ThermalMonodromy`, which continues the mode along the measurement axis by one tick. There, exactly for every `n`, the imaginary parts are spaced by `κ`, offset by `½` exactly when the monodromy is a negative real number, and the real part is `(k_B T/ħ) ln |μ|`.

COMPARISON (standard, cited, not proved here). The highly damped quasinormal frequencies of a Schwarzschild black hole of mass `M` (`G = c = ħ = k_B = 1`, `T_H = 1/8πM`, `κ = 1/4M`) are `ω_n ≈ T_H ln 3 − i(n + ½)κ` as `n → ∞`. This was found numerically by Nollert, Phys. Rev. D 47, 5253 (1993), `Mω ≈ 0.0437123 − i(2n + 1)/8`; identified with `ln 3/8π` by Hod, Phys. Rev. Lett. 81, 4293 (1998); confirmed by Motl, Adv. Theor. Math. Phys. 6, 1135 (2003), arXiv:gr-qc/0212096; and derived by Motl and Neitzke, Adv. Theor. Math. Phys. 7, 307 (2003), arXiv:hep-th/0301173, from the monodromy condition `e^{ω/T_H} = −3` for scalar and gravitational perturbations. The lowest `ℓ = 2` mode is `Mω = 0.37367 − 0.08896 i` (Leaver, Proc. R. Soc. Lond. A 402, 285 (1985)), so `Im ω/κ ≈ 0.356`, not `½`.

**Which parts the model reproduces.**
* The **spacing `κ`**: as a theorem of the tick record, but on the real axis (aliases). On the imaginary axis it holds only under `ThermalMonodromy`. Under that hypothesis it is exact for every `n`, which the lowest overtone contradicts (`0.356 κ`, not `½ κ`). So `ThermalMonodromy` with one `μ` can hold at most asymptotically, and that restriction is not derived.
* The **offset `½`**: under `ThermalMonodromy`, exactly when `μ` is a negative real number (`monodromy_neg_iff`). The sign is not derived from the model. NOT SHOWN.
* The **real part**: under `ThermalMonodromy` it is `(k_B T/ħ) ln |μ|`. Under `OneQuantumOneCell` with the programme's one-bit cell, `|μ| = 2` and the real part is `T ln 2`, where the standard value is `T ln 3`. **This is a discrepancy.** The values are `0.0276/M` (`ln 2/8π`) and `0.0437/M` (`ln 3/8π`, Nollert's number), which differ by the factor `ln 3/ln 2 ≈ 1.585`.

**What would resolve it.** The asymptotic spectrum is a consequence of Einstein's equation for perturbations of a settled horizon, and the programme derives that equation in the settled limit. So if the programme's field equation holds there, the spectrum is the standard one, and the hypothesis that fails is `OneQuantumOneCell` at `m = 2`: one highly damped quantum then pays `ln 3/ln 2 ≈ 1.585` bits, not one. There are two ways to make it pay exactly one cell:
1. The cell has three states. D¹²'s first-blank cell already has three values (blank, 0, 1; `tick_blank_gap`): its state count gives `ln 3` per cell, while its filled content gives `ln 2`. If a ringing quantum is priced at the cell's state count and not at its filled content, `m = 3` and the standard real part follows. That would also change `a² = 4ħG ln 2` to `4ħG ln 3` wherever the cell's content enters.
2. The quantum is not the real part. COMPARISON: Maggiore, Phys. Rev. Lett. 100, 141301 (2008), argues that the relevant frequency is `|ω|`, which is dominated by the imaginary part, giving an area quantum `8π` in Planck units, not `4 ln 3`.

Neither is derived here. The check is sharp: a derivation, from the record, of what one ringing quantum pays (the cell's content or its state count) settles it.

### (f) Viscosity: the registration of shear

Premise 9: viscosity is the measurement. `ShearRegistration` has these inputs: the horizon's shear budget `X = ∫ σ_v² dv dA` in its Killing label `v`; the area `dA` the shear focuses, with the NAMED HYPOTHESIS `focusing`, `dA = X/κ` (Raychaudhuri's shear term written in the Killing label: affine shear `σ_λ = σ_v/(κλ)`, so `∫ λ σ_λ² dλ = (1/κ) ∫ σ_v² dv`); `σ` cells per unit area; the fraction `θ` of the shear-focused area that is registered; and heat at the Landauer floor at `T_U = ħκ/(2π k_B)`. The viscosity is defined by setting the registered heat equal to the viscous dissipation `2η ∫ σ_v² dv dA`. The entropy density is `s = k_B ln 2 · σ`. The heat is exported from the horizon's record; nothing leaves the whole (the exchange conserves energy, `step_energy`).

| Result | Statement | Status |
| --- | --- | --- |
| `viscosity_eq` | `η = θ ħ s/(4π k_B)`. `σ` and `κ` cancel. | THEOREM |
| `eta_over_s` | `η/s = θ ħ/(4π k_B)`. | THEOREM |
| `eta_over_s_membrane_iff` | `η/s = ħ/(4π k_B)` ⇔ `θ = 1`. | THEOREM |
| `viscosity_newton` | With `k_B ln 2 σ = k_B/(4ħG)`, `η = θ/(16πG)`. | THEOREM |
| `viscosity_eq_zero_iff` | `η = 0` ⇔ `θ = 0`: no registration, no viscosity. | THEOREM |

The `1/4π` is `1/2π` from `T_U = ħκ/2π` times `1/2` from the `2` in `2ησ²`. The boost weight `κ` of the focusing cancels the `κ` of the temperature.

COMPARISON (standard, not proved here). The membrane paradigm gives a horizon a shear viscosity `η = 1/16πG` (Damour, Phys. Rev. D 18, 3598 (1978); Thorne, Price and Macdonald, *Black Holes: The Membrane Paradigm*, Yale (1986)), and with `s = 1/4G`, `η/s = 1/4π` (`ħ = k_B = 1`). Eling, Guedens and Jacobson, Phys. Rev. Lett. 96, 121301 (2006), arXiv:gr-qc/0602001, obtain the same `η` from the shear term of Raychaudhuri's equation with Clausius' relation, which is the route formalised here. Kovtun, Son and Starinets, Phys. Rev. Lett. 94, 111601 (2005), arXiv:hep-th/0405231, conjecture `1/4π` as a lower bound. The model reproduces `1/4π` exactly when `θ = 1`, and gives `θ/4π` otherwise. READING, not shown: if the shear of a ringing horizon is registered with the ringdown's `θ < 1`, its `η/s` is below `1/4π`. That the shear's registered fraction is the ringdown's `θ` is NOT SHOWN.

### Named hypotheses (Q)

`ThermalMonodromy μ τ ω` (a reading of fold premise 2); `OneQuantumOneCell ħ k_B T ω_R m`; `ShearRegistration.focusing` (Raychaudhuri's shear term in the Killing label). Constructions, not hypotheses: the collision model (a fresh resonant cell and a fresh outgoing mode at every label), the horizon's read (energy, phase discarded), the price per bit of `horizonCount`, and the three charges of (d). The structure `RingdownPencils` takes `E₀` quadratic along null rays and `r`, `e` constant along rays as inputs.

### NOT SHOWN (Q)

* The collision model from the oscillators of the whole. The fresh cell and outgoing mode at each label are the model's rule. It is the one-way supply that `BathLeak`'s finite bath lacks.
* Which coupling the horizon has: both sites (no shift) or one side (shift, halved decay, an overdamping threshold).
* The values of `r` and `e` from the geometry. The model takes them as fractions per label.
* `ThermalMonodromy` from the model, its sign, and why it could hold only asymptotically.
* What one ringing quantum pays (content `ln 2` or state count `ln 3`). See (e).
* The registered energy as `MatterSubstrate`'s tied-up energy of prime-torus patterns.
* The composition with `einstein_iff_bounded_mismatch` (whole-number cell counts there, real counts here).
* That a ringing horizon's shear is registered with the ringdown's `θ`.
* Polarisation, angular dependence and the `ℓ` of the mode. The model has one mode.

### Referee objections (Q)

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **General relativity holds exactly during ringdown** (referee). Linearised Einstein equations hold at every moment of a ringing black hole, and only the equilibrium Clausius relation fails off equilibrium (Eling, Guedens and Jacobson add internal entropy production). *My view:* this agrees with (d). With the programme's own charge (lost registrations) the balance holds at every label, and ringing only delays the area. The failure at finite label appears only if energy is charged when it reaches the near-horizon exchange, before it is registered. The model does not say which charge the geometry uses during ringing, so neither a deviation from general relativity nor its absence is a prediction here.
2. **`θ` is put in** (referee). Yes: `r` and `e` are inputs. What is derived is that the complex rate, the energy split, the settled limits and the mismatch all follow from those two numbers with no further freedom, and that `θ` is not D⁵'s merged fraction.
3. **The monodromy is the result in disguise** (referee). It is named as a hypothesis and labelled a reading. The theorems show what it gives (real part, spacing, offset) and that it is contradicted by the lowest overtone if taken for every `n`.
4. **`ln 2` is just wrong** (referee). It is wrong under `OneQuantumOneCell` with a one-bit cell, if the standard spectrum holds. That is the reason the discrepancy is stated with what would resolve it, rather than hidden.

### Predictions (Q)

1. **The ratio of radiated to absorbed energy during a ringdown is `(1 − θ)/θ` at every label, not only at the end** (`registered_escaped_ratio`). The decay rate is the sum of the two rates, and the extent of measurement is `γ_reg/γ` to within `gamma_bounds`. With the horizon flux and the flux at infinity of a single mode measured separately, `θ` is the fraction of the mode's lost energy that crossed. This matches the stock structure for a single mode; it is a consistency check, not a distinction.
2. **The horizon's area lags its settled value by exactly `θ ×` the energy still swinging, and the summed lag is finite** (`mismatch_eq`, `mismatch_hasSum`). Einstein's equation on the registration route is exact throughout with the lost-registration charge, and exact only after settling with the charge at arrival.
3. **A horizon registered at one side does not ring if it registers too much per swing** (`oneSite_ringing_needs`). Where it rings, its frequency is pulled down from the swing's frequency by the factor in `oneSite_ringing`.
4. **The sharp, checkable point**: under `OneQuantumOneCell` the programme's bit cell predicts a highly damped real part of `T_H ln 2 = 0.0276/M`, against the computed `T_H ln 3 = 0.0437/M`. As it stands this is in conflict with Nollert's numerics, and it is resolved only by a three-state cell or by a different quantum. See (e).

## R. The horizon has no interior: the boundary record and area as a count of exchange links

Lean: `RegistrationHeat/BoundaryRecord.lean` (the record, what forces it, interior against boundary), `RegistrationHeat/LinkArea.lean` (area as links, the capstone, which cuts), `RegistrationHeat/AreaMetric.lean` (the metric from its areas, at a point). Standard physics appears only as labelled COMPARISON.

**Verdict.** The assumed statement (`CellsAreRegistrars` ≡ `AreaIsCount` ≡ the balance) is **moved, not derived**, and it is split. With the boundary record it becomes a THEOREM of the model given two named statements, (ii) `CrossedAreLost` and (iii) `LinkMetric`; each alone is strictly weaker than the balance (machine-checked witnesses), and given (ii), (iii) is equivalent to it (`linkMetric_iff_balance`). What is new is where (iii) now lives: with the metric defined as the one whose areas count exchange links (§(e)), (iii) is a statement about the exchange graph alone, and its algebraic core at a point is proved, including a condition that the cubic exchange lattice of section P fails. If the metric is the link metric, the cross-section's area change is its link gain by definition, and Raychaudhuri's `δA = c k·R k` is then a theorem of geometry for that metric; (iii) reduces to the existence of the link metric. The content now sits in exactly three places: (i) `NoInterior` (the proposed premise, §(b)); (ii) `CrossedAreLost` (section N's saturation); (iii′) that the link counts, the horizon's registered links included, are the areas of one smooth Lorentzian metric whose null generators are the signal rays (`LinkAreasQuadratic` at a point, proved to be a genuine constraint; its Lorentzian form, smoothness and the lapse NOT SHOWN).

**The lead's reading of premise 18** (the lead's, not the author's words). "A dimensional collapse to a measurement … an area instead of a 3D volume": at a one-way cut what crosses is not stored in a volume behind the cut; the record of it is the boundary, each registered bit remaining one exchange link to the outside. Sections D¹⁵ and P stored what crossed in an interior, so the links `L` a cut holds and the bits `N` it has registered obey `L ∝ N^{(D−1)/D}`, or `L` is fixed (`fixed_rate_not_gain`). COMPARISON (standard): a black hole's area is proportional to the entropy it has absorbed, `L ∝ N`.

### (a) The boundary record (THEOREMS)

`Storage E O` is a record behind a one-way cut as an exchange graph: entries `E` (modes holding what crossed), outside modes `O`, `out e` the outside modes entry `e` has an exchange link to, `behind e` the entries it has a link to; `links` counts links from the record to the outside. Two **NAMED HYPOTHESES**: `NoInterior` (every entry has exactly one link to the outside and none to an entry behind it) and `EntryPerBit E₀ c t` (the entries are the starting ones and one for each unit that crossed at each step `k < t`, and nothing else). From these local conditions, by counting:

* `links_eq_start_add_crossed`: `L_t = L₀ + Σ_{k<t} c k`. Links held = links at the start + units crossed, exactly.
* `links_gain_eq_bits`: for an exchange `σ` and the cut's region `Q`, with one entry per link carrying content out (`crossCount σ Q` per step, section P), `L_t · log₂ |S| = L₀ · log₂ |S| + count(t + 1)`, the count of the cut's description record (`count_exchange`). The unit is one link per `log₂ |S|` bits, one mode's content; for `|S| = 2` one link per bit.
* `boundary_links_linear`: `L₀ + N` links after `N` units.

### (b) Which premises force it

Each part separately.

* **At least one entry per unit: THEOREM from premise 0.** At the inflow horizon of `|Y|` links with `|S| ≥ 2` states each, every record that keeps its latest observation and pays no forced heat up to step `t` (count zero) has `log₂ |M| ≥ t · |Y| · log₂ |S|` (`zero_count_capacity_ge`, from `horizon_links_count_ge`); if its memory is the states of `|E|` modes, `|E| ≥ t · |Y|`, one entry per unit crossed (`zero_count_entries_ge`). A record held in a fixed set of entries pays forever (`fixed_entries_unending`): that is the interior store of a fixed size, and the fixed face of section P. D¹²'s first-blank record pays nothing exactly when it has at least one entry per arrival, so the least such record has exactly one (`least_entries_zero_heat`).
* **No entry without a unit (the upper half of `EntryPerBit`): NOT SHOWN.** Spare entries cost no heat (`growth_heat_zero_iff`), so least forced heat does not exclude them. D¹²'s `balance_iff_spare_bounded` says what they would cost the balance: nothing if boundedly many per ray. A blank entry made no distinction, so on premise 0 it is not a registration; whether a mode that registered nothing can still hold an exchange link of the horizon is the open point.
* **`NoInterior`: NOT SHOWN.** Reversibility does not select: the interior store of section P is a bijection of the whole (`interior_reversible`). Least forced heat does not select: an entry with a second link, or behind another entry, costs nothing. The nearest true statement: *if the outside's record is held in modes it can still exchange with, each by one link, then least forced heat forces the links to grow by at least one per unit crossed* (`zero_count_entries_ge` with `M = E → S` the states of the linked entries). An interior entry is not part of that record, and a record without it is a fixed store, which pays forever (`fixed_entries_unending`).

**The premise the author would have to state** (in his vocabulary; a proposal, not his words): *at a horizon, what crosses is registered only by modes that stay in exchange with the outside: each registered bit remains one exchange link to the outside, and nothing registered goes behind it.*

### (c) Interior against boundary (THEOREMS)

* `interior_links_pow_le`: a box of `N^{d+1}` modes behind a cut, under any `Local` exchange, exchanges through at most `2(d+1) N^d` links: `L^{d+1} ≤ (2(d+1))^{d+1} (N^{d+1})^d`, i.e. `L ∝ content^{(D−1)/D}`.
* `sublinear_near_quadratic`, `interior_not_balance`: along a null ray the content crossing a pencil grows like `t²`; if a `CrossSection`'s gain stays within a bounded distance of the links an interior store holds (`g^{m+1} ≤ K (n²)^m`), the generator does not focus, `δA = 0`. Interior storage cannot carry the balance wherever anything focuses; the fixed face is `fixed_rate_not_gain`.
* Boundary storage gives `L = L₀ + N` (§(a)).

### (d) Area from exchange links; what remains

The area of a surface is the number of exchange links through it times one conversion constant `a`, the area per link (`σ = 1/a`). No registration is given a side length. `BoundaryPencils L`: on each null generator of a local horizon, `start k` links, `crossed k` units, and the record at the end as a `Storage` on `Fin (start k) ⊕ Fin (crossed k)` (`EntryPerBit` in the entry type) with `noInterior`. THEOREM `linkGain_eq`: links gained = units crossed. Two further **NAMED HYPOTHESES**:

* (ii) `CrossedAreLost B`: on every null generator the units that cross are the pencil's lost registrations, `L.arrivals`. With `flux_is_lost_heat` and reversible emitters their heat is `δQ`: section N's saturated budget, `EnergyIsTickCost`.
* (iii) `LinkMetric B a`: on every null generator `|δA − a · linkGain| < a`: the horizon geometry's area change `δA = c k·R k` is the link-count area change, to within one link's area.

`linkCross B a` is the `CrossSection` whose area is the metric area at density `1/a`. THEOREMS:

* `cells_of_linkMetric`: (iii) ⇒ `CellsAreRegistrars (linkCross) linkGain`. With (ii): `CellsAreRegistrars (linkCross) L.arrivals` (`cells_arrivals_of_linkMetric`), the balance (`balance_of_linkMetric`), `AreaIsCount` for the growing record that absorbs every arrival (`areaIsCount_of_linkMetric`).
* `einstein_of_boundary_record`: `d ≥ 3`, `SpacetimeHorizonField`, reversible `LostRegistrars` at every point, a boundary record with `NoInterior`, (ii) and (iii) at one `a`: Einstein's equation with coupling `2π/(ħ (1/a) ln 2)`, through `einstein_of_arrival_cells`.
* `linkMetric_iff_balance`: given (ii) and reversible emitters, (iii) ⇔ the balance.
* `linkMetric_not_balance` (every `d ≥ 3`, positive bits, `NoInterior`): (iii) holds, the balance fails, so (ii) fails. `crossed_not_balance`: (ii) holds, the balance fails, so (iii) fails.

**Every hypothesis that remains** in `einstein_of_boundary_record`: `NoInterior` and `EntryPerBit` (the boundary record; §(b): the lower half of `EntryPerBit` is a theorem from premise 0, the rest is the proposed premise); `CrossedAreLost` (new as a name; it is the saturation of section N for what crosses: the registrations made are the ones whose heat is the flux); `LostRegistrars.flux_is_lost_heat` and `Reversible` (as before); `CrossSection.density` and `area_change` (now satisfied by construction in `linkCross`); `LinkMetric` (new; the geometric law that link-count areas change along light rays by `−k·R k`, i.e. that they are the areas of a Lorentzian metric with Ricci tensor `R`); `SpacetimeHorizonField` with `raychaudhuri_area` (the metric and its focusing, still an input of the horizon theorems). Which is which: `NoInterior` is the proposed premise of the author's (a reading of premise 18); `CrossedAreLost` is section N's open saturation; `LinkMetric` is new. `CrossedAreLost` and `LinkMetric` are each strictly weaker than the balance and jointly imply it; neither alone is the balance moved, the pair is.

### (e) The metric from link counts (THEOREMS at a point, `d = 3` spatial)

`AreaMetric`: `gram g u v = (u·g u)(v·g v) − (u·g v)²`, the squared area of the parallelogram on `u, v`.

* `gram_eq_adjugate`: for symmetric `g`, `gram g u v = (u × v)·adj(g)(u × v)`: the squared area is a quadratic form in the bivector.
* `metric_of_areas_unique` (uniqueness): two positive-definite forms that give every parallelogram the same area are equal (via `quadForm_ext`, `adj adj g = det g · g`, `det adj g = det g²`).
* `areas_exist_iff` (existence condition): a function of pairs of vectors is the squared area function of a positive-definite form exactly when it is `(u × v)·h(u × v)` for a positive-definite `h`; every such `h` arises, from `g = adj(h)/√det h`.
* `cubic_link_area_not_metric`: the link count of the cubic exchange lattice through a flat parallelogram, `|x₀| + |x₁| + |x₂|` for bivector `x` (the density is the reading, not a lattice count proved here), is the area function of no positive-definite form.

So "the spatial metric is the one whose areas count exchange links" is a definition, unique when it exists, and it exists exactly when the squared link count through small flat surfaces is a positive quadratic form of the surface's bivector. **This is a genuine constraint on the exchange graph; name: `LinkAreasQuadratic`** (stated as the right side of `areas_exist_iff`). The `Local` exchange on `ℤ^D` of section P fails it; a graph whose link density through a surface is quadratic in the bivector at large scale passes it. Under it, (iii) is a statement about the exchange alone: that the link metric (spatial part from `areas_exist_iff`, cone from the signal speed, one link per step) is a smooth Lorentzian metric, whose Raychaudhuri focusing is then a theorem of differential geometry, with `R` its Ricci tensor. NOT SHOWN: the Lorentzian form of `areas_exist_iff` (COMPARISON: in four dimensions the squared areas of 2-planes are an area metric with 21 components against a metric's 10, so the condition has further content there); smoothness; that adding links at a horizon (§(a)) keeps `LinkAreasQuadratic`.

**Mismatch with D¹⁷, stated as compatibility work.** D¹⁷ built a metric from the record's counts with `g₀₀ = −1` (signal speed one per step, uniform) and found `AreaIsCount` false wherever there is matter in `d ≥ 4` (`no_matter`). The cone from "one link per step" with a uniform step is that lapse. For (iii) and D¹⁷ to be compatible the lapse of the link metric must be the ratio of a local registration count to the exchange step, falling near matter (premise 6: every registering system keeps its own count), not the step itself. NOT SHOWN.

### (f) Which cuts (the choice stays the author's)

* **(a) Cut-relative** (every record's own one-way cut registers). `boundary_inhabited`: on the existing witness, at every point and in every null direction at once, `NoInterior`, (ii) and (iii) hold with positive bits. The whole-emitter obstruction is avoided the same way as in D¹²: an exact `δA = a · linkGain` on every null generator forces `δA = 0` (`exact_linkMetric_vanish`, from `cellsExact_vanish`), and (iii) is stated to within one link. Caveat as for the capstones: one point, the `t²` window.
* **(b) Event horizons only.** What survives is a first law for one horizon. `first_law_links`: link gain = bits and `δQ = T ln 2 · bits` give `δA = a δQ/(T ln 2)`. COMPARISON (standard): `dM = (κ/8πG) dA` with `T = ħκ/2π` gives `dA = 4Għ dM/T` (`standard_first_law_area`). They agree for every `δQ` exactly when `a = 4 ln 2 · ħG`, four `ln 2` Planck areas per link (`area_per_link_iff`). D¹⁵'s `σ` with `G = 1/(4ħσ ln 2)` gives the same: `1/σ = 4 ln 2 · ħG` (`area_per_link_sigma`). On this reading Einstein's equation at every point is NOT SHOWN.

### Inputs (R)

Premise 18; premise 0 (least forced heat). Named: `NoInterior`, `EntryPerBit`, `CrossedAreLost`, `LinkMetric`; `LinkAreasQuadratic` is named in the text as the right side of `areas_exist_iff`, not a structure. Existing: `flux_is_lost_heat`, `Reversible`, `SpacetimeHorizonField`.

### NOT SHOWN (R)

`NoInterior` and the upper half of `EntryPerBit` from the premises; `CrossedAreLost` (section N's saturation); the Lorentzian existence condition and smoothness of the link metric; a lapse from local registration counts (D¹⁷'s mismatch); that a horizon's added links keep `LinkAreasQuadratic`; a concrete exchange graph that passes `LinkAreasQuadratic`; a lattice count proving the cubic link density. (Section W answers the Lorentzian condition at a point, shows that no finite set of link directions passes and an isotropic continuum does, and shows that counts in one slice give no lapse.)

### Referee objections (R)

1. **`LinkMetric` is the balance with a new name** (referee). Given `CrossedAreLost`, yes, and the module proves it (`linkMetric_iff_balance`). What changes is that it is no longer a statement linking matter to geometry: with the metric defined from the links, it says the exchange graph's link counts are a metric's areas, which `AreaMetric` reduces at a point to a checkable condition that a regular lattice fails.
2. **The entry type builds in `EntryPerBit`** (referee). It does, and it is named; `links_eq_start_add_crossed` proves the count for any entry type with an equivalence. The lower half is proved from premise 0 (`zero_count_entries_ge`).
3. **The cubic link density is asserted** (referee). It is the definition `cubicLinkArea`; the theorem is that no metric gives it. A lattice count of links through a tilted parallelogram is not formalised.


## T. The record's time is its modular flow: the 2π and saturation

Lean: `RegistrationHeat/ModularFlow.lean` (the flow a state defines, KMS, the weights, `ModularIsBoost` and the `2π`), `RegistrationHeat/EntropyFirstLaw.lean` (the exact first law, the second-order deficit, the bits form, the horizon ledger with its error, a registration in another basis).

Two items were open on the horizon side after N: (i) the `2π` of `T_U = ħκ/2π` is the field `HorizonGeometry.unruh_temp`; (ii) saturation, that what crosses is registered at the ceiling of `(2π/ln 2)` bits per `ħ` of boost charge, which is all that remains of `EnergyIsTickCost`. **The idea tested here is the lead's:** with no clock in the ontology, the only time a record's cut has is the one its own state defines, `A ↦ ρ^{−iτ} A ρ^{iτ}` with `K = −ln ρ`. If the horizon record's time is that flow, (i) and (ii) should be theorems.

Rung: a finite cut, density matrices on `ℂ^ι`, the library's `matrixLog`, `vonNeumannEntropy` and `quantumRelEnt` (with Klein's inequality, `quantumRelEnt_nonneg_and_eq_zero_iff`). The ontology's modes are infinite-dimensional and a local horizon's algebra has no density matrix (`ModularTime`: no full matrix algebra is type III). What the infinite case needs is listed under NOT SHOWN; nothing below is a statement about it.

### (a) The flow a state defines

For a faithful state (`Faithful ρ`: positive definite), `modHam ρ = −ln ρ` and `recordFlow ρ τ A = ρ^{−iτ} A ρ^{iτ}` for `τ ∈ ℂ` (`modPow ρ z = ρ^z` as a spectral function). Nothing but `ρ` enters.

| Result | Statement | Status |
| --- | --- | --- |
| `recordFlow_eq_exp` | `α_τ(A) = e^{iτK} A e^{−iτK}`. | THEOREM |
| `recordFlow_zero`, `recordFlow_add`, `recordFlow_mul` | A one-parameter group of multiplicative maps. | THEOREM |
| `recordFlow_state`, `trace_recordFlow` | `ρ` is invariant, and so is every expectation `tr(ρ A)`. | THEOREM |
| `kms`, `kms_shifted` | KMS at inverse temperature `1` in the flow parameter: `tr(ρ A α_i(B)) = tr(ρ B A)`, i.e. `tr(ρ A ρ B ρ^{−1}) = tr(ρ B A)`; and `tr(ρ A α_{τ+i}(B)) = tr(ρ α_τ(B) A)`. | THEOREM |
| `kms_iff` | If `ρ` has two different eigenvalues, the identity holds for all `A, B` at imaginary parameter `iθ` **exactly when `θ = 1`**. The period belongs to the state; it is not chosen. | THEOREM |
| `mat_eq_exp_neg_modHam`, `eq_gibbsState`, `recordFlow_eq_heisenberg` | `ρ = e^{−K}`; for `ι = Fin n`, `ρ = ModularTime.gibbsState K 1` (partition function `1`) and the flow is `ModularTime.heisenbergComplex K`, so `ModularTime.kms_condition` applies to every faithful state. | THEOREM |

These are standard finite-dimensional modular theory (Tomita–Takesaki for a full matrix algebra); the Lean is a formalisation of known arguments. COMPARISON: Connes–Rovelli (1994) propose that the thermal time of a state is its modular flow; `ThermalTime` uses that reading as a definition. Here the flow is built and its period proved.

### (b) Weights as Gibbs weights; the Born rule

| Result | Statement | Status |
| --- | --- | --- |
| `boltzmann`, `trace_mul_eigenProj` | The weight of the registration outcome "the `i`-th eigenvector of `ρ`" is `tr(ρ Π_i) = e^{−k_i}`, `k_i = −ln p_i` the eigenvalue of `K`. | THEOREM |
| `partition_eq_one` | `Z = Σ e^{−k_i} = 1`. | THEOREM |
| `entropy_eq_mean_modEig`, `entropy_eq_modEnergy` | `S(ρ) = Σ e^{−k_i} k_i = ⟨K⟩_ρ`: the entropy is the mean modular energy (`ln Z = 0`). | THEOREM |
| `pinch_modEnergy_eq` | For a registration onto blocks in any other basis, the record's averaged state `Pρ` (the pinching) has the same modular energy in `ρ` and in itself, `⟨K_{Pρ}⟩_ρ = ⟨K_{Pρ}⟩_{Pρ}`; with the first law, the whole entropy the registration produces is relative entropy, `S(Pρ) − S(ρ) = D(ρ ‖ Pρ)` (`vonNeumann_pinch_sub_eq_relEnt`, §A). | THEOREM |

**What this does for "the Born rule is thermodynamic".** It re-expresses `tr(ρ Π)` in the state's own basis as a Boltzmann factor of the record's own generator at temperature `1`. That is an identity (`p = e^{ln p}`), not a derivation of the trace rule: the trace rule is used to define the weights. In another basis the weights are `tr(ρ Π_b)` again, and what is thermodynamic is the cost: the entropy produced is `D(ρ ‖ Pρ)`, with no modular energy spent. A derivation of the trace rule is the parallel agent `born-heat`'s question and is not attempted here.

### (c) `ModularIsBoost` and the `2π`

`ModularIsBoost ρ` (**NAMED HYPOTHESIS**): `K = (2π/ħ) B + c` for a Hermitian boost charge `B` (an action: energy × label), a scalar `c`, and constants `ħ, κ > 0`. `boostFlow η` is `A ↦ e^{iηB/ħ} A e^{−iηB/ħ}`; `properFlow t` is `boostFlow (κ t)`, the clock whose boost angle is `η = κt`. The programme's reading: the horizon record's time is its modular flow.

| Result | Statement | Status |
| --- | --- | --- |
| `recordFlow_eq_boostFlow` | The record's flow at parameter `s` is the boost by angle `2πs` (the shift `c` cancels). | THEOREM |
| `properFlow_eq_recordFlow` | The clock at `t` is the record's flow at `s = κt/2π`. | THEOREM |
| `kms_proper_iff` | For a faithful record state with two different eigenvalues, KMS in the clock's parameter at imaginary `t = iβ` holds for all observables **exactly when `β = 2π/κ`**. | THEOREM |
| `kms_temperature_iff` | With `k_B = 1` and imaginary clock time `ħ/T`: exactly when `T = ħκ/2π`. | THEOREM |
| `unruh_temp_of_kms`, `kms_at_TU` | With a `HorizonGeometry`'s `κ` and `ħ`: any `T > 0` at which the record's state is KMS for the boost clock is `ħκ/2π`, the content of the field `unruh_temp`; and `T_U` is such a temperature. | THEOREM |

So under `ModularIsBoost` the temperature is fixed by the state and the field `unruh_temp` is a theorem. **What this does not do:** the `2π` is not derived. It has moved from `unruh_temp` into `ModularIsBoost` (the normalisation `2π/ħ`, used once, in `recordFlow_eq_boostFlow`). What is gained is that one premise, about the record's state, now carries both the temperature and (d) below, and that no second choice of period is possible (`kms_iff`).

COMPARISON (no proof uses it): Bisognano–Wichmann (1975–76) prove `ModularIsBoost` for the vacuum of a Wightman field restricted to a Rindler wedge: the modular group is the boost, `Δ^{is} = U(Λ(−2πs))`. There the `2π` is a theorem of Lorentz covariance and the spectrum condition: the boost continued to imaginary angle `iπ` maps the wedge to its complement, and to `2πi` back to itself.

### (d) The exact first law, and saturation to first order

`modEnergy ρ σ = Re tr(σ K_ρ)`, the modular energy of `σ` measured by `ρ`'s generator.

| Result | Statement | Status |
| --- | --- | --- |
| `first_law` | `S(σ) − S(ρ) = (⟨K⟩_σ − ⟨K⟩_ρ) − D(σ ‖ ρ)`, for all density matrices. | THEOREM (identity) |
| `relEnt_eq` | `D(σ ‖ ρ) = ⟨K_ρ⟩_σ − S(σ)`. | THEOREM |
| `entropy_gain_le`, `entropy_gain_eq_iff` | For faithful `ρ`: entropy gained `≤` modular energy gained, with equality **exactly when `σ = ρ`**. | THEOREM |
| `relEnt_le_chiSq` | `D(σ ‖ ρ) ≤ χ²(σ, ρ) = Re tr((σ − ρ) ρ^{−1} (σ − ρ))` (`ln x ≤ x − 1` in the two eigenbases). | THEOREM |
| `chiSq_line`, `relEnt_le_line` | Along `σ = ρ + εδ`: `0 ≤ D(σ ‖ ρ) ≤ ε² Re tr(δ ρ^{−1} δ)`. | THEOREM |
| `chiDir_le` | For Hermitian `δ` and `0 < m ≤` every eigenvalue of `ρ`: `Re tr(δ ρ^{−1} δ) ≤ ‖δ‖²_HS / m`. So `D ≤ ε² ‖δ‖²_HS / p_min`. | THEOREM |
| `relEnt_div_tendsto` | For a family equal to `ρ + εδ` near `ε = 0`, `D(ρ_ε ‖ ρ)/ε → 0`. | THEOREM |
| `modEnergy_change` | Under `ModularIsBoost`, `⟨K⟩_σ − ⟨K⟩_ρ = (2π/ħ)(⟨B⟩_σ − ⟨B⟩_ρ)`. | THEOREM |
| `bits_first_law` | Under `ModularIsBoost`, bits gained `= (2π/ln 2) · δ⟨B⟩/ħ − D(σ ‖ ρ)/ln 2`. | THEOREM |
| `bits_le_boost` | Bits gained `≤ (2π/ln 2) δ⟨B⟩/ħ`, with equality exactly when `σ = ρ`. | THEOREM |
| `bits_first_law_floor` | At `T = ħκ/2π` the ceiling is N's floor count of the boost energy (`TickAction.unruh_floor_bits`): bits gained `= κ δ⟨B⟩/(T ln 2) − D(σ ‖ ρ)/ln 2`. | THEOREM |

This is N's budget bound (`bits_le_boostCharge`) with the deficit identified: the shortfall from the ceiling is exactly `D(σ ‖ ρ)/ln 2` bits, which is nonnegative, zero only without change, and second order in the change. COMPARISON: the same identity gives the "first law of entanglement" (`δS = δ⟨K⟩` at first order; Blanco–Casini–Hung–Myers 2013) and Casini's Bekenstein bound (2008).

### (e) The horizon ledger: what `EnergyIsTickCost` and `flux_is_lost_heat` become

`ModularLedger M S r τ₀ q E s`: the horizon record's state `ρ` (with `M : ModularIsBoost ρ`), and for each emitter `i` crossing at label `s i` with energy `E i` on a pencil ending at `q`, the record's state `after i` once it has crossed. Two **NAMED HYPOTHESES**: `ticks_are_entropy` (the emitter's lost ticks `lostTicksAt r τ₀ q (s i)` are the bits the record's state gains from its crossing) and `charge_is_boost` (its boost charge `E i (q − s i)` is the change of the record's `⟨B⟩`).

| Result | Statement | Status |
| --- | --- | --- |
| `lostTicks_eq` | Per emitter, exactly: lost ticks `= (2π/ln 2) E (q − s)/ħ − D(σ_i ‖ ρ)/ln 2`. | THEOREM |
| `lostHeat_eq_boost_sub` | At `T = ħκ/2π`: `T ln 2 · lost ticks = κ E (q − s) − T D(σ_i ‖ ρ)`. | THEOREM |
| `energyIsTickCost_iff_unchanged` | With the record faithful and `q ≠ s i`: `EnergyIsTickCost` holds **exactly when no crossing changes the record's state**. | THEOREM |
| `flux_eq_lostHeat_add` | With the hypotheses of `flux_is_lost_heat_of_boost` and `FluxIsBoostEnergy`, but the ledger in place of `EnergyIsTickCost`: `δQ = lost heat + T_U Σ_i D(σ_i ‖ ρ)`. | THEOREM |
| `deficit_le_line` | If each crossing moves the state along `ρ + ε_i δ_i`, the error lies in `[0, T Σ ε_i² Re tr(δ_i ρ^{−1} δ_i)]`. | THEOREM |

**The order, checked.** The pencil's flux `δQ(k) = κ c k·T k` is linear in the stress (first order in the matter perturbation) and quadratic in `k` (homogeneous of degree `2` under `k ↦ αk`); the two are separate. The ledger reproduces the boost energy exactly at first order in the change of the record's state, and misses by `T_U Σ D`, which is second order in that change (`deficit_le_line`). If the change is linear in the matter crossing, the miss is second order in the stress. So `flux_is_lost_heat`, which `LostRegistrars` states as an exact equality, holds under the modular ledger to first order, for every state; exactly, only the inequality `δQ ≥ lost heat` holds (Clausius, `δQ ≥ T dS`), and the equality `EnergyIsTickCost` is false for every crossing that changes the record (`energyIsTickCost_iff_unchanged`). The pencil API's exact equality is therefore stronger than what the modular account supplies; the compatible reading is that the pencil statements are first-order statements, as in Jacobson's derivation, which is first order in the matter perturbation.

### (f) What closes and what does not

| Item | Under `ModularIsBoost` | Order |
| --- | --- | --- |
| `HorizonGeometry.unruh_temp` | a theorem (`unruh_temp_of_kms`); the `2π` moves into `ModularIsBoost` | exact |
| `EnergyIsTickCost` | replaced by `ModularLedger` (`ticks_are_entropy`, `charge_is_boost`); holds to first order; exactly, only for no change | first |
| `FluxIsBoostEnergy` | not touched: still assumed in `flux_eq_lostHeat_add` (`charge_is_boost` is its per-emitter counterpart on the record's side) | — |
| `LostRegistrars.flux_is_lost_heat` | `δQ = lost heat + T_U Σ D`; equality to first order, inequality exactly | first |
| `Absorbers.ledger` (N) | the same form: it is the saturated count of the absorber's registrations; with an absorber record carrying `ModularIsBoost`, saturation would hold to first order with deficit `D`. Not formalised. | NOT SHOWN |
| `AreaIsCount` (≡ balance, ≡ `CellsAreRegistrars`) | untouched | — |

The area statement is untouched. COMPARISON: Jacobson (2015, entanglement equilibrium) assumes that the entanglement entropy of a small ball at fixed volume varies as `η δA`: the same assumption, which `AreaIsCount` names here.

**Can `ModularIsBoost` be derived for the programme's own horizon models?** NOT SHOWN, and not statable as they stand: the capped Schwarzschild record (`RegistrationCoreSchwarzschild`), the accelerated clock (`RegistrationCoreKinematics`) and the horizon records of D‴–D¹⁷ carry counts, not a quantum state on the horizon's cut, so there is no `ρ` whose `−ln ρ` could be compared with a boost charge. The quantum horizon cuts of A6–A8 (`QuantumHorizonCut`, `EntangledHorizonStretch`) carry states but no boost generator. The exchange model of section P is not on `origin/main`. What a derivation needs: a state of the horizon's cut, faithful, together with the boost charge `B` of what the cut exchanges, and the normalisation `2π` (the imaginary boost angle at which the cut returns to itself).

**The premise the owner would have to state** (in the programme's vocabulary): *A horizon's record keeps time by its own state and by nothing else, and one period of that time is one full turn, `2π`, of boost angle.* Section AJ: not needed as a premise for patterns that continue through the horizon; for them it is a theorem from premise 19 (`kms_boost_angle_iff`).

### Named hypotheses (T)

`ModularIsBoost` (c); `ModularLedger.ticks_are_entropy` and `ModularLedger.charge_is_boost` (e). `FluxIsBoostEnergy` (D″) is used unchanged. Section AJ: `ModularIsBoost` is a theorem (`RindlerModes.WedgeModes.modular`) for the cut's state of finitely many patterns that continue through the horizon, truncated at a finite level; it is still assumed for every other state, in particular for the horizon records of D‴–D¹⁷ and for a ball's matter sector beyond a wedge.

### NOT SHOWN (T)

* The `2π` from the substrate: it sits in `ModularIsBoost`. Section AJ derives it for wedge modes: two half-turns of the continuation through the horizon (`full_turn_two_half_turns`).
* `ModularIsBoost` for the programme's counted horizon models (none carries a state on the cut with a boost charge). Section AJ constructs it for the cut of wedge modes (`WedgeModes.modular`).
* The infinite-dimensional case. Needed: the von Neumann algebra of the cut's modes with a cyclic and separating state, its modular operator `Δ` (Tomita–Takesaki) in place of `ρ`, KMS at `β = 1` (Takesaki's theorem), Araki's relative entropy in place of `D`, and the first law in the form `D(σ ‖ ω) = δ⟨−ln Δ⟩ − δS` where only differences are finite (for a type III algebra `S` itself is infinite and `K` is not in the algebra). The finite theorems here are its finite-cut instance only.
* That the change of the horizon record's state is linear in the matter crossing (used only to read the second-order deficit as second order in the stress).
* `Absorbers.ledger` in the modular form.

### Referee objections (T)

1. **KMS at `β = 1` is a tautology for a faithful finite state** (referee). Yes, and it is labelled as standard. The content is `kms_iff` (the period is the state's, not chosen) together with `ModularIsBoost` (which flow is the clock); the latter is a named hypothesis.
2. **The `2π` is put in by hand** (referee). Yes: it is the normalisation in `ModularIsBoost`. The theorem is that no other temperature is then possible, and that the same premise gives first-order saturation with the exact deficit.
3. **The ledger's two hypotheses restate what was assumed before** (referee). Partly. `ticks_are_entropy` identifies the pencil's lost ticks with the record's entropy gain; `charge_is_boost` identifies the emitter's boost charge with the record's. What is proved, not assumed: the deficit is exactly `T_U D`, it is never negative, it vanishes only without change, and it is second order.

## U. Known horizon physics, formalised, and what the assumed statements say against it

Lean: `RegistrationHeat/SchwarzschildMechanics.lean`, `Geometry/FocusingTheorem.lean`, `RegistrationHeat/CasiniBound.lean`, `RegistrationHeat/SpeedLimits.lean`. Standard results that the spine touches but did not contain, each tied to the programme's own objects so that the programme's assumed statements can be proved or refuted against them. Already in the library and not repeated: `BlackHole` (Schwarzschild `T_H`, `S`, `dE/dS = T_H`, `Mc² = 2T_H S`, Landauer at `T_H`), `KerrNewman` (first law with `Ω_H dJ + Φ_H dQ`, Smarr), `WriteRate` (Mandelstam–Tamm, Margolus–Levitin), `Jacobson`, `Geometry.raychaudhuri_focusing_chart` (Raychaudhuri at an equilibrium point), `Unruh`. All constants `G, c, ħ, k_B` are positive real parameters.

### (a) Schwarzschild mechanics, and the first law as registration at the ceiling

What it is here: the horizon is where exchange is measured (premise 18), and its record is counted in bits. Bekenstein–Hawking says how many: `S/(k_B ln 2)`. The first law says what each one costs.

| Result | Statement | Status |
| --- | --- | --- |
| `hawkingTemp_eq_surfaceGravity` | `T_H = ħκ/(2πc k_B)`, `κ = c⁴/(4GM)` (Hawking 1975). | THEOREM |
| `first_law_area`, `first_law_area_curve` | `d(Mc²) = (κc²/8πG) dA` at every `M > 0` and along every differentiable family `M(t)` (Bardeen, Carter, Hawking 1973). | THEOREM |
| `smarr_surfaceGravity` | `Mc² = κc²A/(4πG)` (Smarr 1973). | THEOREM |
| `first_law_entropy_curve` | `dE = T_H dS` along every differentiable family. | THEOREM |
| `bhBits_eq_bitsPerArea_mul_area`, `bitsPerArea_unique` | `S/(k_B ln 2) = σA` with `σ = 1/(4 ln 2 ℓ_P²)`, `ℓ_P² = ħG/c³`; it is the only `σ` that reproduces the count at any one mass. The area per registered bit is `4 ln 2 ℓ_P²`. | THEOREM |
| `jacobsonEta_eq_bitsPerArea`, `newtonG_of_bitsPerArea` | Jacobson's `η = σ ln 2` (the conversion of `balance_iff_area_law`); `G_N = 1/(4ħη) = G/c³` at this `σ`. | THEOREM |
| `bitsPerArea_mul_floor` | `σ · k_B T_H ln 2 = κc²/(8πG)`: the first law's coefficient is bits per area times the floor price of a bit. | THEOREM |
| `bits_rate_at_floor` | As a function of `E = Mc²`, the count has derivative exactly `1/(k_B T_H ln 2)`: the section-N ceiling. | THEOREM |
| `area_gain_exact` | For `M → M + δ`, `δE = c²δ`: `σΔA = ΔN = δE/(k_B T_H(M) ln 2) + 4πGδ²/(ħc ln 2)`. | THEOREM |
| `bits_gain_trapezoid`, `bits_gain_bracket` | `ΔN = (δE/k_B ln 2) · ½(1/T_H(M) + 1/T_H(M+δ))` exactly (`1/T_H` is linear in `M`); for `δ ≥ 0`, `ΔN` lies between the ceilings at the two end temperatures. | THEOREM |
| `windowLedger`, `window_bits_le_budget` | On a mass window `[M₀, M₁]`, count `S/(k_B ln 2)`, heat `Mc²` (energy taken in), temperature `T_H(M₁)`: both fields of `RegistrationHeat` hold. `bits_le_budget` applies. | CONSTRUCTION, THEOREM |
| `window_saturates_iff` | That ledger saturates `bits_eq_budget_iff` over a stretch exactly when the stretch is empty. | THEOREM |
| `initial_temperature_ledger_lt` | Any `RegistrationHeat` at `T_H(M)` fed at most `c²δ` (`δ > 0`) registers at least `4πGδ²/(ħc ln 2)` fewer bits than `σΔA`. | THEOREM |

**Against the assumed statements.** For Schwarzschild, `AreaIsCount` with `σ = 1/(4 ln 2 ℓ_P²)` (count `= σA`) and saturation (every bit taken in at the floor `k_B T_H ln 2`) together are the first law, and neither alone is. With `σ` alone the budget bound gives only `σ dA ≤ dE/(k_B T_H ln 2)`, i.e. `c² dM ≥ (κc²/8πG) dA`. With saturation alone the count gains `dE/(k_B T_H ln 2)` but nothing says that count is an area. With both, `bitsPerArea_mul_floor` turns `σ dA · k_B T_H ln 2 = dE` into `c² dM = (κc²/8πG) dA`, and `bitsPerArea_unique` says no other `σ` does it.

**Mismatch, stated exactly.** `RegistrationHeat` carries one temperature per ledger. The horizon's temperature is set by its own count (`T_H ∝ 1/M ∝ 1/√N`). So saturation holds as a rate (`bits_rate_at_floor`), and over a finite stretch the horizon registers exactly `∫ dE/(k_B T_H(E) ln 2)` (`bits_gain_trapezoid`): more than the ceiling at the initial temperature (`initial_temperature_ledger_lt`), less than the ceiling at the final one. For the two to be compatible at finite absorption, one of: (i) the ledger is taken per infinitesimal step (the first-order form used by `LostRegistrars` and `RegistrationBalance`, which are pointwise and first-order already); or (ii) `RegistrationHeat` is generalised to a count-dependent temperature, `heat q − heat p ≥ ∫ k_B T(N) ln 2 dN`, whose saturation is then exactly the Schwarzschild relation. Nothing in the horizon's account conflicts with section N's pricing; what differs is that N's ledger fixes `T`.

### (b) Any thermal family, and Kerr–Newman

| Result | Statement | Status |
| --- | --- | --- |
| `family_bits_rate` | If `dS/dE = 1/T`, the count `S/(k_B ln 2)` grows at `1/(k_B T ln 2)` per unit energy. | THEOREM |
| `familyLedger`, `family_bits_le_budget` | On any energy window where `T ≥ T_min > 0`, the family is a `RegistrationHeat` at `T_min`; `bits_le_budget` holds for it. | CONSTRUCTION, THEOREM |
| `schwarzschild_isThermalFamily` | Schwarzschild is such a family: `d S_BH(E/c²)/dE = 1/T_H`. | THEOREM |
| `kn_bits_rate` | Strictly subextremal Kerr–Newman, any differentiable `(N, J, Q)`: `dN = (dE − Ω_H dJ − Φ_H dQ)/(k_B T_H ln 2)`. | THEOREM |
| `kn_work_carries_no_bits` | If `dE = Ω_H dJ + Φ_H dQ`, then `dN = 0`. | THEOREM |

**Against the assumed statements.** Every equilibrium family is registration at the ceiling to first order; the first law adds nothing beyond `T = (dS/dE)⁻¹` and `ln 2` per bit. For Kerr–Newman, only the heat part of what crosses is registered: rotational and electrostatic work leave the count unchanged. `LostRegistrars.flux_is_lost_heat` identifies `δQ` with the heat of lost registrations. For a rotating or charged horizon that is compatible only if `δQ` is the energy measured along the horizon's own generator `∂_t + Ω_H ∂_φ` with the electrostatic work removed, which is what `dE − Ω_H dJ − Φ_H dQ` is. If `δQ` were read as `dE`, the identification would charge bits for work. NOT SHOWN: that Jacobson's local boost energy reduces to this combination for a Kerr–Newman horizon.

### (c) Focusing and the area theorem

What it is here: the generators of a horizon are where exchange is measured. Hawking's theorem says the measured area does not shrink. The programme's own statement is that a registration is never undone (`TickCount.mono`).

| Result | Statement | Status |
| --- | --- | --- |
| `riccati_bound` | If `u' ≤ −u²/n` on `[0, L)`, `n > 0`, `u(0) = u₀ < 0`: `n + u₀λ > 0` and `u(λ) ≤ n u₀/(n + u₀λ)`. Proved in full (antitone, then `1/u − λ/n` monotone). | THEOREM |
| `caustic_within` | Such a `u` exists on `[0, L)` only if `L ≤ n/|u₀|`. | THEOREM |
| `focusing`, `focusing_caustic` | With Raychaudhuri `θ' = −θ²/(d−2) − σ̂² − R(k,k)`, Einstein `R(k,k) = (8πG/c⁴)T(k,k)` and the NEC: `θ' ≤ −θ²/(d−2)`, and `θ(0) < 0` forces a caustic within affine distance `(d−2)/|θ(0)|` (Penrose 1965; Hawking and Ellis 1973). | THEOREM (from the named Raychaudhuri input) |
| `area_theorem_expansion`, `area_theorem` | A generator with no future caustic has `θ ≥ 0` for all `λ ≥ 0`, and an area element with `a' = θa`, `a > 0` is non-decreasing (Hawking 1971). | THEOREM (same input) |
| `tickCount_of_monotone_area`, `monotone_area_of_tickCount` | At `σ > 0` registered bits per unit area, `σa` is the count of a `TickCount` along the generator exactly when `a` is non-decreasing. | CONSTRUCTION, THEOREM |
| `area_theorem_count` | Under the area theorem's inputs, `σa` is such a count for every `σ`. | THEOREM |

**Against the assumed statements.** Under `AreaIsCount` (the count and `σδA` differ by a bounded amount on every null ray), the count's monotonicity and the area theorem are the same statement read from the two sides: `monotone_area_of_tickCount` makes a shrinking area incompatible with a count held at a fixed area per registered bit, and `area_theorem_count` says the NEC with Einstein's equation supplies exactly the monotonicity a count needs. Where the area along a generator would shrink, the generator ends within `(d−2)/|θ|` (`focusing_caustic`): the count held on it is not undone, the generator leaves the horizon.

**Mismatch, stated exactly.** Where the NEC fails (Hawking emission), the area shrinks while no `TickCount` decreases. Compatibility needs the count of the horizon not to be `σA` alone there: the registrations made by the emission must be counted with it (the generalised second law's form, referee objection 5 above). Section N's `bits_le_budget` and (a)'s `windowLedger` both count absorption only; a ledger for emission is NOT SHOWN.

### (d) Bekenstein's bound in Casini's form

| Result | Statement | Status |
| --- | --- | --- |
| `casini_bound`, `casini_eq_iff` | From the exact first law `ΔS = Δ⟨K⟩ − S(ρ′‖ρ)` and `S(ρ′‖ρ) ≥ 0`: `ΔS ≤ Δ⟨K⟩`, with equality exactly when `S(ρ′‖ρ) = 0` (Casini 2008). | THEOREM (from `ModularFirstLaw`) |
| `boost_energy_le` | Nonnegative energies `eᵢ` at distances `xᵢ ≤ R` from the edge: `Σ xᵢeᵢ ≤ R Σ eᵢ`. | THEOREM |
| `bekenstein_bound`, `bekenstein_bound_kB` | Under `WedgeModular` (`K = (2π/ħc) K_b`, Bisognano–Wichmann): `ΔS ≤ 2πER/(ħc)`; `k_B ΔS ≤ 2πk_B ER/(ħc)` (Bekenstein 1981). | THEOREM (from the two named inputs) |
| `bekenstein_bits_eq_unruh_floor`, `budget_bits_le_bekenstein` | In bits the bound is `(2π/ln 2)(ER/c)/ħ`: the floor price at the Unruh temperature of any `κ` of boost energy `κ(ER/c)`. A ledger at `T_U` fed that boost energy registers at most this many bits (`bits_le_boostCharge`). | THEOREM |
| `schwarzschild_saturates_bekenstein` | `S_BH = 2πk_B (Mc²) r_s/(ħc)`: the hole saturates the bound at `E = Mc²`, `R = r_s`. | THEOREM |

**Against the assumed statements.** Bekenstein's bound in bits and section N's budget bound at `T_U` are the same inequality with boost charge `ER/c`. `EnergyIsTickCost` (TickAction §3) is its saturation, emitter by emitter. Under the identification "bits lost = `ΔS/ln 2`", saturation is `S(ρ′‖ρ) = 0` (`casini_eq_iff`). Relative entropy vanishes only for `ρ′ = ρ` (Klein's equality case; not formalised here), and it is second order in `ρ′ − ρ`. So exact saturation for a finite crossing is impossible under that identification, and first-order saturation holds automatically. This is the same verdict as (a): the ceiling is met as a rate, not over a finite stretch. For `EnergyIsTickCost` and Casini to be compatible, `EnergyIsTickCost` must be read as the first-order statement, which is the form in which Jacobson uses Clausius.

**Dependency.** `ModularFirstLaw` is the `modular-time` branch's identity, stated here as a hypothesis because that branch is not on `main`. When it lands, construct `ModularFirstLaw` from it.

### (e) The speed limit of a registration

| Result | Statement | Status |
| --- | --- | --- |
| `speedLimit_of_margolusLevitin`, `speedLimit_of_mandelstamTamm` | `RegistrationCore.SpeedLimit` holds for every registration that takes a finite state to an orthogonal one, with `E` the mean energy above the ground level, or the spread. | THEOREM |
| `registration_energy_ge_ml` | `speedLimit_energy_ge` with its hypothesis proved: excitation `≥ max(k_B T ln 2, πħν/2)`. | THEOREM |
| `crossover_at_unruh`, `crossover_at_hawking` | The crossover rate `(2 ln 2/π) k_B T/ħ` is `(ln 2/π²)κ` at `T_U` and `(ln 2/π²)κ/c` at `T_H`; `ħ` cancels. | THEOREM |
| `thermal_rate_speed_floor` | At one registration per thermal time `ħ/(k_B T)`, the speed-limit floor is `π/(2 ln 2) ≈ 2.27` times Landauer's, strictly above it. | THEOREM |

**Against the assumed statements.** Referee objection 6 is now a theorem, not a premise: `SpeedLimit` is supplied by Margolus–Levitin. Section C reads temperature as a tick rate `k_B T/ħ`. At that rate each registration needs at least `(π/2) k_B T`, not `k_B T ln 2`, if the registration is an orthogonalisation of a finite state. For section C and section N to be compatible, either (i) registrations at a horizon run at most at `(ln 2/π²)κ/c`, a factor `2 ln 2/π` below the thermal rate `κ/(2πc)`, or (ii) a registration is not an orthogonalisation of a finite state (a merge of histories by a finite record, `tick_iff_collapse`, need not orthogonalise the substrate's state; premise 0's collapse is upstream of any finite state space, and `WriteRate`'s bound is for a finite one). This is a named conflict; which side gives is NOT SHOWN.

### Named hypotheses (U)

`Focusing.GeneratorSegment.raychaudhuri`, `Focusing.CompleteGenerator.raychaudhuri` (the full Raychaudhuri equation along a generator); `Focusing.NullEnergy.einstein`, `Focusing.NullEnergy.nec`; `CasiniBound.ModularFirstLaw.first_law`, `.relEnt_nonneg` (pending `modular-time`); `CasiniBound.WedgeModular.modular_is_boost` (Bisognano–Wichmann). Section U adds no hypothesis about the programme: every bridge to the programme's objects is a theorem.

### NOT SHOWN (U)

The Raychaudhuri equation along a whole generator from a metric (the library has it at an equilibrium point); a ledger for emission (NEC violation); Jacobson's local boost energy for a Kerr–Newman horizon as `dE − Ω_H dJ − Φ_H dQ`; Klein's equality case; whether section C's thermal tick or section N's pricing gives way in (e).

### Referee objections (U)

1. **The bridges are algebra** (referee). They are; their content is which programme statement each standard result fixes: `σ` (`bitsPerArea_unique`), saturation as a rate and not over a stretch (`window_saturates_iff`, `casini_eq_iff`), monotone counts as the area theorem (`monotone_area_of_tickCount`), and the speed limit as a theorem.
2. **The Schwarzschild ledger's heat is energy taken in, not exported** (referee). `RegistrationHeat.heat` is the energy that pays for registrations. At a horizon it is the energy that crosses, as in Jacobson's `δQ` and `flux_is_lost_heat`.

## S. The weights of a registration from the heat law

Lean: `Unification/Quantum/BornFromHeat.lean`.

The question (owner, 19 December 2026): what blocks the sentence "quantum mechanics is thermodynamic"? In the library the Born weights came from Busch's theorem (`Quantum.EffectProbability.born_rule`), whose inputs are positivity, normalisation and finite additivity on effects, while the heat-law sections A to A8 and L take density matrices with the weights `tr(ρP)` as given. This section asks which of the record's own conditions fix the weights, and whether the second law is one of them.

### (a) What a weight rule is

A whole changes reversibly; a cut reads some of its modes; a registration is a dimensional collapse of the whole onto alternatives. A **weight rule** gives the weights with which the alternatives occur in the record. The record's averaged state is the weighted mixture, and its count is computed from those weights. In Lean (`WeightRule`) the rule takes the state of a finite whole, written in the coordinates `c : α → ℂ` of the alternatives of a **complete** registration (each alternative is one mode of the whole), and returns a probability vector on `α`. Nothing assumes the weights are `‖c a‖²`. The f-rules `f(‖c_a‖²) / Σ_b f(‖c_b‖²)` (`fRule`) and the power rules `|c_a|^k / Σ_b |c_b|^k` (`powerRule k`) are instances.

When two cuts register the parts `ι` and `κ` of one whole, the registration of the whole is joint: alternatives `(i, k)`. The record of the cut that reads `ι` is the joint record with the alternatives of `κ` forgotten, `marginal R Ψ i = Σ_k weight(Ψ)(i, k)`. That is how a classical record is coarse-grained, and it relates alternatives of one registration only.

### (b) The conditions, in the programme's terms

| Condition | Statement | Status |
| --- | --- | --- |
| H1 `Blind` | The record of the cut reading `ι` depends only on the state it reads, `reduced Ψ` (`ρ_ι`). This is §L's blindness (`record_blind_iff`: a record that reads through `π` keeps the same history exactly when the read sector does) stated for weighted records. It is the programme's form of no-signalling. | NAMED HYPOTHESIS |
| `UnreadBlind` | A reversible change `U` of the unread part (`unread U Ψ`, `Uᴴ U = 1`) leaves the record of the read part. `reduced_unread` proves that `U` leaves `ρ_ι`; `blind_unreadBlind`: `Blind` contains `UnreadBlind`. The converse is the uniqueness of purifications, which is not formalised here. | NAMED HYPOTHESIS; inclusion THEOREM |
| H1′ `Unoccupied` | Adjoining alternatives in which the whole has no amplitude leaves the weights of the others. The whole has infinitely many modes (premise 4); a finite cut's weights cannot depend on how many of them are unoccupied. | NAMED HYPOTHESIS |
| `PhaseBlind` | A change of phase of each alternative's amplitude leaves the weights. This is H1 for reversible change inside an alternative, which the registration does not read. | NAMED HYPOTHESIS |
| `Relabel` | The weights do not depend on the names of the alternatives. | NAMED HYPOTHESIS |
| H2 (count form) | A registration does not lower a cut's count: the entropy of the cut's record is at least the entropy of the state the cut held. Section A's ledger has this for the weights `tr(ρP)` (`vonNeumann_pinch_ge`). | Prose only; its violation on two witnesses is a THEOREM (e) |
| H3 | Registering in two stages gives the weights of registering at once when nothing is merged between the stages. | Not used. See (c) |

### (c) H3 is additivity renamed

Summing the two-stage weights over the second stage gives: the weight of a coarse alternative equals the sum of the weights of the fine alternatives it contains. For a complete registration that is finite additivity on commuting projections, the case of Busch's (and Gleason's) additivity for one orthogonal decomposition and its coarse-grainings. H3 together with `Relabel` already gives the weights `‖c a‖²` by the argument in (d), so it would put the conclusion into the input. It is not assumed. `W_coarse` proves it from H1, H1′ and `Relabel`.

### (d) THEOREM: the weights are `‖c_a‖²`

| Theorem | Statement | Status |
| --- | --- | --- |
| `weight_eq_W` | With `PhaseBlind`, the weights depend on the state only through the branch weights `‖c a‖²`: `weight c = W (‖c‖²)`, where `W p` is the rule on the real amplitudes `√p`. | THEOREM |
| `W_pad` | With `Relabel` and `Unoccupied`, a branch-weight vector with zeros adjoined along an injection keeps its weights, and the adjoined alternatives get weight zero. | THEOREM |
| `W_coarse` | **Additivity derived.** With `Relabel`, `Unoccupied` and `Blind`, for every coarse-graining `π : α → β`, the weight of `b` under the coarse branch weights equals the sum of the fine weights over `π⁻¹ b`. Proof: two states of the whole `β × (α ⊕ β)`, one carrying the fine branches of `b` in the unread part and one carrying the coarse branch in a single unread mode, have the same `ρ_β` (`reduced_sqrt`); `Blind` equates their records; `W_pad` reads each record. | THEOREM |
| `W_swap`, `W_uniform` | Equal branch weights get equal weights; uniform branch weights get uniform weights. | THEOREM |
| `W_rational` | Branch weights `m a / N` get the weights `m a / N` (coarse-grain the uniform vector on `Σ a, Fin (m a)`). | THEOREM |
| `W_eq_g`, `g_mono`, `g_eq` | Every weight is the weight `g(t)` of a branch of weight `t` against the rest; `g` is monotone (two coarse-grainings of `(s, t − s, 1 − t)`) and equals `t` on rationals, so `g(t) = t` for every `t ∈ [0, 1]`. Monotonicity replaces any continuity condition. | THEOREM |
| `born_of_blind` | **A weight rule with `PhaseBlind`, `Relabel`, `Blind` and `Unoccupied` gives every alternative of every complete registration of every finite whole the weight `‖c_a‖²`.** The number of alternatives is any finite number, two included. | THEOREM |
| `bornRule_phaseBlind`, `bornRule_relabel`, `bornRule_blind`, `bornRule_unoccupied` | The rule `‖c_a‖²` has all four properties, so the hypotheses are consistent. | THEOREM |
| `fRule_linear` | An f-rule with `Blind` and `f 0 = 0` has `f x = 2 f(1/2) x` on `[0, 1)`. | THEOREM |

Dimension two. Gleason's theorem needs a space of dimension at least three, because in dimension two additivity on one decomposition constrains nothing across decompositions. Here the cut may have two alternatives: the constraint comes from the unread part of the whole, through `Blind`, and the whole in `W_coarse` always has more than two modes.

### (e) Violation witnesses

| Theorem | Statement | Status |
| --- | --- | --- |
| `Ψw`, `Hw`, `Φw`, `Hw_unitary`, `witness_step`, `witness_reduced` | Two qubits. The read qubit `ι`, the unread qubit `κ`; `Ψw = (3/5)|00⟩ + (4/5)|1⟩(3/5|0⟩ + 4/5|1⟩)`. `Hw = [[3/5, 4/5], [4/5, −3/5]]` is a rational reflection of `κ` (`Hwᴴ Hw = 1`) exchanging `|0⟩` and `3/5|0⟩ + 4/5|1⟩`; `Φw = (1 ⊗ Hw) Ψw = (3/5)|0⟩(3/5|0⟩ + 4/5|1⟩) + (4/5)|10⟩`. The cut reading `ι` holds the same state in both. | Definition, THEOREM |
| `power_not_unreadBlind`, `power_not_blind` | For every real `k ≠ 0, 2` the power rule violates `UnreadBlind` on this witness, so it violates H1. With `A = (9/25)^{k/2}`, `B = (16/25)^{k/2}` the two records of `ι` agree exactly when `AB((A + B)² − 1) = 0`, that is when `(3/5)^k + (4/5)^k = 1` (`pyth`): the 3-4-5 triangle, true only at `k = 2`. | THEOREM |
| `power_zero_not_unoccupied` | `k = 0` (every alternative weighted alike) violates `Unoccupied` instead. | THEOREM |
| `powerRule_two` | `k = 2` is the rule `‖c_a‖²`. | THEOREM |
| `depol_phaseBlind`, `depol_relabel`, `depol_blind`, `depol_not_unoccupied` | The rule `(1 − l)‖c_a‖² + l/|α|` has `PhaseBlind`, `Relabel` and `Blind` but not `Unoccupied` for `l > 0`. `Unoccupied` is independent of the other three, and needed. | THEOREM |
| `Ψ4`, `power_four_lowers_count` | `k = 4`, the whole `(3/5)|00⟩ + (4/5)|11⟩`: the cut reading the first qubit holds `diag(9/25, 16/25)` (`Ψ4_reduced`); the record of the joint registration gives it weights `(81/337, 256/337)`, whose binary entropy is lower. The cut's count falls (H2 count form violated). | THEOREM |
| `Ψ1`, `power_one_lowers_count` | `k = 1`, the whole `(4/5)|0⟩(3/5|0⟩ + 4/5|1⟩) + (3/5)|1⟩|2⟩` (qubit and qutrit): the cut holds `diag(16/25, 9/25)` (`Ψ1_reduced`); its record has weights `(28/43, 15/43)`, binary entropy lower. | THEOREM |

READING. A power rule with `k > 2` concentrates the record on the larger branch; with `k < 2` it favours a branch that is split into more pieces in the unread part. Either way the record of the cut depends on what the cut does not read, and on these witnesses the cut's count goes down.

### (f) The second law does not select the weights

The flattened rule `flatRule`: `f(x) = x` for `x ≤ 1/2`, `f(x) = x (3/2 − x)` for `1/2 < x ≤ 1`. It has `PhaseBlind`, `Relabel` and `Unoccupied` (`flatRule_*`) and violates `Blind` (`flat_not_blind`: `f(3/4) = 9/16 ≠ 3/4`). THEOREM.

NOT SHOWN in Lean (argument): it satisfies H2 in count form for every whole and every pair of cuts. At most one alternative `x₀` of a joint registration has branch weight `v > 1/2`; every other is weighted linearly. So the record of a cut is the vector `p` of row sums (the diagonal of `ρ_ι`) with mass `δ = v (v − 1/2)` removed from the row `i₀` containing `x₀` and every entry renormalised: `w_{i₀} = (p_{i₀} − δ)/(1 − δ)`, `w_j = p_j/(1 − δ)`. Since `δ ≤ 2 p_{i₀} − 1`, `w_{i₀}` stays the largest entry, and every partial sum of the largest entries of `w` is at most that of `p`: `w` is majorised by `p`, so `H(w) ≥ H(p) ≥ S(ρ_ι)`. The cut's count never falls.

So the second law in count form does not fix the weights: a rule can obey it for every cut and still not be `‖c_a‖²`. What fixes them is H1, that a cut's record is a function of what the cut reads.

COMPARISON. Peres (1989) showed that a nonlinear modification of quantum mechanics that could distinguish two preparations with the same density matrix would let a cycle with semipermeable membranes violate the second law. The premise of that argument, that the thermodynamic state of a system is fixed by its density matrix, is H1 read thermodynamically: the cut's thermodynamic state is fixed by what it reads. Hänggi and Wehner (2013) derive a similar link between a violation of the uncertainty relations and a violation of the second law. Section S′ asks whether a cycle turns a violation of H1 into net negative heat at one temperature. It does not in any ledger whose entropy is a state function: the swap rule violates H1 and satisfies the cycle form (`cycleForm_not_blind`).

### (g) What the theorem covers, and the rung

* **Complete registrations.** `WeightRule` gives weights to alternatives that are single modes of the whole, and a cut's coarser record is the marginal of a joint complete registration. A registration whose alternatives have dimension greater than one with the rest left unregistered (the label blocks of §A1) needs two further steps, NOT SHOWN in Lean: covariance under every reversible change inside each alternative (the general form of `PhaseBlind`), which makes the weights a function of the branch weights and the dimensions of the alternatives; and `Unoccupied` applied inside an alternative, which removes the dimensions. Alternatively, a block registration is the marginal of a complete one when the cut's weights do not depend on whether an unread part is registered by another cut; that condition is additivity over refinements on an unread tensor factor and is not used.
* **Inputs that remain.** Complex amplitudes; the whole as a tensor product of the parts the cuts read; unitary change; the rule taking the state's coordinates in the registration's basis (covariance under the whole's unitaries). None of these is derived.
* **Rung.** Every whole in the Lean is finite. The ontology's modes are infinite-dimensional. What transfers: each hypothesis is required only on wholes with finitely many occupied modes, which are states of the infinite whole too, and with `Unoccupied` a statement about a finite whole is a statement about the same state in any larger one. The conclusion concerns the branch weights of finitely many alternatives, which is what a readout with finitely many outcomes produces whatever the dimension of the whole: its components `Π_b ψ` are mutually orthogonal and finitely many. NOT SHOWN: a rule defined for states with infinitely many occupied modes, or registrations with infinitely many outcomes.

### (h) Compatibility with the other pieces

* **Section A.** The ledger of A to A8 uses the pinching with weights `tr(ρP)`. Section S supplies those weights for complete registrations under H1 and H1′; nothing in A changes.
* **Section L.** `record_blind_iff` is a statement about deterministic records reading through a map `π`. `Blind` is the same statement for the weights of a probabilistic record. The two agree in content but are different Lean objects: NOT SHOWN, a lemma deriving `Blind` from `record_blind_iff` applied to records that store the alternative registered.
* **Busch's theorem.** `EffectProbability.born_rule` assumes additivity on all effects and gets `tr(ρE)` for every effect. Section S assumes no additivity and gets `‖c_a‖²` for complete registrations; it says nothing about effects that are not projections.

### Verdict

* "The quantum rules for observation are the second law applied to registrations" is **not** a theorem, and on the evidence of (f) it is not true in the count form of the second law: the flattened rule keeps every cut's count from falling and does not give the weights `‖c_a‖²`.
* What is a theorem (`born_of_blind`): **given complex amplitudes, the whole as a tensor product of what the cuts read, and unitary change, the weights of every complete registration are `‖c_a‖²` exactly when the record of each cut depends only on what that cut reads (H1, the programme's no-signalling, §L's blindness), does not count unoccupied modes (H1′), and does not see the phases inside an alternative or the names of the alternatives.** Additivity, the input of Busch's theorem, is derived (`W_coarse`).
* Which conditions are thermodynamic: H1 can be read as "a cut's thermodynamic state is fixed by what it reads", the premise of Peres's second-law argument; it is not the second law itself. H1′ is the infinite-dimensional whole: a finite cut cannot count modes nothing occupies. The second law in count form excludes the power rules on the witnesses of (e) but does not select the weights.
* New or known: a formalisation of a known line of argument. COMPARISON: Zurek's derivation from envariance (2003, 2005) uses phase invariance (here `PhaseBlind`), invariance under swaps undone on the environment (here `Blind`), fine-graining with an ancilla to reach rational weights (here `W_coarse`, `W_rational`) and continuity (here replaced by monotonicity, `g_mono`). Gleason's theorem and Busch (2003) assume additivity. What is specific here: `Unoccupied` is isolated as the condition that zero amplitude carries no weight, and shown independent (`depol_*`); the derivation is machine-checked; the 3-4-5 witness rules out every power rule `k ≠ 0, 2` on one two-qubit whole.

### Referee objections (S)

1. **"`marginal` already assumes additivity"** (referee). It sums the weights of alternatives of one joint registration, which is how a classical record is coarse-grained. Busch's additivity relates the weights of different registrations; here that relation (`W_coarse`) is proved, by comparing two different wholes with the same reduced state.
2. **"`Unoccupied` is noncontextuality in disguise"** (referee). It concerns only alternatives with zero amplitude. The depolarised rule satisfies everything else and fails it, so it carries content the others lack; it does not say that the weight of an occupied alternative is independent of the rest of the registration.
3. **"A cut's entropy may fall when it becomes correlated with another record"** (referee, against reading (e) as a second-law violation). The joint record's entropy rises in both witnesses; standard thermodynamics allows a marginal to fall. My view, labelled as mine: under premise 6 each cut keeps its own count, so a fall in one cut's count with no registration it pays for is a violation of that cut's ledger. This is the programme's reading, not the textbook one, and (f) shows it does not select the weights anyway.

### Next steps (S)

1. The cycle: done in S′, with a negative result. The cycle form is the count form, and the swap rule violates H1 while satisfying it.
2. Block registrations: formalise covariance inside an alternative and `Unoccupied` inside an alternative, covering the label blocks of §A1.
3. Derive `Blind` from `record_blind_iff`.

## S′. The cycle

Lean: `Unification/Quantum/BlindCycle.lean`.

The question left by S: does a weight rule that is not blind to the unread part run a cycle at one temperature that exports net negative heat? If so, `Blind` would follow from the second law in cycle form (Kelvin), and "the weights of a registration are forced by the second law" would be a theorem. COMPARISON, labelled: Peres (1989) showed that nonlinear variants of the Schrödinger evolution violate the second law; Hänggi and Wehner (2013) link a violation of the uncertainty relations to one; the standard link between signalling and work runs a Szilard engine on a signalled bit.

**Answer: no.** In every ledger in which entropy is a function of the state, the cycle form is equivalent to the count form, and a rule that signals can satisfy the count form wherever `‖c_a‖²` does. The second law excludes a rule only where the rule lowers some count. It does not exclude signalling.

### (a) The cycle form, and how it differs from the count form

| Statement | Content | Status |
| --- | --- | --- |
| `Ledger`, `Run`, `CycleForm` | A ledger has states, an entropy `S` (nats) and allowed steps `x ⟶ y`, each exporting a heat `q` (units of `k_B T`) to one bath. A run is a chain of steps. **Cycle form:** no closed run exports net negative heat. | Definition |
| `StepClausius` | Every step exports at least the entropy it removes, `S x − S y ≤ q`. | Definition |
| `run_clausius`, `cycleForm_of_stepClausius` | Clausius for each step, against one state function, gives the cycle form (by telescoping). | THEOREM |
| `stepClausius_of_cycleForm`, `negative_cycle` | The converse holds for a step that can be undone at its floor (`Reversal`): the cycle form gives Clausius for that step, and a step below its floor, once undone, is a closed run with negative heat. | THEOREM |
| `landauerLedger_cycleForm` | The library's `Landauer.ThermodynamicProcess` (one bath, the second law as its one field) is such a ledger, so chains of these processes satisfy the cycle form. This formalises the standard step from Clausius to Kelvin. | THEOREM |
| `RegLedger`, `toLedger` | A registration ledger on a whole `ι × κ`. A cut's entropy is a function `σ` of the state it reads, `ρ_ι` (Peres's premise, granted in full). A record's entropy is its Shannon entropy. Any other steps are allowed: reversible changes, Landauer processes, preparations. The rule `R` adds the registrations `cut Ψ ⟶ record (marginal R Ψ)`, each exporting the entropy it produces, `H(record) − σ(ρ_ι)` (the programme's floor, `RegistrationHeat.Reversible`). | Definition |
| `CountForm` | The count form of S: `σ(ρ_ι) ≤ H(marginal R Ψ)` for every whole. A registration does not lower the cut's count below the entropy of what it read. | Definition |
| `cycleForm_of_countForm` | If the other steps obey Clausius, the count form gives the cycle form. | THEOREM |
| `countForm_of_cycleForm`, `cycleForm_iff_countForm` | The cycle form gives the count form for every registration that can be undone at its floor. | THEOREM, under `Restorable` (NAMED HYPOTHESIS) |

How the two forms differ. The count form is a statement about each registration taken alone. The cycle form is a statement about closed runs. In a ledger whose entropy is a state function, they differ only by reversibility: the count form implies the cycle form unconditionally, and the converse needs the registration to be undone at its floor. `RegistrationHeat` itself satisfies the cycle form by construction: its count is a `TickCount` and `heat_mono` gives nonnegative heat over every stretch. A rule whose count falls therefore cannot be written in that ledger, and `RegLedger` exists to let such rules be stated and refuted.

### (b) The engines: where the cycle form bites

`witnessLedger`: `σ` is the entropy of the diagonal of `ρ_ι`, which for a diagonal state is its von Neumann entropy. Its other steps prepare any whole from any record at the floor. This ledger is `Restorable`, so in it the cycle form is the count form (`witness_cycleForm_iff`), and the rule `‖c_a‖²` satisfies it (`born_witness_cycleForm`, with equality: `H_born`).

| Theorem | Statement | Status |
| --- | --- | --- |
| `power_four_engine` | `k = 4`, the whole `Ψ4`. The cut holds `diag(9/25, 16/25)`. Registration lowers its count from `h(9/25)` to `h(81/337)`; preparing `Ψ4` again at the floor closes the run with negative heat `2(h(81/337) − h(9/25))`. | THEOREM |
| `power_one_engine` | `k = 1`, the whole `Ψ1`: the same, from `h(16/25)` to `h(28/43)`. | THEOREM |
| `power_gt_two_not_cycleForm` | Every power rule with `k > 2` violates the cycle form, on `Ψ4`: the record `A/(A + B)` with `A = (9/25)^{k/2}` and `B = (16/25)^{k/2}` lies below `9/25` because `9^{k/2−1} < 16^{k/2−1}`. | THEOREM |

These engines turn a lowered count into heat. None of them uses the unread part.

### (c) The signalling engine, computed

The engine named in S: two cuts, `A` reading `ι` and `B` holding the unread `κ`. Alice's classical bit `b` chooses whether to apply the reflection `Hw` to `κ` in `Ψ4`. The state `ρ_ι` that `A` reads is the same either way (`reduced_unread`).

The rule that signals is `swapRule` (d). Under it, `A`'s record flips from `(16/25, 9/25)` to `(9/25, 16/25)` (`swap_signal`), so the bit is written into `A`'s record with no exchange through the cut. With `b` uniform, `A`'s record averaged over the bit is `(1/2, 1/2)`, with entropy `ln 2`, while given the bit its entropy is `h(9/25) ≈ 0.653`. The mutual information is `I = ln 2 − h(9/25) ≈ 0.040` nats (`swap_bit_in_record`). Under `‖c_a‖²` it is zero.

The cycle at the floors, in units of `k_B T`:

| Step | Heat, swap rule | Heat, `‖c_a‖²` |
| --- | --- | --- |
| Szilard: write the uniform bit `b` | `−ln 2` | `−ln 2` |
| Reflect `κ` if `b = 1` (reversible, unread) | `0` | `0` |
| Register `A`: the joint (bit, record) entropy minus that of (bit, cut) | `0` | `0` |
| Erase the bit using `A`'s record | `ln 2 − I` | `ln 2` |
| Erase `A`'s record | `ln 2` | `h(9/25)` |
| Prepare `Ψ4` again | `−h(9/25)` | `−h(9/25)` |
| **Net** | **`0`** | **`0`** |

The `I` that the signal saves when the bit is erased is paid back exactly when `A`'s record is erased: the bit that arrived in the record raised its entropy by `I`. Run in either order, the cycle exports zero at the floors. The registration step has the same joint entropy under both rules: for every classical label and every family of wholes, the joint record of (label, cut) has the Born entropy (`swap_labelled_entropy`). So a bit that crosses with no exchange is not free energy in any ledger whose entropy is a state function, and the Szilard closing step does not produce negative heat.

### (d) The swap rule: not blind, and invisible to every such ledger

`swapRule`: when exactly two alternatives are occupied, each gets the branch weight of the other, `1 − ‖c_a‖²`; otherwise every alternative gets `‖c_a‖²`.

| Theorem | Statement | Status |
| --- | --- | --- |
| `swapRule_phaseBlind`, `swapRule_relabel`, `swapRule_unoccupied` | It has `PhaseBlind`, `Relabel` and `Unoccupied`. | THEOREM |
| `swap_signal`, `swap_not_unreadBlind`, `swap_not_blind` | On `Ψ4` the reflection `Hw` of the unread qubit flips the read qubit's record (`Φ4` has four occupied alternatives and gets the Born weights). It violates `UnreadBlind` and hence `Blind`. | THEOREM |
| `swapWeight_two`, `swap_push_perm` | For every whole and every coarse-graining `π` of its registration, the swap rule's record is a permutation of the record of `‖c_a‖²`. | THEOREM |
| `swap_marginal_perm`, `swap_sum`, `swap_entropy` | Every cut's record is a permutation of its Born record. Every symmetric function of it (its Shannon entropy, every count) takes the Born value. | THEOREM |
| `swap_count_blind` | Its counts are blind: two wholes in which the cut reads the same state give records of equal entropy. Its records are not blind. | THEOREM |
| `swap_countForm_iff`, `swap_cycleForm`, `swap_cycleForm_of_born`, `swap_witness_cycleForm` | In every registration ledger, the swap rule satisfies the count form exactly when `‖c_a‖²` does. When the other steps obey Clausius it then satisfies the cycle form; in particular it does so whenever the Born registrations satisfy the cycle form and are restorable. | THEOREM |
| `cycleForm_not_blind` | **There is a rule with `PhaseBlind`, `Relabel` and `Unoccupied` that violates `UnreadBlind` and satisfies the cycle form in every registration ledger whose other steps obey Clausius and in which `‖c_a‖²` satisfies the count form.** The cycle form does not imply `UnreadBlind`. | THEOREM |

So the general theorem asked for ("any weight rule violating `UnreadBlind` violates the cycle form") is false in this ledger, and the swap rule is a machine-checked counterexample. Unlike the flattened rule of S(f), whose count form is only argued, the swap rule's count form is a theorem.

### (e) Where Peres's line stops

COMPARISON. Peres's cycle needs a step that separates two preparations of a system with the same density matrix **before** they are registered: semipermeable membranes. In his setting the step exists because the nonlinear evolution makes the two preparations orthogonal. A weight rule leaves the reversible change unitary and alters only the weights of a registration, and a registration is a dimensional collapse. No step separates two wholes with the same `ρ_ι` without registering them, so no membrane exists. The membrane step (a reversible step that writes which preparation the cut holds, at no cost) is exactly the input the programme does not supply. NOT SHOWN: a Lean statement of the membrane step and of Peres's cycle under it.

### (f) The other inputs

| Statement | Content | Status |
| --- | --- | --- |
| `ZeroWeight` | An alternative with zero amplitude has weight zero. | Definition |
| `BranchPays` | An outcome of positive weight is at least one registration (one tick of a `RegistrationHeat` ledger) whose heat is drawn from the energy of its own branch, `ε ‖c_a‖²`. | NAMED HYPOTHESIS |
| `zeroWeight_of_branchPays` | `BranchPays ⇒ ZeroWeight`, by `TickAction.bits_le_budget` at `E = 0`: an empty mode holds no energy and pays for no bit. | THEOREM |
| `zeroWeight_of_unoccupied` | `Unoccupied` (with `PhaseBlind`, `Relabel`) contains `ZeroWeight`. | THEOREM |
| `primeRule_*`, `zeroWeight_not_enough` | `primeRule`: `|c_a|⁴` normalised when the number of alternatives is prime, `‖c_a‖²` otherwise. It has `PhaseBlind`, `Relabel`, `Blind` and `ZeroWeight`, and violates `Unoccupied` and the Born weights (`81/337 ≠ 9/25` on the qubit `(3/5, 4/5)`). | THEOREM |

READING. A joint registration of two cuts with at least two alternatives each has a composite number of alternatives, so `Blind` never compares a registration with a prime number of alternatives to anything. `Unoccupied` is the condition that ties registrations with different numbers of alternatives together. The energy budget supplies `ZeroWeight`, an empty alternative is never recorded, and that is strictly weaker. `Unoccupied` itself is a statement about the infinite whole (premise 4): how many of its unoccupied modes a registration lists is not physical. The budget is not what supplies it. `PhaseBlind` and `Relabel` are symmetry inputs: `PhaseBlind` is blindness to a reversible change inside an alternative, and `Relabel` says the names of alternatives are not physical.

### (g) Compatibility with premise 6

Premise 6 says that two systems share time only to the extent that they register each other: it is stated for counts. `swap_count_blind` shows that the swap rule keeps every count blind (a cut's count depends only on what it reads), yet `swap_not_blind` shows that it changes the content of a cut's record through an unregistered, reversible change of another part. The two pieces become compatible with `born_of_blind` exactly when premise 6 holds for the contents of records as well as their counts: no system's record changes except through what it registers. Then `Blind` is premise 6, and the Born weights follow from premises 4 and 6 and the symmetries. Whether premise 6 is meant this way is the author's statement to make. It is not added here.

### Verdict (S′)

* **Plain words.** A record that is not blind to the unread part does not, by that alone, run a cycle with negative heat. In every ledger whose entropy is a function of the state (the cut's entropy a function of what it reads), the second law in cycle form is equivalent to the count form, and a rule can signal while keeping every count at its Born value (the swap rule). The second law excludes the rules that lower a count (`k > 2`, `k = 4`, `k = 1`). It does not exclude signalling, because a bit that arrives in a record without exchange raises that record's entropy by exactly the information it carries.
* **The exact theorem available** remains `born_of_blind` from S: *given complex amplitudes, the whole as a tensor product of what the cuts read, and unitary change, the weights of every complete registration are `‖c_a‖²` under `Blind`, `Unoccupied`, `PhaseBlind` and `Relabel`.* The second law is not among its inputs. It is a consequence for the Born weights (the ledger of section A), and by `cycleForm_not_blind` it cannot replace `Blind`. The remaining inputs:
  * `Blind`: the locality of records, which is premise 6 for contents (g).
  * `Unoccupied`: a statement about the infinite whole. The budget gives only `ZeroWeight` (f).
  * `PhaseBlind`, `Relabel`: symmetries.
* **"The quantum rules for observation are the second law applied to registrations"** is not a theorem. In the form "the second law forces the weights" it is refuted in Lean (`cycleForm_not_blind`). The sentence the Lean supports is: *the quantum rules for observation are the locality of records applied to registrations of an infinite whole; the second law is then satisfied, and on its own it excludes only the rules that lower a count.*
* **Known or new.** (a) formalises standard thermodynamics: Clausius for each step against a state function is equivalent to Kelvin given reversibility. (e) is a reading of Peres's argument and names its non-thermodynamic input, the membrane. The swap rule as a counterexample to "second law ⇒ no-signalling" was not looked up in the literature for this section, so its novelty is not claimed.

### Referee objections (S′)

1. **"Your ledger is too weak: Peres's cycle uses membranes"** (referee). Yes, and that is the result: the membrane is the input that the second law needs and that a registration, being a collapse, does not supply (e).
2. **"An adaptive protocol (later steps chosen by earlier records) distinguishes the swap rule from Born"** (referee). It does, in its statistics. Its heat still obeys the cycle form, because every step of a run in a `RegLedger` obeys Clausius against one state function (`cycleForm_of_countForm`). That is the content of the theorem.
3. **"`σ` might not be the von Neumann entropy"** (referee). Every theorem in (a) and (d) holds for any `σ` that is a function of `ρ_ι`. Only the engines in (b) fix `σ` (the diagonal entropy), and on the diagonal states they use, it is the von Neumann entropy.

### NOT SHOWN (S′)

* The membrane step and Peres's cycle under it, in Lean.
* Power rules with `0 < k < 2` other than `k = 1`: count lowering on `Ψ1` (argued by convexity of `(4/5)^t + (16/15)^t`, not in Lean). `k < 0`.
* One ledger containing wholes of several shapes `ι × κ`. The proof is the same step by step (each registration step is Clausius), but it is not stated as one Lean theorem.
* Wholes with infinitely many occupied modes (rung: everything is finite, as in S).

### Next steps (S′)

1. The author's statement on (g): does premise 6 cover the contents of records? If it does, `Blind` is a premise and `born_of_blind` reads as Born from premises 4 and 6.
2. Formalise the membrane step and Peres's cycle, to show what it adds and that it is not supplied by a registration.

### Settled by the premises (lead, 19 December 2026)

S′(g) asks whether premise 6 covers a record's contents. The author's instruction on being asked was to check the ontology, and the premises answer it. Premise 6: "Two systems share time only to the extent that they register each other." Premise 21: the thermodynamics of a fold "is impossible to measure from the outside". A record whose contents changed through a reversible change of a part it does not read would share something with that part without registering it. So `Blind`, contents included, is premise 6 read with premise 21; the swap rule (`swapRule`) is excluded by premise 6 and not by the second law. With premise 4 (the infinite whole, which supplies `Unoccupied`) and the two symmetries, `born_of_blind` gives the weights `‖c_a‖²`. The sentence the theorems support: the quantum weights are the locality of records, applied to registrations of an infinite whole; the second law then holds, and on its own excludes only rules that lower a count. That `Blind` is premise 6 is a reading of the author's words by the lead, not a theorem.

## V. One hand-over: horizon, blowup and the end of the chart

Lean: `Handover.lean` (namespace `Unification.OneHandover`). Standard physics appears as formalised theorems or as labelled COMPARISON.

**Verdict.** The three cases share one structure. The fluid instantiates every field from its existing theorems. The horizon instantiates it once one input is added that `RadialEmitter` does not carry (the infalling clock's radius continuous from below at the crossing), and its two halves come from two developments that no theorem links (Schwarzschild rays for the description, section P's inflow for the whole). The chart fits the description half and not the whole half: sections M and O give no reversible whole past `x⁰ = 0`. Of the transfer candidates, (a) holds once it says whose count; (b) is a theorem for the fluid and is not shown to transfer: the chart's density diverges at fixed content with no mode model behind it; (c) is reconciled exactly for section P's inflow, and leaves a mismatch with the fluid's continuation; (d) is proved for section P's inflow, and it exposes a mismatch with section R's links. Premise 19, on the lead's reading, is by definition the "nothing behind" half of `NoInterior`; the other half (one outside link per entry) does not follow from it, and that is proved.

### (a) The structure (THEOREMS)

`Breakdown`: an `edge : ℝ` and a `load : ℝ → ℝ` with `load → +∞` as the label approaches the edge from below. The label is an ordering parameter of the description: coordinate `t`, the infalling clock's own count, `−x⁰`. `load l` is what the clocked 3+1 description must carry to hold at `l`. `Handover G W` adds the whole: a flow `G → W → W` with `flow 0 = id` and `flow (a + b) = flow a ∘ flow b`, and an energy it conserves. The structure does not tie the description's labels to the whole's steps.

* `Breakdown.no_finite_load`, `load_unbounded`, `covered_below`: for every bound `K` there is `l₀ < edge` past which every label needs more than `K`. What a description of load at most `K` covers stops at or below `l₀`.
* `Handover.whole_continues`, `Handover.handover`: every step of the whole, of any size, is undone by the opposite step, is injective, and keeps the energy. No step is singular.

| Field | Fluid (`fluid`) | Horizon (`horizon`) | Chart (`dustBreakdown`) |
| --- | --- | --- | --- |
| label, edge | coordinate `t`, `T★` | the infalling clock's own count `σ`, its crossing `τh` | `l = −x⁰`, `0` |
| load | `modeCount` (Leray's bound with Premise P) | `horizonLoad`: the advanced-time coordinate `v` that must elapse before any registration at `R > r_s` (a coordinate, not a `TickCount`; that a static clock at `R` counts in proportion to `v` is COMPARISON, not formalised) | the dust's frame density `N₀E/(A t² + B t)³` |
| load → ∞ | `modeCount_tendsto` | `horizonLoad_tendsto`, given continuity of `r` from below at `τh` (an input not in `RadialEmitter`) | `dustLoad_tendsto` |
| sense of "cannot continue" | Leray's lower bound on the peak; no fixed dimension (`no_fixed_dimension`) | readings capped at `τh/τ₀` (`record_capped`); the record ends under `OutsideSignalsGlobal` (`horizon_two_clocks_derived`); at every finite advanced-time wait the registered ticks stop short of `τh` (`finite_wait_capped`, under the continuity input) | no profile on all of `ℝ⁴` (`no_global_dust_light`); one on `x⁰ > ε` for every `ε` (`chart_breakdown`) |
| whole | prime sector, `evolve`, energy `‖x‖²` | section P's inflow, `inflowFlow`, energy `inflowEnergy e = ∑ᶠ r, e (x r)` | **NOT SUPPLIED** |
| labels tied to the whole's steps | NOT SHOWN (both real parameters; not identified) | NOT SHOWN | — |

**Findings for step 1.** Horizon: the field that fails without an added input is `load_tendsto`. The proof of the field uses the input; whether `RadialEmitter` alone gives it is NOT SHOWN. With the input, the delay theorem (`delay_ge`, `delay_log`, `registration_delay`) is the standard exponential redshift (COMPARISON), derived here from the ray equation by a Grönwall estimate. Chart: the field that fails is the whole. The content per unit coordinate volume, `N₀E`, is the same at every point of every profile (`counts_per_cell`, true by construction of `dustT`), but that is a number carried by the chart, not a reversible whole defined past `x⁰ = 0`. To make the chart a `Handover`, section M's tied-up modes would need a reversible flow whose restriction to `x⁰ > 0` is the dust and whose energy is `N₀E` per unit coordinate volume.

### (b) Transfers

**(a) Does the description's count stay finite up to the hand-over while the whole's change goes on?** It depends whose count, and the label it is read against.
* Read by the description's label, what a description of bounded load covers stops short of the edge (`covered_below`). Fluid: every finite registered time covers only `t < T★` (`global_in_registered_time`). Horizon: every finite advanced-time wait covers only `σ` below some `σ₀ < τh` (`finite_wait_capped`, under the continuity input), complementing `record_capped`.
* Read in what the description must spend, it is unbounded at the edge in both developments: the fluid's registered time diverges at `T★`, and so does the outside advanced-time delay before a tick sent at `σ` is registered, as `σ → τh⁻` (`registration_delay`, `horizonLoad_tendsto`). "The count stays finite" is proved for counts paid at a fixed price from a finite budget (`two_clocks`, `fluid_two_clocks`) and for the distant record under `OutsideSignalsGlobal` (`horizon_two_clocks_derived`), not for what the description must spend.
* The whole's change does not stop: `whole_continues` in every instance that has a whole.

**(b) Finite energy, unbounded peak ⇒ modes adding in phase.**
* THEOREM for amplitudes (`peak_sq_le`, `in_phase_attains`, `modes_ge`): `(∑ ‖aₖ‖)² ≤ N ∑ ‖aₖ‖²`, attained by equal amplitudes. A peak `P` at energy `E` needs `N ≥ P²/E` modes, and only in-phase addition reaches the bound.
* Fluid: `PeakDescription` (NAMED HYPOTHESIS: a finite-mode description whose ℓ¹ amplitude bounds the peak speed, at energy `≤ E`, the Leray–Hopf energy inequality). `modes_from_energy`: at least `A²/(E (T★ − t))` modes, diverging, without Premise P. Premise P's count `(L U/ν)³ ≥ (LA/ν)³ (T★ − t)^{−3/2}` is eventually the larger lower bound (not formalised). The two conditions of `PeakDescription` are motivated by the triangle inequality and Leray–Hopf; Leray–Hopf does not imply them jointly for a truncation of the solution's own coefficients. `handover_fixed_energy`: the prime sector carries every mode budget at fixed lifted energy `2` (the earlier `handover` used energy `2n`); it says nothing of a peak, and the state is not tied to the flow.
* Horizon: in section P's model the registration per link per step is fixed at `log₂ |S|` (`count_exchange`). Nothing peaks per link. What grows is links × steps. The peak-like quantity in the Schwarzschild description is the delay (the redshift), and it diverges in the label at fixed links.
* Chart: the frame density diverges at fixed content `N₀E` per unit coordinate volume (`chart_breakdown` items 3 to 5). No mode is added; the frame volume per unit coordinate volume, `e^{3f}`, goes to zero.
* So the transfer is **not shown**: the chart's density diverges at fixed content by `e^{3f} → 0`, with no mode model behind it. On the present accounts a peak at fixed content grows either by modes adding in phase (fluid) or by the description's own volume element vanishing (chart). For the two to be compatible, the chart's volume factor would have to be a count of modes: `e^{3f}` would have to count the substrate modes the dust's comoving content is spread over. NOT SHOWN.

**(c) The hand-over is not a registration (premise 19), yet a one-way crossing is one (section P).** Who registers what (`who_registers`): in the inflow the step is recoverable from the whole's state, so (reading `Recoverable` with `desc_count_zero_iff`) a record of the whole's full state makes no registration. The same step is one-way for the cut that reads the horizon layer, and that cut's record ticks at every step. Any two distinct states stay distinct in the whole at every step. "Nothing ends" is a statement about the whole. "It registers" is a statement about the outside description's cut. Both hold at once. Fluid: `prime_cut_closed`: the prime-sector rotation is one-way for no finite mode cut. Two states that agree on the cut agree there at every label. **Mismatch:** on the horizon's account a hand-over registers for the description because content crosses its cut. The prime sector, as built in `BlowupHandover`, moves no content between modes. It carries the capacity the clocked model lacks, but no crossing. For the fluid account to match, the continuation needs an exchange that moves content from the modes a truncation reads to modes it does not (in Navier–Stokes, the transfer the advection term makes). The prime sector's advection is zero (`advection_zero`). NOT SHOWN.

**(d) "Diffracts into the high-dimensional substrate."** Section P's inflow (THEOREMS; the inflow is not identified with the Schwarzschild description): the outside layers are closed under the inflow (`outside_closed`). Two states that agree outside give every record reading the outside the same history forever (`behind_unread_kept`, through `record_blind_iff`). In `crossing_diffracts`, two states differing only at the horizon layer are told apart by the outside cut now. One step later no outside record ever tells them apart again, and the whole keeps them distinct at every step. What crossed is carried by modes the description never reads again, and it is not lost. Fluid: the same holds trivially in the prime sector (`prime_cut_closed`), where nothing crosses. Chart: no whole, so NOT SHOWN.

**Are the boundary record's links the description's remaining access?** Not in section P's model: after the crossing the outside has no exchange link to what crossed (`outside_closed`). Section R's `NoInterior` gives each entry one exchange link to the outside. If that link could return content, the crossing would be two-way, and a record with one more slot need not register a two-way exchange (`twoWay_buffer_count_zero`). **Mismatch, stated as compatibility work:** for (d) and section R to agree, `out e` must be read as "the outside's record holds the bit entry `e` registered", an entry of the record, and not as a channel through which `e` can swap content back. On that reading the remaining access is the record, not the content.

### (c) Premise 19 and `NoInterior`

**The lead's reading** (the lead's, not the author's words): "the 3+1 structure breaks down at the horizon" means no 3+1 region continues behind it. Space is exchange that leaves no record (premise 18), so the reading is `NoContinuation`: no entry has an exchange link to an entry behind it.
* `noInterior_iff` (THEOREM): `NoInterior ⇔ NoContinuation ∧` every entry has exactly one outside link.
* `noContinuation_not_noInterior` (THEOREM): a storage with nothing behind whose single entry has no outside link (`0` links for `1` entry), and one whose entry has two (`2` links). Neither is `NoInterior`, and in neither are the links the entries, so `L_t = L₀ + Σ crossed` does not follow.
* So premise 19, on this reading, **is by definition the "nothing behind" half of `NoInterior`, and does not give the "one outside link each" half** (proved). The gap is exactly the number of outside links per entry. Reading (lead's, NOT SHOWN): by (d), an outside link of an entry is a bit held by the outside's record, not an exchange channel, so the missing half is "each entry is one registered bit held by the outside", close to but not the same as the upper half of `EntryPerBit` (which counts entries, not links per entry). That is section R's open point, now isolated.

### (d) From the horizon back to the fluid

* `wavenumber_area` (THEOREM, section P's `area_not_volume` read on wavenumbers; an exchange model of mode contents, a permutation, not the Navier–Stokes nonlinearity): if the cut holds the wavenumber box `[0, N)³` and the exchange of mode contents moves content by at most one unit in each wavenumber component (`Local`, a condition: a triad couples `p`, `q`, `p + q`, which need not be neighbours), the cut's description record registers at most `6 N² log₂ |S|` bits a step. That is the box's shell, not its `N³` modes.
* `steps_from_area`, `steps_diverge` (THEOREMS): if Premise P's demand `κ N³` registrations per unit coordinate time is met by steps that each register at most the shell `6 N² b`, then at least `κ N/(6b)` steps are needed per unit coordinate time. With `N = L ‖u‖_∞/ν` at a Leray blowup, `s t ≥ (κLA/(6bν)) (T★ − t)^{−1/2}`, which diverges.
* A first-law-like identity: `links_gain_eq_bits` is stated for any finite region of any exchange, so it covers the wavenumber cut under `NoInterior` and `EntryPerBit` (not instantiated separately). Nothing new is derived for the fluid by it.
* NOT SHOWN: that viscous dissipation (premise 9) is such a local exchange in wavenumber space; a blowup set in physical space whose links bound the registrations; any identity tying the fluid's registrations to an area of the flow.

### Named hypotheses (V)

`PeakDescription` (new: a finite-mode description of a Leray blowup at bounded energy). Inputs used where stated: continuity of the infalling clock's radius from below at `τh` (`horizonLoad_tendsto`); `Local` on wavenumbers (`wavenumber_area`); Premise P's demand met by shell-bounded steps (`steps_diverge`, an antecedent). `NoContinuation` is the lead's reading of premise 19, used only in §(c).

### NOT SHOWN (V)

A theorem linking the inflow's steps to the infalling clock's count; a reversible whole past the end of the chart; an exchange in the fluid's continuation that moves content across a mode cut; the "one outside link per entry" half of `NoInterior` from any premise; viscous dissipation as a local wavenumber exchange.

### Referee objections (V)

1. **The structure is thin** (referee). `Breakdown` is one limit and `Handover` a group action. *My view:* that is what the three cases share, and no more was found. The content is in the instances: the delay theorem, the fixed-energy continuation, the mode bound from energy, the reconciliation of (c), the blindness of (d), and the two gaps (the chart's whole, absent from sections M and O; `NoInterior`'s second half, proved not to follow from the reading).
2. **`PeakDescription` assumes finitely many modes** (referee). A smooth solution has infinitely many nonzero Fourier coefficients. The theorem is about descriptions: any finite-mode description that reproduces the peak at the whole's energy needs that many modes. This is the dimension rung: the bound is about the clocked description, not the infinite-dimensional modes.

## W. Areas counted in links and the metric they define

Lean: `RegistrationHeat/AreaMetricLorentz.lean` (the algebra at a point, every signature, and `d = 4`), `RegistrationHeat/LinkCrofton.lean` (link counts from a distribution of link directions), `RegistrationHeat/LinkMetricField.lean` (the link metric as a field, its Ricci tensor, whole links). Known mathematics is formalised and labelled; standard physics appears as COMPARISON.

**Verdict.** Section R left (iii), `LinkMetric`, as the one bare assumption: areas counted in exchange links change along light rays as a metric's areas do. It is now split into pieces that are each either proved or sharply located. (1) At a point, areas of 2-planes fix a metric of any signature up to sign in every `d ≥ 3`, and the areas of the spacelike 2-planes alone (local horizon cross-sections in every frame) fix a Lorentzian one exactly. (2) A metric whose areas are link counts exists only if the exchange runs in infinitely many link directions: every finite set of directions gives a piecewise-linear count that no metric has, and an isotropic continuum gives one (a witness is machine-checked). (3) With the metric fixed by the counts, its Ricci tensor is fixed by the counts, so the focusing the library computes from a metric (D¹⁰, D¹³, D¹⁴) is a property of the exchange, not an independent input. (4) What remains of (iii) is whole-number counting on finite cross-sections (`WholeLinks`) and the existence of counts on time-tilted cross-sections: link counts taken in one spatial slice determine the 3-metric and give **no lapse** (proved). The lapse is NOT SHOWN.

### (a) What an area is, at a point (THEOREMS; known mathematics: area metrics, Schuller and Wohlfarth 2006)

`gram g u v = g(u,u) g(v,v) − g(u,v)²`, the squared area of the parallelogram on `u, v`: positive on spacelike 2-planes, negative on timelike, zero on null ones, for Lorentzian `g`.

* `gram_eq_wedge`: for symmetric `g`, `gram g u v = ½ Σ b_{ij} b_{kl} g_{ik} g_{jl}`, `b = u ∧ v`. The squared area is a quadratic form in the bivector, in every dimension.
* `gram_congr`, `gram_smul`: `gram (Pᵀ g P) u v = gram g (Pu) (Pv)`; `gram (c g) = c² gram g`, so `g` and `−g` give every 2-plane the same area.
* `gram_unique` (every signature) and `lorentz_unique`: in `d ≥ 3`, a symmetric `h` with the same squared areas as a nondegenerate `g` (`g = Pᵀ D P`, `D` diagonal with nonzero entries) is `g` or `−g`. The proof reads off the 2 × 2 minors through one index (`minor_diag`, `minor_mixed`) and shows that a third index forces the off-diagonal entries to vanish (`eq_of_gram_diagonal`).
* `two_dim_not_unique`: in `d = 2` it fails (`1` and `diag(2, ½)`). One number per 2-plane fixes the determinant of the 2-metric, nothing else. **One element of a horizon cross-section carries one number, its area element; its 2-metric is not in the count.**
* `gram_eq_of_open`, `gram_unique_of_open`: the squared area is a polynomial, so agreement on any nonempty open set of pairs `(u, v)` is agreement everywhere.
* `spacelike_counts_fix_metric`: in `d ≥ 3`, a Lorentzian `g` is fixed up to sign by the areas of the 2-planes it calls spacelike. These are the cross-sections of local horizons through the point in every frame.
* `neg_not_lorentzian`, `lorentz_unique_exact` (`LinkMetricField`): if `g` has signature `(−, +, …, +)`, `−g` does not (a positive-definite 2-plane of `g` would be a negative-definite 2-plane of `η`, and `η` has none). So two Lorentzian forms with the same spacelike areas are equal.
* `null_plane_zero`, `null_planes_conformal`: null 2-planes have area zero, and `c g` has the same null 2-planes as `g`. Counts on null surfaces alone see the light cone and no scale.

**Dimension 4: the 21 = 20 + 1 count and the closure condition.** Bivector coordinates `(b₀₁, b₀₂, b₀₃, b₂₃, b₃₁, b₁₂)`; an area form is a symmetric `6 × 6` matrix `Q`, read on simple bivectors `b = u ∧ v`.

* `gram_eq_compound`: `gram g u v = bᵀ C(g) b`, `C(g)` the matrix of 2 × 2 minors of `g`.
* `plucker_biv`, `quad_zero_on_simple`: every simple bivector has `bᵀ E b = 0` (`E = [[0, 1], [1, 0]]`, the Plücker relation), and a symmetric `Q` vanishing on every simple bivector is a multiple of `E`. **The areas of 2-planes see 20 of the 21 components of an area form; the one they miss is the Plücker direction.** A metric has 10.
* `closure`, `trace_plE_compound`: `(E C(g))² = det g · 1` and `tr(E C(g)) = 0` for every symmetric `g`.
* `areaForm_eq`, `axionFree_eq_compound`, `closure_of_metric_areas`: if an area form gives every 2-plane the squared area of a symmetric `g`, its Plücker-free part `Q₀ = Q − (tr(EQ)/6) E` is `C(g)`, and `(E Q₀)² = det g · 1`, with `det g < 0` for Lorentzian `g` (`lorentz_det_neg`). This is a condition on the areas alone.
* `nonmetric_example`: `−b₀₁² − b₀₂² − b₀₃² + 2 b₂₃² + b₃₁² + b₁₂²` is the squared area function of no symmetric `g`. Its signs are those of `η` (timelike 2-planes negative, spacelike positive); only one spacelike plane is doubled, and the closure condition fails.

COMPARISON (published, not formalised here): the converse of `closure_of_metric_areas`, that a symmetric Plücker-free area form satisfying closure with a negative constant comes from a Lorentzian metric fixed up to a conformal factor, is the Toupin–Schönberg result in premetric electrodynamics ([Obukhov and Hehl 1999](https://arxiv.org/abs/gr-qc/9904067)). The conformal factor is then fixed by the scale of the areas (`gram_smul`).

### (b) Which exchange gives a metric (THEOREMS)

At a point, the exchange has a distribution `μ` over link directions `n` (the length of `n` weights the link). The links through a flat parallelogram with bivector `x = u × v` number

  `N(x) = ∫ |n · x| dμ(n)`  (the Cauchy–Crofton count).

By `AreaMetric.areas_exist_iff` the spatial metric whose areas are these counts exists exactly when `N²` is a positive-definite quadratic form in `x`.

* `linkCount_atoms`, `atomCount_cubic`: for finitely many directions the count is `Σ wᵢ |nᵢ · x|`; the cubic lattice gives section R's `|x₀| + |x₁| + |x₂|`.
* `atomCount_not_quadratic`, `finite_links_not_metric`, `finite_measure_links_not_metric`: **for every finite set of link directions (one positive weight on a nonzero direction), no metric has the link counts as its areas.** Across the plane `n₀ · x = 0` the count has a kink: `N(x₀ + εb) + N(x₀ − εb) − 2N(x₀) ≥ 2 w₀ (n₀ · b) ε`, of first order in `ε`; for `N² = q` the parallelogram law for `q` makes the same second difference of order `ε²`. The count of finitely many directions is the support function of a zonotope; a metric's is that of an ellipsoid.
* `linkCount_isotropic`: if `μ` is invariant under every reflection, `N(x) = N(e₀) |x|`; no integral is evaluated, invariance and homogeneity are enough. `isotropic_links_metric`: with `N(e₀) > 0` it is the area function of `N(e₀) · 1`.
* `linkCount_map`, `linear_image_links_metric`: for `μ = A_* μ₀` (`A` invertible, `μ₀` isotropic), `N(x) = N₀(e₀) |Aᵀ x|` and a metric exists; its squared area is the form `N₀(e₀)² A Aᵀ` in the bivector. This is the sufficient half of the exact condition on `μ`.
* `ballDirections_isotropic`, `ballDirections_count_pos`, `ballDirections_metric`: the uniform distribution of link directions and weights in a ball is isotropic and has positive count, so the hypotheses are inhabited.

COMPARISON (standard, not formalised): for the uniform distribution on the unit sphere the constant is `N₀(e₀) = 2π` (Crofton). The necessary half, that an ellipsoidal count forces the even part of `μ`'s angular distribution (weighted by `|n|`) to be a linear image of the uniform one, is the uniqueness of the generating measure of a zonoid (Alexandrov; Petty; Schneider, *Convex Bodies*, §3.5): NOT SHOWN here.

**What the pieces say together.** Premise 4 puts infinitely many modes in the substrate. `finite_links_not_metric` is the matching statement on the exchange side: a metric exists only if the exchange at a point runs in infinitely many link directions. It does not derive isotropy (or the linear-image condition) from premise 4. Section AI replaces the assumption: for an exchange that crosses every surface, the counts are a metric's areas exactly when they record no direction (`BlindIsotropy.blind_iff_metric`), which is premise 18 read with premise 22.

### (c) The link metric as a field, and its light rays (THEOREMS)

* `AreasCountLinks count g`: a 2-plane is spacelike for `g` exactly when links cross it, and then its squared area is the squared count (area in units of the area per link). `areasCountLinks_unique`: two Lorentzian forms whose areas count the same links are equal. `areasCountLinks_self`: every form satisfies it with its own areas.
* `LinkMetricField count m` (NAMED HYPOTHESIS, (a) and (b) at every point): the `Geometry.Metric` `m` is Lorentzian at every point and its areas count the links there. `linkMetricField_flat`: inhabited by the flat metric.
* `linkMetricField_unique`, `inv_unique`, `ricci_unique`: two smooth metrics with the same link counts have the same components, inverse and Ricci tensor. The library computes the focusing of light rays from the metric alone: `raychaudhuri_focusing_jet` (D¹³: `dθ/dλ = −Ric(u,u)` for every metric, along congruences null and geodesic to first order), `conformal_clausius_iff_einstein` (exact light rays for `e^{2φ} η`), `split_clausius_iff_einstein` (D¹⁴, every metric in `TimeSplit`). So under `LinkMetricField`, the `δA = c k·R k` of `SpacetimeHorizonField.raychaudhuri_area` is a property of the link counts, at exactly the order those theorems hold: exact rays for `e^{2φ} η`, first order at the point for every other metric.

### (d) What then remains of `LinkMetric`: whole links (THEOREMS)

* `WholeLinks` (NAMED HYPOTHESIS): on every null generator the cross-section holds `⌊N₀⌋` links at the start of the pencil and `⌊N₁⌋` at the end (real counts `N₀, N₁ ≥ 0`), and `δA = a (N₁ − N₀)`. The last clause is (c) when `a N` is the link metric's area of the cross-section.
* `linkMetric_of_wholeLinks`: `WholeLinks` ⇒ `LinkMetric`; the error is two roundings, each in `[0, a)`, so the difference lies in `(−a, a)`. This is the bounded mismatch that section R needs to avoid `exact_linkMetric_vanish`, and it arises here from whole links, not from a choice.
* `einstein_of_whole_links`: Einstein's equation from `NoInterior`, (ii) `CrossedAreLost` and `WholeLinks`.

`WholeLinks` takes the real counts as data. It does not compute them as integrals of the link density over a finite cross-section, and it is satisfiable for any `δA` by choosing them; its content is the identification "the real count of a cross-section is its Crofton integral and its link metric area over `a`". That integral, and the whole number of links crossing a finite surface, are NOT SHOWN.

### (e) The time direction: no lapse from counts in one slice (THEOREMS)

* `static_links_no_lapse`, `static_links_not_lorentzian`: suppose every 2-plane is given the squared area of its projection on the slice `x⁰ = 0` under a 3-metric. That is what links at rest in one frame give: the Crofton count of (b) taken in one slice. Then every symmetric `h` with those areas has `h₀ᵢ = 0` for every `i`, so it is degenerate and not Lorentzian.
* `slice_areas_miss_lapse`: `η` and `diag(−4, 1, 1, 1)` (lapse 2, `lapse2_lorentzian`) agree on every 2-plane in the slice, and give the plane on `e₁` and `(¼, 0, 1, 0)`, spacelike for both, the areas `15/16` and `3/4`.

So the spatial Crofton count fixes the 3-metric and nothing in the time direction. The lapse is in the counts on **time-tilted** cross-sections (`spacelike_counts_fix_metric` fixes it from them). For a Lorentzian metric the count on the plane spanned by `e₁` and `e₂ + s e₀` must fall as `1 − s² N²` (lapse `N`) and reach zero where the plane turns null.

**Mismatches, stated as compatibility work.**

1. *Spatial Crofton count against the Lorentzian area.* The Crofton count of (b) does not change when a cross-section is tilted in time (it sees only the projection; `static_links_no_lapse`). A Lorentzian area falls with the tilt. For the two to be compatible, the exchange links must have their own spread in the time direction (links that are themselves moving, so a tilted surface is crossed by fewer), with the count reaching zero at the tilt of the signal cone. Equivalently: in `d = 4` what crosses a 2-surface is a link's 2-dimensional history, and the count is `∫ |b ∧ ω| dμ(ω)` over such histories. Whether that count closes (`closure_of_metric_areas`) is NOT SHOWN. Section AQ gives the exact condition: if the squared count is a quadratic form in the bivector, the time-tilt law is the Lorentzian one exactly when the count records no frame (`FrameBlindArea.tiltLaw_iff_frameBlind`). What is left of this mismatch is that the exchange's tilted count is quadratic and frame-blind.
2. *D¹⁷ against (e).* D¹⁷ found that a uniform lapse (`g₀₀ = −1`, one link per step) makes `AreaIsCount` fail wherever there is matter in `d ≥ 4`. (e) says the lapse cannot come from counts in one slice at all; it is the tilt at which a moving cross-section stops being crossed. For D¹⁷ and (e) to be compatible, that tilt must vary with the local registration rate (premise 6: every registering system keeps its own count), falling near matter. A lapse built from the rate of registration per link is a candidate, NOT SHOWN.
3. *Closure against isotropy.* A spatially isotropic count with any time-tilt law gives a 4D area form; it is a metric's exactly when its Plücker-free part closes with a negative constant. Which tilt laws close is NOT SHOWN beyond the metric ones. Section AQ: every frame-blind quadratic area form is a metric's (`frame_blind_area_of`), so it closes.

### Inputs (W)

Premise 18; premise 4 (only as the comparison in (b)). Named: `LinkMetricField`, `WholeLinks`. Definitions, not hypotheses: `HasSignature`, `IsLorentzian` (congruence to a diagonal form, Sylvester), `Isotropic`, `AreasCountLinks`. Existing: `NoInterior`, `CrossedAreLost`, `flux_is_lost_heat`, `Reversible`, `SpacetimeHorizonField`.

### NOT SHOWN (W)

The converse of the closure condition (published: Toupin–Schönberg); the necessary half of the condition on `μ` (zonoid uniqueness); isotropy of the exchange from premise 4 (section AI derives the metric from `DirectionBlind`, the reading of premises 18 and 22, instead of from isotropy); the Crofton integral over a finite cross-section and the whole links crossing it (the content of `WholeLinks`); a time-direction law for the link counts, hence the lapse (section AQ reduces it to frame-blindness of a quadratic count, `tiltLaw_iff_frameBlind`); smoothness of the link metric from a smooth field of link distributions; exact light rays for metrics outside `e^{2φ} η` (as in D¹³).

### Referee objections (W)

1. **`WholeLinks` is `LinkMetric` again** (referee). As a Lean statement it is sufficient for `LinkMetric` and satisfiable for every `δA`, so on its own it adds nothing; the module says so. What is new is everything around it: with the metric fixed by the counts (a), (c), the `δA` in it is that metric's focusing, so the only content left is that the whole links crossing a finite cross-section are its integrated link density. That is a counting statement about the exchange, with no geometry in it.
2. **Spatial link counts cannot give a Lorentzian metric** (referee). Correct, and proved (`static_links_no_lapse`). It is stated as mismatch 1, with the condition the time direction of the exchange would have to meet.
3. **Isotropy is assumed** (referee). It is a hypothesis of `isotropic_links_metric`, inhabited by `ballDirections`. The theorem that does not assume it is the negative one: no finite set of directions works. Section AI removes it: the input is that the counts record no direction (`DirectionBlind`), and with it the metric is a theorem (`blind_links_metric`), and the converse holds.

## X. Alignment is when energy enters the record

Premise 20 (author, 19 December 2026): waves in an infinite-dimensional space have to line up if they are to create any kind of structure, and when they line up there can be enough energy for energy transfer to happen in the spacetime record, enough to erase a bit. Lean: `RegistrationHeat/AlignmentThreshold.lean`, `RegistrationHeat/AlignmentDensity.lean`. The modes are read by one cut; `t` is a label along the reversible history, and time is the count the record keeps. The price of a bit is `RadiationHorizon.one_bit_threshold` (`ΔE ≥ k_B T ln 2`) and `TickAction.bits_le_budget`.

### (a) THEOREM: the energy at a cut from many modes

`n` modes with amplitudes `a_i`, frequencies `ω_i` and phases `θ_i(t) = ω_i t + φ_i`. The coherent sum is `Z(t) = Σ a_i e^{iθ_i(t)}`; the coherent energy `|Z(t)|²`; the incoherent total `Σ a_i²`; the ceiling `(Σ |a_i|)²`.

* `coherent_mem_Icc`: `|Z(t)|² ∈ [0, (Σ |a_i|)²]`. `coherent_eq_incoherent_add_cross`: `|Z|² = Σ a_i² + Σ_{i≠j} a_i a_j cos (θ_i − θ_j)`.
* `coherent_eq_ceiling_iff`: `|Z(t)|² = (Σ |a_i|)²` **exactly** when the modes are aligned at `t` (every `a_i e^{iθ_i(t)}` is `|a_i|` times one unit `u`). `aligned_of_common_angle`: a common phase modulo `2π` is an alignment. `coherent_ge_of_spread`: phases with `cos (θ_i − θ) ≥ c ≥ 0` give `|Z|² ≥ (c Σ a_i)²`.
* `tendsto_timeAvg_coherent`: the mean over labels `[0, T]` tends to `Σ_{ω_i = ω_j} a_i a_j cos (φ_i − φ_j)`; `tendsto_timeAvg_coherent_of_injective`: with pairwise distinct frequencies (no rational independence needed) it tends to `Σ a_i²`. The mean of each `cos (θ_i − θ_j)` with `ω_i ≠ ω_j` is at most `2 / (|ω_i − ω_j| T)` in size (`abs_timeAvg_cos_add_le`).
* `equal_amplitudes`: for equal amplitudes the ceiling is `n² a²` and the incoherent total `n a²`: alignment gives `n` times the energy.

### (b) THEOREM: the threshold

NAMED HYPOTHESIS `CoherentSupply M R` (the cut's available energy is the coherent sum): over any stretch no longer than the cut's resolution `τ`, the heat the record exports is at most `κ |Z(t)|²` at one label `t` of the stretch. What is assumed: the cut takes the in-phase sum at a single label and pools nothing across labels within `τ`. This is the opposite limit to section L's resonance overlap: a cut that averages over a window much longer than the label span over which the modes dephase gets the mean, which is the incoherent total by (a), and `LightSubstrate.overlap_tendsto` is that long-window limit for one pattern against one absorber mode. `WholeBits R` (the count is a whole number of bits) is a condition in the statements that use it.

A label is payable when `k_B T ln 2 ≤ κ |Z(t)|²`; **the alignment set is that superlevel set of `|Z|²`**.

* `registration_needs_payable`: a stretch of length `≤ τ` over which the record registers a bit contains a payable label. `window_bits_le`: such a stretch registers at most `κ (Σ |a_i|)² / (k_B T ln 2)` bits.
* `payable_coherence`: in the window `κ Σ a_i² < k_B T ln 2 ≤ κ (Σ |a_i|)²` (for equal amplitudes `κ n a² < k_B T ln 2 ≤ κ n² a²`), every payable label has `|Z|² > Σ a_i²` and positive cross terms: the modes are partly in phase there. `payable_iff_order`: payable exactly when the order parameter `|Z| / Σ |a_i|` is at least `r₀ = √(k_B T ln 2 / κ) / Σ |a_i|`; `tolerance_gt`: then `r₀ > √(Σ a_i²) / Σ |a_i|` (`1/√n` for equal amplitudes), the long-window root-mean-square order parameter. `payable_of_aligned`, `payable_of_spread`: an alignment, or phases within the spread `c`, pays when the ceiling, or `κ (c Σ a_i)²`, covers a bit.
* `no_alignment_no_record`, `tick_needs_alignment` (with whole bits): a stretch `[p, p + N τ]` with no payable label registers nothing; if the count advances over it, some label of it is payable. `count_le_alignedWindows`: over `N` windows the count is at most the window budget times the number of windows that meet the alignment set.
* `hot_bath_no_record`: if `κ (Σ |a_i|)² < k_B T ln 2` the record never registers, at exact alignment included.
* **The count's rate is at most the alignment density times the budget** (`rate_le_alignDensity`): for `0 < ρ ≤ τ / 2` with `(Σ |a_i| |ω_i|) ρ ≤ √(k_B T ln 2 / κ) / 2`, the bits per unit label over `[0, N τ]` are at most `κ (Σ |a_i|)² / (k_B T ln 2 · ρ)` times the density on `[0, N τ]` of `{t | k_B T ln 2 / (4κ) ≤ |Z(t)|²}`. The factor `4` and `ρ` come from the speed bound `|Z(s) − Z(t)| ≤ (Σ |a_i| |ω_i|) |s − t|` (`norm_amplitude_sub_le`): a payable label is surrounded by an interval of length `ρ` of labels with at least a quarter of the price.

### (c) THEOREM: how rare alignment is; time is rare relative to change

`AlignmentDensity.lean`. The `k`-th power of `Z` is the coherent sum of the words of `k` modes (`power_amplitude`), so the mean of `|Z|^{2k}` converges (`tendsto_timeAvg_coherent_pow`; COMPARISON: the Bohr mean of an almost-periodic function). When two words of equal total frequency are always rearrangements of each other (`PermResonant`, implied by independence of the frequencies over the integers, `permResonant_of_intIndependent`), the limit is at most `k! (Σ a_i²)^k` (`moment_limit_le`), and Markov's inequality on `[0, T]` gives:

* `alignDensity_limsup_le`: the upper density of `{r ≤ |Z|²}` is at most `k! (Σ a_i² / r)^k` for every `k`; `alignDensity_limsup_le_exp`: at most `exp (−k)` when `e k Σ a_i² ≤ r`.
* `CoherentSupply.rate_eventually_le`: the bits per unit label are eventually at most the budget `κ (Σ |a_i|)² / (k_B T ln 2 · ρ)` times `k! (4 κ Σ a_i² / k_B T ln 2)^k + ε`.

For the prime clocks (`primeModes P a`: amplitude `a`, frequency `log p`, phase `0`, for `p ≤ P`; `n = π(P)`): the frequencies are independent over the integers by unique factorisation (`primeModes_intIndependent`); the incoherent total is `n a²`, the ceiling `n² a²`, and the clocks are aligned at label `0` (`primeModes_energies`).

| Price, as the threshold `r` for `|Z|²` | Upper density of the alignment set | Theorem |
| --- | --- | --- |
| a fraction `c²` of the ceiling, `r = c² n² a²` | `≤ exp (−⌊c² n / e⌋)` | `prime_alignment_exponential` |
| a multiple `λ` of the incoherent energy, `r = λ n a²` | `≤ k! / λ^k` for every `k`, free of `n` | `prime_alignment_at_multiple` |

So the count of a record fed by the prime clocks advances only on a set of labels whose density falls exponentially in the number of clocks once the price is a fixed fraction of the aligned energy: time is rare relative to change. Explicitly, if `k_B T ln 2 / (4κ) = c² n² a²`, `rate_eventually_le` with `k = ⌊c² n / e⌋` (and `factorial_mul_pow_le_exp`) bounds the bits per unit label eventually by the budget `κ n² a² / (k_B T ln 2 · ρ)` times `exp (−⌊c² n / e⌋) + ε`. `primeModes_re`: `Re Z = a S_P(t)`, so `AlignmentRare`'s event `S_P ≥ c n` (density `≤ 2 exp(−c² n)`) lies inside the alignment set at `c² n² a²`; the bound here is on the larger, phase-free set, which is what a cut that reads relative alignment of the modes, with no external phase, can use. COMPARISON (not proved): for large `n`, `|Z|² / (n a²)` is asymptotically exponentially distributed, so the density at `λ n a²` tends to `e^{−λ}`; the proved bound at `k = ⌊λ⌋` is within a factor of order `√λ` of it.

### (d) THEOREM: alignment recurs, so the count never stops being possible

* `simultaneous_return` (Dirichlet's pigeonhole argument; COMPARISON: Kronecker's theorem, Poincaré recurrence): for any finite family, any step `s` and `K ≥ 1`, some `m ∈ [1, K^n]` turns every phase by whole turns up to `2π / K` over `m s`.
* `amplitude_recurs`: `Z` returns within any `ε` of its value at any label, after every label. `payable_recurs`: if some label pays strictly more than a bit, payable labels occur after every label. `payable_recurs_of_aligned`: in particular after one alignment, when `k_B T ln 2 < κ (Σ |a_i|)²`.

With premise 1 (time does not stop): for every finite family, registrations remain payable after every label. That they are made is the record's (e). With the folds: the prime clocks are aligned at label `0` (`primeModes_energies`), and every finite cut's alignment returns after every label, to every tolerance (`Folds.finite_fold_recurs`, and here with the energy: `payable_recurs_of_aligned`). **The infinite family**: the whole of all prime clocks is aligned at exactly one label (`Folds.primeFlow_eq_zero_iff`). With amplitude `1/p` on the clock `p`, `primeModesInv_energy_peak`: the incoherent total stays `≤ 2` for every cutoff while the coherent energy at that alignment, `(Σ_{p ≤ P} 1/p)²`, tends to infinity (premise 12: energy finite, the peak grows as modes add in phase). For the infinite family itself the ceiling is infinite, so `CoherentSupply` is not defined there: what holds is the finite-cut statements and the single alignment of the whole.

### (e) THEOREM: structure needs alignment, in both directions exactly

A record entry that persists is a registered bit; a registered bit is a collapse (`tick_iff_collapse`) and costs at least `k_B T ln 2` (`one_bit_threshold`); under `CoherentSupply` that energy is available only at payable labels. So:

* **No alignment ⇒ no registration ⇒ no record**: `no_alignment_no_record`, `tick_needs_alignment` (with whole bits).
* **Alignment does not force a registration**: `alignment_does_not_force`: the record that never registers satisfies `CoherentSupply` for every family, aligned or not.
* **Alignment permits one**: `alignment_permits_registration`: at any payable label `t₀`, the record registering one bit at `t₀`, paid at the floor, satisfies `CoherentSupply`.
* **Alignment with too hot a bath registers nothing**: `hot_bath_no_record`.

So alignment is necessary for structure in the record and is not sufficient; whether a payable label is used is the record's.

### (f) Is the record a projection?

The record map is many-to-one: a tick is a merge of histories (`tick_iff_collapse`), a projection in the plain sense. What (b) adds is **when** the projection can act (only in windows that meet the alignment set: `tick_needs_alignment`), **what it costs** (at least `k_B T ln 2` per bit, at most `κ (Σ |a_i|)² / (k_B T ln 2)` bits per window: `window_bits_le`), and **how often** (`rate_le_alignDensity`, `rate_eventually_le`). The record is the projection taken at the alignment events. What the alignment account does not fix is which histories are merged: that is the cut's read map. That a bit counted under `CoherentSupply` is a merge of a `FiniteCut`'s memory is NOT SHOWN as a theorem: the two models share no type.

### (g) Consequences

1. **The factor `n` and the nine-fourths counts.** The factor `n` between aligned and incoherent energy is a theorem (`equal_amplitudes`). Whether the alignment density of the relevant family is `n^{9/4}/n³ = n^{−3/4}`: for the prime clocks with equal amplitudes it is not forced. At a price fixed relative to the ceiling the density falls exponentially in `n`; at a price fixed relative to the incoherent energy the bound does not depend on `n` (table in (c)). By the COMPARISON law `e^{−λ}`, a density `n^{−3/4}` needs `λ = (3/4) ln n`: the price of a bit would have to be `(3/4) ln n` times the incoherent energy. Nothing in the model sets that. NOT SHOWN.
2. **Light** (section L): a pattern whose phases do not line up with the cut. Over long windows the cut gets only the incoherent total (`tendsto_timeAvg_coherent_of_injective`); when that is below the price, no window registers. A reading consistent with premise 15 (light keeps no count until absorbed); the identification of a physical light field with such a pattern is NOT SHOWN.
3. **Matter** (section M): M's tied/free split moves only by registration; here registration occurs only at payable labels. Read together, the split moves only at alignment events. The two models are not joined in Lean; that matter is energy that stays tied after an alignment is NOT SHOWN.

### Named hypotheses (X)

`CoherentSupply` (the cut's available energy is the coherent sum at one label, with no pooling within its resolution). `WholeBits` and `PermResonant` are conditions in theorem statements; `PermResonant` is proved for the prime clocks.

### NOT SHOWN (X)

That a physical cut reading the substrate satisfies `CoherentSupply`, and `κ`, `τ` from the oscillators; a lower bound on the alignment density; a coherent energy for the infinite family; that a bit counted here is a `FiniteCut` merge; an alignment density `n^{−3/4}` for any family; matter as energy tied after an alignment.

### Referee objections (X)

1. **A cut that averages over a long window would see only the mean** (referee). Yes: (a) proves the long-window mean is the incoherent total, and `CoherentSupply` is stated with a resolution `τ` for that reason. The threshold story needs a cut that resolves labels finer than the span over which the modes it reads dephase; that is the named hypothesis, not a theorem.
2. **The energy at the cut should be the in-phase component with the cut's own rhythm, not the modulus** (referee). The modulus is phase-free: it measures how the modes line up with each other, with no external clock. The in-phase reading `Re Z = a S_P` is bounded by the modulus (`primeModes_re`), so every bound on the modulus set holds for it.

## Y. The fold as thermodynamics defined from the inside

Lean: `RegistrationHeat/FoldThermo.lean`. Premises 21 and 22 of [ONTOLOGY.md](../ONTOLOGY.md): "you can create a kind of a fold, like a dimensional change from which you can extract information. But the thermodynamics of that is impossible to measure from the outside, but you can ontologically define it from the inside"; "thermodynamics is the study of energy and information … information is produced when [energy] gets locked into a certain configuration … a first fold is necessary to have any kind of a difference, and then a second fold produces the prime numbers."

Rungs. (a)–(b): a finite cut of the prime system, the primes of a finite set `S` with each oscillator's occupation at most `N` (`Config S N`), a density matrix on `ℂ^{Config S N}`; the limits `N → ∞` and `S →` all primes are taken only for the diagonal weights. (c): a finite whole `ℂ^ι ⊗ ℂ^M` of an inside and an outside. (d): the horizon ledger of section T. Nothing here is a statement about the type III algebra of the whole.

### (a) The first fold is a temperature, and the record's time is the other half of the same variable

The cut's state at inverse temperature `β` is `ρ_β = e^{−βH}/Z(β)`, `H = Σ_p N_p log p` (`gibbs`, `cutEnergy`), with `Z` the truncated Euler product.

| Result | Statement | Status |
| --- | --- | --- |
| `modHam_gibbs` | The state's own generator (section T's `K = −ln ρ`) is `K = βH + ln Z(β)`. | THEOREM |
| `recordFlow_gibbs`, `oscFlow_eq_exp` | The state's own flow at parameter `τ` is the oscillators' reversible flow `e^{izH} · e^{−izH}` at `z = βτ`. | THEOREM |
| `kms_gibbs` | `tr(ρ_β A α^H_{z+iβ}(B)) = tr(ρ_β α^H_z(B) A)`: correlations continue across a strip of width `β` in the oscillators' parameter. | THEOREM |
| `kms_period_iff` | For `β ≠ 0` and an energy that distinguishes configurations, the KMS identity at `iθ` holds for all observables exactly when `θ = β`. | THEOREM |
| `fold_mul_flow`, `cpartition_eq` | At `s = β + it`: `e^{−sH} = Z(β) ρ_β e^{−itH}` and `Z(β + it) = Z(β) tr(ρ_β e^{−itH})`. | THEOREM |
| `partition_cut`, `cpartition_cut`, `cweight_mode` | `Z` is the product over `p ∈ S` of `Σ_{k ≤ N} p^{−ks}`, at real and complex `s`; each term is the occupation weight `e^{−βk log p}` (`CondensationAxis.occupation`) times `(p^{−it})^k` (`PrimeOrbitStates.rotation`). | THEOREM |
| `cutEnergy_eq_log_level`, `phase_cut` | A configuration's energy is `log n` for its level `n = Π p^{N_p}`; `e^{−itH}` turns it by `n^{−it}`. | THEOREM |
| `prob_cut` | The cut's state is a product over primes, at every `β`. | THEOREM |
| `truncMode_tendsto`, `partition_cut_tendsto` | For `β > 0`, as `N → ∞` the cut's `Z` tends to `Π_{p ∈ S} (1 − p^{−β})⁻¹`. | THEOREM |
| `groundWeight_bounded_iff` | For `β > 0`, the weight of the empty configuration in the untruncated cut stays above a positive constant for every finite `S` exactly when `β > 1` (the constant is `1/ζ(β)`); for `0 < β ≤ 1` reading more primes drives it to `0`. | THEOREM |
| `fold_is_temperature` | Capstone: on a prime cut with `β ≠ 0`, the record's own flow is the oscillators' flow at rate `β`; the KMS period in the oscillators' parameter is exactly `β`; and the cuts' weights stay bounded below exactly where the whole splits into independent prime oscillators (`CondensationAxis.splits_iff`). | THEOREM |

So the fold premise 2 statement ("ζ is the partition function, the real coordinate the measurement axis, the imaginary coordinate the reversible direction") and section T ("the record's time is the flow its own state defines") are one statement on a cut: the state at `β` defines a flow, that flow is the oscillators' reversible flow, and its imaginary period is `β`. `s = β + it` is one variable whose real part is the fold and whose imaginary part is the record's own flow parameter. On a finite cut the product over primes holds at every `β` (`prob_cut`); the second fold is the statement about the limit of cuts, and that holds exactly for `β > 1`. Formalisations of known results: finite Tomita–Takesaki/KMS for the Gibbs state of Julia's primon gas (Julia 1990; Spector 1990); its modular flow is the Connes–Rovelli thermal time (1994).

### (b) Information is energy locked into a configuration

The library supports entropies and relative entropies of states, so information is the entropy deficit from the **unfolded** state `ρ₀` (`β = 0`, every configuration equally weighted): `I(σ) = S(ρ₀) − S(σ)` (`info`). The locked energy is the energy held below the unfolded state, `L(σ) = ⟨H⟩₀ − ⟨H⟩_σ` (`locked`). The registered-bits ledger of sections A–T is not used here; `info` is a state function.

| Result | Statement | Status |
| --- | --- | --- |
| `first_law_gibbs` | For every state `σ`: `S(σ) − S(ρ_β) = β(⟨H⟩_σ − ⟨H⟩_β) − D(σ ‖ ρ_β)` (section T's first law with `modEnergy_gibbs`). | THEOREM |
| `info_eq_relEnt` | `I(σ) = D(σ ‖ ρ₀)`. | THEOREM |
| `info_eq_locked`, `info_bits` | `I(ρ_β) = β L(ρ_β) − D(ρ₀ ‖ ρ_β)`; in bits, `I/ln 2 = β L/ln 2 − D(ρ₀ ‖ ρ_β)/ln 2`. | THEOREM |
| `info_le_locked` | `I(ρ_β) ≤ β L(ρ_β)`. | THEOREM |
| `gibbs_eq_unfolded_iff`, `info_eq_zero_iff` | `I(ρ_β) = 0` exactly when `β = 0` or the energy does not distinguish configurations: without a fold there is no difference. | THEOREM |
| `hasDerivAt_meanE`, `hasDerivAt_entropy`, `varE_nonneg` | `d⟨H⟩/dβ = −Var(H) ≤ 0` and `dS/dβ = β d⟨H⟩/dβ` (the thermodynamic identity `dS = β dE`). | THEOREM |
| `hasDerivAt_info_locked` | `dL/dβ = Var(H)` and `dI/dβ = β dL/dβ`: along the cut's states, each unit of energy locked produces `β` nats of information. | THEOREM |

What is identity and what is content. `first_law_gibbs`, `info_eq_relEnt` and `dS = β dE` are identities of the exponential family (`ρ_β = e^{−K}` and the definitions). The content is the sign, `I ≤ βL` with equality only at the unfolded state (Klein's inequality), and `info_eq_zero_iff`. "Thermodynamics is the study of energy and information" is, on a cut, the first law of the record's own flow: information is `β` times the locked energy, less a relative entropy that is second order near the unfolded state.

### (c) Outside-blind, inside-defined

An inside `ℂ^ι` and an outside `ℂ^M` in any joint state, product or entangled (`EntangledMemory.EntangledHistory`: unitaries and registrations act inside).

| Result | Statement | Status |
| --- | --- | --- |
| `trSys_kraus` | No Kraus family acting inside changes the outside's state. Unitaries, pinchings in any basis, and registrations that pay into a bath held inside (`ι = system × bath`) are cases. COMPARISON: the no-signalling theorem. | THEOREM |
| `outside_blind` | Along every inside history, every function of the outside's state is constant. | THEOREM |
| `two_wholes` | For any outside state `τ`, two wholes whose outside states are `τ` at every step. In one, the inside (a qubit in `\|+⟩` and a bath qubit) registers the qubit by copying it into its own bath: the qubit gains `ln 2` (one bit) and the bath's entropy gains `ln 2`. In the other the inside never changes. READING: for a bath at temperature `T`, Clausius' `δQ = T dS` makes the bath's gain the heat `k_B T ln 2`. | THEOREM (machine-checked witness) |
| `no_outside_count` | No function of the outside's state changes by the bath entropy the inside paid. | THEOREM |
| `inside_cost` | The entropy an inside step produces is `D(ρ' ‖ Pρ')` for the inside's own state `ρ'`, computed from the inside's history alone. With `ModularFlow.kms_iff` (the inside's temperature is fixed by its own state) and the first law (section T), the inside's count, heat, temperature and entropy production are all functions of its own state. | THEOREM |
| `mutualInfo_step` | `I_{k+1} − I_k = D(ρ'_in ‖ P ρ'_in) − D(ω'_k ‖ (P ⊗ 1) ω'_k)` exactly: the inside's entropy production less the whole's. | THEOREM |
| `bell_fold_only_in_correlation` | For the Bell pair pinched inside, neither marginal changes and `I(in : out)` falls by exactly `ln 2`. | THEOREM |

Premise 21 has a precise form. A fold's thermodynamics is impossible to measure from the outside: the outside's state, and so every record the outside holds, is the same whether the inside paid for a bit or did nothing. It is defined from the inside: the inside's entropy production, its temperature and its heat are functions of its own state. What the outside can see is correlation: a fold inside changes `I(in : out)` by an exact difference of two relative entropies, and in the Bell case that is the only trace of it. "A dimensional change from which you can extract information": the information extractable outside about an inside fold is carried by `I(in : out)`; extracting it is a registration on the outside, whose own cost is `inside_cost` applied with the roles exchanged.

### (d) The horizon: where an inside quantity is counted outside

| Result | Statement | Status |
| --- | --- | --- |
| `lost_eq_inside_first_law` | Under `ModularLedger` (section T), the outside's lost count for a crossing, in nats, is the horizon record's own modular energy gained less `D(σ_i ‖ ρ)`: `ln 2 · lost_i = (⟨K_ρ⟩_{σ_i} − ⟨K_ρ⟩_ρ) − D(σ_i ‖ ρ)`. | THEOREM (under the NAMED HYPOTHESIS `ModularLedger.ticks_are_entropy`) |

The reconciliation with (c). The horizon law prices what crosses by the outside's lost registrations; (c) says the outside sees nothing of a fold made inside. The two are compatible because a crossing is not an inside operation: an emitter moves from the outside's algebra to the inside's. `outside_blind` and `no_outside_count` show where the identification cannot hold: no function of the outside's state counts a fold made inside, so whenever the outside's count equals the inside's bits, those bits are ones brought across the cut. Whether the identification does hold for crossings is the named hypothesis `ticks_are_entropy`, not derived. With it, section T's `flux_eq_lostHeat_add` reads: `δQ` is the outside's lost heat plus `T_U Σ D(σ_i ‖ ρ)`, and (READING) the `D` term is the part of the record's own first law that only the inside defines. Under the ledger the outside's count equals the inside's bits exactly (that is the hypothesis) and falls short of the inside's modular-energy count by `D/ln 2`, which is second order in the change of state (`deficit_le_line`).

### Named hypotheses (Y)

None new. (d) uses `ModularLedger` (`ticks_are_entropy`, `charge_is_boost`) from section T.

### NOT SHOWN (Y)

* `I_{k+1} ≤ I_k`: that an inside registration never creates correlation with the outside. COMPARISON: monotonicity of relative entropy under the partial trace (Lindblad–Uhlmann); the Bell witness shows a strict fall. The same item as A8's (iii).
* That the information the outside can extract about the inside is bounded by `I(in : out)`. COMPARISON: the Holevo bound.
* A derivation of `ticks_are_entropy`. The missing object: a channel that moves a subsystem from the outside into the inside together with the horizon record's state, so that the outside's loss and the inside's gain can be compared on one whole. `no_outside_count` constrains it: it must count only what crosses.
* The infinite prime system: that its KMS states at `β > 1` are the limits of the cuts' states, and that the state is unique for `β ≤ 1`. COMPARISON: Bost–Connes (1995), cited, not formalised. Here only the diagonal weights are taken to the limit.
* The Born weights. `ModularFlow.trace_mul_eigenProj` writes the weights in the state's own basis as Boltzmann weights `e^{−k_i}` of the record's own generator; that is an identity, and a derivation of the trace rule is section S's question (branch `born-heat`), not used here.

### Referee objections (Y)

1. **`dS = β dE` and `I = D(σ ‖ ρ₀)` are textbook identities** (referee). Yes, and they are labelled so. The content claimed is the joining: the fold's `β` is the period of the record's own flow (`kms_period_iff`), the same `β` is the rate at which locked energy becomes information, and the cuts' limit exists exactly where the whole splits into primes.
2. **No-signalling is standard** (referee). Yes. What is new is its use as the formal content of premise 21, with a machine-checked witness in which the inside pays into its own bath, and the exact form of what the outside can see (`mutualInfo_step`).

## AA. The folds as decoherence: when a pure system enters the record

Premise 23 (author, 19 December 2026): the first and second folds are not only the cosmology of how the universe is made; they are how a pure quantum system decoheres and enters the record. The folds' fourth statement: the first fold is not durable until the second; a distinction made reversibly can be unmade, and holds only once there are independent parts to hold it. Lean: `RegistrationHeat/FoldDecoherence.lean` (§§1–6 below), `RegistrationHeat/FoldDecoherencePrime.lean` (§§7–8).

Rung: finitely many parts `J` (the system is one of them), each with finitely many values `α`; density matrices on `ℂ^(J → α)`. The part that is lost for ever is carried by section P's inflow, the one infinite whole used.

**In plain words.** A system in a superposition `Σ c_a |a⟩` that one other part copies (`|a⟩|0⟩ ↦ |a⟩|a⟩`) is decohered for anyone who holds the system alone, and nothing is registered: whoever holds both can undo the copy, and the record of what that holder holds never ticks. That is the first fold. The distinction becomes durable at one step only: when one of the parts that hold it passes beyond every finite cut (it is lost for ever, as at a horizon). From that step no finite party can undo it, the record that reads the crossing ticks for ever, and the record of what remains pays at least `k_B T H(|c|²)`, one bit `k_B T ln 2` for two equal weights. For the distinction to be in the record as well as durable, some part other than the system must be kept: so at least two parts besides the system, one lost and one kept. That is the second fold.

### (a) What a holder of some of the parts holds

The branching state `branch c = Σ_a c_a |a…a⟩`. A holder of the parts `p` holds `heldMat p c = M Mᴴ`, the partial trace over the other parts, with `M = coeff p c` the same pure state reshaped across the cut (`coeff_eq_branch`, `coeff_isPure`).

| Result | Statement | Status |
| --- | --- | --- |
| `heldMat_eq_diagonal` | If some part is not held: the held state is `Σ_a |c_a|² |a…a⟩⟨a…a|`. Every entry between different configurations is `0`. | THEOREM |
| `heldMat_weight` | Its weights are `|c_a|²`. No weight rule is assumed: they are the partial trace. | THEOREM |
| `heldMat_phase_blind` | It depends on `c` only through `|c_a|`. | THEOREM |
| `entropy_heldState` | Entropy `H(|c|²)` if some part is held and some is not; `0` if all are held (the whole is pure) or none. | THEOREM |
| `mutualInfo_plateau` | Two holders of disjoint nonempty sets of parts: `I = H(|c|²)` if some part is held by neither, `2 H(|c|²)` if together they hold every part. | THEOREM; formalisation of a KNOWN RESULT (the redundancy plateau of quantum Darwinism for the branching state: Zurek 2009; Blume-Kohout and Zurek 2006) |
| `no_restore` | With some part not held, `c` and `c` with the sign of one amplitude flipped give the same held state and different `|c⟩⟨c|`: no map at all recovers the system's state from what is held. | THEOREM |
| `canUndo_iff` | A holder can undo the branching (some map sends what it holds to `|c⟩⟨c|` for every `c`) **exactly when it holds every part**. | THEOREM |

### (b) The first fold: a distinction made reversibly

`copy s`: every part adds the system's value (a controlled shift; the CNOT for two values), a permutation of the configurations (`copy_inner`: unitary).

| Result | Statement | Status |
| --- | --- | --- |
| `copy_ready`, `ready_product` | The copy takes the system in `c` with every part at `0` (a product) to the branching state, for every `c`. | THEOREM |
| `uncopy_branch` | The inverse step, on all parts jointly, takes the branching state back, for every `c`: recoherence, with the witness. | THEOREM; formalisation of a KNOWN RESULT (the quantum eraser: Scully and Drühl 1982) |
| `firstFold_count_zero`, `firstFold_heat_zero` | The record of what a cut holding the system and every part holds has count `0` at every step of the copy and pays nothing (`desc_count_zero_of_recoverable`, P). | THEOREM |
| `finite_recoheres` | In a whole with finitely many configurations nothing is lost for ever (`finite_whole_returns`, P). | THEOREM |
| `first_fold` | System and one part: the system alone is diagonal with entropy `H(|c|²)`; the whole has entropy `0`; `I = 2 H(|c|²)`; a holder of both can undo it, neither alone can. | THEOREM |

The system's entropy rises by `H(|c|²)` at the copy and nothing is registered: all of it is correlation (`I = 2H`). It is the situation of `mutualInfo_term_needed` (§A6): a record that already holds a copy of the label absorbs it at no heat. Decohered is not registered.

### (c) The second fold: independent parts, one lost for ever

| Result | Statement | Status |
| --- | --- | --- |
| `inflow_leaves` | In P's inflow the content of the crossing layer is at layer `−t` after `t` steps; for every finite set `F` of layers there is a step after which it affects no layer of `F` again. | THEOREM |
| `lost_cannot_undo` | A party that reads finitely many layers and holds every other part (`heldAt`) can, after some step, never undo the branching. | THEOREM |
| `lost_registers` | Every finite record that reads the crossing layer and keeps its latest observation has an unending count (`horizon_unending`, P). | THEOREM |
| `second_fold` | System `s`, kept part `r`, lost part `k`: `I(s : r) = H(|c|²)`; no holder that lacks `k` can undo; after `k` enters the inflow no finite party ever can. | THEOREM |
| `record_holds_iff` | A holder of `s` that lacks a part: its other parts carry `H(|c|²)` about `s` if it holds some part other than `s`, `0` if it holds only `s`. | THEOREM |

**Relation to `registers_iff_cannot_undo` (P), exactly.** Both say a holder registers when it cannot undo a step from what it holds. P's statement is about the configurations: a cut's description record ticks exactly when the step is one-way for it. `canUndo_iff` is about the state: a holder can recover the superposition exactly when it holds every part. They agree at both folds. First fold: the cut that holds system and part can undo in both senses (count `0`; `canUndo_iff`). Second fold: the record that reads the crossing ticks for ever (`lost_registers`), and no finite holder can recover the superposition (`lost_cannot_undo`). They differ for the system alone at the first fold: the copy does not change the system's value, so its description is recoverable and its record never ticks, while its quantum state has decohered. That difference is the correlation term, and it is not a registration.

### (d) The bit is paid at the loss

| Result | Statement | Status |
| --- | --- | --- |
| `heldMat_eq_pinch` | After a part is lost, the held state is the pinching (onto the value of any one held part) of the held parts' own pure branching state `pureOn` (`entropy_pureOn`: `0`). Losing a part is that registration. | THEOREM |
| `lossHistory_entropy` | The loss step (`QuantumHistory.repeated`) produces exactly `H(|c|²)`. | THEOREM |
| `loss_heat` | A record of the held parts that registers the loss step (`QuantumCutRecord`, A6's NAMED HYPOTHESIS, full memory) exports at least `k_B T H(|c|²)` over it; `k_B T ln 2` per bit; exactly one bit for two equal weights. | THEOREM under `QuantumCutRecord` |
| `loss_entropy_eq_modEnergy` | That entropy is `⟨K⟩` of the pre-loss state under the post-loss record's own generator `K = −ln ρ`, and the post-loss state's own `⟨K⟩`. Exact: a pinching has no first-law shortfall (`pinch_modEnergy_eq`, T). | THEOREM |

So the first durable bit is paid at the step a part is lost, by the record of the parts that remain, and not at the copy. Premise 22 in this case: the information is energy locked into the configuration, measured by the record's own generator; at the fold's temperature `T`, `k_B T H(|c|²) = ⟨k_B T K⟩`. Which temperature: the record's own KMS period (`ModularFlow.kms_iff`, T); the branch `fold-thermo` (first fold = temperature, β the KMS period of the cut's own flow) builds that side and is not duplicated here.

### (e) The prime system's folds, and the finite case

| Result | Statement | Status |
| --- | --- | --- |
| `prime_parts_iff` | The whole splits into prime oscillators, and a normalised Gibbs state exists, each exactly when `β > 1`. | THEOREM (`splits_iff`, `gibbs_exists_iff`) |
| `cold_modes_independent` | Under it the exponents of distinct primes are independent. | THEOREM |
| `finite_cut_surrogate` | For every `β > 0` every finite cut of primes splits; the cuts' partition functions are bounded (by `ζ(β)`) exactly when `β > 1`. No finite cut sees `β = 1`. | THEOREM |
| `tunnel_unitary`, `tunnel_add`, `tunnel_left`, `tunnel_half_pi`, `tunnel_pi` | Two levels, `cos θ · 1 + i sin θ · σₓ` (the closed form of `exp(iθσₓ)`): a state on one side is on the other at `θ = π/2` and back at `θ = π`. `θ` labels the reversible change; it is not a time. | THEOREM |
| `stationary_symmetric` | Every eigenvector of `σₓ` has equal weight on both sides. | THEOREM; formalisation of a KNOWN RESULT in its smallest case (a finite system does not keep a broken symmetry) |

**Theorem, parallel, or not shown.**
* Theorem, in both: a distinction held for ever needs infinitely many degrees of freedom. Decoherence: `finite_recoheres`, `canUndo_iff`, `lost_cannot_undo`. Primes: `finite_cut_surrogate`.
* Theorem: at `β > 1` the prime modes are independent in law; at `β ≤ 1` there is no normalised state on the levels.
* NOT SHOWN: that the prime modes at `β > 1` are tensor factors starting in definite states that can hold a copy as the parts in (c) do. In law they are Gibbs-distributed, and a copy into a part that starts mixed holds less than `H` (hazy environments: Zwolak, Quan and Zurek 2009). The quantum statement needs the Bost–Connes KMS states as states of the prime modes.
* NOT SHOWN: the many-part tunnelling statement (the splitting falls to zero as the number of parts grows; Anderson 1952; Landsman 2013).
* NOT SHOWN: a theorem that maps the cosmological folds onto the decoherence folds. Premise 23 states that they are one process; here they share the theorems above.

### (f) Mismatches, and what each piece needs

1. **"Independent parts" is not what makes a distinction durable; loss is.** The folds' fourth statement says the distinction holds once there are independent parts. In the branching state with any number of parts, a holder of every part can still undo it (`canUndo_iff`). Durability needs that no finite holder holds every part, which `lost_cannot_undo` gets from a part carried into an unbounded whole. With one part, lost for ever, the system's decoherence is durable too, but nothing outside the system holds the distinction (`record_holds_iff`). For the two accounts to agree, "independent parts" must mean at least two holders besides the system, separated so that one is beyond every finite cut. That reading makes the statement a theorem (`second_fold`, `record_holds_iff`).
2. **Independence in the prime system and in the branching state are different things.** At `β > 1` the prime modes are independent in law (a product). The parts that hold a copy are perfectly correlated after the copy; what is a product is their start (`ready_product`). For the prime cold side to be the second fold of decoherence, the prime modes must be the parts' start: definite enough to hold a copy. NOT SHOWN (above).
3. **Decohered is not registered.** The standard account calls the system decohered at the copy. Here the copy costs nothing and is undone by any holder of both; the first registration is the loss. Both accounts agree on the state; they differ on when the bit is paid, and the folds' account says when.

### Inputs (AA)

P's inflow as the model of a part lost for ever; A6's `QuantumCutRecord` for the heat. The copy is one choice of reversible step that makes the branching state; (a) holds for the branching state however it is made. Section AA adds no named hypothesis.

### NOT SHOWN (AA)

Partial branching (a part holding an imperfect copy, `I < H`); environments that start mixed; the spectrum-broadcast structure for general interactions (Brandão, Piani and Horodecki 2015) beyond the branching state; that a particular environment (scattered photons, the prime modes) realises the parts and the inflow; the infinite-dimensional case of (d) (T's NOT SHOWN applies).

## Z. Gravity without registration: the entropy of a cut of the exchange

Lean: `RegistrationHeat/CutEntropy.lean` (the exchange whole, the entropy of a cut, blindness, a history with no registration, a crossing, a one-way cut), `RegistrationHeat/CutEquilibrium.lean` (the first law for matter and light, stationarity, the join to `EntanglementEquilibrium.BallVariation`, Einstein's equation). Standard physics appears as labelled COMPARISON or as a labelled formalisation of a known result.

**Verdict, plain words first.** Gravity does not need any horizon to register anything. Sections D″ to R took Jacobson's 1995 route: heat `δQ = T dS` at local horizons, with `dS` read as registrations made at the horizon, and that reading produced the open items of N, P and R (which crossings are registered, light that is never absorbed, `NoInterior`, `CrossedAreLost`, exact against first-order saturation). The library already held Jacobson's 2016 route (`EntanglementEquilibrium`), in which the entropy is the outside's entropy of its reduced state: a fact about a cut of a reversible whole, with nothing registered. This section builds that entropy from the exchange of premise 18 and joins it to the 2016 route. Proved: a region's entropy is the sum of the entanglement of the exchange links its boundary cuts, an area law with `η = E/a` and nothing registered, no count, no heat (§(a)); matter and light change it to first order by their modular energy whether or not anything ever absorbs them (§(b)); with three named hypotheses about the ball (the area deficit, the ball's modular energy, equilibrium) Einstein's equation follows, and with the deficit stated to within one link it follows exactly, the link granularity entering only the cosmological term (§(c)). Removed: `NoInterior`, `EntryPerBit`, `CrossedAreLost`, `EnergyIsTickCost`/`flux_is_lost_heat` and its exact-saturation problem, and the conflict over unabsorbed light. Kept: that link counts are the areas of a metric (now as the area deficit), `ModularIsBoost` and its `2π`. New and decisive: `Equilibrium`. It is **not** derived from "every state is thermal against its own flow": that gives the first law, which turns stationarity into the statement that the variation leaves the ball's total modular energy unchanged, and that statement is the hypothesis (§(c)(2)).

Rung: finite cuts. The exchange has finitely many links, each end with a finite state space; states are density matrices on finite index types. The ontology's modes are infinite-dimensional; what the infinite case needs is listed under NOT SHOWN.

### (a) The entropy of a cut of the exchange, with no registration

The model (`ExchangeGraph`, `wholeAmp`). Links `L`, each with two ends; each end sits at a site, a carrier of modes with no position and no size, and carries a finite state space `S`. The whole is one pure state in which each link is a pair with coefficient matrix `ψ_l` (rows: one end, columns: the other): `Ψ(x) = ∏_l ψ_l(x_l,false, x_l,true)`. A region `A` (a set of sites) holds the link ends at its sites. `cutCoeff G ψ A` is the whole's coefficient matrix across `A | Aᶜ`; `cutCoeff_eq_whole`: its entry is `Ψ` at the joined basis state, and `joinEquiv` is the bijection. The region's state `ρ_A = reducedLeft (cutCoeff …)` is the partial trace of the whole's pure state over `Aᶜ` (`EntanglementSharedStructure.reducedLeft_eq_partialTraceRight`). `wholeAmp` does not take the graph as an argument: moving where ends sit moves no amplitude.

| Result | Statement | Status |
| --- | --- | --- |
| `piKron`, `piKron_mul`, `piKron_conjTranspose`, `trace_piKron`, `piKronDensity` | The tensor product of finitely many matrices, indexed by `∀ l, α l`. | THEOREM |
| `entropy_piKron` | The von Neumann entropy of a tensor product of finitely many density matrices is the sum of their entropies. | THEOREM (formalisation of the standard fact) |
| `cutCoeff_mul_conjTranspose` | `ρ_A` is the tensor product over links of each link's reduced state on the ends `A` holds. | THEOREM |
| `linkCut_entropy` | A link contributes its entanglement entropy `E(ψ_l) = S(ψ_l ψ_lᴴ)` if `∂A` cuts it, and `0` if `A` holds both ends or neither. | THEOREM |
| `cut_entropy` | **`S(ρ_A) = Σ_{l cut by ∂A} E(ψ_l)`**, for every pure link state. | THEOREM |
| `cut_entropy_uniform` | If every link has `E(ψ_l) = E`: `S(ρ_A) = E · (links cut)`. | THEOREM |
| `linkEntropy_maxEnt`, `cut_entropy_maxEnt` | Maximally entangled links (`maxEntLink`): `E = ln |S|`, and `S(ρ_A) = (links cut) · ln |S|`. | THEOREM |
| `area_law` | With area `:= a · (links cut)` (section R's definition, `a > 0` the area per link): **`S(ρ_A) = η · area(∂A)`, `η = E / a`**. | THEOREM |
| `cutLinks_compl`, `cut_entropy_compl` | The region and its complement cut the same links and hold the same entropy. | THEOREM |
| `entropy_blind`, `cut_entropy_blind` | Any reversible change inside `A` (a unitary on `A`'s ends) together with any inside `Aᶜ` leaves `S(ρ_A)` unchanged. | THEOREM |
| `localHistory`, `history_no_registration`, `history_cut_entropy` | Run the whole as a `QuantumHistory` with steps `U_k ⊗ W_k` local to either side and one block (nothing registered): the count is `0` at every step, no heat is exported over any stretch (`quantumHeat`), the whole stays pure (entropy `0`, `entropy_pureDensity`), and `S(ρ_A) = Σ_cut E` at every step. | THEOREM |
| `crossing_entropy` | One end of a link that `A` held neither end of moves to a site of `A` (a pattern half of whose pair crosses into the region). The whole's state is untouched; **`S(ρ_A)` rises by exactly `E(ψ_l)`**. | THEOREM |

So the area law is a theorem of the exchange state, not an assumed law and not `NoInterior`. **What is assumed instead:** the state of the exchange, each link a pure entangled pair, and for a single `η` that every link carries the same entanglement `E`. The general case is `cut_entropy`: `η` is then a weighted count. COMPARISON: this is the entanglement area law of lattice systems whose ground states are products of short-range pairs (valence-bond and tensor-network states); Bombelli–Koul–Lee–Sorkin (1986) and Srednicki (1993) for fields. Here it carries no ultraviolet cutoff: the links are the exchange.

The entropy is the outside's ignorance of a pure whole. It is produced by nothing (`history_no_registration`: the count is zero throughout and the whole's entropy is `0`), and a crossing raises it with nothing registered (`crossing_entropy`). This is premise 18 read as stated: space is exchange that leaves no record, and the entropy a cut holds is the exchange it cuts.

### (b) Matter and light: the first law, registered or not

| Result | Statement | Status |
| --- | --- | --- |
| `modEnergy_line` | Along `ρ + ε δ` the modular energy measured by `ρ` is `⟨K⟩_ρ + ε Re tr(δ K_ρ)`. | THEOREM |
| `entropy_hasDerivAt` | For faithful `ρ` and any family equal to `ρ + ε δ` near `0`: `d S(ρ_ε)/dε |₀ = Re tr(δ K_ρ)`, `K_ρ = −ln ρ`. From section T's `first_law` and `relEnt_div_tendsto`. | THEOREM (formalisation of the first law of entanglement, Blanco–Casini–Hung–Myers 2013) |
| `trace_eq_zero_of_line` | Such a `δ` is traceless. | THEOREM |
| `matter_hasDerivAt` | Under `ModularIsBoost ρ` (NAMED HYPOTHESIS, section T): `d S/dε |₀ = (2π/ħ) Re tr(δ B)`, `2π/ħ` times the change of the boost charge. | THEOREM |

Neither statement has a hypothesis about a record, a registration or an absorber. **Consequence for section N.** Light is what is not measured (premise 15; section L, `record_blind_iff`: no record's history depends on it). A pattern crossing into a region changes the region's state, and to first order its entropy changes by the pattern's modular energy, under `ModularIsBoost` its boost energy, whether or not anything ever absorbs it. In the exchange model the same is exact for the entanglement it carries (`crossing_entropy`). In this route light gravitates in full, and the conflict found on branch `unabsorbed-light` (`docs/UNABSORBED_LIGHT.md`: if free-streaming neutrinos did not gravitate, `Y_p` would be off by 15σ and `N_eff` by 19σ) does not arise.

**Which theorems of N remain true.** All of them; they are about a ledger of registrations. `unabsorbed_bits_zero` and `unabsorbed_flux_fails` (a ledger that charges each crossing its own registrations charges light nothing, and `flux_is_lost_heat` then fails for radiation), `unabsorbed_no_focus`, `absorbed_bits_rate`, `flux_iff_absorbed`, `area_law_iff_fraction`, `bits_le_budget`, `bits_le_boostCharge`, `energyIsTickCost_iff_bits` and the delay-line theorems stand as stated. **What is retired** is the reading "light that is never absorbed does not gravitate" (N(c), CONSEQUENCE). It followed from taking the horizon's `dS` to be registrations: with registrations as the entropy, only what is registered is charged. In the route of this section the entropy is a cut's entanglement, which an unread pattern changes.

### (c) The join to `EntanglementEquilibrium`

`ExchangeBall` carries the geometry at the centre (`G_ab`, `T_ab`, `ħ`, `ℓ`, `λ`, `X`, as in `BallVariation`); a link sector (an exchange and region for the maximally symmetric reference, and one for the varied geometry in each rest frame `u`; one pure link state with every link of entanglement `E > 0`; the area per link `a > 0`); and a matter sector (a faithful state with `ModularIsBoost` at the same `ħ`, and a perturbation `ρ + ε δ_u` in each rest frame). `deltaS_area` is defined as the difference of the two regions' entropies, `deltaA` as `a ·` the link gain, `deltaS_matter` as the derivative at `ε = 0`, `deltaK` as `Re tr(δ_u B)`.

**(1) Each field of `BallVariation`.**

| Field | In the exchange route | Status |
| --- | --- | --- |
| `area_entropy` (`δS_area = η δA`) | `deltaS_area_links`: `δS_area = E · (link gain)`; `deltaS_area_eq`: `= (E/a) · δA`. | THEOREM (from `cut_entropy_uniform`) |
| `matter_entropy` (`δS_matter = (2π/ħ) δ⟨K⟩`) | `deltaS_matter_eq`, from `matter_hasDerivAt`. First order, which is the order of Jacobson's argument. | THEOREM under `ModularIsBoost` |
| `modular_hamiltonian` (`δ⟨K⟩ = coef · (T_ab u^a u^b + X)`) | `BallModularEnergy`. | NAMED HYPOTHESIS (known physics: Casini–Huerta–Myers 2011, the modular Hamiltonian of a ball in a conformal vacuum is the conformal-Killing energy; Jacobson 2016 eq. (21)). **Section AX:** a THEOREM for conformal matter (`ConformalCharge`) with a density of constant gradient and `X = 0` (`BallModular.ballModularEnergy_of_affine`); the coefficient is the ball's volume weighted by its own flow (`integral_ballWeight_eq_coef`) |
| `area_deficit` | `ExactLinkDeficit`: the link-count area obeys eq. (22) exactly in every rest frame; or `LinkDeficit τ`: to within `τ`. | NAMED HYPOTHESIS (geometry: an input, as `LinkMetric` is in section R) |
| stationarity | `Equilibrium`: `δS_area + δS_matter = 0` in every rest frame. | NAMED HYPOTHESIS, see (2) |

`toBallVariation` builds the `BallVariation`; `einstein_without_registration` gives `G_ab + (λ + 8πG X) g_ab = 8πG T_ab` through `entanglement_equilibrium_einstein`, with `newtonG_eq`: **`G = a/(4ħE)`**, the area per link over `4ħ` times the entanglement per link. For maximally entangled qubit links, `E = ln 2` and `a = 4 ln 2 · ħG`: section R's `area_per_link_iff` (four `ln 2` Planck areas per link) from the other route.

**(2) Stationarity: derived or not? (the decisive point).**

| Result | Statement | Status |
| --- | --- | --- |
| `max_entropy_at_fixed_modEnergy` | A faithful state has the greatest entropy among all states whose modular energy, measured by its own generator, is no greater, and it is the only one with that entropy. | THEOREM |
| `stationary_iff` | Along `ρ + ε δ` the entropy is stationary exactly when `Re tr(δ K_ρ) = 0`: when the variation does not change the modular energy at first order. | THEOREM |

Every state is thermal against its own flow (section T: KMS at `β = 1`), and the two theorems are what that gives: every state is the entropy maximum at its own modular energy, and its first-order entropy change is its first-order modular-energy change. Applied to the ball's whole state, link sector and matter sector together, Jacobson's stationarity `δS_area + δS_matter = 0` is therefore **equivalent** to `δ⟨K_ball⟩ = 0` to first order: the variation leaves the ball's total modular energy unchanged; what the matter's modular energy gains, the link sector's loses. That is not supplied by the first law or by KMS: `stationary_iff` shows the entropy moves at first order along every variation that changes the modular energy. **So stationarity is an independent hypothesis**, `Equilibrium`, and in the ontology's terms it reads: *a fixed-volume change of the ball is a rearrangement of the exchange that conserves the cut's own modular energy*. What would derive it: (i) that the ball's state is a product of its link and matter sectors, so that entropies and modular energies add; (ii) `ModularIsBoost` for the whole ball; (iii) that the fixed-volume variation conserves the ball's total boost energy (premise 4's energy conservation applied to the cut's generator). NOT SHOWN. Premise 13 ("nothing is paid that does not have to be") gives nothing further here: maximal entropy at fixed modular energy holds for every state (`max_entropy_at_fixed_modEnergy`).

**(3) What exact link counting costs** (mismatch between the two pieces, stated exactly).

| Result | Statement | Status |
| --- | --- | --- |
| `quad_coef_zero`, `boostProbe`, `tiltProbe`, `isRestFrame_two`, `isRestFrame_three` | Rest frames `a_k e₀ + b_k n`, `a_k = (k²+1)/2k`, `b_k = (k²−1)/2k`, through `e₀` at `k = 1`, whose boost grows with `k`. | THEOREM |
| `symm_eq_smul_of_restFrame_bounded` | A symmetric form bounded on the rest frames is a multiple of the Minkowski metric. | THEOREM |
| `lattice_const`, `symm_eq_smul_of_restFrame_lattice` | A symmetric form whose value on every rest frame lies in a lattice `c ℤ` is a multiple of the metric (intermediate values along each family). | THEOREM |
| `exact_link_deficit_forces_metric` | Under `ExactLinkDeficit`, `G_ab + λ g_ab ∝ g_ab`: the link gain is an integer and the deficit formula is continuous in the frame. | THEOREM |
| `exact_link_deficit_stress` | With `BallModularEnergy` and `Equilibrium` as well, `T_ab ∝ g_ab`: exact link counting in every rest frame leaves room only for vacuum energy. | THEOREM |
| `einstein_within_links` | Under `LinkDeficit τ` (one link: `τ = a`), `BallModularEnergy` and `Equilibrium`: **`G_ab + Λ g_ab = 8πG T_ab` exactly**, with `|Λ − (λ + 8πG X)| ≤ τ/coef`, `coef = Ω_{d−2} ℓ^d/(d² − 1)`. | THEOREM |

The link sector's entropy is exact and discrete (`deltaS_area_links`); Jacobson's deficit is continuous and, for a small ball, smaller than one link. For the two to be compatible the deficit must hold to within the area of a link, as section R's `LinkMetric` does, and then the field equation is exact: the residual in every rest frame is bounded, and a symmetric form bounded on all rest frames can only be the metric. **The granularity of the exchange enters only the cosmological term**, which is fixed to within `a(d² − 1)/(Ω_{d−2} ℓ^d)`. It is fixed sharply only for balls whose deficit spans many links, `Ω ℓ^d ≫ a(d² − 1)`. COMPARISON: Jacobson (2016) requires the ball to be large compared with the Planck length and small compared with the curvature radius; in his argument `λ` is not fixed by the equation either. The same mismatch appeared in section R as `exact_linkMetric_vanish`.

**(4) The theorem and the two lists.** `einstein_within_links` and `einstein_without_registration` are Einstein's equation from the exchange with no registration. Every hypothesis that remains:

| Exchange route (this section) | Registration route (`einstein_of_boundary_record`, R) | |
| --- | --- | --- |
| link state: pure pairs, uniform `E` (fields of `ExchangeBall`) | `NoInterior`, `EntryPerBit` | the area law: assumed record structure there, a theorem of the link state here |
| — | `CrossedAreLost`, `LostRegistrars.flux_is_lost_heat`, `Reversible` (section N's saturation, `EnergyIsTickCost`) | **disappear** |
| `LinkDeficit τ` (or `ExactLinkDeficit`) | `LinkMetric` with `SpacetimeHorizonField` (focusing) | **shared**: link counts are the areas of a metric, to within a link; here through the fixed-volume deficit, there through null focusing |
| `ModularIsBoost` (the `2π`) | `HorizonGeometry.unruh_temp`, or `ModularIsBoost` via section T | **shared** |
| `BallModularEnergy` (Casini–Huerta–Myers) | `FluxIsBoostEnergy` | the identification of the modular generator with an energy: **shared in kind**, a ball here, a Rindler pencil there |
| `Equilibrium` | the balance (`CellsAreRegistrars` ≡ `AreaIsCount`, split as `CrossedAreLost` + `LinkMetric`) | **new**: the content that was the balance is now `Equilibrium` |

Order. The registration route stated `flux_is_lost_heat` as an exact equality, which the modular ledger supplies only to first order (`energyIsTickCost_iff_unchanged`). In this route everything is first order from the start: `matter_hasDerivAt` is a derivative, and the link sector is exact. The exact-saturation problem does not arise.

### (d) What a horizon is in this route

A horizon is a cut beyond which the outside cannot exchange back (premise 19: the 3+1 structure breaks down there; there is no interior to hold anything). Its entropy is the links it cuts (`cut_entropy`, and the same from either side, `cut_entropy_compl`), `η` times its area (`area_law`); it registers nothing (`history_cut_entropy`). Its second law is `second_law_of_one_way`: if links cut by the boundary stay cut, because what crosses does not come back, the outside's entropy never decreases. That is the growth of the outside's ignorance, with no heat paid. COMPARISON: Hawking's area theorem; section U (branch `known-horizon`, not merged here) relates focusing to `TickCount.mono`.

**Where registration enters** (premise 18 says the exchange at a black-hole horizon causes a dimensional collapse to a measurement; the author asked to what extent it measures). The model says two exact things. (1) The outside's entropy rises with no registration: `crossing_entropy` and `history_no_registration` together. (2) A registration is needed only for the outside to **hold a record** of what crossed: section P's `forced_count_ge` and `horizon_count_ge` (every finite record that keeps its latest observation of a one-way-forever inflow has count at least `t · |Y| · log₂ |S| − log₂ |M|`) and `horizon_desc_heat` (`k_B T ln 2` per bit). The two alternatives, undecided:

* **(A) The horizon measures nothing.** Its entropy is the outside's ignorance of the links it cuts; nothing outside keeps what crossed. Premise 18's "collapse to a measurement" is then the outside's description losing the beyond for good (`LostForever`, section P): an identification of states for the outside, not an irreversible step of the whole. Cost: on premise 0, a measurement is a collapse that is counted, and under (A) nothing counts it; "measurement" at the horizon would mean a collapse of the outside's description with no count and no heat. Gain: nothing beyond this section is needed for gravity.
* **(B) The horizon registers what crosses.** Some outside record holds the crossed content. Cost: section P forces it to pay at least `|Y| log₂ |S|` bits per step and `k_B T ln 2` per bit, and the bookkeeping of R (`NoInterior`, `EntryPerBit`) returns if that record's count is to be the area. For maximally entangled links the two rates agree: the cut's entropy grows by `|Y| ln |S|` nats per step of `|Y|` crossings (`crossing_entropy`, `linkEntropy_maxEnt`), which is `|Y| log₂ |S|` bits, the forced registration rate of P. (This equality is the arithmetic of two proved formulas, not a theorem linking them.) For links with `E < ln |S|` the forced registrations exceed the entropy the cut gains. Gain: premise 18's "measurement" is a registration in premise 0's sense.

Gravity, Einstein's equation and the area law hold under both; what is chosen is whether the horizon keeps a record.

**What the premises say (lead's reading, corrected 19 December 2026).** Neither (A) nor (B) as written. Premise 24: "Gravity does not influence anything hard enough to force a registration, except at an event horizon." So a registration is forced at a horizon, as premise 18 says ("a dimensional collapse to a measurement"), and section P's `forced_count_ge` is that statement for a one-way exchange: away from a horizon the cut can undo the exchange and no record is left (`registers_iff_cannot_undo`, `twoWay_buffer_count_zero`). Premise 6: "the inside count runs on while the outside count stops." So the record of what crosses is not the outside's. What the outside has is the loss: the registrations it can no longer make (section AC's capacity) and the entropy of the links the cut severs (this section). The three are linked on one history in section AG: forced count `=` the cut's entropy gain `+` the information the crossings carried `=` the lost capacity at the unfolded reference, so they are one number exactly when every crossed link is maximally entangled. An earlier version of this note said the horizon keeps no record; that overstated premise 6.

### Named hypotheses (Z)

`ModularIsBoost` (section T, a field of `ExchangeBall`); `ExactLinkDeficit` or `LinkDeficit τ`; `BallModularEnergy`; `Equilibrium`. Section AX replaces `BallModularEnergy` by the smaller `ConformalCharge` for conformal matter with a density of constant gradient and `X = 0` (`einstein_without_registration_conformal`, `einstein_within_links_conformal`). Section AJ discharges `ModularIsBoost` when the matter sector is a family of wedge modes (`RindlerModes.ModeBall`). The link state (pure pairs, uniform `E`) is the model's input, given as fields of `ExchangeBall`, not a hypothesis about nature beyond the choice of the exchange state.

### NOT SHOWN (Z)

* `Equilibrium` from the premises: the product of link and matter sectors, `ModularIsBoost` for the whole ball, and conservation of its boost energy under a fixed-volume variation (§(c)(2)). Section AD derives it for reversible changes inside the ball and proves that those carry no matter.
* That the fixed-volume variation of a ball is a change of the exchange graph or of its region (the model allows both; which one a geometric variation is, is not derived).
* The link state from the prime oscillators; uniformity of `E` across links.
* That link counts are the areas of a smooth Lorentzian metric (`LinkDeficit`; section R's `LinkAreasQuadratic` at a point; the Lorentzian form and smoothness).
* `BallModularEnergy` for the exchange model (it is known physics for a conformal vacuum, not proved here; section AX proves it from `ConformalCharge` for densities of constant gradient with `X = 0`, so what is left is the field step and non-conformal `X`); `ModularIsBoost` and the `2π` from the substrate.
* The infinite-dimensional case: links with infinite-dimensional ends, Araki relative entropy, type III algebras in which `S(ρ_A)` itself is infinite and only differences are finite.
* A link state that is not pure, or a whole that is not a product of link pairs (multipartite entanglement across the cut): `cut_entropy` covers pure pair states only.
* The choice between (A) and (B) in (d).

### Referee objections (Z)

1. **The area law is put in through the link state** (referee). Partly: a product of pairs is chosen, and `cut_entropy` is what it gives. What is not chosen: no registration, no record, no `NoInterior`; the entropy is the partial trace's, and blindness, the zero count and the crossing law are proved. A whole with multipartite entanglement across the cut is NOT SHOWN.
2. **Stationarity is Jacobson's hypothesis renamed** (referee). Yes, and (c)(2) proves why it cannot be dropped: given the first law it is equivalent to fixed total modular energy, which the first law does not supply.
3. **The exact deficit gives only vacuum energy, so the exact theorem is empty** (referee). It is not empty, but it is restricted: `exact_link_deficit_stress` proves the restriction. The theorem to use is `einstein_within_links`, exact in the field equation with the granularity in `Λ`.
4. **Light gravitating in full is just the first law, an identity** (referee). The first law is an identity for every change of state. The content is that an unread pattern crossing into a region changes the region's state at all, and `crossing_entropy` proves that it does in the exchange model, by exactly the entanglement it carries.

## AB. The lapse is the clock rate

Lean: `RegistrationHeat/LapseRate.lean` (the rate field from counts, the assembly, tilted cross-sections, the cone, the shift), `Geometry/StaticEinstein.lean` (the static Einstein equations on the flat-`h` rung, Clausius read through the assembly, D¹⁷'s test with a lapse). Known physics is formalised and labelled; standard results not formalised appear as COMPARISON.

Premise 1: "Time emerges from registration. Clock rates depend on mass and energy." Premise 6: "Every registering system keeps its own count of registrations … Comparing any pair gives an inside count … and an outside count." Premise 18: "The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record." So the two parts of a static `3 + 1` metric come from different places. The spatial metric `h` is the exchange: section W fixes it from link counts in one slice. The lapse `N` is registration: the ratio of the count of a record at rest at a place to the count of a reference record. W's "no lapse from the links" (`static_links_no_lapse`) is what premise 18 says: exchange leaves no record, so it keeps no count and sets no clock rate.

**Verdict.** The two pieces assemble. Link counts with W's isotropic or linear-image property and record counts in fixed ratio give `−N² dt² + h`: Lorentzian, its slice areas are the link counts, its static clocks tick in the ratio `N(x)/N(y)` as a theorem about the counts (gravitational redshift is a count ratio), and it is the only static zero-shift metric with those slice areas and clock ratios up to a constant rescaling of the label `t`, which is the choice of reference record. W's tilt law `1 − s²N²` becomes the count a tilted cross-section must read. On the rung the library's geometry reaches (flat `h`, any `N`, any dimension), D¹⁴'s Clausius ⇔ Einstein on the static metric is exactly an equation for the count ratio: `(n − 1) ΔN = N (α((n − 2) ρ + tr S) − 2Λ)`, which for `n = 3`, `Λ = 0` is `ΔN = 4πG N (ρ + tr S)`, with Poisson's `ΔΦ = 4πG ρ` as its first-order content. Two things are located exactly. (1) Flat `h` carries no energy density: Einstein's equation then forces `ρ = −Λ/α`. Energy density must curve the link geometry; that equation (the Hamiltonian constraint `R[h] = 2αρ + 2Λ`) is not formalised because the library does not compute the Ricci tensor of a curved static metric. (2) D¹⁷'s pointwise obstruction `no_matter` does not hold once the lapse is a field: the test becomes an isotropic-Hessian condition on `N` and is passed with positive matter. The identification of the capstone's `T` with premise 1's "mass and energy" is a READING.

### (a) The rate field from counts

A record at rest at the place `x` keeps its own count `A x` (a `TickCount`, premise 6). `StaticRates A R N` (NAMED HYPOTHESIS): over every stretch of the whole's change, `A x` advances `N x > 0` times as fast as a reference count `R`. It is the existing clock comparison of `RegistrationCore`, not a new notion of time.

| Result | Statement | Status |
| --- | --- | --- |
| `staticRates_iff_shares` | `StaticRates A R N` ⇔ at every place `R.Shares (A x) (N x) (N x)`: the library's shared clock at one fixed ratio. | THEOREM |
| `redshift`, `redshift_eq` | Records at rest at `x` and `y` share a clock at the exact ratio `N x / N y`: `(A x).elapsed · N y = (A y).elapsed · N x` over every stretch. | THEOREM |
| `rate_unique` | If the reference advances over some stretch, the counts fix `N`. | THEOREM |
| `reference_change`, `rates_unique_up_to_scale` | Another reference record multiplies `N` by one positive constant; two references give rate fields that differ only by such a constant. | THEOREM |
| `thermalRates` | Thermal clocks of tick lengths `τ x` (`thermalCount`) satisfy `StaticRates` with `N x = τ_ref/τ x` (`thermal_shares`). | THEOREM (witness) |
| `tolman_iff` | Records that each register one tick per `τ x` of their place's count tick alike at every place exactly when `τ x · N y = τ y · N x`; with `T = ħ/τ`, `T(x) N(x)` is constant. | THEOREM; COMPARISON: Tolman–Ehrenfest (1930) |

Which existing object fits. `TickCount` and `Shares` carry the comparison; `two_clocks` and `no_shared_clock` are the case where no fixed ratio exists (an unending inside count against a budgeted outside count, premise 6's horizon), so `StaticRates` is exactly the absence of that case. Section M's `CountRatioIsProperRate` is the same form for a record moving at `v` (`count = √(1 − v²) ×` own count); `moving_rate` below composes the two. D¹⁰'s horizon clock counts a job's registrations, not a rate between places, and is not used.

### (b) The assembly (static, zero shift)

`assemble N h = −N² (dx⁰)² + h` on `ℝ⁴`, `h` a `3 × 3` form.

| Result | Statement | Status |
| --- | --- | --- |
| `form_assemble` | On `(s, u)`, `(t, w)`: `−N² s t + u·h w`. | THEOREM |
| `isLorentzian_of_split`, `isLorentzian_assemble` | A symmetric form with `g₀₀ < 0` and positive-definite Schur complement is Lorentzian (D¹⁴'s Gram–Schmidt `lorentz` on a constant family); so `assemble N h` is Lorentzian for `N ≠ 0`, `h` positive definite. | THEOREM |
| `slice_gram` | Every 2-plane in `x⁰ = 0` has the squared area `h` gives it. | THEOREM |
| `static_rate_sq` | The record at rest has `−g(e₀, e₀) = N²`. | THEOREM |
| `moving_rate_sq`, `moving_rate` | A record moving with label velocity `w` has `−g = N² − h(w, w)`, and `√(−g) = N · properRate(√h(w,w)/N)`: the static count ratio of (a) times section M's kinematic ratio. | THEOREM |
| `LinkLapse`, `LinkLapse.assembled` | The two inputs together: link distributions `μ x` whose Crofton counts are a positive-definite `h x`'s areas (W) and record counts with `StaticRates`. Then at every place the assembled metric is Lorentzian, its slice areas are the squared link counts `linkCount (μ x) (u × w)²`, the record at rest has `−g(e₀, e₀) = N²`, and records at rest at `x` and `y` share a clock at ratio `N x/N y`. | NAMED HYPOTHESIS (structure); THEOREM |
| `LinkLapse.ofIsotropic`, `linkLapse_inhabited` | Built from W's `isotropic_links_metric`; inhabited by the uniform ball of link directions and thermal clocks. | THEOREM |
| `timeScale`, `assemble_smul` | `x⁰ ↦ c x⁰` turns `assemble N h` into `assemble (cN) h`. | THEOREM |
| `assemble_unique` | A static zero-shift metric field `assemble (M x) (h' x)` whose slice is spacelike, whose slice areas are those of `h` and whose static clock ratios are those of `N` (`M x N y = M y N x`) is `assemble (N x) (h x)` with `x⁰ ↦ c x⁰` for one `c > 0`. | THEOREM |

The uniqueness uses W's three-dimensional `metric_of_areas_unique` for the spatial block and the clock ratios for `g₀₀`; the one constant left is the reference record. So the reference record is a gauge in the strict sense: changing it changes the label `t` and no count.

### (c) Tilted cross-sections: what a link count must read

| Result | Statement | Status |
| --- | --- | --- |
| `tilted_gram` | The 2-plane on the slice vector `u` and the tilted vector `w + s e₀` has squared area `gram_h(u, w) − s² N² h(u, u)`. | THEOREM |
| `tilted_unit` | For `h`-orthonormal `u, w`: `1 − s² N²`. | THEOREM |
| `tilted_null_iff` | It is zero exactly at `s N = ±1`, where the plane contains the light direction `w ± e₀/N`. | THEOREM |

So with `N` the clock rate, a link count taken on a cross-section tilted by `s` into the label must read `√(1 − s² N²)` times its count at rest, and nothing where the tilt reaches the signal cone. This is a statement about the exchange that the assembly predicts. **Comparison with the library:** section P's exchange (`ExchangeSpace`) has no geometry and section R's boundary record (`BoundaryRecord`, `LinkArea`) assigns whole-number link counts to the pencils of a null generator; neither computes a count on a cross-section moving relative to the links. NOT SHOWN: a model of the exchange whose links have a spread in the label direction and whose count on tilted cross-sections falls as `1 − s²N²` (W's mismatch 1). AB removes the other half of that mismatch: the rate `N` in the tilt law need not come from the links at all.

### (d) The field equation for the count ratio (flat `h`, any `N`, any `n`)

Rung reached: `staticOf U = −e^{2U} (dx⁰)² + |dx|²` on `ℝ^{n+1}`, `∂₀U = 0`, `N = e^U`, all components computed from `Geometry.ricci` (D¹⁴'s `StaticRicci.ricci_eq`). Curved `h`, including D¹³'s conformally flat family with a separate lapse, is not reached.

| Result | Statement | Status |
| --- | --- | --- |
| `D_lapse`, `ev_DD_lapse` | `∂N = N ∂U`; `∂_i∂_j N = N (∂_i∂_j U + ∂_i U ∂_j U)`. | THEOREM |
| `ricci_00`, `ricci_0s`, `ricci_s0`, `ricci_ss` | `R₀₀ = N ΔN`, `R₀ᵢ = Rᵢ₀ = 0`, `R_{ij} = −∂_i∂_j N / N`. | THEOREM |
| `scalar_eq` | `R = −2 ΔN / N`. | THEOREM |
| `einE_00`, `einE_0s`, `einE_s0`, `einE_ss`, `einstein_iff` | `Ric − ½ R g + Λ g = α T` at a point ⇔ `α T₀₀ = −Λ N²`, `α T₀ᵢ = α Tᵢ₀ = 0`, `(δ_{ij} ΔN − ∂_i∂_j N)/N + Λ δ_{ij} = α T_{ij}`. | THEOREM |
| `energy_density_flat` | Einstein's equation forces `α ρ = −Λ`, `ρ = T₀₀/N²` the energy density the record at rest reads. | THEOREM |
| `lapse_equation` | Einstein's equation gives `(n − 1) ΔN = N (α ((n − 2) ρ + tr S) − 2Λ)`; for `n = 3`, `Λ = 0`, `α = 8πG`: `ΔN = 4πG N (ρ + tr S)`. | THEOREM |
| `lap_affine`, `poisson_limit` | For `N = 1 + εΦ`, `ρ = ερ₁`, `tr S = ε² s₂`, `Λ = 0`: if the lapse equation holds for every `0 < ε < ε₀`, then `(n − 1) ΔΦ = α (n − 2) ρ₁`; for `n = 3`: `ΔΦ = 4πG ρ₁`. | THEOREM |
| `clausius_iff_static_einstein` | D¹⁴'s `split_clausius_iff_einstein` on `staticOf U`: Clausius on every null direction ⇔ for some `Λ`, the four component equations at every point, `α = 2π/(ħη)`. | THEOREM |
| `clausius_lapse` | Clausius on every null direction gives a `Λ` with the lapse equation at every point. | THEOREM |

**What premise 1 says, as an equation.** Read through (b), `N` is a count ratio, so `clausius_lapse` says: if the horizon heat law holds on every null direction (Clausius), the ratio of a record's count to the reference count satisfies `ΔN = 4πG N (ρ + tr S)` (`n = 3`, `Λ = 0`). Clock rates are lowered by energy density and by stress, with weight `ρ + tr S` (`ρ + 3p` for isotropic pressure). Light (`tr S = ρ`) enters with twice the weight of dust per unit energy (COMPARISON: Tolman 1930; with premise 1 as settled, "all energy gravitates", it is included). READING: the capstone's `T` is premise 1's "mass and energy". Section M ties tied-up energy to the record's own count rate (`energy_eq_action_mul_fullRate`) but no theorem identifies `T₀₀` with it.

**Mismatch, as compatibility work.** On flat `h` the full equation leaves `ρ = −Λ/α`, a constant. In general relativity (COMPARISON, not formalised) the time–space split puts energy density in the curvature of the slice (`R[h] = 16πG ρ` for a static metric) and `ρ + tr S` in the lapse. So premise 18's `h` and premise 1's `N` each carry one equation: the link geometry must curve with energy density, and the count ratio must follow `ρ + tr S`. Neither is derived from the ontology here; the lapse half is what the capstone's Clausius requires of the counts, and the slice half needs the Ricci tensor of a curved static metric (the next rung).

### (e) D¹⁷ against this

D¹⁷'s count metric had `g₀₀ = −1` and a curved spatial part, and the counts fixed only its cone.

| Result | Statement | Status |
| --- | --- | --- |
| `cone_fixes_lapse` | With `h` fixed, two assembled metrics with the same null vectors have the same `N` (`N, M > 0`). | THEOREM |
| `gram01_pos`, `slices_fix_conformal` | If `Ω > 0` and `Ω · assemble N h` gives every slice plane the area `assemble N h` gives it, `Ω = 1`. | THEOREM |
| `cone_slices_fix` | Same slice areas and same null vectors ⇒ same assembled metric. | THEOREM |
| `NullDust`, `form_static`, `ricci_form` | D¹⁷'s pointwise test on `staticOf U`: `R(k, k) = κ m (k⁰)²` on every null `k`, dust `dust m` at rest. `g(k, k) = −N²(k⁰)² + |k_s|²`; `R(k, k) = N ΔN (k⁰)² − k_sᵀ (∂²N) k_s / N`. | Definition; THEOREM |
| `quad_zero`, `cone_identity_iff`, `nullDust_iff` | `NullDust` ⇔ `∂_i∂_j N = (ΔN − κ m/N) δ_{ij}`; for `n ≥ 2`, `∂_i∂_j N = κ m δ_{ij}/((n − 1) N)`. | THEOREM |
| `nullDust_origin` | For `U = ½|x|²` (D¹⁴'s `staticMetric`) the test holds at the origin with `m = (n − 1)/κ`, positive for `n ≥ 2`, `κ > 0`. | THEOREM (witness) |
| `einstein_dust_flat` | Einstein's equation with `dust m` and flat `h` forces `α m = −Λ N²`; `m = 0` when `Λ = 0`. | THEOREM (obstruction) |
| `div_dust` | `(∇^a T_{ab})_j = e^{−2U} m ∂_j U` for `dust m`: dust at rest is conserved only where `m ∂_j N = 0`. | THEOREM; COMPARISON: hydrostatic equilibrium |

**Which of D¹⁷'s statements change.**
1. *The conformal factor.* D¹⁷: the counts fix the cone; the scale came from the record's units. Here the scale is fixed by `h`: given `h` from the link counts, the cone fixes `N` (`cone_fixes_lapse`), and the slice areas fix any conformal factor (`slices_fix_conformal`). The remaining freedom is the constant of (b).
2. *`no_matter`.* It does not carry over. D¹⁷'s obstruction came from `g₀₀ = −1`: the focusing along the fibres was forced to be the trace of the transverse focusing. With a lapse the pointwise test is an isotropic-Hessian condition on the count ratio (`nullDust_iff`) with no sign restriction, and it is passed with positive matter (`nullDust_origin`).
3. *`einstein_forces_no_matter`.* It moves. On flat `h`, Einstein's equation with dust at rest still forces `m = 0` at `Λ = 0` (`einstein_dust_flat`), now because flat link geometry holds no energy density (`energy_density_flat`), and dust at rest beside a varying clock rate is not conserved (`div_dust`), so the pointwise witness does not extend to a solution. D¹⁷'s §(f) asked for a clock component and a placement law. The clock component is now `N`, a count ratio. The placement law becomes: the link geometry `h` must curve with the energy density. NOT SHOWN.

### (f) The shift

Zero shift was assumed. `assembleShift N β h = −N² (dx⁰)² + h(dx + β dx⁰, dx + β dx⁰)`.

| Result | Statement | Status |
| --- | --- | --- |
| `form_shift`, `assembleShift_zero` | On `(s, u)`, `(t, w)`: `−N² s t + (u + sβ)·h(w + tβ)`; `β = 0` is `assemble`. | THEOREM |
| `shift_slice_gram` | Slice areas see neither `N` nor `β`. | THEOREM |
| `shift_rate_sq`, `shift_rate_eq_iff` | A record moving with label velocity `w` has `−g = N² − h(w + β, w + β) ≤ N²`, with equality exactly at `w = −β`. | THEOREM |
| `rates_fix_lapse_shift` | The rates of records moving with every velocity at a place fix `N²` and `β`. | THEOREM |

So the shift, like the lapse, is a property of registration counts: it is the label velocity of the record whose count runs fastest at that place, and the counts of moving records fix it. Premise 18 settles that the exchange cannot supply it: exchange "does not leave a record", so it keeps no count, and `shift_slice_gram` shows the slice link counts do not see `β`. Stationary non-static metrics are therefore reachable as count data: records at a place compared at every velocity. NOT SHOWN: which configurations of matter give `β` with nonzero curl (rotation), and the field equation for `β` (the momentum constraint); no premise names a net direction of the whole's change at a place, and none is assumed here.

### Inputs (AB)

Premises 1, 6, 18. Named: `StaticRates`, `LinkLapse` (W's link metric with `StaticRates`). Definitions, not hypotheses: `assemble`, `assembleShift`, `timeScale`, `perTicks`, `lapse`, `lap`, `einE`, `LapseEq`, `dust`, `NullDust`. Existing: `TickCount`, `Shares`, `thermalCount`, `Kinematics.properRate`, W's `linkCount`, `Isotropic`, `isotropic_links_metric`, `metric_of_areas_unique`, D¹⁴'s `lorentz`, `staticOf`, `ricci_eq`, `split_clausius_iff_einstein`, `diag_timeSplit`.

### NOT SHOWN (AB)

* That the substrate supplies `StaticRates`: premise 1 says clock rates depend on mass and energy; which configurations of the whole give records in fixed count ratio is not derived.
* Curved `h`: the Ricci tensor of `−N² dt² + h` for nonflat `h`, hence the Hamiltonian constraint `R[h] = 2αρ + 2Λ` and `Ric[h]` in the space–space equations; the conformally flat `h = ψ² δ` with independent `N` is the next rung (D¹⁴'s `SingleRicci.ev_gamma_diag` gives its Christoffel symbols).
* A model of the exchange whose count on tilted cross-sections reads `1 − s²N²` (W's mismatch 1). Section AQ shows that for a quadratic count this is the same as recording no frame of `−N² dt² + h` (`FrameBlindArea.tiltLaw_iff_frameBlind`).
* That the capstone's `T` is section M's tied-up energy (the READING in (d)).
* The shift's field equation and its sources.
* A global witness of `NullDust` with positive matter (`N = 1 + b|x|²` satisfies the Hessian condition everywhere; only the point witness is formalised).

### Referee objections (AB)

1. **"The lapse is a coordinate choice"** (referee). The constant factor is (`assemble_smul`), and `assemble_unique` shows it is the only freedom. The ratio `N(x)/N(y)` is a ratio of counts of two records and is not a choice (`redshift`, `rate_unique`).
2. **"`StaticRates` assumes the answer"** (referee). It assumes that records at rest count in fixed ratios, which is what "static" means in count terms; it does not fix the ratios. The ratios are then constrained by the field equation of (d), which comes from the capstone's Clausius, not from `StaticRates`.
3. **"Flat `h` is too special for the Einstein equations"** (referee). Correct, and stated as the rung reached: on flat `h` the full equation forces `ρ = −Λ/α` (`energy_density_flat`). What the rung does settle is the lapse half: the time–time equation is an equation for the count ratio sourced by `ρ + tr S`, and its first-order content is Poisson.

## AC. The horizon's entropy is the outside's lost capacity to register

Lean: `RegistrationHeat/LostCapacity.lean`. Standard physics appears only as labelled COMPARISON.

Premise 6: "Comparing any pair gives an inside count (what a system registers of itself) and an outside count (what the other registers of it). A blowup, a horizon and a mind between commits are the same case: the inside count runs on while the outside count stops." **READING (the lead's):** at a horizon the outside registers nothing more of what crosses. A registration is forced at the horizon (premises 18 and 24: "Gravity does not influence anything hard enough to force a registration, except at an event horizon"), and by premise 6 it is not the outside's. Its entropy is the registrations the outside can no longer make: the **supremum**, over every record the outside could have kept at the horizon's temperature, of the bits it could have registered from the energy that crossed. It is a capacity, not the tally of any one record. Sections D′–R priced a crossing by the registrations the crossing thing makes (the emitter clock), or that its absorber makes (N), and then needed "registered at the ceiling" (`EnergyIsTickCost`, `CrossedAreLost`) as an assumption. Here the ceiling is the definition's theorem.

**Verdict.** The lost capacity of energy `E ≥ 0` at temperature `T` is `E/(k_B T ln 2)` bits, in the abstract heat-law ledger (attained, by the record that pays the floor) and in the quantum ledger of section T (approached by a quasi-static family, attained by no history). On the ledger whose count is that capacity, `flux_is_lost_heat` and `EnergyIsTickCost` are theorems, exactly and not to first order, wherever `δQ ≥ 0`; the count is additive over crossings, never falls, and charges light in full whether or not anything beyond the cut absorbs it (`f = 1` in section N's terms). Einstein's equation then holds exactly when the lost capacity is `σ δA` on every null generator (`einstein_iff_capacity_area`); from whole links, it follows from `NoInterior` and the area statement `LinksAreCapacity` ("links cut = lost capacity") together with the null energy condition. The temperature (`unruh_temp`, or section T's `ModularIsBoost`) and the area side remain; every hypothesis about who registers what crosses is gone. Two places where this piece and another disagree are stated exactly: emission (`δQ < 0`, where a capacity cannot be negative) and section T's single-record ledger (which falls short of the capacity by exactly `D(σ‖ρ)/ln 2`).

### (a) The lost capacity

`abstractBits kB T E`: the bits `R.count.elapsed p q` of every `RegistrationHeat` `R` at `(k_B, T)` (any history type in `Type`, any stretch `p ≤ q`) with `R.heat q − R.heat p ≤ E`. `lostCapacity kB T E` is its supremum. The quantum ledger (section T's objects): a finite cut with faithful reference state `ρ`, the equilibrium state (folds 1–2); a crossing takes it to `σ`, draws heat `qHeat = k_B T (⟨K_ρ⟩_σ − ⟨K_ρ⟩_ρ)` and registers `qBits = (S(σ) − S(ρ))/ln 2`; a history is any finite family of crossings, each drawing nonnegative heat, the total at most `E`; `quantumCapacity` is the supremum. (`ρ` is the Gibbs state at `T` of the Hamiltonian `k_B T K_ρ`; every faithful state is.)

| Result | Statement | Status |
| --- | --- | --- |
| `abstractBits_le` | Every record drawing at most `E` registers at most `E/(k_B T ln 2)` (`bits_le_budget`). | THEOREM |
| `floorRecord`, `ceiling_mem`, `lostCapacity_isGreatest`, `lostCapacity_eq` | For `E ≥ 0` the record that pays exactly `k_B T ln 2` per bit (`RegistrationHeat.ofCount`) is an instance and registers `E/(k_B T ln 2)`: the supremum is attained. `lostCapacity = E/(k_B T ln 2)`. | THEOREM |
| `abstractBits_of_neg`, `lostCapacity_of_neg`, `lostCapacity_eq_max` | No record's heat falls, so for `E < 0` nothing qualifies and the capacity is `0`; in general `max E 0/(k_B T ln 2)`. | THEOREM |
| `wholeCapacity_isGreatest`, `wholeCapacity_eq`, `wholeCapacity_gap` | Counted in whole bits the capacity is `⌊E/(k_B T ln 2)⌋`, attained, within one bit below `lostCapacity`. | THEOREM |
| `qBits_eq`, `qBits_le`, `qBits_lt` | Per crossing: bits `= qHeat/(k_B T ln 2) − D(σ‖ρ)/ln 2`; at most the ceiling; strictly below it whenever the state changes (Klein's equality case, `quantumRelEnt_nonneg_and_eq_zero_iff`). | THEOREM |
| `quasiStatic_bits_ge` | Take `E` in `n` equal crossings along the mixture `(1 − ε) ρ + ε τ` (`mix`), `ε = E/(n k_B T Δ)`, `Δ = ⟨K_ρ⟩_τ − ⟨K_ρ⟩_ρ > 0`. The history draws exactly `E` and registers at least `E/(k_B T ln 2) − K/n`, `K = (E/(k_B T Δ))² Re tr(δ ρ⁻¹ δ)/ln 2`, `δ = τ − ρ` (section T's `relEnt_le_line`: the deficit is second order per crossing, so `n` crossings cost `O(1/n)`). | THEOREM |
| `quantumCapacity_eq`, `quantumCapacity_eq_lostCapacity` | If some state takes heat from `ρ` (`CanTakeHeat ρ`), `quantumCapacity = E/(k_B T ln 2)` for `E ≥ 0`: the two ledgers have one capacity. Full finite-dimensional generality, not only a qubit. | THEOREM |
| `quantum_not_attained` | For `E > 0` every history registers strictly fewer bits: it draws less than `E`, or some crossing draws heat, changes the state and pays `D > 0`. | THEOREM |
| `quantumCapacity_of_not_canTakeHeat` | If no state takes heat from `ρ` (the maximally mixed reference: `K_ρ` is a constant), the capacity is `0`. | THEOREM |
| `capacity_sub_qBits` | For one crossing drawing heat: capacity of its heat − bits the cut's state gains `= D(σ‖ρ)/ln 2`, exactly. | THEOREM |
| `qHeat_boost` | Under `ModularIsBoost` at `T = ħκ/2π`, `k_B = 1`: `qHeat = κ (⟨B⟩_σ − ⟨B⟩_ρ)`, the boost energy of section T's horizon ledger. | THEOREM |
| `lostCapacity_add`, `lostCapacity_sum`, `lostCapacity_mono` | Additive over any finite family of nonnegative crossings; monotone in the energy. | THEOREM |
| `capacityCount`, `capacityLedger`, `capacityLedger_reversible`, `capacityLedger_saturates` | Along any history of nondecreasing, nonnegative crossed energy, the capacity is a `TickCount` (it never falls), and with heat = energy crossed it is a reversible `RegistrationHeat` that saturates `bits_eq_budget_iff` over every stretch. | CONSTRUCTION, THEOREM |
| `CanTakeHeat` | `∃ τ, ⟨K_ρ⟩_τ > ⟨K_ρ⟩_ρ`: a non-degeneracy condition on the reference state, not a statement about the horizon; the dichotomy above covers both cases. | definition |

Rung: abstract ledger, any history type; quantum ledger, every finite-dimensional cut. The ontology's modes are infinite-dimensional; the infinite case needs section T's NOT SHOWN list (Araki's relative entropy in place of `D`).

### (b) The capacity ledger at a horizon

`capacityBits H k = lostCapacity 1 T_U δQ(k)`: the horizon's count of what crosses the pencil of `k`. Nothing in it is registered by the horizon, by the crossing pattern or by an absorber.

| Result | Statement | Status |
| --- | --- | --- |
| `capacity_heat_law_iff` | `δQ = T_U ln 2 · capacityBits` holds **exactly when `δQ ≥ 0`**. | THEOREM |
| `deltaQ_nonneg_iff` | On a null generator `δQ ≥ 0` is the null energy condition `NullEnergy`. | THEOREM |
| `capacity_heat_law`, `toPencilRegistration` | Under `NullEnergy`, the heat law (`flux_is_lost_heat` in `PencilRegistration` form) is a theorem, exact. With an area law the ledger is a `PencilRegistration`. | THEOREM, CONSTRUCTION |
| `capRate_eq`, `capacity_tick_cost`, `energyIsTickCost_capacity` | The capacity per unit label of a crossing of energy `e ≥ 0` is `κ e/(T ln 2)`, so `κ e = T ln 2 · capRate`: section N's `EnergyIsTickCost` holds for the ledger's own rate (`τ₀ = 1`). | THEOREM |
| `lostTicks_capacity`, `capacity_lostHeat_eq_boostFlux` | Lost ticks after a crossing at `s` on a pencil ending at `q ≥ s` = lost capacity of the boost energy `κ E (q − s)`; summed at the floor, the boost flux. | THEOREM |
| `capacity_boostFlux` | For crossings of any energies, the lost capacity of the boost flux is the sum of the crossings' capacities. | THEOREM |
| `energyIsTickCost_iff_capacity` | On the old ledger at `T = ħκ/2π`, `EnergyIsTickCost` holds exactly when each emitter's own lost ticks equal the outside's lost capacity of its boost energy. | THEOREM |
| `capacity_of_stream` | For a stream (section N), `capacityBits = (2π/(ħ ln 2)) c · N e (ℓ·k)²`: no fraction absorbed, no absorber, no clock of the patterns. | THEOREM |
| `capacity_unabsorbed_pos` | Where the patterns' own ledger gives light `0` (`r = 0`, `unabsorbed_bits_zero`), the capacity ledger counts every crossing with positive stress. | THEOREM |
| `capacity_eq_absorbers_iff` | With nonzero stress and `NullEnergy`, the capacity ledger and the absorbers' ledger agree **exactly when `f = 1`** (`AbsorbedBeyond`), via `flux_iff_absorbed`. | THEOREM |
| `capacity_area_law_iff`, `capacity_area_law_iff_absorbed` | The capacity area law reads `1 · (2π/(ħ ln 2)) k·T k = σ k·R k`: `area_law_iff_fraction` at `f = 1`; with absorbers at `f = 1` the two area laws are one statement. | THEOREM |

So unabsorbed light gravitates in full on this ledger, as premise 1 requires ("Clock rates depend on mass and energy"), and the conflict of section N (f) with nucleosynthesis and the microwave background does not arise: the measured values there are what the absorbers' ledger would have cost. Section N (c)–(f)'s theorems stay true of the absorbers' ledger.

**Mismatch with emission, stated exactly.** Where `δQ < 0` (the null energy condition fails: Hawking emission) the capacity is `0` and the heat law fails (`capacity_heat_law_iff`). A supremum of bits cannot be negative, so this ledger cannot charge emission. For the capacity ledger and section U (c)'s emitting horizon to be compatible, emission would have to restore registrations the outside can make again: the outside count restarting, the converse of premise 6's "the outside count stops". A ledger for that is NOT SHOWN.

### (c) What is left of Einstein's equation

| Result | Statement | Status |
| --- | --- | --- |
| `einstein_of_capacity_area` | At a point, `d ≥ 3`: `NullEnergy` on every null generator and the area law `ln 2 · capacityBits = η δA` give `(2π/ħη) T = R + f G`, unique `f` (through `einstein_of_registration`). | THEOREM |
| `einstein_iff_capacity_area` | On a region with `SpacetimeHorizonField` and `NullEnergy` everywhere: Einstein's equation with coupling `2π/(ħ σ ln 2)` holds for some `Λ` **exactly when** `capacityBits = σ δA` on every null generator at every point (through `clausius_iff_einstein`). | THEOREM |
| `CapacityBoundary`, `linkGain_eq` | The boundary record of section R with one entry per whole bit of lost capacity (`wholeCapacity 1 T_U δQ`; `EntryPerBit` built into the entry type) and `NoInterior`: links gained = whole bits of lost capacity. `mk'`: every horizon carries one. | CONSTRUCTION, NAMED HYPOTHESIS `NoInterior` |
| `LinksAreCapacity B a` | On every null generator `|δA − a · linkGain| < a`: "links cut = lost capacity", to within one link's area. | NAMED HYPOTHESIS |
| `quadratic_bounded_eq`, `deltaQ_smul`, `capacity_area_of_links` | Both sides scale as `t²` along null rays, so a bounded mismatch is none: under `NullEnergy`, `LinksAreCapacity` gives `capacityBits = δA/a` exactly. | THEOREM |
| `einstein_of_capacity_links` | `d ≥ 3`, `SpacetimeHorizonField`, `NullEnergy` everywhere, at every point a `CapacityBoundary` with `NoInterior` and `LinksAreCapacity` at one `a`: Einstein's equation with coupling `2π a/(ħ ln 2)`. | THEOREM |
| `capacity_area_vs_entropy` | If a crossing takes the cut's state `ρ` to `σ`, an area statement for the lost capacity and one for the cut's own entropy gain differ by exactly `D(σ‖ρ)/ln 2` bits. | THEOREM |

**Every hypothesis that remains** in `einstein_of_capacity_links`: `NullEnergy` (the ledger cannot charge emission, (b)); `SpacetimeHorizonField`, including its pointwise `HorizonGeometry` fields `heat_flux` (Jacobson's `δQ`), `raychaudhuri_area` and `unruh_temp` (section T: a theorem under `ModularIsBoost`, with the `2π` moved into it); `NoInterior`; `LinksAreCapacity`. **Gone**: `LostRegistrars.flux_is_lost_heat`, `Reversible`, `EnergyIsTickCost`, `FluxIsBoostEnergy`, `CrossedAreLost` (on this ledger the units crossed are the whole bits of lost capacity by construction), `Absorbers.ledger`, `AbsorbedBeyond`, `ModularLedger.ticks_are_entropy`, `ModularLedger.charge_is_boost`.

What each remaining hypothesis now says:

* **`unruh_temp` / `ModularIsBoost`.** Unchanged. The capacity is a supremum at a given temperature; nothing here fixes the temperature.
* **`NoInterior`.** Still makes sense, and its content does not change: it is a statement about exchange links, not about registrations. READING: each whole bit the outside can no longer register is one exchange link the outside keeps (premise 18: space is exchange that leaves no record; at the horizon the exchange stays and its registration is lost). What changes is `EntryPerBit`: section R had to say which registrations the entries are, and left its upper half NOT SHOWN; here an entry is a whole bit of lost capacity, fixed by the energy that crossed, so the count of entries is no longer open. Whether `NoInterior` itself follows from the premises is unchanged (section R (b): NOT SHOWN; premise 19 forces half, section V).
* **`LinksAreCapacity`.** This is the area statement, now exactly "links cut = lost capacity". Located against section T's first law read for a cut's reduced state: the cut's own entropy gain is the capacity less `D(σ‖ρ)/ln 2` (`capacity_sub_qBits`, `capacity_area_vs_entropy`), and `D` is second order (`relEnt_le_line`). So an area law for the lost capacity and an area law for the cut's entanglement entropy agree to first order and differ beyond it by exactly `D/ln 2`. Einstein's equation needs the first, exactly (`einstein_iff_capacity_area`). COMPARISON: Jacobson (2015, entanglement equilibrium) assumes the second at first order. The capacity form is what the exact derivation needs; whether link counts track the capacity is the remaining content, as `LinkMetric` was in R. Compatibility with the parallel entanglement route (branch `cut-entropy`, section Z there, not in this worktree): it takes the cut's entanglement entropy as the area's count; on a finite cut the two counts agree to first order and differ by exactly `D(σ‖ρ)/ln 2` (`capacity_area_vs_entropy`), so the two routes are one statement at first order and the exact form needs one of them named.

### (d) Section U's conflict: a rate against a count

`rateBits kB T ħ ν E`: records as in (a) that also pay at least `π ħ ν/2` per registration (the summed form of `speedLimit_energy_ge` at rate `ν`; `SpeedLimit` is a theorem for orthogonalising registrations, section U (e)).

| Result | Statement | Status |
| --- | --- | --- |
| `priceRecord`, `rateCapacity_isGreatest`, `rateCapacity_eq` | For `E ≥ 0` their supremum is `E / max(k_B T ln 2, π ħ ν/2)`, attained. | THEOREM |
| `rateCapacity_eq_iff` | For `E > 0` it equals the lost capacity **exactly when `ν ≤ (2 ln 2/π) k_B T/ħ`** (`landauer_dominates_iff`). | THEOREM |
| `thermal_rate_capacity` | At one registration per thermal time, `ν = k_B T/ħ`: `(2 ln 2/π)` of the capacity, strictly less. | THEOREM |

**Verdict on U's conflict.** The speed limit bounds a rate; the capacity is a count, and it is reached by records at every rate up to the crossover `(2 ln 2/π) k_B T/ħ`, not only in the limit of zero rate (the abstract ledger has no other cost of speed). So the conflict does not touch the capacity ledger: nothing in it needs registrations at the thermal rate. What remains is a conflict between section C's reading "temperature is a tick rate" and the floor: a record that registers once per thermal time reaches only `2 ln 2/π ≈ 0.88` of the capacity (`thermal_rate_capacity`), the shortfall being `(1 − 2 ln 2/π)` of it. For section C and the capacity ledger to be compatible, the thermal rate must be read as the scale at which the speed limit begins to bind, not as the rate of the horizon's count; the capacity ledger has no rate. In the quantum ledger the capacity is approached only as the number of crossings `n → ∞` with heat `E/n` each; every finite history falls short (`quantum_not_attained`), by at most `K/n` (`quasiStatic_bits_ge`). A lower bound on the shortfall at finite `n` (a Pinsker-type bound on `D` in terms of the heat drawn), which would tie `n` to a duration through the speed limit, is NOT SHOWN.

### (e) ln 2 against ln 3 (section Q)

`capacity_nats`: the lost capacity in nats is `E/(k_B T)`; `baseCapacity_mul_log`: in every base `b > 1` the capacity times `ln b` is that same number, so the bit is a unit and `lostCapacity_eq_base_two` is a choice. Only a count of whole units sees the base: at `E = k_B T ln 2` the whole-bit capacity holds `ln 2` nats and the whole-trit capacity none (`whole_base_matters`, THEOREM). So the capacity ledger does not decide Q's item. Q's discrepancy is about what one ringing quantum pays in whole units (`OneQuantumOneCell`), and the capacity fixes only nats. On this ledger the only whole units are the boundary record's links (`CapacityBoundary` counts whole bits); with whole trits the same derivation goes through with `a` replaced by `a ln 3/ln 2`, so the field equation alone cannot tell them apart either (arithmetic from `capacity_area_of_links`, not formalised separately). The question moves to: what at a horizon counts whole units, and in which base. NOT SHOWN.

### Named hypotheses (AC)

`CapacityBoundary.noInterior` (`NoInterior`, as in R); `LinksAreCapacity` (the area statement); `NullEnergy` (where used). `CanTakeHeat` is a condition on the reference state, used with its negation. The identification of the horizon's count with the lost capacity is the READING of premise 6 above, made a definition (`capacityBits`), not a hypothesis structure.

### NOT SHOWN (AC)

* A ledger for emission (`δQ < 0`): the outside regaining capacity.
* `NoInterior` and `LinksAreCapacity` from the premises.
* The temperature: `unruh_temp` remains a field (or `ModularIsBoost`).
* A lower bound on the quantum shortfall at finite `n`, and the infinite-dimensional version of (a).
* What counts whole units at a horizon (section Q's base).

### Referee objections (AC)

1. **Defining the count as `δQ/(T_U ln 2)` makes the heat law a tautology** (referee). The heat law is immediate once the count is the capacity; what is proved is that the capacity, a supremum over every record the outside could keep, is that number, in the abstract ledger (attained) and in the quantum one (approached, never attained). The choice of a supremum over a tally is the READING of premise 6 and is labelled.
2. **The quantum capacity is not reached by any physical process** (referee). Correct, and proved (`quantum_not_attained`). The horizon's entropy on this reading is not a process: it is what the outside can no longer do.
3. **Light is charged without being absorbed, so the ledger looks acausal** (referee). It charges what the outside can no longer register, which is fixed at the crossing by the energy alone (`capacity_of_stream`); no later absorption enters. Section N's dependence on later absorption was a property of the absorbers' ledger.

## AD. Stationarity: locking energy inside a region cannot change its entanglement with the outside

Lean: `RegistrationHeat/CutStationarity.lean`. Rung: finite cuts, as in T and Z. Standard results appear as labelled formalisations or COMPARISON.

**Verdict, plain words first.** The proposal is right, and it does not give gravity. A reversible change inside a ball cannot change the ball's entanglement with the outside (Z's blindness, here `region_entropy_blind`), so whatever it does to the ball's link sector it undoes in the matter sector: when it runs from a product of the two sectors to a product again, the link sector loses exactly the entropy the matter gains (`finite_equilibrium`), and the qubit witness moves one link's `ln 2` from a cut link into a matter mode exactly (`witness_exact`). At first order the same statement holds, `δS_links + δS_matter = 0` (`reversible_inside_stationary`), but it holds as `0 + 0`: a reversible change of a state moves neither its entropy nor its modular energy at first order, because a state commutes with its own modular Hamiltonian (`tangent_modEnergy_zero`), and at a product reference the marginals of a reversible change of the ball are reversible changes of each sector (`partialTraceLeft_tangent`). The matter variations a reversible change inside the ball reaches at first order are exactly the `i[h, ρ_M]` (`reachable_matter_iff`), and every one of them has `δ⟨K⟩ = 0`. Joined to Z: with these variations `Equilibrium` holds exactly when no rest frame changes the link count (`equilibrium_iff_no_link_gain`), and with `BallModularEnergy` the stress is `X g_ab` (`reversible_inside_forces_vacuum`): Einstein's equation holds with vacuum on both sides (`reversible_inside_einstein`). So `Equilibrium` is a theorem for the class of variations the proposal names, and that class carries no matter. Jacobson's matter variations change the ball's matter spectrum at first order; a reversible change inside the ball cannot do that. Two further exact facts locate what can. (1) With maximally entangled links the ball's link sector is maximally mixed and does not move at first order under **any** variation, crossing or not (`link_sector_stationary`): in the reading where the area term is the link sector's entropy, `Equilibrium` is `δS_matter = 0` (`state_reading_equilibrium_iff`). Z's area term is a different object: the entanglement of the links the boundary cuts, which changes by whole links. (2) The finite version (whole links moved, product to product) is exact and has a sign: the link sector can only lose and the matter can only gain, and the matter's modular energy rises by at least its entropy gain (`finite_sign`, `finite_modEnergy_rises`); but a finite matter sector carries a bounded charge, so the ball's modular energy in every rest frame then forces `T_ab ∝ g_ab` (`finite_charge_forces_vacuum`). The boosted energy density `T_ab u^a u^b` grows without bound along boosted rest frames; a finite set of modes cannot follow it. Premise 4 puts the matter in infinite-dimensional modes, where that bound is gone.

### (a) The finite theorem (step 1)

| Result | Statement | Status |
| --- | --- | --- |
| `tangent`, `trace_tangent` | The first-order change of `ρ` under the reversible change `e^{iεh}` is `i[h, ρ]`; it is traceless. | THEOREM (definition and identity) |
| `trace_tangent_mul_of_commute`, `modHam_commute` | `tr(i[h, ρ] K) = 0` for every `K` commuting with `ρ`; `ρ` commutes with `K_ρ = −ln ρ`. | THEOREM |
| `tangent_modEnergy_zero`, `tangent_entropy_hasDerivAt`, `tangent_boost_zero` | A reversible change of a faithful state changes neither its modular energy, nor its entropy, nor (under `ModularIsBoost`) its boost charge at first order. | THEOREM (formalisation of the standard fact) |
| `entropy_conj` | `S(U ρ Uᴴ) = S(ρ)` (step 1(b): the joint entropy is constant along a reversible change, exactly). | THEOREM |
| `partialTraceLeft_tangent`, `partialTraceRight_tangent` | At a product reference, `tr_L i[H, ρ_L ⊗ ρ_M] = i[h_M, ρ_M]` with `h_M = tr_L((ρ_L ⊗ 1) H)`, and the same for the link sector with `h_L = tr_M((1 ⊗ ρ_M) H)`. | THEOREM |
| `reversible_inside_stationary` | **Step 1(c).** Along the tangent of any reversible change of the region at a faithful product reference, `d S_links = 0`, `d S_matter = 0`, so `d(S_links + S_matter) = 0`. | THEOREM |
| `reducedLeft_local`, `region_entropy_blind` | The region as one side of a cut of a pure whole: changes `U_in ⊗ U_out` act on the region's state as `ρ ↦ U_in ρ U_inᴴ`; its entropy is unchanged, exactly. | THEOREM |

The joint-entropy statement is exact along the reversible change itself; the marginal statements are about its tangent line `ρ + ε i[H, ρ]`, the form in which Z states every variation (`ExchangeBall.line`). Step 1(a) as stated by the lead, "the mutual information is stationary at a product state because it is `≥ 0` and `0` there", is the standard argument (COMPARISON: subadditivity of von Neumann entropy, Lanford–Robinson 1968, Araki–Lieb 1970). It is not formalised here: quantum subadditivity is not in the library. The theorem above does not need it, because each sector is separately stationary; what it does need is that both sectors be faithful.

### (b) Which matter variations are reachable (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `reachable_matter_iff` | At a product reference, the matter marginals of the tangents `i[H, ρ_L ⊗ ρ_M]` of reversible changes of the whole region are **exactly** the `i[h, ρ_M]` (any `h`; `H = 1 ⊗ h` reaches each). | THEOREM |
| `reversibleInside_iff_joint` | For an `ExchangeBall`, `ReversibleInside` (every `δ_u = i[h_u, ρ]`) is the same as: every `δ_u` is the matter marginal of the tangent of a reversible change of the ball's joint state. | THEOREM |

So the reachable first-order matter variations are the tangent space of the unitary orbit of `ρ_M`: they rotate the matter's state and keep its spectrum. Each has `δS_matter = 0` and `δ⟨K_M⟩ = 0`, `δ⟨B⟩ = 0`. The variations Jacobson needs, `δ⟨K⟩ = coef (T_ab u^a u^b + X)` with the stress arbitrary, change the spectrum. They are not reachable from a product reference by any reversible change inside the ball. What the rest would need: either a reference in which the link and matter sectors are already correlated (then the mutual information is not at its minimum and its first-order change is not zero, so the stationarity argument does not apply as stated), or exchange that crosses the cut ((d) below).

### (c) The join to Z (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `ReversibleInside` | In every rest frame, `δ_u = i[h_u, ρ]`. | CLASS OF VARIATIONS (a definition, not a hypothesis about nature) |
| `deltaS_matter_zero`, `deltaK_zero` | Under `ReversibleInside`, `δS_matter = 0` and `δK = 0` in every rest frame. | THEOREM |
| `equilibrium_iff_no_link_gain` | Under `ReversibleInside`, `Equilibrium ⇔` the link gain is `0` in every rest frame. | THEOREM |
| `reversible_inside_forces_vacuum` | `ReversibleInside` + `BallModularEnergy` ⇒ `T_ab = X g_ab`. | THEOREM (OBSTRUCTION) |
| `reversible_inside_einstein` | With `ExactLinkDeficit` and `Equilibrium` too: `G_ab + λ g_ab = 0` and `T_ab = X g_ab`. | THEOREM |

**The identification, stated exactly.** Z's `deltaS_area` is the change in the entanglement of the links the boundary cuts when the **graph** (or region) changes, the link state `ψ` fixed: it moves in whole links (`deltaS_area_links`). The proposal varies the **state** at a fixed graph. In the state reading the link sector is the ball's held ends of the cut links; with maximally entangled links its state is `|S|^{-n} · 1` (`maxEnt_end_scalar`), and its entropy is stationary under every first-order variation (`link_sector_stationary`), so the state reading cannot supply Z's `deltaS_area` at first order. The two readings agree on whole-link moves: the swap of `witness_exact` turns a cut link whose held end was entangled into one whose held end is not, and lowers the link sector's entropy by exactly `E`, which is the graph reading's loss of one entangled cut link. The identification the join would need is therefore: *the graph reading's link gain in a rest frame equals the number of whole links whose held-end entanglement a product-to-product change inside the ball moves into matter*. Under it, `finite_equilibrium` is Z's `Equilibrium` with `δS_matter` read as a finite change. Z's `deltaS_matter` is a derivative; the finite matter change is `(2π/ħ)Δ⟨B⟩ − D(σ_M ‖ ρ_M)` (section T's `first_law`), so the two agree only where the relative entropy is negligible. NOT SHOWN.

**What Einstein's equation still assumes on the registration-free route.** `ExactLinkDeficit` or `LinkDeficit τ`; `BallModularEnergy`; `ModularIsBoost`; the link state (pure pairs, uniform `E`); a product reference of link and matter sectors; and `Equilibrium` for a class of variations that changes the matter's spectrum. For `ReversibleInside` variations `Equilibrium` is a theorem, and the equation it gives is vacuum. For the variations that carry matter it remains a hypothesis, restated in (d).

### (d) What crosses (step 5)

| Result | Statement | Status |
| --- | --- | --- |
| `sectors_balance` | For any two states of the region, `ΔS_links + ΔS_matter = ΔS_region + ΔI`, `I` the mutual information of the sectors. | THEOREM (identity) |
| `mutualInfo_kron`, `entropy_kron` | A product has `I = 0`; `S(ρ_L ⊗ ρ_M) = S(ρ_L) + S(ρ_M)`. | THEOREM (formalisation of the standard fact) |
| `link_sector_stationary`, `state_reading_equilibrium_iff` | A maximally mixed link sector has `d S_links = 0` along every variation, crossing included; so `d(S_links + S_matter) = d S_matter`. | THEOREM |

With no crossing, `ΔS_region = 0` (`region_entropy_blind`). With a crossing, `ΔS_region` is what crossed: `CutEntropy.crossing_entropy` gives exactly one link's entanglement when one end moves in. So for a variation that crosses, `Equilibrium` becomes `δS_links + δS_matter = δS_crossing` at a product reference (the first-order change of `I` vanishes there: standard, COMPARISON, not formalised). With maximally entangled links the link sector does not move at first order, so `δS_matter = δS_crossing`: **the matter's first-order entropy is exactly the entanglement that crossed the cut.** In Z's graph reading, `Equilibrium` for crossing variations then reads `E · (link gain) = −δS_crossing`: the boundary loses as many entangled links as the entanglement that crossed in as matter. That is the content left, and it is a statement about exchange across the cut, not about reversibility inside it. Which premise settles it: premise 6 settles what a horizon registers ("the inside count runs on while the outside count stops": the outside registers nothing more of what crosses, and nothing here asks it to), and premises 6 and 21 together settle that a region's state changes only through what it exchanges with the outside (proved here as blindness, `region_entropy_blind`). Neither says that what crosses in is paid for by cut links one for one; premise 16 ("matter is what causes the curvature") and premise 22 ("information is energy locked into a configuration") say matter is exchange energy tied up, which is the reversible-inside case of (c). NOT SHOWN: the balance `E · (link gain) = −δS_crossing` for crossing variations.

In the field equation the term is `δS_crossing`, which enters where Z has `δS_matter`: Einstein's equation on this route is the statement that the boundary's link count follows the entanglement that crosses it.

### (e) Finite changes, and the dimension rung

| Result | Statement | Status |
| --- | --- | --- |
| `finite_equilibrium` | A reversible change of the region from `ρ_L ⊗ ρ_M` to `σ_L ⊗ σ_M`: **`ΔS_links + ΔS_matter = 0` exactly**. | THEOREM |
| `entropy_of_scalar`, `finite_sign` | If the link sector starts maximally mixed: `ΔS_links ≤ 0 ≤ ΔS_matter`. | THEOREM |
| `finite_modEnergy_rises` | With `ρ_M` faithful as well: `0 ≤ ΔS_matter ≤ Δ⟨K_M⟩` (modular energy measured by `ρ_M`'s own generator). | THEOREM |
| `entry_norm_le_one`, `charge_bound` | `|Re tr(σ K)| ≤ Σ ‖K_ji‖` for every state of a finite sector. | THEOREM |
| `finite_charge_forces_vacuum` | If finite changes `σ_u` of a finite matter sector realise `Δ⟨K⟩ = coef (T_ab u^a u^b + X)` in every rest frame, then `T_ab ∝ g_ab`. | THEOREM (OBSTRUCTION at the finite rung) |

The finite statement is the proposal in its exact form, and it is a sign as well as a balance: locking energy into matter inside a ball whose links are maximally entangled can only move entanglement out of the cut links into the matter, and the matter's modular energy rises by at least the entropy it takes. The finite route meets the same wall as the first-order one, from the other side: in every rest frame the stress term grows without bound along boosted frames, and a finite matter sector's charge is bounded. For the finite route to give Einstein's equation the matter modes must be infinite-dimensional (premise 4; the oscillators are infinite-dimensional), and the relative-entropy term `D(σ_M ‖ ρ_M)` must be small against the entropy moved. Section AM builds the first for diagonal states (one untruncated mode carries every frame) and shows the second fails for any fixed number of modes (`D/Q → 1`).

### (f) Witness (step 4)

Two qubits in the ball, a link end `a` and a matter mode `m`; the link's other end `b` outside. The whole has amplitude `1/√2` at `a = b, m = 0` (`wC`, `wC_pure`): the link is maximally entangled across the cut and the matter mode is in `|0⟩`.

| Result | Statement | Status |
| --- | --- | --- |
| `witness_exact` | The swap `a ↔ m` (`swapU`, a reversible change inside the ball): `ΔS_links = −E`, `ΔS_matter = +E`, `E = linkEntropy (maxEntLink) = ln 2`, and the ball's entropy is unchanged. Exact. | THEOREM |
| `witness_half_swap` | The half swap `(1 + i SWAP)/√2` (`halfU`): the ball's entropy is still `ln 2`, but `S_links + S_matter = 4 ln 2 − (3/2) ln 3`, above its starting value `ln 2` by the mutual information `3 ln 2 − (3/2) ln 3 > 0`. | THEOREM |
| `witness_first_order` | The tangent `i[SWAP, ρ]` at the product reference has both marginals `0`. | THEOREM |

The witness shows all three statements at once: whole-link moves balance exactly, the path between them does not (the sectors are correlated half way), and the first-order content is zero. The matter mode here starts pure, which is not faithful; `witness_first_order` is computed directly and does not use the faithful theorems.

### (g) Jacobson's fixed volume (step 6)

Jacobson's stationarity is at fixed volume; the fixed-volume area deficit (his eq. (22)) is what brings in `λ`, and the non-conformal correction to the modular Hamiltonian brings in `X`. Here the analogue of fixed volume is a fixed region: the same sites, hence the same joint state space `(link ends held) × (matter modes)`. Every `ReversibleInside` variation respects it: `U` acts on a fixed space. A crossing variation does not: it changes which link ends the region holds (`crossing_entropy` moves an end's site). In Z, `λ` sits in `ExactLinkDeficit` / `LinkDeficit` and `X` in `BallModularEnergy`; nothing in this section derives either. NOT SHOWN: that a fixed set of sites gives the deficit formula with its `λ`; which variation of the graph or the region a fixed-volume geometric variation is (also Z's NOT SHOWN).

### Named hypotheses (AD)

None new. `ReversibleInside` is a class of variations. The theorems use Z's `ExactLinkDeficit`, `BallModularEnergy`, `Equilibrium` and `ModularIsBoost` where stated.

### NOT SHOWN (AD)

* `Equilibrium` for variations that change the matter's spectrum: in the graph reading, the crossing balance `E · (link gain) = −δS_crossing` (d).
* The identification of the graph reading's link gain with whole-link moves of the state reading, and the agreement of the finite matter change with Z's first-order `δS_matter` (the relative-entropy term) (c).
* Quantum subadditivity (`I ≥ 0`) and the first-order stationarity of `I` at a product for variations that are not reversible inside the region; standard, not in the library.
* The infinite-dimensional case, where `finite_charge_forces_vacuum` no longer applies (e). BUILT for states diagonal in the ladder basis in section AM: one untruncated mode carries every rest frame's charge (`InfiniteLadder.every_frame`, `ladder_carries_dust`); the wall reappears on the link side (`curvature_vacuum_finite_links`) and as the remainder (`remainder_ratio_tendsto`). Non-diagonal states and the operator algebra: NOT SHOWN.
* The fixed-volume deficit from a fixed set of sites (g).

### Referee objections (AD)

1. **The stationarity theorem is trivially `0 + 0 = 0`** (referee). Yes, and that is the result: the class of variations the proposal names carries no first-order matter, proved (`reachable_matter_iff`, `reversible_inside_forces_vacuum`). The exact finite statement (`finite_equilibrium`, `witness_exact`) is not trivial; it is the proposal's content, and it meets the finite-rung wall in (e).
2. **A non-product reference would escape the first-order obstruction** (referee). It would escape `partialTraceLeft_tangent`, but at a correlated reference the mutual information is not at its minimum and its first-order change need not vanish, so the proposal's argument does not start. NOT SHOWN either way.
3. *My view.* The proposal's picture, matter as exchange energy locked in place inside the ball, is exactly right as a finite statement about whole links, and the obstruction is about order and rung, not about the picture: Jacobson's first-order variation is a continuum limit of whole-link moves, and the continuum needs the matter's modes to be infinite-dimensional.

## AF. Energy density is link curvature; the lapse is the count ratio

Lean: `Geometry/StaticConformal.lean` (the Ricci and Einstein tensors of `−e^{2U} (dx⁰)² + e^{2V} |dx|²`, the static system, conservation), `Geometry/StaticWitness.lean` (the Einstein static universe), `Geometry/StaticSchwarzschild.lean` (isotropic Schwarzschild, with a chain rule and a smoothed radius), `RegistrationHeat/LinkCurvature.lean` (the reading: links and counts as one system, the horizon's count, static matter, D¹⁷'s test). Known physics is formalised and tied to the programme's objects; standard results not formalised appear as COMPARISON.

AB assembled a static metric from two separate supplies: the slice metric `h` from the areas counted in exchange links (premise 18, section W) and the lapse `N` from the ratio of a record's count to a reference count (premises 1 and 6). It reached only flat `h`, where the equations force `ρ = −Λ/α`. This section takes the next rung: `h = e^{2V} δ` with any `V`, any `N = e^U`, any number `n` of spatial directions. In three dimensions every spherically symmetric static configuration has this form (isotropic coordinates; COMPARISON), so the rung holds stars, black holes and the static universe.

**Verdict.** The two supplies meet in one system, and each carries one equation. (i) The time–time equation does not contain the lapse at all: `(G + Λg)₀₀ = N² (½ R[h] − Λ)` (`einC_00`). So Einstein's equation says `R[h] = 2αρ + 2Λ` (for `n = 3`, `α = 8πG`, `Λ = 0`: `R[h] = 16πG ρ`), a statement about the link counts alone, given the energy density the record at rest reads. Energy density is the curvature of the link geometry. (ii) The trace-reversed equation is an equation for the count ratio, `(n − 1) Δ_h N = N (α((n − 2)ρ + tr S) − 2Λ)` (`n = 3`, `Λ = 0`: `Δ_h N = 4πG N (ρ + tr S)`), with `Δ_h` the Laplacian of the link-counted metric. Einstein's equation is exactly these two, no momentum, and the trace-free space–space equation (`einstein_iff_split`, `one_system`). Isotropic Schwarzschild is a vacuum solution at every point outside `r = m/2`, where the count ratio goes to zero and the link-counted spheres are least, of area `16π m²`. The Einstein static universe is a solution with dust at every point. Static matter is allowed exactly when its stress balances the count ratio's gradient (`∇P = −(ρ + P) ∇ln N`, Tolman–Oppenheimer–Volkoff, proved as the conservation equation); section M's patterns at rest carry no stress, so they are static only where the count ratio is uniform, and then only with `Λ`. D¹⁷'s "area is count only where there is no matter" is replaced: wherever the system holds, D¹⁷'s pointwise test holds with matter, its density read off the link curvature.

### What each piece is

* **The links' equation (premises 16, 18).** Premise 18: "The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record." W reads `h` off the link counts, and with isotropic links of count `e^{2V}` per unit coordinate area `h = e^{2V} δ` (`ConformalLinks`, `toLinkLapse`, `V_of_links`). Premise 16: matter "is what causes the curvature" in spacetime's main oscillatory mode. The Hamiltonian constraint is that sentence, for the exchange: the energy density at a place fixes how the link count per unit coordinate area varies around it (`R[h]` is built from `ΔV` and `|∇V|²`). The equation contains no count ratio, as premise 18 requires of exchange that keeps no count.
* **The counts' equation (premises 1, 6).** "Clock rates depend on mass and energy." The ratio `N` of a record's count to the reference count obeys `Δ_h N = 4πG N (ρ + tr S)`: lowered by energy density and by stress, with the Laplacian of the link-counted metric. The links enter the counts' equation; the counts do not enter the links' equation.
* **The horizon (premises 6, 18, 19).** At `r = m/2` the count ratio of a record at rest against any record outside goes to zero (`horizon_count_stops`): the outside count stops. The record's own count is not touched by the theorem (premise 1: time does not stop). The same place is where the link-counted spheres are least (`areal_radius`): the horizon is an area, `16π m²`, not a volume (premise 18).
* **Static matter (premises 14, 16).** Matter is not started from a stress tensor on a given metric: section M's matter is oscillating energy tied up in the 3+1 mode, and what the record at rest registers of it is an energy density `ρ` and, for patterns moving inside it, a stress `P` (section O's `isoMix`). The fluid `T` below is that registered summary; M's patterns at rest give `P = 0`. Conservation of a fluid at rest in this geometry is exactly `∇P = −(ρ + P) ∇ln N` (`div_fluid`, `stressSupport_iff`).

### (a) The Ricci and Einstein tensors (step 1)

`confStatic U V = diagMetric (U, V, …, V)`, `∂₀U = ∂₀V = 0`, all components computed from `Geometry.gamma`, `Geometry.ricci`, `Geometry.scalarCurvature` (D¹⁷'s `SingleRicci.ev_gamma_diag` for the connection).

| Result | Statement | Status |
| --- | --- | --- |
| `ev_gamma`, `gamma_eq`, `ev_D_gamma` | `Γ^a_{bc} = δ_{ac}∂_b f_a + δ_{ab}∂_c f_a + δ_{bc}(δ_{b0} e^{2U−2V} ∂_aU − (1 − δ_{b0}) ∂_aV)` and its derivatives. | THEOREM |
| `ricci_sum`, `ricci_eq` | `R₀₀ = e^{2U−2V}(ΔU + |∇U|² + (n − 2)∇U·∇V)`, `R₀ᵢ = 0`, `R_{ij} = −∂_i∂_jU − ∂_iU∂_jU + ∂_iU∂_jV + ∂_jU∂_iV − (n − 2)(∂_i∂_jV − ∂_iV∂_jV) − δ_{ij}(ΔV + (n − 2)|∇V|² + ∇U·∇V)`, flat `Δ`, `∇`, any `n`. | THEOREM |
| `spatial_trace`, `scalar_eq` | `R = −2 e^{−2V} A + R[h]`, `A = ΔU + |∇U|² + (n − 2)∇U·∇V`, `R[h] = −(n − 1) e^{−2V}(2ΔV + (n − 2)|∇V|²)`. | THEOREM |
| `scalarH_eq` | `R[h]` is the library's scalar curvature of `−(dx⁰)² + h`. | THEOREM |
| `lapH_eq` | `Δ_h N = e^{−2V}(ΔN + (n − 2)∇V·∇N) = e^{−2V} N A`. | THEOREM |
| `einC_00`, `einC_0s`, `einC_s0`, `einC_ss`, `trace_einC` | `(G + Λg)₀₀ = N²(½R[h] − Λ)`; mixed components zero; space–space and its trace `(n − 1)A + e^{2V}((1 − n/2)R[h] + nΛ)`. | THEOREM |
| `einstein_iff` | Einstein at a point ⇔ `R[h] = 2αρ + 2Λ` (`ρ = T₀₀/N²`), `αT₀ᵢ = αTᵢ₀ = 0`, space–space. | THEOREM |
| `lapse_equation` | Einstein ⇒ `(n − 1) Δ_h N = N (α((n − 2)ρ + tr S) − 2Λ)`, `tr S = h^{ij}T_{ij}`. | THEOREM |
| `einstein_iff_split` | `n ≥ 1`: Einstein ⇔ Hamiltonian constraint ∧ lapse equation ∧ no momentum ∧ trace-free space–space (`TraceFree`). | THEOREM |
| `confStatic_zero`, `lapH_zero`, `lapseEqH_zero_iff`, `energy_density_zero` | With `V = 0`: AB's `staticOf`, AB's `ΔN`, AB's `LapseEq`, AB's `energy_density_flat`. | THEOREM |

### (b) One system (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `ConformalLinks` | Isotropic links with count `e^{2V(x)}` per unit coordinate area at every place, and records at rest with `StaticRates` at ratio `N = e^U`. | NAMED HYPOTHESIS |
| `toLinkLapse`, `metric_eq` | They form AB's `LinkLapse` with `h = e^{2V}·1`, and AB's assembled metric is `confStatic U V` at every place. | THEOREM |
| `one_system` | At every place: slice areas are link counts; records at rest share clocks at `N x/N y`; Einstein's equation with matter `T` ⇔ (i) `R[h] = 2αρ + 2Λ`, (ii) `2 Δ_h N = N(α(ρ + tr S) − 2Λ)`, (iii) no momentum, (iv) trace-free space–space. | THEOREM |
| `V_of_links`, `energy_density_of_links` | `V = ½ log N_μ(e₀)`; Einstein ⇒ `αρ = ½ R[h] − Λ`, `R[h]` the scalar curvature of the link-counted metric. | THEOREM |
| `scalarH_sign` | `Λ = 0`, `α > 0`, `ρ ≥ 0`: `R[h] ≥ 0`, and `R[h] = 0` exactly where `ρ = 0`. | THEOREM |

Not "(a) and (b) suffice": the trace-free space–space equation is a third condition. For isotropic stress it involves only `U` and `V`; it is what selects Schwarzschild among the solutions of (i) and (ii) in vacuum.

### (c) Witnesses (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `comp1`, `D_comp1`, `DD_comp1` | A function smooth on `(c, ∞)` of a scalar field `> c` is a scalar field; first- and second-order chain rules. | THEOREM |
| `rsm`, `rsm_germ`, `rsm_first`, `rsm_second`, `rsm_unit` | A smoothed radius `r̃`, smooth on `ℝ^{n+1}`, `> m/2` everywhere, `= |x|` where `|x|² ≥ m²/4 + ε/2`, with its jets there. | THEOREM |
| `ricciJ_radial` | For radial jets the Ricci tensor vanishes when three numbers do. | THEOREM |
| `schwarzschild_ricci`, `schwarzschild_vacuum`, `schwarzschild_values` | `N = (1 − m/2r)/(1 + m/2r)`, `h = (1 + m/2r)⁴ δ`: Ricci zero, hence `ρ = 0`, `S = 0`, `Λ = 0`, at every point with `|p|² > m²/4 + ε/2` (every `|p| > m/2` for small `ε`). | THEOREM (witness) |
| `isoLapse_horizon` | `N > 0` for `r > m/2`, `N(m/2) = 0`, `N → 0` as `r → m/2⁺`. | THEOREM |
| `horizon_count_stops` | Records at rest with `StaticRates` at `N = isoLapse m r`: AB's `redshift` gives a shared clock at `N(r)/N(r_y)`, and the ratio tends to `0` at `r = m/2`. | THEOREM |
| `areal_radius` | The sphere `|x| = r` has `h`-areal radius `(2r + m)²/(4r) ≥ 2m`, equality exactly at `r = m/2`. | THEOREM |
| `esuV`, `esu_j1`, `esu_j2`, `esu_scalarH` | `h = (1 + |x|²/4a²)⁻² δ`, the round `n`-sphere of radius `a`: `R[h] = n(n − 1)/a²`. | THEOREM |
| `esu_einstein` | `N = 1`, dust `αρ₀ = (n − 1)/a²`, `Λ = (n − 1)(n − 2)/(2a²)`: Einstein's equation at every point of `ℝ^{n+1}`. | THEOREM (witness) |

The constant-density interior Schwarzschild solution is not formalised.

### (d) Static matter (step 4)

| Result | Statement | Status |
| --- | --- | --- |
| `fluid` | Fluid at rest: `T₀₀ = N²ρ`, `T_{ij} = P h_{ij}` (`rho_fluid`, `trS_fluid`: `ρ`, `tr S = nP`). | Definition; THEOREM |
| `div_fluid`, `div_fluid_zero`, `tov_iff` | `∇^aT_{aj} = ∂_jP + (ρ + P)∂_jU`, `∇^aT_{a0} = 0`, computed from the connection: conservation ⇔ `∇P = −(ρ + P)∇ln N`, for every `V`. | THEOREM; COMPARISON: Tolman 1939, Oppenheimer–Volkoff 1939 |
| `StressSupport`, `stressSupport_iff` | `∂_jP = −(ρ + P)∂_jU` at every point ⇔ the fluid at rest is conserved everywhere. | NAMED HYPOTHESIS; THEOREM |
| `static_dust_iff`, `dust_support_iff` | With `P = 0`: conserved ⇔ `ρ ∇U = 0`. | THEOREM |
| `uniform_dust_needs_lambda` | `N = 1`, dust, Einstein ⇒ `α(n − 2)ρ = 2Λ`. | THEOREM |

**Mismatch, as compatibility work.** Section M's matter at rest is pressureless, and section O's matter at rest is dust (`isoMix_rest`). In a non-uniform count ratio such matter is not conserved (`dust_support_iff`), and at a uniform ratio it needs `Λ = α(n − 2)ρ/2` (`uniform_dust_needs_lambda`; the Einstein static universe is that case). For M's matter to sit at rest where clock rates differ, the ontology's matter needs `StressSupport`: a stress `P` whose gradient balances `(ρ + P) ∇ln N`. O already has the source of one: patterns moving in all directions at speed `v` carry `0 ≤ P ≤ ρ/3` (`mix_pressure_bounds`). What M would need is a statement that tied-up patterns in a place with a count-ratio gradient carry internal motion of that size; no premise supplies it, and none is assumed.

### (e) D¹⁷ again (step 5)

| Result | Statement | Status |
| --- | --- | --- |
| `null_ricci_of_einstein`, `fluid_null` | Einstein ⇒ `R(k, k) = αT(k, k)` on the cone; for the fluid `T(k, k) = N²(ρ + P)(k⁰)²`. | THEOREM |
| `null_test_links` | Einstein with the fluid ⇒ on every null `k`, `R(k, k) = N²(½R[h] − Λ + αP)(k⁰)²`: D¹⁷'s pointwise test (`κ = α`) with density `N²(ρ + P)`, and `αρ = ½R[h] − Λ`. | THEOREM |
| `esu_null_test` | Einstein static universe: on every null `k` at every point `R(k, k) = αρ₀(k⁰)²`, `ρ₀ > 0`; the dust is conserved. | THEOREM (witness) |

D¹⁷ found that in its count metric (`g₀₀ = −1`, curvature along one axis) area is count only where there is no matter (`no_matter`), and AB moved the obstruction into the flatness of `h` (`einstein_dust_flat`). With the energy density in the link curvature, the obstruction is gone: wherever the static system holds, D¹⁷'s pointwise test holds with matter, and its density is read off the links (`null_test_links`); the Einstein static universe passes it at every point with positive density (`esu_null_test`). What survives of D¹⁷ is narrower and exact: at a uniform clock rate (D¹⁷'s `g₀₀ = −1`) dust needs `Λ` (`uniform_dust_needs_lambda`), and in a non-uniform one it needs stress (`dust_support_iff`). "Area is count only where there is no matter" is replaced by "link curvature is energy density".

### Inputs (AF)

Premises 1, 6, 16, 18. Named: `ConformalLinks` (W's isotropic links with count `e^{2V}`, AB's `StaticRates` with `N = e^U`), `StressSupport` (equivalent to conservation, `stressSupport_iff`). Definitions: `confStatic`, `ricciJ`, `lapseA`, `scalarH`, `lapH`, `einC`, `rho`, `trS`, `Einstein`, `LapseEqH`, `TraceFree`, `fluid`, `comp1`, `rsm`, `gU`, `gV`, `schU`, `schV`, `isoLapse`, `esuW`, `esuV`. Existing: `SingleRicci.ev_gamma_diag`, `StaticEinstein.lapse`, `StaticRicci.staticOf`, `ConformalCongruence.sqDist`, `hfun`, `germ_D`, `LapseRate.LinkLapse`, `StaticRates`, `redshift`, `LinkCrofton.linkCount_isotropic`.

### NOT SHOWN (AF)

* Why the substrate's exchange curves where energy is tied up: the Hamiltonian constraint is derived from Einstein's equation (from Clausius, D¹⁴), not from the links. A model in which tied-up patterns (M) change the isotropic link count per unit area as `R[h] = 2αρ` would derive it.
* `StressSupport` from the substrate (see (d)).
* `h` that is not conformally flat (the Cotton tensor; non-spherical static configurations); the shift.
* The constant-density interior Schwarzschild solution; a global witness gluing an interior with `ρ > 0` to the isotropic exterior.
* That the capstone's `T` is section M's tied-up energy (AB's READING stands).

### Referee objections (AF)

1. **"Conformally flat `h` is special"** (referee). In three dimensions every spherically symmetric static metric is conformally flat; the rung holds every static star and black hole of that symmetry. Non-spherical static configurations need the full Ricci tensor of `h` and are not reached.
2. **"The witnesses are textbook"** (referee). Yes: known physics, formalised and tied to the counts. What is new is the reading: the time–time equation is free of the count ratio (`einC_00`), so the energy density is fixed by the link counts alone, and the horizon is where the count ratio stops and the link-counted area is least.
3. **"Schwarzschild is checked only away from the horizon"** (referee). The library's fields are smooth on all of `ℝ⁴`, and `N = (2r − m)/(2r + m)` has `log N → −∞` at `r = m/2`; the witness is a smoothed field equal to the isotropic one wherever `|p|² > m²/4 + ε/2`, for every `ε > 0`. At the horizon the chart ends (section V's hand-over).

## AE. The area deficit of a small ball, proved for constant-curvature slices

Lean: `Geometry/SmallBall.lean` (the slices of constant curvature: the sphere's area, the ball's volume, closed forms, bounds, the fixed-volume deficit and its limit), `Geometry/SymmetricCentre.lean` (the Einstein tensor at the centre of a maximally symmetric conformal metric, from `Geometry.ricci`), `RegistrationHeat/BallDeficit.lean` (the join to section Z: `LinkDeficit` from a statement about link counts alone, and Einstein's equation for the family).

**Verdict, plain words first.** Section Z's route to Einstein's equation with nothing registered had three inputs; one of them, the area deficit of a small ball (`LinkDeficit τ`), mixed two claims: a fact of geometry (at fixed volume a curved ball's boundary is smaller than a flat one's by `(Ω₂ℓ⁴/15) G₀₀`) and a fact about the exchange (the links crossing the boundary count its area). For the slices of constant curvature the geometric fact is now a theorem, with Jacobson's coefficient machine-checked (`4πℓ⁴/15` is `areaDeficitCoefficient 4 ℓ` exactly) and an explicit remainder `(6π/5)K²ℓ⁶`. What is left of `LinkDeficit` is the exchange's half alone: the links crossing each geodesic sphere number its area over `a`, to within `τ/a` (`SpheresCounted`). At the centre of a maximally symmetric geometry this holds in every rest frame and gives Einstein's equation from `SpheresCounted`, `BallModularEnergy` and `Equilibrium`; such a centre carries vacuum energy only. In one rest frame it gives Einstein's time-time equation for a static slice of constant curvature. The rung reached is `D = 3` and constant curvature; a general slice needs normal coordinates and a surface measure, which neither Mathlib nor the library has (§(e)).

**What the deficit is, in the ontology's terms.** Space is exchange that leaves no record (premise 18); the area of a surface is the exchange crossing it, counted in links with `a` per link (sections R, W, Z). Matter is what curves the main mode (premise 16), and all energy does so (premise 1). The deficit is the statement that, at fixed volume, curvature lowers the exchange crossing a ball's boundary below its flat count by `(Ω₂ℓ⁴/15) G_ab u^a u^b / a` links. The link entropy (`cut_entropy`) then turns that shortfall into the entropy that `Equilibrium` balances against the matter's modular energy.

### (a) The model and its closed forms

The slice of constant curvature `K` is `dr² + S_K(r)² dΩ²`, `S_K(r) = sin(√K r)/√K`, `r`, `sinh(√(−K) r)/√(−K)` (`sk`). The library has no surface measure on a Riemannian manifold, so **the area and the volume are defined by the radial formulas** (DEFINITION OF THE MODEL): `sphereArea K r = 4π S_K(r)²`, `ballVolume K r = ∫₀^r sphereArea K s ds`. COMPARISON: for the round sphere, flat space and hyperbolic space these are the areas of geodesic spheres and volumes of geodesic balls (any text on spaces of constant curvature; the slice is also `h_K = (1 + K|x|²/4)^{−2} δ` under `|x| = (2/√K) tan(√K r/2)`).

| Result | Statement | Status |
| --- | --- | --- |
| `cos_bound6`, `sin_bound7`, `cosh_bound6`, `sinh_bound7` | Taylor bounds one order past Mathlib's, `|x| ≤ 1`: remainders `x⁶/600` and `|x|⁷/4000`. | THEOREM |
| `sphereArea_pos_closed`, `sphereArea_neg_closed`, `sphereArea_zero` | `A = 2π(1 − cos 2√K r)/K`, `2π(cosh 2√(−K) r − 1)/(−K)`, `4πr²`. | THEOREM |
| `ballVolume_pos_closed`, `ballVolume_neg_closed`, `ballVolume_zero` | `V = π(2√K r − sin 2√K r)/√K³`, `π(sinh 2√(−K) r − 2√(−K) r)/√(−K)³`, `4πr³/3`. | THEOREM |
| `sk_sq_bound` | `4|K|r² ≤ 1 ⇒ |S_K(r)² − (r² − Kr⁴/3)| ≤ K²r⁶/15`. | THEOREM |
| `ballVolume_bound` | `0 ≤ r`, `4|K|r² ≤ 1 ⇒ |3V/(4π) − (r³ − Kr⁵/5)| ≤ K²r⁷/40`. | THEOREM |

These are the small-ball expansions `A = A_flat(1 − R_s r²/(6D))`, `V = V_flat(1 − R_s r²/(6(D+2)))` at `D = 3`, `R_s = 6K`, with explicit remainders.

### (b) The fixed-volume deficit and the coefficient

| Result | Statement | Status |
| --- | --- | --- |
| `exists_fixed_volume`, `fixed_volume_radius_lt`, `ballVolume_mono` | For `ℓ > 0`, `16|K|ℓ² ≤ 1`: a ball of the curved slice has the flat volume `4πℓ³/3`, and every such ball has radius in `(0, 2ℓ)`. | THEOREM |
| `fixed_volume_core`, `fixed_volume_radius` | The algebra of fixed volume: `|S_K(r)² − ℓ² + (K/5)ℓ⁴| ≤ K²r⁶/4` and `r ≤ (50/49)ℓ`. | THEOREM |
| `unitSphereArea_three`, `areaDeficitCoefficient_four` | `Ω₂ = 4π`; **`areaDeficitCoefficient 4 ℓ = 4πℓ⁴/15`**: the library's `Ω_{d−2} ℓ^d/(d² − 1)` at `d = 4` is the coefficient the expansions give. | THEOREM |
| `area_deficit_bound` | **`|δA + (4πℓ⁴/15)·3K| ≤ (6π/5)K²ℓ⁶`**, `δA = A_K(r) − A_flat(ℓ)`, for every ball of the curved slice with the flat volume, whenever `16|K|ℓ² ≤ 1`. | THEOREM |
| `area_deficit_relative` | Against a reference slice `K'`: `|(A_K(r) − A_{K'}(r')) + (4πℓ⁴/15)(3K − 3K')| ≤ (6π/5)(K² + K'²)ℓ⁶`. | THEOREM |
| `tendsto_area_deficit` | **`δA/ℓ⁴ → −(Ω₂/15)·3K`** as `ℓ → 0⁺`, `K` fixed. | THEOREM |

**The coefficient and `λ`.** With `G₀₀ = 3K` (§(c)) the theorem is Jacobson's eq. (22), `δA = −(Ω_{d−2}ℓ^d/(d² − 1))(G_ab + λg_ab)u^a u^b`, in the static frame: against the flat reference `λ = 0`; against a reference slice of curvature `K'`, `λ = 3K'`, since `(G + λg)(u,u) = G₀₀ − λ` for `g(u,u) = −1` and the maximally symmetric reference of curvature `K'` has `G₀₀ = 3K'`. Exact match: coefficient, sign and the role of `λ`; no mismatch.

**Explicit bounds: within one link.** The remainder is `(6π/5)K²ℓ⁶`, so the deficit holds to within `τ` for every `ℓ` with `16|K|ℓ² ≤ 1` and `(6π/5)K²ℓ⁶ ≤ τ`. Relative to the deficit itself the remainder is `(3/2)|K|ℓ²` of it: a deficit of `N = (4π/5)|K|ℓ⁴/a` links has a remainder below one link (`τ = a`) exactly when `N ≤ 2/(3|K|ℓ²)`. Both "the deficit spans many links" and "the remainder is below one link" hold together for every ball with `|K|ℓ² ≪ 1` and `ℓ⁴ ≫ a/|K|`, that is, for balls much larger than the area per link and much smaller than the curvature radius: the window Jacobson requires (Z(c)(3)), now with constants.

### (c) `G_ab u^a u^b = 3K` from the library's Ricci tensor

The four-dimensional spacetime of constant curvature `κ` (de Sitter, Minkowski, anti-de Sitter) is `e^{2φ}η` with `φ = −ln(1 + κη(x,x)/4)`, whose `t = 0` slice is `h_K` with `K = κ` and no extrinsic curvature (COMPARISON). That `φ` is not smooth on all of `ℝ⁴`, which the library's scalars require, so the theorem is stated for every conformal factor with its 2-jet at the centre (`SymmetricJet`: value `0`, gradient `0`, Hessian `−(κ/2)η_ab`).

| Result | Statement | Status |
| --- | --- | --- |
| `metric_at_jet` | The metric at the centre is `η`: the coordinates are orthonormal there. | THEOREM |
| `ricci_at_symmetric_jet` | `R_bt(p) = 3κ η_bt`, computed from `Geometry.ricci` through `ConformallyFlat.gamma_eq`. | THEOREM |
| `einstein_at_symmetric_jet` | `G_ab(p) = −3κ η_ab`. | THEOREM |
| `einstein_restFrame` | **`G_ab u^a u^b = 3κ` in every rest frame `u`**. | THEOREM |
| `jetWitness_jet` | `φ = −(κ/4)η(x,x)` is a smooth factor with that jet. | THEOREM |

Rung reached: the curvature at the centre from the 2-jet of the maximally symmetric metric in its conformally flat form. `time_time_within_links` takes the static frame's `G₀₀ = 3K` as a hypothesis (`hG00`); section AK discharges it from AF's `confStatic` (`G00_of_slice`, `time_time_static`): `G(e₀, e₀) = ½ R[h] = 3K` for every lapse wherever the slice has `R[h] = 6K`.

### (d) The join to section Z

| Result | Statement | Status |
| --- | --- | --- |
| `SphereCountedIn K τ u`, `ReferenceCounted K' τ`, `SpheresCounted K K' τ` | The link area `a ·` (links cut) of the varied ball in frame `u` is within `τ` of the area of a geodesic sphere of the slice `K` whose ball has the flat volume of radius `ℓ`; the reference's is within `τ` of the slice `K'`'s; in every rest frame. With `τ = a`: **each sphere's crossing links number its area over `a`, to within one.** | NAMED HYPOTHESIS |
| `deficit_in_frame` | Frame by frame: `|δA(u) + coef·(3K − 3K')| ≤ 2τ + (6π/5)(K² + K'²)ℓ⁶`. | THEOREM |
| `linkDeficit_of_spheres` | At a centre with `G_ab = −3Kη_ab`, `λ = 3K'`: `SpheresCounted ⇒ LinkDeficit (2τ + (6π/5)(K² + K'²)ℓ⁶)`. **`LinkDeficit` is a theorem for this family, given the link statement.** | THEOREM |
| `einstein_symmetric` | **Capstone.** At the centre of a metric with the maximally symmetric jet of curvature `K` (its Einstein tensor computed, not assumed), with `16|K|ℓ², 16|K'|ℓ² ≤ 1` and the fields of `ExchangeBall` as in Z: from `SpheresCounted`, `BallModularEnergy` and `Equilibrium`, `G_ab + Λg_ab = 8πG T_ab` exactly, `G = a/(4ħE)`, with `|Λ − (3K' + 8πG X)| ≤ (2τ + (6π/5)(K² + K'²)ℓ⁶)/(4πℓ⁴/15)`. | THEOREM |
| `einstein_symmetric_vacuum` | Under the same hypotheses, `8πG T_ab = (Λ − 3K)η_ab`: the family carries vacuum energy only. | THEOREM |
| `frame_equation` | One rest frame: deficit within `τ`, `BallModularEnergy` and `Equilibrium` in that frame ⇒ `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ τ/coef`. | THEOREM |
| `time_time_within_links` | **Einstein's time-time equation.** In the static frame, with `G₀₀ = 3K` (`hG00`; discharged in AK by `time_time_static` for AF's static metric with `R[h] = 6K`), `λ = 3K'`, the link statement in that frame and for the reference: `|3K − 3K' − 8πG(T₀₀ + X)| ≤ (2τ + (6π/5)(K² + K'²)ℓ⁶)/(4πℓ⁴/15)`. | THEOREM |

**How sharply the cosmological term is fixed** (arithmetic of the proved bound, `K' = 0`, `τ = a`). The bound on `Λ` is `15a/(2πℓ⁴) + (9/2)K²ℓ²`: the link term wants large balls, the curvature remainder small ones. Its least value over `ℓ` is `3(1215 aK⁴/(32π))^{1/3}`, that is `3|K|·(1215 a|K|/(32π))^{1/3}`: the cosmological term is fixed to within a fraction `≈ (12.1 a|K|)^{1/3}` of the curvature itself. This is a property of the bound, not a proved optimum.

**Mismatches between the pieces, stated exactly.**

1. *Vacuum only in every frame.* The family proves the deficit in every rest frame only at a centre that is maximally symmetric, and there `einstein_symmetric_vacuum` leaves only vacuum energy. That is not a failure: Z's `exact_link_deficit_stress` and the boundedness lemma already say that a deficit whose geometric part is a multiple of the metric in every frame carries `T ∝ g`. Matter of any other kind curves the centre so that a boosted ball is not a constant-curvature ball; for the two pieces to meet there, the deficit is needed in a general slice (§(e)).
2. *The volume is the metric's.* `SpheresCounted` picks out the sphere whose ball has the flat volume, and that volume is the metric's, not a count. The exchange model has links (areas) and sites with no position and no size; it has no count that is a volume. For the link statement to be a statement about the exchange alone, the exchange must say which balls have equal volume: a count of the unrecorded exchange inside a cut that the metric's volume is. NOT SHOWN; it is the same gap as Z's "that the fixed-volume variation of a ball is a change of the exchange graph or of its region".
3. *Integer counts against a continuous deficit.* Unchanged from Z(c)(3): the link side is exact and discrete, the geometric side continuous; with `τ = a` the granularity goes into the cosmological term only, now with an explicit geometric remainder beside it.

### (e) What a general proof needs

For a general Riemannian slice the expansions `A = Ω_{D−1}r^{D−1}(1 − R_s r²/(6D) + O(r³))`, `V = (Ω_{D−1}r^D/D)(1 − R_s r²/(6(D+2)) + O(r³))` follow from Riemann normal coordinates: `g_ij = δ_ij − (1/3)R_ikjl x^k x^l + O(|x|³)`, so `√det g = 1 − (1/6)R_ij x^i x^j + O(|x|³)`, and the second moments `∫_{|x|<r} x^i x^j = δ^{ij} Ω_{D−1} r^{D+2}/(D(D+2))` (and on the sphere `δ^{ij} Ω_{D−1} r^{D+1}/D`). Needed in Lean: (i) the exponential map of a smooth metric and the fact that geodesic balls are coordinate balls in normal coordinates (Mathlib has neither geodesic flow nor normal coordinates for a Riemannian metric; the library's `Geometry` chart has Christoffel symbols and curvature, no geodesics); (ii) the second-order expansion of the metric in those coordinates (algebra once (i) exists); (iii) the second moments of the Euclidean ball and sphere (Mathlib has polar coordinates and `integral_fun_norm_addHaar` for radial functions, not these moments, though they are within reach); (iv) the area of the geodesic sphere as an induced surface measure (Mathlib has Hausdorff measure, no area formula for submanifolds). NOT SHOWN. The fixed-volume algebra of §(b) generalises with `D`-th roots in place of cubes; `D = 3` is the rung reached for step 2 (general `D` for constant curvature needs bounds on `S_K^{D−1}` and its integral, same method, not done).

### Named hypotheses (AE)

`SpheresCounted K K' τ` (with its parts `SphereCountedIn`, `ReferenceCounted`). For `time_time_within_links`, `G₀₀ = 3K` at the centre (`hG00`; a theorem in AK for AF's static metric, `time_time_static`). `BallModularEnergy` and `Equilibrium` from Z, unchanged.

### NOT SHOWN (AE)

* The deficit for a general slice (§(e)), and so `LinkDeficit` at a centre carrying matter other than vacuum energy in every rest frame. Section AN proves it at second order from the slice's 2-jet in normal coordinates (`NormalJet.jet_deficit`: only the scalar curvature enters, the ball's second moments computed from Lebesgue measure) and derives `LinkDeficit` in every frame from `SecondOrderCounted` (`linkDeficit_of_secondOrder`); the remainder beyond second order for a metric that is not exactly quadratic, normal coordinates and a surface measure stay NOT SHOWN.
* General `D` for the constant-curvature slices.
* `SpheresCounted` from the exchange: that the links crossing a geodesic sphere number its area over `a`; and a volume from the exchange (mismatch 2).

## AG. At a horizon: forced registrations, lost capacity and the entropy of the cut

Lean: `RegistrationHeat/HorizonForced.lean`. Rung: finite cuts and a finite history (`N` steps, `|Y|` links crossing per step, each end with `|S|` states). Standard results appear as labelled COMPARISON.

Premise 24 (author, 19 December 2026): "Light has no clock rate. It is a non-interacting oscillator in every way except gravity. Gravity does not influence anything hard enough to force a registration, except at an event horizon." With premise 18 (at a horizon the exchange causes a dimensional collapse to a measurement, and the result is an area) and premise 6 (the inside count runs on while the outside count stops).

**Verdict, plain words first.** The three numbers of Z(d) and AC are now computed on one history, and they are not three names for one number: they are ordered, and every difference is an exact relative entropy. Per crossing, with `σ` the state of the end that crosses:

* the **forced** count (P) is the entropy the crossing adds to the cut (Z) **plus the information the crossing end carried**, `I(σ) = D(σ ‖ ρ₀)`, section Y's information measured from the unfolded state: `ln |S| = S(σ) + I(σ)`;
* the **lost capacity** (AC), with the energy measured by the cut's own state at `β`, is the entropy plus `D(σ ‖ ρ_β)`;
* at the **unfolded reference** (folds 1–2: one symmetric state on the hot side; it is the equilibrium state) the cut's own generator is the constant `ln |S|`, so **lost capacity = forced count, exactly, for every crossing**: what the outside can no longer register is what any finite record of the crossing is forced to register.

So `forced = capacity₀ = entropy + information`, and the agreement Z(d) and AC found for maximally entangled links is the equality case: the cut's entropy reaches the other two exactly when every crossed link is maximally entangled (`I = 0`). A product link crossing adds no entropy and still forces `log₂ |S|` bits (`forced_gt_entropy`). At a cut with a temperature (`β > 0`) forced and capacity are not ordered (witnesses both ways); for crossings in the cut's own state forced exceeds capacity by exactly `I(ρ_β)`.

Whose record: no instrument beyond the cut, registration and its heat included, changes the outside's state (`outside_kraus_blind`); the outside sees the crossings only as the entropy of the cut (`outside_sees_entropy`). The forced registrations are the inside count of premise 6, made where the content crosses. "Hard enough" is one-wayness, not an energy threshold: whether a registration is forced is decided by whether the cut can undo the exchange (P, `registers_iff_cannot_undo`); energy decides only whether it can be paid (X), and at the unfolded reference the energy that crosses pays exactly the floor price of the forced bits (`threshold_unfolded`). Area: the capacity route (`LinksAreCapacity`, AC) and the entropy route (`LinkDeficit`, Z) are one statement exactly when every crossing is in the cut's own state, at the unfolded reference exactly when every crossed link is maximally entangled; otherwise they differ by `a Σ_l D(σ_l ‖ ρ_β)/ln 2`, at the unfolded reference `a Σ_l (ln |S| − E_l)/ln 2`.

### (a) One model

| Object | Definition | Source |
| --- | --- | --- |
| link ends | copies of one mode with energies `E : S → ℝ`: exchange conserves energy only between modes with one energy function | P (b), `exchange_conserves_iff` |
| `crossGraph Y N t` | Z's `ExchangeGraph` on sites `{outside, beyond}`; link `(k, y)` has its staying end outside throughout and its crossing end beyond from stage `k + 1` on | Z |
| `crossed Y N t` | the links with `k < t`; `cutLinks_crossGraph`: exactly the links the cut severs at stage `t`; `card_crossed`: `t · |Y|` for `t ≤ N` | Z |
| `crossEnd ψ hψ l` | the crossing end's state `ψ_l ψ_lᴴ`; its entropy is the link's entanglement (`crossEnd_entropy`) | Z |
| the cut's own state | `gibbs E β`: generator `K_β = β H + ln Z(β)` (`modHam_gibbs`), KMS period `β` in the oscillators' parameter (`kms_period_iff`) | T, Y |
| the reference | `unfolded E = gibbs E 0`, every state equally weighted | Y, folds 1–2 |
| the inflow | P's `inflowWhole` on `ℤ → (Y → S)`: the content at layer `0` at step `k` is the basis state of the `|Y|` crossing ends of step `k`; it never returns | P (e) |
| `forcedNats S Y N t` | `|crossed| · ln |S|`; `forced_bits_eq`: `/ln 2` it is P's `t · |Y| · log₂ |S|` | P |
| `entropyNats ψ hψ t` | the entropy of the outside's reduced state | Z |
| `capacityNats E ψ hψ β t` | `Σ_{crossed} ⟨K_β⟩_{σ_l}`, the crossed ends' modular energy measured by the cut's generator | AC, T |

**What the capacity counts.** `capacity_eq_heat_above_free_energy`: for `β > 0`, `k_B = 1`, `T = 1/β`, `T ⟨K_β⟩_σ = ⟨H⟩_σ − F_β` with `F_β = −T ln Z(β)`: the energy of the crossing end above the cut's free energy. The zero is the one the cut's own state fixes (`K = −ln ρ` has no free constant, T's `partition_eq_one`); no external zero of energy is used. `capacity_eq_lostCapacity`, `capacity_bits_at_temperature`: that energy's lost capacity in AC's sense (`lostCapacity`, a supremum over every record the outside could keep) is `⟨K_β⟩_σ / ln 2` bits. At `β = 0` there is no finite temperature (the unfolded state has one eigenvalue, so `kms_iff` fixes no period: the hot side has change and no clock), but the capacity in bits, `⟨K_0⟩_σ/ln 2 = log₂ |S|`, does not involve `T` (`capacity_eq_lostCapacity` holds at every `k_B, T > 0`).

**Mismatch with AC's quantum ledger, stated exactly.** AC's `qHeat` prices a crossing that changes the state of a fixed cut from `ρ` to `σ`, from the reference's mean (`⟨K_ρ⟩_σ − ⟨K_ρ⟩_ρ`); at the unfolded reference it is `0` for every `σ` (`quantumCapacity_of_not_canTakeHeat`). Here a crossing does not change the state of what stays outside (the staying end's state is `σ` before and after: `outside_kraus_blind`); it removes the partner, and the outside's entropy rises from the pair's `0` to `S(σ)`. The first law then applies in its absolute form (`relEnt_eq`: `S(σ) = ⟨K_ρ⟩_σ − D(σ ‖ ρ)`), and the capacity is the modular energy of what left. The two ledgers carry the same deficit `D(σ ‖ ρ)` (`capacity_sub_qBits` is the same identity with both sides shifted by `S(ρ)`); they price different events, a change of state of a fixed cut and the loss of a partner, and they are compatible as two cases of one first law.

### (b) The chain, per crossing

| Result | Statement | Status |
| --- | --- | --- |
| `modEnergy_unfolded`, `entropy_unfolded` | The unfolded generator is the constant `ln |S|`: every state has modular energy `ln |S|` measured by it; `S(ρ₀) = ln |S|`. | THEOREM |
| `forced_eq_entropy_add_info`, `forced_eq_entropy_add_info'` | **`ln |S| = S(σ) + D(σ ‖ ρ₀) = S(σ) + I(σ)`**. | THEOREM |
| `entropy_le_forced`, `entropy_eq_forced_iff` | `S(σ) ≤ ln |S|`, equality exactly when `σ = ρ₀` (the link is maximally entangled). COMPARISON: the maximum of von Neumann entropy. | THEOREM |
| `capacity_eq_entropy_add_relEnt` | **`⟨K_β⟩_σ = S(σ) + D(σ ‖ ρ_β)`** (section T's first law). | THEOREM |
| `entropy_le_capacity`, `capacity_eq_entropy_iff`, `capacity_nonneg` | `S(σ) ≤ ⟨K_β⟩_σ`, equality exactly when `σ = ρ_β`. | THEOREM |
| `forced_sub_capacity` | `ln |S| − ⟨K_β⟩_σ = D(σ ‖ ρ₀) − D(σ ‖ ρ_β)`. | THEOREM |
| `capacity_unfolded` | At `β = 0`: **capacity = forced** for every crossing state. | THEOREM |
| `forced_sub_capacity_equilibrium` | For crossings in the cut's own state: forced − capacity `= I(ρ_β) ≥ 0`, zero exactly when `β = 0` or `E` is constant (`info_eq_zero_iff`). | THEOREM |
| `all_three_eq_iff` | Forced = capacity = entropy exactly when `σ = ρ₀` and `ρ_β = ρ₀`. | THEOREM |
| `basisLink`, `basisEnd_entropy`, `forced_gt_entropy` | A product link `|c⟩|c⟩` adds entropy `0` and forces `ln |S| > 0` (for `|S| ≥ 2`): forced > entropy strictly. | THEOREM (witness) |
| `capacity_gt_forced`, `capacity_lt_forced` | Two levels, energies `0, 1`, any `β > 0`: the excited product link has capacity `ln (1 + e^β) > ln 2`; the ground one `ln (1 + e^{−β}) < ln 2`. Forced and capacity have no fixed order. | THEOREM (witnesses) |
| `label_entropy_chain` | A record that reads the crossing end in a basis sees labels of entropy `S(Pσ)`, and `S(σ) ≤ S(Pσ) ≤ ln |S|`, the first gap exactly `D(σ ‖ Pσ)`, zero exactly when `σ` is block-diagonal for the reading. P's count is the count of contents; the weighted floor (E's referee objection 2, `RecordHistory.heat_ge`) lies between it and the cut's entropy. | THEOREM |

The full chain, with its equality cases: `forced = S + I ≥ S`, `capacity_β = S + D(σ‖ρ_β) ≥ S`, `capacity₀ = forced`; strictness of `forced > S` by the product link, of `capacity_β > S` whenever `σ ≠ ρ_β`; `forced` and `capacity_β` unordered for `β > 0`.

### (c) The history

| Result | Statement | Status |
| --- | --- | --- |
| `outside_entropy`, `entropyNats_zero`, `entropyNats_mono` | The cut's entropy at stage `t` is `Σ_{crossed} E(ψ_l)`; `0` before anything crosses; never decreases (`second_law_of_one_way`). | THEOREM |
| `history_forced` | `forced(t) = S_out(t) + Σ_l D(σ_l ‖ ρ₀)`. | THEOREM |
| `history_capacity` | `capacity_β(t) = S_out(t) + Σ_l D(σ_l ‖ ρ_β)`. | THEOREM |
| `history_unfolded` | `capacity₀(t) = forced(t)`. | THEOREM |
| `history_le` | `S_out ≤ forced`, `S_out ≤ capacity_β`. | THEOREM |
| `maxEnt_iff`, `history_entropy_eq_forced_iff` | `S_out(t) = forced(t)` exactly when every crossed link has entanglement `ln |S|`. | THEOREM |
| `history_capacity_eq_entropy_iff` | `capacity_β(t) = S_out(t)` exactly when every crossed end is in `ρ_β`. | THEOREM |
| `horizon_whole` | Every finite record (memory `M`) that reads what crosses and keeps its latest observation has, by stage `t ≤ N`, count `≥ (S_out(t) + Σ_l I(σ_l))/ln 2 − log₂ |M|`, and `S_out(t) + Σ_l I(σ_l) = capacity₀(t)`. | THEOREM |

### (d) "Not hard enough, except at a horizon" (premise 24)

**Hard enough = the cut cannot undo the exchange.** This is section P's, and it is exact: the description record's count is zero throughout exactly when the cut can undo the step (`registers_iff_cannot_undo`, `desc_count_zero_iff`); every finite record that keeps what crosses a one-way-forever cut is forced (`forced_count_ge`, `horizon_links_count_ge`); for two-way exchange a record with one more slot registers nothing (`twoWay_buffer_count_zero`, `swap_dichotomy`), whatever energy moves. (Z(d) cited `no_exchange_of_injective` for this; that theorem says which modes can exchange at all, not that two-way exchange leaves no record.) So the "except at a horizon" of premise 24 is one-wayness, and no energy enters the condition.

**The energy side.** `threshold_unfolded`: at the unfolded reference the energy that crosses, `k_B T ⟨K_0⟩_σ`, is exactly `k_B T ln 2 × log₂ |S|`, the floor price of the forced bits, for every crossing: the threshold is met at every crossing, with equality. At `β > 0` it need not be: for crossings in the cut's state the forced bits exceed what the crossed energy can pay at the cut's temperature by `I(ρ_β)/ln 2` (`forced_sub_capacity_equilibrium`); the weighted floor `S(Pσ)` lies below the count (`label_entropy_chain`).

**Joined to section X.** `forced_alignment` (THEOREM, under X's NAMED HYPOTHESIS `CoherentSupply` with whole bits, and the condition that the alignment record counts at least what the forced record counts, one step per resolution window): `t |Y| log₂ |S| − log₂ |M|` is at most the window budget `κ (Σ|a_i|)²/(k_B T ln 2)` times the number of the first `t` windows that contain a payable label. `no_hot_horizon_record` (THEOREM): if the bit costs more than the cut can take at full alignment, no such record exists once a link has two states. So a one-way cut forces alignments at a rate fixed by the forced count; it does not make every crossing an alignment. The statement "below the threshold no registration is forced" is **false** as a statement about forcing: forcing depends on one-wayness alone, and what a hot supply does is make the forced record impossible (`no_hot_horizon_record`), not unforced. The identification of X's record with P's (the condition `hjoin`) is not derived; X (f) lists it as NOT SHOWN.

**The same exchange read away from a one-way cut (premise 1).** Covered: a cut that can undo the exchange registers nothing (`region_count_zero`, `twoWay_buffer_count_zero`); a reversible history local to either side keeps the count at `0` while the cut holds entropy `Σ E` (`history_cut_entropy`), and a crossing raises it with nothing registered (`crossing_entropy`); matter and light change it at first order whether or not anything absorbs them (`matter_hasDerivAt`). Clock rates: AB's `StaticRates` makes the lapse a ratio of counts, and `clausius_lapse` gives `ΔN = 4πG N (ρ + tr S)`, so the energy present sets the rate through Einstein's equation. **Missing:** a single model in which a record that is not at a one-way cut has its count rate computed from the exchange's energy. AB's lapse equation needs the field equation, which needs the area statement ((f)); no theorem yet runs from "energy present in the exchange" to "this record's count rate" without it.

### (e) Whose record (premise 6)

| Result | Statement | Status |
| --- | --- | --- |
| `outsideAfter`, `outside_kraus_blind` | For a pure whole with coefficients `C` (rows outside, columns beyond) and any Kraus family `K_b` acting beyond, `Σ_b (C K_bᵀ)(C K_bᵀ)ᴴ = C Cᴴ`: no instrument beyond changes the outside's state. COMPARISON: no-signalling; section Y's `trSys_kraus` is the same fact in the other factor order. | THEOREM |
| `outside_sees_entropy` | At every stage, whatever acts beyond (a record making the forced registrations and paying into a bath there, or nothing), the outside's state is the cut's reduced state and its entropy is `Σ_{crossed} E(ψ_l)`. | THEOREM |

So the forced registrations are not the outside's: the outside's state is the same in the whole where a record beyond made them and in the whole where nothing did. What the forced count is the count of: a record that reads the content at the layer where it crosses and keeps it. **READING (lead's), from premises 6 and 24:** gravity forces the registration where the content crosses (premise 24), the record goes with what crossed, and its count is the inside count that runs on (premise 6). The outside holds two things about it, both proved here: the entropy of the cut (`outside_sees_entropy`) and the registrations it can no longer make (the capacity, `history_unfolded`: equal to the forced count at the unfolded reference). A record kept outside that copied the content before it crossed would be a registration made away from the horizon, which premise 24 says gravity does not force; the model does not exclude it, and it would no longer leave the link entangled with the outside (section AA: a copy is a reversible fold until a holder is lost). Not formalised here.

### (f) Area

| Result | Statement | Status |
| --- | --- | --- |
| `area_routes_gap` | With area `a` per registered bit: `a · capacity_β/ln 2 − a · S_out/ln 2 = a Σ_l D(σ_l ‖ ρ_β)/ln 2`. | THEOREM |
| `area_routes_agree_iff` | The two area statements agree exactly when every crossed end is in the cut's state `ρ_β`. | THEOREM |
| `area_routes_unfolded` | At the unfolded reference the gap is `a Σ_l (ln |S| − E(ψ_l))/ln 2`, and the two agree exactly when every crossed link is maximally entangled. | THEOREM |

What remains of the area statement on each route. AC's route needs `LinksAreCapacity` (links gained = whole bits of lost capacity, to within one link); Z's needs `LinkDeficit` (the link-count area obeys the ball's deficit, with entropy `E` per link). On the history of this section, `capacity₀` counts `log₂ |S|` bits per crossed link and the cut's entropy `E/ln 2`; with one area `a` per bit the two statements are one exactly at maximal entanglement (`area_routes_unfolded`). In Newton's constant (arithmetic of `newtonG_eq` and `einstein_of_capacity_links`, not formalised separately): Z gives `G = a_Z/(4ħE)` with `a_Z` the area per link; AC gives `G = a/(4ħ ln 2)` with `a` the area per bit; they agree when `a_Z = a E/ln 2`, while counting each link's lost capacity gives `a_Z = a log₂ |S|`; the two coincide exactly when `E = ln |S|`. Off maximal entanglement the remaining gap is exactly `Σ_l (ln |S| − E_l)/ln 2` bits, the information the crossings carried. The area statement itself (`LinksAreCapacity` or `LinkDeficit`) remains a NAMED HYPOTHESIS on either route; this section removes the question of which one to name at maximal entanglement and gives the exact price of the choice otherwise. Section AO formalises the Newton-constant arithmetic (`WeakLinks.newtonG_ratio`: `G_capacity/G_entropy = S/(S + D(σ ‖ ρ_β))`, `1` iff `σ = ρ_β`; for a qubit link with Schmidt weights `(1 − λ, λ)` at the unfolded reference `h(λ)/ln 2`, `newtonG_ratio_unfolded`) and works out which branch the premises fix: [§AO](#ao-how-entangled-is-a-link).

### Named hypotheses (AG)

None new. `forced_alignment` and `no_hot_horizon_record` use section X's `CoherentSupply` and `WholeBits`, with the identification of X's record with P's as a condition in the statement (`hjoin`).

### NOT SHOWN (AG)

* That a physical horizon's link state is the maximally entangled one, or that the crossings are in the cut's own state: the equality cases are proved, their realisation is not.
* The identification of X's alignment record with P's forced record (`hjoin`), and that the content crossing at layer `0` is the crossing ends' basis state (the model shares the alphabet `Y → S` and the schedule, `|Y|` per step; the classical inflow and the quantum link state are not one object).
* A model in which a record away from a one-way cut has its count rate computed from the exchange's energy without the field equation ((d)).
* The record of the forced registrations as an object beyond the cut (the READING of (e)); a channel that moves the crossing end beyond and carries its record (section Y's NOT SHOWN, the same object).
* The infinite-dimensional case: links with infinite-dimensional ends have no unfolded state (`ln |S|` is infinite), so the identity `capacity₀ = forced` is a finite-cut statement; what replaces the reference there is open.
* The area statement (`LinksAreCapacity` or `LinkDeficit`) from the premises.

### Referee objections (AG)

1. **`capacity₀ = forced` is the constancy of the unfolded generator** (referee). Yes: `modEnergy_unfolded` is one line. The content is that the unfolded state is the reference the premises fix (folds 1–2), and that with it P's state count and AC's supremum are one number on every crossing, while the cut's entropy is that number less the information carried (`forced_eq_entropy_add_info`), with exact equality cases.
2. **The energy zero is the free energy, not the ground state** (referee). Yes, and it is stated (`capacity_eq_heat_above_free_energy`). The cut's own state fixes `K = −ln ρ` with no free constant; a zero chosen from outside would be an external clock's energy, which the programme does not have.
3. **P's count is a worst case, not an expectation** (referee). Yes. `label_entropy_chain` places the weighted label entropy between the count and the cut's entropy; at maximal entanglement all three are equal.

## AH. Unboundedly many modes: the whole-link equation with its remainder

Lean: `RegistrationHeat/UnboundedModes.lean`. Rung: finite matter sectors along a family whose charge grows without bound, the family being Y's prime cuts (`Config S N`: primes in `S`, occupations up to `N`, energy `Σ n_p log p`). The infinite object is not built. Standard results appear as labelled formalisations or COMPARISON.

**Verdict, plain words first.** AD left the registration-free route needing unboundedly many matter modes. This section takes that rung, and the answer has two parts. (1) The charge is no longer the wall. Along the prime cuts the charge the matter can take on grows as `(N/2) Σ_{p∈S} log p`, and a rest frame boosted to time component `u⁰ ≤ γ` asks at most `γ² Σ|T_ab| + |X|`; so for any finite set of frames there is a member that carries them, with `N` growing as `γ²` (`capacity_cut`, `carries_frames`). Whole-link moves then give Einstein's time–time equation exactly up to a remainder, `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ (τ + 4ħG·D)/coef`, where `τ` is the one-link rounding and `D = D(σ_u‖ρ)` is the relative entropy of the matter's new state from its old (`whole_link_equation`, `einstein_remainder`). (2) The remainder does not go to zero for the prime cuts on the cold side. A small remainder needs the matter's heat capacity to be large against the entanglement moved, and on the cold side (`β > 1`) the prime cuts' partition function is bounded by `ζ(β)` uniformly in `N` and `S`, so their thermal room is bounded. Exactly: for every state and every `1 < β₁ ≤ β`, `β₁ D ≥ (β − β₁) ΔS − β ln ζ(β₁)` (`prime_cold_obstruction`). At `β = 2π` (the reading that the oscillators' parameter is the boost angle), whenever the matter takes at least one qubit link's `ln 2`, `D ≥ ΔS/3` for every prime cut (`two_pi_third`); in the ball the remainder is then at least a third of the signal (`prime_ball_obstruction`). This is an OBSTRUCTION, and it is a statement about which matter sector the route can use: one prime system at a cold-side temperature has too little thermal room for whole links to move at first-order cost. What would remove it: a matter sector whose `ln Z` at hotter temperatures grows without bound, either many independent prime systems in the ball with the links moved per system going to zero, or the matter at `β ≤ 1`, which is the other reading of the unit (§(d)).

### (a) The charge grows without bound (step 1)

`gibbsBoost`: the cut's state at `β = 2πu/ħ` satisfies `ModularIsBoost` with boost charge `B = u H`, `u` the boost charge per unit of `log p` (an action). The modular energy a change moves is `Q = (2π/ħ) Δ⟨B⟩ = β Δ⟨H⟩` (`modEnergy_moved`).

| Result | Statement | Status |
| --- | --- | --- |
| `gibbsBoost`, `boostCharge_gibbsBoost`, `modEnergy_moved` | A cut's state at `β = 2πu/ħ` has `K = (2π/ħ)(uH) + ln Z`; `⟨B⟩_σ = u ⟨H⟩_σ`; `Q = β Δ⟨H⟩`. | THEOREM |
| `energy_le_of_le`, `le_energy_of_le` | Every state's energy lies between the least and the greatest configuration energy (the sharp form of AD's `charge_bound` for a diagonal charge). | THEOREM |
| `reach` | Every energy from the reference `⟨H⟩_β` up to any configuration's energy is reached by a diagonal state (a mixture of the reference and that configuration). | THEOREM |
| `cutEnergy_top`, `cutEnergy_le_top`, `cutEnergy_flip`, `meanE_zero` | The top configuration has energy `N θ(S)`, `θ(S) = Σ_{p∈S} log p`; the reflection `n_p ↦ N − n_p` sends `E` to `N θ(S) − E`; with every configuration equally weighted the mean is `N θ(S)/2`. | THEOREM |
| `meanE_le_half` | For `β ≥ 0`, `⟨H⟩_β ≤ N θ(S)/2` (the mean falls with `β`: `d⟨H⟩/dβ = −Var`). | THEOREM |
| `capacity_cut`, `logSum_ge` | **For `β ≥ 0` the energy the cut can take on above its state is at least `(N/2) θ(S) ≥ (N/2)|S| log 2`**; every value in between is reached; no state exceeds `N θ(S)`. | THEOREM |
| `restFrame_coord_le`, `restFrame_quad_le` | In a rest frame every component is at most `u⁰`, so `|T_ab u^a u^b| ≤ (u⁰)² Σ_ab |T_ab|`. | THEOREM |
| `carries_frames` | If `coef (γ² Σ|T_ab| + |X|) ≤ u (N/2) θ(S)`, every rest frame with `u⁰ ≤ γ` and `T(u,u) + X ≥ 0` has a state of the prime cut whose boost charge moves by exactly `coef (T(u,u) + X)`. | THEOREM |

What "every rest frame" needs. Z's probes (`boostProbe` at parameter `k`) have `u⁰ = (k² + 1)/2k`, so the charge they ask grows as `k²` and a member carries probes up to `k` once `N ≳ coef k² Σ|T_ab| / (2u θ(S))`. No finite member carries all of them unless `T ∝ g` (AD's `finite_charge_forces_vacuum`, restated as `whole_link_finite_vacuum`). So every rest frame needs `N = ∞` or `S` infinite, which is the infinite object of (d); for every finite set of frames, and for every bounded boost, a finite member suffices. Section AM builds the infinite object for states diagonal in the ladder basis: one untruncated mode carries every rest frame (`InfiniteLadder.every_frame`). The negative direction is not needed: in the whole-link class the matter can only take modular energy in (`energy_condition` below), so `T(u,u) + X ≥ 0` is required anyway.

### (b) The whole-link equation with its remainder (step 2)

`WholeLinkBall`: Z's geometry at the centre; links of entanglement `E` and area `a`, with an integer link gain in each rest frame; a link sector starting maximally mixed (the held ends of maximally entangled cut links, AD's `maxEnt_end_scalar`); a faithful matter state with `ModularIsBoost`; and in each rest frame a reversible change of the ball from `ρ_L ⊗ ρ` to `σ_L ⊗ σ_u`.

| Result | Statement | Status |
| --- | --- | --- |
| `SectorIsArea` | The link sector's entropy change is `E` times the link gain: a link whose entanglement has moved into the matter no longer counts toward the area. | NAMED HYPOTHESIS (identifies AD's state reading with Z's graph reading, which AD left NOT SHOWN) |
| `balance`, `matter_first_law` | `ΔS_links + ΔS_matter = 0` exactly (AD's `finite_equilibrium`); `ΔS_matter = (2π/ħ) Δ⟨B⟩ − D(σ_u‖ρ)` exactly (T's `first_law`). | THEOREM |
| `whole_link_equation` | **`E · k = (2π/ħ) Δ⟨B⟩ − D(σ_u‖ρ)`**, `k = −linkGain` the links lost, in every rest frame. | THEOREM under `SectorIsArea` |
| `signs`, `links_only_lost` | `0 ≤ ΔS_matter ≤ (2π/ħ) Δ⟨B⟩`, `ΔS_links ≤ 0`; links can only be lost. | THEOREM |
| `energy_condition` | With `BallModularEnergy`: `T_ab u^a u^b + X ≥ 0` in every rest frame. | THEOREM |
| `einstein_remainder` | Under `SectorIsArea`, `LinkDeficit τ` and `BallModularEnergy` (finite form): **`|(G_ab + λg_ab)u^a u^b − 8πG(T_ab u^a u^b + X)| ≤ (τ + (a/E) D(σ_u‖ρ))/coef`**, `G = a/(4ħE)`, so `a/E = 4ħG`. | THEOREM |
| `einstein_of_uniform_remainder` | If also `D(σ_u‖ρ) ≤ D_max` in every rest frame: `G_ab + Λ g_ab = 8πG T_ab` exactly, `|Λ − (λ + 8πG X)| ≤ (τ + 4ħG D_max)/coef`. | THEOREM |
| `whole_link_finite_vacuum` | For a finite matter sector, `BallModularEnergy` in every rest frame forces `T ∝ g`. | THEOREM (the finite rung, again) |

`einstein_remainder` replaces Z's `Equilibrium` by a theorem with a remainder. The signal is `8πG Δ⟨B⟩ = (a/E) Q` and the remainder is `(a/E) D`, so the relative error of the time–time equation in a frame is exactly `D/Q`, plus the one-link rounding `τ/coef`. `einstein_of_uniform_remainder` is the form the family's limit must supply: the remainder bounded over all rest frames.

### (c) The remainder (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `tilt` | On any cut, the state `p_c (1 + ε(E_c − ⟨H⟩_β))` (where it is a state) raises the energy by `ε Var_β(H)` and has `0 ≤ D ≤ ε² Var_β(H)`. Uses T's `relEnt_le_line`. | THEOREM |
| `tilt_regime` | With `C = β² Var_β(H)` (the heat capacity in nats), for every `Q` in the window `Q (⟨H⟩_β − E_c) ≤ C/β`: a state moves modular energy `Q` with **`0 ≤ D ≤ Q²/C`**, so `D/Q ≤ Q/C`. | THEOREM |
| `entropy_le_hotter` | Every state has `S(σ) ≤ β₁ ⟨H⟩_σ + ln Z(β₁)` for every `β₁`. | THEOREM (Gibbs variational principle) |
| `relEnt_ge` | For energies `≥ 0`, `Z(β) ≥ 1`, every state and every `0 < β₁ ≤ β`: **`β₁ D ≥ (β − β₁) ΔS − β ln Z(β₁)`**. | THEOREM |
| `remainder_needs_room` | If `D ≤ r ΔS`, then `β ln Z(β₁) ≥ (β − β₁ − rβ₁) ΔS` for every `0 < β₁ ≤ β`. | THEOREM |
| `partition_cut_ge_one`, `partition_cut_le_zeta` | Every prime cut has `1 ≤ Z_{S,N}(β)`, and for `β > 1`, `Z_{S,N}(β) ≤ ζ(β)`, uniformly in `N` and `S`. | THEOREM |
| `prime_cold_obstruction` | For every prime cut, every state, `1 < β₁ ≤ β`: **`β₁ D ≥ (β − β₁) ΔS − β ln ζ(β₁)`**. | THEOREM (OBSTRUCTION) |
| `gasPartition_four`, `two_pi_obstruction` | `ζ(4) = π⁴/90`; at `β = 2π`: `4D ≥ (2π − 4) ΔS − 2π ln(π⁴/90)`. | THEOREM |
| `two_pi_third` | At `β = 2π`, every prime cut: **`ΔS ≥ ln 2 ⇒ D ≥ ΔS/3`**. | THEOREM (OBSTRUCTION) |
| `prime_ball_obstruction` | A whole-link ball whose matter is a prime cut at `β = 2π`, links with `E ≥ ln 2`, `k ≥ 1` links lost: `D(σ_u‖ρ) ≥ E k/3`. | THEOREM (OBSTRUCTION) |

The regime. `tilt_regime` says when the remainder is small: the modular energy moved must be small against the heat capacity, `E ≤ Q ≪ C` (the left inequality because at least one whole link moves). `remainder_needs_room` says the same from the other side, with no choice of state: a remainder below a fraction `r` of the entropy moved needs `ln Z(β₁) ≥ (1 − β₁/β − rβ₁/β) ΔS` at every hotter `β₁`. On the cold side the prime cuts have `ln Z(β₁) ≤ ln ζ(β₁)` for every `N` and `S`, a fixed number, so the inequality that fails is `ln ζ(β₁) ≥ (1 − β₁/β − rβ₁/β) E k`: for `k ≥ 1` qubit links at `β = 2π` it fails for every `r < 1/3`. COMPUTATION (`python3`, not in the library): the heat capacity of the prime gas at `β = 2π` is `C ≈ 0.30` nats, below one qubit link's `ln 2 ≈ 0.69`, and the least remainder over all states that take `ln 2` (attained by a Gibbs state, at `β'' ≈ 2.8`) is `D ≈ 0.48`, `D/ΔS ≈ 0.69`; for two links `D/ΔS ≈ 1.16`. The bound `D ≥ ΔS/3` is not sharp; the order is.

Order of limits. For a fixed set of frames (`u⁰ ≤ γ`): first the ball, `coef ≫ a` so that the rounding `τ/coef = a/coef` is small (the ball's deficit spans many links, as in Z); this fixes the signal `Q_u = (2π/ħ) coef (T(u,u) + X)` and the links moved `k_u ≈ Q_u/E`. Then the matter: `N` large enough to carry the frames (`carries_frames`, `N ∝ γ²`) and `C ≫ Q_u` for the remainder (`tilt_regime`). Last, `γ → ∞` for every rest frame, which needs `N → ∞` and, for the remainder, `C → ∞` faster than `γ²`. On the cold side the second step fails: `N, S → ∞` raise the charge without bound but not the thermal room.

What each piece needs to be compatible. The matter's piece (one prime system, cold side) says: for every `1 < β₁ ≤ β`, `ΔS ≤ (β₁/β) Q + ln ζ(β₁)` (`entropy_le_hotter` with `partition_cut_le_zeta`), so each nat of entanglement taken costs at least `β/β₁` nats of modular energy, less a fixed allowance `ln ζ(β₁)`; for large moves the cost approaches `β` nats per nat. Jacobson's piece (the first-order law with `Equilibrium`) says: one nat per nat. They agree only where the matter's `ln Z` at hotter temperatures is large against `E k`. Three ways the pieces could be made compatible, each a statement about the matter sector, none shown: (i) many independent prime systems in the ball, `M` of them, with `k/M → 0` (then `ln Z` and `C` scale with `M`; standard additivity, not formalised here); (ii) the matter at `β ≤ 1`, where `ln Z_{S,N}` is unbounded (Y's `groundWeight_bounded_iff`, CondensationAxis's `partial_products_unbounded`) and the obstruction's bound is empty; (iii) a remainder proportional to the signal, `D_u = c Q_u`, which would rescale `G` by `1 − c`, but the computation shows `D/ΔS` growing with `k` (and `relEnt_ge` bounds it below by `β/β₁ − 1` less a term falling as `1/k`), so the equation would not be linear in `T`.

### (d) The limit object and the unit (step 4)

On the cold side the limit is Y's: for `β > 1`, `Z_{S,N}(β) → Π_{p∈S}(1 − p^{−β})^{−1}` as `N → ∞` (`partition_cut_tendsto`) and `→ ζ(β)` as `S →` all primes (`CondensationAxis.cold_split`); the ground weight stays at least `1/ζ(β)` (`groundWeight_bounded_iff`). The diagonal weights converge to the product over primes of geometric laws, a normalised law on the levels `n` with weight `n^{−β}/ζ(β)`. Its charge is unbounded above (the levels' `log n` are), so it carries every rest frame; its thermal room is bounded by `ln ζ(β₁)`, so `prime_cold_obstruction` holds in the limit as stated. NOT SHOWN: the limit as a state on an operator algebra, and its modular theory.

The unit. `gibbsBoost` ties `β` to the boost charge per unit of `log p`: `β = 2πu/ħ`. Under `ModularIsBoost` the record's flow at parameter `s` is the boost by angle `2πs` (T's `recordFlow_eq_boostFlow`), and Y's `recordFlow_gibbs` makes it the oscillators' flow at parameter `βs`; so one unit of the oscillators' parameter is `2π/β` radians of boost.

* READING A (`u = ħ`): one unit of the oscillators' parameter is one radian of boost (rapidity). Then `β = 2π` (`two_pi_cold`), on the cold side, and the obstruction applies with the numbers above.
* READING B (`u = ħ/2π`): one unit of the oscillators' parameter is one full turn of the record's flow. Then `β = 1` (`unit_turn_transition`), the transition itself, where `ζ` has its pole, the cuts' `ln Z` is unbounded and the obstruction is empty.

Neither reading is derived here. Section AL derives the unit from `BallModularEnergy`: `u = ε₀ ℓ/(d + 1)`, so the two readings are two ball sizes and a ball smaller than `ℓ₁ = (d + 1)ħ/(2π ε₀)` reads its matter on the hot side. COMPARISON (cited, not formalised): Bost and Connes (1995) prove that for `0 < β ≤ 1` the prime system has a unique KMS state and it generates a factor of type III₁; for `β > 1` the extremal KMS states are type I (Gibbs). The local algebras of relativistic quantum fields, whose modular flow is the boost (Bisognano–Wichmann, the source of `ModularIsBoost`), are type III₁. So the side where this section's obstruction is empty is also the side whose algebra has the type the 2π comes from. That is a coincidence of two cited results, not a theorem here.

### (e) What the registration-free route still assumes

| Assumption | Status after AH |
| --- | --- |
| `ModularIsBoost` (the `2π`) | NAMED HYPOTHESIS. For the prime cuts it holds by construction at `β = 2πu/ħ` (`gibbsBoost`). The unit is no longer open: AL derives it from `BallModularEnergy`, `u = ε₀ ℓ/(d + 1)`, `β(ℓ) = 2π ε₀ ℓ/((d + 1)ħ)` (`ball_unit`, `ballUnit_unique`). |
| `BallModularEnergy` | NAMED HYPOTHESIS, now in finite form (the boost charge a finite change moves). As a statement about the family: carried by a finite member for every bounded set of frames (`carries_frames`); for every rest frame only by the infinite object. |
| `LinkDeficit τ` | NAMED HYPOTHESIS (branch `ball-deficit` is proving it for constant-curvature slices). |
| `SectorIsArea` | **Reduced** (section AP): its non-geometric part is a theorem, `E k_eff = Q − D` with `k_eff = −ΔS_links/E` and no hypothesis (`WholeLinkBallExt.kEff_equation`); what remains is `SectorDeficit τ`, the geometry's deficit equals `a · k_eff` (NAMED HYPOTHESIS, implied by `SectorIsArea` + `LinkDeficit τ`). In the swap model `SectorIsArea` holds iff the swapped-in matter was pure, else fails by its entropy `s` (`swap_sectorIsArea_iff`). |
| Product → product reversible changes of the ball | CLASS OF CHANGES (fields of `WholeLinkBall`). Correlated end states: section AP's `SectorBall`, `E k_eff = Q − D − I` with `I ≥ 0` (`kEff_equation`, `mutualInfo_nonneg`). |
| Uniform links, link sector starting maximally mixed | Fields of `WholeLinkBall` (as in Z). |
| `Equilibrium` | **Replaced** by `whole_link_equation` + `einstein_remainder`: a theorem with remainder `D`. |
| `D → 0` | THEOREM on the hot side (AL: `hot_side_room`, `D ≤ rQ`; with whole links `hot_side_whole_links`, `D = Q − Ek ≤ rQ + E`) and for many systems at any `β` (`many_systems`); false for one prime system on the cold side (`prime_cold_obstruction`, `two_pi_third`). A small ball's matter is on the hot side; the hot side and whole links meet only in a window of ball sizes, open iff the first-fold ball holds `≥ K ln 2` quanta `ε₀` (`window_quanta`). Section AM: false in every frame at once for any fixed number of untruncated modes (`D/Q → 1`), and at fixed `Q` true as the number of modes grows (`many_modes`). Section AR: for the integers (the whole prime system) against a reference at `β₀ > 1`, `D/Q → 1 − 1/β₀` exactly (`ratio_tendsto`, `remainder_ge`); it vanishes only as `β₀ → 1` (`fraction_iff`), and the coupling becomes `G/β₀` (`coupling_tendsto`). |

### Named hypotheses (AH)

`SectorIsArea` (new); `LinkDeficit τ` and the finite form of `BallModularEnergy` (as in Z, restated on `WholeLinkBall`); `ModularIsBoost` (a field).

### NOT SHOWN (AH)

* ~~`SectorIsArea` from the exchange model (the link sector's marginal against the links the boundary cuts).~~ Section AP: a theorem in the swap model iff the swapped-in state is pure; in general reduced to `SectorDeficit τ`.
* ~~A matter sector in which the remainder vanishes: many independent prime systems with `k/M → 0`, or the matter at `β ≤ 1`; the heat capacity of the prime cuts at `β ≤ 1` growing with `N` and `S`.~~ Done in AL (`many_systems`, `hot_side_room`, `varE_cut_ge`).
* ~~The unit `u` (READING A against READING B).~~ Done in AL: `u` is fixed by `BallModularEnergy`; the two readings are two ball sizes (`ball_unit`, `hot_iff_small`).
* The infinite object as an operator algebra; its modular flow. (Its diagonal states are built in section AM; there, with this section's ball, a finite link sector forces `G + λg ∝ g` under `SectorIsArea` and `LinkDeficit τ`, `InfiniteLadder.WholeLinkBall.curvature_vacuum_finite_links`, so the hypotheses of `einstein_of_uniform_remainder` leave vacuum on both sides.)
* ~~Changes that pass through correlated states of the two sectors.~~ Section AP (d): the mutual information enters as a second one-sided remainder.

### Referee objections (AH)

1. **The obstruction is an artefact of one prime system; real matter in a ball has many modes** (referee). Partly. The theorem is stated for the prime cuts as Y builds them, one oscillator per prime; `relEnt_ge` holds for any cut and says exactly what more modes must supply: `ln Z` at hotter temperatures of the order of the entanglement moved. Whether premise 4's whole puts one prime system or many in a ball is not derived.
2. **Jacobson's argument is first order, so `D` is second order and drops out** (referee). At first order along a line, yes (T's `relEnt_div_tendsto`). Whole links are not a line: the smallest move is one link's `E`, and `D/Q` is small only when `E ≪ C`. For one prime system at `β = 2π`, `C ≈ 0.30 < ln 2`.
3. *My view.* The finite equation `E k = Q − D` is the content of the route, and it says the matter must be a good heat bath for whole links: a system whose temperature barely moves when it absorbs one link. The prime gas on the cold side is a poor one, because its cold-side state is nearly the ground state. Which side of the first fold a ball's matter sits on is now the question the route turns on.

## AK. The time–time equation from link counts, with matter

Lean: `RegistrationHeat/LinkHamiltonian.lean` (the static observer's frame for AF's metric, `hG00` of AE discharged, the link route in one frame, the Hamiltonian constraint as a link statement, the Einstein static universe against the link route, other rest frames). Symbols: `a_link` is the area per link of section Z (`B.a`); `a` is the radius of the Einstein static universe; `α = 8πG`, `G = a_link/(4ħE)`; `coef = 4πℓ⁴/15`; `tol = 2τ + (6π/5)(K² + K'²)ℓ⁶` (AE); `ε = tol/coef`.

**Verdict, plain words first.** AE's time–time equation carried `G₀₀ = 3K` as a COMPARISON because the static metric over a constant-curvature slice was not in the library. AF built it. In the frame of a record at rest (`e₀ = ∂₀/N`, `eᵢ = e^{−V}∂ᵢ`) AF's Einstein tensor has `G(e₀, e₀) = ½ R[h]` for every lapse at every point (`frameEin_00`), so `G(e₀, e₀) = 3K` wherever the link-counted slice has `R[h] = 6K` (`G00_of_slice`): everywhere in the Einstein static universe (`K = 1/a²`), and at any point whose slice has the constant-curvature 2-jet, for every `K` (`scalarH_of_jet`, witness `jetV_jet`). `hG00` is now a theorem for this family (`time_time_static`). The link route itself needs no Einstein tensor: in any frame in which the ball's boundary links count spheres of the slice `K`, `BallModularEnergy` and stationarity give `|3K − 3K' − α(T(u, u) + X)| ≤ ε` (`sphere_frame_bound`). In the static frame `T(e₀, e₀)` is the energy density `ρ` the record at rest reads (`frameT_00`), so the statement is AF's Hamiltonian constraint `R[h] = 2αρ + 2Λ`, with `Λ = 3K' + αX`, to within the link granularity, and with `R[h]` the curvature of the link-counted metric (`hamiltonian_from_links`). The library now holds a case with matter: in the Einstein static universe, with dust `ρ₀ > 0`, the link route reads `|3/a² − 3K' − α(ρ₀ + X)| ≤ ε` at every point (`esu_time_time`). Against AF's exact solution (`αρ₀ = 2/a²`, `Λ = 1/a²`) it fixes exactly one combination, `3K' + αX = Λ` to within `ε`, and leaves the reference curvature `K'` and the modular constant `X` separately free (`esu_link_lambda`). With the count ratio's equation added (uniform `N`, AF's `LapseEqH`) the two together fix `αρ₀` and `Λ` separately, to AF's values, within `2ε/3` and `ε/3` (`esu_links_and_counts`). In a boosted rest frame the Einstein static universe has `G(u, u) = 3/a² + (2/a²)Σᵢuᵢ²` (`esu_every_frame`): a boosted frame's ball is not a constant-curvature ball, and if its links counted spheres of the round slice the matter would be forced to `(2/a²)Σᵢuᵢ² ≤ 2ε` (`esu_boosted_counts`). So the link route now derives one of the static system's equations, the Hamiltonian constraint, in one frame; the lapse equation and the trace-free equation are still read off Einstein's equation.

### What each piece is

* **The ball's boundary (premise 18).** Exchange that leaves no record, counted in links, area `a_link` per link (sections R, W, Z). `SphereCountedIn K τ e₀`: the links crossing the static frame's ball number the area of a geodesic sphere of the slice of curvature `K` over `a_link`, to within `τ/a_link`.
* **The record at rest (premises 1, 6).** It counts at ratio `N = e^U` to a reference count (AB's `StaticRates`). Its frame is the static observer's orthonormal frame (`frame`, `frame_metric`: the metric there is `η`). The energy density it reads is `ρ = T₀₀/N² = T(e₀, e₀)` (`frameT_00`).
* **The matter (premises 1, 16).** Energy tied up in the 3+1 mode curves the main mode, and all energy gravitates, registered or not: it enters only through `T(e₀, e₀)` and its modular energy (`BallModularEnergy`), whose first-order entropy change needs no registration (`ModularIsBoost`, a field of `ExchangeBall`; `matter_hasDerivAt`).
* **The slice (premises 16, 18).** `h = e^{2V}δ` read off the link counts (`ConformalLinks`, `V_of_links`); its curvature `R[h]` is the library's scalar curvature of `−(dx⁰)² + h` (`scalarH_eq`).

### (a) The static observer's frame; `hG00` discharged (step 1)

| Result | Statement | Status |
| --- | --- | --- |
| `scale`, `frame`, `frame_metric` | Components in `e₀ = ∂₀/N`, `eᵢ = e^{−V}∂ᵢ`; in it `confStatic U V` is `η` at every point. | Definition; THEOREM |
| `frameEin`, `frameT`, `frameEin_00`, `frameT_00` | `G(e₀, e₀) = ½ R[h]` for every lapse `N = e^U` (no condition on `∇N`), at every point; `T(e₀, e₀) = ρ`. | THEOREM |
| `SliceJet`, `scalarH_of_jet`, `jetV`, `jetV_jet` | The 2-jet of `e^V = (1 + K|x|²/4)^{−1}` at `p` (`V = 0`, `∇V = 0`, `∂ᵢ∂ⱼV = −(K/2)δᵢⱼ`) gives `R[h] = n(n − 1)K`; `V = −(K/4)|x|²` has that jet at `0` for every `K`. | Definition; THEOREM |
| `esu_scalarH_six`, `esu_G00` | Einstein static universe: `R[h] = 6/a²`, `G(e₀, e₀) = 3/a²` at every point. | THEOREM |
| `G00_of_slice` | `R[h] = 6K ⇒ G(e₀, e₀) = 3K`. | THEOREM |
| `time_time_static` | AE's `time_time_within_links` with `hG00` replaced by `B.einstein = frameEin U V p` and `R[h] = 6K`: `|3K − 3K' − α(T₀₀ + X)| ≤ ε`. | THEOREM |

### (b) The link route in one frame

| Result | Statement | Status |
| --- | --- | --- |
| `deltaA_balance` | `BallModularEnergy` and stationarity in frame `u` ⇒ `δA(u) = −α·coef·(T(u, u) + X)`. | THEOREM |
| `sphere_frame_bound` | Sphere counts of slice `K` in frame `u` (reference `K'`), with the two above ⇒ `|3K − 3K' − α(T(u, u) + X)| ≤ ε`. No Einstein tensor enters. | THEOREM |

### (c) The Hamiltonian constraint as a link statement (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `hamiltonian_from_links` | On `ConformalLinks`, at a point whose link-counted slice has `R[h] = 6K`, with `B.stress = frameT U V T p`: `V = ½ log N_μ(e₀)` and `|R[h] − 2αρ − 2(3K' + αX)| ≤ 2ε`. | THEOREM |
| `links_meet_einstein` | If AF's Einstein equation also holds at `p` with `Λ`, then `|Λ − (3K' + αX)| ≤ ε`. | THEOREM |

**The energy density at a point is fixed by the link counts of small spheres about it**, to within `ε`: `αρ` is within `ε` of `3K − (3K' + αX)`, where `K` is the curvature whose spheres the static frame's ball cuts, and `6K` is the curvature of the link-counted slice. Hypotheses, exactly: `ConformalLinks` (AF; isotropic links with count `e^{2V}`, `StaticRates` at `N = e^U`); `R[h] = 6K` at the point (a theorem for the two families of (a)); `SphereCountedIn K τ e₀` and `ReferenceCounted K' τ` (AE's `SpheresCounted` in the static frame only); `BallModularEnergy` and `Equilibrium` in the static frame only (as the frame's equations `hM`, `hEq`); `ModularIsBoost` (a field of `ExchangeBall`); `16|K|ℓ², 16|K'|ℓ² ≤ 1`; and that the exchange ball's matter is `T` in the static observer's frame (`hT`).

### (d) The Einstein static universe (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `esuT`, `esu_frameT_00` | Dust at rest of density `ρ₀`, `N = 1`, `h` the round 3-sphere of radius `a`; `T(e₀, e₀) = ρ₀`. | Definition; THEOREM |
| `esu_einstein_three` | AF's `esu_einstein` at `n = 3`: `αρ₀ = 2/a²` ⇒ Einstein at every point with `Λ = 1/a²`. | THEOREM (witness) |
| `esu_time_time` | **Capstone with matter.** Link route in the static frame, at any point: `|3/a² − 3K' − α(ρ₀ + X)| ≤ ε`, `ρ₀` free. | THEOREM |
| `esu_link_lambda` | With `αρ₀ = 2/a²`: Einstein holds with `Λ = 1/a²`, and `|1/a² − (3K' + αX)| ≤ ε`. | THEOREM |
| `lapH_one`, `esu_links_and_counts` | `ρ₀` free; link route plus the count ratio's equation `LapseEqH` (here `N = 1`: `αρ₀ = 2Λ`) with `Λ = 3K' + αX` ⇒ `|αρ₀ − 2/a²| ≤ 2ε/3`, `|Λ − 1/a²| ≤ ε/3`. | THEOREM |

**What the link route fixes, against AF's exact solution.** The link route fixes `3K − αρ₀ − (3K' + αX)` to within `ε`. With `αρ₀ = 2/a²` (AF) it says `3K' + αX = 1/a² = Λ_AF` to within `ε`: the reference slice's curvature and the modular constant enter only as the sum `3K' + αX`, which is the cosmological term; neither is fixed alone, and the comparison does not choose between them. Matching is exact: AF's `Λ = (n − 1)(n − 2)/(2a²)` at `n = 3` is `1/a²`, and `3K − αρ₀ = 3/a² − 2/a²` is that `Λ`. No mismatch. The split between `ρ₀` and `Λ` is not made by the links: the link statement holds for every pair with the same `3K − αρ₀ − Λ`. It is made by the count ratio's equation (with `N` uniform, `αρ₀ = 2Λ`, AF's `uniform_dust_needs_lambda`), and `esu_links_and_counts` proves that the two together give AF's values.

**How tight** (arithmetic of the proved bound, not a theorem). With `K' = 0`, `τ = a_link`, AE's optimum over `ℓ` gives `ε_min = 3K (1215 a_link K/(32π))^{1/3}`, so `|αρ₀ − 2K|/(2K) ≤ ε_min/(3K) = (1215 a_link/(32π a²))^{1/3} ≈ (12.1 a_link/a²)^{1/3}`: the energy density is fixed by the link counts to a relative precision set by the area per link over the square of the universe's radius.

### (e) Other frames (step 4)

| Result | Statement | Status |
| --- | --- | --- |
| `two_frames` | Sphere counts of one slice `K` in two rest frames `u`, `v` ⇒ `|α(T(u, u) − T(v, v))| ≤ 2ε`. | THEOREM |
| `frameT_fluid`, `einC_lam`, `frameEin_of_einstein` | Fluid at rest in the frame: `T = diag(ρ, P, …, P)`; where Einstein holds, `G = αT − Λη` in the frame. | THEOREM |
| `quad_dust`, `restFrame_spatial` | `T(u, u) = ρ₀(u⁰)²` for dust; `(u⁰)² − 1 = Σᵢuᵢ²` for a rest frame. | THEOREM |
| `esu_every_frame` | Einstein static universe, every point, every rest frame `u`: `G(u, u) = 3/a² + (2/a²)Σᵢuᵢ²`, `T(u, u) = ρ₀(u⁰)²`, and `G(u, u) − λ − α(T(u, u) + X) = 1/a² − (λ + αX)`. | THEOREM |
| `esu_boosted_counts` | Round-slice sphere counts in the static frame and in `u` ⇒ `(2/a²)Σᵢuᵢ² ≤ 2ε`. | THEOREM |

**What boosted frames would need.** Jacobson's argument takes the frame equation in every rest frame and so gets the whole tensor. In the Einstein static universe every frame's equation holds at once exactly when `λ + αX = 1/a²` (`esu_every_frame`): the frame equations are not in conflict. What is missing is the deficit: in a frame `u` the ball's links must fall short by `coef·(G(u, u) − λ)` with `G(u, u) = 3/a² + (2/a²)Σᵢuᵢ²`, and the ball orthogonal to a boosted `u` is not a ball of a constant-curvature slice with vanishing extrinsic curvature: its intrinsic curvature and its extrinsic curvature together give `2G(u, u)` (Gauss's equation; COMPARISON). AE's deficit is proved only for constant-curvature slices with no extrinsic curvature, so in a boosted frame the sphere count that would give `G(u, u)` is NOT SHOWN; it needs AE(e)'s general deficit (normal coordinates, a surface measure) with the extrinsic term. `esu_boosted_counts` states the mismatch exactly: counting spheres of the round slice in a boosted frame is compatible with the dust only for boosts with `Σᵢuᵢ² ≤ a²ε`. For the pieces to be compatible in every frame, the link statement in frame `u` must be about the ball of `u`'s own slice, not the round slice.

**What AF's lapse equation supplies instead.** In place of the other frames, the static system has its own decomposition (`einstein_iff_split`): (i) the Hamiltonian constraint, (ii) the lapse equation `(n − 1)Δ_hN = N(α((n − 2)ρ + tr S) − 2Λ)`, the trace of the space–space equation written for the count ratio, (iii) no momentum, (iv) the trace-free space–space equation. For matter at rest (iii) holds identically (`frameT_fluid`). So "Hamiltonian constraint + lapse equation + trace-free condition" is the full static system for matter at rest; with momentum, (iii) is a fourth condition.

| Equation | Ontology's objects | Derivation |
| --- | --- | --- |
| (i) Hamiltonian constraint | `h` from link counts (W, `ConformalLinks`), `ρ` read by the record at rest | **From the links**, in the static frame, to within `ε`: `hamiltonian_from_links` (needs `SpheresCounted` in that frame, `BallModularEnergy`, stationarity, `ModularIsBoost`). Reached for slices with `R[h] = 6K` whose sphere counts are those of the constant-curvature slice: the Einstein static universe at every point, and a constant-curvature jet at a point. |
| (ii) Lapse equation | `N` the count ratio (`StaticRates`) | **Read off Einstein's equation** (`lapse_equation`). For flat `h`, AB's `clausius_lapse` derives it from Clausius on every null direction, which is equivalent to the field equation (D¹⁴); for curved `h` there is no such route. |
| (iii) No momentum | — | Identically zero for matter at rest. |
| (iv) Trace-free space–space | `N`, `h` | **Read off Einstein's equation** only. It selects Schwarzschild among the vacuum solutions of (i)–(ii) (AF). |

### Inputs (AK)

Premises 1, 6, 16, 18. Named: none new. Used: `SphereCountedIn`, `ReferenceCounted` (AE), `BallModularEnergy` and `Equilibrium` (Z) as single-frame equations, `ModularIsBoost` (T, a field of `ExchangeBall`), `ConformalLinks` (AF), and `LapseEqH` (AF's lapse equation as a stated condition in `esu_links_and_counts`). Definitions: `scale`, `frame`, `frameEin`, `frameT`, `SliceJet`, `jetV`, `α`, `esuT`.

### NOT SHOWN (AK)

* ~~The deficit in a boosted frame of the Einstein static universe, and so the whole tensor from links with matter: (e).~~ Done in AN at second order: each frame's links counted against its own slice (`R_u = 2G(u, u)`, `gauss_scalar`); in the Einstein static universe every frame's equation holds whatever the boost (`esu_sliced_frame`), the whole tensor follows to within an explicit tolerance from ten frames (`einstein_within_window`), and exactly under `SecondOrderCounted` (`esu_every_slice`: `αρ₀ = 2/a²`, `Λ = 1/a²` from the links alone).
* The lapse equation and the trace-free equation from the links or the counts, for curved `h`.
* `SphereCountedIn` from the exchange (AE), and a volume from the exchange (AE mismatch 2).
* A slice that is constant-curvature only to second order at `p` (`SliceJet`) has `R[h] = 6K` there, but its geodesic spheres are those of the constant-curvature slice only to leading order; `SphereCountedIn K` at such a point is a statement about the links that the geometry matches only to that order. In the Einstein static universe the slice is the constant-curvature slice and the statement is exact.

### Referee objections (AK)

1. **"The link route relates `K` to `ρ` and never uses the Einstein tensor"** (referee). Yes (`sphere_frame_bound`). What the frame computation adds is that `3K` is `G(e₀, e₀)` of the metric whose slice the links count (`G00_of_slice`), so the link statement is the Hamiltonian constraint of that metric, not a relation between two named numbers.
2. **"One frame is not Einstein's equation"** (referee). Agreed, and stated: one equation of four (three for matter at rest); (e) says exactly what the other frames need and which of the static equations are still read off the field equation.

## AJ. The 2π: a pattern that continues through the horizon

Lean: `RegistrationHeat/RindlerModes.lean` (the pairing forced by the continuation, the cut's state of finitely many wedge modes, `ModularIsBoost` constructed, the temperature and the boost-angle period as theorems, the prime oscillators as wedge modes, the capstones with `ModularIsBoost` discharged). It uses `Unruh.lean` (`wedgeContinuation_eq`, `bogoliubovRatio_eq`, `rindlerBase`, `schmidtCoeffSq`, `squeezeAmplitude`), section T's `ModularFlow`, section Y's `FoldThermo` (`gibbs`, `modHam_gibbs`, `kms_period_iff`) and section Z's `ExchangeBall`.

**Verdict.** Section T moved the `2π` of `T = ħκ/2π` into the named hypothesis `ModularIsBoost` and said the author would have to state it as a premise. It does not have to be stated: it follows from premise 19 for the patterns of the whole that a horizon reads. At a horizon nothing ends; the whole continues through it. A pattern read at a horizon of surface gravity `κ` with boost frequency `ω/κ` is `x^{iω/κ}` on the near side, and continuing it as one analytic function to the far side (`x ↦ −x`) is half a turn of boost angle, `arg(−1) = π`, which multiplies it by `e^{−πω/κ}`. Proved here, for finitely many such patterns truncated at a finite level: the continuation forces the two sides to be paired level by level with weights `(1 − q) qⁿ`, `q = e^{−2πω/κ}`; the near side's state is the Gibbs state of the boost charge at `β = 2π/ħ`, so `ModularIsBoost` is a **theorem** with one `2π/ħ` for every mode whatever its frequency; and then `T = ħκ/2π` with no named hypothesis beyond the inputs below. One period of the cut's own flow is one full turn of boost angle, `2π`, and that full turn is two half-turns of the continuation (`full_turn_two_half_turns`).

Rungs: §(a) one pattern on its whole ladder, coefficientwise (amplitudes `ψ(m, n)` of `|m⟩_L |n⟩_R`, no operator algebra); §(b)–(f) finitely many patterns, levels `0..N` of each, density matrices on `ℂ^{Levels J N}`.

### Inputs

1. **(i) The pattern** is `x^{iω_j/κ}` on the near side: `WedgeModes` carries `ω_j > 0`, `κ > 0`, `ħ > 0`.
2. **(ii) It continues through the horizon as one analytic function** (premise 19, READING). Its far-side modulus is then `t_j = |(−1)^{iω_j/κ}| = e^{−πω_j/κ}` (`Unruh.bogoliubovRatio_eq`, a theorem of the principal branch).
3. **(iii) The pairing** (`Continued t ψ`, READING of (ii) for the whole's state of the pair): the state is annihilated by the lowering operators of the continued pattern, `a_R − t a_L†` and `a_L − t a_R†`. COMPARISON: Unruh (1976). The step from a field's mode expansion to these two combinations is not formalised; what is formalised is everything after it, including that these two conditions alone force the two-mode squeezed state (`continued_iff`). `Unruh.RindlerModeReading.reduced_is_positive_squeeze`, previously an input, follows from `Continued` up to the sign of each amplitude (`continued_eq_squeeze`).
4. **The truncation.** Levels `0..N` of every mode are kept and the pair weights renormalised over them: `p_N(c) = w(c)/Σ_{c'} w(c')`, `w(c) = Π_j (1 − q_j) q_j^{c_j}` (`truncWeight`). This is the finite rung, not a hypothesis about the whole.

### (a) The continuation forces the pairing

| Result | Statement | Status |
| --- | --- | --- |
| `continued_iff` | `Continued t ψ` exactly when `ψ(m, n) = δ_{mn} tⁿ ψ(0, 0)`: each level on one side is paired with the same level on the other. | THEOREM |
| `continued_weights` | Normalised on the diagonal and with `t² < 1`: `ψ(n, n)² = (1 − t²) t^{2n}`. | THEOREM |
| `continued_rindler` | At `t = |(−1)^{iω/κ}|`: `ψ(n, n)² = (1 − q) qⁿ`, `q = e^{−2πω/κ}` (`rindlerBase`). The base is derived from the continuation. | THEOREM |
| `continued_reduced` | `Σ_n ψ(m, n) ψ(m', n) = δ_{mm'} ψ(m, m)²` on the whole ladder: one side's state is diagonal with these weights. | THEOREM |
| `continued_eq_squeeze` | The weights are the squared amplitudes `Unruh.squeezeAmplitude` at rapidity `artanh t`. | THEOREM |
| `continuedPair_spec` | The continued pair `δ_{mn} √(1 − t²) tⁿ` exists and is normalised. | THEOREM |

### (b) The cut's state and `ModularIsBoost`

| Result | Statement | Status |
| --- | --- | --- |
| `pairWeight_of_continued` | For normalised continued pairs `ψ_j` at `t_j`: `w(c) = Π_j ψ_j(c_j, c_j)²`. | THEOREM |
| `ptrB_pairVec` | The cut's state is one side of the pure truncated pair `Σ_c √p_N(c) |c⟩|c⟩` (partial trace, `KrausConvex.ptrB`). | THEOREM |
| `pairWeight_eq`, `cutState_eq_gibbs` | `w(c) = Π_j (1 − q_j) · e^{−(2π/ħ) B(c)}`, so the cut's state is `FoldThermo.gibbs` of the boost charge `B(c) = Σ_j (ħω_j/κ) c_j` at `β = 2π/ħ`. | THEOREM |
| `modular`, `modHam_cut` | **`ModularIsBoost` constructed**: `K = −ln ρ = (2π/ħ) B + ln Z`, `B = Σ_j (ħω_j/κ) n̂_j` (an action: energy `ħω_j` times the label `1/κ`), with the horizon's `κ`. | THEOREM |

The coefficient `2π/ħ` is the same for every mode and does not depend on `ω_j`, `κ` or `N`: each mode's base is `e^{−(2π/ħ)(ħω_j/κ)}`, and the `ω_j/κ` is the mode's boost charge per quantum over `ħ`. That is the content: the factor is the half-turn squared, and the half-turn is the same for every pattern.

### (c) The temperature with no named hypothesis

| Result | Statement | Status |
| --- | --- | --- |
| `kms_temperature_iff` | One mode at least, `N ≥ 1`: the cut's state is KMS for the boost clock (`properFlow`, boost angle `κt`) at `T > 0` exactly when `T = ħκ/2π` (`k_B = 1`). | THEOREM |
| `unruh_temperature` | For a `HorizonGeometry` with the family's `κ`, `ħ`: every KMS temperature of the cut's state is `ħκ/2π`. Section T's `unruh_temp_of_kms` with `ModularIsBoost` discharged. | THEOREM |
| `properFlow_eq_oscFlow` | The boost clock acts on the cut as each mode turning at its own frequency `ω_j` (`FoldThermo.oscFlow` of `Σ_j ω_j n̂_j`). | THEOREM |

### (d) The fold reading: one period is one full turn

| Result | Statement | Status |
| --- | --- | --- |
| `kms_boost_angle_iff` | In boost angle, the KMS identity at imaginary angle `iθ` holds exactly at `θ = 2π`, for every family. | THEOREM |
| `cutState_eq_freq`, `kms_own_period_iff` | In the modes' own parameter the cut's state is Gibbs at `β = 2π/κ` and its KMS period is exactly `2π/κ`. | THEOREM |
| `one_mode_period` | One mode in its own ladder `n`: Gibbs at `β = 2πω/κ`, KMS period exactly `2πω/κ` (section Y's `kms_period_iff`). | THEOREM |
| `full_turn_two_half_turns` | The boost-angle period is `2 arg(−1)`; `q_j = |(−1)^{iω_j/κ}|² = e^{−2 arg(−1) ω_j/κ}`. | THEOREM |

So the statement section T asked the author for, *one period of the record's time is one full turn, `2π`, of boost angle*, is a theorem for these states. With Y's `fold_is_temperature`: the cut's own flow (its modular flow, built from its state alone) has KMS period `β_j = 2πω_j/κ` in mode `j`'s own ladder, which is `2π` in boost angle for every `j`. **The half-turn, in the ontology's terms** (READING): the continuation carries a pattern from one side of the cut to the other; that passage is half a turn of boost angle. The near side's outside cannot register what is on the far side (premise 6), so the near side's state is mixed, and its mixing is fixed by the continuation: the weight per level is the half-turn's modulus squared, `|(−1)^{iω/κ}|² = e^{−2πω/κ}`. Going through and back, a full turn, returns the pattern to the side it started on; that is the period of the cut's own flow.

### (e) The prime oscillators as wedge modes

`prime_wedge_modes`: the prime oscillators of a finite set `S`, read as wedge modes of a horizon with surface gravity `κ` (`primeModes`: mode `p` at frequency `log p`, boost frequency `log p/κ`), have as cut state section Y's prime cut at `β = 2π/κ`; and the cuts' weights stay bounded below over all finite sets of primes, the whole splitting into prime oscillators (`CondensationAxis.splits_iff`), exactly when `κ < 2π`. THEOREM. So every prime oscillator is a wedge mode for every `κ` (any positive frequency is), and the first fold's condensation point `β = 1` is the surface gravity `κ = 2π` in the units in which the oscillator of `p` turns at `log p`. READING: on the cold side of the fold, `κ < 2π`, the horizon's cut of the prime oscillators has a limit over all primes; on the hot side it has none.

### (f) The capstones with `ModularIsBoost` discharged

| Result | Statement | Status |
| --- | --- | --- |
| `heat_is_boost` | Section AC's `qHeat_boost` for the cut: at `T = ħκ/2π` the heat of a crossing is `κ δ⟨B⟩`. | THEOREM |
| `bits` | Section T's `bits_first_law` for the cut: bits gained `= (2π/ln 2) δ⟨B⟩/ħ − D(σ ‖ ρ)/ln 2`. | THEOREM |
| `ModeBall.toExchangeBall` | Section Z's `ExchangeBall` with its matter sector these modes; `ρ`, `faithful`, `modular` constructed, not fields. | THEOREM (construction) |
| `ModeBall.deltaS_matter_modes` | `δS_matter = (2π/κ) Σ_c Re δ_cc Σ_j ω_j c_j`: `2π/κ` times the frequency the perturbation adds. | THEOREM |
| `ModeBall.einstein_eq`, `einstein_eq_within` | Z's `einstein_without_registration` and `einstein_within_links` for this ball. Remaining hypotheses: `ExactLinkDeficit` (or `LinkDeficit τ`), `BallModularEnergy`, `Equilibrium`. AX's `ModeBall.einstein_eq_conformal`, `einstein_eq_within_conformal` replace `BallModularEnergy` by `ConformalCharge` with a density of constant gradient and `X = 0`. | THEOREM |
| `boostCharge_mem` | Every state of the cut has `0 ≤ ⟨B⟩ ≤ B_max = (ħN/κ) Σ_j ω_j`. | THEOREM |
| `finite_charge_vacuum` | Section AD's obstruction for the family, quantitative: if finite changes carry the ball's modular energy in every rest frame, `|T_ab u^a u^b + X| ≤ B_max/coef` in every rest frame and `T_ab ∝ g_ab`. | THEOREM (OBSTRUCTION at the finite rung) |

The bound `B_max` grows linearly in the truncation level `N` and in the summed frequencies `Σ_j ω_j` (so linearly in the number of modes at bounded frequency). AD's generic `charge_bound` sums `|B(c)|` over all `(N + 1)^m` configurations and is far larger; the sharp bound here is the top level of every mode.

### Mismatches, stated exactly

1. **This piece and section Z's ball.** The boost charge constructed here is that of a Rindler wedge (a planar horizon with surface gravity `κ`). Z's `BallModularEnergy` (Casini–Huerta–Myers) concerns a ball, whose modular flow is a conformal boost. For the two to be one piece, the ball's cut needs the same continuation for the patterns of a ball (the conformal map from the wedge to the ball's causal diamond), and then `BallModularEnergy` is the statement that the ball's charge is the conformal-Killing energy. NOT SHOWN here; `ModeBall` uses the wedge's charge and keeps `BallModularEnergy` as Z's named hypothesis. **Section AX** builds the map (`ConformalBall.wedgeMap`), proves it carries the boost to the ball's flow `ζ̂` and patterns to patterns of the same frequency ratio (`boost_orbit_integral_curve`, `pullback_mode`), and discharges `BallModularEnergy` for this ball under `ConformalCharge` with a density of constant gradient and `X = 0` (`ModeBall.einstein_eq_conformal`, `einstein_eq_within_conformal`).
2. **This piece and section AD at the finite rung.** With `ModularIsBoost` now a theorem for the truncated family, AD's obstruction applies to it (`finite_charge_vacuum`). The two are compatible only on the untruncated ladder, where `B_max → ∞` as `N → ∞`. Section AM builds that ladder for diagonal states: the weights, `ModularIsBoost` in diagonal form (`InfiniteLadder.wedge_modular`) and the first law hold on the whole ladder, and the truncations converge (`cut_entropy_tendsto`, `cut_boost_tendsto`).
3. **This piece and section T's report.** T said `ModularIsBoost` was not statable for the programme's horizon models because none carried a state on the cut with a boost charge. The cut of wedge modes is such a model; the capped Schwarzschild record and the counted records of D‴–D¹⁷ still are not, and nothing here connects their counts to this state.

### Named hypotheses (AJ)

None new. Inputs (ii) and (iii) are READINGS of premise 19, (iii) with the COMPARISON stated; (i) and the truncation are the model. `ModularIsBoost` is discharged for `WedgeModes.cutState` (every `J`, `N`); it remains a named hypothesis wherever the matter sector is not a family of wedge modes.

### NOT SHOWN (AJ)

* **The untruncated mode.** (Diagonal form BUILT in section AM: `InfiniteLadder.wedgeState`, `wedge_modular`, `first_law`, and the truncations converge. What follows remains NOT SHOWN.) The weights are summable on the whole ladder (`Unruh.hasSum_schmidt`, and `continued_reduced` holds there entry by entry), but `DensityMatrix` is finite-dimensional. A `DensityMatrix` on `ℕ` (or on `Levels J ℕ`) needs a positive trace-class operator on `ℓ²` of trace one, its logarithm as an unbounded self-adjoint operator (the boost charge `n̂` is unbounded), and the KMS condition on a dense domain. The truncation's renormalisation `Σ_{n ≤ N} qⁿ → 1/(1 − q)` converges; nothing here takes the operator limit.
* **A field's worth of modes.** Infinitely many modes, `ω` running over a continuum, give a type III algebra with no density matrix (`ModularTime`); section T's infinite-dimensional list (Tomita–Takesaki, Araki relative entropy) applies.
* **A general horizon.** Only the Rindler wedge's continuation `x ↦ −x` is formalised. A Schwarzschild or de Sitter horizon needs its own continuation through the horizon (Kruskal or the static patch), with `κ` its surface gravity.
* **The field step.** That the lowering operators of a field's continued mode are `a_R − t a_L†` and `a_L − t a_R†` (Unruh 1976) is COMPARISON, not formalised.

### Referee objections (AJ)

1. **The `2π` is still put in, now as `arg(−1) = π`** (referee). It is a theorem of the principal branch (`Unruh.arg_neg_real_of_pos`), not a normalisation: the far side of the cut is `x ↦ −x`, and the continuation of `x^{iy}` there is fixed. What is assumed is premise 19's reading (the pattern continues as one analytic function) and the pairing condition (iii).
2. **Truncation breaks the canonical commutation relations** (referee). Yes: on levels `0..N` no pair of operators satisfies `[a, a†] = 1`. The pairing is derived on the whole ladder (§(a)); the truncation is applied to the resulting weights, and every finite-rung statement is about the renormalised weights, not about truncated operators.
3. **KMS for a Gibbs state is a tautology** (referee). Yes, labelled as in section T. The content here is which Gibbs state: that the continuation fixes `β = 2π/ħ` for the boost charge, the same for every mode.

## AI. An exchange that records no direction counts areas as a metric does

Lean: `RegistrationHeat/BlindIsotropy.lean`. Known mathematics is formalised and labelled; the identification of premise 18 with the definition `DirectionBlind` is the one READING.

Premise 18 (author, 19 December 2026): "The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record." Premise 22: "information is produced when the energy gets locked into a certain configuration."

**Verdict, plain words first.** Section W proved that the links of the exchange through a flat surface are the areas of a metric when the distribution of link directions is isotropic, and never when it has finitely many directions; isotropy itself was assumed. It is now replaced by a statement about records. A link count that told one orientation of a surface from another would be energy locked into a configuration, which is information (premise 22), and the spatial exchange leaves none (premise 18). So the counts must give no way to tell one direction from another: some set of linear maps leaves the count unchanged and carries any surface of unit count to any other (`DirectionBlind`). **For an exchange that crosses every surface, "the link counts are a metric's areas" and "the counts record no direction" are the same statement** (`blind_iff_metric`). Isotropy, and W's linear images of it, are cases (`isotropic_blind`, `linear_image_blind`); finitely many directions are never blind and crossing (`finite_links_not_blind`). With time, a quadratic form that records no frame is the Lorentz form up to scale (`lorentz_of_transitive`), and in `2 + 1` an area form that records no frame is the Lorentzian area form up to scale (`area_form_2p1`).

### (a) The classical theorem (THEOREMS; known mathematics)

A count `N` on area vectors in `ℝⁿ`, continuous, `N(c x) = |c| N(x)`, positive off zero (`CountFn`).

| Result | Statement | Status |
| --- | --- | --- |
| `Preserves.det_ne_zero`, `Preserves.abs_det` | A matrix that leaves `N` unchanged is invertible and has `|det A| = 1`: it maps the unit ball `{N ≤ 1}` onto itself, and that ball has finite positive volume (`CountFn.lower`, `unitBall_compact`, `unitBall_volume_pos`). | THEOREM |
| `moment_invariant`, `moment_posDef` | The second-moment matrix `M_ij = ∫_{N ≤ 1} xᵢ xⱼ` is positive definite and `A M Aᵀ = M` for every symmetry `A`. | THEOREM |
| `invariant_form` | Every symmetry preserves the form `M⁻¹`. The average is over the unit ball (Binet), not over a group: no compactness, closure or Haar measure of the symmetry set is assumed. | THEOREM |
| `quadratic_of_transitive`, `euclidean_of_transitive` | **If a set of symmetries of `N` acts transitively on `{N = 1}`, then `N(x)² = xᵀ g x` with `g` positive definite.** | THEOREM |
| `reflect_transitive`, `transitive_of_quadratic` | Converse: for `N² = xᵀ g x`, the `g`-reflection in `x − y` carries `x` to `y` and preserves `N`. | THEOREM |

The finite-group average (`Σ_{A ∈ G} AᵀA`) is not needed: the Binet form covers every symmetry set.

### (b) Joined to W (THEOREMS)

`N = linkCount μ` on `ℝ³`.

| Result | Statement | Status |
| --- | --- | --- |
| `linkCount_smul`, `linkCount_neg`, `linkCount_nonneg`, `linkCount_add_le`, `linkCount_convex` | The link count is absolutely homogeneous, even, nonnegative, subadditive and convex: a seminorm. | THEOREM |
| `integrable_of_pos`, `linkCount_continuous`, `countFn_of_pos` | If the exchange crosses every surface (`N(x) > 0` for `x ≠ 0`), every `|n · x|` is integrable, `N` is continuous, and `N` is a `CountFn`. | THEOREM |
| `DirectionBlind μ` | Some set `G` of matrices leaves `linkCount μ` unchanged and, for any `x, y` with `N(x) = N(y) = 1`, contains an `A` with `A x = y`. | DEFINITION (the READING of premise 18) |
| `blind_quadratic`, `blind_links_metric` | Crossing and blind ⇒ `N²` is a positive-definite quadratic form in the bivector, and a positive-definite metric has as the squared area of every parallelogram its squared link count. **W's metric statement at a point is a theorem.** | THEOREM |
| `metric_links_blind`, `blind_iff_metric` | Conversely a metric's link count is blind (its orthogonal maps, acting on bivectors). So, for an exchange that crosses every surface: **link counts are a metric's areas ⇔ no direction is recorded.** | THEOREM |
| `isotropic_blind`, `linear_image_blind`, `ballDirections_blind` | W's isotropic exchange, its linear images and the ball witness are blind. | THEOREM |
| `finite_links_not_blind` | Finitely many link directions (one positive weight on a nonzero direction) are not both crossing and blind. | THEOREM |
| `single_direction_blind`, `single_direction_not_metric` | The crossing hypothesis is needed: one link direction is blind, crosses no surface containing it, and is no metric's. | THEOREM |
| `blind_field_metric` | Blind and crossing at every point ⇒ a positive-definite metric at every point with the counts as areas, unique there (`metric_of_areas_unique`). | THEOREM |

### (c) A preferred direction is information (premise 22)

| Result | Statement | Status |
| --- | --- | --- |
| `klDiv_ne_zero_of_not_invariant` | If a reference distribution of link directions `ν` is unchanged by every map in `G`, a distribution `μ` that some map in `G` changes has `D(μ ‖ ν) > 0` (Gibbs: `D = 0` iff `μ = ν`, Mathlib's `klDiv_eq_zero_iff`). | THEOREM |
| `relEnt_orbit_nonneg`, `relEnt_orbit_eq_zero_iff` | Finitely many directions, a finite symmetry group `Γ`: the relative entropy of a weighting `p` to its `Γ`-average is `≥ 0`, and **zero exactly when `p` is unchanged by every symmetry**. The information a weighting holds about direction is its relative entropy to what is left once the symmetries are not told apart. | THEOREM |

The continuum orbit version (a measure on the sphere, the symmetry group of a blind count, its invariant average) is NOT SHOWN. A finite group is never transitive on the sphere, so the finite form is about information relative to a finite symmetry, not about blindness itself.

### (d) With time: a form that records no frame

| Result | Statement | Status |
| --- | --- | --- |
| `lorentz_of_transitive` | On `ℝ^{1+k}`, a quadratic form `Q` preserved by a set of matrices that carries the vector at rest to every point of the future unit hyperboloid (every frame) is `Q = −Q(t₀) (−x₀² + Σ xᵢ²)`. No symmetry of `Q`'s matrix is assumed. | THEOREM |
| `mink_boost`, `boost_transitive`, `boost_invariant_form` | In `1 + 1` the boosts preserve the Lorentz form and reach every frame, so a form unchanged by every boost is a multiple of it. | THEOREM |
| `gram_eta3`, `area_form_2p1` | In `2 + 1` the squared area of a 2-plane for `η = diag(−1, 1, 1)` is `b₁₂² − b₀₁² − b₀₂²`: minus the Lorentz form of the bivector with `b₁₂` in the time slot. The unit spacelike planes of one orientation are that form's future sheet. So **an area form (a quadratic form in the bivector) that records no frame, in the sense of being preserved by maps reaching every unit spacelike plane, is `Q(t₀)` times the Lorentzian area form.** | THEOREM |

What "no frame is recorded" adds to "no direction is recorded": W(e) proved the spatial Crofton count of one slice gives no lapse (`static_links_no_lapse`). That count is blind among the slice's directions and not among frames: a boosted cross-section is crossed by the same links as its projection. Frame-blindness of the area form forces the Lorentzian area form (in `2 + 1`), which is exactly the time-tilt law W's mismatch 1 asked for: the count on a tilted cross-section falls with the tilt and reaches zero where the plane turns null. In `3 + 1` the bivector space has six components; a Lorentz-invariant quadratic form on it is a combination of the metric's area form and the Plücker form, and the Plücker form vanishes on 2-planes, so the areas are again fixed up to scale: section AQ proves it (`FrameBlindArea.frameBlind_eta_iff`, `frame_blind_area`) and joins it to the slice (`blind_links_frame_blind`).

### Mismatches between the pieces, stated exactly

1. *Blind in the slice, not among frames.* W's link counts in one slice satisfy `DirectionBlind` and fix the 3-metric; they do not satisfy frame-blindness, and so give no lapse. For W's spatial counts and section AB's lapse (the count ratio of records) to be one account, the exchange must record no frame: its counts on time-tilted surfaces must be preserved by maps reaching every unit spacelike plane, and then (d) gives the Lorentzian area form. Whether the exchange's links have the time spread that makes their tilted counts frame-blind is NOT SHOWN; it is W's mismatch 1, now with the exact condition. Section AQ proves the condition in `3 + 1` and shows it is AB's tilt law (`tiltLaw_iff_frameBlind`).
2. *A blind count is not yet an isotropic distribution.* Blindness is a property of the counts. That a blind count forces the even part of `μ`'s angular distribution to be a linear image of the uniform one is the uniqueness of a zonoid's generating measure (W, NOT SHOWN). The areas need only the counts, so this does not touch the metric's existence.
3. *A count at a point against counts over finite surfaces.* `blind_field_metric` gives a metric at each point and nothing about how it varies; W's `LinkMetricField` asks for a smooth Lorentzian field, and section AE's `SpheresCounted` asks that the links crossing a finite geodesic sphere number its area. For the pieces to fit, the links crossing a finite surface must be the integral over it of the pointwise blind count (the Crofton integral) and the link distribution must vary smoothly. Both are NOT SHOWN, including the flat case of a finite sphere.

### Inputs (AI)

READING: `DirectionBlind` is premise 18 together with premise 22 (a count that singles out directions is a configuration that holds information; the spatial exchange leaves no record). Every theorem also takes the crossing hypothesis `N(x) > 0` for `x ≠ 0`, needed by `single_direction_blind`. No named hypothesis structure is added.

### NOT SHOWN (AI)

* The continuum orbit form of (c).
* That the exchange's counts on time-tilted surfaces are frame-blind (the `3 + 1` area-form statement of (d) is proved in section AQ with frame-blindness as its READING; that the counts are quadratic is derived on spacelike elements from frame-blindness and additivity in section AY).
* Smoothness of the blind metric in the point; the Crofton integral over a finite surface (section AE's `SpheresCounted`), including the flat sphere.
* The zonoid uniqueness that would turn a blind count into a linear image of the uniform distribution of directions.

## AL. A small ball's matter is on the hot side

**22 December 2026:** `HotSide.lean` and `checks/hot_side_window.py` are no longer in the library. The field equation now takes balls that shrink, so it does not ask how much one ball of fixed size can move. The Lean is in commit `57e271a3`.

Lean: `RegistrationHeat/HotSide.lean`. Rung: finite cuts (Y's prime cuts `Config S N`, and `M` copies of one finite system), in AH's whole-link ball. The infinite prime system is not built. COMPUTATION: `checks/hot_side_window.py` (not part of the library).

**Verdict, plain words first.** (1) The unit is not free. The ball's modular flow is its conformal boost; the boost's field `ζ` is fixed by unit surface gravity at the ball's edge, and Z's `BallModularEnergy` coefficient `Ω_{d−2} ℓ^d/(d² − 1)` is exactly `∫_ball ζ^t dV` (`coef_eq_integral`). For matter whose energy `ε₀ H` (`H = Σ n_p log p`, `ε₀` the one dimensionful unit) is spread through the ball, `BallModularEnergy` then forces the boost charge per unit of `H` to be `u = ε₀ coef/V = ε₀ ℓ/(d + 1)` (`ball_unit`, `ballUnit_unique`), so the matter's inverse temperature in the ball's own flow is **`β(ℓ) = 2π ε₀ ℓ/((d + 1) ħ)`**, `2π ε₀ ℓ/(5ħ)` in `d = 4`. It falls to zero with the ball. The first fold, `β = 1`, is a ball of definite radius `ℓ₁ = (d + 1) ħ/(2π ε₀)` (`hot_iff_small`); READING A (`β = 2π`) and READING B (`β = 1`) of AH are two ball sizes, `(d + 1) ħ/ε₀` and `ℓ₁`. (2) On the hot side the room is unbounded: `ln Z`, the heat capacity and the reference energy of the prime cuts all grow as `Σ_{p∈S} 1/p` (`logPartition_cut_ge`, `varE_cut_ge`, `meanE_cut_ge`), and `ln Z_{S,N}(β)` is bounded over all cuts exactly when `β > 1` (`logPartition_bounded_iff`). Every signal `Q` is then moved with remainder `D ≤ r Q` for any `r > 0` (`hot_side_room`), and with exactly `k` whole links, `D = Q − E k ≤ r Q + E` (`hot_side_whole_links`). Many independent systems do the same at any `β` (`many_systems`). (3) The pieces fit only in a window of ball sizes: a ball whose matter is on the hot side and whose signal moves at least `K` whole links exists **exactly when the first-fold ball holds at least `K ln 2` quanta `ε₀` of matter energy**, `q V(ℓ₁)/ε₀ ≥ K E` (`window_quanta`). In that window the relative error of Einstein's time–time equation is at most `2/K + r` (`einstein_relative`, `small_ball_hot_side`). For ordinary matter the window is open only if `ε₀ ≲ (q (ħc)³)^{1/4}`, tens of keV for water; if `ε₀` were a particle rest energy it is shut (CONFLICT, (d)).

### (a) The unit from the ball (step 1)

| Result | Statement | Status |
| --- | --- | --- |
| `ckv_equations` | `ζ^t = (ℓ² − r² − t²)/(2ℓ)`, `ζ^r = −rt/ℓ` satisfy `∂_t ζ^t = ψ`, `∂_r ζ^r = ψ`, `ζ^r = rψ`, `∂_t ζ^r = ∂_r ζ^t` with `ψ = −t/ℓ`: the conformal Killing equations `L_ζ η = 2ψη` for a radial field. | THEOREM (the reduction of `L_ζ η = 2ψη` to these four for `A∂_t + B∂_r` is standard, cited) |
| `ckv_centre_edge` | `ζ = (ℓ/2)∂_t` at the centre; `ζ = 0` on the edge at `t = 0`; `∂_r ζ^t = ∂_t ζ^r = −1` there (unit surface gravity); `0 ≤ ζ^t ≤ ℓ/2` on the ball. | THEOREM |
| `coef_eq_integral`, `ballVol_eq_integral`, `coef_div_vol` | `∫₀^ℓ Ω_{d−2} r^{d−2} ζ^t dr = Ω_{d−2} ℓ^d/(d² − 1)`, Z's coefficient; `V = Ω_{d−2} ℓ^{d−1}/(d − 1)`; `coef/V = ℓ/(d + 1)`. | THEOREM |
| `ball_unit`, `ballUnit_unique` | With `u = ε₀ coef/V`, `gibbsBoost` is `ModularIsBoost` at `β = 2π ε₀ ℓ/((d + 1)ħ)` and every change moves boost charge `coef · (ε₀ Δ⟨H⟩/V)`: `BallModularEnergy`'s form with the change's energy density spread through the ball. No other `u` does. | THEOREM |
| `ballUnit_lt_centre` | Matter held at the centre would give `u = ε₀ ζ^t(0,0) = ε₀ ℓ/2`, i.e. `β = π ε₀ ℓ/ħ`; every radial profile lies between `0` and that; the even spread is strictly below it. | THEOREM |
| `hot_iff_small` | `β(ℓ) ≤ 1 ⇔ ℓ ≤ ℓ₁ = (d + 1) ħ/(2π ε₀)`; `β(ℓ₁) = 1`; `β(ℓ) < ε` for `ℓ < ε ℓ₁`. | THEOREM |

The lead's proposal was `β = π ε₀ ℓ/ħ`, the centre value. That factor disagrees with `BallModularEnergy`, which takes the stress at the centre as the stress throughout the ball, so the matter's energy is `qV` and its boost charge `coef · q`: their ratio is the mean of `ζ^t`, `ℓ/(d + 1)`, not its centre value `ℓ/2` (`2/5` against `1/2` in `d = 4`). CONFLICT of factors, resolved for this route by `BallModularEnergy` (`ballUnit_unique`); the centre value is the upper bound over profiles. Nothing below depends on the factor beyond `ℓ₁`.

What `u` is in the ontology. The ball's own flow (premise 21: its thermodynamics is defined from the inside) reads its matter at a temperature set by the ball's size: `u` is not a constant of nature but the boost charge per unit of the oscillators' energy, and that is the ball's `ζ` averaged over where the energy sits. `ModularIsBoost` and `BallModularEnergy` stay named: what is proved is that once the ball's flow is its conformal boost, the unit follows with no freedom left.

### (b) Hot side: unbounded room (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `relEnt_gibbs_gibbs`, `relEnt_gibbs_le` | `D(ρ_b ‖ ρ_β) = (β − b)⟨H⟩_b + ln Z(β) − ln Z(b) ≤ (β − b)(⟨H⟩_b − ⟨H⟩_β)` for `b ≤ β`. | THEOREM |
| `gibbs_witness` | On any cut, for `0 ≤ Q ≤ β(⟨H⟩_b − ⟨H⟩_β)` a Gibbs state `ρ_{b'}`, `b ≤ b' ≤ β`, moves exactly `Q` with `D ≤ ((β − b)/β) Q`. Unlike AH's `tilt_regime` there is no window. | THEOREM |
| `logPartition_cut_ge` | For `N ≥ 1`, `0 ≤ b ≤ 1`: `ln Z_{S,N}(b) ≥ (1/2) Σ_{p∈S} 1/p`. | THEOREM |
| `varE_cut_ge`, `meanE_cut_ge` | Qubit cut (`N = 1`), `0 ≤ b ≤ 1`: `Var_b(H) ≥ ((ln 2)²/4) Σ 1/p`, so `C = b² Var ≥ b² ((ln 2)²/4) Σ 1/p`; `⟨H⟩_b ≥ (ln 2/2) Σ 1/p`. | THEOREM |
| `exists_recipSum_ge` | `Σ_{p∈S} 1/p` is unbounded over finite `S` (Euler). | THEOREM |
| `logPartition_bounded_iff` | For `β > 0`: `ln Z_{S,N}(β)` bounded over all `S, N` `⇔ β > 1`. | THEOREM |
| `meanE_drop_ge`, `hot_side_room` | For `0 ≤ b ≤ β ≤ 1`: `⟨H⟩_b − ⟨H⟩_β ≥ (β − b)((ln 2)²/4) Σ 1/p`. For `0 < β ≤ 1`, `0 < r ≤ 1`, `Q ≥ 0` there is a qubit prime cut with a state moving exactly `Q` with `0 ≤ D ≤ rQ` (the proof takes any `S` with `Σ_{p∈S} 1/p ≥ 4Q/(rβ²(ln 2)²)`). | THEOREM |
| `exists_entropy_between`, `hot_side_whole_links` | The same with whole links: a state moving exactly `Q`, taking exactly `k` links (`ΔS = E k`), with `D = Q − E k ≤ rQ + E`. | THEOREM |

`logPartition_bounded_iff` is the first fold stated as thermal room: the side where the cuts' room is bounded uniformly is exactly the side where the primes split (Y's `groundWeight_bounded_iff`). The room that removes AH's remainder is the same divergence of `Σ 1/p` that leaves the hot side with no normalisable law on the levels.

### (c) Many systems (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `partition_sum`, `logPartition_sum`, `meanE_sum`, `varE_sum`, `relEnt_gibbs_sum` | For independent parts (`sumEnergy`): `Z = Π Z_j`, and `ln Z`, `⟨H⟩`, `Var` and the Gibbs relative entropy add. The prime cut is such a sum (`cutEnergy_eq_sum`). | THEOREM |
| `logPartition_copies`, `meanE_copies`, `varE_copies`, `relEnt_copies` | `M` copies multiply each by `M`. | THEOREM |
| `varE_pos`, `many_systems` | Any nonconstant finite system, any `β > 0`, `r > 0`, `Q ≥ 0`: for all `M ≥ M₀` a state of `M` copies moves exactly `Q` with `D ≤ rQ`. Modular energy per system `Q/M → 0`. | THEOREM |

AH's escape (i) is a theorem: with `k/M → 0` the remainder vanishes on either side of the first fold. Additivity of `D` is proved for the Gibbs states the witnesses use, not for arbitrary product states.

### (d) The order of limits and the window (step 4)

The signal in a rest frame is `Q(ℓ) = (2π/ħ) coef(ℓ) q`, `q = T(u,u) + X`; whole links moved `k = (Q − D)/E`.

| Result | Statement | Status |
| --- | --- | --- |
| `rounding_relative` | With one link's rounding `τ = a` and `8πG = 2πa/(ħE)`: `a/coef = (E/Q) · 8πG q`. The relative rounding is one over the links the signal moves. | THEOREM |
| `links_stop` | As `ℓ → 0`, `Q(ℓ) < E`: no whole link moves (AD's rounding takes over). | THEOREM |
| `signal_eq_beta_quanta` | `Q(ℓ) = β(ℓ) · (qV(ℓ)/ε₀)`: at the first fold one nat of modular energy is one quantum `ε₀`. | THEOREM |
| `window`, `window_quanta`, `window_four` | `∃ℓ, β(ℓ) ≤ 1 ∧ Q(ℓ)/E ≥ K` `⇔` `Q(ℓ₁)/E ≥ K` `⇔` `qV(ℓ₁)/ε₀ ≥ K E`; in `d = 4`: `15 K E ħ (2πε₀)⁴ ≤ 8π² q (5ħ)⁴`. | THEOREM |
| `remainder_eq` | In the ball, `D(σ_u ‖ ρ) = Q_u − E k` exactly. | THEOREM under `SectorIsArea`, `BallModularEnergy` |
| `einstein_relative` | Under `SectorIsArea`, `LinkDeficit a`, `BallModularEnergy`, with `D ≤ rQ_u`: `|(G + λg)(u,u) − 8πGq| ≤ 8πG q (E/Q_u + r)`. | THEOREM |
| `small_ball_hot_side` | Capstone: if `K ≤ Q(ℓ₁)/E`, there are `ℓ` with `β(ℓ) ≤ 1` and `Q(ℓ)/E ≥ K`, a qubit prime cut and a state moving exactly `Q(ℓ)` with exactly `k` links and `D = Q − E k ≤ (r + 1/K) Q`. With `einstein_relative`, relative error `≤ 2/K + r`. | THEOREM |

Order of limits, explicit. Fix the frames (`u⁰ ≤ γ`). First the ball: `ℓ ≤ ℓ₁` (matter on the hot side) and `Q(ℓ)/E ≥ K` (rounding `≤ 1/K`); this is possible exactly in the window. Then the matter: `S` with `Σ 1/p ≥ 4Q/(rβ(ℓ)²(ln 2)²)` (or `M ≥ M₀` copies) for `D ≤ rQ`, and `N` large for the frames (AH's `carries_frames`, which holds at every `β ≥ 0`). Last `K → ∞`, `r → 0`, `γ → ∞`. As the ball shrinks (`ℓ → 0`) `β → 0` but `Q → 0` and the whole links stop, so the route's small-ball limit is not `ℓ → 0`: it is the window, whose lower edge is set by `K` and whose upper edge is `ℓ₁` (and the small-ball condition `8πG q ℓ² ≪ 1`: at `ℓ₁` with `q` at the window's edge it is `10⁻⁵⁶` for `ε₀ = 1 eV`, `10⁻³⁸` for the proton's rest energy, and of order `1` for the Planck energy).

COMPUTATION (`python3 checks/hot_side_window.py`; `E = ln 2`, `K = 1`): the window is open iff `ε₀ ≤ 1.32 K^{−1/4} (q(ħc)³)^{1/4}`.

| Matter | `q` (J/m³) | largest `ε₀`, `K = 1` | `K = 100` |
| --- | --- | --- | --- |
| cosmic mean density | `7.6×10⁻¹⁰` | `3.3 meV` | `1.0 meV` |
| air | `1.1×10¹⁷` | `11 keV` | `3.5 keV` |
| water | `9.0×10¹⁹` | `60 keV` | `19 keV` |
| white dwarf | `9.0×10²⁵` | `1.9 MeV` | `0.60 MeV` |
| nuclear | `2.1×10³⁴` | `230 MeV` | `74 MeV` |

For `ε₀ = 1 eV`, `ℓ₁ = 0.16 μm` and water's signal at `ℓ₁` moves `1.3×10¹⁹` links. For `ε₀` the electron's rest energy (`ℓ₁ = 3.1×10⁻¹³ m`) water moves `2×10⁻⁴` links at `ℓ₁`; for the proton's (`ℓ₁ = 1.7×10⁻¹⁶ m`) `1.7×10⁻¹⁷`, and even nuclear matter is below the window; for `ε₀` the Planck energy the window needs `q` above the Planck density.

CONFLICT, stated as what each piece needs. The hot-side piece needs the ball no larger than `ℓ₁ = (d + 1)ħ/(2πε₀)`; the whole-link piece needs the ball to move at least one whole link, which at `ℓ₁` is the matter energy in the ball counted in quanta `ε₀` (`window_quanta`). They are compatible exactly when a first-fold ball holds at least `ln 2` quanta. Three ways to make them compatible: (i) `ε₀` at most the matter's own energy scale `(q(ħc)³)^{1/4}` (meV for the cosmic mean, keV for ordinary matter); (ii) the many-systems escape, which needs no hot side: balls larger than `ℓ₁`, cold side, with `M ≫ k` independent oscillator systems per ball (`many_systems`), a statement about how many independent prime systems premise 4's whole puts in a ball; (iii) below the window, the fractional-link regime (AD's rounding `τ = a` dominating), which the whole-link class does not cover. Which `ε₀` the substrate has is not fixed by any premise read here. Section AO takes the link entanglement `E` free: the window is open iff `E ≤ qV(ℓ₁)/(Kε₀)` (`WeakLinks.window_iff_le`), so weak links open it, but with folds 1–2's unfolded state as the horizon's reference one Newton constant on the horizon and ball routes forces `E = ln n` and the conflict stands as `ε₀⁴ ≤ 125 q(ħc)³/(6π²K ln n)` (`window_max_entangled`); (iii) read as an average over balls is refuted (`mean_sub_link`: below one link per ball the mean remainder is the whole mean signal) except for lumped matter, where it is the window at the lump's own density (`lump_quanta`). See [§AO](#ao-how-entangled-is-a-link).

A second mismatch, with premise 1. The room comes with a reference energy: on the hot side `ε₀⟨H⟩_β ≥ ε₀ (ln 2/2) Σ_{p∈S} 1/p` (`meanE_cut_ge`), and for a cut of the size the proof of `hot_side_room` takes (`Σ 1/p ≥ 4Q/(rβ²(ln 2)²)`), with `Q = β qV/ε₀` (`signal_eq_beta_quanta`), that is at least `2qV/(rβ ln 2)`: a reference energy density at least `2/(rβ ln 2)` times the signal's. Premise 1 says all energy gravitates. In the route the reference state enters only through `BallModularEnergy`'s `X`, the constant that `einstein_within_links` puts into the cosmological term. For the two to agree the hot side's reference energy must be vacuum energy (`T ∝ g`) and must be counted in `Λ`; then the room that makes the remainder small shifts `Λ` by at least `8πG · 2q/(rβ ln 2)` in that ball. This is a bound for the witness used here, not shown to be necessary.

### (e) How this sits with the folds (READING)

Folds 1–4 of [ONTOLOGY.md](../ONTOLOGY.md): before the first fold there are no distinguishable states; the first fold is the transition at real coordinate `1`, one symmetric state on the hot side and many on the cold side; the primes separate only on the cold side; the first fold is not durable until the second. Here the real coordinate is the ball's own `β(ℓ)`, so the fold is a ball size: in a ball smaller than `ℓ₁` the ball's own flow reads its matter on the hot side, where the cuts' thermal room has no bound (`logPartition_bounded_iff`) and the cuts' weights have no normalisable limit (Y's `groundWeight_bounded_iff`): the matter is in the one symmetric state, the reference state (settled (d)). The Einstein equation on this route is a small-ball statement, so (READING) gravity is obtained where the ball's matter, read by the ball, has no separate primes and no durable distinction: nothing in it is registered, consistent with Z's gravity without registration. Balls larger than `ℓ₁` read their matter on the cold side, where separate primes exist and AH's obstruction holds for one system. Two cautions. On a finite cut the primes are separate at every `β` (Y's `prob_cut`); the hot-side statements are about `S` growing, and the finite `S` each one uses is explicit. And the identification of the first fold with a ball size uses `ModularIsBoost` and `BallModularEnergy`, both named.

### Named hypotheses (AL)

None new. Uses `ModularIsBoost` (field of `gibbsBoost`), and in the ball `SectorIsArea`, `LinkDeficit a` and `BallModularEnergy` (AH).

### NOT SHOWN (AL)

* That the ball's matter energy is spread through the ball rather than profiled (the factor `ℓ/(d + 1)` against `ℓ/2`), beyond `BallModularEnergy` itself.
* The value of `ε₀`; whether the substrate puts one prime system or many in a ball.
* A lower bound on the reference energy that every small-remainder state needs (only the witness's is computed).
* Additivity of `D` for arbitrary product states (proved for Gibbs states).
* The infinite object on the hot side: Bost–Connes' unique KMS state for `β ≤ 1` as the limit of the cuts.

### Referee objections (AL)

1. **The unit should be a constant; making it depend on the ball is a choice** (referee). It is what `BallModularEnergy` says: the boost charge of the ball's matter is `coef · q`, and `coef/V = ℓ/(d + 1)` is forced (`ballUnit_unique`). A constant `u` would contradict `BallModularEnergy` for every ball but one.
2. **The local temperature of the ball's modular flow at the centre is `ħ/(πℓ)` (Casini–Huerta–Myers), giving the lead's factor** (referee). Yes for a mode at the centre (`ballUnit_lt_centre`); for matter filling the ball the relevant temperature is the one its total boost charge sees.
3. *My view.* The route now closes in a window and the window has a plain meaning: the first-fold ball must hold at least one link's worth of quanta. Whether ordinary matter is in it is a statement about `ε₀`.
## AN. The link deficit in every rest frame

Lean: `Geometry/NormalJet.lean` (the small ball of a slice from its curvature at the centre: only the scalar enters), `Geometry/GaussPoint.lean` (Gauss's equation at a point: the slice of a rest frame has `R[h] = 2 G(u, u)`), `RegistrationHeat/BoostedDeficit.lean` (each frame's links counted against its own slice; the whole tensor with matter; the Einstein static universe in every frame). Symbols as in AK: `α = 8πG`, `G = a_link/(4ħE)`, `coef = 4πℓ⁴/15`, `tol(K, K', τ, ℓ) = 2τ + (6π/5)(K² + K'²)ℓ⁶`. Standard geometry appears as labelled formalisation or COMPARISON.

**Verdict, plain words first.** Each rest frame's ball has its own slice: the one through the point orthogonal to `u` whose second fundamental form vanishes there. Its curvature at the point is the spacetime curvature restricted to it, and its scalar curvature is `R_u = 2 G(u, u)` (`gauss_scalar`, pure tensor algebra). Its small sphere at fixed volume falls short of the flat one by `(4πℓ⁴/15)(R_u/2)` at order `ℓ⁴`, and nothing but `R_u` enters: the trace-free part of the slice's Ricci tensor averages out over the ball (`ball_moment`, `only_scalar`, `jet_deficit`; the ball's second moments are computed from Mathlib's Lebesgue measure). So when each frame's links count spheres of that frame's own slice, the deficit in frame `u` is `coef·(G(u, u) − λ)`, as Jacobson needs, and AK's boosted-frame mismatch is gone: in the Einstein static universe the frame's slice has `R_u = 6/a² + (4/a²) Σᵢ uᵢ²` (`esu_slice`), and every frame's equation is the same statement `|1/a² − (3K' + αX)| ≤ tol/coef`, whatever the boost (`esu_sliced_frame`). The whole tensor with matter then follows in two forms. **Within the window** (balls small against the curvature in the frames used): ten rest frames with `u⁰ ≤ 3` fix every entry of `G_ab + (3K' + αX) η_ab − α T_ab` to within `8 tol(κ, K', τ, ℓ)/coef` (`einstein_within_window`): Einstein's equation, with matter, from link counts, to within the link granularity and the curvature remainder. **Exactly**, through section Z's `einstein_within_links`, if in every rest frame the links count the `ℓ⁴` term of their slice's sphere to within `τ` (`SecondOrderCounted`, `einstein_every_slice`); in the Einstein static universe this fixes `αρ₀ = 2/a²` and `Λ = 1/a²` from the links alone (`esu_every_slice`), where AK needed the count ratio's equation. The mismatch between the two forms is exact and new: the slices' curvatures are bounded over all rest frames **if and only if** `G ∝ η` (`slice_window_bounded_iff`). With matter, a boosted frame's curvature grows like the square of its boost, so at a fixed `ℓ` the frames that Z's exactness argument uses leave the small-ball window; the exact form asks the link count, in those frames, for the `ℓ⁴` term alone.

### What each piece is

* **The ball's boundary (premise 18).** Exchange that leaves no record, counted in links, area `a_link` per link. `SliceCountedIn B R τ u`: the links crossing the ball's boundary in frame `u` number the second-order area of the sphere of a slice of scalar curvature `R` (radius `≤ 2ℓ`, second-order ball of the flat volume) over `a_link`, to within `τ/a_link`. `SecondOrderCounted B P τ`: in every rest frame, the link area is within `τ` of `4πℓ² − coef·(R_u/2)`.
* **The frame (premises 1, 6).** A rest frame `u` is the frame of a record at rest at the point. Its slice is the one orthogonal to `u` with no extrinsic curvature at the point (`hInv`: inverse metric `η + u ⊗ u`).
* **The matter (premises 1, 16).** Energy tied up in the 3+1 mode curves the main mode; all energy gravitates. It enters through `G(u, u)` on the geometric side and `T(u, u)` through `BallModularEnergy`.
* **The point's curvature.** `PointCurvature 4`: a tensor with the two antisymmetries of a Riemann tensor, in a frame in which the metric at the point is `η`; `B.einstein = P.einstein`.

### (a) Step 1: the small ball of a slice from its 2-jet

The slice at its centre in normal coordinates: `h_ij(x) = δ_ij − ⅓ R_ikjl x^k x^l` (`jetMetric`; DEFINITION of the 2-jet with curvature tensor `R_ikjl`; COMPARISON: Riemann normal coordinates). The library has no surface measure on a Riemannian manifold; the volume is the integral of the second-order density over the coordinate ball and the area is its radial derivative (DEFINITION OF THE MODEL, justified by `jetMetric_radial`).

| Result | Statement | Status |
| --- | --- | --- |
| `jetMetric_radial` | `h(x) x = x` exactly: the radial direction is unit and orthogonal to the coordinate spheres (Gauss's lemma for the jet), so the sphere's area is `dV/dr`. | THEOREM |
| `jetMetric_trace`, `det_jet` | `tr h(x) = 3 − ⅓ Ric(x, x)`; `det h(tx) = 1 − ⅓ t² Ric(x, x) + t⁴ c₂ + t⁶ c₃`. | THEOREM |
| `sqrt_one_add_bound`, `sqrt_det_jet` | `0 ≤ 1 + s/2 − √(1+s) ≤ s²/2` (`s ≥ −1`); along every ray `|√det h(tx) − (1 − t² Ric(x, x)/6)| ≤ t⁴(M²/2 + M/2)`, `M = |Ric(x,x)|/3 + |c₂| + |c₃|`: the density to second order is `1 − Ric(x, x)/6`. | THEOREM |
| `ball_volume_real`, `ball_norm_sq` | The Euclidean ball: volume `4πr³/3`, `∫|x|² = 4πr⁵/5` (Mathlib's `volume_ball_fin_three`, `integral_fun_norm_addHaar`). | THEOREM |
| `ball_comp`, `ball_moment_offdiag`, `ball_moment_diag_eq`, `ball_moment` | `∫_{|x|<r} xᵢxⱼ = δᵢⱼ·4πr⁵/15`: reflections and swaps are linear isometries, preserve Lebesgue measure and the ball. | THEOREM (formalisation of the standard moments) |
| `jetVolume_eq`, `jetArea_eq` | `V(r) = (4π/3) r³(1 − R r²/30)`, `A(r) = 4π r²(1 − R r²/18)`, `R = Σ Ric_kk`. | THEOREM |
| `only_scalar` | Two slice curvatures with the same scalar curvature have the same second-order volume and area. The trace-free Ricci tensor drops out. | THEOREM |
| `constCurv`, `scal_constCurv`, `ae_check_area`, `ae_check_volume` | The constant-curvature tensor has `R = 6K`; AE's exact sphere area and ball volume agree with the jet's to `4πK²r⁶/15` and `πK²r⁷/30` (`4|K|r² ≤ 1`). The coefficients `1/18` and `1/30` are AE's `K/3` and `K/5`. | THEOREM |
| `exists_poly_fixed_volume`, `poly_deficit_bound`, `jet_deficit` | For `16|R/6|ℓ² ≤ 1` a radius `r ∈ [0, 2ℓ]` with the flat volume exists, and every such radius gives `|(A(r) − 4πℓ²) + (4πℓ⁴/15)(R/2)| ≤ (6π/5)(R/6)²ℓ⁶`. | THEOREM |

### (b) Step 2: Gauss's equation at the point

| Result | Statement | Status |
| --- | --- | --- |
| `PointCurvature`, `ric`, `einstein`, `hInv`, `sliceScalar` | `Ric_be = η^{ac} R_abce`, `G = Ric − ½(tr_η Ric) η`; the slice orthogonal to `u` has inverse metric `h^{ac} = η^{ac} + u^a u^c`; with no extrinsic curvature at `p` its curvature there is the restricted spacetime curvature (Gauss's equation, COMPARISON), so `R[h](p) = h^{ac} h^{be} R_abce`. | DEFINITION |
| `projected_zero`, `ric_u_u`, `ric_u_u'`, `trace_term` | The four terms of the expansion: `0`, `Ric(u, u)`, `Ric(u, u)`, `tr_η Ric`. | THEOREM |
| `gauss_scalar` | **`R[h](p) = R + 2 Ric(u, u) = 2 G(u, u)`** for every unit timelike `u`; only the two antisymmetries are used. | THEOREM |
| `sliceScalar_static` | For `u = e₀`, `R[h](p) = Σ_{i,j ≥ 1} R_ijij`: the slice's own scalar curvature. | THEOREM |
| `staticSphere`, `staticSphere_einstein`, `staticSphere_slice` | `−dt² +` a round 3-sphere of curvature `k` at a point: `G = 2k s − 3k η` (`G₀₀ = 3k`, `Gᵢⱼ = −k δᵢⱼ`), and `R[h_u] = 6k + 4k Σᵢ uᵢ²`. | THEOREM |
| `esu_point_einstein` | With `k = 1/a²` this is the Einstein tensor the library computes for the Einstein static universe in the static observer's frame (AF's `esu_einstein`, AK's `frameEin`). | THEOREM |

Checks against AK: at `u = e₀`, `gauss_scalar` is `G(e₀, e₀) = ½ R[h]` (`frameEin_00`), and `esu_slice` gives `R[h] = 6/a²` (`esu_scalarH_six`); in a boosted frame it gives `R_u = 2(3/a² + (2/a²)Σᵢuᵢ²)`, twice AK's `esu_every_frame`.

### (c) Step 3: every frame

| Result | Statement | Status |
| --- | --- | --- |
| `SliceCountedIn` | Links in frame `u` count the sphere of a slice of scalar curvature `R`, to within `τ`. | NAMED HYPOTHESIS |
| `slice_deficit_in_frame` | With AE's `ReferenceCounted K' τ`: `|δA(u) + coef·(R/2 − 3K')| ≤ tol(R/6, K', τ, ℓ)`. | THEOREM |
| `frame_equation_sliced` | `B.einstein = P.einstein`, `λ = 3K'`, `u` a rest frame in the window `16|R_u/6|ℓ² ≤ 1`, the frame's links counting its own slice (`R_u = sliceScalar P u`), `BallModularEnergy` and stationarity in that frame: `|G(u, u) − 3K' − α(T(u, u) + X)| ≤ tol(R_u/6, K', τ, ℓ)/coef`. | THEOREM |
| `slice_window_bounded_iff` | `R_u` is bounded over all rest frames iff `G ∝ η`. | THEOREM |
| `probes`, `probes_rest`, `pair_bounds`, `two_bound`, `entries_of_probes` | Ten rest frames (`e₀`, `(5/4)e₀ ± (3/4)eᵢ`, `3e₀ + 2eᵢ + 2eⱼ`): a symmetric form with `|uᵀMu| ≤ ε` on them has every entry at most `8ε`. | THEOREM |
| `einstein_within_window` | **The whole tensor with matter.** If in each probe frame `|R_u/6| ≤ κ`, `16κℓ² ≤ 1`, the links count the frame's own slice, and `BallModularEnergy` and stationarity hold: every entry of `G_ab + (3K' + αX)η_ab − αT_ab` is at most `8 tol(κ, K', τ, ℓ)/coef` in size. | THEOREM |
| `SecondOrderCounted` | In every rest frame the link area is within `τ` of `4πℓ² − coef·(R_u/2)`. | NAMED HYPOTHESIS |
| `secondOrder_of_sliceCounted` | In a frame in the window, `SliceCountedIn` with `τ` gives the second-order statement with `τ + (6π/5)(R_u/6)²ℓ⁶`. | THEOREM |
| `linkDeficit_of_secondOrder` | `SecondOrderCounted P τ` and `ReferenceCounted K' τ` ⇒ `LinkDeficit (2τ + (6π/5)K'²ℓ⁶)`, any matter. | THEOREM |
| `einstein_every_slice` | **Exact.** With `BallModularEnergy` and `Equilibrium`: `G_ab + Λη_ab = 8πG T_ab`, `|Λ − (3K' + αX)| ≤ (2τ + (6π/5)K'²ℓ⁶)/coef`. | THEOREM |

**The two forms, and how they meet AD.** Z's `einstein_within_links` gets an exact tensor equation from a uniform tolerance in every rest frame, using frames boosted without bound (`symm_eq_smul_of_restFrame_bounded`). On the geometric side `slice_window_bounded_iff` says those frames leave the window whenever there is matter: `R_u = 2G(u, u)` grows like `(u⁰)²`, and AE's bound on the frame's remainder, `(6π/5)(R_u/6)²ℓ⁶`, like `(u⁰)⁴`, faster than the `(u⁰)²` the frame equation can absorb. On the matter side AD's `finite_charge_forces_vacuum` says the same frames cannot be followed by a finite matter sector. The two walls are the same wall seen from the two sides of Jacobson's equation, and both are about unbounded boosts. `einstein_within_window` uses ten frames with `u⁰ ≤ 3`; neither wall applies to it (AD's theorem needs the charge equation in every rest frame; here it is used in ten). Its price is the explicit tolerance. The exact form, `einstein_every_slice`, needs `SecondOrderCounted` in every frame and, on the matter side, matter sectors that follow every boost: that is the infinite ladder (AH; premise 4's infinite-dimensional modes), a separate task.

### (d) Step 4: the Einstein static universe in every frame

| Result | Statement | Status |
| --- | --- | --- |
| `esu_slice`, `esu_window_iff` | `R_u = 6/a² + (4/a²)Σᵢuᵢ²`; the frame is in the window iff `16(1/a² + (2/(3a²))Σᵢuᵢ²)ℓ² ≤ 1`. | THEOREM |
| `esu_sliced_frame` | Dust `αρ₀ = 2/a²`: in every rest frame in the window, the frame's own slice count gives `|1/a² − (3K' + αX)| ≤ tol(R_u/6, K', τ, ℓ)/coef`. No condition on the boost. | THEOREM |
| `esu_frameT`, `esu_every_slice` | `ρ₀` free; `SecondOrderCounted` for the static round slice's point curvature, `ReferenceCounted`, `BallModularEnergy`, `Equilibrium` ⇒ **`αρ₀ = 2/a²`**, Einstein with **`Λ = 1/a²`**, and `|1/a² − (3K' + αX)| ≤ (2τ + (6π/5)K'²ℓ⁶)/coef`. | THEOREM |

**AK's mismatch, removed.** AK's `esu_boosted_counts` counted the round slice (`K = 1/a²`) in a boosted frame and found the dust forced to `(2/a²)Σᵢuᵢ² ≤ 2 tol/coef`. With the frame's own slice the count is `R_u/6 = 1/a² + (2/(3a²))Σᵢuᵢ²` and every frame's equation reduces to the static frame's (`esu_sliced_frame`). The Hamiltonian constraint (AK) is the `u = e₀` row of the same statement; the space–space rows come from boosted frames, and in the exact form they split `ρ₀` from `Λ` (`esu_every_slice`), which AK did with the count ratio's equation (`esu_links_and_counts`). The two agree: AF's exact solution has `αρ₀ = 2/a²`, `Λ = 1/a²`.

### (e) Step 5: what is not shown

* **The remainder beyond second order for a general metric.** The volume and area are those of the second-order density over the coordinate ball. `sqrt_det_jet` bounds the density's remainder along rays; its integral over the ball, the cubic terms of a metric that is not exactly quadratic (they average out of the area by parity at this order, standard, not formalised), and the induced surface measure of the coordinate sphere are not formalised. `SliceCountedIn` compares the links with the second-order sphere; for a real slice the comparison carries that remainder too.
* **The `K(p) = 0` slice as a hypersurface.** Its existence (the geodesics orthogonal to `u` at `p`), that its coordinate balls are its geodesic balls, and Gauss's equation itself are not formalised; `sliceScalar` is the scalar of the restricted spacetime curvature, which Gauss's equation identifies with the slice's own when its second fundamental form vanishes at `p`.
* **Which slice a link count sees** (open reading question). Premise 18: "The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record." Premise 24: "Light has no clock rate. It is a non-interacting oscillator in every way except gravity. Gravity does not influence anything hard enough to force a registration, except at an event horizon." The exchange leaves no record and does not carry a clock, so nothing in it picks out a rest frame. The frame enters through the record at rest whose ball is counted. What in the exchange makes the links crossing that record's ball the links of the slice orthogonal to its frame with no extrinsic curvature at the point, rather than of another slice through the point, is not derived. AE's mismatch 2 (a volume from the exchange) is the same question at fixed frame.
* `SecondOrderCounted` in frames outside the window: a statement about links that the frame's slice geometry does not supply at fixed `ℓ` (`slice_window_bounded_iff`).
* The infinite ladder on the matter side: `BallModularEnergy` in every rest frame for an infinite-dimensional matter sector (AD(e), AH).

### Named hypotheses (AN)

`SliceCountedIn` (in the probe frames, or one frame at a time), or `SecondOrderCounted` (every frame, exact route). AE's `ReferenceCounted`, Z's `BallModularEnergy` and `Equilibrium` (or their single-frame forms), `ModularIsBoost` (a field of `ExchangeBall`). Definitions: `PointCurvature`, `sliceScalar`, `jetMetric`, `jetVolume`, `jetArea`, `polyVolume`, `polyArea`, `probes`.

### Referee objections (AN)

1. **"Gauss's equation is assumed"** (referee). Yes: `sliceScalar` is defined as the trace of the restricted curvature, which is the slice's own scalar curvature by Gauss's equation when its second fundamental form vanishes at the point. What is proved is the algebra that turns it into `2G(u, u)`, the only place the spacetime's matter enters the deficit.
2. **"The second-order model is not a metric"** (referee). It is the 2-jet of one in normal coordinates; the statement is about order `ℓ⁴`, where only the 2-jet enters, and that is the order of Jacobson's argument. The window theorems carry the explicit `ℓ⁶` remainder of the model; a real metric's remainder at that order is NOT SHOWN.
3. *My view.* The window form is the honest content: Einstein's equation, the whole tensor with matter, from the counts of links crossing small spheres in ten frames, to a tolerance set by the area per link and the curvature. The exactness of Z's form is a statement about all boosts at once, and both of its walls (finite charge, finite ball) are walls of that statement, not of the link picture.
## AM. The untruncated ladder: one object for every rest frame

**22 December 2026:** `InfiniteLadder.lean` now holds only what the documents cite and what those results need: `entropy_le_log`, `target_spec`, `every_frame`, `ladder_carries_dust` and `symm_vacuum_of_capped_links`. The other results described below (the general Gibbs state, the limits of the truncated cut, products and many modes, `remainder_ratio_tendsto`, `symm_eq_smul_of_restFrame_linear`) are in commit `6e02146f`.

Lean: `RegistrationHeat/InfiniteLadder.lean`. Rung: states diagonal in the ladder basis on a countable set of levels, no truncation (`ℕ` for one mode, `Modes m` for `m` modes). For these, entropy, relative entropy, the Gibbs state, the first law and `ModularIsBoost` are statements about series. Non-diagonal states and the operator algebra are not built. It uses section AJ's `continued_rindler`, `WedgeModes.truncWeight`, `cutState`, `modular`; section AH's `WholeLinkBall`, `restFrame_quad_le`; section AD's `finite_charge_forces_vacuum`; section Z's probes.

**Verdict, plain words first.** The infinite rung removes AD's wall on the matter side and finds it standing in two other places. (1) One untruncated mode is one object that carries the boost charge of every rest frame at once: for every `Q ≥ 0` a state of finite entropy and energy moves modular energy exactly `Q` (`target_spec`), so dust, which no finite sector can carry, is carried (`every_frame`, `ladder_carries_dust`). (2) The remainder is not small, and the brief's expectation that it grows like `log Q` is inverted: `D = Q − ΔS`, and it is the entropy taken, `ΔS`, that grows like `log Q`. One mode holds at most `log(2 + ⟨n⟩) + 1` nats at mean level `⟨n⟩` (`entropy_le_log`), so every state that moves `Q` has `D ≥ Q − log(2 + n̄ + Q/x) − 1` (`remainder_ge`) and `D/Q → 1` (`remainder_ratio_tendsto`). The same holds for any fixed number `m` of modes (`entropy_le_log_modes`: `S ≤ m log(2 + ⟨N⟩/m) + m`). In the whole-link ball the links lost are `E k = ΔS`, so they grow like the logarithm of `T(u,u)` while `T(u,u)` grows as `(u⁰)²`; a symmetric form that grows at most linearly in `u⁰` is a multiple of `g` (`symm_eq_smul_of_restFrame_linear`), and the ball's geometry is `G + λg ∝ g` whatever `T` is (`one_mode_curvature_vacuum`, `modes_curvature_vacuum`). (3) The link sector of AH's ball is finite, and the balance `ΔS_links + ΔS_matter = 0` caps the links lost at `S(ρ_L)/E` in every frame, whatever the matter. So, with `SectorIsArea` and `LinkDeficit τ`, `G + λg ∝ g` for every whole-link ball with a finite link sector, AH's included (`curvature_vacuum_finite_links`), and an exact Einstein equation then forces `T ∝ g` (`stress_vacuum_finite_links`). AD's statement was: a finite matter sector forces `T ∝ g`. This section's: a finite link sector forces `G + λg ∝ g`, and so does a matter sector of finitely many modes, untruncated or not.

### (a) The object (step 1)

| Result | Statement | Status |
| --- | --- | --- |
| `LadderState`, `entropy`, `energy`, `relEnt` | Weights `p ≥ 0` with `HasSum p 1` on any index type; `S = Σ η(p)`, `⟨H⟩ = Σ pH`, `D(σ‖ρ) = Σ σ(log σ − log ρ)` as series; `FiniteEntropy`, `FiniteEnergy` say the series converge. | DEFINITION |
| `relEnt_nonneg`, `relEnt_eq_zero_iff` | For a faithful reference and a convergent series, `D ≥ 0`, with equality exactly when `σ = ρ` (Gibbs' inequality for series, from `log x ≤ x − 1` term by term). | THEOREM |
| `gibbs`, `neg_log_gibbs` | Wherever `Z(β) = Σ e^{−βH}` converges, the Gibbs state on the whole ladder, with `−log p_β = βH + log Z` on every level. | THEOREM |
| `relEnt_gibbs`, `entropy_le_gibbs`, `gibbs_entropy` | For every state of finite entropy and energy, `D(σ‖ρ_β) = −S(σ) + β⟨H⟩_σ + log Z`; `S(σ) ≤ β⟨H⟩_σ + log Z`; `S(ρ_β) = β⟨H⟩_β + log Z`. | THEOREM |
| `geom`, `geom_energy`, `geom_entropy`, `geom_variance` | One mode, weights `(1 − q) qⁿ`: `⟨n⟩ = n̄ = q/(1 − q)`, `S = (n̄ + 1) log(n̄ + 1) − n̄ log n̄`, variance `n̄(n̄ + 1)`. | THEOREM |
| `gibbs_linear_p`, `partition_linear` | The Gibbs state of `c n` at `β` is `geom (e^{−βc})`, `Z = 1/(1 − e^{−βc})`. | THEOREM |

### (b) The first law and `ModularIsBoost` on the whole ladder (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `first_law` | `ΔS = β Δ⟨H⟩ − D(σ ‖ ρ_β)`, exact, for every state of finite entropy and energy, the reference the Gibbs state of finite energy. | THEOREM |
| `wedgeState_p`, `wedgeState_continued` | The Gibbs state of the boost charge `B(n) = (ħω/κ) n` at `β = 2π/ħ`, untruncated, has weight `(1 − q) qⁿ`, `q = e^{−2πω/κ}`, on every level: AJ's `ψ(n, n)²` for every normalised continued pair. | THEOREM |
| `wedge_modular` | **`ModularIsBoost` in diagonal form on the whole ladder**: `−log p(n) = (2π/ħ) B(n) + log Z`, `Z = 1/(1 − e^{−2πω/κ})`. | THEOREM |
| `tendsto_truncZ`, `tendsto_truncWeight`, `tendsto_truncMean`, `tendsto_truncEntropy` | The truncation at level `N`: `Z_N → 1/(1 − q)`, each weight `→ (1 − q) qⁿ`, mean `→ n̄`, entropy `→ (n̄ + 1) log(n̄ + 1) − n̄ log n̄`. | THEOREM |
| `truncWeight_unit`, `cut_weight_tendsto`, `cut_entropy_tendsto`, `cut_boost_tendsto` | For AJ's one-mode family (`WedgeModes Unit`): the library's `truncWeight` is `q^c/Z_N`; the weights, the von Neumann entropy of `cutState N` and its boost charge under `modular N` converge to the ladder's. | THEOREM |

The relation to the library's finite structure, stated exactly: `WedgeModes.modular N` is `ModularIsBoost` for `cutState N`, a `DensityMatrix` on levels `0..N`; `wedge_modular` is the same identity, level by level, for the ladder state, with `log Z_N` replaced by `log Z`; the truncated quantities converge to the ladder's. For `J` modes with different frequencies the ladder state `gibbs` exists wherever `Z` converges and `neg_log_gibbs` holds, but the convergence of `cutState N` on `Levels J N` to it is shown only for one mode.

### (c) The charge is unbounded, in one object (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `target_spec` | One mode, reference `geom q`, `x = −log q` the modular energy per quantum. For every `Q ≥ 0` the hotter geometric state with mean level `n̄ + Q/x` has finite entropy and energy, moves modular energy **exactly `Q`**, and has `0 ≤ D ≤ Q`, `D = Q − (S_B(n̄ + Q/x) − S_B(n̄))`, `S_B(t) = (t + 1) log(t + 1) − t log t`. | THEOREM |
| `target_remainder_le` | `D ≤ Q²/C`, `C = x² n̄(n̄ + 1)` the heat capacity in nats. | THEOREM |
| `every_frame` | For any symmetric `T`, `X`, `coef > 0` with `T(u,u) + X ≥ 0` in every rest frame: one family of states of **one fixed untruncated mode**, one per rest frame, each of finite entropy and energy, moves the boost charge by exactly `coef (T(u,u) + X)`. | THEOREM |
| `dust`, `dust_not_vacuum`, `ladder_carries_dust` | Dust `T = ρ δ₀δ₀`, `ρ > 0`, is not a multiple of `g`; it is carried in every rest frame by the ladder, and by no family of states of any finite sector with any charge (AD's `finite_charge_forces_vacuum`). | THEOREM |

So AD's `finite_charge_forces_vacuum` has no analogue on the ladder: the matter side of the finite-rung wall is gone.

### (d) The remainder (step 4)

| Result | Statement | Status |
| --- | --- | --- |
| `entropy_le_log` | Every state of one mode with finite entropy and mean level `t` has `S ≤ log(2 + t) + 1` (variational bound at `q' = (t + 1)/(t + 2)`). | THEOREM |
| `remainder_ge` | Every state of one mode moving modular energy `Q` has **`D ≥ Q − log(2 + n̄ + Q/x) − 1`**. | THEOREM |
| `log_ratio_tendsto`, `remainder_ratio_tendsto` | Along the hotter states, **`D/Q → 1`** as `Q → ∞`. | THEOREM |
| `LadderState.prod`, `entropy_prod`, `hasSum_energy_prod`, `hasSum_relTerm_prod` | Independent ladders: entropy, energy and relative entropy add. | THEOREM |
| `Modes`, `geomPow`, `entropy_le_log_modes` | `m ≥ 1` modes: every state of total mean level `t` has `S ≤ m log(2 + t/m) + m`. | THEOREM |
| `relEnt_pow`, `many_modes` | `D(σ^{⊗m} ‖ ρ^{⊗m}) = m D(σ‖ρ)`; `m` modes each taking `Q/m` move exactly `Q` with `D ≤ Q²/(m C)`. | THEOREM |
| `remainder_ge_modes` | Every state of `m` modes moving `Q` against `m` geometric modes has `D ≥ Q − m log(2 + ⟨N⟩/m) − m`. | THEOREM |

What this says against the brief. For Gibbs-to-Gibbs moves on one mode the remainder does not grow like `log Q`; the entropy taken does. `D = Q − ΔS` with `ΔS ≤ log(2 + n̄ + Q/x) + 1`, so `sup_u D_u = ∞` over rest frames whenever `T` is not vacuum (a `T` not proportional to `g` has `T(u,u)` unbounded on rest frames, Z's `symm_eq_smul_of_restFrame_bounded`), and `einstein_of_uniform_remainder` does not apply. Einstein-with-remainder then says: in each frame the time–time equation holds to within `(τ + 4ħG D_u)/coef` (`LadderLinkBall.einstein_remainder`), and the relative error `D_u/Q_u` tends to `1`, not `0`, along boosts. For `m` modes the same holds at fixed `m` (`remainder_ge_modes`: `D ≥ Q − m log(2 + ⟨N⟩/m) − m`); at fixed `Q` the remainder vanishes as `m → ∞` (`D ≤ Q²/(mC)`). A small remainder in every rest frame needs the number of modes sharing the charge to grow with the boost, `m ≫ Q_u/C ∝ (u⁰)²`.

### (e) The whole-link ball with ladder matter, and the two walls

`LadderLinkBall`: AH's `WholeLinkBall` with the matter an untruncated ladder whose reference is the Gibbs state of its boost charge at `β = 2π/ħ`, the link sector finite and starting uniform, and in each rest frame a reversible change that keeps the ladder basis (a bijection of the joint levels) from `uniform ⊗ ρ` to `σ_L ⊗ σ_u`.

| Result | Statement | Status |
| --- | --- | --- |
| `balance`, `matter_first_law`, `signs` | `ΔS_links + ΔS_matter = 0` exactly (entropy adds over the product and is unchanged by the bijection); `ΔS_matter = (2π/ħ) Δ⟨B⟩ − D`; `ΔS_links ≤ 0 ≤ ΔS_matter`. | THEOREM |
| `whole_link_equation`, `einstein_remainder` | AH's equation and remainder with the matter untruncated: `E k = (2π/ħ) Δ⟨B⟩ − D`; `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ (τ + 4ħG D)/coef`. | THEOREM under `SectorIsArea` (and `LinkDeficit τ`, `BallModularEnergy`) |
| `symm_eq_smul_of_restFrame_linear`, `restFrame_time_ge_one` | A symmetric form with `|M(u,u)| ≤ A + B u⁰` in every rest frame is `−M₀₀ g`; `u⁰ ≥ 1`. | THEOREM |
| `curvature_vacuum_of_log`, `stress_vacuum_of_log` | If `ΔS_matter ≤ C₀ + C₁ log(a₀ + b₀ Δ⟨B⟩)` in every rest frame, `G + λg ∝ g`; with an exact Einstein equation, `T ∝ g`. | THEOREM under `SectorIsArea`, `LinkDeficit τ`, `BallModularEnergy` |
| `one_mode_curvature_vacuum`, `modes_curvature_vacuum` | One untruncated mode, or `m` of them: `G + λg ∝ g`. | THEOREM under the same |
| `links_lost_le`, `curvature_vacuum_finite_links`, `stress_vacuum_finite_links` | A finite link sector: `0 ≤ E k_u ≤ log|A|` in every frame; `G + λg ∝ g` whatever the matter; with an exact Einstein equation, `T ∝ g`. | THEOREM under `SectorIsArea`, `LinkDeficit τ` |
| `WholeLinkBall.curvature_vacuum_finite_links`, `WholeLinkBall.stress_vacuum_finite_links` | The same for AH's `WholeLinkBall`: `E k_u ≤ S(ρ_L)`, so `G + λg ∝ g`; with the conclusion of `einstein_of_uniform_remainder`, `T ∝ g`. | THEOREM under `SectorIsArea`, `LinkDeficit τ` |

The pieces, each in its own terms, and what compatibility needs.

1. **The matter (the ladder).** The boost charge it takes in a frame is `Q_u = (2π/ħ) coef (T(u,u) + X)`, of order `(u⁰)²`; one untruncated mode supplies it for every frame. The entanglement it takes, `ΔS_u`, is at most logarithmic in `Q_u` for any fixed number of modes.
2. **The links (the ball's cut).** Under `SectorIsArea` the links lost are `E k_u = ΔS_links`, and the balance makes this `ΔS_matter`. A link sector that starts in `ρ_L` can lose at most `S(ρ_L)`: for `n` maximally entangled links, all `n` of them.
3. **The deficit (`LinkDeficit τ`).** `a k_u ≈ coef (G + λg)(u,u)`, one `coef` for every frame.

Pieces 1 and 3 agree, `E k_u ≈ Q_u`, only where `D_u ≪ Q_u`; pieces 2 and 3 agree only where `coef (G + λg)(u,u) ≤ a S(ρ_L)/E + τ`. For every rest frame at once, compatibility needs both: a link sector whose capacity grows with the boost (or a ball whose `coef` is chosen frame by frame, which `LinkDeficit τ` with one `coef` does not allow; Jacobson's first-order argument scales each frame's variation separately), and a matter sector whose entropy grows linearly in its charge, `ΔS_u ≈ Q_u`, so that `D_u/Q_u → 0`. A fixed number of untruncated modes has the first property of the matter (charge) and not the second (entropy). A density of levels that grows as `e^{βE}` at the reference `β` has entropy linear in energy at that temperature. Section AR proves it for the whole prime system (levels `n`, energy `log n`, density `e^E`): slope exactly `1`, and against a reference at `β₀ > 1` the remainder is the fraction `1 − 1/β₀` of the signal (`IntegerLadder.ratio_tendsto`).

### Named hypotheses (AM)

None new. `SectorIsArea`, `LinkDeficit τ` and `BallModularEnergy` are AH's, restated on `LadderLinkBall`. The class of changes (bijections of the joint levels, product to product) is a field of `LadderLinkBall`; it is the diagonal form of AH's reversible change.

### NOT SHOWN (AM)

* Non-diagonal states of the ladder: coherences between levels, trace-class operators on `ℓ²`, the modular operator as an unbounded operator, KMS on a dense domain. Every result here is about weights.
* The operator algebra of the untruncated mode and its type; Araki's relative entropy.
* A field's worth of modes (`m → ∞` with the frequencies running over a continuum), where `m ≫ Q_u/C` could hold in every frame; and with it a link sector of unbounded capacity.
* The prime system's infinite product on the hot side (`β ≤ 1`), where `Z` diverges and no Gibbs ladder state exists.
* The convergence of the library's `cutState N` on `Levels J N` to the ladder for more than one mode.
* An inhabitant of `LadderLinkBall` satisfying `SectorIsArea`, `LinkDeficit τ` and `BallModularEnergy` together.

### Referee objections (AM)

1. **Jacobson's argument is first order; `D` is second order** (referee). In each frame separately, yes (`target_remainder_le`: `D ≤ Q²/C`). The statement here is about all frames with one ball: `Q_u` grows as `(u⁰)²` and `D_u/Q_u → 1` for any fixed number of modes. Jacobson's limit takes the ball size to zero frame by frame; `LinkDeficit τ` with one `coef` does not.
2. **The link-side wall is an artefact of a finite link sector** (referee). It is a statement about any link sector that starts in a state of finite entropy: the links lost cannot exceed `S(ρ_L)/E`. A ball's cut has finitely many links.
3. *My view.* The infinite rung settles the charge question AD left and replaces it by an entropy question: the matter must take entropy in proportion to the modular energy it takes, which is what a heat bath at the reference temperature does and a finite number of modes does not. Both walls are the same requirement seen from the two sides of the balance.

## AP. When a link's entanglement moves into matter

Lean: `RegistrationHeat/SectorArea.lean`. Rung: finite cuts, as in Z, AD and AH. Standard results appear as labelled formalisations or COMPARISON.

**Verdict, plain words first.** `SectorIsArea` splits into a theorem and a hypothesis about geometry. (1) In the explicit swap model it is a theorem exactly when the matter subsystem swapped in was pure; otherwise the link sector falls short of losing `k` links by that subsystem's entropy `s`: `ΔS_links = −kE + s` (`swap_k_links`, `swap_sectorIsArea_iff`). The boundary still cuts the same entanglement after the swap; it is carried by the matter subsystem, whose outside partners are the links' old partners (`outsideAfter_marginals`). (2) For every product-to-product reversible change of the ball, AH's equation holds with the effective link loss `k_eff = −ΔS_links/E` in place of the integer `k`, with **no hypothesis** (`WholeLinkBallExt.kEff_equation`: `E k_eff = Q − D`). So the whole content of `SectorIsArea` is that the geometry's area change is `a · k_eff`, the reduced named hypothesis `SectorDeficit τ`; AH's `SectorIsArea` + `LinkDeficit τ` imply it (`sectorDeficit_of`), and it does not need `k_eff` to be an integer. With it the whole-link rounding is gone from the entropy side and AL's `E/Q` term disappears (`einstein_relative_eff`). (3) If the area were the boundary's total entanglement, no reversible change inside the ball could move it, and the geometry would not see the matter at all (`readingB_no_gravity`). (4) When the change ends with the two sectors correlated, `E k_eff = Q − D − I` exactly (`SectorBall.kEff_equation`), `I` their mutual information, with `I ≥ 0` (subadditivity, formalised here for faithful marginals, `mutualInfo_nonneg`); the remainder is one-sided: the curvature can fall short of what the matter's charge asks, never exceed it (`einstein_signed`). Counting only the entanglement the link sector shares across the cut halves the correlation term, `E k_× = Q − D − I/2` (`kCross_equation`).

### (a) The swap model (step 1)

The ball holds `n` link ends, `k` of them (`K = S^k`, `|S| = d_L`) to be moved and `n − k` spectators (`R`), each the inside end of a maximally entangled cut link, so in the state `(1/|K|)·1` (`maxMixed`; AD's `maxEnt_end_scalar`); and matter `P × W` in a state `ρ`, with `P ≅ K` a `d_L^k`-level subsystem. The outside holds the partner ends `O`. The move is the swap `(a, (p, w)) ↦ (p, (a, w))` of the `k` ends with `P`, a permutation unitary of the ball (`swapU`, `swapU_unitary`, `swapU_conj`).

| Result | Statement | Status |
| --- | --- | --- |
| `after_links` | After the swap the `k` ends hold exactly `ρ_P = tr_W ρ`. | THEOREM |
| `after_matter` | After the swap the matter is `(1/|K|)·1_P ⊗ ρ_W`: `P` holds the inside ends of the links and is uncorrelated with `W`. | THEOREM |
| `swap_deltaS_links`, `swap_k_links` | **(a)** `ΔS_links = −kE + S(ρ_P)`, `E = ln d_L` (`log_card_links`: `ln |S^k| = k ln |S|`). | THEOREM |
| `swap_deltaS_matter`, `swap_k_links` | **(b)** `ΔS_matter = kE + S(ρ_W) − S(ρ)`. | THEOREM |
| `swap_ball` | **(c)** The ball's entropy is `kE + S(ρ)` before and after: the boundary cuts the same entanglement. | THEOREM |
| `swap_balance` | `ΔS_links + ΔS_matter = I(P : W)_ρ`: zero when the matter's two parts were uncorrelated; otherwise the ends leave correlated with `W` (section (d)). | THEOREM |
| `swap_sectorIsArea_iff` | `ΔS_links = −kE` **iff** `S(ρ_P) = 0`. | THEOREM |
| `spectator_links` | The `n − k` untouched links add `(n − k)E` to the link sector before and after and drop out of `ΔS_links`. | THEOREM |
| `outsideBefore_marginals` | **(d), before.** With the end and its partners in any joint state `Φ` (for a cut link, the pure maximally entangled pair): the state of `(end, O)` is `Φ`; the state of `(P, O)` is `ρ_P ⊗ Φ_O`. | THEOREM |
| `outsideAfter_marginals` | **(d), after.** The state of `(P, O)` is `Φ`: the partners are now entangled with the matter subsystem exactly as they were with the end. The state of `(end, O)` is `ρ_P ⊗ Φ_O`: the end shares nothing with its old partners. | THEOREM |

So in state terms the swap rewires which inside system the outside partners exchange with; the entanglement across the boundary is unchanged, and its inside half is now in the matter. Exactly: if the swapped-in subsystem was pure, the `k` ends end pure and `ΔS_links = −kE`; if it held entropy `s`, the ends hold that entropy and `ΔS_links = −kE + s`. For a pure whole (ball and outside one pure state, as in Z), `s` is entanglement `P` shared with whatever purified it: with `W` inside, or with outside systems. The general formula replacing AH's whole-link equation for the swap: `E(k − s/E) = Q − D` when `ρ = ρ_P ⊗ ρ_W` (product end state, (c) below), and `E(k − s/E) = Q − D − I(P : W)_ρ` in general ((d) below).

### (b) What "area" is (step 2)

Three counts of the area after the move, each exact in the model:

* **(A) Links of the link sector.** The count of cut links whose inside end is in the link sector and maximally entangled across the boundary; in the state reading, the link sector's entropy over `E`. For swaps of maximally mixed ends this drops by `k` exactly when the swapped-in state was pure, by `k − s/E` otherwise (`swap_sectorIsArea_iff`). This is AH's reading; on it `SectorIsArea` is the theorem `sectorIsArea_iff`: it holds iff the graph's integer link loss equals `k_eff` in every rest frame.
* **(B) The boundary's total entanglement over `E`.** Constant under every reversible change inside the ball (`ball_entropy_const`), so AD's first-order emptiness returns at finite order: if the geometry's deficit tracked it, `G_ab + λ g_ab ∝ g_ab` whatever the matter (`readingB_no_gravity`).
* **(C) Z's geometric count (`LinkDeficit`).** The metric's area deficit. Then `SectorIsArea` is the statement that the geometry tracks (A), not (B). Reduced exactly in (c): `SectorDeficit τ`.

**Which the premises pick (READING).** Premise 18: "The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record." Premise 16: "Matter is infinite-dimensional oscillating energy whose amplitude is mostly tied up in spacetime ... matter is what causes the curvature in it." Premise 22: "information is produced when the energy gets locked into a certain configuration." After the swap the partners' exchange partner is the matter subsystem: energy locked into the matter's configuration (22), no longer exchange in the spatial mode (18). So the area counts exchange in the spatial mode across the cut, which is (A) read as a state count, and (C) is the claim that the metric measures it. (B) is excluded by premise 16 directly: on (B) matter causes no curvature, proved (`readingB_no_gravity`). One refinement the model forces. For a pure whole the link sector's entropy splits as `S_L = ½ I(L : outside) + ½ I(L : matter)` (standard identity for pure tripartite states, COMPARISON, not formalised). Only the first half is exchange across the cut; the second is shared with the matter inside the ball. At a product end state the second half is `0` and (A) is the marginal `S_L`, AH's reading; at a correlated end state (A) is `S_L − I/2`, the cross-boundary count `k_×` of (d). On the same reading Z's graph count, which follows fixed exchange pairs, is not the area: when the swapped-in subsystem was entangled with the outside (`s > 0` with the purifier outside), the ends acquire `s` of entanglement with new outside partners, which is exchange across the cut that the fixed-pair count misses. For Z and AH to be compatible, Z's link count must be read as the state's cross-cut entanglement over `E`, fractional, not as an integer count of fixed pairs.

### (c) General moves: the reduced form of the hypothesis (step 3)

`SectorBall` is AH's ball with the change ending in any joint state; `WholeLinkBallExt.toSectorBall` embeds AH's `WholeLinkBall`, whose end state is a product.

| Result | Statement | Status |
| --- | --- | --- |
| `WholeLinkBallExt.kEff`, `kEff_equation` | `k_eff = −ΔS_links/E`; **`E k_eff = (2π/ħ) Δ⟨B⟩ − D(σ_u‖ρ)`** in every frame, no hypothesis (`balance` + the first law). | THEOREM |
| `kEff_nonneg` | `k_eff ≥ 0`. | THEOREM |
| `sectorIsArea_iff` | `SectorIsArea ⇔` in every rest frame `k_eff = −linkGain`. | THEOREM |
| `SectorDeficit τ` | `|a·(−k_eff) + coef (G + λg)(u,u)| ≤ τ` in every rest frame: the geometry's fixed-volume deficit is the area of the state reading's link loss. | NAMED HYPOTHESIS (reading (C); the reduced form of `SectorIsArea`) |
| `sectorDeficit_of` | `SectorIsArea` and `LinkDeficit τ` give `SectorDeficit τ`. | THEOREM |
| `einstein_remainder_eff` | Under `SectorDeficit τ` and `BallModularEnergy`: `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ (τ + (a/E) D)/coef`. AH's `einstein_remainder` is its case via `sectorDeficit_of`. | THEOREM |
| `einstein_relative_eff` | If moreover `D ≤ rQ`: `|(G + λg)(u,u) − 8πG q| ≤ τ/coef + r · 8πG|q|`. | THEOREM |

The rounding. AH's `einstein_remainder` carries `τ` from two sources: the integer link gain against Jacobson's continuous deficit (Z's `exact_link_deficit_forces_metric`: an exact integer count forces vacuum), and the identification of the count with the geometry. In the reduced form `k_eff` is real, so the entropy side has no rounding; `τ` is only the tolerance of `SectorDeficit`, the geometric identification, and nothing in the model forces it to be at least one link's area. Bearing on AL's window conflict: AL's `einstein_relative` has relative error `E/Q + r`, the `E/Q` from one link's rounding, which is why AL needed `Q ≥ K E` (at least `K` whole links) and found the window `ℓ ≤ ℓ₁` with `Q(ℓ)/E ≥ K` open only if the first-fold ball holds `≥ K ln 2` quanta. In state terms a fractional `k_eff < 1` is allowed (the half swap below moves `0.19` of a link), and with `SectorDeficit 0` the bound is `r · 8πG|q|`: AL's `hot_side_room` gives `D ≤ rQ` for every `Q` on the hot side, so the whole-link side of the conflict is gone. What remains is the geometric side: whether the metric's deficit can follow a fractional `k_eff` (`τ → 0`), which is `SectorDeficit` itself. NOT SHOWN: that the hot-side states AL constructs are reached from `(1/|A|)·1 ⊗ ρ` by a unitary of the ball ending in a product (the joint spectra must agree).

### (d) Correlated end states (step 4)

| Result | Statement | Status |
| --- | --- | --- |
| `balance_corr` | `ΔS_links + ΔS_matter = I(σ_u)`, the mutual information the change leaves between the sectors. | THEOREM |
| `kEff_equation` (`SectorBall`) | **`E k_eff = (2π/ħ) Δ⟨B⟩ − D − I`**. | THEOREM |
| `matrixLog_kron`, `modEnergy_kron`, `mutualInfo_eq_relEnt`, `mutualInfo_nonneg` | For faithful marginals, `ln(ρ_A ⊗ ρ_B) = ln ρ_A ⊗ 1 + 1 ⊗ ln ρ_B` and `I(σ) = D(σ ‖ σ_A ⊗ σ_B) ≥ 0`. | THEOREM (formalisation of subadditivity, for faithful marginals; AD listed it as not in the library) |
| `einstein_identity` | `coef((G + λg)(u,u) − 8πG q) = [a(−k_eff) + coef(G + λg)(u,u)] − (a/E)(D + I)`. | THEOREM under `BallModularEnergy` |
| `einstein_remainder` (`SectorBall`) | Under `SectorDeficit τ`: `|(G + λg)(u,u) − 8πG q| ≤ (τ + (a/E)|D + I|)/coef`. | THEOREM |
| `einstein_signed` | If `I ≥ 0`: `−τ − (a/E)(D + I) ≤ coef((G + λg)(u,u) − 8πG q) ≤ τ`. | THEOREM |
| `einstein_of_uniform` | `|D + I| ≤ M` in every rest frame ⇒ `G_ab + Λ g_ab = 8πG T_ab` exactly, `|Λ − (λ + 8πG X)| ≤ (τ + (a/E)M)/coef`. | THEOREM |
| `kCross`, `kCross_equation`, `einstein_cross` | With the cross-boundary count `k_× = −(ΔS_links − I/2)/E`: `E k_× = Q − D − I/2`, and the same bound with `D + I/2`. | THEOREM (the identification of `k_×` with `½ΔI(L : outside)/E` for a pure whole is the cited identity of (b)) |
| `half_swap_kEff` | AD's half swap: `k_eff = (3/4) log₂ 3 − 1 ≈ 0.19 ∈ (0, 1)`; the matter gains `2 − (3/4) log₂ 3 ≈ 0.81` links' worth; `E k_eff = ΔS_matter − I`, `I/E = 3 − (3/2) log₂ 3 ≈ 0.62`. | THEOREM |

Sign and size. The correlation enters exactly as the relative entropy does: modular energy the matter took without taking link entanglement. Both push the same way. With `BallModularEnergy` the signal is `(a/E)Q = 8πG coef q`, the area actually lost is `a k_eff = (a/E)(Q − D − I)`, so the curvature falls short of `8πG q` by `(a/E)(D + I)/coef` (up to `τ`) and never exceeds it: relative error `(D + I)/Q` in the state count, `(D + I/2)/Q` in the cross-boundary count. In the half swap the correlation is more than three times the link loss (`0.62` against `0.19` links; computed directly, the witness's matter starts pure and is not a `SectorBall`): along a change that passes through correlated states, most of what the matter takes is correlation, not link entanglement. A change that ends in a product has `I = 0`; AH's class is exactly that.

### Named hypotheses (AP)

`SectorDeficit τ` (new: the reduced form of `SectorIsArea`; with AH's `LinkDeficit τ` it is implied by them, `sectorDeficit_of`); `BallModularEnergy` and `ModularIsBoost` as in AH. `SectorIsArea` itself is no longer needed by any equation: its non-geometric part is the theorem `kEff_equation`.

### NOT SHOWN (AP)

* `SectorDeficit τ`: that the metric's fixed-volume deficit is `a · k_eff` (reading (C)), and that `τ` can go below one link's area.
* The identity `S_L = ½ I(L : outside) + ½ I(L : matter)` for a pure whole, and the whole itself as a pure state of ball and outside in `SectorBall` (the model works with the ball's state).
* That AL's hot-side witnesses are reached by a unitary of the ball from `(1/|A|)·1 ⊗ ρ` ending in a product.
* Subadditivity without faithful marginals.
* The infinite-dimensional case (as in Z, AD, AH).

### Referee objections (AP)

1. **The reduced hypothesis is `SectorIsArea` renamed** (referee). No: it is strictly weaker (`sectorDeficit_of` one way; `SectorDeficit τ` does not need `k_eff` integral), and the part of `SectorIsArea` that is not about geometry is now a theorem with no hypothesis (`kEff_equation`).
2. **A mixed swapped-in state is just a failure of the model** (referee). It is a mismatch between two pieces, stated exactly: Z's fixed-pair count says `k` links are lost; the state count says `k − s/E`, because the ends now share `s` with other partners. For the two to agree Z's count must follow the state's cross-cut entanglement, not fixed pairs.
3. *My view.* The route's area is the entanglement the link sector shares across the cut, a real number; reading it as an integer count of fixed pairs is what produced both the whole-link rounding and AL's window conflict.

## AO. How entangled is a link

**22 December 2026:** parts (a) and the means over balls, and `checks/weak_links_window.py`, are no longer in the library: the field equation now takes balls that shrink, so no single ball has to move a whole link. They are in commit `57e271a3`.

Lean: `RegistrationHeat/WeakLinks.lean` (the Schmidt weight `λ` is written `s` there). Rung: one qubit link end, AH's whole-link ball, finitely many balls. COMPUTATION: `checks/weak_links_window.py` (not part of the library). Standard results appear as labelled COMPARISON.

**Verdict, plain words first.** (1) With the link entanglement `E` free, AL's window is open exactly when `E ≤ E₀ = qV(ℓ₁)/(K ε₀)` (`window_iff_le`): weak links open it for every density and every `ε₀`, and Einstein's time–time equation then holds in a hot-side ball to any accuracy (`window_weak`, `window_weak_lambda`, `weak_links_accuracy`). The grain is `1/(4E)` links per Planck area (`links_per_planck_area`): for `ε₀` the proton's rest energy and water, `E₀ = 1.2×10⁻¹⁷` nats and `2×10¹⁶` links per Planck area. (2) A weak link is a folded link. A qubit link with Schmidt weights `(1 − λ, λ)` has its crossing end in the two-level cut state at `βω = ln((1 − λ)/λ)` (`weakEnd`, `prob_weak`); `λ = ½` is the unfolded end (`weakEnd_half`), and every other `λ` holds information `I = ln 2 − h(λ) > 0` (`info_weak`, `info_weak_eq_zero_iff`) with `½ − λ` level spacings of energy locked (`locked_weak`). Per crossing: cut entropy `h(λ)`, forced count `ln 2`, lost capacity `βλ + ln(1 + e^{−β})` at the cut's `β`. As `λ → 0`, forced/entropy and capacity/entropy at every fixed `β` go to infinity (`forced_ratio_tendsto`, `capacity_ratio_tendsto`); only the capacity measured by the link end's own state equals the entropy (`capacity_weak_own`). With one area per link, **`G_capacity/G_entropy = S(σ)/(S(σ) + D(σ ‖ ρ_β))`** (`newtonG_ratio`), `1` exactly when the crossing is in the cut's state (`newtonG_ratio_eq_one_iff`), **`h(λ)/ln 2` at the unfolded reference** (`newtonG_ratio_unfolded`). (3) So the conflict has moved from the ball to the horizon's reference state. Under the settled reading of premise 6 with folds 1–2 (a horizon's entropy is the outside's lost capacity, measured from the unfolded reference: AG's `capacity_unfolded`), each crossed link counts `ln n` whatever its entanglement, the horizon route and the ball route give one Newton constant exactly when every link is maximally entangled, and then AL's window stands exactly: **`ε₀⁴ ≤ 125 q (ħc)³/(6π² K ln n)`** (`window_four_eps`, `window_max_entangled`), and larger `n` only closes it (`window_antitone`). Weak links keep the window open only if the horizon's capacity is measured by the cut's own state, where it equals the entropy for every `λ`; then each crossing forces `ln 2` nats of registration and the crossed energy at the cut's temperature pays `h(λ)`, the excess being the link's information. (4) The rate reading is refuted for the ball as built: below one link the whole signal is remainder (`sub_link_all_remainder`), and an average of whole-link equations has `D̄ ≥ E · Σ p_i fract(Q_i/E)` (`mean_remainder_ge_fract`), so `D̄ = Q̄` when every ball is below one link (`mean_sub_link`). The mean remainder vanishes exactly when each ball's signal is a whole number of links (`mean_remainder_eq_zero_iff`): matter in lumps, each lump on the hot side holding at least `kE` quanta (`lump_quanta`), which is AL's window with the lump's own density in place of the mean.

### (a) The window in terms of `E` (step 1)

| Result | Statement | Status |
| --- | --- | --- |
| `window_iff_le`, `maxLinkEnt` | `(∃ℓ, β(ℓ) ≤ 1 ∧ Q(ℓ)/E ≥ K) ⇔ E ≤ E₀ = qV(ℓ₁)/(K ε₀)`. | THEOREM |
| `window_weak` | For every `q, ε₀, K > 0` there is `E₀ > 0` such that every `0 < E ≤ E₀` has the window open. | THEOREM |
| `weak_links_accuracy` | For every `q, ε₀ > 0` and accuracy `δ > 0` there is `E₀ > 0`: for every `0 < E ≤ E₀`, a hot-side ball, a qubit prime cut and a state moving exactly `Q(ℓ)`, taking exactly `E k`, with `E/Q + D/Q ≤ δ`. With `einstein_relative` (under `SectorIsArea`, `LinkDeficit a`, `BallModularEnergy`) the time–time equation's relative error is `≤ δ`. | THEOREM |
| `window_weak_lambda` | The same in the Schmidt weight: there is `0 < λ₀ ≤ ½` such that every qubit link with `0 < λ ≤ λ₀` has `h(λ) > 0` inside the window. | THEOREM |
| `links_per_planck_area` | With `a = 4ħG E`: `newtonG ħ (E/a) = G`, links per unit area `1/(4ħGE)`, per Planck area `ħG` exactly `1/(4E)`. | THEOREM |

The grain of the equation is one link's `E`, and `a/E = 4ħG` is all Z fixes, so the grain can be made as fine as the window needs by putting more, weaker links in each Planck area. COMPUTATION (`K = 1`):

| `ε₀` | matter | `E₀` (nats) | `λ₀` | links per `ħG` | `I` per link | `β_{λ₀} ω` | lost capacity / `A/(4ħG)` at the unfolded reference |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 eV | cosmic mean | `7.7×10⁻¹¹` | `2.8×10⁻¹²` | `3.2×10⁹` | `0.693` | `26.6` | `9.0×10⁹` |
| 1 eV | water | `9×10¹⁸` | open at `E = ln 2` | | | | |
| electron | water | `1.3×10⁻⁴` | `1.1×10⁻⁵` | `1.9×10³` | `0.693` | `11.4` | `5.2×10³` |
| proton | water | `1.2×10⁻¹⁷` | `2.7×10⁻¹⁹` | `2.1×10¹⁶` | `0.693` | `42.8` | `5.9×10¹⁶` |
| proton | nuclear | `2.7×10⁻³` | `3.0×10⁻⁴` | `93` | `0.690` | `8.1` | `257` |
| Planck | water | `4.1×10⁻⁹⁴` | `1.8×10⁻⁹⁶` | `6.1×10⁹²` | `0.693` | `220` | `1.7×10⁹³` |

### (b) A weak link and the three counts (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `linkE`, `foldBeta`, `weakEnd`, `prob_weak`, `meanE_weak` | Two-level end, energies `0, 1` (one level spacing `ω`). `σ_λ = ρ_{β_λ}` with `β_λ = ln((1 − λ)/λ)` has weights `(1 − λ, λ)`: the crossing end of the link `√(1 − λ)|00⟩ + √λ|11⟩`. | THEOREM |
| `entropy_weak` | `S(σ_λ) = h(λ) = −λ ln λ − (1 − λ) ln(1 − λ)`: the link's entanglement `E`. | THEOREM |
| `weakEnd_half` | `β_{1/2} = 0`: the maximally entangled link's end is the unfolded state. | THEOREM |
| `info_weak`, `info_weak_eq_zero_iff` | `I(σ_λ) = ln 2 − h(λ)` (AG's `forced_eq_entropy_add_info'`); zero exactly at `λ = ½`. | THEOREM |
| `weak_end_room` | For every state `τ` of the end, `S(τ) − S(σ_λ) ≤ I(σ_λ)`, equality exactly when `τ` is unfolded. | THEOREM |
| `capacity_weak`, `gap_weak` | `⟨K_β⟩_{σ_λ} = βλ + ln(1 + e^{−β})`; `D(σ_λ ‖ ρ_β) = βλ + ln(1 + e^{−β}) − h(λ)`. | THEOREM |
| `capacity_weak_unfolded`, `capacity_weak_own` | At `β = 0`: `ln 2` for every `λ` (= forced). At `β = β_λ`: `h(λ)` (= entropy). | THEOREM |
| `binEntropy_tendsto_zero`, `forced_ratio_tendsto`, `capacity_ratio_tendsto` | As `λ → 0⁺`: `h(λ) → 0⁺`, `ln 2/h(λ) → ∞`, and for every fixed `β`, `(βλ + ln(1 + e^{−β}))/h(λ) → ∞`. | THEOREM |
| `newtonG_ratio`, `newtonG_ratio_eq_one_iff` | Any finite end, `S(σ) > 0`, one area `a` per link: `newtonG ħ (⟨K_β⟩_σ/a) / newtonG ħ (S(σ)/a) = S(σ)/(S(σ) + D(σ ‖ ρ_β))`; the two are equal exactly when `σ = ρ_β`. | THEOREM |
| `newtonG_ratio_weak`, `newtonG_ratio_unfolded` | `G_capacity/G_entropy = h(λ)/(βλ + ln(1 + e^{−β}))`; at `β = 0`, `h(λ)/ln 2`. | THEOREM |
| `horizon_capacity_ratio` | With `G = a/(4ħE)` from the entropy route, a horizon crossed by `A/a` links of capacity `C` nats each has lost capacity `(C/E) · A/(4ħG)`. | THEOREM |

So AG's chain for one weak link is `forced = ln 2 = h(λ) + I(λ) = capacity₀`, `capacity_{β_λ} = h(λ)`. The ratios to the entropy stay bounded as `λ → 0` only for the reference that moves with `λ`: the link end's own state, at `β_λ ω = ln((1 − λ)/λ) → ∞`. Every fixed reference, the unfolded one included, gives unboundedly many capacity nats per nat of entanglement. In Newton's constants: the entropy route (Z) has `G = a/(4ħ h(λ))`; the capacity route (AC) with the unfolded reference has `G = a/(4ħ ln 2)`; their ratio is `h(λ)/ln 2`, which a weak link sends to zero. One Newton constant on both routes, with one area per link, holds for every crossed link exactly when `σ = ρ_β` (`newtonG_ratio_eq_one_iff`); at `β = 0` that is `λ = ½`.

### (c) Which branch the premises fix (step 3)

**Is a weak link a record?** It holds information, `I(σ_λ) > 0` for `λ ≠ ½` (`info_weak_eq_zero_iff`), and that information is energy locked into a configuration, premise 22: `ln 2 − h(λ) = β_λ (½ − λ) − D(ρ₀ ‖ σ_λ)` (`info_weak_locked`, Y's `info_eq_locked`). It is not a record. Premise 0: "Measurement is dimensional collapse: degrees of freedom that were distinct are identified, irreversibly." A pure link identifies nothing irreversibly; premise 23 with AA: a distinction is durable once a part that holds it is lost for ever. In the bulk neither end is lost. So premise 18 ("exchange that leaves no record") is met by weak links, and does not by itself make the links unfolded. At a one-way cut one end is lost for ever and the fold becomes durable there: the forced count is `h(λ) + I(λ)` (AG).

READING M (the exchange that is space is in the reference state). Settled by folds 1–2: "the unfolded whole has no distinguishable states; one symmetric state on the hot side: that is the reference/equilibrium state." If the exchange's links are in that state, each link end is unfolded and `E = ln n`. This is AH's ball as built (`ρL_scalar`: the held ends maximally mixed, AD's `maxEnt_end_scalar`) and AG's equality case. Then the window is AL's, exactly:

* `window_four_eps`: in `d = 4`, `c = 1`, the window is open **iff `ε₀⁴ ≤ 125 q ħ³/(6π² K E)`**; `window_max_entangled`: with `E = ln n`, `ε₀⁴ ≤ 125 q (ħc)³/(6π² K ln n)`; `window_antitone`: larger `n` only closes it. The edge `ε₀*` is the unit at which the first-fold ball holds exactly `K ln n` quanta (`window_quanta`): the window is satisfied iff `ε₀ ≤ ε₀*`, with `ε₀* = (125/(6π² K ln n))^{1/4} (q(ħc)³)^{1/4}`, `1.32 (q(ħc)³)^{1/4}` for `n = 2`, `K = 1`.

COMPUTATION (`K = 1`), largest `ε₀`:

| matter | `n = 2` | `n = 3` | `n = 4` | `n = 16` |
| --- | --- | --- | --- | --- |
| cosmic mean | `3.3 meV` | `2.9 meV` | `2.7 meV` | `2.3 meV` |
| water | `60 keV` | `54 keV` | `51 keV` | `43 keV` |
| white dwarf | `1.9 MeV` | `1.7 MeV` | `1.6 MeV` | `1.3 MeV` |
| nuclear | `234 MeV` | `209 MeV` | `197 MeV` | `166 MeV` |

READING W (the links are folds and not records). Premises 0 and 23 as above; the reference state of folds 1–2 is the reference against which information is measured, not the state the exchange is in. Then `E` is free and the window opens below `E₀` (a). What each other piece needs to be compatible:

* AH's ball: `ρL_scalar` must become `σ_λ^{⊗m}`. Then a held end can gain entropy up to `I` (`weak_end_room`), so `links_only_lost`, `signs` and `energy_condition` no longer follow from the start state; `SectorIsArea` must say what a link gaining entanglement does to the area.
* The horizon (premise 6, settled reading (a)): at the unfolded reference the outside's lost capacity per crossed link is `ln n` (AG's `capacity_unfolded`), so a horizon's entropy is `(ln n/h(λ)) · A/(4ħG)` with `G` the ball route's (`horizon_capacity_ratio`): `5.9×10¹⁶ A/(4ħG)` for the proton's `ε₀` and water (table in (a)). The two are compatible only if the horizon's capacity is measured by the cut's own state (`ρ_β = σ_λ`): premise 21 ("its thermodynamics … can be ontologically defined from the inside") and section T (the record's time is the flow of its own state) read that way. Then capacity = entropy for every `λ` (`capacity_weak_own`) and Bekenstein–Hawking's `A/(4ħG)` is the horizon's entropy; the forced count per crossing stays `ln n`, exceeding it by `I(σ_λ) = β_λ L − D(ρ₀ ‖ σ_λ)` (`forced_sub_capacity_equilibrium`, `info_weak_locked`): the registrations gravity forces at the crossing exceed what the crossed energy pays at the cut's temperature by the link's information, bounded by its locked energy at its own temperature (`info_le_locked`).
* Premise 1 ("Clock rates depend on mass and energy"): each weak link has `½ − λ` level spacings locked (`locked_weak`). Spread uniformly over the exchange this is a `T ∝ g` term, the same place AL's reference energy must go (into `Λ`); its size needs the level spacing `ω`, which nothing here fixes.

Which branch the premises fix. Taking the settled readings (a) and (d) together, the reference for the horizon's lost capacity is the unfolded state (AG), each crossed link counts `ln n`, and one Newton constant on the horizon route and the ball route, with one area per link, forces `σ = ρ₀` for every crossed link (`newtonG_ratio_eq_one_iff` at `β = 0`): READING M, `E = ln n`, and AL's CONFLICT stands with the exact inequality above. Both routes are needed for this, and both are claimed: where the ball route and the horizon route each give an Einstein equation, `G_ab + Λ_i g_ab = 8πG_i T_ab`, constants `G₁ ≠ G₂` force `T ∝ g`, so matter forces `G₁ = G₂`. READING W is consistent with premises 0, 18, 22 and 23, and needs the horizon's capacity measured from the cut's own state instead of the unfolded one; that reading of premise 6 is not the settled one.

### (d) The rate reading (step 4)

| Result | Statement | Status |
| --- | --- | --- |
| `sub_link_all_remainder` | In AH's ball under `SectorIsArea` and `BallModularEnergy`, a rest frame with `Q_u < E` has link gain `0` and `D(σ_u ‖ ρ) = Q_u`: below one link the whole signal is remainder. | THEOREM |
| `mean_equation` | If every ball has `E k_i = Q_i − D_i`, then `E k̄ = Q̄ − D̄` for any weights. | THEOREM |
| `mean_remainder_ge_fract` | With `D_i ≥ 0`, integer `k_i`, weights `≥ 0`: **`D̄ ≥ E Σ p_i fract(Q_i/E)`**. | THEOREM |
| `mean_sub_link` | If every `Q_i < E` (and `k_i ≥ 0`, `D_i ≥ 0`): every `k_i = 0` and `D̄ = Q̄`. | THEOREM |
| `mean_remainder_eq_zero_iff` | With positive weights: `D̄ = 0` exactly when every `Q_i = E k_i`. | THEOREM |
| `mean_relEnt_ge` | AH's `relEnt_ge` averages: `β₁ D̄ ≥ (β − β₁) ΔS̄ − β ln Z(β₁)`. | THEOREM |
| `mean_state_remainder_le` | `D(Σ w σ_i ‖ ρ) ≤ Σ w D(σ_i ‖ ρ)` for a faithful `ρ`. COMPARISON: joint convexity (`quantumRelEnt_mix_le`). | THEOREM |
| `lump_quanta` | A ball with `β(ℓ) ≤ 1` and signal `≥ kE` holds `qV(ℓ)/ε₀ ≥ kE` quanta. | THEOREM |

AL's (iii) asked whether `k̄ = Q/E < 1` could be read as the mean of a whole link that moves in some balls and not in others. The equation is linear, so its mean holds (`mean_equation`); the remainder is not: each ball's `D_i = Q_i − E k_i ≥ 0` forces `k_i ≤ ⌊Q_i/E⌋`, so the mean remainder is at least the mean rounding (`mean_remainder_ge_fract`). With `BallModularEnergy` each ball's signal is fixed by its matter, `Q_i = (2π/ħ) coef q_i`; for a uniform density below one link per ball every ball moves nothing and the remainder is the whole signal (`mean_sub_link`, relative remainder `1`). Jensen does not help: it bounds the mean state's remainder by the mean remainder (`mean_state_remainder_le`), the wrong direction for the equation. A fractional link exists in the mean only if the signal is lumped: the mean remainder is zero exactly when each ball of positive weight carries a whole number of links (`mean_remainder_eq_zero_iff`), and a lump moving `k` links on the hot side holds at least `kE` quanta `ε₀` (`lump_quanta`). That is the window again with the lump's own density: for matter whose energy sits in nuclei, `q` nuclear, `ε₀ ≤ 234 MeV` at `n = 2` (below the proton's `938 MeV` by a factor `4.0`, `(938/234)⁴ ≈ 257` in density).

Not covered: one ball whose link sector ends in a mixture of different link numbers. Its link entropy is then not `E` times an integer (it carries the mixing entropy), which `SectorIsArea` as stated excludes.

### Named hypotheses (AO)

None new. `weak_links_accuracy` composes AL's `small_ball_hot_side` (whose relative-error reading uses `SectorIsArea`, `LinkDeficit a`, `BallModularEnergy`); `sub_link_all_remainder` uses `SectorIsArea` and `BallModularEnergy`. Everything else is unconditional.

### NOT SHOWN (AO)

* The link dimension `n`, and `ε₀`.
* AH's ball rebuilt with weak links (`ρL = σ_λ^{⊗m}`), and what `SectorIsArea` says for a link that gains entanglement (`weak_end_room`).
* A ball whose link sector ends in a mixture of link numbers.
* The gravitating energy of the weak links' locked energy (needs the level spacing `ω`).
* That the forced excess `I` per crossing is paid from the link's locked energy (AA's "the bit is paid at the loss", for this link); only `I ≤ β_λ L` is proved.

### Referee objections (AO)

1. **`a/E = 4ħG` with `E → 0` is a continuum limit with infinitely many links per Planck area; it should be excluded on physical grounds** (referee). The premises do not count links per area; Z fixes only the ratio. What excludes it here is the horizon (c), not a cutoff.
2. **The horizon's entropy is the entanglement entropy of the cut; the unfolded reference is an extra choice** (referee). That is READING W. The programme's settled reading of premise 6 measures the outside's lost capacity, and AG computed it from the unfolded reference; the theorem says exactly what changes between the two (`newtonG_ratio`).
3. *My view.* The weak-link escape trades the window for the horizon: with folds 1–2 as the reference, a horizon crossed by weak links has lost capacity `ln n/E` times Bekenstein–Hawking. The conflict is now one inequality, `ε₀⁴ ≤ 125 q (ħc)³/(6π² K ln n)`, unless matter is lumped and `q` is read inside the lump.

## AQ. Areas that record no frame, in 3+1

Lean: `RegistrationHeat/FrameBlindArea.lean`. Known mathematics is formalised and labelled; reading premise 18 as frame-blindness of the area form is the one READING, extended from AI's `DirectionBlind`.

**Verdict, plain words first.** AI proved that the exchange's counts in one slice are a metric's areas exactly when they record no direction, and that in `2 + 1` an area form that records no frame is the Lorentzian one. This section does `3 + 1`. A surface element through a point is a simple bivector `b = u ∧ v` with six components: three electric, `e = (b₀₁, b₀₂, b₀₃)` (how far the element is tilted into the label direction), and three magnetic, `m = (b₂₃, b₃₁, b₁₂)` (its part in the slice). The quadratic forms on bivectors that no boost and no rotation changes make up a two-dimensional space: the Lorentzian area form `C(η) = |m|² − |e|²` and the Plücker pairing `E = 2 e · m` (`frameBlind_eta_iff`). Three maps already force this: quarter-turns about two axes and one boost (`invariant_of_three`). `E` is zero on every surface element (`plE_simple`). So **if the squared count of a surface element is a quadratic form in its bivector and records no frame, every surface element has its Lorentzian area, up to one scale, and one spatial count fixes the scale** (`frame_blind_area`, `frame_blind_metric`; for the frames of any Lorentzian metric, `frame_blind_area_of`). Joined to AI: a slice exchange that crosses every surface and records no direction fixes the slice metric `h`; frame-blindness then leaves exactly one Lorentzian metric, `−N'² dx⁰² + h`, with these areas (`blind_links_frame_blind`). AB's tilt law (the squared count of a plane tilted by `s` is `gram_h(u, w) − s² N² h(u, u)`) is the same statement: **the tilt law holds exactly when the area form records no frame of `−N² dx⁰² + h` and reads `h` on the slice** (`tiltLaw_iff_frameBlind`). The tilt law is therefore not a further property of the exchange: it is frame-blindness.

READING (premises 18, 22 and 6). A count that changed when a surface element is boosted would be energy locked into a configuration that tells one rest from another, which is information (premise 22). The spatial exchange leaves no record (premise 18). It also keeps no count of its own: two systems share time only to the extent that they register each other (premise 6), and AB found that the exchange cannot supply a shift for the same reason. So the exchange has no rest of its own to record. `FrameBlind Q g` states this. It is AI's reading carried from directions to frames.

### (a) Objects (THEOREMS; known mathematics)

| Result | Statement | Status |
| --- | --- | --- |
| `biv_mulVec`, `wedge_mulVec`, `biv_eq_wedge` | A linear map `Λ` acts on surface elements by its second compound: `Λu ∧ Λv = C₂(Λ)(u ∧ v)`; as antisymmetric matrices, `B ↦ Λ B Λᵀ`. | THEOREM |
| `compound_mul`, `compound_transpose`, `compound_one`, `compound_congr` | Cauchy–Binet for `2 × 2` minors: `C₂(AB) = C₂(A) C₂(B)`, so `C₂(Λ)ᵀ C₂(g) C₂(Λ) = C₂(Λᵀ g Λ)`. | THEOREM |
| `etaC_eq`, `qf_etaC`, `gram_eta_biv` | `C(η) = C₂(η) = diag(−1, −1, −1, 1, 1, 1)`, `C(η)(b) = −|e|² + |m|²`, and `C(η)(u ∧ v)` is the Lorentzian squared area (spacelike positive, as in `gram_eta3`). | THEOREM |
| `qf_plE`, `plE_simple`, `plE_congr` | `E(b) = 2 e · m`; `E` vanishes on every simple bivector (Plücker); `C₂(Λ)ᵀ E C₂(Λ) = det Λ · E`, so `E` is the volume pairing. | THEOREM |

### (b) Invariant forms (THEOREMS; known mathematics: the two invariants `|m|² − |e|²` and `e · m` of a field strength, Landau and Lifshitz, *The Classical Theory of Fields*, §25)

| Result | Statement | Status |
| --- | --- | --- |
| `invariant_of_three` | A symmetric `Q` on bivectors unchanged by the rotations by `π/2` about `x¹` and `x²` and the boost of rapidity `ln 2` along `x¹` is `Q₃₃ C(η) + Q₀₃ E`. The two rotations leave `α₁|e|² + α₂|m|² + α₃ e·m`; the boost mixes `e` with `m` and forces `α₁ = −α₂`. | THEOREM |
| `stdFrames`, `stdFrames_lorentz` | The six one-parameter families (boosts along the three axes at every rapidity, rotations about them at every angle) preserve `η` and have determinant `1`. | DEFINITION, THEOREM |
| `invariant_forms` | Unchanged by the six families ⇒ `Q = α C(η) + β E`. | THEOREM |
| `frameBlind_of_form` | For every `g`, `α C₂(g) + β E` is unchanged by every map of determinant `1` that preserves `g`. | THEOREM |
| `FrameBlind`, `frameBlind_eta_iff` | `FrameBlind Q g`: every `Λ` with `Λᵀ g Λ = g`, `det Λ = 1`, preserves `Q`. For symmetric `Q`: unchanged by the six families ⇔ `FrameBlind Q η` ⇔ `Q = α C(η) + β E`. | DEFINITION (the READING), THEOREM |

### (c) Areas (THEOREMS)

| Result | Statement | Status |
| --- | --- | --- |
| `frame_blind_area` | Squared counts a symmetric quadratic form `Q` in the bivector, unchanged by the six families ⇒ every squared area is `Q(e₂ ∧ e₃) · gram_η`. The `β E` part never shows on a surface element. | THEOREM |
| `frame_blind_metric` | With `Q(e₂ ∧ e₃) > 0` (one spatial plane is crossed), the areas are those of `√Q(e₂ ∧ e₃) · η`, which is Lorentzian, and of no other Lorentzian metric (W's `lorentz_unique_exact`). | THEOREM |
| `frame_blind_area_of` | `FrameBlind Q g` for a Lorentzian `g` ⇒ every squared area is `α · gram_g` for one `α`. | THEOREM |
| `slice_frame_metric` | `Q` records no frame of a static `−N² dx⁰² + h'` (`N ≠ 0`, `h'` positive definite) and reads a positive-definite `h` on the slice `x⁰ = 0` ⇒ every squared area is that of `−N'² dx⁰² + h` for one `N' > 0`, which is Lorentzian and the only Lorentzian metric with these areas. The slice fixes `h` and the scale; the frames fix the rest. | THEOREM |
| `blind_links_frame_blind` | **The `3 + 1` statement.** The slice exchange crosses every surface and records no direction (AI), `Q` reads its link counts on slice planes, and `Q` records no frame of some static Lorentzian `−N² dx⁰² + h'`. Then the link counts are the areas of a positive-definite `h`, every surface element has the squared area of `−N'² dx⁰² + h` for one `N' > 0`, that metric is the only Lorentzian one with these areas, and AB's tilt law holds with lapse `N'`. | THEOREM |

### (d) AB's tilt law is frame-blindness (THEOREMS)

| Result | Statement | Status |
| --- | --- | --- |
| `TiltLaw Q N h` | The plane on a slice vector `u` and the tilted vector `w + s e₀` has squared count `gram_h(u, w) − s² N² h(u, u)` (AB's `tilted_gram`). | DEFINITION |
| `agree_of_slice` | Every 2-plane contains a slice direction, so two quadratic forms that agree on planes through a slice direction agree on every surface element. | THEOREM |
| `tiltLaw_iff` | For symmetric `h`: the tilt law ⇔ every surface element has the squared area of `−N² dx⁰² + h`. | THEOREM |
| `tiltLaw_iff_frameBlind` | For `N ≠ 0` and positive-definite `h`: **the tilt law ⇔ `FrameBlind Q (−N² dx⁰² + h)` and `Q` reads `h` on the slice.** | THEOREM |
| `tilted_unit_count` | Under the tilt law, the plane on `h`-orthonormal `u, w` tilted by `s` has squared count `1 − s² N²`; it is zero exactly where the plane contains a light direction (AB's `tilted_null_iff`). | THEOREM |

So AB's tilt law is not a further property of the exchange: given the slice, it is frame-blindness. The count vanishes on the elements that contain a light direction. Light keeps no count (premises 15 and 24), and these are the elements whose count gives them zero area.

### Mismatches between the pieces, stated exactly

1. *A quadratic count on tilted elements.* AI proves that a slice count that is a seminorm and records no direction is quadratic (`blind_iff_metric`, by Binet's moment form of the compact unit ball). On time-tilted elements the library has no count of the exchange: W's Crofton count `∫ |n · x| dμ` sees only an element's projection on the slice (`static_links_no_lapse`). AQ took "the squared count is a quadratic form in the bivector" as its input there. Binet's argument does not carry over directly: the Lorentzian squared area is negative on timelike elements and zero on null ones, and on spacelike elements its unit set is a hyperboloid, which is not compact, so the moment matrix diverges. RESOLVED on spacelike elements by section AY, by the orbit argument in place of Binet's: the boosts and rotations carry every spacelike element to a multiple of `e₂ ∧ e₃` (`SpacelikeOrbit.orbit`), so a count that records no frame and adds over disjoint pieces is `√(α C(η))` there (`count_eq_of_additive`), and AQ's theorems hold for such a count with no quadratic input (`count_metric`, `tiltLawCount_iff_frameBlind`, `blind_links_count`). Null and timelike elements are not counted, and none of AQ's conclusions needs them (AY, mismatch 1).
2. *The cone is given, not derived.* `FrameBlind Q g` names the frames: the Lorentz maps of a given `g`, as AI's `area_form_2p1` named the hyperboloid of `η`. In the Euclidean case AI derived the metric from blindness alone, because the symmetries of a count with a compact unit ball preserve Binet's form. Here the symmetries would have to be shown to preserve a Lorentzian form, from the count, with a non-compact unit set. NOT SHOWN. Section AB's account makes the cone a property of registrations (the lapse is a ratio of record counts). For AQ and AB to be one account, the frames the exchange is blind across must at each place be the Lorentz maps of `−N(x)² dx⁰² + h(x)`, with `N(x)` AB's count ratio. `tiltLaw_iff_frameBlind` states this exactly: with AB's `N` and the slice's `h`, AB's tilt law and frame-blindness are the same condition. That the substrate supplies it at each place (premise 1: clock rates depend on mass and energy) is NOT SHOWN.
3. *The Plücker part.* A frame-blind `Q` is `α C(η) + β E`, and surface elements see only `α`. This is W's 21 = 20 + 1 count in invariant form: the areas miss one direction of the area form, and among frame-blind forms that direction is `E`. No count in the library reads a non-simple bivector, so `β` is fixed by nothing and no theorem needs it. COMPARISON (published, not formalised): in premetric electrodynamics this is the axion part of the constitutive tensor (Obukhov and Hehl 1999, arXiv:gr-qc/9904067).
4. *W's closure against isotropy (W mismatch 3).* Every frame-blind quadratic area form gives a metric's areas (`frame_blind_area_of`), so it closes (`closure_of_metric_areas`). A tilt law that is not frame-blind closes only as Toupin–Schönberg allows (W, COMPARISON).

### Inputs (AQ)

INPUT: the squared count of a surface element is a symmetric quadratic form `Q` in its bivector (a hypothesis of every theorem here; on the slice it is AI's theorem). Section AY removes it on spacelike elements: a nonnegative count that records no frame and adds over disjoint pieces has `c² = α C(η)` there (`SpacelikeOrbit.count_sq`, `count_eq_of_additive`), and `count_metric`, `tiltLawCount_iff_frameBlind` and `blind_links_count` restate this section's theorems with the count in place of `Q`. READING: `FrameBlind Q g`, frame-blindness of the area form for a Lorentzian `g` (premises 18, 22, 6). In `slice_frame_metric` and `blind_links_frame_blind`, `g` is static with respect to the slice (`−N² dx⁰² + h'`, zero shift); AI's crossing hypothesis and `DirectionBlind` are used for the slice. No named hypothesis structure is added.

### NOT SHOWN (AQ)

* That the exchange's counts on time-tilted elements are quadratic in the bivector (mismatch 1): proved on spacelike elements from frame-blindness and additivity in section AY; null and timelike elements are not counted.
* That the symmetries of a count with a non-compact unit set are the Lorentz maps of some metric, i.e. the cone from blindness alone (mismatch 2), and that at each place the cone is the one AB's count ratio gives.
* The converse of the Plücker relation (`E(b) = 0` ⇒ `b` simple); it is not used.
* The join to the slice with a shift: `frame_blind_area_of` covers every Lorentzian `g`, but `slice_frame_metric` assumes zero shift.
* Smoothness in the point and the count over a finite surface (as in AI).
## AR. The integers at the first fold: entropy linear in the charge

**22 December 2026:** `IntegerLadder.lean` is no longer in the library. The field equation now takes balls that shrink, so it does not ask how much one ball of fixed size can move. The Lean is in commit `57e271a3`.

Lean: `RegistrationHeat/IntegerLadder.lean`. Rung: section AM's ladder states (diagonal, untruncated) on the levels `n ∈ ℕ+` with energy `log n` in the oscillators' own unit. By section Y these levels are the configurations of the whole prime system, all primes and unbounded occupations: `Σ_p n_p log p = log n` (`Primes.gasEnergy_factorization`), so the number of levels below `E` is `⌊e^E⌋` and the density of levels is `e^E`. Non-diagonal states and the operator algebra are not built. Known analytic number theory appears as labelled formalisation or COMPARISON; no prime number theorem is used.

**Verdict, plain words first.** AM found the matter-side wall exactly: a fixed number of modes takes entropy only logarithmic in its charge, so `D/Q → 1`. The whole prime system is the matter AM asked for. (1) Its Gibbs state at `β` is `n^{−β}/ζ(β)`; it exists exactly when `β > 1` (`partitionSummable_iff`), and as `β → 1⁺` both the mean energy and the entropy diverge (`meanLog_tendsto_atTop`, `entropy_tendsto_atTop`). (2) Against a reference at `β₀ > 1`, the remainder of the whole-link equation is a fixed fraction of the signal: every charge `Q` is moved by a Gibbs state with `D ≤ (1 − 1/β₀) Q + c(β₀)` (`hagedorn_upper`), no state does better than `D ≥ (1 − β'/β₀) Q − log ζ(β')` for any `β' > 1` (`remainder_ge`), and so `D/Q → 1 − 1/β₀` (`ratio_tendsto`, `gibbs_ratio_tendsto`). The entropy is linear in the energy with slope exactly `1` (`entropy_slope_tendsto`). A uniform relative remainder `r` is possible exactly when `β₀ ≤ 1/(1 − r)` (`fraction_iff`, `reference_at_fold`): it vanishes only as the reference goes to the fold. (3) A remainder proportional to the signal rescales Newton's constant: along any family of frames whose signal grows without bound, `(G + λg)(u,u)/(8πG q_u) → 1/β₀` for the entropy-linear family (`coupling_tendsto`) and no integer-ladder matter does better (`coupling_limsup`). So **the effective coupling is `G/β₀`, set by how far the reference sits from the fold**; it is `G` only at the fold, where the reference has no ladder state. (4) In AL's ball `β₀ = β(ℓ) = ℓ/ℓ₁` (`inv_ballBeta`), so the coupling would be `G ℓ₁/ℓ` for balls larger than the first-fold ball: CONFLICT with a coupling that does not run with ball size, reconciled by AL's many-systems escape (below). (5) The link side does not move: a finite link sector with entropy-linear matter forces `T ∝ g` from the balance alone (`int_ball_stress_vacuum`), and AN's ten-frame window carries the rescaled coupling (`window_rescaled`).

### What each piece is

* **The matter (premises 4, 16, folds 2–3).** The whole prime system's configurations are the integers, energy `log n`. The reference state of a ball's matter is the Gibbs state of its own flow at `β₀` (premise 21: its thermodynamics is defined from the inside). On the cold side (`β₀ > 1`) the primes are separate and the reference exists; at and beyond the fold it does not.
* **The signal and the remainder (AH).** `Q = β₀ Δ⟨H⟩` is the modular energy the matter takes; `ΔS` the entanglement it takes from the links; `D = Q − ΔS = D(σ‖ρ₀)` the part of the signal that becomes distinction from the reference rather than entanglement (premise 22: information is energy locked into a configuration; Y's `info_eq_locked`).
* **The links (premise 18) and the deficit (AE, AN).** As in AM: `E k = Q − D` under `SectorIsArea`, `a k ≈ coef (G + λg)(u,u)` under the deficit.

### (a) The object (step 1)

| Result | Statement | Status |
| --- | --- | --- |
| `logN`, `exp_logN`, `partition_logN` | Level `n ∈ ℕ+`, energy `log n`; `e^{−β log n}` is Y's `boltzmannWeight`; `Z(β) = gasPartition β`, which is `ζ(β)` for `β > 1` (`CondensationAxis.partition_eq_zeta`). | THEOREM |
| `partitionSummable_iff`, `not_summable_hot` | A ladder state of the integers at `β` exists (`Σ n^{−β}` converges) **iff `β > 1`**; none for `β ≤ 1`. | THEOREM |
| `summable_weight_log`, `intGibbs`, `intGibbs_p`, `intGibbs_energy`, `meanLog_nonneg` | For `β > 1`, `Σ log n · n^{−β}` converges (`log n ≤ n^ε/ε`); the Gibbs state `n^{−β}/ζ(β)` has finite energy `⟨H⟩_β = meanLog β ≥ 0` (`= −ζ'/ζ(β)`, COMPARISON). | THEOREM |
| `intGibbs_entropy`, `meanLog_le_entropy` | `S_β = β⟨H⟩_β + log ζ(β) ≥ ⟨H⟩_β`. | THEOREM |
| `meanLog_ge` | For every `M`: `⟨H⟩_β ≥ log(M + 1)(1 − M/ζ(β))` (the levels `1..M` carry weight at most `M/ζ(β)`). | THEOREM |
| `meanLog_tendsto_atTop`, `entropy_tendsto_atTop` | **As `β → 1⁺`, `⟨H⟩_β → ∞` and `S_β → ∞`** (from `ζ(β) → ∞`, `CondensationAxis.partition_tendsto_atTop`). | THEOREM |
| `continuousOn_weighted`, `continuousOn_meanLog` | `β ↦ Σ n^{−β} g(n)` and `⟨H⟩_β` are continuous on `[a, ∞)`, `a > 1`. | THEOREM |

Not formalised: the elementary two-sided bounds `1/(β − 1) ≤ ζ(β) ≤ β/(β − 1)` and `⟨H⟩_β ≍ 1/(β − 1)`. The library has the residue `(β − 1)ζ(β) → 1` (`CondensationAxis.partition_residue`); nothing below needs the rate, only the divergence. COMPUTATION (mpmath, not in the library): `(β − 1)⟨H⟩_β = 0.94, 0.994, 0.9994` at `β = 1.1, 1.01, 1.001`.

### (b) Entropy linear in the charge (step 2)

Reference `ρ₀ = intGibbs β₀`, `β₀ > 1`; `Q = charge β₀ σ = β₀(⟨H⟩_σ − ⟨H⟩₀)`; `c(β₀) = refConst β₀ = (β₀ − 1)⟨H⟩₀ + log ζ(β₀) ≥ 0`.

| Result | Statement | Status |
| --- | --- | --- |
| `remainder_eq`, `relEnt_int`, `remainder_nonneg` | `D(σ‖ρ₀) = Q − ΔS = −S(σ) + β₀⟨H⟩_σ + log ζ(β₀) ≥ 0` (AM's `first_law`, `relEnt_gibbs`). | THEOREM |
| `gibbs_remainder_eq` | The Gibbs move to `β > 1`: **`D = (β₀ − β)⟨H⟩_β − log ζ(β) + log ζ(β₀)`**. | THEOREM |
| `gibbs_remainder_le` | **`D ≤ (1 − 1/β₀) Q + c(β₀)`** for every Gibbs move. (`D − (1 − 1/β₀)Q = (1 − β)⟨H⟩_β − log ζ(β) + c(β₀)`; both first terms are `≤ 0`.) | THEOREM |
| `reach` | Every `Q ≥ 0` is moved exactly by a Gibbs move to some `β ∈ (1, β₀]` (divergence and continuity, intermediate value theorem). | THEOREM |
| `hagedorn_upper` | **(a)** For every `β₀ > 1` and `Q ≥ 0` a state of finite entropy and energy moves exactly `Q` with `0 ≤ D ≤ (1 − 1/β₀)Q + c(β₀)`. | THEOREM |
| `remainder_ge`, `entropy_gain_le` | **(b)** Every state of finite entropy and energy, every `1 < β' ≤ β₀`: **`D ≥ (1 − β'/β₀) Q − log ζ(β')`**; equivalently `ΔS ≤ (β'/β₀) Q + log ζ(β') = β' Δ⟨H⟩ + …`. | THEOREM |
| `ratio_liminf`, `ratio_tendsto`, `gibbs_ratio_tendsto` | Along any family with `Q → ∞`, eventually `D/Q > a` for every `a < 1 − 1/β₀`; with (a)'s bound, **`D/Q → 1 − 1/β₀`**; the Gibbs moves as `β → 1⁺` have `Q → ∞` and this limit. | THEOREM |
| `entropy_slope_tendsto` | Along the Gibbs moves, **`ΔS/Δ⟨H⟩ → 1`**: entropy linear in the energy with slope exactly `1` in the oscillators' units. | THEOREM |
| `fraction_iff`, `reference_at_fold` | There is `c` with every `Q ≥ 0` moved at `D ≤ rQ + c` **iff `1 − 1/β₀ ≤ r`**; for `r < 1`, iff `β₀ ≤ 1/(1 − r)`. | THEOREM |

What the slope says. Each nat of modular energy the matter takes buys at most `β'/β₀` nats of entanglement for every `β' > 1`, and the Gibbs moves attain `1/β₀` in the limit: the density of levels `e^E` is exactly the room a temperature `β = 1` would use, so a reference at `β₀` converts the fraction `1/β₀` of the signal into entanglement and holds the rest, `1 − 1/β₀`, as distinction from the reference. AM's single mode had slope `0` (entropy `log Q`); the integers have slope `1`; no matter with a ladder state at `β₀` does better than `1/β₀` of the signal in entropy over large moves.

COMPUTATION (mpmath, not in the library), Gibbs moves:

| `β₀` | `1 − 1/β₀` | `c(β₀)` | `D/Q` at `β = 1.1` | `1.01` | `1.001` | `1.0001` |
| --- | --- | --- | --- | --- | --- | --- |
| `2π` | `0.841` | `0.068` | `0.786` (`Q = 59`) | `0.832` (`Q = 625`) | `0.840` | `0.8407` |
| `2` | `0.5` | `1.07` | `0.374` (`Q = 18`) | `0.477` | `0.497` | `0.4995` |

Against AH's `two_pi_third` (`D ≥ ΔS/3` at `β = 2π` once one qubit link moves): on the integers at large charge `D/ΔS → (1 − 1/β₀)/(1/β₀) = β₀ − 1 ≈ 5.3`. AH's bound is the small-charge end of the same statement.

### (c) Every frame and the coupling (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `every_frame_int` | For symmetric `T`, `X`, `κ > 0` with `T(u,u) + X ≥ 0` in every rest frame: **one integer ladder carries every rest frame**, states of finite entropy and energy moving exactly `Q_u = κ(T(u,u) + X)` with `0 ≤ D_u ≤ (1 − 1/β₀)Q_u + c(β₀)`: a relative remainder uniform in the boost. In the ball `κ = (2π/ħ) coef`. | THEOREM |
| `rescaled_bound` | Algebra: `|A + coef·curv| ≤ τ`, `A = −κ(Q − D)`, `κQ = coef·α·q` ⇒ for every `c'`, `|curv − (1 − c')αq| ≤ (τ + κ|D − c'Q|)/coef`. | THEOREM |
| `LadderLinkBall.deltaA_eq`, `LadderLinkBall.einstein_rescaled` | In AM's ball, per frame, under `SectorIsArea`, the deficit and `BallModularEnergy` in that frame: **`|(G + λg)(u,u) − (1 − c') 8πG (T(u,u) + X)| ≤ (τ + (a/E)|D_u − c'Q_u|)/coef`** for every `c'`. `D_u = c'Q_u` exactly rescales `G` by `1 − c'` (AH (c)(iii)). | THEOREM under the per-frame hypotheses |
| `coupling_tendsto_of_ratio` | Along a filter with `q → ∞` and `D/Q → c'`: `curv/(αq) → 1 − c'`. | THEOREM |
| `coupling_tendsto` | **Integer-ladder matter, the entropy-linear family: `(G + λg)(u,u)/(8πG q_u) → 1/β₀`** along any family of frames with `q_u → ∞` on which the deficit and the whole-link equation hold. Einstein's equation with `G_eff = G/β₀`. | THEOREM |
| `coupling_limsup` | Any integer-ladder matter: eventually the ratio is `< 1/β₀ + ε`. The coupling cannot exceed `G/β₀`. | THEOREM |
| `rescaling_at_fold` | `1 − 1/β₀ → 0` and `1/β₀ → 1` as `β₀ → 1⁺`; at `β₀ = 1` there is no ladder state (`Σ 1/n` diverges). | THEOREM |

The exact asymptotic statement, plainly. The remainder is not bounded over frames (`D_u − c'Q_u = (1 − β)⟨H⟩_β − log ζ(β) + c(β₀)`, which falls like `−log Q_u` by the residue of `ζ`; that rate is not formalised), but it is a fixed fraction of the signal to `o(Q_u)`. So the large-boost limit of the time–time equation is Einstein's with Newton's constant multiplied by `1/β₀`. What it means: the coupling the links see is the fraction of the matter's modular energy that becomes entanglement, `1/β₀`; the rest becomes distinction from the reference and moves no links. It is `1` only at the fold, where the reference is not a ladder state. COMPARISON (cited, not formalised): Bost and Connes (1995), for `0 < β ≤ 1` the prime system has a unique KMS state, of type III₁; that state, not a ladder state, is what exists at and beyond the fold.

The frames these theorems use are a family on which the link counts follow the signal. In one `LadderLinkBall` (finite link sector) no such family exists with `q_u → ∞`: see (e).

### (d) The ball of section AL (step 4)

| Result | Statement | Status |
| --- | --- | --- |
| `ball_no_state` | A ball with `ℓ ≤ ℓ₁ = (d + 1)ħ/(2πε₀)` reads its matter at `β(ℓ) ≤ 1` (AL's `hot_iff_small`), where the integers have no ladder state. | THEOREM |
| `inv_ballBeta` | **`1/β(ℓ) = ℓ₁/ℓ`**. | THEOREM |
| `ball_coupling` | For `ℓ > ℓ₁`: `β(ℓ) > 1`, the fraction is `1 − ℓ₁/ℓ`, and the coupling factor `ℓ₁/ℓ` falls strictly as the ball grows. | THEOREM |

READING (folds 2–4, premise 25). Premise 25: "Four-dimensional spacetime is the place of synchronisation"; the cold side is where the primes are separate (fold 3). With AL's unit the reference of a ball's matter is `β(ℓ) = ℓ/ℓ₁`. In a ball smaller than `ℓ₁` the matter is on the hot side: no ladder state, the one symmetric state of fold 2, and AL's room. At `ℓ₁` the reference sits at the fold and the whole-link equation carries Newton's constant unrescaled. In a ball larger than `ℓ₁` the matter is read on the cold side, synchronised into separate primes, and one integer ladder carrying the whole signal converts only `ℓ₁/ℓ` of it into entanglement: the equation acquires the coupling `G ℓ₁/ℓ`. So on this route the time–time equation is exact at the fold-sized ball and runs with ball size above it.

CONFLICT. Newton's constant does not run with the size of the region it is measured over (laboratory torsion balances and planetary orbits agree), and AL's own numbers put `ℓ₁` at `0.16 μm` for `ε₀ = 1 eV`, giving `G_eff/G ≈ 10⁻⁷` for a one-metre ball. So "one integer ladder carries the ball's whole signal" and "the coupling does not run" are incompatible. What each piece would need:

1. **Many systems (AL's `many_systems`).** The fraction `1 − 1/β₀` is a large-charge-per-system statement. With `M` independent systems sharing the signal, each takes `Q/M`; when `Q/M` is small against the reference's heat capacity the remainder is `D ≤ Q²/(MC)` (AM's `many_modes`, AL's `many_systems` for finite systems), so `c' → 0` and the coupling is `G` at any `β₀`. Compatibility needs the number of independent prime systems in a ball to grow at least as fast as its signal, `M ≫ Q(ℓ)/C(β(ℓ))`. Not shown for the integer ladder itself (`many_systems` is proved for finite systems).
2. **The reference unit.** A coupling `G/β₀` constant across balls needs `β(ℓ)` constant, i.e. `ε₀ ∝ 1/ℓ`; AL's `ballUnit_unique` excludes that for `BallModularEnergy` with a fixed `ε₀`.
3. **Every ball at the fold.** If the matter's reference were at `β = 1` in every ball (AH's READING B), the coupling would be `G` everywhere, but there is no ladder state there, and `BallModularEnergy` fixes `β = 1` only at `ℓ₁`.

Option 1 is the one no theorem excludes.

### (e) The link side (step 5)

| Result | Statement | Status |
| --- | --- | --- |
| `LadderLinkBall.stress_vacuum_of_linear_entropy` | Any ladder matter with `D_u ≤ c'Q_u + C`, `c' < 1`, in every rest frame: `BallModularEnergy` and the balance force **`T ∝ g`**. No `SectorIsArea`, no deficit: the matter takes at least `(1 − c')Q_u − C` nats and the finite link sector gives at most `log|A|`. | THEOREM |
| `ballRef_p`, `int_ball_stress_vacuum` | Integer matter with boost charge `b log n` (reference `β₀ = 2πb/ħ > 1`) whose state in every frame is a Gibbs state of the integers: **`T ∝ g`**. | THEOREM under `BallModularEnergy` |
| `rescaledForm`, `rescaledForm_quad`, `window_rescaled` | `d = 4`; in AN's ten probe frames (`u⁰ ≤ 3`), `SectorIsArea`, the deficit within `τ`, `BallModularEnergy`, and `|D_u − c'Q_u| ≤ Δ`: **every entry of `G_ab + (λ + (1 − c')αX) g_ab − (1 − c')α T_ab` is at most `8(τ + (a/E)Δ)/coef`**. | THEOREM under the probe-frame hypotheses |
| `abs_remainder_sub_le` | The integers' `Δ`: for a Gibbs move and any `β' ∈ (1, β₀]`, `|D − (1 − 1/β₀)Q| ≤ max(c(β₀), ((β' − 1)/β₀)Q + log ζ(β'))`. | THEOREM |

What the integer ladder changes on the link side. AM's `curvature_vacuum_finite_links` stands unchanged (`G + λg ∝ g` for a finite link sector, whatever the matter). The integers make the wall bite earlier: with one mode the matter's entropy was logarithmic in its charge and a finite link sector could pay it; with the integers the entropy is linear in the charge, and the balance alone forces `T ∝ g` (`int_ball_stress_vacuum`). Both walls now say the same thing from the matter side and the link side: in every rest frame at once, the links must supply entanglement in proportion to the signal. The window form uses ten frames, meets neither wall, and gives the whole tensor with matter with coupling `G/β₀` to within `8(τ + (a/E)Δ)/coef`, `Δ` from `abs_remainder_sub_le` at the probes' largest charge.

### Named hypotheses (AR)

None new. `SectorIsArea`, the deficit (`LinkDeficit τ`, per frame in `einstein_rescaled` and `window_rescaled`) and `BallModularEnergy` are AH's, on AM's `LadderLinkBall`. `coupling_tendsto` and `coupling_limsup` take the deficit and the whole-link equation as hypotheses on a family of frames (functions), because one finite link sector cannot host the family (e).

### NOT SHOWN (AR)

* The elementary bounds `1/(β − 1) ≤ ζ(β) ≤ β/(β − 1)` and `⟨H⟩_β ≍ 1/(β − 1)` (only divergence is used).
* The prime system at and beyond the fold: Bost–Connes' unique KMS state for `β ≤ 1` as the limit of the cuts, its type III₁ algebra and modular flow (COMPARISON only).
* `many_systems` for the integer ladder (infinitely many levels), and how many independent prime systems premise 4's whole puts in a ball.
* A link sector of unbounded capacity hosting `coupling_tendsto`'s family in one ball.
* Non-diagonal states of the integer ladder.

### Referee objections (AR)

1. **"A Hagedorn density of levels is a pathology; physical matter has polynomial density"** (referee). The levels here are the whole prime system's configurations, not one particle's spectrum; their count below `E` is `⌊e^E⌋` exactly. The theorem says what such matter does in the whole-link equation; whether a ball's matter is one such system or many is item 1 of (d).
2. **"`G/β₀` is a prediction that G runs, which is false"** (referee). It is the coupling for one integer ladder carrying the ball's whole signal, stated as a CONFLICT with what each piece would need; the many-systems reading removes it.
3. *My view.* The integers are exactly the matter AM asked for, and they answer with a clean number: the fraction of the signal that becomes entanglement is `1/β₀`, the distance of the reference from the fold. That the coupling is unrescaled exactly at the fold-sized ball is the sharpest link so far between the first fold and Newton's constant; the conflict says the ball's signal must be shared among many independent systems for it to hold at every scale.
## AS. The fold as a commitment about the whole

Lean: `RegistrationHeat/FoldedWhole.lean` (namespace `FoldCommitment`). Rung: the whole, stated as the limit of a sequence of finite cuts, each one of section Z's `ExchangeBall`s; the geometry at one point. No finite model of the fold is built here: the cuts are images of the whole, and the commitment is not asked of any of them.

**The commitment. DRAFT COMMITMENT (lead), not an author premise.** "A fold locks energy out of exchange. Seen as a record the locked energy is information; seen as an order it is synchronisation, time; seen as geometry the exchange that remains is short by exactly what was locked." Only the geometric face is formalised here; AT adds the record and order faces on the same whole. In section Z's terms the exchange that remains is the link sector, what was locked is the matter sector, and "short by exactly what was locked" is `δS_area + δS_matter = 0`: Z's `Equilibrium`. AS states it once, for the whole.

**Verdict, plain words first.** Stated about the whole, the commitment gives Einstein's equation exactly, with the cosmological term the limit of the cuts' values, and that limit exists as part of the conclusion (`FoldedWhole.einstein`). No finite cut carries it when the stress is not a multiple of the metric: no cut satisfies `Equilibrium` with `ExactLinkDeficit` (`finite_cut_short`), no cut satisfies `LinkDeficit τ` for any `τ` (`no_cut_counted`), and every cut falls short, in some rest frame, by more than any bound given in advance (`cut_defect_unbounded`, `cut_misfit_unbounded`), with the explicit lower bound `(2π/ħ) coef |T(u,u) + X| − E |L|` (`defect_ge`): the entropy the locked matter asks for, less the whole entanglement the cut's links can give. The cuts must grow: their link entanglement per deficit coefficient tends to infinity (`capacity_tendsto`). The commitment is consistent with matter: for every symmetric `T` there is a folded whole with stress `T` (`matterWhole`), dust included (`exists_matter_whole`). One correction to the brief: it asked for `counted` as "each cut satisfies `LinkDeficit τ_n` with `τ_n/coef → 0`". That form is itself a finite model of the fold and forces vacuum: a cut's link set is finite, so its area change is bounded over all frames (`linkGain_abs_le`), and a deficit bounded over all frames makes `G + λg ∝ g` (`curvature_vacuum_of_linkDeficit`). So `counted` is stated, like `locks`, frame by frame in the limit.

### (a) The whole as the limit of its cuts

`FoldedWhole d V L S ι`: cuts `cut n : ExchangeBall d (V n) (L n) (S n) (ι n)`, each on its own finite types, sharing one Einstein tensor `G`, one stress `T`, one `ħ` and one entanglement per area `η = E/a` (so one `G_N = 1/(4ħη)`). Each cut keeps its own ball radius `ℓ`, reference curvature `λ`, `X`, graphs, link states and matter sector; none of them is asked to converge. With `coef_n = Ω_{d−2} ℓ_n^d/(d² − 1)`, `misfit_n(u) = δA + coef_n (G + λ_n g)(u,u)` (the link count against Jacobson's deficit formula) and `defect_n(u) = δS_area + δS_matter`, the fields are:

* `counted`: in every rest frame `u`, `misfit_n(u)/coef_n → 0`;
* `locks`: in every rest frame `u`, `defect_n(u)/coef_n → 0`: the exchange is short by exactly what was locked, in the limit;
* `energy`: every cut satisfies `BallModularEnergy` (section Z's named hypothesis, unchanged).

The normalisation by `coef_n` is what the proof needs; with `ℓ` shared it is a constant factor and `locks` is literally `δS_area + δS_matter → 0` (`locks_of_shared_ℓ`).

### (b) What the commitment gives

`frame_identity` (an identity under `BallModularEnergy` alone): in every rest frame of one cut, `(G − 8πG T)(u,u) − (λ + 8πG X) = misfit(u)/coef − defect(u)/(η coef)`. Both defects enter linearly. `einstein_with_defects` generalises `einstein_within_links`: a misfit within `τ` and a defect within `e` in every frame give `G + Λg = 8πG T` exactly with `|Λ − (λ + 8πG X)| ≤ τ/coef + e/(η coef)`. For the whole, the identity in frame `u` says `λ_n + 8πG X_n → (G − 8πG T)(u,u)` (`lam_tendsto`); every rest frame sees the same limit, so `(G − 8πG T + Λ g)(u,u) = 0` on all rest frames and `G + Λ g = 8πG T` with `Λ = lim (λ_n + 8πG X_n)` (`FoldedWhole.einstein`).

### (c) No finite cut carries it

For `T` not a multiple of `g`:

* `finite_cut_short`: no cut satisfies `Equilibrium` and `ExactLinkDeficit` (from `exact_link_deficit_stress`: integer link counts and a continuous deficit formula);
* `no_cut_counted`: no cut satisfies `LinkDeficit τ` for any `τ` (`curvature_vacuum_of_linkDeficit` with the whole's equation: `G ∝ g` would give `T ∝ g`, `stress_vacuum_of_curvature`);
* `cut_defect_unbounded`, `cut_misfit_unbounded`: in every cut, for every `K`, some rest frame has defect, and some has misfit, above `K`. The bounds are explicit: `|defect(u)| ≥ (2π/ħ) coef |T(u,u) + X| − E|L|` (`defect_ge`) and `|misfit(u)| ≥ coef |(G + λg)(u,u)| − a|L|` (`misfit_ge`). `locks` and `counted` therefore converge frame by frame and never uniformly over the frames;
* `capacity_tendsto`: `E_n |L_n| / coef_n → ∞`. For two frames `u, e₀`, eventually `E_n|L_n|/coef_n ≥ (π/ħ)|T(u,u) − T(e₀,e₀)| − 1`, and `T(u,u)` is unbounded over rest frames.

### (d) Consistency

`flatWhole`: flat space, `T = 0`, every cut one link. `matterWhole`: for every symmetric `T`, a folded whole with stress `T` and `G = 2πT` (`ħ = η = 1`, `Λ = 0`). Cut `n` has `2M_n` links, `M_n E_n ≥ n`, each link the pure pair `diag(√p_n, √(1 − p_n))` with entanglement `E_n = H(p_n)`, `p_n = 1/(n + 2)`, and area per link `a_n = E_n`; in frame `u` the region cuts the deficit formula's count rounded to whole links and clamped to `M_n` either side of the reference; the matter is one two-level state with modular Hamiltonian its boost charge, moved in the direction that changes the charge by `coef T(u,u)`. For a fixed frame the clamp is inactive once `n ≥ coef |2πT(u,u)| + 1`, and the misfit is then at most one link's area `E_n → 0` (`matterCut_misfit_le`); the defect equals the misfit (`matterCut_defect`). `exists_matter_whole`: dust at rest is carried (`dust_not_vacuum`). What the witness is: an inhabitant of the structure, showing the three fields are compatible with matter and with each other. What it is not: the link graphs are chosen per frame to fit, as `ExchangeBall` permits. AU (`geometricWhole`) builds a folded whole whose link counts are read off a geometry's slices, frame by frame (AN's `SliceCountedIn`), for the Einstein static universe, and whose matter moves are states for each fixed frame once the ball is small; one fixed two-level sector suffices because the charge asked shrinks with the ball, and no cut realises every frame (`no_cut_realises`).

### (e) The earlier walls, re-read

Each of AD, AH, AM and AN found that a finite object asked to carry the equation in every rest frame yields vacuum. Read with AS, each is the statement that a finite cut is short of the whole, of the kind `finite_cut_short` and `no_cut_counted` prove for `ExchangeBall`; the structures differ, so this is a reading, not a formal instance, except where stated. AD's `finite_charge_forces_vacuum`: a matter sector whose variation in every frame is a realised state has bounded charge, so `T ∝ g`; in AS terms the matter half of `defect_ge`'s demand, `(2π/ħ) coef |T(u,u) + X|`, is unbounded over frames and a bounded charge cannot meet it in one cut. AH's `prime_cold_obstruction`: for the prime cuts at `β = 2π` the whole-link remainder `D` is at least a third of the signal; that is a lower bound on one cut's defect, which AS permits in every cut provided it vanishes per coefficient in the limit; read with AH's remainder in the place of AS's defect, a sequence of prime cuts held at one cold-side `β` would not satisfy `locks`. AM's `curvature_vacuum_finite_links` and `stress_vacuum_finite_links`: a finite link sector caps the links lost in every frame; AS's `curvature_vacuum_of_linkDeficit` is the same wall for `ExchangeBall` (`linkGain_abs_le`: `|link gain| ≤ |L|`), and `capacity_tendsto` is its quantitative form for the whole. AM's `remainder_ratio_tendsto` (`D/Q → 1` for one mode): the entropy a finite set of modes can take grows like the logarithm of the charge, so the defect of one such cut grows with the boost; again a lower bound per cut. AN's `slice_window_bounded_iff`: the slice curvature is bounded over all rest frames exactly when `G ∝ g`; `einstein_within_window` holds on a window of frames to a tolerance. In AS terms a window is a finite image in the frames, as a cut is in the links, and `cut_misfit_unbounded` is the same wall for the misfit. So the walls are not failures of the route: they are theorems that the commitment belongs to the whole and no finite image carries it, and AS gives the size of the shortfall.

## AT. The record and order faces of the commitment

Lean: `RegistrationHeat/ThreeFaces.lean` (namespace `ThreeFaces`). Rung: the whole, stated as the limit of a sequence of finite cuts, on AS's `FoldedWhole`; for the finite-change form of the record face, sequences of AH's `WholeLinkBall`s; for the order face, the static metric `−N² (dx⁰)² + |dx|²` of `Geometry.StaticEinstein` at one point. No finite model of the fold is built; every statement about the whole is a statement about the limit of its cuts.

**The commitment. DRAFT COMMITMENT (lead), not an author premise.** "A fold locks energy out of exchange. Seen as a record the locked energy is information; seen as an order it is synchronisation, time; seen as geometry the exchange that remains is short by exactly what was locked." AS formalised the geometric face. AT formalises the other two on the same whole and asks whether the three are one quantity.

**Verdict, plain words first.** The locked quantity is the modular energy a cut's matter takes up, `Q_n(u) = (2π/ħ) δ⟨B⟩`; under `BallModularEnergy` it is `(2π/ħ) coef_n (T(u,u) + X_n)` (`locked_eq`, `locked_per_coef`). The record face and the geometric face are this one quantity, frame by frame: the entropy the exchange lost, per coefficient, tends to `Q_n/coef_n` (`geometric_face`), and the entropy the matter gained is `Q_n` on every cut (`record_face`). The order face is the same quantity read over several rest frames at once, not in one: in the static frame it is the lapse equation's source, `α((d − 2) T₀₀ + tr_g T) − 2Λ` (`order_face`), and it is a fixed combination of `Q_n/coef_n` over `2d − 1` rest frames (`order_face_locked`), or of the area deficits over the same frames (`order_face_geometric`). Read on a static metric it is `(d − 2) ΔN/N`, the count-ratio lapse's left side (`static_order_face`). `three_faces` states all of this as one theorem. The draft needs one CORRECTION: the order face involves the pressures, which the locked energy of the static frame does not see (`order_face_not_local`).

### (a) The ledger

Per cut and frame there are four numbers: the link sector's entropy change `s_A`, the matter's `s_M`, the locked energy `Q`, and the information the matter's change leaves unread, `D` (its relative entropy from its reference). Section T's first law ties them: `s_M = Q − D`. `ledger_identity`: the shortfall of the exchange against what was locked is the equilibrium defect plus the information, `s_A + Q = (s_A + s_M) + D`. `ledger_iff`: along any sequence whose defect per coefficient tends to `0`, the shortfall per coefficient tends to `0` exactly when the information per coefficient does; `ledger_iff_of_info` is the other pairing. So "the exchange is short by exactly what was locked" and "all locked energy is accounted as entropy moved, none left as unread information" are one statement once the balance holds, and two once it does not.

### (b) The record face on AS's cuts

AS's cuts are first-order: the matter moves along `ρ + ε δ` and `δS_matter` is a derivative at `ε = 0`. There the first law has no relative-entropy term: `info = Q − δS_matter = 0` in every frame of every cut (`info_eq_zero`, from `CutEquilibrium.deltaS_matter_eq`), so the shortfall is the defect (`shortfall_eq_defect`) and `locks` is literally "the shortfall per coefficient tends to `0`" (`locks_iff_shortfall`). The tempting form "`D_n/coef_n → 0` exactly when `locks` holds, given `counted`" is false on these cuts: `D_n` is `0` identically and `locks` is a field that can fail. What is true is the ledger: on first-order cuts the record face holds on every cut, and all the content of the commitment sits in the defect. `record_face`: `δS_matter,n = Q_n` and the information is `0`, for every cut and frame.

### (c) The record face with finite changes

AH's whole-link balls change the matter by a finite reversible change of the ball, product to product. There the roles swap: the defect is `0` on every cut (`WholeLinkBall.balance`) and the information is `D(σ_u ‖ ρ)`, which is not `0`. `wholeLink_shortfall_eq_info`: per cut, `ΔS_links + Q = D`. `wholeLink_record_iff` (no hypothesis): along any sequence of such cuts the exchange is short by exactly what was locked in the limit exactly when the information per coefficient tends to `0`. This is the record face's iff, and it lives on the finite-change cuts. Read with section Y's `info_eq_locked` (`I = β L − D`): in the limit the locked energy is information only through the entropy it moves; the relative-entropy term must vanish per coefficient.

OBSTRUCTION, `prime_record_face`: if every cut's matter is a prime cut at `β = 2π` (AH's `prime_ball_obstruction`, `D ≥ E k/3`), links carry `E ≥ ln 2` and `SectorIsArea` holds, then the record face in the limit forces the links lost per coefficient and the locked energy per coefficient to `0` in that frame (`prime_info_ge`: `0 ≤ E k ≤ 3 D` on every such cut). The mismatch, stated exactly: AH's prime cuts at `β = 2π` and the commitment are compatible only for matter whose `T(u,u) + X_n` tends to `0`. For them to carry matter, a piece must supply one of what AL and AR found: the matter read on the hot side (`hot_side_room`), many independent systems sharing the charge (`many_systems`), or AS's first-order presentation, where `D` is second order in the change.

### (d) The order face

Premise 25: time is what the oscillators do as they synchronise. AB made the lapse the ratio of a record's count to a reference record's count (`StaticRates`, `redshift`, `assemble_unique`). In the static frame the field equation for that ratio is the trace-reversed time–time component of Einstein's equation (`StaticEinstein.lapse_equation`): `(d − 2) ΔN/N = α((d − 3)ρ + tr S) − 2Λ`. AT names its left side on the whole, `orderFace W = (d − 2) G₀₀ + tr_g G` (which is `(d − 2) Ric(e₀, e₀)`).

* `order_face`: with AS's `Λ`, `orderFace = α((d − 2) T₀₀ + tr_g T) − 2Λ`. For `d = 4`, `Λ = 0`, with `T₀₀ = ρ` and `tr_g T = −ρ + tr S`: `2 ΔN/N = 8πG(ρ + tr S)`, the familiar `ΔN = 4πG N (ρ + tr S)`.
* `probeCombo`: the combination `(8/9) Σᵢ (f(u_i⁺) + f(u_i⁻)) − ((16n + 18)/9) f(e₀)` of a function's values at `e₀` and the rest frames `u_i^± = (5/4) e₀ ± (3/4) eᵢ`. On a quadratic form it returns `(d − 2) M₀₀ + tr_g M` (`probeCombo_quad`); on a constant `c` it returns `−2c` (`probeCombo_affine`).
* `order_face_locked`: `probeCombo(Q_n/coef_n)/η − 2λ_n → orderFace`. The locked quantity fixes the order face.
* `order_face_geometric` (`counted` only, no `locks`): `probeCombo(−δA_n/coef_n) − 2λ_n → orderFace`. The link counts fix it too.
* `static_order_face` (the trivial direction): if the whole's `G` and `T` are the orthonormal-frame components at `p` of the Einstein tensor and a stress of `staticOf U` (`∂₀U = 0`, flat link geometry), the lapse equation holds at `p` with AS's `Λ`, and `orderFace = (n − 1) ΔN/N`.

**NOT SHOWN: the converse.** Whether each cut's count-ratio lapse converges, and whether its limit is the lapse of the limit metric, cannot be asked in the library as it stands, for two reasons, both about missing objects and not about a failing claim. An `ExchangeBall` carries no record counts (no `TickCount`), so no cut has a lapse of its own. A `FoldedWhole` is data at one point, and the lapse equation needs `ΔN`, a neighbourhood. The missing cut-level object is a family of records `A_n : X → TickCount` with `LapseRate.StaticRates A_n R_n N_n` on a neighbourhood `X` of the point, tied to the cut's link counts. None is built here; a finite stand-in would be a low-dimensional model of the fold.

### (e) One quantity, and the correction

`three_faces`: for a `FoldedWhole`, with AS's `Λ`, in every rest frame (i) `Q_n(u)/coef_n = (2π/ħ)(T(u,u) + X_n)`; (ii) geometry: `−δS_area,n/coef_n − Q_n/coef_n → 0`; (iii) record: `δS_matter,n = Q_n` and the information is `0`; and in the static frame (iv) order: `probeCombo(Q_n/coef_n)/η − 2λ_n → orderFace = α((d − 2) T₀₀ + tr_g T) − 2Λ`. So the three faces are one quantity, the function `u ↦ Q(u)` on rest frames, and not three hypotheses: the record face is a theorem on every cut, the geometric face is `locks`, and the order face follows from either `locks` (through `FoldedWhole.einstein`) or `counted` alone.

**CORRECTION to the draft wording.** The order face is not fixed by the locked quantity of the frame it is read in. `order_face_not_local`: the folded wholes carrying dust and carrying a perfect fluid of the same energy density (`matterWhole` for each) have the same `Q_n(e₀)/coef_n` on every cut and order faces differing by `2πn`. The lapse is sourced by `ρ + tr S`; the static frame's locked energy is `ρ` alone, and the pressures enter only through the locked energy of the boosted frames. A wording that matches the theorems: "A fold locks energy out of exchange, in every rest frame. Seen as a record, the energy locked in a frame is entropy moved, with no information left unread in the limit; seen as geometry, the exchange that remains in that frame is short by exactly what was locked there; seen as an order, the clock ratio of the static frame is fixed by the energy locked in all rest frames together, its density and its pressures." DRAFT, the lead's.
## AU. A folded whole whose links are read off a geometry

Lean: `RegistrationHeat/GeometricWhole.lean` (namespace `GeometricWhole`). Rung: the whole, stated as the limit of a sequence of finite cuts (`ExchangeBall`s on finite types), as in AS; the geometry at one point. The commitment is AS's DRAFT COMMITMENT (lead), geometric face, stated only in the limit.

**Verdict, plain words first.** AS's witness chose each frame's link graph to fit the deficit formula. Here the links are read off a geometry: in every frame, the ball of cut `n` cuts the number of links that the fixed-volume sphere of that frame's own slice has area for, rounded to whole links (AN's `SliceCountedIn`), and the reference ball cuts the round slice's sphere (AE's `ReferenceCounted`). The cuts shrink their balls (`ℓ_n → 0`) and take more links per ball as they shrink (`a_n = o(ℓ_n⁴)`). For each fixed rest frame the slice enters the cut's window once `ℓ_n` is small, so `counted` holds frame by frame (`counted_of_slices`). For the Einstein static universe with its dust, the cuts so built, with matter whose moves are states, form a `FoldedWhole` (`geometricWhole`), and `FoldedWhole.einstein` returns `G + Λg = 8πG T` with `Λ = 1/a²` (`geometricWhole_einstein`). The geometry is given, not derived: this is consistency, a model of the whole's commitment by cuts whose links are read off one geometry. No cut carries the commitment: none counts every frame (`geometricWhole_no_cut_counted`), and none realises every frame's matter move as a state (`no_cut_realises`). Each of these is the expected failure of a finite cut, proved.

### (a) Counted from the geometry

`counted_of_slices`: cuts at a point of curvature `P` (`einstein = P.einstein`), reference curvature `λ = 3K'`, radii `ℓ_n → 0`, link tolerances with `τ_n/coef_n → 0`. If in every rest frame `u`, for all large `n`, cut `n` satisfies `SliceCountedIn` with `R_u = sliceScalar P u` and `τ_n`, and for all large `n` the reference counts the slice `K'`, then `misfit_n(u)/coef_n → 0` in every rest frame. The bound per coefficient is `tol(R_u/6, K', τ_n, ℓ_n)/coef_n = 2τ_n/coef_n + (9/2)((R_u/6)² + K'²)ℓ_n²` (`tol_div_coef`), from AN's `slice_deficit_in_frame` and `gauss_scalar`. The hypothesis is eventual and frame by frame, which is what a finite cut can meet: AN's `slice_window_bounded_iff` says no fixed `ℓ` puts every frame in the window when `G ∝̸ g`.

### (b) Locks: the exact condition, and the moves as states

`locks_iff`: given `counted` and `BallModularEnergy` for every cut, `locks` holds in frame `u` exactly when `λ_n + 8πG X_n → (G − 8πG T)(u, u)`. So `locks` is a condition on the geometry and the cuts' reference values: the first-order matter entropy contributes exactly what `BallModularEnergy` fixes.

The task's second-order form concerns the whole move, not the rate. `finiteMatter = S(fam u 1) − S(ρ)` is the entropy the matter gains when frame `u`'s move is carried out in full, and `remainder = (2π/ħ)δK − finiteMatter` is what the first law predicts less what is gained. `finite_defect_eq` (identity): the whole move's defect is `defect − remainder`. For AS's two-level matter at `β = 2π`, a move by `|t| ≤ qm` is a state (`famM_one`), and `twoRemainder_bounds`: the remainder is the relative entropy of the weights, `Σ_c σ_c (log σ_c − log p_c)` with `σ = (p₀ − t, p₁ + t)`, and `0 ≤ D ≤ t²(1/p₀ + 1/p₁)`. The charge a cut is asked for in frame `u` is `coef_n (T(u,u) + X)`, which tends to `0` with `ℓ_n`; so for each fixed frame the move is eventually a state and `D_n(u)/coef_n ≤ coef_n (T(u,u) + X)² (1/p₀ + 1/p₁) → 0`. One fixed two-level matter sector is enough for every fixed frame: the truncations growing with `n` that the task allowed for (AJ, AM) are not needed, because the charge asked shrinks with the ball.

### (c) The Einstein static universe

`esuCut a n`: `G` the static round slice's Einstein tensor at a point, `k = 1/a²` (`geometricWhole_is_esu`: AK's `frameEin 0 (esuV a) p`), `T` dust at rest of density `ρ₀ = 1/(πa²)` (the library's `esuT a ρ₀`), `ħ = η = 1` so `8πG_N = 2π` and `8πG ρ₀ = 2/a²`. Radius `ℓ_n = min(a/4, 1/2)/(n + 1)`. Links of entanglement and area `a_n = ℓ_n⁵`, each the pure pair `diag(√p_n, √(1 − p_n))` with `H(p_n) = a_n` (`exists_bias`). Reference: the static frame's round slice, `λ = 3k`, holding the dust at rest, `X = −ρ₀`. In frame `u` inside the window `16|R_u/6|ℓ_n² ≤ 1` the ball cuts `round(polyArea(R_u/6, r_u)/a_n)` links, `r_u ≤ 2ℓ_n` the radius whose second-order ball has the flat volume (`fixedRadius_spec`, from `exists_poly_fixed_volume`); `esuCut_slice` is `SliceCountedIn` with `τ = a_n`. The reference cuts `round(sphereArea(k, r')/a_n)` links (`esuCut_reference`). Matter: AS's two-level state, moved in frame `u` by the charge `coef_n (T(u,u) + X) = coef_n ρ₀ Σᵢ uᵢ²`.

Then: `esu_counted` (§(a) with `a_n/coef_n = 15ℓ_n/(4π) → 0`); `esu_frame_value` (every rest frame sees `(G − 2πT)(u,u) = 1/a²`) and `esuCut_lam` (every cut's `λ + 2πX = 3/a² − 2/a² = 1/a²`), so `esu_locks` by `locks_iff`; `geometricWhole`, the `FoldedWhole`; `geometricWhole_einstein`: `λ_n + 8πG X_n → Λ`, `G + Λg = 8πG T`, `Λ = 1/a²`. For the whole moves: `esu_realised` (eventually in `n`, frame `u`'s move at `ε = 1` is the state `ρ + δu`), `esu_remainder` (`D_n(u) ≥ 0`, `D_n(u)/coef_n → 0`), `esu_locks_finite` (`locks` for the whole moves).

CHOICES, stated in `esuCut`'s docstring: outside cut `n`'s window the cut is given no fixed-volume sphere and its ball cuts no links in that frame (those frames are not read off the slice by that cut, and every fixed frame enters the window later); the sequences `ℓ_n` and `a_n = ℓ_n⁵`; `ħ = η = 1`; the two-level matter at `β = 2π`; the matter direction built to carry the charge `BallModularEnergy` asks for. `ExchangeBall`'s `graph` is a function of the frame, so the graphs are built (staircase graphs with the prescribed cut counts), not only the counts.

### (d) What each cut cannot do

`no_cut_realises` (any `FoldedWhole` with `T ∝̸ g`): for every cut some rest frame's charge `coef_n (T(u,u) + X_n)` is reached by no state of the cut's finite matter sector (from AD's `finite_charge_forces_vacuum`); `geometricWhole_no_cut_realises` is the instance. `geometricWhole_no_cut_counted`: no cut of the geometric whole satisfies `LinkDeficit τ` for any `τ` (AS's `no_cut_counted`). Both are the expected shortfall of a finite cut; the whole carries the commitment and the cuts reach it frame by frame.

### (e) What it shows and does not

It shows that the commitment's two limit fields can both be met by cuts whose link counts are read off one geometry's slices, frame by frame, and whose matter moves are states, and that the limit then returns that geometry's equation with its `Λ`. It does not derive the geometry: the Einstein static universe, its dust and `Λ = 1/a²` are given, and the cuts are built to count them. It is consistency, not derivation. The reading of the reference as the static frame's own round slice holding the dust at rest (`λ = 3/a²`, `X = −ρ₀`) is one choice; any `λ_n + 8πG X_n → 1/a²` passes `locks_iff`.
## AV. Every cut points toward the whole

Lean: `RegistrationHeat/CutDirection.lean` (namespace `CutDirection`). Rung: the whole, as the limit of AS's finite cuts, each cut's change in a frame realised as a reversible change of the ball (AP's `SectorBall`); the geometry at one point. No finite model of the fold is built: the cuts are images of the whole, and the results are statements about every cut and about their limit.

**Verdict, plain words first.** AS proved that no finite cut carries the commitment, but only through `|defect|`, with no sign. AP proved a sign for one cut: the relative entropy `D` and the correlation `I` are `≥ 0`. Put together on the whole, the shortfall has a direction. Define a cut's *shortfall* in frame `u` as what the matter asks of the curvature less what the curvature gives, `coef · 8πG (T(u,u) + X) − coef · (G + λg)(u,u)`. (1) When a cut's change in frame `u` is a reversible change of the ball, its defect is `D + I` exactly (`defect_eq_of_carries`), so `≥ 0`, and the shortfall is at least minus the cut's link-count grain, `shortfall ≥ −misfit` (`shortfall_ge`). (2) In the whole the shortfall is one number per cut, the same in every rest frame: `coef_n (λ_n + 8πG X_n − Λ)` (`shortfall_eq_lam`). So one carried frame fixes the sign in all frames (`direction`), and the cuts' cosmological values sit above the whole's `Λ`, less the grain (`lam_ge`). (3) If `T` is not a multiple of `g`, from some cut on every cut has a rest frame where its defect is strictly positive, so its `Equilibrium` fails there, and its shortfall in every frame lies strictly above that frame's grain (`no_map`). (4) The shortfall per coefficient, the grain per coefficient and `(D + I)` per coefficient all tend to `0` (`toward`, `remainder_tendsto`). `points_toward_whole` states the four together: the sign is fixed for every cut, and it reaches zero only in the limit. (5) The side is fixed by Klein's inequality and subadditivity alone, at every `β`, on both sides of the first fold (`remainder_sign_every_beta`). The first fold's side decides something else: whether the cuts approach the whole. A remainder held at a fixed fraction of the signal is not a directed whole (`not_fixed_fraction`).

Two corrections to the brief. (a) It asked for `shortfall ≥ −τ_n` in every frame for every `n`. No cut can carry every frame when `T` is not a multiple of `g` (`no_cut_carries_every_frame`, from AD's `finite_charge_forces_vacuum`: a finite matter sector has a bounded charge), so the realisation is asked frame by frame, from some cut on, as AS asks `counted` and `locks`. Because the shortfall is the same in every frame, this costs nothing: one carried frame gives the sign in all of them. (b) It suggested strictness from `finite_cut_short`/`defect_ge`. The proof uses the strict case of Klein's inequality instead: `D = 0` only if the matter returns to its reference state, which moves no charge. This is stronger than `finite_cut_short`, which needed `ExactLinkDeficit` as well.

### (a) The end state of a reversible change is faithful

| Result | Statement | Status |
| --- | --- | --- |
| `posDef_partialTraceRight`, `posDef_partialTraceLeft` | A partial trace of a faithful state is faithful. | THEOREM |
| `Sector.ρL_faithful`, `Sector.joint_faithful` | The link sector's start `c_L · 1` is faithful; a unitary of the ball from `ρ_L ⊗ ρ` ends in a faithful state. | THEOREM |
| `Sector.margL_faithful`, `Sector.margM_faithful`, `Sector.corr_nonneg'` | Both end marginals are faithful, so AP's `I ≥ 0` holds in every frame with no hypothesis. | THEOREM |

### (b) One cut, one frame

`Carries B Sb u` (definition): the sector ball `Sb` carries the cut `B` in frame `u`. They share `ħ`, the link sector's entropy change in the reversible change of the ball is the cut's area-side entropy change `E · (link gain)`, and the boost charge moved into the matter is the cut's `δK`. What this adds to AS's cut is one thing: the matter's change in frame `u` is a state reached by a unitary of the ball from `ρ_L ⊗ ρ`, not a first-order direction. That is premise 0 (change before any registration is reversible) and premise 18 (the exchange inside the ball leaves no record).

| Result | Statement | Status |
| --- | --- | --- |
| `defect_eq_of_carries` | `δS_area + δS_matter = D(σ_u ‖ ρ) + I(σ_u)`. | THEOREM |
| `defect_nonneg` | In a carried frame, `defect ≥ 0`. | THEOREM |
| `defect_pos` | In a carried rest frame with `T(u,u) + X ≠ 0`, under `BallModularEnergy`, `defect > 0`. | THEOREM |
| `shortfall_eq` | Under `BallModularEnergy`, in every rest frame, `shortfall = defect/η − misfit` (AS's `frame_identity`). | THEOREM |
| `shortfall_ge`, `shortfall_gt` | In a carried rest frame, `shortfall ≥ −misfit ≥ −|misfit|`; strictly `> −misfit` when `T(u,u) + X ≠ 0`. | THEOREM |
| `carries_every_frame_vacuum` | A sector ball that carries a cut in every rest frame forces `T ∝ g`. | THEOREM |

### (c) The whole with direction

`DirectedWhole`: AS's `FoldedWhole` with one sector ball per cut and the field `realised`: for every rest frame `u`, from some cut on, the cut is carried in `u`. It adds no hypothesis on the geometry. With the whole's equation `G + Λg = 8πG T` (`FoldedWhole.einstein`):

| Result | Statement | Status |
| --- | --- | --- |
| `shortfall_eq_lam`, `shortfall_frame_indep` | Every cut's shortfall is `coef_n (λ_n + 8πG X_n − Λ)`, the same in every rest frame. | THEOREM |
| `direction` | For each rest frame `u₀`, from some cut on, the shortfall in every rest frame is `≥ −|misfit_n(u₀)|`. | THEOREM |
| `lam_ge` | From some cut on, `λ_n + 8πG X_n ≥ Λ − |misfit_n(u₀)|/coef_n`. | THEOREM |
| `no_map` | If `T ∝̸ g`: from some cut on, some rest frame `u` has `defect > 0`, the cut's `Equilibrium` fails, and the shortfall in every rest frame is `> −misfit_n(u)`. | THEOREM |
| `toward`, `remainder_tendsto` | In every rest frame `shortfall_n/coef_n → 0` and `(D_n + I_n)/coef_n → 0`; the grain per coefficient tends to `0` by `counted`. | THEOREM |
| `points_toward_whole` | The above together, with `Λ` and `λ_n + 8πG X_n → Λ`. | THEOREM |
| `no_cut_carries_every_frame` | If `T ∝̸ g`, no cut is carried in every rest frame. | THEOREM |
| `not_fixed_fraction` | If in some rest frame the charge per coefficient stays above `q₀ > 0` and, from some cut on, `D ≥ c (2π/ħ) δK` with `c > 0` fixed, the cuts are not a directed whole. | THEOREM |
| `flatDirected` | AS's `flatWhole` with the trivial reversible change in every frame. | THEOREM-by-construction (vacuum only) |

What the sign says in the geometry. The curvature of every cut falls short of what the matter asks, or exceeds it by no more than the cut's link grain; the missing part is the modular energy the matter took without taking link entanglement, `D + I`. Since the shortfall is the same in every frame, it is carried by the cut's cosmological value: every cut reads `λ_n + 8πG X_n` at or above the whole's `Λ`, less the grain, and the values come down to `Λ` only in the limit.

A mismatch with AS's witness, and what it needs. AS's `matterWhole` has `λ = X = Λ = 0`, so its shortfall is `0` and its defect equals its misfit (`matterCut_defect`). It rounds each frame's link count to the nearest whole link, so the misfit takes both signs. A directed whole with the same shortfall needs `misfit = D + I ≥ 0` in every carried frame: the link count rounded toward fewer links lost. The two accounts agree once the rounding goes one way; that witness is not rebuilt here. A directed whole that carries matter is NOT BUILT. Each carried frame needs a unitary of the ball whose link-sector entropy drop is exactly a whole number of links while the matter stays faithful. Rank forbids making any link end pure, so the exact value needs a continuity argument along a family of unitaries. Physically it needs AL's hot-side room: `D + I` below one link's entropy while the charge moved grows.

### (d) Which side

| Result | Statement | Status |
| --- | --- | --- |
| `remainder_sign_every_beta` | For a finite matter sector and a Gibbs reference at any `β` (either side of the first fold, or negative), `D(σ ‖ ρ_β) ≥ 0`, with `0` only at `ρ_β`. | THEOREM |
| `integer_fraction_sign` | AR's fraction `1 − 1/β₀` lies in `(0, 1)` for `β₀ > 1`; for `β₀ ≤ 1` the integer ladder has no reference state (`not_summable_hot`). | THEOREM |

The sign is the same on both sides of the first fold: it comes from Klein's inequality and subadditivity, which hold at every temperature. The side of the first fold sets the size of `D` against the signal, and through it whether the cuts approach the whole. READING: on the cold side a single prime system at `β = 2π` keeps `D ≥ ΔS/3` (AH's `two_pi_third`), and the integers at a fixed `β₀ > 1` keep the fraction `1 − 1/β₀` (AR's `ratio_tendsto`). Read through `not_fixed_fraction`, such cuts still point the same way but do not approach the whole: at large boost their curvature reads the matter with Newton's constant rescaled to `G/β₀` (AR's `coupling_tendsto`). On the hot side `D` can be made small against the signal (AL's `hot_side_room`, `many_systems`), and AR's fraction goes to `0` as `β₀ → 1⁺`, at the fold. The structures differ (ladder states and prime cuts against `SectorBall`), so these are readings, not formal instances. The sign does not flip anywhere. Where the fraction would change sign, at `β₀ < 1`, the integer ladder has no state.

### (e) The same shape elsewhere

The author's statement about an infinite-dimensional target (Paper 145) has the same shape: a single fold still has an upstream and a downstream, a direction toward the target and away from it, without carrying the target. Here the target is the whole's equation, every finite cut lies strictly on one side of it, the side is the same for every cut, and only the limit reaches it. A fold gives a direction without a map. This is a statement of shape only. Nothing here proves anything about the other setting, and in particular nothing about ethics.

## AW. A finite cut has no direction of its own

**22 December 2026:** `ModularCocycle.lean` is no longer in the library; nothing in the field equation uses it. It is in commit `4bf32980`.

Lean: `RegistrationHeat/ModularCocycle.lean` (namespace `ModularCocycle`). It uses section T's `ModularFlow` (`modPow`, `recordFlow`, `kms`, `kms_iff`), section Y's `FoldThermo` (`gibbs`, `recordFlow_gibbs`, `oscFlow`), section AJ's `RindlerModes` (`Continued`, `continued_iff`) and `CondensationAxis.partition_summable_iff`. Rung: a finite cut, faithful density matrices on `ℂ^ι`; the matrix algebra is the cut's whole algebra. The infinite case is a COMPARISON in (d) and nothing below is a statement about it.

**Verdict, plain words first.** The author's point (19 December 2026) is that "Good" survives between universes as a direction, not as a record. The lead's reading: the direction belongs to the whole. On a finite cut this is a theorem in its negative form. Every state of the cut defines a flow (section T); the flows of any two states differ by a unitary of the cut's own algebra (the Connes cocycle); every one of them is that algebra's own unitary acting by conjugation, so modulo such inner moves all flows are the identity; and the backward flow is itself the flow of another state of the same cut, `φ⁻¹/tr φ⁻¹`. Nothing in the finite algebra tells forward from backward. The direction is carried by the state chosen, and the sign of its `β` is that choice. Where the state is the whole's (the integer ladder of the whole prime system, AR; the pair across a horizon, AJ), only one sign exists.

### (a) The flow a state defines, as automorphisms

For a faithful state `φ`, `σ^φ_t(x) = φ^{it} x φ^{−it}` (`modAut`). It is built as `Ad(φ^{it})` with `φ^{it}` a unitary of the algebra (`uPow`), so it is a *-automorphism by construction. It is section T's `recordFlow φ (−t)`: the same flow, with the label's sign convention of the cocycle theorem (`modFlowC_eq_recordFlow`).

| Result | Statement | Status |
| --- | --- | --- |
| `itPow_mem_unitary`, `star_itPow`, `itPow_add` | `φ^{it}` is unitary, `(φ^{it})* = φ^{−it}`, `φ^{i(s+t)} = φ^{is} φ^{it}`. | THEOREM |
| `modAut_add`, `modAut_zero` | `σ_{s+t} = σ_s ∘ σ_t`, `σ_0 = id`: a one-parameter group of *-automorphisms. | THEOREM |
| `modAut_state`, `trace_modAut` | `σ_t(φ) = φ`; `tr(φ σ_t(x)) = tr(φ x)`. | THEOREM |
| `kms_modular` | KMS at `β = 1`: `tr(φ x σ_{−i}(y)) = tr(φ y x)`, `σ_{−i}(y) = φ y φ^{−1}` (section T's `kms`). | THEOREM |
| `kms_modular_iff` | For `φ` with two different eigenvalues, `tr(φ x σ_{−iβ}(y)) = tr(φ y x)` for all `x, y` exactly when `β = 1`. | THEOREM |

### (b) The cocycle

`u_t = (Dψ : Dφ)_t = ψ^{it} φ^{−it}` (`cocycle`).

| Result | Statement | Status |
| --- | --- | --- |
| `cocycle`, `cocycle_coe` | `u_t` is a unitary of the cut's algebra. | THEOREM (by construction) |
| `modAut_cocycle` | `σ^ψ_t = Ad(u_t) ∘ σ^φ_t`. | THEOREM |
| `cocycle_add` | `u_{s+t} = u_s σ^φ_s(u_t)`. | THEOREM |
| `cocycle_zero`, `cocycle_self`, `cocycle_chain` | `u_0 = 1`; `(Dφ : Dφ) = 1`; `(Dχ : Dφ)_t = (Dχ : Dψ)_t (Dψ : Dφ)_t`. | THEOREM |

These are the finite instance of Connes's Radon–Nikodym cocycle theorem, with a one-line proof each, because here `ψ^{it}` and `φ^{−it}` are elements of the algebra.

### (c) No direction of its own

| Result | Statement | Status |
| --- | --- | --- |
| `modAut_isInner` | Every `σ^φ_t` is inner: `Ad` of a unitary of the algebra (`IsInner`). | THEOREM |
| `outerEq_modAut_refl`, `outerEq_modAut` | Modulo inner automorphisms (`OuterEq`), each `σ^φ_t` is the identity, and any two states' flows agree at every `t`. | THEOREM |
| `innerTimes_eq_univ` | The set of `t` at which `σ^φ_t` is inner (Connes's `T`) is all of `ℝ`, for every state. | THEOREM |
| `revState`, `revState_faithful`, `revState_mat` | `φ̃ = φ⁻¹/tr φ⁻¹` is a faithful state of the same cut. | THEOREM |
| `modAut_revState`, `modFlowC_revState` | `σ^{φ̃}_t = σ^φ_{−t}`, and at complex labels `σ^{φ̃}_z = σ^φ_{−z}`. | THEOREM |
| `kms_rev_iff` | For `φ` with two different eigenvalues, `φ̃` is KMS for `σ^φ` exactly at `β = −1`: `tr(φ̃ x σ^φ_{−iβ}(y)) = tr(φ̃ y x)` for all `x, y` iff `β = −1`. | THEOREM |
| `finite_cut_no_direction` | Capstone: `T = ℝ`; every other state's flow is `Ad(u_t) ∘ σ^φ_t`; the reversed flow is the flow of the faithful state `φ̃`. | THEOREM |

Exactly: on a finite cut, the forward flow of `φ` and the backward flow are the flows of two faithful states, `φ` and `φ̃`; which one runs is fixed by the state, and each state is KMS at `β = 1` for its own flow and at `β = −1` for the other's. Nothing the algebra carries modulo its own unitaries distinguishes them: that class is trivial for every state.

### (d) The sign of `β` comes from the state, and the whole's state has one sign

| Result | Statement | Status |
| --- | --- | --- |
| `modAut_gibbs` | On a cut with energies `E`, `σ^{ρ_β}_t` is the oscillators' reversible flow at label `−βt` (Y's `oscFlow`): the sign of `β` sets which way the cut's own flow turns the oscillators. | THEOREM |
| `modAut_gibbs_neg`, `revState_gibbs` | `σ^{ρ_{−β}}_t = σ^{ρ_β}_{−t}`, and the reversed state of `ρ_β` is `ρ_{−β}`. Every `β`, of either sign, is a faithful state of the finite cut. | THEOREM |
| `ladder_one_sign` | The whole integer ladder (energies `log n`) has a normalisable state at `β` only for `β > 1`: its `β` is positive and `−β` is not a state of it. | THEOREM |
| `continued_normalised_lt_one` | AJ: a pair continued through the horizon with ratio `t` and normalised has `t² < 1`. | THEOREM |
| `continued_inv_not_normalised` | If ratio `t ≠ 0` with `t² < 1` is the one continuation, the other, `t⁻¹` (the half-turn taken the other way), admits no normalised pair. | THEOREM |

So section Y's `β` and section AJ's `2π/ħ` carry the direction, and the cut does not choose them. On a finite cut both signs are states (`revState_gibbs`), so the cut alone cannot fix the sign. The sign is fixed where the state is the whole's: the whole prime system's ladder exists only on the cold side, `β > 1` (AR, `partitionSummable_iff`); the whole's pair across a horizon is normalisable only for the continuation with `t = e^{−πω/κ} < 1` (AJ), which makes the near side's `β = 2π/ħ` positive. READING: the direction of each cut's own flow is the whole's, inherited through the state the whole puts on the cut.

### (e) COMPARISON (not formalised): infinite algebras

The statements below are cited or derived in prose from cited theorems. No proof here uses them.

* **Connes's cocycle theorem** (Connes 1973, *Une classification des facteurs de type III*, Ann. Sci. ÉNS 6, Thm 1.2.1). For faithful normal semifinite weights `φ, ψ` on a von Neumann algebra `M` there is a unique strongly continuous family of unitaries `u_t = (Dψ : Dφ)_t ∈ M` with `σ^ψ_t = Ad(u_t) ∘ σ^φ_t` and `u_{s+t} = u_s σ^φ_s(u_t)`. So the class of `σ^φ_t` in `Out(M) = Aut(M)/Inn(M)` does not depend on `φ`: a homomorphism `δ : ℝ → Out(M)` that belongs to the algebra. (b) is its finite instance.
* **The `T` invariant** (Connes 1973). `T(M) = {t : σ^φ_t is inner}`, independent of `φ`. If `M` is semifinite (it has a trace, as every finite matrix algebra does) then `T(M) = ℝ`; (c)'s `innerTimes_eq_univ` is that case. So `T(M) ≠ ℝ` forces `M` to be of type III. For the Powers factor `R_λ` (`0 < λ < 1`) `T = (2π/|ln λ|) ℤ`; for the Araki–Woods factor `R_∞`, `T = {0}` (Connes 1973), and `R_∞` is the hyperfinite type III₁ factor (unique: Haagerup 1987).
* **QFT local algebras.** Under general conditions (a scaling limit), the algebras of local observables are isomorphic to the hyperfinite type III₁ factor, possibly tensored with their centre (Fredenhagen 1985, Commun. Math. Phys. 97; Buchholz–D'Antoni–Fredenhagen 1987, Commun. Math. Phys. 111). For a factor with `T = {0}`, `σ^φ_t` is outer for every `t ≠ 0`: the algebra carries a flow of its own that no unitary of the algebra produces.
* **What the reversed flow needs** (derived here in prose from the two cited statements; not found stated as a named theorem, not formalised). Suppose some faithful normal semifinite weight `ψ` on `M` has `σ^ψ_t = σ^φ_{−t}` for all `t`. By the cocycle theorem `σ^φ_{−t} = Ad(u_t) ∘ σ^φ_t`, so `σ^φ_{−2t} = Ad(u_t)` is inner for every `t`, and `T(M) = ℝ`. Hence if `T(M) ≠ ℝ`, no such weight exists on `M`: unlike (c), the reversed flow is not the flow of any state of the algebra. The same argument with `σ^ψ_t = σ^φ_{ct}` gives `(c − 1)t ∈ T(M)` for all `t`, so for `T(M) = {0}` only `c = 1` occurs. COMPARISON (Tomita–Takesaki): for a cyclic separating vector, `Δ^{it}` implements `σ_t` on `M` and the commutant's own flow at `−t` on `M'` (`Δ_{M'} = Δ^{−1}`); the reversed flow belongs to the other side.
* **Open.** Whether this intrinsic sign of the outer flow is an orientation in the author's sense (forward toward the whole) is not settled here. The derivation above shows only that, when `T(M) ≠ ℝ`, the parametrisation of the outer flow, including its sign, is not changed by any state of `M`; it does not say which sign is forward. The finite results say that no finite cut supplies either.

### (f) The shared shape with AV and with the author's Paper 145 point

AV proves that every finite cut's shortfall from the whole has one sign: each cut points toward the whole, and reaches it only in the limit. AW proves that a finite cut's own algebra carries no direction: its flows are inner, the same for every state modulo the algebra's unitaries, and the backward flow is just another state's. In both, the finite cut is not where the direction lives; the direction is read off the relation of the cut to the whole. The author's point about Paper 145 (19 December 2026) has the same shape: "Good" is an infinitely dimensional target that no finite set of rules defines, and still a single fold has a toward and an away; what survives between universes is a direction, not a record. The claim here is a shared shape only: nothing in AV or AW is a statement about ethics.

### Named hypotheses (AW)

None. Every statement is a theorem about finite cuts; the infinite case is COMPARISON only.

### NOT SHOWN (AW)

* That every *-automorphism of a full matrix algebra is inner (Skolem–Noether). (c) proves it for every modular automorphism, which is what the section needs.
* The infinite case: Connes's cocycle theorem, the `T` invariant, and the type III₁ structure of local algebras, (e). Needed for a formal version: modular theory of a von Neumann algebra with a cyclic separating vector (Tomita–Takesaki), which the library does not have.
* That the derivation in (e) gives an orientation in the author's sense.

### Referee objections (AW)

1. **Everything in (a)–(c) is textbook finite-dimensional modular theory** (referee). Yes, and it is labelled so. The content claimed is the negative statement in exact form: on a finite cut the reversed flow is a faithful state's flow (`modAut_revState`, `kms_rev_iff`), and the sign of `β` is set by the state (`revState_gibbs`), so any direction must come from outside the cut's algebra; and in the two places where the programme has the whole's state (AR, AJ), it has one sign.
2. **Reversing the flow by `φ ↦ φ⁻¹` is a formal trick** (referee). On a finite cut it is a legitimate faithful state; that is the point. The comparison (e) is where it stops being available.

## AX. The small ball's modular energy from the wedge

Lean: `Geometry/ConformalBall.lean` (the ball's own flow `ζ̂`, the map from the wedge to the ball's diamond, the weighted volume of the ball), `RegistrationHeat/BallModular.lean` (the ball's modes, the field step `ConformalCharge`, `BallModularEnergy` discharged, the capstones of Z, AJ and AS with it discharged). Rung: the geometry is exact on Minkowski space of every dimension `d ≥ 2` (slice `ℝ^{d−1}` with Lebesgue measure); the matter sector is AJ's finite truncated family.

**Verdict, plain words first.** `BallModularEnergy` (`δK(u) = coef · (T(u, u) + X)`, `coef = Ω_{d−2}ℓ^d/(d² − 1)`), the named hypothesis of every capstone from Z to AU, carried three claims: what the ball's own flow is, what weight that flow puts on the ball's slice, and how the matter's charge under the flow spreads as energy over the slice. The first two are now theorems. **The flow.** The conformal map from the Rindler wedge to the ball's causal diamond carries AJ's boost to `ζ̂ = ((ℓ² − t² − r²)/(2ℓ))∂_t − (tr/ℓ)∂_r` (`wedgeMap_pushforward`, `boost_orbit_integral_curve`); `ζ̂` is a conformal Killing vector of Minkowski space (`zetaHat_conformal_killing_trace`), vanishes on the ball's edge, and has surface gravity `1` there, so the task's `ζ = (π/ℓ)[(ℓ² − t² − r²)∂_t − 2tr∂_r] = 2πζ̂` has `2π`. A pattern of the diamond that turns at frequency ratio `ν` against `ζ̂` pulls back to a wedge pattern of boost frequency `ν` (`pullback_mode`), so AJ's construction applies unchanged: the ball's cut is the Gibbs state of its `ζ̂`-charge at `β = 2π/ħ`, and one period of its own flow is one full turn, `2π`, of `ζ̂`'s parameter (`ballModes_modular`, `ballModes_kms_iff`). **The weight.** On the slice `ζ̂ = ((ℓ² − r²)/(2ℓ))∂_t`, and `∫_{r<ℓ} (ℓ² − r²)/(2ℓ) dV = Ω_{d−2}ℓ^d/((d − 1)(d + 1))`, which is `areaDeficitCoefficient d ℓ` exactly (`integral_ballWeight_eq_coef`). **This is why the coefficient is what it is: it is the ball's volume weighted by the ball's own flow.** Jacobson's argument needs the same number on the geometric side (the fixed-volume deficit, AE for `d = 4`), and the two cancel in `Equilibrium`; AX supplies the matter side in every `d`. **The third claim** is the field step the library has no field theory for, now a smaller named hypothesis, `ConformalCharge`: the change of the ball's `ζ̂`-charge is the `ζ̂`-weighted integral of a continuous energy density `ε_u` on the slice whose centre value is `T(u, u)`. With it, `BallModularEnergy` holds with `X = 0` for every density with a constant gradient on the ball, uniform included, because the weight is even under `x ↦ −x` and a gradient carries no charge (`integral_ballWeight_linear`, `ballModularEnergy_of_affine`); otherwise the remainder is second order, `|δK(u) − coef · T(u, u)| ≤ M ℓ² coef` for `|ε_u(x) − ε_u(0) − ∇ε_u(0)·x| ≤ M|x|²` (`modular_energy_bound2`), and first order from a gradient bound, `≤ L ℓ coef = LΩ_{d−2}ℓ^{d+1}/(d² − 1)` for `‖∇ε_u‖ ≤ L` (`modular_energy_bound_grad`). Z's two capstones, AJ's two and AS's `FoldedWhole` are restated with `BallModularEnergy` replaced by `ConformalCharge`, a density of constant gradient and `X = 0`.

**What the ball's modular energy is, in the ontology's terms.** A ball's cut has its own flow (premise 21: its thermodynamics is defined from the inside; section T: every state is thermal against the flow it defines). For patterns that continue through the ball's edge (premise 19, AJ's READING), that flow is `ζ̂`, and it is stated without a clock: each mode by its frequency ratio `ν_j` against the flow, the period by the angle `2π` (premise 25). The modular energy is the matter's charge under that flow. All of it counts, registered or not (premise 1): `ConformalCharge` asks nothing about absorption or records, only how the charge sits on the slice. The coefficient is a property of the flow alone; the field step is a property of the matter.

### (a) The ball's own flow (step 1)

Points are `(t, x)`, `x` in an inner-product space `E` of dimension `n` (`d = n + 1`); `mink (t, x) (s, y) = −ts + ⟪x, y⟫`.

| Result | Statement | Status |
| --- | --- | --- |
| `zetaHat`, `zetaHat_slice` | `ζ̂(t, x) = ((ℓ² − t² − ‖x‖²)/(2ℓ), −(t/ℓ)x)`; on `t = 0` it is `ballWeight ℓ x = (ℓ² − ‖x‖²)/(2ℓ)` times `∂_t`. | DEFINITION, THEOREM |
| `hasFDerivAt_zetaHat` | Its derivative is `dζ̂(s, v) = (−(ts + ⟪x, v⟫)/ℓ, −(sx + tv)/ℓ)`. | THEOREM |
| `zetaHat_conformal_killing` | `mink(dζ̂ v, w) + mink(v, dζ̂ w) = −(2t/ℓ) mink(v, w)` for all `v, w`. | THEOREM |
| `trace_dZetaHat`, `zetaHat_conformal_killing_trace` | `∂·ζ̂ = tr dζ̂ = −(n + 1)t/ℓ`, so the factor is `(2/d)∂·ζ̂`: **`L_ζ̂ η = (2/d)(∂·ζ̂)η`**, the conformal Killing equation in full (not only its radial reduction, which AL cites). | THEOREM |
| `zetaHat_edge`, `dZetaHat_edge`, `dZetaHat_edge_sq`, `dZetaHat_edge_tangent` | On the edge `t = 0, ‖x‖ = ℓ`: `ζ̂ = 0`; `dζ̂` is the unit boost of the plane of `∂_t` and the normal `x/ℓ`, squares to the identity there and kills the tangent directions. **Surface gravity `1`**; `ζ = 2πζ̂` has `2π`. | THEOREM |
| `boostField`, `boostField_sq` | The wedge's unit boost `ξ(T, Y) = (⟪Y, e⟫, Te)` squares to the identity on its plane in the same way: the normalisation of AJ's boost angle. | THEOREM |
| `wedgeMap`, `wedgeMap_eq`, `denom_eq` | `(T, Y) ↦ (T/N, N⁻¹(Y + (q/(2ℓ))e) − ℓe)`, `q = −T² + ‖Y‖²`, `N = 1 + ⟪Y, e⟫/ℓ + q/(4ℓ²)`; equal to `X ↦ (X − qC)/N + 2ℓ²C`, `C = −e/(2ℓ)`: a special conformal transformation and a translation. COMPARISON: Casini–Huerta–Myers 2011, §2. | DEFINITION, THEOREM |
| `wedgeMap_weight`, `wedgeMap_slice`, `wedgeMap_edge` | `ℓ² − t² − ‖x‖² = 2ℓ⟪Y, e⟫/N − 2T²/N²`; the wedge's slice (`T = 0`, `⟪Y, e⟫ > 0`, `N > 0`) goes into the open ball at `t = 0`; the wedge's edge goes to the sphere `‖x‖ = ℓ`. | THEOREM |
| `wedgeMap_pushforward` | Where `N ≠ 0`: **`d/ds wedgeMap(X + sξ(X))|₀ = ζ̂(wedgeMap X)`**: the map's differential carries the boost to `ζ̂`. | THEOREM |
| `boost`, `msq_boost`, `hasDerivAt_boost`, `denom_boost_pos` | The boost by rapidity `s` preserves `q`, is the flow of `ξ`, and on the wedge `|T| < ⟪Y, e⟫` keeps `N > 0`. | THEOREM |
| `boost_orbit_integral_curve` | For a point of the wedge, `s ↦ wedgeMap(boost s X)` is an integral curve of `ζ̂`: **the map carries the wedge's flow to the ball's flow.** | THEOREM |
| `pullback_mode` | A pattern `f` on the diamond with `df(ζ̂) = −iνf` along the image of a boost orbit satisfies `f(wedgeMap(boost s X)) = e^{−iνs} f(wedgeMap X)`: a ball pattern of ratio `ν` is a wedge pattern of boost frequency `ν`. | THEOREM |

### (b) The weight integrates to the coefficient (step 2)

| Result | Statement | Status |
| --- | --- | --- |
| `finrank_mul_volume_ball` | `n |B₁| = Ω_{n−1} = 2π^{n/2}/Γ(n/2)` (Mathlib's volume of the unit ball). | THEOREM |
| `integral_ballWeight` | `∫_{‖x‖<ℓ} (ℓ² − ‖x‖²)/(2ℓ) dx = Ω_{n−1}ℓ^{n+1}/(n(n + 2))`, Lebesgue measure on `E`, `n ≥ 1`. | THEOREM |
| `integral_ballWeight_eq_coef` | On `ℝ^{d−1}`, `d ≥ 2`: **`= Ω_{d−2}ℓ^d/(d² − 1) = areaDeficitCoefficient d ℓ`**. | THEOREM |
| `integral_ballWeight_linear` | `∫ w(x) f(x) dx = 0` for every linear `f`: the weight is even. | THEOREM |
| `weighted_density_bound`, `weighted_density_bound2` | `|∫ w ε − ε(0)∫ w| ≤ Lℓ∫ w` for `|ε(x) − ε(0)| ≤ L‖x‖`; `≤ Mℓ²∫ w` for `|ε(x) − ε(0) − f(x)| ≤ M‖x‖²`, `f` linear. | THEOREM |

AL's `coef_eq_integral` is the same number as a radial integral; here it is the Lebesgue integral over the slice, which is what `ConformalCharge` needs.

### (c) The ball's modes and the field step (step 3)

| Result | Statement | Status |
| --- | --- | --- |
| `ballModes` | AJ's `WedgeModes` with `κ = 1` and `ω_j = ν_j`, the frequency ratios against `ζ̂` (justified by `pullback_mode`). AJ's `ModeBall` with `modes := ballModes ħ ν` is the ball's cut; its `toExchangeBall` is the analogue of AJ's ball with `ModularIsBoost` constructed. | DEFINITION |
| `ballModes_modular`, `ballModes_boostEig` | `K = (2π/ħ)B + ln Z`, `B = Σ_j ħν_j n̂_j`: the ball's cut is thermal against `ζ̂` at `2π`. | THEOREM |
| `ballModes_kms_iff` | KMS for `ζ̂`'s flow at imaginary parameter `iθ` exactly when `θ = 2π`. | THEOREM |
| `ConformalCharge B` | In every rest frame `u`: `δK(u) = ∫_{‖x‖<ℓ} w(x) ε_u(x) dx`, `ε_u` continuous, `ε_u(0) = T(u, u)`. | **NAMED HYPOTHESIS** (the field step; COMPARISON: Hislop–Longo 1982, Casini–Huerta–Myers 2011: a conformal field's vacuum modular Hamiltonian for a ball is `2π∫ζ̂^a T_ab dΣ^b`, whose `t = 0` form this is) |
| `ConformalCharge.Uniform`, `Affine`, `Uniform.affine` | `ε_u` constant on the ball; `ε_u` with a constant gradient on the ball; uniform is affine. | DEFINITION, THEOREM |
| `deltaK_of_uniform`, `ballModularEnergy_of_uniform` | Uniform density and `X = 0` ⇒ `BallModularEnergy`. | THEOREM |
| `ballModularEnergy_of_affine` | **Constant gradient and `X = 0` ⇒ `BallModularEnergy`.** | THEOREM |
| `modular_energy_bound`, `modular_energy_bound_grad` | `|δK(u) − coef·T(u, u)| ≤ Lℓ coef` for `|ε_u(x) − ε_u(0)| ≤ L‖x‖`, or for `‖∇ε_u‖ ≤ L` on the ball. | THEOREM |
| `modular_energy_bound2` | `≤ Mℓ² coef` for `|ε_u(x) − ε_u(0) − f(x)| ≤ M‖x‖²`: the remainder is second order. | THEOREM |

`ConformalCharge` is smaller than `BallModularEnergy`: it fixes nothing about `ε_u` away from the centre and has no `X`. What it does not supply: how AJ's modes, which carry a `ζ̂`-charge and no spatial profile, spread that charge over the slice. That needs a mode expansion of a conformal field on the diamond (the field step AJ also leaves as COMPARISON for the wedge, "the step from a field's mode expansion to these two combinations"). It is the same kind of step, one level up.

### (d) Matter that is not conformal (step 4): COMPARISON

Jacobson (2016, eqs. (21), (24)) writes the non-conformal case as `δ⟨K⟩ = coef(δ⟨T_00⟩ + δX)` with `X` a spacetime scalar, so that it enters the field equation as `X g_ab` with no frame dependence. Casini, Galante and Myers (JHEP 03 (2016) 194) computed the change for a conformal theory perturbed by a scalar of dimension `Δ`: besides the first-law term there is a term `∝ δ⟨O_Δ⟩² ℓ^{2Δ}`, subleading to the `ℓ^d` energy term only for `Δ > d/2`; in the range `(d − 2)/2 < Δ < d/2` it dominates and they call it "a challenge for Jacobson's argument"; at `Δ = d/2` their coefficient is singular and needs a separate calculation; and the trace term they find is not of the form Jacobson's `X = −T^a_a/d` takes. (The `Δ`-range and the scalar character of the extra term are from their discussion as summarised, not quoted.) So for non-conformal matter, of `BallModularEnergy` the following remain hypotheses here, all outside `ConformalCharge`: (i) that the correction is a single number `X` added to `T(u, u)` with the same `coef`, i.e. scales as `ℓ^d`; (ii) that `X` is the same in every rest frame (a scalar); (iii) its value. Nothing in this section derives any of them; `X = 0` is what the conformal class gives. The library's `X` field stays as the place where a derived correction would go.

### (e) The capstones with `BallModularEnergy` discharged (step 5)

| Result | Statement | Remaining hypotheses |
| --- | --- | --- |
| `einstein_without_registration_conformal` | Z: `G_ab + λg_ab = 8πG T_ab`. | `ExactLinkDeficit`, `ConformalCharge` + `Affine`, `X = 0`, `Equilibrium`, fields of `ExchangeBall` (`ModularIsBoost`, link state) |
| `einstein_within_links_conformal` | Z: `∃Λ, G + Λg = 8πG T`, `|Λ − λ| ≤ τ/coef`. | `LinkDeficit τ`, `ConformalCharge` + `Affine`, `X = 0`, `Equilibrium` |
| `ModeBall.einstein_eq_conformal`, `ModeBall.einstein_eq_within_conformal` | AJ's two, `ModularIsBoost` constructed and `BallModularEnergy` discharged. | as above, without `ModularIsBoost` |
| `FoldedWhole.ofConformal` | AS's `FoldedWhole` with `energy` built from each cut's `ConformalCharge`. | AS's `counted`, `locks`; per cut `ConformalCharge` + `Affine`, `X = 0` |
| `frame_equation_conformal` | One rest frame, any `d`: `|(G + λg)(u, u) − 8πG T(u, u)| ≤ τ/coef + 8πG Lℓ`. | deficit within `τ` in that frame, `ConformalCharge` with `|ε_u(x) − ε_u(0)| ≤ L‖x‖`, `Equilibrium` in that frame |
| `einstein_within_approx` | If `|δK(u) − coef(T(u, u) + X)| ≤ ε` in every rest frame: `G + Λg = 8πG T` exactly, `|Λ − (λ + 8πGX)| ≤ (τ + 8πGε)/coef`. | `LinkDeficit τ`, `Equilibrium`, the uniform `ε` |

### Mismatches, stated exactly

1. **Frames.** `einstein_within_approx` needs `ε` uniform over all rest frames. For a stress field whose second derivatives are not all multiples of the metric, `ε_u(x) = T(x)(u, u)` has a Hessian that grows with the boost (quadratic in `u`; arithmetic, not a theorem here), so `modular_energy_bound2` gives no frame-uniform `ε`; the exact equation in every frame comes only from the `Affine` class, or frame by frame as `ℓ → 0` (`frame_equation_conformal`). This is AN's window and AM's every-frame problem met from the matter side. For the two to be compatible: either the density is affine on the ball in every frame (the ball small against the matter's own scale in every frame, which no finite ball is for every boost), or the field equation is read frame by frame, as AN does.
2. **One state, many balls.** Z's model has one matter state `ρ` and one charge `B` for every frame; frame `u` enters only through `δ_u`. A ball in rest frame `u` is a different diamond, with its own `ζ̂_u`. `ConformalCharge` reads `δ_u`'s change of `B` as frame `u`'s `ζ̂_u`-charge. For the two to be one piece, the cut's charge must be `ζ̂_u`'s in each frame: a family of cuts, one per frame, as AN's frame-by-frame slices are. Not built.
3. **The finite rung.** AJ's `finite_charge_vacuum` applies unchanged: finitely many truncated modes with `BallModularEnergy` in every frame carry `T ∝ g`. So the conformal discharge in every frame, for a finite family, again leaves only vacuum energy; compatibility needs AM's untruncated ladder.
4. **AL's unit.** AL derived `u = ε₀ coef/V` from `BallModularEnergy` for matter spread evenly through the ball. Under `ConformalCharge` the even spread is `Uniform`, and AL's factor `ℓ/(d + 1)` (the mean of the weight) follows; a density held at the centre gives AL's upper value `ℓ/2`. The two pieces agree.

### Named hypotheses (AX)

`ConformalCharge` (new; replaces `BallModularEnergy` for conformal sectors), with the density class `Affine` (or `Uniform`) and `X = 0` as conditions on the matter. Unchanged: `ExactLinkDeficit` / `LinkDeficit τ`, `Equilibrium`, and AJ's inputs (ii), (iii) for the continuation, now read through the map.

### NOT SHOWN (AX)

* `ConformalCharge` itself: the spread of a mode's `ζ̂`-charge over the slice, from a mode expansion of a conformal field on the diamond (a field's operators on `ℓ²`; type III for a field's worth of modes).
* Non-conformal matter: the form of `X`, its scaling with `ℓ` and its frame-independence (§(d)).
* A cut per rest frame with charge `ζ̂_u` (mismatch 2).
* The map's bijectivity onto the diamond (its inverse) and that the wedge's slice fills the ball; proved here are the image of the slice inside the ball, the edge on the sphere, and the flows.
* The ball in a curved geometry (the conformal map on Minkowski space only).

### Referee objections (AX)

1. **`ConformalCharge` is `BallModularEnergy` restated** (referee). No: it is the local statement (charge = weighted integral of an energy density); `BallModularEnergy` is its integrated consequence for a special density, plus `X`. The coefficient, the evenness of the weight that kills the gradient, and the second-order remainder are now theorems, not part of an assumption.
2. **The CKV and the map are textbook** (referee). Yes, labelled as formalisation (COMPARISON: Casini–Huerta–Myers 2011). The content for the programme is that AJ's construction transports: the ball's flow is the wedge's boost under a map that carries patterns to patterns with the same frequency ratio.

## AY. The tilted count, from frame-blindness and additivity

Lean: `RegistrationHeat/SpacelikeOrbit.lean` (namespace `SpacelikeOrbit`). Known mathematics is formalised and labelled; the READING is AQ's (frame-blindness, premises 18, 22 and 6) together with additivity of a count.

**Verdict, plain words first.** AQ's theorems took as INPUT that the squared count of a surface element is a quadratic form in its bivector. That input is now a theorem on the elements the route counts, the spacelike ones (horizon cross-sections and the surfaces of small balls). It follows from two weaker statements about the count: it records no frame, and the counts of disjoint pieces add. The proof is the orbit argument familiar from a field with `E ⊥ B`, `|B| > |E|`: every spacelike element `b = (e, m)` (`e · m = 0`, `|m|² > |e|²`) is carried by boosts and rotations to `√(|m|² − |e|²) · e₂ ∧ e₃` (`orbit`). A count that no boost or rotation changes is therefore a function of `|m|² − |e|²` alone (`count_eq_orbit`), and additivity makes it the square root: `c(b) = c(e₂ ∧ e₃) · √(|m|² − |e|²)` (`count_eq`, `count_eq_of_additive`). Squared, this is `k · C(η)`, AQ's quadratic form, derived (`count_sq`). AQ's `frame_blind_metric` and `tiltLaw_iff_frameBlind` hold for spacelike elements with the input removed (`count_metric`, `tiltLawCount_iff_frameBlind`), and joined to AI's slice result the `3 + 1` area form on spacelike elements follows from `DirectionBlind`, frame-blindness and additivity (`blind_links_count`). Both statements are needed: a frame-blind count that is not additive exists (`sharp`), and so does an additive count that records a frame (`blindness_needed`).

Premise 18: "The spatial portion of spacetime is energy being swapped around in a mode of oscillation that does not leave a record." Premise 22: "information is produced when the energy gets locked into a certain configuration." The count of the exchange through an element is a count of links, and counts of disjoint pieces add. An element `(s + t) b` is the two disjoint pieces `s b` and `t b` in one plane, so `c((s + t) b) = c(s b) + c(t b)` (`RayAdditive`); that is the one line behind homogeneity.

### (a) The orbit (THEOREMS; known mathematics)

| Result | Statement | Status |
| --- | --- | --- |
| `Spacelike`, `spacelike_eta_iff`, `spacelike_biv_iff` | `Spacelike g b`: the Plücker pairing of `b` is `0` and `g`'s area form is positive on it. For `η`: `e · m = 0` and `|e|² < |m|²`. For a surface element `u ∧ v`: `gram_g(u, v) > 0`. | DEFINITION, THEOREM |
| `frames`, `frames_lorentz`, `spacelike_map` | The products of AQ's six families preserve `η`, have determinant `1`, and keep elements spacelike. | DEFINITION, THEOREM |
| `rot1_act`, `rot3_act`, `boost3_act` | The explicit actions on `(e, m)`: rotations turn `e` and `m` alike; the boost along `x³` takes `(e₂, m₁) ↦ (cosh φ e₂ − sinh φ m₁, cosh φ m₁ − sinh φ e₂)` and `(e₁, m₂)` likewise. | THEOREM |
| `rotate_m`, `boost_e`, `orbit` | **Theorem 1.** Two rotations take `m` to the `x¹` direction; a rotation about `x¹` turns `e`, orthogonal to `m`, into the `x²` direction; the boost along `x³` (the direction of `e × m`) at speed `|e|/|m|` removes `e`. Every spacelike `b` is carried by a product of the six families to `√(|m|² − |e|²) · e₂ ∧ e₃`. | THEOREM |
| `rot3_pi_reverses` | Orientation: the rotation by `π` about `x³` takes `e₂ ∧ e₃` to `−e₂ ∧ e₃`. So `b` and `−b` lie on one orbit. | THEOREM |
| `spacelike_eq_biv`, `spacelike_eq_biv_of` | The converse of Plücker on spacelike elements: a spacelike `b` is a surface element `u ∧ v`, for `η` and for any Lorentzian `g`. AQ left this converse unproved and unused; here it is needed and proved for the spacelike case. | THEOREM |

### (b) The count is the Lorentzian area

A count is a function `c` on spacelike bivectors. `BlindSix c`: each map of the six families leaves `c` unchanged on spacelike elements. `CountFrameBlind c g`: every map of determinant `1` preserving `g` does (for `η` this gives `BlindSix`, `blindSix_of_frameBlind`). `Homogeneous g c`: `c(s b) = |s| c(b)` for `s ≠ 0`.

| Result | Statement | Status |
| --- | --- | --- |
| `blind_frames`, `count_neg_single3` | Blindness under the six families extends to their products; `c(−e₂ ∧ e₃) = c(e₂ ∧ e₃)` with no homogeneity. | THEOREM |
| `count_eq_orbit` | Frame-blindness alone: `c(b) = c(√(|m|² − |e|²) e₂ ∧ e₃)`. The count is a function of the Lorentzian squared area. | THEOREM |
| `count_eq`, `count_sq`, `count_area` | **Theorem 2.** Blind and homogeneous: `c(b) = c(e₂ ∧ e₃) · √(|m|² − |e|²)`, so `c² = c(e₂ ∧ e₃)² · C(η)` on spacelike elements, and `c(u ∧ v) = c(e₂ ∧ e₃) √(gram_η(u, v))`. | THEOREM |
| `RayAdditive`, `cauchy_pos`, `homogeneous_of_additive`, `count_eq_of_additive` | Additivity along a ray (`s, t > 0`) and `c ≥ 0` give `c(s b) = s c(b)` for `s > 0` (Cauchy's equation; a nonnegative additive function is monotone, hence linear). Negative `s` is orientation, supplied by frame-blindness. So **a nonnegative count that records no frame and adds over disjoint pieces is `c(e₂ ∧ e₃) · √(|m|² − |e|²)`.** | THEOREM |

### (c) AQ's input discharged

| Result | Statement | Status |
| --- | --- | --- |
| `count_metric` | AQ's `frame_blind_metric` without the input. With `c(e₂ ∧ e₃) > 0`, the squared counts of spacelike surface elements are the squared areas of `c(e₂ ∧ e₃) · η`, which is Lorentzian, and of no other Lorentzian metric. | THEOREM |
| `count_area_of` | The frames of any Lorentzian `g`: a homogeneous count that records no frame of `g` is `k √(gram_g)` on `g`-spacelike elements. | THEOREM |
| `TiltLawCount`, `sq_of_slice` | AB's tilt law restricted to the planes it counts: when `gram_h(u, w) − s² N² h(u, u) > 0`, the squared count of the plane on `u` and `w + s e₀` is that number. Every spacelike element contains a slice direction, so the tilt law fixes the count on every spacelike element. | DEFINITION, THEOREM |
| `tiltLawCount_iff_frameBlind` | AQ's `tiltLaw_iff_frameBlind` without the input: for `N ≠ 0`, positive-definite `h` and a nonnegative homogeneous count, **the tilt law on spacelike elements ⇔ the count records no frame of `−N² dx⁰² + h` and reads `h` on the slice.** | THEOREM |
| `slice_frame_count`, `blind_links_count` | The join to AI. The slice exchange crosses every surface and records no direction (`DirectionBlind`), the count reads the slice's link counts on crossed slice elements, and the count is homogeneous and records no frame of some static Lorentzian `−N² dx⁰² + h'`. Then the link counts are the areas of a positive-definite `h`, every spacelike element has the squared count of its squared area for `−N'² dx⁰² + h` with one `N' > 0`, no other Lorentzian metric has these counts, and the tilt law holds with lapse `N'`. | THEOREM |

So the `3 + 1` area form on the elements the route counts follows from `DirectionBlind` (AI, in the slice), frame-blindness (AQ's READING) and additivity of the count. No quadratic form is assumed anywhere.

### (d) Sharpness

| Result | Statement | Status |
| --- | --- | --- |
| `fun_frameBlind` | For every `f : ℝ → ℝ`, the count `b ↦ f(|m|² − |e|²)` records no frame of `η`. | THEOREM |
| `sharp` | **Theorem 4.** `c = |m|² − |e|²` is positive on spacelike elements and records no frame, is not homogeneous (`c(2 e₂ ∧ e₃) = 4`), and is no multiple of `√(|m|² − |e|²)`. Additivity is needed. | THEOREM |
| `blindness_needed` | `c = |m|` is homogeneous and is no multiple of `√(|m|² − |e|²)` (at `(e, m) = ((0, 1, 0), (2, 0, 0))` it is `2` against `√3`). Frame-blindness is needed. | THEOREM |

### Mismatches between the pieces, stated exactly

1. *Spacelike elements only.* The count here is defined on spacelike elements; AQ's quadratic form also takes values on null and timelike elements and on non-simple bivectors. AQ's conclusions do not need them: a Lorentzian metric is fixed by its spacelike areas (`LinkMetricField.lorentz_unique_exact`, used in `count_metric` and `slice_frame_count`), and the tilt law is now stated on the planes it counts. A null element has zero area and a timelike one a negative squared area; light keeps no count (premises 15 and 24), so nothing in the route asks the exchange to count them. If a quadratic extension is wanted, it is unique, since two quadratic forms that agree on an open set of surface elements agree on all (`AreaMetricLorentz.gram_eq_of_open`).
2. *The cone is still given.* Frame-blindness names the frames: the six families for `η`, or the Lorentz maps of a given `g`. AQ's mismatch 2 is untouched: deriving the cone from the count alone, with a non-compact unit set, is NOT SHOWN. What changed is only that the count need not be assumed quadratic once the frames are named.
3. *Additivity along a ray, not across planes.* `RayAdditive` adds the pieces of one element within its own plane. Additivity across pieces of different orientation (a bent or closed surface) is not assumed and is not needed for the area form; the count of a finite curved surface as the integral of the pointwise count is AI's and AQ's open Crofton question, unchanged.

### Inputs (AY)

READING: frame-blindness of the count (`BlindSix`, `CountFrameBlind`), AQ's reading of premises 18, 22 and 6. Additivity of the count over disjoint pieces of an element (`RayAdditive`), or homogeneity (`Homogeneous`) directly; nonnegativity of the count. In `blind_links_count`, AI's crossing hypothesis and `DirectionBlind` for the slice. No named hypothesis structure is added.

### NOT SHOWN (AY)

* The cone from the count alone (AQ mismatch 2).
* A count on null or timelike elements; none is needed (mismatch 1).
* Smoothness in the point and the count over a finite surface (as in AI and AQ).

## E. One law

`one_heat_law`: for a finite quantum history and a horizon pencil under the null energy condition, both ledgers satisfy heat `= k_B T ln 2 ×` registrations between any two moments; the quantum ledger exports heat at a step exactly when there was coherence across the blocks the cut distinguishes, and none exactly when the state was block-diagonal; the horizon ledger exports heat exactly when `η δA > 0`, and its temperature is `ħ` times the Unruh count's tick rate. `no_registration_no_heat_no_time` holds for every instance, including `cutHeat` and `clockHeat`.

Named hypotheses in the family: `NullEnergy`, `PencilRegistration.area_law`, `LostRegistrars.flux_is_lost_heat` (which implies `NullEnergy` for its pencils), `LostRegistrars.LostBitsPerArea` (which gives `area_law`), `RegistrationBalance` with `CrossSection.density` and `CrossSection.area_change` (D″), `ContinuumPencils.weight_eq`, `FluxIsBoostEnergy` and `EnergyIsTickCost` (which give `flux_is_lost_heat`), `SpeedLimit`, `RecordHistory.fresh` (now a special case: §A3), `CutRegistrar`, `WholeRecord`, `UniformCover` and `MatMulExponent` (both implying or used beside `WholeRecord`), `TripleCoupling` (inhabited), `HorizonCut.capacity_start`/`capacity_stop`, `labels_are_lost`, `HorizonRecord.entropy_le` for a real capacity, `HorizonSaturated` and `HorizonMergeFree` (D‴), `HorizonCut.MergingLaw` (D⁵), `QuantumCutRecord` and `QuantumHorizonCut` (A6), `EntangledCutRecord` and `EntangledHorizonStretch` (A8), `GainsCrossers`, `RecordBathAtUnruh` and the record's write map (D⁷), `EquilibriumCongruences` for a general metric (D¹⁰; constructed for every metric `e^{2φ} η` in D¹³, and to first order for every metric), `FrameRegion.FrameField` and `StrictNullConvergence` (D¹³; the frame field constructed for every metric in `TimeSplit` and strict null convergence restated on the metric as `NullConvergence`, a theorem for one static metric, in D¹⁴), the existence of a merge-free member in the family (D⁹), `CellsAreRegistrars` (D¹²; equivalent to the balance given the heat law, `cells_iff_balance`), `CountRatioIsProperRate` and the inputs of `MatterPencils` (M; satisfied by construction for the dust instance of O), `CrossingsAreRegistrars` (D¹⁵; equal in strength to `CellsAreRegistrars` given the heat law, `crossings_iff_cells`), `AreaIsCount` and `BoundedUnabsorbed` (D¹⁶; `AreaIsCount` equal in strength to `CellsAreRegistrars` given the heat law, `cells_iff_area_is_count`), `Absorbers.ledger`, `AbsorbedBeyond`, the paid-from-absorbed condition `hpaid` and `Expansion.NullNull` (N; N restates `EnergyIsTickCost` as the saturated budget bound), `ModularIsBoost` with `ModularLedger.ticks_are_entropy` and `ModularLedger.charge_is_boost` (T; under them `unruh_temp` is a theorem and `EnergyIsTickCost` holds to first order with deficit the relative entropy), and the existing `Schwarzschild.OutsideSignalsGlobal`. Section L adds none; its inputs are listed in §L (Named hypotheses). Section O adds none. Section P adds none; its inputs are listed in §P (Inputs). Section R adds `NoInterior`, `EntryPerBit`, `CrossedAreLost` and `LinkMetric` (R; given `CrossedAreLost`, `LinkMetric` is equivalent to the balance, `linkMetric_iff_balance`). Section Z adds `ExactLinkDeficit` / `LinkDeficit`, `BallModularEnergy` and `Equilibrium` (Z; with them Einstein's equation holds with nothing registered, `einstein_within_links`, and none of N's or R's registration hypotheses is used). Section AD adds none: `ReversibleInside` is a class of variations; for it `Equilibrium` is a theorem and the stress is `X g_ab` (`reversible_inside_forces_vacuum`), and for variations that carry matter `Equilibrium` is restated as the crossing balance `E · (link gain) = −δS_crossing` (AD(d), NOT SHOWN). Section AA adds none; it uses `QuantumCutRecord`. Section U adds `Focusing.GeneratorSegment.raychaudhuri`, `Focusing.CompleteGenerator.raychaudhuri`, `Focusing.NullEnergy`, `CasiniBound.ModularFirstLaw` and `CasiniBound.WedgeModular`, and discharges `SpeedLimit` (`SpeedLimits.speedLimit_of_margolusLevitin`). Section W adds `LinkMetricField` (the link counts are a Lorentzian metric's areas at every point) and `WholeLinks` (whole links on each cross-section; with it `LinkMetric` is a theorem, `linkMetric_of_wholeLinks`). Section Y adds none. Section AC adds `LinksAreCapacity` and uses `NoInterior` and `NullEnergy`; on its capacity ledger (the horizon's count is the outside's lost capacity, `capacityBits`) `LostRegistrars.flux_is_lost_heat` (`capacity_heat_law`, wherever `δQ ≥ 0`), `EnergyIsTickCost` (`energyIsTickCost_capacity`), `CrossedAreLost` (by construction of `CapacityBoundary`), `Absorbers.ledger` with `AbsorbedBeyond` (`capacity_eq_absorbers_iff`: the ledger counts light at `f = 1`), `FluxIsBoostEnergy` and `ModularLedger`'s two hypotheses are not needed; the old ledgers' statements above stand as statements about those ledgers. Section AH adds `SectorIsArea` (the link sector's entropy change is `E` times the link gain) and restates `LinkDeficit` and `BallModularEnergy` (finite form) on `WholeLinkBall`; it replaces `Equilibrium` for product-to-product reversible changes by the whole-link equation `E k = (2π/ħ)Δ⟨B⟩ − D` and Einstein's time–time equation with remainder `(τ + 4ħG D)/coef` (`einstein_remainder`), and proves the remainder does not vanish for the prime cuts on the cold side (`prime_cold_obstruction`). Section AE adds `SpheresCounted` (the links crossing each geodesic sphere number its area over `a`, to within `τ/a`) and makes the geometric half of `LinkDeficit τ` a theorem for the slices of constant curvature (`area_deficit_bound`, `linkDeficit_of_spheres`; `LinkDeficit` stays a named hypothesis at a general centre). Section AK adds none: it discharges the COMPARISON `G₀₀ = 3K` of `time_time_within_links` (`G00_of_slice`, `time_time_static`), derives the Hamiltonian constraint in the static frame from `SpheresCounted` in that frame, `BallModularEnergy`, stationarity and `ModularIsBoost` (`hamiltonian_from_links`), and proves the matter-carrying case of the Einstein static universe (`esu_time_time`, `esu_link_lambda`, `esu_links_and_counts`). Section AB adds `StaticRates` (records at rest count in fixed ratios to a reference record: the lapse) and `LinkLapse` (W's link metric together with `StaticRates`); D¹⁷'s pointwise test with a lapse, `NullDust`, is a definition. Section AG adds none; it uses `CoherentSupply` and `WholeBits` (X) in `forced_alignment` and `no_hot_horizon_record`, and links P's forced count, AC's lost capacity and Z's cut entropy on one history: forced `=` cut entropy `+` information `=` lost capacity at the unfolded reference (`horizon_whole`, `history_unfolded`). Section AI adds none: its input is the definition `DirectionBlind` (the link counts record no direction; READING of premises 18 and 22), and with the crossing condition `N(x) > 0` it is equivalent to W's metric statement at a point (`blind_iff_metric`), so W's `Isotropic` is no longer needed for the metric to exist; frame-blindness of an area form gives the Lorentzian area form in `2 + 1` (`area_form_2p1`). Section AQ adds none: it proves the `3 + 1` statement (`frame_blind_area`, `blind_links_frame_blind`) with the input that the squared count is a quadratic form in the bivector and the READING `FrameBlind` (definition), and shows that AB's tilt law is equivalent to frame-blindness (`tiltLaw_iff_frameBlind`). Section AJ adds none: it takes premise 19's reading `Continued` (the pair state is annihilated by the continued pattern's lowering operators) as input and discharges `ModularIsBoost` for the cut's state of finitely many wedge modes (`WedgeModes.modular`), so `unruh_temp` is a theorem there with no named hypothesis (`WedgeModes.unruh_temperature`) and Z's capstones hold for that matter sector with `ExactLinkDeficit`/`LinkDeficit`, `BallModularEnergy` and `Equilibrium` only (`ModeBall.einstein_eq`); `ModularIsBoost` stays named elsewhere. Section AF adds `ConformalLinks` (W's isotropic links with count `e^{2V}` per unit coordinate area together with `StaticRates` at `N = e^U`) and `StressSupport` (the stress balances the count ratio's gradient, `∇P = −(ρ + P)∇ln N`; equivalent to conservation of the fluid at rest, `stressSupport_iff`). Section AL adds none; it derives the unit `u` of `gibbsBoost` from `BallModularEnergy` (`ball_unit`: `β(ℓ) = 2π ε₀ ℓ/((d + 1)ħ)`, so a ball smaller than `ℓ₁ = (d + 1)ħ/(2πε₀)` reads its matter on the hot side), proves the remainder `D` vanishes on the hot side and for many systems (`hot_side_room`, `hot_side_whole_links`, `many_systems`), and locates the window of ball sizes where the hot side and whole links meet (`window_quanta`). Section AN adds `SliceCountedIn` (a frame's links count the sphere of its own slice) and `SecondOrderCounted` (in every frame, the `ℓ⁴` term of that sphere), proves `R[h_u](p) = 2G(u, u)` (`gauss_scalar`) and the second-order deficit of a slice from its 2-jet (`jet_deficit`), and gives Einstein's equation, the whole tensor with matter, from ten frames to within a tolerance (`einstein_within_window`) and exactly from `SecondOrderCounted` (`einstein_every_slice`). Section AO adds none; it takes the link entanglement `E` free (`window_iff_le`: the window is open iff `E ≤ qV(ℓ₁)/(Kε₀)`), computes a weak link's three counts and the ratio of the two routes' Newton constants (`newtonG_ratio`, `newtonG_ratio_unfolded`), gives the window for maximally entangled links as `ε₀⁴ ≤ 125 q ħ³/(6π² K ln n)` (`window_max_entangled`), and refutes the averaged reading of fractional links for unlumped matter (`mean_sub_link`, `mean_remainder_ge_fract`). Section AR adds none: on AM's ladder with the integers as levels (the whole prime system), the remainder of the whole-link equation is the fraction `1 − 1/β₀` of the signal (`ratio_tendsto`), which rescales Newton's constant to `G/β₀` at large boost (`coupling_tendsto`), and with a finite link sector entropy-linear matter forces `T ∝ g` (`int_ball_stress_vacuum`). Section AS adds no hypothesis on any cut. At the level of the whole it replaces `Equilibrium` by the `locks` field of `FoldedWhole` (a DRAFT COMMITMENT (lead), not an author premise: `δS_area + δS_matter` per deficit coefficient tends to zero in every rest frame along the whole's cuts) and `ExactLinkDeficit` / `LinkDeficit` by its `counted` field (the link-count misfit per coefficient tends to zero frame by frame); `BallModularEnergy` stays, per cut. With them Einstein's equation holds exactly (`FoldedWhole.einstein`), no cut satisfies `Equilibrium` with `ExactLinkDeficit` or `LinkDeficit τ` for any `τ` when `T ∝̸ g` (`finite_cut_short`, `no_cut_counted`), and the structure is inhabited with matter (`matterWhole`, `exists_matter_whole`). Section AT adds none: on AS's `FoldedWhole` it proves the record face on every cut (`record_face`: the first-order information is `0`), the order face from `locks` or from `counted` alone (`order_face_locked`, `order_face_geometric`, `static_order_face`), and on AH's `WholeLinkBall` the iff between the commitment's shortfall and the information (`wholeLink_record_iff`). Section AY adds none: it removes AQ's input on spacelike elements, deriving the quadratic area form from frame-blindness and additivity of the count (`SpacelikeOrbit.orbit`, `count_eq_of_additive`, `blind_links_count`). Section AU adds none: it inhabits `FoldedWhole` with link counts read off the slices of the Einstein static universe through AN's `SliceCountedIn` (eventually in each frame) and AE's `ReferenceCounted` (`geometricWhole`, `counted_of_slices`), and shows `locks` is equivalent, given `counted`, to the cuts' cosmological values converging to `(G − 8πG T)(u,u)` (`locks_iff`). Section AV adds no hypothesis on the geometry or the matter. It extends `FoldedWhole` by the structure field `realised` (`DirectedWhole`): for every rest frame, from some cut on, the cut's change is a reversible change of the ball (`Carries`, a definition; reading of premises 0 and 18). With it every cut's defect is `D + I ≥ 0` in a carried frame (`defect_eq_of_carries`), the shortfall is one number per cut with a fixed sign up to the grain (`direction`), strictly on one side when `T ∝̸ g` (`no_map`), and zero only in the limit (`toward`); `I ≥ 0` is now proved with no faithfulness hypothesis (`Sector.corr_nonneg'`). Section AX adds `ConformalCharge` (the field step: the change of the ball's charge under its own flow `ζ̂` is the `ζ̂`-weighted integral of an energy density on the slice with centre value `T(u, u)`) and with it, for a density of constant gradient and `X = 0`, makes `BallModularEnergy` a theorem (`ballModularEnergy_of_affine`); the flow `ζ̂`, its conformal Killing equation, the map from the wedge and the coefficient as the ball's weighted volume are theorems (`zetaHat_conformal_killing_trace`, `boost_orbit_integral_curve`, `integral_ballWeight_eq_coef`). For non-conformal matter the form, scaling and frame-independence of `X` stay inside `BallModularEnergy`.

The quantum ledger is still stated with equality in `one_heat_law`; `RecordedQuantumHistory.quantum_heat_law` proves that every implementation whose labels enter a full record of finite capacity exports at least that ledger's heat. The `clockedBits` computer is a model, not a hypothesis about nature.

## Referee objections

These are objections an outside referee would raise. Where I hold a view of my own it is marked.

1. **Dephasing need not export heat** (referee). Pure dephasing can conserve the system's energy; the standard account puts the entropy increase into system–environment correlations, not into heat. *My view:* the heat is not paid by the dephasing itself but by the record that receives its label. §A1–A2 prove that a record of finite capacity must merge what it cannot hold, and that the second law then charges at least `k_B T ΔS_vN` once the record is full (`quantum_heat_law`). §A3 makes the record the memory of the finite cut that registers, so its capacity is `|M|` by definition; what is assumed is `CutRegistrar`, one second-law process per step. A referee may still ask whether a given laboratory environment registers through a finite cut; an environment with unbounded memory defers the heat indefinitely, and the theorem says so (`δQ + T dS_record ≥ T dS_produced`).
2. **The uniform prior is a choice** (referee). `collapse_heat_ge` starts from the uniform distribution on the compatible states. From a non-uniform prior the floor is `k_B T ×` the entropy drop, which can be less than `k_B T ln 2 ×` the merged-state bits, because `stepMergedBits` counts states, not probability. *My view:* `absorb_heat_ge` and `RecordHistory.heat_ge` take the actual distributions, so their floor is the entropy of the labels, not a count of states; the uniform prior enters only `collapse_heat_ge` and `readout_heat_ge_exponent`.
3. **The clocked computer is a straw man** (referee). Real clocked logic need not erase every register at every tick (clock gating, event-driven design). The theorem is about the floor of a computer that does; the programme's claim is that the whole is the limit in which nothing unregistered is paid for.
4. **The area law is the whole content of Jacobson** (referee). With `η` an input, the registration reading adds a temperature with a tick-rate interpretation and a monotone count, not the Einstein equation itself. *Status after D′:* the heat law is now derived from the emitters' ledgers; the area law is reduced to `LostBitsPerArea`, a density that fixes `η`, and that density is still an input.
5. **The null energy condition fails for quantum fields** (referee). Where it fails, `η δA` can be negative and is not a count. *My view, from D′:* the count of lost registrations stays a `TickCount` there; what fails is the identification of the flux with lost heat (`flux_ne_lostHeat`) and so the area law. This matches the generalised second law in form (a monotone total where the area alone can shrink), but that link is a reading, not a theorem here.
8. **The flux identification** (referee). `flux_is_lost_heat` identifies Jacobson's boost-energy flux with the heat an emitter pays for registrations made after it crosses. Matter crossing a horizon need not be a thermal registrar at `T_U`; the identification is the physical content of the derived heat law.
9. **The lattice is a model** (referee). `cut_bits` uses nearest-neighbour registration on a cubic box; the cross-section count would change for long-range registration, where the outside registers deep sites directly.
6. **The speed-limit constant** (referee). Margolus–Levitin gives the crossover `(2 ln 2/π) k_B T/ħ`, not `k_B T/ħ`. The identification of a tick with one thermal time remains a premise outside the Unruh case.
7. **Units** (referee). The horizon instance uses `k_B = c = 1` with `ħ` explicit; the quantum instance keeps `k_B` free. The law is the same; the instances do not share a unit convention.
8. **Freshness is assumed** (referee). Answered on the oscillator side: `CorrRecordHistory.heat_ge` holds for arbitrary joint laws with `H(label | record)` in place of `H(label)`, and freshness is exactly the case of equality (`condEntropy_eq_iff_indep`). If the same basis is measured twice the second label is a copy of what the record holds, `H(label | record) = 0`, and nothing more is charged. On the quantum side, for a record that keeps every outcome, `entropy_le_sum_condEntropy` bounds the entropy produced by `Σ H(b_k | b_{<k})` with no freshness; for a record of fixed capacity the corollary with a free joint law carries a mutual-information correction (`quantum_clausius_corr`), which cannot be dropped there (`mutualInfo_term_needed`); with the record fed by the history's own collapses it is dropped (`QuantumCutRecord.quantum_clausius`, §A6).
9. **The carrier's final state** (referee). The process ends with the label's carrier at `slot`. A referee may call that a reset. *My view:* it is the statement that the label has entered the record; a carrier that kept the label would be part of the record, and its states would count in `|R|`.
10. **Where `n^{9/4}` comes from** (referee). `forced_merge` and `heat_ge_triples` take `n^w` as an input. §A4 derives what the model fixes: the record of a whole over `ℝ` (`WholeRecord`) has one cell per term, so at least `R(n) ≥ n^{9/4}` cells; for the cheapest whole the cells are `R(n)` and the forced heat per collapse is `k_B T ln (n³/R(n))`, exponent `3/4` in the limit. The choice of the cheapest whole is a reading of premise 13, not a theorem.
11. **Product structure** (referee). `TripleCoupling` ties a collapse's blocks to `n × n × n` by coupling each mode through a product of three primes outside the cut. It is inhabited for every `n` and cut, but a given system has to be coupled this way; equal weights are a condition on the state.
12. **The product readout records the output in `n² < n^{9/4}` cells** (referee). *Answer, proved:* for `n ≥ 2` and every whole over `ℝ`, the product readout puts two histories that the whole registers in different terms into one cell (`productReadout_not_wholeRecord`). It is a record of the job's output, not of the whole's terms, and its floor per collapse from the second law is `k_B T ln n`, above the floor `k_B T ln (n³/R(n)) ≤ k_B T (3/4) ln n` of the whole's record (`productRecord_heat_ge`, `rankRecord_floor_lt_product`). *My view:* what a physical registration records, the terms or the output, is the open question; the theorems settle what each costs and which one is the record of the whole.

## What would count as a checkable prediction

1. **Clocked versus unclocked floor.** For one computation on `n` registers of `|M|` states run for `t` steps, a globally clocked implementation that rewrites every register at every tick has Landauer floor `n t k_B T ln |M|`; an implementation that writes only where the computation merges states has floor `k_B T ln 2 · Σᵢ cutCountᵢ`. The prediction is the difference, and that it grows linearly in `t` for every register whose update is reversible. Measurable in calorimetry on low-dissipation logic (single-electron or nanomagnetic bits, where `k_B T ln 2` has been resolved; `Anchors/LandauerErasure`).
2. **Decoherence heat per registered bit.** An environment that dephases a qubit at temperature `T` and keeps the label in a record of finite capacity exports at least `k_B T ΔS_vN` per collapse once the record is full (`quantum_heat_law`): `k_B T ln 2` for an equal superposition of the two blocks and zero for a block-diagonal input, whatever the strength of the coupling. Before it is full the deficit is at most `k_B T ln |R|` in total. Standard pure-dephasing models predict no energy flow. The prediction is the onset: no heat needed until the record's capacity is used, then at least `k_B T` per nat of entropy produced.
3. **The registration rate at the Unruh temperature.** A detector of proper acceleration `a` that registers at its thermal tick registers `a/2π` per unit proper time, one per `2π` of rapidity, independent of `ħ` (`unruhCount_own`). Any analogue-gravity realisation of the Unruh effect that can count detector transitions per proper time tests the rate directly, not only the temperature.
4. **Fast registration costs more than Landauer.** Under the speed limit, a registrar running faster than `(2 ln 2/π) k_B T/ħ` (about `1.7 × 10¹³ s⁻¹` at 300 K) must pay at least `πħν/2` per bit, growing linearly with the rate. Finite-time Landauer bounds from stochastic thermodynamics give an excess decreasing as `1/τ` at slow rates; the crossover regime is where the two would be compared.

## Next steps
* AL: the value of `ε₀` (the window is open for ordinary matter only if `ε₀ ≲ (q(ħc)³)^{1/4}`); how many independent prime systems premise 4's whole puts in a ball (the many-systems escape); a lower bound on the reference energy that every small-remainder state needs, and its place in `Λ` under premise 1.

* AF: the Hamiltonian constraint from the links (a model in which tied-up patterns change the isotropic link count per unit area as `R[h] = 2αρ`); `StressSupport` from the substrate (internal motion of tied-up patterns); `h` beyond conformally flat; the interior Schwarzschild solution glued to the isotropic exterior.

* §A8: the quantum side-information bound `S(b_k | M)` with the memory unread, and `I_p ≥ I_q` (monotonicity of relative entropy under `P ⊗ id`, from `quantumRelEnt_mix_le` and a phase twirl).
* §A6: the von Neumann form over a stretch starting after step `0` (`S(ρ_q) − S(ρ_p) ≤ H(b_p … b_{q−1} | b₀ … b_{p−1})`), which would remove `start_zero` from `QuantumHorizonCut`.
* `R(2) ≥ 7` (Winograd) in the library's `Whole.separatedRank`, which makes Strassen's whole a rank-optimal `WholeRecord` (`rankOptimal_wholeRecord_two`); for `n ≥ 3`, whether some rank-optimal whole has each history in one term.
* A concrete `ForwardWhole` presenting fresh triple modes at every step, so that `labelCut_triple_heat_ge` is instantiated, not only stated.
* Derive the area law, or a bound of either sign, from the cut-counting in `AreaFromCut`.
* Done in D″ for the continuum: bits and `δA` share `c` (`continuumBits_eq_weight`) and the count has the `t²` scaling. Still open: whether the cross-section holds the lost registrations (the balance), and `σ`.
* D‴: a physical record with a real capacity (the finite record fails on the whole null cone, `deltaA_eq_zero_of_finite`); `labels_are_lost` from the emitters; whether anything in the core forces `HorizonMergeFree` or `HorizonSaturated`. D⁵: the programme's own record is not merge-free; for finite cuts saturation is uniformity over the cut's states; `MergingLaw θ` from the emitters, and the accounting (history or bit) that fixes `θ`.
* ~~Inhabit the full set of D″ hypotheses with `Emitter` ledgers: one horizon geometry, a `LostRegistrars` and a `CrossSection` that balance with nonzero bits.~~ Done in D⁗ and D⁶.
* D⁷: `ℓ` (lost ticks per registrar the cross-section gains) from a model of the pencil's window, which decides the branch; the horizon's write map, which decides `θ`; the cell record as a `CutRegistrar` of a whole that presents the ticks; the record's bath.
* D⁶: a continuum witness, which needs `SpacetimeDiffGeom` on a space of differentiable fields; an `R` that is the Ricci tensor of a metric on the region; what physical count a non-integer weight `W(k) ∝ |k₀|` is.
* ~~D⁶: a continuum witness; an `R` that is the Ricci tensor of a metric on the region.~~ Done in D⁸. Still open from D⁶: what physical count a non-integer weight `W(k) ∝ |k₀|` is.
* ~~D⁸: derive `δA(k) = c k·R̂ k` in the metric witness from null congruences of the metric.~~ Done in D¹⁰. Still open from D⁸: a `FieldDiffGeom` from an arbitrary `Geometry.Metric` with an orthonormal frame.
* D¹²: derive `CellsAreRegistrars` (the cross-section gains one registrar per filled cell, to within one per pencil) from a model in which the cross-section's registrars are the record's cells; a model of the tick phase; correlated ticks.
* D¹⁰: `EquilibriumCongruences` for an arbitrary metric (a local equilibrium null congruence through every point and direction, smooth on the chart); the pencil's area beyond the first-order expansion.
* ~~D⁸: derive `δA(k) = c k·R̂ k` in the metric witness from null congruences of the metric.~~ Done in D¹⁰. ~~Still open from D⁸: a `FieldDiffGeom` from an arbitrary `Geometry.Metric` with an orthonormal frame.~~ Done in D¹³ (`FrameRegion.geom`).
* D¹⁰: `EquilibriumCongruences` for an arbitrary metric. Done in D¹³ for every metric `e^{2φ} η` (smooth `φ` on `ℝᵈ`), and to first order for every metric. Still open: exact congruences for metrics with nonzero Weyl tensor (the eikonal equation near a point), an orthonormal frame field for a metric outside `TimeSplit` (constructed for every metric in it in D¹⁴), and the pencil's area beyond the first-order expansion.
* A horizon geometry along the label (`HorizonGeometry` at each moment of the pencil's history), so that `flux_is_lost_heat` is stated per sub-interval and the history ledger is tied to `δQ` at every moment, not only over one interval.
* D¹⁵: a model in which a horizon cross-section's area grows by the registrations that cross it (the lattice record gives a flux through a fixed cut, not a gain; `gain_eq_cells_iff_doubling`); whether a pencil's interval is one step or one crossing time of the record; a lattice `CrossSection` with area `a^{D−1}` per site for record dimension `D ≠ 3`.
* D¹⁶: `AreaIsCount` (the horizon's area is the growing record's count) from the record; ~~a metric from the record's delays and the comparison of its light-ray `δA` with the count gain~~ (done in D¹⁷: it fails wherever there is matter, `d ≥ 4`); focusing of a bundle's cross-section in a lattice with inserted cells.
* D¹⁷: a count whose rate per signal step falls near matter (`g₀₀ ≠ −1`), and a placement law that writes absorbed cells with the profile of a potential; the isotropic and mixed growth cases; whether a conformal factor from another count passes the test.
* N: whether the registrations of what crosses a horizon saturate the budget bound (the remaining content of `EnergyIsTickCost`); the absorbers' ledger for light from the model, and `f` for physical radiation; the test of `f T_rad` against free-streaming radiation; a record with memory whose count is delayed.
* M: ~~the action per tick `ħ ln 2/2π` from the substrate, or its failure~~ (N: it is the saturated budget bound at `T_U`); velocity as a ratio of counts derived from the modes; a cut for the horizon's cross-section that reads the primes of the matter crossing it (which would decide `CellsAreRegistrars`); ~~a dust geometry in `d = 4`~~ (done in O).
* P: exchange as copies of one frequency from the prime oscillators; whether an accelerated record's horizon is a `LostForever` cut of the substrate (the author's choice between event horizons and every record's own horizon, §P(f)); a horizon whose link number grows by what crosses it, compared with `σ δA`; tick avoidance for returning content at any delay.
* O: the energy factor `e^{−f}` of light from the substrate or the null congruences; `cells_iff_balance` instantiated for the dust instance; matter at speeds `0 < v < 1` against a metric; a metric selected by the patterns rather than checked against them.
* V: a theorem linking section P's inflow steps to the infalling clock's count; a reversible whole past the end of the expanding chart (section M's tied-up modes); an exchange in the fluid's continuation that moves content across a mode cut (the prime sector moves none); the "one outside link per entry" half of `NoInterior`, now isolated from premise 19.
* R: `NoInterior` and the upper half of `EntryPerBit` from the premises, or the author's statement of them; the Lorentzian existence condition for the link metric and a lapse from local registration counts (D¹⁷); an exchange graph that passes `LinkAreasQuadratic`; whether a horizon's added links keep it.
* R: `NoInterior` and the upper half of `EntryPerBit` from the premises, or the author's statement of them; the Lorentzian existence condition for the link metric and a lapse from local registration counts (D¹⁷); an exchange graph that passes `LinkAreasQuadratic`; whether a horizon's added links keep it.
* T: `ModularIsBoost` for a model of the programme's horizon (a faithful state of the horizon's cut and the boost charge of what it exchanges); the infinite-dimensional version (Tomita–Takesaki, Araki relative entropy); `Absorbers.ledger` in the modular form; whether the pencil API should state `flux_is_lost_heat` at first order.
* Z: `Equilibrium` (fixed total modular energy of the ball) from the exchange's own dynamics; a link count in the ball's cross-section that tracks `δA` to within one link (`LinkDeficit τ`) for a real exchange graph; `BallModularEnergy` (the CHM generator) for the exchange's own state rather than as input (AX: reduced to `ConformalCharge` for conformal matter); non-maximal and non-uniform links in the area law; the infinite-dimensional (type III) version of `cut_entropy`.
* W: a time-direction law for the link counts (the count on a time-tilted cross-section falling to zero at the signal cone) and the lapse from it, with D¹⁷'s matter dependence; the Crofton integral over a finite cross-section and the whole links crossing it (the content of `WholeLinks`); isotropy, or the linear-image condition, of the exchange from premise 4; the converse of the closure condition (Toupin–Schönberg) and zonoid uniqueness in Lean.
* AG: a realisation of the equality cases (a horizon whose links are maximally entangled, or whose crossings are in the cut's own state); the identification of X's alignment record with P's forced record (`hjoin`); one object carrying both the classical inflow and the quantum link state; a model in which a record away from a one-way cut has its count rate computed from the exchange's energy without the field equation; the reference state for infinite-dimensional link ends.
* AK: ~~the link deficit in a boosted frame of the Einstein static universe~~ (done in AN); the lapse equation and the trace-free equation from the counts or the links for curved `h`; a static interior with `ρ > 0` (constant-density Schwarzschild) on the link route.
* AN: the remainder beyond second order for a real slice (normal coordinates, a surface measure); which slice a link count sees (§AN(e)); `SecondOrderCounted` outside the window, or a reason the exchange supplies it there; the window theorem for a finite matter sector that realises `BallModularEnergy` in the ten probe frames (a witness).
* AJ: the untruncated wedge mode as an operator state on `ℓ²` (its diagonal form is built in AM); ~~a ball's patterns (conformal map from the wedge), to meet Z's `BallModularEnergy`~~ (done in AX up to the field step `ConformalCharge`); the continuation through a Schwarzschild or de Sitter horizon.
* AM: the two walls of the whole-link route, a link sector of finite capacity and a matter sector of finitely many modes; a field's worth of modes sharing the charge (`m ≫ Q_u/C` in every frame); ~~the matter at the transition `β = 1`~~ (done in AR: the integers' entropy is linear in the charge, `D/Q → 1 − 1/β₀`, coupling `G/β₀`); the ball's `coef` chosen frame by frame.
* AR: `many_systems` for the integer ladder, and the number of independent prime systems in a ball (the reconciliation of the running coupling `G ℓ₁/ℓ`); a link sector of unbounded capacity hosting the every-frame family in one ball; the elementary bounds `⟨H⟩_β ≍ 1/(β − 1)`; Bost–Connes' state at `β ≤ 1` as the limit of the cuts.
* AS/AU: AU built a folded whole whose links are read off the Einstein static universe's slices and whose matter moves are states frame by frame (`geometricWhole`); the geometry there is given. Open: a folded whole whose geometry is not given in advance (the cuts' counts fixing `G` rather than counting a chosen `G`), and one for a geometry with no global symmetry (a point of a general metric, with `P` varying along the cuts' centres); ~~the record face (locked energy as information, premise 22, §Y) and the order face (synchronisation as time, premise 25) of the DRAFT COMMITMENT, stated for the same whole~~ (done in AT: one locked quantity, order face over all rest frames).
* AT: the converse of the order face (a cut-level family of records with `StaticRates` on a neighbourhood, tied to the cut's link counts, and the convergence of its count-ratio lapse); a whole of finite-change cuts (`WholeLinkBall`s) carrying matter, with the information per coefficient vanishing (hot side or many systems, AL, AR), which `prime_record_face` forbids at `β = 2π`; the order face for curved link geometry (AF's conformally flat `h`).
* AS/AU: AU built a folded whole whose links are read off the Einstein static universe's slices and whose matter moves are states frame by frame (`geometricWhole`); the geometry there is given. Open: a folded whole whose geometry is not given in advance (the cuts' counts fixing `G` rather than counting a chosen `G`), and one for a geometry with no global symmetry (a point of a general metric, with `P` varying along the cuts' centres); the record face (locked energy as information, premise 22, §Y) and the order face (synchronisation as time, premise 25) of the DRAFT COMMITMENT, stated for the same whole.
* AW: Skolem–Noether for *-automorphisms of a full matrix algebra (every *-automorphism inner), which would extend `modAut_isInner` to every one-parameter group of *-automorphisms of a finite cut; the infinite statement of (e) (Connes cocycle, `T(M) ≠ ℝ` forbids a state with the reversed flow) once the library has Tomita–Takesaki; whether the sign of the outer flow of a type III₁ algebra is the whole's direction (forward toward the whole) or only a parametrisation.
* AX: `ConformalCharge` from a mode expansion of a conformal field on the diamond (how a mode's `ζ̂`-charge spreads over the slice); a cut per rest frame whose charge is that frame's `ζ̂_u` (mismatch 2); the non-conformal `X` (its scaling with `ℓ`, frame-independence and value, against Casini–Galante–Myers 2016); the inverse of `wedgeMap` (bijectivity onto the diamond); the map for a ball in a curved geometry.
