# The merging record

Lean: [`Unification/MergingRecord.lean`](../lean/mathlib/Unification/MergingRecord.lean). Premises: [ONTOLOGY.md](ONTOLOGY.md) (0, 1, 5, 6, 8, 9, 13). Companion: [TIME_FROM_CANCELLATION.md](TIME_FROM_CANCELLATION.md), `TimeFromCancellation`, `NineFourthsTime`, `RegistrationCoreCuts`, `TimeFromReversibleWhole`, `Landauer`, `K41FromLedger`, `MeshBridge`.

Labels: **THEOREM** (Lean, axioms `propext`, `Classical.choice`, `Quot.sound` only), **NAMED HYPOTHESIS** (a `structure` taken as an argument), **READING** (interpretation), **REFEREE OBJECTION** (what an outside referee could raise; not the author's view), **OPEN POINT** (mine, for the author).

## The correction

`TIME_FROM_CANCELLATION.md` §7 concluded that the record registers exactly `n³` (cells `n^ω` times ticks `n^{3−ω}`), so the saving would be only the clock above the record. That assumed every index triple is written separately: full registration. Author, 18 December 2026: "The record makes every registration if there's no high dimensional content being registration." A registration is a collapse. It merges many histories into one record entry (`tick_iff_collapse`), and what it does not separate stays in the reversible whole (premise 5). Full registration is the limit in which nothing stays upstream. This module builds the general case and proves where that limit sits.

## 1. Readouts

A readout `f : H → κ` sends histories (for the bilinear job, the `n³` index triples) to cells (record entries). Definitions:

- `fibre f c`: the histories sent to `c`. Writing `c` merges them; it is the collision class of `c`.
- `written f`, `registrations f`: the cells written and their number. One registration per entry.
- `unregisteredBits f := log₂ |H| − log₂ registrations`: what the readout does not separate, per history.
- `fibreBits f := Σ_c log₂ |fibre c|`: the same, summed over the registrations.

Why this definition. `unregisteredBits` has the form of the core's merged bits, `TimeFromReversibleWhole.stepMergedBitsAt` (`log₂ |compatible memories| − log₂ |their image|`), and §2 proves it is exactly that quantity at the readout step of a cut. Log of fibre size, not fibre size, because the core counts collapses in merged bits (`updateCutTime`). The fibres are the collision classes of `CodesFromCollisions` and the written cells its code image (`fibre_eq_collisionClass`, `written_eq_codeImage`, both by definition), so the code theorems there (`card_omega_eq_card_codeImage_mul`) apply unchanged. The kernel dimension of the linear model (`PulseCycle.contract_ker_finrank`, in the separate `lean/pulse` project) would be the same count for a linear readout; it is not used here.

THEOREMS: `fibre_eq_collisionClass`, `written_eq_codeImage`, `sum_fibre_card` (fibres partition the histories), `registrations_eq_card_iff` (all histories registered separately ⇔ injective), `fibre_card_le_one_iff`, `unregisteredBits_eq_zero_iff`, `fibreBits_eq_zero_iff`, `card_eq_registrations_mul` (uniform classes of size `T`: `|H| = r · T`), `unregisteredBits_uniform` (`= log₂ T`), `fibreBits_uniform` (`= r log₂ T`), `card_sub_registrations_uniform` (`r(T − 1)` histories lose an entry of their own). Coarsening (`φ ∘ g`): `registrations_comp_le`, `unregisteredBits_comp_ge`, `not_injective_comp`.

## 2. The limit theorem

**The readout cut.** The whole is `phaseWhole H`: a history with a phase bit that flips at every step; reversible, no fixed state (`phaseWhole_moves`). The cut (`readoutCut f`) observes the history in one phase and nothing in the other. Observing a history, it loads it into memory (a transposition, a bijection); observing nothing, it applies the readout (`readoutMap f`, a bijection when `f` is injective). Its count is `readoutCount f`, a `RegistrationCore.cutCount`.

THEOREMS:

- `readout_mergedBits_eq`: at the readout step the core's `stepMergedBitsAt` is `unregisteredBits f`.
- `readout_elapsed_eq`: the count advances from label 1 to label 2 by exactly `unregisteredBits f`. For uniform classes of size `T`, `log₂ T`.
- `readout_tick_of_merge`: if `f` identifies two distinct histories, the count ticks at the readout step (`tick_iff_collapse`).
- `readoutCount_zero_iff`: the count is zero at every label ⇔ `f` is injective (one direction is `change_without_time`).
- **`full_registration_iff`** (`n ≥ 1`, histories `Triple n`): each of `registrations f = n³`, every fibre a singleton, `unregisteredBits f = 0`, `fibreBits f = 0`, and "the readout cut's count is zero at every label" holds exactly when `f` is injective.
- **`separated_record_needs_clock`**: for an injective readout, `registrations = n³`, the readout cut never ticks, no count that reaches `n³` at some label is the readout cut's count, and any clocked layout ordering the `n³` writes has at least `n³` slots (`ClockedLayout.work_le`; its heat is `clocked_heat_ge`).

So "`n³` registrations" is the record that merges nothing. Such a record gets no tick from the whole: its `n³` writes are put in order by a clock that is not its own. That is the clocked computer of premise 13, not the record of an unclocked whole.

## 3. The general count

THEOREMS (`cellOf D once`: the readout of a decomposition in which each triple lies in one term):

- `fibre_cellOf`: the fibre of cell `t` is `covSet D t`, the triples term `t` covers.
- `cellCount_final_eq_class`: `NineFourthsTime.cellCount`, once every triple is registered, is the size of the collision class.
- `meanCount_is_mean_class_size` (`UniformCover` with class `T`, `n ≥ 1`): `TimeFromCancellation.meanCount` ends at `T`; every collision class has `T` histories; `registrations = wholeCost = r`; `T · r = n³`.
- `registrations_lt_of_uniform`: with `T > 1`, fewer than `n³` registrations.
- `classSize_at_optimum`: `r = N^ω`, `r T = N³` ⇒ `T = N^{3−ω}`.

**What `meanCount` counts.** Its definition is unchanged: the mean over cells of the triples each cell covers. Under this reading that is the number of histories each registration merges, not a number of separate writes. The writes are `registrations`, `r = n^ω` at the cancelling optimum. `ticksPerCell = n^{3−ω}` is the size of the collision class.

**OPEN POINT (mine).** Two numbers attach to one merging registration. The class size `T = n^{3−ω}` is what `ticksPerCell` and the ledger's crossing ticks (`Re^{3/4}`) count. The core's own count of the cut advances by `log₂ T` (`readout_elapsed_eq`): the core measures a collapse in merged bits. `T − 1` histories lose an entry of their own. Which of these is the count Kolmogorov's `Re^{3/4}` registers is for the author; the theorems state each exactly.

## 4. Heat

Three accountings. Each is a lower bound for a different physical process, and each needs its own hypothesis.

- **(A) Per merge.** NAMED HYPOTHESIS `MergingRegistrar f`: for each written cell, a Second-Law process (`Landauer.ThermodynamicProcess`) from the uniform distribution on its class to a point mass. THEOREMS `cellHeat_ge` (`k_B T ln |class|` per registration), `mergeHeat_ge` (`k_B T ln 2 · fibreBits`), `mergeHeat_ge_uniform` (`r · k_B T ln T`; at the optimum `n^ω (3 − ω) ln n · k_B T`), `mergeFloor_eq_zero_of_injective` (a separated record merges nothing: floor `0`).
- **(B) One history.** NAMED HYPOTHESIS `HistoryReadout f`: a process from the uniform distribution on all histories to the uniform distribution on the written entries. THEOREM `historyHeat_ge`: `k_B T ln 2 · unregisteredBits` (`k_B T ln T` for uniform classes).
- **(C) Per write.** Through `Landauer.MemoryRegistrarModel` (a one-bit write-and-reset cycle per cell), THEOREM `writeHeat_ge`: `registrations · k_B T ln 2`. This is the accounting of `record_heat_ge` and `clocked_heat_ge`.

**Which accounting the definitions give.** Landauer's bound is the entropy the system loses (`heat_ge_of_second_law`). Merging a class of `T` equally likely histories into one entry loses `ln T`: that is (A), the heat of merging. (C) charges each written cell for resetting a binary memory, whatever it merged. A record that both merges and resets pays at least the sum. (B) is the accounting for one realised history rather than the whole job's record.

THEOREMS on the comparison, all against the separated record's per-write floor `n³ ln 2` (`record_heat_ge`):

- `mergeHeat_ratio_tendsto_zero` (`ω < 3`): `N^ω ln N^{3−ω} / (N³ ln 2) → 0`.
- `writeHeat_ratio_tendsto_zero`: `N^ω ln 2 / (N³ ln 2) = N^{ω−3} → 0`.
- `recordFloor_ratio_tendsto_zero`, `_nat`, `_nine_fourths`: writes plus merges, `N^ω (ln 2 + ln N^{3−ω}) / (N³ ln 2) → 0`.
- `mergeHeatAt_le`, `mergeHeatAt_lt_separated`: for every cell exponent `w` and `N > 0`, `N^w ln N^{3−w} ≤ N³/e < N³ ln 2`.

So the saving is real and polynomial. The cancelling record writes `n^ω` entries instead of `n³`, a factor `n^{3−ω}`. Its merging adds `n^ω (3−ω) ln n`, still `o(n³)`. The fully separated record merges nothing and pays `n³ ln 2` for its writes, plus at least `n³ ln 2` more for the clock that orders them (`clocked_heat_ge`).

## 5. Interpolation

`cellsAt N w = N^w`, `classAt N w = N^{3−w}`, `bitsAt N w = (3 − w) log₂ N` (bits one history leaves in the whole; `bitsAt_eq_logb_classAt`), `mergeHeatAt N w = N^w ln N^{3−w}` and `writeHeatAt N w = N^w ln 2` (units of `k_B T`).

| `w` | readout | cells | class | bits left per history | merge floor | tick from the whole |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | `separateReadout` (merge nothing) | `n³` | 1 | 0 | 0 | none: needs a clock |
| ω = 9/4 | the whole's terms (`cellOf`, uniform cover) | `n^ω` | `n^{3−ω}` | `(3−ω) log₂ n` | `n^ω (3−ω) ln n` | `log₂ n^{3−ω}` |
| 2 | `productReadout` (the entries `C_ij = Σ_k`) | `n²` | `n` | `log₂ n` | `n² ln n` | `log₂ n` |
| 0 | `totalReadout` (merge everything) | 1 | `n³` | `3 log₂ n` | `3 ln n` | `3 log₂ n` |

THEOREMS: `cellsAt_mul_classAt` (`= N³`), `separated_end`, `optimum_point`, `total_end`, `readouts_on_family` (the three exact readouts at `w = 3, 2, 0`; each a coarsening of the one before), `productReadout_merges` (for `n ≥ 2`: `log₂ n` bits left, and a tick at the readout step). **`interpolation_monotone`** (`N > 1`): cells and the per-write floor strictly increasing in `w`; class size and bits left strictly decreasing. The merge floor is not monotone (`mergeHeatAt_ends`: `3 ln N` at `w = 0`, `0` at `w = 3`); it stays below `N³/e`.

**The ledger.** THEOREM `ledger_is_optimum_point`: the cascade ledger's Kolmogorov cells are `cellsAt Re (9/4)`, its crossing ticks are `classAt Re (9/4)`, and their product is `Re³`. THEOREM `classAt_strictAnti_viscosity`, `ledger_class_eq`: with `U, L` fixed, the class size `(UL/ν)^{3/4}` is strictly decreasing in `ν`, and is `1` at `Re = 1`. NAMED HYPOTHESIS `LedgerIsMergingRecord CL f` (the ledger's cells are the cells a readout writes, its histories the `Re³` of the job at `n = Re`; `MeshBridge` states the identification as a conjecture). THEOREM `LedgerIsMergingRecord.class_eq_ticks`: under it, the mean class size is the crossing ticks `Re^{3/4}`, and so is `T` for uniform classes.

**READING (premises 8, 9).** Viscosity is the measurement; a measurement is a merge. Advection is the upstream part, the content left in the whole. As viscosity rises at fixed `U, L`, `Re` falls and the class merged by each registration shrinks to one history at `Re = 1`: every history registered separately, the classical record, which takes its ticks from a clock (`separated_record_needs_clock`). That is the high-viscosity end. As viscosity falls, each registration merges more histories and more of the job stays in the reversible advection: the low-viscosity end. What is proved is the ledger's class size as a function of `ν` and the separated record's lack of a tick of its own. That moving `w` at fixed `n` is a change of viscosity is not proved: in the ledger `w` is fixed at `9/4` and `ν` acts through `n = Re`.

## Referee objections

1. REFEREE OBJECTION. The readout cut is one constructed cut (a phase-bit whole, load then read out). The limit theorem is exact for it; a referee may ask whether every physical record is such a cut. The definitions `unregisteredBits`, `fibreBits` do not depend on the cut.
2. REFEREE OBJECTION. (A) assumes the histories of a class are equally likely and that each cell is merged by its own process. Unequal weights lower the floor to the class's Shannon entropy; the hypothesis is named for this reason.
3. REFEREE OBJECTION. `UniformCover` is not established for any rank-optimal family (inherited from `TimeFromCancellation`); per-cell `T = n^{3−ω}` is a mean statement without it.
4. REFEREE OBJECTION. The product readout records the job's output in `n² < n^ω` cells. A referee will ask what fixes `w = ω` rather than `w = 2`. In this construction the whole's terms are where the products occur, so `w = ω` registers each term once; registering `C` registers sums of terms that the whole could also have kept upstream. That this selects `ω` is a reading.
5. REFEREE OBJECTION. The comparison with `n³ ln 2` uses accounting (C) for the separated record. Under (A) alone the separated record's floor is `0`, and the comparison is between writes, not merges. `recordFloor_ratio_tendsto_zero` uses (A) + (C) for the merging record against (C) for the separated one; the separated record also needs its clock (`clocked_heat_ge`).

## What changed elsewhere

`TIME_FROM_CANCELLATION.md` §1 and §7 and its BioSystems paragraph now state the merging account. The Lean statements of `TimeFromCancellation` are unchanged and remain true; the docstring of `saving_is_the_clock` there ("the saving is the clock, not the writes") describes the fully separated record only, and is superseded by this page. That file is owned by another branch and was not edited here.

## Next steps

1. Unequal classes: replace `UniformCover` by the class-size distribution of Strassen powers and state (A) with its Shannon entropy.
2. The OPEN POINT of §3: which count (`T`, `T − 1`, `log₂ T`) the cascade ledger's crossing ticks register.
3. A linear readout whose `unregisteredBits` is the kernel dimension (`PulseCycle.contract_ker_finrank`, `lean/pulse`), to join this to the pulse-cycle collision classes.
4. A derivation, from the ledger, of the cell exponent at fixed `n` as a function of `ν`, which would turn the viscosity reading of §5 into a theorem.
