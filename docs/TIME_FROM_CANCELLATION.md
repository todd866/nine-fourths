# Time from cancellation

Lean: [`Unification/TimeFromCancellation.lean`](../lean/mathlib/Unification/TimeFromCancellation.lean). Premises: [ONTOLOGY.md](ONTOLOGY.md). Companion: [MERGING_RECORD.md](MERGING_RECORD.md) (the corrected count of registrations), [NINE_FOURTHS.md](NINE_FOURTHS.md), `NineFourthsTime`, `CancellationMeet`, `MeshBridge`, `K41FromLedger`, `RegistrationCore`, `RegistrationCoreCuts`, `Landauer`.

Labels: **THEOREM** (Lean, axioms `propext`, `Classical.choice`, `Quot.sound` only), **NAMED HYPOTHESIS** (a `def` or `structure` taken as an argument), **READING** (interpretation), **REFEREE OBJECTION** (what an outside referee could raise; not the author's view and not mine unless said).

## The construction

The job is the bilinear map of `n × n` matrix multiplication. It is done twice.

- **Upstream, in the whole.** Amplitudes carry sign and cancel, so the carrier is a ring. The cost is the number of terms of a decomposition over it: `r`, and `n^ω` for the best one. The whole is reversible and registers nothing.
- **In the record.** A registration is a positive count and is never undone (premises 0, 1, 6; `TickCount.mono`). The record's carrier is `ZeroSumFree`, and every decomposition over it has at least `n³` terms (`NineFourthsTime.card_triples_le_rank`), attained by the schoolbook one.

Time is not an input. The ticks per cell are defined as `recordCost / wholeCost`. Each of the whole's cells is one registration, and `ticksPerCell` is the number of histories that registration merges: the size of its collision class (`MergingRecord.meanCount_is_mean_class_size`). Time is the cost of not cancelling.

## 1. The job and its two costs

THEOREMS:

- `CancellationJob R S n ι κ`: a decomposition `whole` over a ring `R` with `card ι` terms, a decomposition `record` over a zero-sum-free semiring `S` with `card κ` terms. `wholeCost`, `recordCost`, and `ticksPerCell := recordCost / wholeCost` are definitions.
- `recordCost_ge`: `n³ ≤ recordCost`. `ticksPerCell_ge`: `n³ / wholeCost ≤ ticksPerCell`. `ticksPerCell_least`: equality for a least record (`recordCost = n³`, e.g. the schoolbook, `schoolbook_record_cost`).
- `meanCount J order : TickCount ℕ`: the mean over the whole's cells of their own counts `NineFourthsTime.cellCount`. It is an actual `RegistrationCore.TickCount`, built from the cover map, with nothing postulated.
- `meanCount_final_of_once`: once every triple is registered, and if each triple lies in exactly one cell (Strassen's decomposition has this, `strassen_cover_once`), the mean count is `n³ / wholeCost`. `meanCount_final_eq_ticksPerCell`: with a least record, it is `ticksPerCell`. `meanCount_final_ge`: without `once`, it is at least `n³ / wholeCost`.
- `cellCount_final_of_uniform`: under `UniformCover` with `T` ticks, each cell's own count ends at `T`, and `T = n³ / wholeCost`.

So each cell keeps its own count; their mean is the ratio of the two costs exactly. Individual cells equal the ratio only under `UniformCover` (the named hypothesis of `NineFourthsTime` §4).

**What the count counts** ([MERGING_RECORD.md](MERGING_RECORD.md) §3). `cellCount` counts the triples a cell covers: the histories merged into its one entry. The registrations made are the cells written, `MergingRecord.registrations`, which is `r = wholeCost` under `UniformCover`, not `n³`. `meanCount` is unchanged; read it as the mean class size.

## 2. No cancellation, no time

THEOREMS:

- `zeroSumFree_ring_iff_subsingleton`: a ring is zero-sum-free exactly when it is trivial. A carrier that cancels cannot be a record. If the record could cancel as well as the whole, its cost could equal the whole's and the ticks would be one (`ticks_one_of_equal_costs`).
- `cellCount_le_one_of_noCancel`: if the whole's own carrier cannot cancel, no cell's count passes one, the single write. `ticksPerCell_le_one_of_noCancel`: `n³ / wholeCost ≤ 1`.
- `sizeCount g : TickCount ℕ`, `n ↦ n^g` with gap `g = 3 − ω ≥ 0`; the label is the size of the job. `sizeCount_unending_iff`: unending iff `g > 0`. `sizeCount_zero`: at `g = 0` it is the constant single write.
- `ring_register_no_time`: a register that adds over a finite additive group (`m ↦ m + o`, a bijection) on a reversible whole with no fixed state: the whole changes at every step and the register's count is zero throughout. This is `RegistrationCore.change_without_time` applied to the adding register.
- `zeroSumFree_write_merges`: over a finite zero-sum-free carrier every nonzero write `m ↦ m + o` identifies two memory states. By `RegistrationCore.tick_iff_collapse`, a realised merge is exactly a tick.

**READING.** The tie to `change_without_time` is real at the level of a register: adding in a carrier that cancels is reversible and makes no time; adding in a carrier that cannot cancel merges and so makes ticks. Not proved here: that a particular history realises the merge at a given step (the `compatibleMem` condition of `tick_iff_collapse`); this is stated, not derived.

## 3. Free ω

NAMED HYPOTHESIS `MatMulExponent ω := OmegaUpper.separatedOmega ℝ = ω`: the real bilinear-rank exponent with subtraction is `ω`. The library itself proves only `2 ≤ separatedOmega ℝ ≤ 9/4`. The case `ω = 9/4` is an input here. It is proved in the private workshop repository (`separatedOmega_real`); the last public copy is [`OmegaNetworks/Closed.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2026-12-23/lean/mathlib/Unification/OmegaNetworks/Closed.lean) at the tag `before-slimming-2026-12-23` (see [EXTERNAL_RESULTS.md](EXTERNAL_RESULTS.md); the result is OpenAI's, 24 November 2026, unrefereed, and the Lean argument follows it). `matMulExponent_iff`: given `MatMulExponent (9/4)`, `MatMulExponent ω ↔ ω = 9/4`.

THEOREMS:

- `lightCone_free_omega` (`n > 1`, `d, ω > 0`): ticks `= n^{3−ω}`, cells times ticks `= n³`, and the ticks are one unit-speed crossing of the cells in `d` dimensions iff `ω < 3` and `d = ω/(3 − ω)`.
- `dim_three_iff` (`ω < 3`): `ω/(3 − ω) = 3 ↔ ω = 9/4`. `record_dim_of_matMulExponent`: given `MatMulExponent (9/4)`, at the real exponent the light cone holds iff `d = 3`.
- For the actual best whole over any field `F`, `bestTicks F n := n³ / R(n)` with `R = Whole.separatedRank F`:
  `bestTicks_le`: `bestTicks F n ≤ n^{3 − ω_F}` for every `n ≥ 1`;
  `bestTicks_ge`: for every `ε > 0` there is `C > 0` with `n^{3 − ω_F − ε}/C ≤ bestTicks F n` for every `n ≥ 1`;
  `bestTicks_real_bounds`: over `ℝ` both at exponent `3/4`, given `MatMulExponent (9/4)`.

What is new against `NineFourthsTime` and `CancellationMeet`: `w` was a free cell exponent there. Here it is the cancelling rank exponent of the actual best decomposition, and the ticks exponent `3 − ω` is a two-sided bound on `n³ / R(n)`, not a definition.

## 4. The independent count

THEOREMS:

- `ledger_ticks_iff` (`Re > 1`): the cascade ledger's crossing ticks `(L/u_η)/τ_η`, derived in `K41FromLedger` from shell balance and quadratic coupling with no spatial dimension, equal `Re^{3 − ω}` iff `ω = 9/4`.
- `ledger_ticks_eq_rank_exponent`: they equal `Re^{3 − separatedOmega ℝ}`, given `MatMulExponent (9/4)`.
- `ledger_ticks_eq_noncancel_of_matMulExponent`: given `MatMulExponent (9/4)`, at the real exponent `ω` they equal `ticks Re 3 ω`.

**This is the checkable content.** Kolmogorov's `3/4` equals three minus the matrix-multiplication exponent. Both sides are computed independently: the left from a cascade ledger with no space, the right from bilinear rank with no fluid. Once the two are equal, `d = 3` follows from either (§3).

## 5. The 27/16 route

`MeshBridge` (countermodel (c)) and `NineFourthsTime` §3 pack `n^{9/4}` as work into a `3 + 1` light cone: `V = n^{27/16}`, `T = n^{9/16}`, `VT = n^{9/4}`.

THEOREM `fast_packing_undercounts`: for `n > 1`, any such saturating layout has `VT < n³`, and fewer events than any record of the job over a zero-sum-free carrier holds.

**What it means under this construction.** The `n^{9/4}` terms are the whole's cost, paid upstream, where nothing registers (`change_without_time`). The 27/16 route treats them as registrations spread over ticks, so it puts time on the side that has none, and it drops the `n^{3/4}` gap on the record side, which is where time comes from. That counts time twice: once by dividing the whole's terms into ticks, and once more by asking those ticks to cross the cells. The resulting layout is a correct statement about a different object: a clocked computer whose registers can hold signed values, running the cancelling algorithm on a three-dimensional mesh. It is not the record of the whole: that record cannot cancel and holds at least `n³` events.

**Conflict, not hidden.** `NINE_FOURTHS.md` §3 reads `n^{9/16} = n^{9/4}/n^{27/16}` as "the price, in degrees of freedom, of registering instead of cancelling". Under this construction the comparison is between the record and a clocked signed-register machine, not between the record and the whole. The partly cancelling family of §3 (`partial_family`) uses the same packing of `n^{ω'}` as work. The construction here gives the other branch of the open choice recorded there: cells `n^{ω'}`, ticks `n^{3−ω'}`, record dimension `ω'/(3 − ω')`. The prediction reverses, as that section already notes. Which branch the proposed DNS test should use is the author's decision; this module supports the second.

## 6. The quarter

THEOREMS:

- `excess F n := R(n)/n²`: the whole's rank over the flattening (cut) rank `n²`.
- `bestTicks_mul_excess`: `bestTicks F n · excess F n = n` exactly, for `n ≥ 1`.
- `bestTicks_le_n`: `bestTicks F n ≤ n`, from `R(n) ≥ n²` (`sq_le_triRank_matMulTensor`).
- `one_le_bestTicks`: `1 ≤ bestTicks F n`, from `R(n) ≤ n³`.
- `ticks_one_index_minus_excess`: `n^{3−ω} = n · n²/n^ω = n^{1 − (ω − 2)}`; at `ω = 9/4`, `3/4 = 1 − 1/4`.

**Mechanism found, and where it stops.** The bound `ticks ≤ n` has a mechanism: the whole cannot cancel below the cut rank `n²`, so a cell never needs more than one full index of registrations. The bound `ticks ≥ 1` is the schoolbook: no cancellation, one write per cell. Between them the identity `ticks · excess = n` is exact: whatever the whole gains over the cut, the cells give back as fewer than one full index of ticks. The value `1/4` itself is `ω − 2` and is not derived here; no mechanism beyond the rank theorem was found for it.

## 7. Thermodynamics

Owner, 18 December 2026: a system that is thermodynamically a clocked computer pays for running a clock at that scale, and the universe would not pay that cost if it did not have to.

Definitions. `ClockedLayout n V T`: each triple written in one slot (cell, tick) of `V` cells and `T` global ticks, one registration per slot. A clock is shared only to the extent that each cell registers it (premise 6), so a global clock over `V` cells and `T` ticks is `V · T` registrations. `ClockedEvents n V T := Triple n ⊕ (Fin V × Fin T)`: the writes and the clock. Every registration goes through `Landauer.MemoryRegistrarModel`, a write-and-reset cycle whose only physical input is the Second Law.

THEOREMS:

- `ClockedLayout.work_le`: `n³ ≤ V · T`.
- (a) `clocked_heat_ge`: a clocked computer that writes every triple in its own slot (`ClockedLayout`) dissipates at least `(n³ + VT) k_B T ln 2 ≥ 2 n³ k_B T ln 2`.
- (a′) `record_heat_ge`: any record of the job over a zero-sum-free carrier dissipates at least `n³ k_B T ln 2`.
- (b) `whole_registers_nothing`: on a reversible whole that changes at every step, a cut with injective update makes no registration, so its Landauer floor (registrations times `k_B T ln 2`) is zero at every label.
- (c) `saving_is_the_clock`: with each triple in one cell, the cells' own final counts sum to exactly `n³`; the clocked computer makes these and at least `n³` more.
- `heatPerCell_eq`: the record's floor divided among the whole's cells is `ticksPerCell · k_B T ln 2`. The heat floor per cell is its ticks times the bit cost.

**Which count the record makes: corrected** ([MERGING_RECORD.md](MERGING_RECORD.md)). The account first given here read each covered triple as a separate write, so that the record made `n³` registrations and the saving was only the clock above it. That is the record which merges nothing. A registration is a collapse: it merges its collision class into one entry, and what it does not separate stays in the whole. `MergingRecord.full_registration_iff` proves that `n³` registrations happen exactly when every class is a single history, and that then the readout gets no tick from the whole; `separated_record_needs_clock` proves such a record's `n³` writes are put in order by a count that is not its own. The cancelling record makes `r = n^ω` registrations, each merging `n^{3−ω}` histories (`meanCount_is_mean_class_size`).

The theorems above stay true as statements about the fully separated, clocked record. (c) `saving_is_the_clock` says the class sizes sum to `n³`; that sum counts histories, not writes.

**Heat, corrected.** The cancelling record writes `n^ω` entries (per-write floor `n^ω k_B T ln 2`) and merges `n^{3−ω}` histories in each (per-merge floor `n^ω (3 − ω) ln n · k_B T`). Against the separated record's `n³ k_B T ln 2`, writes plus merges are `o(n³)` (`MergingRecord.recordFloor_ratio_tendsto_zero`). The saving is the factor `n^{3−ω}` in writes, up to the logarithm, and the clock on top of that.

## Referee objections

Each is labelled as a referee's, not the author's.

1. REFEREE OBJECTION. `n = Re` identifies the matrix job with the cascade. The Lean content is that two independently derived numbers agree (`ledger_ticks_iff`), not that turbulence is the matrix job.
2. REFEREE OBJECTION. The ledger's ticks count Kolmogorov lengths across `L` at speed `u_η` (`L/η = Re^{3/4}`). A referee will note that the number of Kolmogorov times in one large-eddy turnover is `T_L/τ_η = Re^{1/2}`, and ask why the crossing at `u_η` is the right count of registrations.
3. REFEREE OBJECTION. `ω` is an asymptotic exponent: the best rank is `n^{ω + o(1)}`, not `n^ω`. The module handles this with the two-sided bounds `bestTicks_le`, `bestTicks_ge`; per-cell equality to `n^{3/4}` needs `UniformCover`, which is not established for any rank-optimal family.
4. REFEREE OBJECTION. `ω = 9/4` rests on an unrefereed preprint. The Lean statement `separatedOmega_real` (workshop repository) is checked with the standard axioms; what remains for a referee is that `Whole.separatedRank` is the standard bilinear rank (`triRank_matMulTensor_eq_separatedRank` ties it to the tensor rank).
5. REFEREE OBJECTION. The clock model charges `V · T` registrations. A clock that each cell registers only when it writes would cost no more than the writes, and the factor two would disappear. The model follows premise 6 (a clock is shared only through registration); a cheaper sharing scheme would have to say what registers it.
6. REFEREE OBJECTION. Requiring the ticks to be one unit-speed crossing of the cells (`T = V^{1/d}`) is what defines `d`. It is the light-cone condition of `MeshBridge.SaturatesPacking`, not derived here.

## For the BioSystems revision

Matrix multiplication can be done with fewer than `n³` multiplications because its terms can cancel: the best exponent is `ω = 9/4`. A record cannot cancel. Each registration is a positive count that is never undone, and writing the same job into a record takes `n³` entries. Read the whole's `n^{9/4}` multiplications as the cells of the record. Each cell is one registration, and it merges `n³/n^{9/4} = n^{3/4}` histories into its entry, because what the whole cancels in one multiplication the record cannot keep apart. That merging is the cell's time: time is the cost of not cancelling. Two consequences can be checked. First, Kolmogorov's cascade gives `Re^{3/4}` ticks from an energy ledger that uses no spatial dimension, and `3/4 = 3 − 9/4` is three minus the matrix exponent. Second, asking that a cell's ticks span one crossing of the cells at unit speed fixes the record's dimension at `ω/(3 − ω) = 3`, so the three dimensions of space come out rather than going in. Thermodynamically, the record pays for `n^{9/4}` registrations, each merging `n^{3/4}` histories, and nothing for a clock. A record that kept all `n³` histories apart would merge nothing, get no tick from the whole, and need a clock to order its `n³` writes; its Landauer floor is polynomially larger. The multiplication happens upstream of four-dimensional spacetime, in the whole, which registers nothing.

## Next steps

1. A version of `UniformCover` with unequal fibres, tested on Strassen powers, to move per-cell equality from the mean to each cell.
2. Done for readouts in `MergingRecord` (`readout_tick_of_merge`, `readout_elapsed_eq`): a cut on which the merge is realised, so `tick_iff_collapse` gives the tick directly. Still open for the adding register of §2.
3. The author's decision on the branch of the partly cancelling family (§5) before the DNS test of `NINE_FOURTHS.md` §3 is run.
4. Referee objection 2: a ledger derivation of which Kolmogorov count is the count of registrations.
