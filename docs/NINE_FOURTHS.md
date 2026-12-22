# The two nine-fourths

The project is named for two exponents. Turbulence's record has `Re^{9/4}` cells. Matrix multiplication over a field has exponent `ω = 9/4`. This page records an audit of how the library joins them and what `Unification/NineFourthsTime.lean` adds. Premises are in [ONTOLOGY.md](ONTOLOGY.md): turbulence is the measurement of a high-dimensional whole; the whole cancels (a field); the record cannot cancel (`ZeroSumFree`); three dimensions are an output of the record.

Statuses are kept apart throughout: **THEOREM** (Lean, standard axioms only), **named hypothesis** (a `structure`), **READING** (interpretation), **proposed test** (not proved, checkable).

## 0. Three directions from registration: what is derived and what is being built

Spacetime is emergent here (premises 1, 3, 25). Nothing below places the record in space or on a clock.

**Derived.** The record cannot cancel, so it pays `n³` (`card_triples_le_rank`); the whole pays `n^{9/4}`. Each of the whole's registrations merges `T = n³/n^{9/4} = n^{3/4}` histories when the classes are equal (`UniformCover`, `MergingRecord.classSize_at_optimum`), and the record costs less than any clocked layout of the job (`HorizonClock.job_merging_lt_separated`). These are counts. The exponent ratio is `(9/4)/(3/4) = 3` (`lightCone_iff_dim`).

**Being built.** That `3` is a number of directions has to come from the registrations themselves: from which histories each registration merges and which registrations register one another (premise 6), synchronising into shared time (premise 25). The light-cone form of `MeshBridge.SaturatesPacking` states the target, `T = V^{1/3}`; it is not used as the derivation. Next steps, items 2 and 5.

**The cover map belongs to a decomposition.** For invertible `P, Q, R`, `(P A Q⁻¹)(Q B R⁻¹) = P (A B) R⁻¹` moves one decomposition to another with the same number of terms. `checks/verify_cover_basis.py` moves Strassen's (36 of 84 coefficients nonzero, one doubled fibre) to an exact one with all 84 nonzero; over `ℂ` every rank-7 decomposition of the `2 × 2` tensor is Strassen's moved this way (de Groote 1978, part II). So which histories merge is a property of the decomposition the whole uses, and the construction has to say which.

**Isotropy from synchronisation** (`Unification/IsotropyFromSync.lean`). Along each direction the registrations are told apart only by phase: the phases are the orbit of one tick, of order `L` (the extent). A registration has only its own count `T` to average over. Its readout separates every other phase iff `L ∣ T` (`separates_iff`; least such `T` is `L`); its `T` ticks pass through distinct phases iff `T ≤ L` (`noWinding_iff`; transversality). Both iff `T = L` (`count_eq_extent`). So in a record where every registration separates and does not wind, every count equals every direction's extent (`one_step`): one shared step with no clock (`shared_step`, `shared_clock`), equal extents (`extents_equal`). With `PhaseDistinct` (registrations one to one with phase combinations), `V = T^d` (`isotropy`), `T^{d+1} = W` (`cover`), `w = md/(d+1)` (`exponent`), and at `m = d = 3`, `w = 9/4` (`nine_fourths`). Hypotheses met (`witness`).

**`PhaseDistinct` from ticks** (`Unification/PhaseFromTicks.lean`). Injective half: a registration is a combination the readout writes (`MergingRecord.written`; identifying histories is a tick, `readout_tick_of_merge`), so registrations with equal phase in every direction are one, by construction. Surjective half: `PhaseDistinct` holds iff `TickClosed`, every registration's neighbour one tick along every direction is a registration (`phaseDistinct_iff_tickClosed`): `d` local conditions per registration, no count of the whole record. The content is independence of the directions: closure under ticks that generate the phase group gives every combination (`eq_univ_of_closure`, `axis_closure`); two locked directions leave the diagonal, closed and not every combination (`locked`; a lock is a frequency relation, `ClockCost.fewer_locks_more_dimension`). With own counts the classes (`classSize`), synchronised and tick-closed: `V = T^d`, `T^{d+1}` histories, no `PhaseDistinct` hypothesis (`isotropy_of_ticks`). Witness on the job's own `n³` triples at every `s`, `n = s⁴`: each index modulo `s³` is tick-closed, its classes are all `s³` because the readout is additive (no `UniformCover` hypothesis), synchronised, `V = s⁹ = T³` (`witness`). COMPARISON: that readout is a cover of the triples, not a rank-`s⁹` bilinear decomposition; one with this cover at any `n` would give `ω ≤ 9/4`, not known. Remaining registration condition: `TickClosed`, with unlocked ticks.

**`TickClosed` from mutual registration; unlocked ticks from the primes** (`Unification/MutualTicks.lean`). Premise 6 applied to separation: `Registers S T r c` (`c` is written and `r`'s own count passes through it along a direction), `Mutual` (each registers the other). With count = extent, registration along a direction is never one-way among written phases (`registers_back`, `mutual_iff_written`). NAMED registration condition `SeparationsShared`: every phase a registration separates by its own count is one it registers and is registered by (READING: synchronisation makes separations shared time, premise 6 shares time only by mutual registration, premise 0 makes a registration exist only as written). THEOREM `separationsShared_iff`: with count = extent it is equivalent to `TickClosed`; `isotropy_of_shared`: synchronised + shared separations give `V = T^d` and `T^{d+1}` histories. Unlocked ticks (premises 4, 25): direction `X` carried by prime `p X`, its record phase the `L`-th-of-a-turn window (`arc`) of that oscillator's phase. For distinct primes the whole's history after any label is dense in the directions' joint phases (`dense_reading`, from `TimeInfiniteD.dense_primeFlow_tail`, resting on `NestedTorus.primeLog_independent`), so it visits every combination and passes from each to its neighbour one tick along one direction alone (`visits_after`, `passes`, `axis_passes`); the phase along `Y` is never a function of the phase along `X` (`not_locked`), while two directions on one prime sit in the same window at every label (`same_prime_locked`, the diagonal of `locked`); the steps the history makes generate the phase group (`realised_closure`, through `axis_closure`). The labels are an order (`Folds`), not a clock. Remaining: `SeparationsShared`, equivalently that the record writes what its registrations separate; part 2 does not supply it (a visit is a registration only if written).

`NineFourthsOrder`, on earlier versions of this branch, is removed: its step index was a global clock given as data.

## 1. Audit: where three dimensions enter

The question was whether `CancellationMeet.coincidence_iff_dim` (output `d = w/(m − w)`) takes `m = 3` free of spatial assumptions, or smuggles a three-dimensional mesh in through `MeshBridge`. Read from the proofs.

**`coincidence_iff_dim` itself.** Pure algebra on `recordVolumeExp m d := m d/(d + 1)`. The only structure assumed of the record is that it is a `d`-dimensional unit-speed light cone (`V T = W`, `T = V^{1/d}`, in `MeshBridge.SaturatesPacking`), with `d` a free positive real. No `3` is assumed. Not circular.

**Where `m = 3` came from, before this branch.** In `CancellationMeet`, `m = 3` is the field `hm_eq : m = 3` of the hypothesis structure `MonotoneMatMulWorkHypothesis`, with no proof behind it. Its docstring cites "`MeshBridge` §1" as the formalisation. That section's `n³` (`generalMatMul_linear_speedup_lower_bound_3D`, `generalMatMul_universal_lower_bound_3D`) is proved only for `AlgebraicMesh3D`, a program on `Coord3D L = Fin L × Fin L × Fin L` with six neighbour directions. The counting step inside it (an injection from triples `(i, k, j)` to multiplication events) uses no geometry, but the theorem is stated only for that mesh. So the logic was not circular: the hypothesis field does not depend on the mesh. But the only Lean evidence for `m = 3` lay inside a three-dimensional mesh.

**Fixed here.** `NineFourthsTime.card_triples_le_rank` (THEOREM): every bilinear decomposition of the `n × n` matrix-multiplication tensor over a nontrivial `ZeroSumFree` semiring without zero divisors has at least `n³` terms. The proof works by counting the three indices: one term covers at most one triple (`cover_unique`). No coordinate, distance or mesh appears. This is the same rank model in which `ω` is defined, so `m` and `w` are now exponents of one kind of object: rank over a carrier that cannot cancel, and rank over one that can. `int_rank_seven` and `strassen` show that the hypothesis is needed: over `ℤ`, `2 × 2` takes 7 terms.

**Theorem by theorem.**

| Theorem | Assumes a `d`-dimensional mesh? |
| --- | --- |
| `MeshBridge.generalMatMul_*_3D`, `classical_matmul_3D_mesh_lower_bounds` | Yes: `Coord3D`, `d = 3` fixed. Stout's model. |
| `MeshBridge.packing_*`, `SaturatesPacking`, `packing_omega_work` | A `d`-dimensional light cone, `d` free. No mesh. |
| `MeshBridge.kolmogorovCells`, `turbulence_is_optimal_3space_cubic_layout`, `kolmogorov_cells_eq` | Yes: cells defined as `(L/η)^3`, packing at `d = 3`. |
| `MeshBridge.kolmogorov_crossingTicks_eq_ratio`, crossing ticks `= Re^{3/4}` | No. `L/η` from shell balance and quadratic coupling (`K41FromLedger`), no dimension. |
| `MeshBridge.cellExp_eq_cubic_packing_exp_iff` | Cells `(L/η)^d` with `d` free; `d = 3` is the output. |
| `MeshBridge.intermittent_*` | An active set of dimension `D`, free. |
| `CancellationMeet.coincidence_iff_dim`, `coincidence_unique_dim`, `tripod_*` | No. `d` free, output. |
| `CancellationMeet.whole_record_coincide_at_nine_fourths`, `record_cubic_d3_spatial_vs_spacetime` | `d = 3` is input; they check consistency, not derive. |
| `ResetFromCollisions.finite_variance_pins_nine_fourths` | A lattice `ℤ^d` and an orbit potential in `d` dimensions, `d` free; `d = 3` is the output (Pólya `d > 2`, Ehrenfest `d < 4`). |
| `K41FromLedger` (`3/4`, `1/3`, `2/3`) | No. Dyadic shells, ledger balance, quadratic coupling. |
| `NineFourthsTime` §1, §2, §4 | No. |

**Circularity.** None found. Three independent routes to `d = 3` now exist: (a) `w/(m − w)` with `w = ω` (algebraic, no space); (b) the cascade ticks `Re^{3/4}` from the ledger, with cells as work per tick (`cascade_cells_and_dim`, new); (c) Pólya plus Ehrenfest (`ResetFromCollisions`), which starts from a spatial lattice of free dimension. Routes (a) and (b) agree because the ledger's `3/4` equals `m − ω = 3 − 9/4` (`cascade_ticks_eq_noncancel`). One route needs a check. If `Re^{9/4}` were taken from `(L/η)^3` and then used to find `d`, the argument would be circular. The library does not do this: `cellExp_eq_cubic_packing_exp_iff` keeps `d` free in `(L/η)^d`.

## 2. Ticks from not cancelling (`NineFourthsTime` §2)

THEOREMS, real exponents, `n > 0`:

- `ticks_eq`: with cells `V = n^w` and work `W = n^m`, the ticks `T = W/V = n^{m − w}`; `cells_mul_ticks`: `V T = W`.
- `ticks_nine_fourths`: at `m = 3`, `w = 9/4`, `T = n^{3/4}`.
- `lightCone_iff_dim` (`n > 1`, `d, w > 0`): `T = V^{1/d}` iff `w < m` and `d = w/(m − w)`. `saturates_iff_dim` says the same in `MeshBridge`'s terms.
- `lightCone_nine_fourths_iff`: at `(3, 9/4)` the light cone holds iff `d = 3`.
- `cascade_ticks_eq_noncancel`: the ledger's crossing ticks equal `ticks Re 3 (9/4)`.
- `cascade_cells_and_dim` (`Re > 1`): cells defined as `Re³/T` equal `Re^{9/4}`, agree with `(L/η)^3`, and satisfy the light cone iff `d = 3`.

**READING.** The whole's work fills space: its `n^{9/4}` multiplications are the record's cells. The record cannot cancel, so what each cell does in one cancelling multiplication the record registers as `n^{3/4}` separate events. Time is the cost of not cancelling. Asking that this time be one unit-speed crossing of the cells fixes the record's dimension at `w/(m − w) = 3`.

**Tie to `RegistrationCore.TickCount`.** For a decomposition `D`, a term `t` and an order of registration, `cellCount D order t : TickCount ℕ` counts the triples `t` covers that are registered before label `k`. One count per cell; nothing defines a count common to all cells. THEOREMS: `cellCount_ends` (each count ends); `cellCount_final` (it ends at the number of triples the cell covers); `sum_cellCount_final_ge` (the final counts sum to at least `n³`); `exists_cell_ticks_ge` (some cell's final count is at least `n³/r`); `covSet_card_le_one` (without cancellation, no cell counts past one). This is an honest tie: the ticks of a cell are its own registrations, and `T = W/V` is their mean. It does not show that the counts are equal across cells. That is the hypothesis in §4.

## 3. Registration cost in degrees of freedom (`NineFourthsTime` §3)

THEOREMS:

- `registration_cost_ratio`: `n^{9/4} / n^{27/16} = n^{9/16}`. `registration_cost_exponents`: in general the gap at `d = 3` is `3(m − w)/4`.
- `cascade_registration_cost`: for a cascade ledger, `kolmogorovCells = Re^{9/4}` and `kolmogorovCells / Re^{27/16} = Re^{9/16}`.
- `partial_family` (`9/4 < ω' < 3`): cells exponent `3ω'/4`, ticks exponent `ω'/4 = (3ω'/4)/3`, so `T = V^{1/3}`; the cells exponent lies strictly between `27/16` and `9/4`. `partial_family_strictMono`.
- `partial_vs_intermittent_ticks`: compare with `MeshBridge` §4's intermittent family (work `Re³` on an active set of dimension `D`, cells `3D/(D+1)`, ticks `3/(D+1)`). At equal cells exponent the two families' ticks agree iff `ω' = 3`. Cells plus ticks is `3` for the intermittent family and `ω'` for the partly cancelling one.

**READING.** `n^{9/16}` (`Re^{9/16}`) is the price, in degrees of freedom, of registering instead of cancelling. A record that could pack the whole's cancelling algorithm would need only `n^{27/16}` cells.

**Reread under [TIME_FROM_CANCELLATION.md](TIME_FROM_CANCELLATION.md) §5.** The `27/16` route packs the whole's `n^{9/4}` terms as work over ticks. The whole registers nothing, so this puts time on the side that has none and drops the `n^{3/4}` gap on the record side, where time comes from: it counts time twice. `TimeFromCancellation.fast_packing_undercounts` (THEOREM): such a layout registers `n^{9/4} < n³` events, fewer than any record of the job holds. The `27/16` layout is a correct statement about a clocked machine with signed registers running the cancelling algorithm on a mesh, not about the record of the whole. So `n^{9/16}` compares the record with that machine, not with the whole. The partly cancelling family below uses the same packing; the construction in `TimeFromCancellation` gives the other branch of the open choice (cells `n^{ω'}`, ticks `n^{3−ω'}`, dimension `ω'/(3 − ω')`).

**Proposed test (not proved).** A cascade that keeps part of its phase coherence (cancels a fraction of its work) has a degrees-of-freedom exponent strictly between `27/16` and `9/4`, with crossing ticks `N^{1/3}`. An intermittent cascade with the same `N` has ticks `Re³/N`. So measure both the resolved degrees of freedom `N` and the crossing ticks `T` at several `Re`. `N T = Re³` with `T = N^{1/D}` means intermittency. `T = N^{1/3}` with `N T = Re^{ω'}`, `ω' < 3`, means partial cancellation. The two can be told apart at any `N` below `Re^{9/4}`. Open choice, owner's: this family keeps the record's dimension at the `3` fixed by the fully registering case. If instead the record's dimension followed `ω'` as `w/(m − w)`, the cells would be `n^{ω'}`, which lies above `9/4`, and the prediction reverses.

## 4. The map (`NineFourthsTime` §1, §4)

The map from the whole's multiplications to record cells is the cover relation. Term `t` covers triple `(i, k, j)` when its product at `((i,k), (k,j), (i,j))` is nonzero.

THEOREMS:

- `exists_cover`: over any nontrivial semiring, cancelling or not, every triple is covered.
- `cover_unique`, `coverMap_injective`: without cancellation, each term covers at most one triple.
- `schoolbook_covers_iff`, `schoolbook_cover_bijective`: the schoolbook decomposition (`r = n³`) is a bijection, triple to term.
- `schoolbook_layers`: for `n = s⁴`, the `s¹²` terms lay out as `T = s³ = n^{3/4}` layers of `V = s⁹ = n^{9/4}` cells, one triple per slot.
- `strassen_cover_once`, `strassen_first_term_two`: Strassen's seven terms cover each of the eight triples exactly once. The term `(A₁₁ + A₂₂)(B₁₁ + B₂₂)` covers two, `(1,1,1)` and `(2,2,2)` (one-based; `(0,0,0)` and `(1,1,1)` in Lean), and every other term covers one. The multiplication saved by cancellation is a cell holding two triples: one cell, two ticks.

**Named hypothesis `UniformCover D T`.** Each triple is covered by exactly one term, and each term covers exactly `T`. From it: `T · r = n³` (`UniformCover.ticks_mul_rank`); at `n = s⁴`, `r = s⁹`, `T = s³` (`UniformCover.ticks_nine_fourths`). Without cancellation it forces `T ≤ 1` (`UniformCover.le_one_of_zeroSumFree`). So a cell with more than one tick exists only where the whole cancels. Strassen satisfies the first field and not the second (`strassen_not_uniform`).

**How far this gets.** "V equals rank" is now a statement about a map: the cover map sends the `n³` triples onto the `r` terms, and the mean fibre is `n³/r`. It is a bijection in the schoolbook case and a surjection with one doubled fibre for Strassen. Still open: (i) a family of field decompositions of rank `n^{9/4 + o(1)}` whose covers are uniform, or a version of `UniformCover` that allows unequal fibres; (ii) locality, meaning that each fibre can be registered along one light-cone crossing. The layout in `schoolbook_layers` is cardinal only: it says nothing about which cells neighbour which.

## 5. The subset ceiling (`NineFourthsTime` §5)

`SharedEvent.subsetCeiling N = (N − 1)²/N`: the largest energy a proper subgroup of `N` unit inputs can put in the normalised sum mode.

THEOREMS:

- `subsetCeiling_succ_eq`: `subsetCeiling (k + 1) = k²/(k + 1) = recordVolumeExp k k`, the record exponent of `k`-index work in `k` dimensions.
- `subsetCeiling_succ_eq_kClique`: for `k ≥ 2` it is `OmegaBridge.kCliqueRatio k`.
- `subsetCeiling_two_four`: the values `1/2` and `9/4`.
- `subsetCeiling_succ_eq_cubic_iff`: it equals the matrix-multiplication record exponent `3k/(k + 1)` iff `k = 3`. `subsetCeiling_succ_eq_tripod_iff`: it equals the tripod exponent `2k²/(k² − 1)` iff `k = 3`.

So `subsetCeiling 4 = 9/4` is an exact identity of formulas with the clique ratio and with `k`-index work in `k` dimensions. It meets the matrix-multiplication `9/4` only at `k = 3`, the same coincidence as `CancellationMeet.tripod_kWork_coincidence_iff_three`. No mechanism was found that ties a threshold energy to a packing exponent. For the `1/2` at `N = 2`: no link to the critical line was found. It is `recordVolumeExp 1 1`, the even split of one-index work between cells and ticks.

## 6. Time from cancellation (`TimeFromCancellation`)

Full account: [TIME_FROM_CANCELLATION.md](TIME_FROM_CANCELLATION.md). Summary of status:

- **THEOREM.** `CancellationJob` with `ticksPerCell := recordCost / wholeCost`; the mean of the cells' own counts (`meanCount`, a `TickCount`) ends at `n³ / wholeCost`, which is `ticksPerCell` for a least record (`meanCount_final_eq_ticksPerCell`). No cancellation gives at most one write per cell (`cellCount_le_one_of_noCancel`); a ring cannot be a record (`zeroSumFree_ring_iff_subsingleton`); an adding register over a finite ring makes no time (`ring_register_no_time`, via `change_without_time`). For the best whole over any field, `n^{3−ω−ε}/C ≤ n³/R(n) ≤ n^{3−ω}` (`bestTicks_le`, `bestTicks_ge`). The ledger's crossing ticks equal `Re^{3−ω}` iff `ω = 9/4` (`ledger_ticks_iff`). `ticks · (R(n)/n²) = n` with `1 ≤ ticks ≤ n` (`bestTicks_mul_excess`, `bestTicks_le_n`, `one_le_bestTicks`). A clocked computer of the record dissipates at least `2 n³ k_B T ln 2`; the record at least `n³ k_B T ln 2`; the reversible whole's own floor is zero (`clocked_heat_ge`, `record_heat_ge`, `whole_registers_nothing`).
- **NAMED HYPOTHESIS.** `MatMulExponent ω := separatedOmega ℝ = ω`, discharged at `9/4` by `OmegaNetworks.separatedOmega_real` (`matMulExponent_nine_fourths`).
- **READING.** Time is the cost of not cancelling: the record cannot cancel, so each of its `n^ω` registrations merges `n^{3−ω}` histories into one entry ([MERGING_RECORD.md](MERGING_RECORD.md)). A record that wrote all `n³` triples separately would merge nothing, get no tick from the whole, and need a clock; that is the classical limit. Kolmogorov's `3/4` is three minus the matrix exponent; that equality is the checkable content.

## Proposed README wording (not applied)

For "Where the nine-fourths stands", after the Stout sentence:

> The `n³` of no-cancellation work is the count of the three indices of a bilinear map: in any decomposition over a carrier that cannot cancel, each term holds one index triple (`NineFourthsTime.card_triples_le_rank`), with no mesh. With the whole's `n^{9/4}` cancelling multiplications as cells, the record's ticks are `n^{3 − 9/4} = n^{3/4}`, the cost of not cancelling. Requiring them to be one light-cone crossing of the cells gives the record three dimensions (`lightCone_nine_fourths_iff`). The cascade ledger's `Re^{3/4}`, derived without space, is these ticks (`cascade_cells_and_dim`). Whether a field decomposition of rank `n^{9/4}` covers the triples uniformly, `n^{3/4}` per term, is the named hypothesis `UniformCover`.

## Next steps

1. Weaken `UniformCover` to unequal fibres. A bound on the spread would exclude the one explicit fast family: `⊗ℓ` Strassen (`7^ℓ` terms for `n = 2^ℓ`, an upper bound on the rank) covers each triple once, with fibres `2^j`, mean `(8/7)^ℓ` and largest `2^ℓ = n`, so its spread `(7/4)^ℓ` grows like `n^{0.81}` (`checks/verify_cover_basis.py`). Fibres belong to a decomposition (§0), so a weakened `UniformCover` must say which decomposition, or be replaced by a quantity the tensor's symmetries keep.
2. Directions from merging: from which histories each registration merges, with no positions given, build the relation among registrations whose growth gives `T = V^{1/3}` (§0).
3. The proposed test in §3 against DNS data: resolved degrees of freedom and crossing ticks at several `Re`.
4. Point `MonotoneMatMulWorkHypothesis`'s docstring at `card_triples_le_rank` and discharge its field from it (an edit to `CancellationMeet`, left to its owner).
5. (Partly done: `IsotropyFromSync` derives the shared step and `T = L` from separation by own count and no winding; `PhaseFromTicks` reduces `PhaseDistinct` to `TickClosed`. `MutualTicks`: `TickClosed` is equivalent to `SeparationsShared`, premise 6 applied to what a registration separates, and distinct primes give unlocked ticks with no further hypothesis. Open: derive `SeparationsShared` (that the record writes what its registrations separate) from the registrations' own dynamics, or find the decomposition of the whole whose terms carry an additive readout.) Derive a shared step from the cells' own counts (premise 6) synchronising (premise 25) for less than the `V · T` registrations of a global clock that every cell registers at every tick (`TimeFromCancellation.ClockedEvents`, premise 13), or show that the merging record needs none.
