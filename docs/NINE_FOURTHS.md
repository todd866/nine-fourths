# The two nine-fourths

The project is named for two exponents. Turbulence's record has `Re^{9/4}` cells. Matrix multiplication over a field has exponent `ω = 9/4`. This page records an audit of how the library joins them and what `Unification/NineFourthsTime.lean` adds. Premises are in [ONTOLOGY.md](ONTOLOGY.md): turbulence is the measurement of a high-dimensional whole; the whole cancels (a field); the record cannot cancel (`ZeroSumFree`); three dimensions are an output of the record.

Statuses are kept apart throughout: **THEOREM** (Lean, standard axioms only), **named hypothesis** (a `structure`), **READING** (interpretation), **proposed test** (not proved, checkable).

## 0. The claim with no space in it

The packing argument below is downstream. It speaks of cells with side lengths, of crossing at
unit speed, and — where the ticks are read as the busiest cell's — of the moment a record is
complete, which asks for a clock shared by cells that premise 6 denies. Upstream there is
nothing to pack: space is exchange that leaves no record (premise 18), and spacetime is where
synchronisation bottoms out (premise 25).

[`NineFourthsNoSpace`](../lean/mathlib/Unification/NineFourthsNoSpace.lean) keeps the content
and drops the geometry. Two counts, each of distinct things, neither comparing one cell with
another: the whole's multiplications `V`, and the registrations each one costs the record,
`T = n³ / V`, free by counting.

**THEOREM `cells_eq_ticks_cubed_iff`.** For `n > 1` and `V > 0`, `V = T³` holds exactly when
`V = n^{9/4}` — and `n^{9/4}` is the only solution. As exponents (`exponent_cube_iff`):
`ω = 3(3 − ω)` exactly when `ω = 9/4`.

> **The nine fourths is this: the number of multiplications the whole makes is the cube of the
> registrations each one costs the record.**

No mesh, no side length, no crossing, no simultaneity. The three is not a count of spatial
directions; it is the number of index pairs of a bilinear relation — `(i,k)`, `(k,j)`, `(i,j)` —
which is exactly what `card_triples_le_rank` counts to get `n³`, in a proof where no coordinate,
distance or mesh appears (`cube_is_arity_not_dimension`). `agrees_with_lightCone` checks that the
mesh-free condition and the light cone at `d = 3` pick out the same exponent, so nothing is lost.

**The size variable drops out, and the dimension is an output.** Write `R` for what the record
pays and `V` for what the whole pays, so each of the whole's multiplications costs the record
`R / V` registrations. Then `V = (R/V)³` holds exactly when

  **`V = R^{3/4}`:  what the whole pays is the three-quarter power of what its record pays**

(`wholeCost_eq_threeQuarters`). No size, no dimension, no mesh. For a record of `d` dimensions
the whole pays `R^{d/(d+1)}`, and `3/4` picks out `d = 3` and only `3`
(`dimension_from_cost_exponent`). So three dimensions are a consequence of the ratio of the two
costs rather than an input to it, which is the order premise 3 asks for: spacetime is
downstream. `chain_from_costs` runs it in that order — the record pays `n³`, one registration
per index pair triple of the bilinear relation with no mesh; the whole pays the three-quarter
power, `n^{9/4}`; each multiplication then costs `n^{3/4}` registrations, the cascade cutoff
exponent; and the record has three dimensions.

**And the cover map is not basis-free, while the two counts are.**
[`checks/verify_cover_basis.py`](../checks/verify_cover_basis.py) finds exact rank-7
decompositions of the `2 × 2` tensor locally, by alternating least squares, and verifies each by
reconstructing the tensor. Every generic optimum is **fully dense**: 84 of 84 possible nonzeros,
so every term covers all `n³` triples, every fibre is `n³`, and the max reading would give
`a = 3` and `d = ω/3 = 0.936`. Strassen has 36 of 84 and fibres `2, 1, 1, 1, 1, 1, 1`, and
thresholding a generic solution to sparsify it destroys it (1% of scale already costs `5 × 10⁻³`
of relative error). So the fibres, and with them the identification of the whole's
multiplications with the record's cells, are a property of a *chosen sparse representative* and
not of the rank. The two counts the mesh-free statement uses — `n³` from
`card_triples_le_rank`, and the rank itself — do not depend on any such choice. That is the
argument for `V = R^{3/4}` over the packing: not that it is tidier, but that the packing is
written in a basis and the claim is not.

**This retires a hypothesis.** `UniformCover` was introduced because `T` is a mean while the
cells' counts need not be equal. `V = T³` compares two aggregates and never one cell with
another, so it does not need it. By §4 below, the only reading of the ticks that needs
uniformity is the one that also needs a clock shared across cells. The geometric route carried a
hypothesis the mesh-free route does not.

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

1. ~~Weaken `UniformCover` to unequal fibres with a bounded spread.~~ **Closed: not available.**
   [`NineFourthsCover`](../lean/mathlib/Unification/NineFourthsCover.lean) separates the two
   readings of the ticks and settles which repairs exist. The mean reading (`T = n³ / cells`)
   is free, by counting. The max reading (the busiest cell, which is when a parallel record is
   complete) gives `d = ω / a` for a largest fibre `n^a` (`dim_of_max_reading`); with `a ≥ 1`
   that forces `d ≤ ω`, so three dimensions would need `ω = 3`, the schoolbook
   (`max_reading_three_forces_cubic`). The mean reading needs `ω = 9/4`
   (`readings_disagree`). **Only the mean reading can give three dimensions for a whole that
   cancels, and it needs fibres comparable across cells**; a bounded spread is exactly what
   makes the max differ from the mean, so it is not a weakening of `UniformCover` but a
   rejection of what the light cone uses. For a base with unequal fibres the spread of its
   powers grows geometrically (`spread_pow_atTop`). Measured on Strassen powers
   ([`checks/verify_strassen_fibres.py`](../checks/verify_strassen_fibres.py), the
   decomposition first verified on every input pair over `{0,1,2}`): mean fibre `(8/7)^k`, max
   `2^k` carried by **one cell in `7^k`**, ratio `(7/4)^k = n^{0.807…}`; at `k = 12`, `n = 4096`
   and the busiest cell carries 825 times the average. Those powers give `d = 2.807… = ω`
   exactly at every `k` under the max reading and `14.57…` under the mean, neither being `3`,
   as `lightCone_iff_dim` requires of a suboptimal exponent. This does not touch `d = 3`, which
   routes (b) and (c) above reach with no cover map. It constrains the identification of
   turbulence's `9/4` with the algebraic exponent: that runs through the cover map, the cover
   map needs the mean reading, and an optimal decomposition would have to be far more uniform
   than Strassen's. Strassen is not optimal, so this is not a disproof — it says the repair on
   offer is not one, and names what an optimal family would have to satisfy.
2. Locality: a hypothesis or theorem that each cell's fibre lies inside one light cone of radius `T`.
3. The proposed test in §3 against DNS data: resolved degrees of freedom and crossing ticks at several `Re`.
4. Point `MonotoneMatMulWorkHypothesis`'s docstring at `card_triples_le_rank` and discharge its field from it (an edit to `CancellationMeet`, left to its owner).
