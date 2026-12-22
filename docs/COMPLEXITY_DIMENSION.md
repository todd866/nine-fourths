# Complexity as Dimensionality — Cuts, Infinite Wholes, and Isomorphic Tracking

**Modules:** [`Unification/Complexity/Source.lean`](../lean/mathlib/Unification/Complexity/Source.lean), [`Unification/Complexity/Tracking.lean`](../lean/mathlib/Unification/Complexity/Tracking.lean), [`Unification/Complexity/Shattering.lean`](../lean/mathlib/Unification/Complexity/Shattering.lean) (registered in `Unification.lean`).

---

## 1. Thesis

Author's statement of the thesis: ontologically, hard computational problems arise as finite cuts of infinite-dimensional wholes, whereas easy problems arise as cuts of limited-dimensional systems. A finite polynomial procedure cannot solve an infinite-dimensional source by discrete search, yet one can construct a system of isomorphic complexity that evolves conjugate to the source—not searching for a solution, but evolving isomorphically to the system it tracks and committing a single registration at readout.

In the whole–record framework (`Whole/CutsVsWhole.lean`, `Unification/Metatime.lean`, `Unification/TimeFromReversibleWhole.lean`), a finite procedure regenerates the cut-families of finite-dimensional sources—with cost polynomial in cut size at fixed dimension and super-polynomial as dimension grows—and cannot regenerate the cut-families of an infinite-dimensional source.

**CONJECTURE:** Identifying the Turing-machine complexity classes $\mathsf{P}$ and $\mathsf{NP}$ ontologically with cuts of finite-dimensional versus infinite-dimensional wholes extends beyond the deductive theorems proved here and is not a proof of $\mathsf{P} \neq \mathsf{NP}$.

---

## 2. Proved Results (`Unification/Complexity/`)

All theorems compile under Lean 4 `v4.36.0` with Mathlib, zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 2.1 Problem Sources and Dimensional Scaling (`Source.lean`)

A `ProblemSource X O` couples a dynamical whole `whole : Metatime.ForwardWhole X` (general, `InjectiveWhole`, or `ReversibleWhole`) to a cut map `cut : X → O`. Its horizon-$t$ cut history agrees definitionally with `TimeFromReversibleWhole.historyF` on any `FiniteCut` (`cutHistory_ofFiniteCut`).

- **Finite-state and box ceilings (`finite_source_futures_ncard_le`, `finite_source_cutHistories_ncard_le`, `box_source_futures_ncard_le`):** any finite-state procedure on `Q` generates at most $|Q|$ distinct cut-futures and at most $|Q|$ distinct length-$t$ cut histories. On `Box d B = Fin d → Fin (B + 1)`, this ceiling is $(B + 1)^d$.
- **Infinite-source obstruction (`exists_missed_future_of_card_lt`, `no_finite_procedure_reproduces_infinite_futures`, `exists_missed_cutHistory_of_unbounded`, `no_finite_procedure_covers_unbounded_cutHistories`):** no finite-state procedure reproduces a source with infinitely many realized cut-futures or unboundedly many finite-horizon cut histories.
- **Concrete infinite-dimensional witnesses (`bernoulliShiftSource_diagonal`, `bernoulliShiftSource_cutHistories_card`, `bernoulliShiftSource_not_reproduced_by_finite`, `growingHistorySource_not_reproduced_by_finite`):** the Bernoulli shift on `ℕ → Bool` realizes all $2^t$ finite-horizon cut histories and defeats every countable enumeration via explicit Cantor diagonalization; `growingHistorySource` builds the same obstruction on `Metatime.growingHistoryWhole` (carrying an intrinsic forward arrow).
- **Fixed-vs.-growing dimension split (`finite_source_reproduced`, `box_source_reproduced`, `box_exhaustive_search_complete`, `boxSearchCost_poly_fixed_dim`, `two_pow_beats_poly`, `boxSearchCost_beats_every_poly`):** at fixed $d$, $(B + 1)^d \le 2^d B^d$ (polynomial in cut resolution $B$); for $B \ge 1$, $(B + 1)^d$ beats every fixed polynomial $C d^k$ for large $d$.
- **Bounded-width dynamic programming (`dpTable_card_eq`, `LayeredInstance.dpTable_iff_exists_path`, `LayeredInstance.dp_decides_accepting_path`, `dpCost_linear_fixed_width`, `dpCost_beats_every_poly_when_width_grows`):** a layered constraint instance of length $n$ and bag width $w$ is decided by a forward DP table of exact size $n \cdot 2^{w + 1}$—linear in $n$ at fixed $w$, and super-polynomial when $w = n$.

### 2.2 Solving versus Tracking (`Tracking.lean`)

A `ConjugateTracker S Y` equips a tracker space $Y$ with dynamics `whole : ForwardWhole Y`, a bijection `iso : X ≃ Y` commuting with dynamics (`iso (T x) = U (iso x)`), and matching readout (`readout (iso x) = S.cut x`).

- **Zero-search transport (`ConjugateTracker.iterate_commutes`, `direct_evolution_readout`, `future_eq`, `realizedFutures_eq`, `reproduces`):** conjugacy reproduces every cut-future without search; it is an equivalence relation (`refl`, `symm`, `trans`) and preserves reversibility (`inducedReversible`).
- **Dimensional matching (`injectiveTracker_card_le`, `conjugateTracker_card_eq`, `injectiveTracker_mk_le`, `conjugateTracker_mk_eq`, `injectiveTracker_infinite_of_infinite`, `conjugateTracker_no_finite_tracker_of_infinite_futures`, `injectiveTracker_box_dim_le`):** injective tracking requires $|X| \le |Y|$ (and cardinal $\mathrm{mk}\,X \le \mathrm{mk}\,Y$); an infinite source forces an infinite tracker; injectively tracking `Box dX B` inside `Box dY B` ($B \ge 1$) forces $d_X \le d_Y$.
- **Loss under non-injective factors (`FactorTracker.merges_fiber`, `loses_distinction_on_fiber`, `noninjective_loses_distinction`, `missed_futures_card_ge`, `faithful_source_missed_card_ge`, `missed_futures_infinite`):** a non-injective factor collapses source fibers and misses at least $|\mathrm{realizedFutures}\,S| - |Y|$ futures.
- **One registration at the readout cut (`singleReadoutClock`, `singleReadoutClock_count_before`, `singleReadoutClock_count_at_or_after`, `singleReadoutClock_writes_card_one`, `singleReadoutClock_silent_evolution`, `tracker_one_registration_vs_box_search`):** linked to `Metatime.RegisteredClock` and `Metatime.SilentChange`. A continuous tracking trajectory evolves with $0$ completed registrations on $[0, T)$ and commits $1$ registration at readout $T$, versus $(B + 1)^d$ registrations for clocked exhaustive box search.

### 2.3 Shattering in the Cut versus Convex Walkability (`Shattering.lean`)

- **Hamming clustering and the Overlap-Gap Property (`shattered_has_overlap_gap`, `ogp_close_equivalence`):** `ShatteredDecomposition S k diam gap` implies `HasOverlapGap S diam (gap + 1)`, and conversely `HasOverlapGap S d g` with $2d < g$ induces clusters of diameter $\le d$ separated by $\ge g$.
- **Local-search trapping (`local_walk_trapped_in_cluster`, `local_walk_cannot_cross_clusters`, `ogp_blocks_local_walk`, `ogp_blocks_reflTransGen`):** no $r$-local walk with $r \le \mathrm{gap}$ leaves its starting cluster.
- **Exponentially many separated clusters (`hDist_repWord_ge`, `repCodeSet_shattered`, `repCodeSet_blocks_local_walk`, `antipodal_blocks_local_walk`):** in `Config (m * (r + 1))`, the repetition code gives $2^m$ clusters pairwise separated by $> r$.
- **Convex walkability contrast (`lpFeasible_convex`, `convex_walk_between_points`, `lpFeasible_walkable`, `subcube_unit_walk`):** any LP feasible region is convex and connected by feasible walks of arbitrarily small coordinate steps; any coordinate subcube is connected by a $1$-local walk of length $n$.

---

## 3. Bridges from Complexity Theory

- **Fixed-dimension integer programming (Lenstra 1983):** polynomial in input bit-length at fixed $d$, exponential in $d$ (counterpart of `boxSearchCost_poly_fixed_dim` vs. `boxSearchCost_beats_every_poly`).
- **Bounded treewidth (Courcelle 1990):** linear time $f(w) \cdot n$ at fixed treewidth $w$ via bag dynamic programming (counterpart of `dpCost_linear_fixed_width` vs. `dpCost_beats_every_poly_when_width_grows`).
- **Euclidean TSP in fixed dimension (Arora 1998):** PTAS in fixed $\mathbb{R}^d$ with exponent exponential in $d$.
- **Random $k$-SAT shattering and OGP (Mézard, Parisi & Zecchina 2002; Achlioptas & Coja-Oghlan 2008; Gamarnik 2021) vs. convex LP (Karmarkar 1984):** counterpart of `Shattering.lean`.
- **Physical solvers pay in precision or transient chaos (Aaronson 2005; Ercsey-Ravasz & Toroczkai 2011):** solving worst-case cuts from scratch transfers search cost into energy, precision, or chaotic transient weights that grow faster than any polynomial if $\mathsf{P} \neq \mathsf{NP}$ and the solver can be simulated digitally at polynomial cost in those quantities, sharpening the distinction between *solving* a cut and *tracking* a source via a conjugate system of matching dimension. "Exponential" would need the Exponential Time Hypothesis, and two unrefereed October 2026 preprints give $2^{o(n)}$ algorithms for 3-SAT ([CONTRACTION.md](CONTRACTION.md), section 9). The exponential energy fluctuations that Ercsey-Ravasz & Toroczkai report for their analog solver come from analytical arguments and simulations on random 3-SAT and locked occupation problems; they stay observations, not a bound.
- **Embodied biological tracking (CONJECTURE):** cf. Vector Addition System reachability (Ackermann-complete for discrete path enumeration: Czerwiński & Orlikowski 2022; Leroux 2022) and the observable dimensionality bound in Todd (2026, *BioSystems* **260**, 105704). That biological sensorimotor substrates maintain dimensionality matching environmental dynamics to track them with sparse boundary registrations remains **CONJECTURE**.

---

## 4. Per-Claim Summary

| Claim | Proved theorem (`Unification/Complexity/`) | Separation / counterexample | Observable signature |
| :--- | :--- | :--- | :--- |
| Finite procedures cannot regenerate an infinite-dimensional source | `no_finite_procedure_reproduces_infinite_futures`, `no_finite_procedure_covers_unbounded_cutHistories`, `bernoulliShiftSource_diagonal` | `bernoulliShiftSource` and `growingHistorySource` defeat every finite `Q` | Unbounded growth ($2^t$) of finite-horizon cut histories |
| Fixed dimension is polynomial in cut size; growing dimension beats every polynomial | `boxSearchCost_poly_fixed_dim`, `boxSearchCost_beats_every_poly`, `dpCost_linear_fixed_width`, `dpCost_beats_every_poly_when_width_grows` | `Box d B` ($B \ge 1$) and `LayeredInstance n n` exceed every $C d^k$ / $C n^k$ | Polynomial scaling at fixed $d, w$, crossing over to exponential blowup as $d, w$ grow |
| Conjugate tracking reproduces every future with zero search and requires matching dimension | `ConjugateTracker.realizedFutures_eq`, `injectiveTracker_mk_le`, `injectiveTracker_box_dim_le`, `singleReadoutClock_writes_card_one` | Non-injective `FactorTracker` misses $\ge \|\mathrm{realizedFutures}\,S\| - \|Y\|$ futures | $0$ internal registrations (`SilentChange`) and $1$ readout vs. $(B + 1)^d$ clocked writes |
| Shattered cut solution sets trap local search; convex sets are walkable | `ogp_blocks_local_walk`, `repCodeSet_blocks_local_walk`, `lpFeasible_walkable`, `subcube_unit_walk` | `repCodeSet m (r + 1)` has $2^m$ clusters trapping every $r$-local walk | Bimodal Hamming-distance distribution with empty gap $(\nu_1, \nu_2)$ |
| $\mathsf{P}$ vs. $\mathsf{NP}$ is ontologically low-D vs. infinite-D sources | **CONJECTURE** | Open (no separation proof for Turing classes) | Sensitivity to fixing structural dimension ($d$, treewidth $w$) and emergence of OGP clustering |

---

## 5. References

1. H. W. Lenstra Jr. (1983), *Math. Oper. Res.* **8**(4), 538–548, DOI `10.1287/moor.8.4.538`.
2. B. Courcelle (1990), *Inf. Comput.* **85**(1), 12–75, DOI `10.1016/0890-5401(90)90043-h`.
3. S. Arora (1998), *J. ACM* **45**(5), 753–782, DOI `10.1145/290179.290180`.
4. M. Mézard, G. Parisi & R. Zecchina (2002), *Science* **297**(5582), 812–815, DOI `10.1126/science.1073287`.
5. D. Achlioptas & A. Coja-Oghlan (2008), *FOCS 2008*, 793–802, DOI `10.1109/focs.2008.11`.
6. D. Gamarnik (2021), *PNAS* **118**(41), DOI `10.1073/pnas.2108492118`.
7. N. Karmarkar (1984), *Combinatorica* **4**(4), 373–395, DOI `10.1007/bf02579150`.
8. S. Aaronson (2005), *ACM SIGACT News* **36**(1), 30–52, DOI `10.1145/1052796.1052804`.
9. M. Ercsey-Ravasz & Z. Toroczkai (2011), *Nature Physics* **7**(12), 966–970, DOI `10.1038/nphys2105`.
10. I. Todd (2026), *BioSystems* **260**, 105704, DOI `10.1016/j.biosystems.2026.105704`.
11. W. Czerwiński & Ł. Orlikowski (2022), *FOCS 2021*, 1229–1240, DOI `10.1109/focs52979.2021.00120`.
12. J. Leroux (2022), *FOCS 2021*, 1241–1252, DOI `10.1109/focs52979.2021.00121`.
