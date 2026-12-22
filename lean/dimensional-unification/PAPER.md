# Dimensional Unification: Folds, Prime Thermodynamics, and Why Physics Is a Reversible Program

*Ian Todd · December 2026 · Machine-checked in Lean 4 (`v4.36.0`, Mathlib only)*

---

## Abstract

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

This work asks **what a unification of physics has to contain**, and proves parts of the answer. No
memoryless equation holds a memory, no bounded number of states holds every memory, and no finite
lossless whole has an arrow of time.

Physics studies **low-dimensional records**, and those records are incompatible between domains
(quantum amplitudes, thermodynamic ensembles, classical spacetime geometry). If the underlying
substrate consists of incommensurate oscillators (`S2`), low-dimensional projections lose
distinctions and cannot translate directly into one another. Mathematics is high- and
variably-dimensional because reality is: translating faithfully between incompatible
low-dimensional records requires lifting through **higher-dimensional reversible systems** — the
same geometric principle behind high-dimensional (~10k-dim) matrix representations in modern large
language models. Paired with Landauer thermodynamics, this forces a **finite** higher-dimensional
bridge (`b < k = m < ∞`) above the `3+1` crust that beats both dissipative crust collapse and
unbounded `∞`-D mediator upkeep.

We formalize a minimal, self-contained physics unification spine in Lean 4 resting on this
architectural claim: **physics cannot be unified as a single fixed-dimensional, memoryless
equation.** Instead, structure emerges from an unclocked, homogeneous, infinite-dimensional
substrate through successive geometric folds: the first fold creates a single binary degree of
freedom, locked-energy information, and metatime (order without a clock); repeated folds expand
storage capacity exponentially (`2^k` states, `k ln 2` nats), while the second fold separates the
whole into incommensurate prime-frequency oscillators governed by a Bost–Connes hot/cold phase
transition at `β = 1`. Across domain boundaries, Landauer thermodynamics strictly incentivizes
**dimensional expansion and minimal collapse** — carrying `(m − b)` bits reversibly at zero
erasure cost while collapsing only a `b`-bit hysteretic anchor — producing reversible, stateful,
computer-science-like dynamics. Coupling a localized `3+1` anchor to an infinite-dimensional
reversible substrate breaks global clock lockstep, yields differential proper time and spatially
varying heat floors, checks `d = 3` against the record count and orbital stability, and recovers
Jacobson's `Clausius ⇔ Einstein` equivalence (`G_N = 1/(4ħη)`). The strongest form of that
equivalence starts from prime modes in exact phase and ends at Einstein's equation for the metric
that their record reads (§7.1). A last theorem says what six kinds of architecture can and cannot do (§8).

---

## 1. The Homogeneous Substrate and Infinite-Whole Necessity (`S0`)

Before any fold occurs, the substrate is homogeneous, reversible, and unclocked: it supports
change without any background clock. Formalizing wholes as `ForwardWhole`, `InjectiveWhole`
(lossless), and `ReversibleWhole` (bijective), we define an **intrinsic forward arrow**
(`HasIntrinsicForwardArrow`) as non-surjectivity of the step map: states outside `Set.range T`
have no backward preimage under any positive iterate `T^[t]`.

**Key results:**
- `bijective_no_intrinsic_arrow`: a purely reversible whole (`T : Omega ≃ Omega`) is surjective
  and carries no intrinsic forward arrow on its own.
- `finite_injective_whole_no_arrow`: on any finite state space, injectivity forces surjectivity
  (`Finite.surjective_of_injective`), making a lossless forward arrow impossible.
- `intrinsic_arrow_forces_infinite_whole`: any lossless evolution with an intrinsic forward arrow
  **requires `Infinite Omega`**.
- `finite_bijection_periodic`: every state of a finite reversible system recurs periodically.
- `gibbs_ineq_nonneg`, `uniform_max_entropy`, `homogeneous_zero_info`: the unfolded uniform
  distribution maximizes Shannon entropy and carries zero entropy deficit (`infoDeficit = 0`).

---

## 2. The First Fold: 1 Degree of Freedom, Locked Energy, and Metatime (`S1`)

A first geometric fold (`AbstractFold W`) partitions the substrate into two opposing, nonempty
sectors (`side : W → Bool`), creating `1` binary degree of freedom (`2` distinguishable states,
strictly exceeding `Unit`).

Thermodynamically, a fold at inverse temperature `β` induces a Gibbs state `gibbsDist E β` over
energy levels `E`. Defining structural information as `foldInfo E β = H(uniform) − H(ρ_β)` and
locked energy as `lockedEnergy E β = ⟨E⟩_uniform − ⟨E⟩_{ρ_β}`, we prove:
- `fold_info_eq_locked_sub_relEnt`: `I(ρ_β) = β · L(ρ_β) − D(ρ₀ ‖ ρ_β)`.
- `fold_info_le_beta_locked`: `I(ρ_β) ≤ β · L(ρ_β)` (by Gibbs' inequality).
- `fold_info_eq_zero_iff`: `I(ρ_β) = 0 ↔ β = 0 ∨ ∀ i j, E i = E j` (**no fold, no information**).
- `first_fold_creates_metatime`: `growingHistoryWhole` on `List Bool × (ℕ → Bool)` loses zero
  distinctions yet carries `HasIntrinsicForwardArrow` (metatime: order without a clock).

---

## 3. The Second Fold, Prime Oscillators, and the Hot/Cold Transition (`S2`)

Stacking `k` independent binary folds yields `2^k` distinguishable configurations
(`fold_capacity_strictMono`) and exactly `k ln 2` nats of Shannon entropy (`uniformBits_entropy`):
each added fold dimension contributes `1` bit of storage capacity.

For the oscillator whole `PrimeTorus := Nat.Primes → AddCircle (2π)` evolving under
`primeFlow t p := ↑(t · log p)`:
- `log_three_div_log_two_irrational`: proved directly from prime divisibility (`3 ∤ 2`).
- `primeFlow_folds_once_globally`: `primeFlow t = 0 ↔ t = 0` — total alignment of all primes
  occurs **once** globally.
- `primeFlow_injective`: the infinite-dimensional prime history never repeats a state.
- `bost_connes_hot_cold_transition`: the partition series `∑ n^{-β}` converges **iff `1 < β`**.
  On the **hot side** (`β ≤ 1`), the series diverges (collective, symmetric, unbounded thermal
  room). On the **cold side** (`β > 1`), it converges to normalizable Boltzmann weights over
  prime-factorized integers, where individual prime degrees of freedom separate.

---

## 4. Dimensionality Thermodynamics (`S3`)

We prove the thermodynamic law governing cross-domain dimensional change:
- `landauer_m_bit_erasure`: collapsing an `m`-bit uniform state to a point mass dissipates at
  least `m k_B T ln 2`.
- `reversible_bijection_zero_entropy_change`: pushing any distribution through a bijection
  `U : Ω ≃ Ω` preserves Shannon entropy identically (`ΔH = 0`).
- `thermodynamic_incentive_for_reversible_expansion`: for any `b < m` and `0 < k_B T`, full
  `m`-bit collapse pays at least `m k_B T ln 2`, whereas collapsing only a `b`-bit anchor leaves a
  strictly positive savings `(m − b) k_B T ln 2 > 0` for expanding reversibly.
- `anchor_upkeep_rate_per_tick_ge`: circling on a reversible bijection loses zero distinctions,
  while resetting a `b`-bit anchor `R > 0` times requires average intake `≥ b k_B T ln 2` per tick.
- `dimensional_compression_heat_floor`: squeezing an `m`-bit uniform state into any `k`-bit space
  (`k ≤ m`) via a `CrossSpaceProcess` dissipates at least `(m − k) k_B T ln 2`.
- `goldilocks_translator_dimension`: combining the mandatory erasure floor
  `bridgeErasureFloor bath m k = (m − k)_+ k_B T ln 2` with any active mediator upkeep fraction
  `0 < α < 1` (`totalBridgeFloor bath m α k`), any crust-width bridge (`k ≤ b < m`) pays strictly
  positive erasure heat and strictly exceeds `k = m`; the **finite** higher-dimensional bridge
  `k = m` (`b < m < ∞`) achieves zero erasure and is the **unique global minimum** over all
  `k : ℕ`; excess dimensions `k > m` save no erasure and strictly increase heat; and active
  mediator upkeep diverges as `k → ∞` (so no infinite-dimensional mediator is required for a
  bounded cross-domain transition).

---

## 5. Hysteresis Programs and Entangled Anchor–Substrate Machines (`S4`)

Formalizing physics unification as an unclocked computer program rather than a memoryless
equation:
- `HysteresisProg.card_state_ge_of_distinguishable`: Myhill–Nerode state lower bound.
- `latchProg_not_memoryless`: a single hysteresis latch (`θ_lo < θ_hi`) equals no memoryless
  equation `f : α → β`.
- `bankProg_state_lower_bound`: an `n`-latch bank requires **`2^n ≤ |τ|`** in every equivalent
  finite-state realization.
- `fixed_dim_capacity_fails` & `fixed_dim_direct_map_merges`: for every fixed finite capacity
  `C`, depth `n = C` breaks every `≤ C`-state realization (`C < 2^C`).
- `closed_hold_zero_ticks_preserves_state` vs. `open_hysteresis_cycle_ticks_and_heat`: deadband
  holds preserve state with `0` ticks; open high/hold/low/hold cycles emit `2` ticks and visit both
  states. A switch pays at least `k_B T` times the entropy of the latch before it
  (`switch_heat_ge_overwritten`). So the cycle pays `≥ 2 k_B T ln 2` when neither switch can
  predict the bit that it overwrites. If the drive can read the latch, only the entropy that its
  reading leaves counts (`SecondLaw.overwrite_heat_floor`). A drive that holds a copy of the bit has
  no floor (`SecondLaw.reset_with_source_is_free`).
- `EntangledAnchorMachine`: anchor state `a : A` selects/reprograms the upstream reversible
  bijection `subStep a : W ≃ W`, while `obs w'` feeds back into `anchorStep a (obs w')`.
  - `programmable_metatime_decoupling`: for every `k : ℕ`, runs `k` silent reversible steps
    (`tickCount = 0`), flips its anchor at `k + 1` (`tickCount = 1`), and reverses its upstream
    bijection thereafter.
  - `hysteresis_reprograms_upstream` & `bidirectional_entanglement_witness`: strict non-autonomy
    of **both** the anchor and the substrate.
  - `tickDilatedWhole`: appends `(silent, a)` to an unread tape only on ticks, yielding a globally
    injective `InjectiveWhole` with `HasIntrinsicForwardArrow`, exact projection onto `jointStep`,
    and `tape.length = tickCount`.

---

## 6. Expand–Collapse Cascades and Local Anchor Networks (`S5`)

- `WavepulseStage W₁ A W₂` (`collapse : W₁ → A`, `expand : A → (W₂ ≃ W₂)`) induces an exact
  reversible controlled gate `stageEquiv : (W₁ × W₂) ≃ (W₁ × W₂)`.
- `pipeline3Equiv` chains three stages into a four-domain reversible bijection
  `(W₁ × W₂ × W₃ × W₄) ≃ (W₁ × W₂ × W₃ × W₄)` (e.g., QM → Measurement → Thermo → Geometry), and
  `pipeline3_translates_signal` propagates distinctions faithfully from `W₁` to `W₄`.
- `incompatible_low_dim_needs_higher_dim_translator`: if two low-dimensional record spaces
  `R₁, R₂` each have strictly fewer than `2^n` states and are incompatible
  (`∃ x₁ x₂, π₁ x₁ = π₁ x₂ ∧ π₂ x₁ ≠ π₂ x₂`), then no direct map `R₁ → R₂` translates `π₁` into
  `π₂` and both projections merge distinct states — whereas any higher-dimensional space `W` with
  `2^n ≤ |W|` supports a lossless embedding, exact decoding into `R₂`, and zero-erasure (`ΔH = 0`)
  transport under every `WavepulseStage` bijection. The translator has to be at least as large as the
  join of the two records (`Thesis.join_le`), and one record translates into the other directly exactly
  when that join is no bigger than the record (`Thesis.translates_iff_join_card`).
- `crust_translation_via_finite_sa_bubble`: geometrically, the ontology forms a **stratified
  dimensional sphere** — an `∞`-D reversible core, finite higher-D interior layers, a `3+1` crust
  where incompatible low-D domain records live, and a `2D/1D` outer horizon skin. This theorem
  combines `incompatible_low_dim_needs_higher_dim_translator`, `dimensional_compression_heat_floor`,
  and `goldilocks_translator_dimension`: no direct crust-to-crust map exists, every crust-width
  bridge (`k ≤ b`) merges states and burns `(m − k) k_B T ln 2 > 0`, a **finite** higher-D
  local bubble (`W := Fin m → Bool`, `b < m < ∞`) translates losslessly at `ΔH = 0` while uniquely
  minimizing `totalBridgeFloor`, and inflating an active mediator toward `∞` incurs unbounded
  upkeep.
- `LocalAnchorNetwork` assigns a site-dependent `EntangledAnchorMachine (A p) (W p) (Drive p)` to
  every site `p : Site`. Its product tick dilation (`dilatedWhole`) is globally injective with
  `HasIntrinsicForwardArrow`, and `local_network_differential_proper_time` exhibits two sites
  registering `1` vs. `0` ticks — and strictly different local Landauer heat floors — at the exact
  same metatime step `t = 1`.

---

## 7. Emergent `3+1` Spacetime and Thermodynamic Gravity (`S6`)

Two checks agree on spatial dimension `d = 3`. Neither derives it from nothing: Route A assumes a space with orbits in it, and
Route B assumes one direction for each of the job's three indices. (§7.1 derives the three indices.)
- **Route A (Escape + Ehrenfest stability; a comparison within assumed space, not an emergent
  derivation, since the programme's spacetime is emergent):** for `V_eff(d, L, GM, r) = L²/(2r²) − GM/r^(d−2)`
  (`d ≥ 3`), circular-orbit stability `V_eff''(r₀) > 0` holds iff `d < 4`
  (`ehrenfest_stability_iff_lt_four`); with `3 ≤ d`, `dim_three_of_escape_and_stability` yields
  `d = 3`.
- **Route B (`9/4` reversible efficiency + cubic record packing):** for `w = 9/4` and `m = 3`,
  `d = w / (m − w)` holds iff `d = 3`, with record time exponent `3/(d+1) = 3/4`
  (`nine_fourths_matching_dim_eq_three`). **`w` is now derived from synchronisation given
  `SeparationsShared`** (`IsotropyFromSync`): along each direction a registration is told
  apart only by phase, and its own count `T` separates the other phases iff `L ∣ T` and passes
  through distinct phases iff `T ≤ L`, so `T = L` (`count_eq_extent`): one shared step with no
  clock. With the named hypothesis `SeparationsShared` (what a registration separates by its own
  count it registers and is registered by), every phase combination is written (`all_written`),
  so `V = T^d` and `W = T^(d+1)` (`isotropy_cover`) and `w = md/(d+1)` (`exponent`). One
  direction per index slot of the job's `n^m` histories makes Route B's `w/(m − w)` the number
  of directions (`routeB_of_sync`); at `m = 3`, `w = 9/4` and Route B returns `d = 3`
  (`nine_fourths_of_sync`). The hypotheses hold together at every `n = s⁴` (`witness`). No
  light cone, metric or position is used.

For macroscopic gravity, `symm_eq_smul_minkowski_of_null_vanish` proves the null-cone
characterization in `D ≥ 3`, and `clausius_iff_einstein_standard` proves Jacobson's (1995)
equivalence: local Rindler Clausius balance `δQ = T_U η δA` holds for all null generators iff
Einstein's field equation `R − ½(tr_G R) G + Λ G = 8π G_N T` holds with `G_N = 1/(4ħη)`.

### 7.1. From prime modes to Einstein's equation (`Hangs/Together`)

The core's theorem, `einstein_iff_nothing_wasted`, rests on that equivalence. It is about a symmetric
matrix at each point, and it takes the second law, the focusing of light, the Bianchi identity, the
conservation of energy and the Unruh temperature as given. In `Hangs/` each of these is a theorem:

- **The second law (`SecondLaw`, `QuasiStatic`).** Let any bijection act on a finite record and a
  finite bath, which starts in its Gibbs state and uncorrelated with the record. The heat is then
  exactly `k_B T` times the entropy that the record loses, plus `k_B T` times what is left in the bath: its distance from equilibrium and
  its correlation with the record (`heat_balance`). Both are nonnegative. No finite bath clears a
  record for the first term alone (`second_law_strict`), and finite baths come as close to it as we
  like (`floor_is_the_limit`).
- **Waste (`FirstLaw`).** Let a record in its thermal state change a little. The energy it takes in
  is `k_B T` times the entropy it gains, plus `k_B T` times its relative entropy to the thermal state
  (`balance`). That last term is the waste. It is never negative and starts from zero, so it has no
  part of first order (`waste_rate`), and to first order `δQ = k_B T δS` (`clausius`). This is the
  first law that Jacobson (2015) uses in his second derivation.
- **Curvature (`Focusing`, `Curvature`).** Any smooth metric obeys the contracted Bianchi identity,
  and its Ricci tensor focuses light.
- **Matter (`Matter`).** A scalar field that obeys its wave equation has a conserved stress tensor,
  and the energy it sends across a horizon is never negative.
- **Temperature (`Unruh`).** Let a vacuum's correlations be a function of the interval alone, analytic
  except at time-like separation, that grows without bound towards the light cone. They are thermal
  along a boost of strength `κ` at `ħκ/2π` and at no other temperature (`temperature_unique`). Nothing is
  asked about the field, its mass or the dimension.
- **Area (`AreaCount`).** Area is a limit on the entropy of a view, not a tally of registrations. A limit
  that adds over parts, is finite on bounded parts and not zero, and has no special place is `η` times area. As a patch of horizon shrinks, the energy through it and the area it gains fall
  in the same proportion.
- **The shape of the metric (`RecordCone`, `Together`).** A record reads a field as its interval when the
  interval is quadratic, does not tell a phase from its reverse, and makes a full turn of the record
  light-like. The field is then a metric, with one direction of time and one of space for each direction
  of the record. This asks exactly for a smooth metric of that shape (`readBy_iff`). So that there is a
  metric is assumed, and what the record gives is the number of its directions.
- **Three directions (`PrimePairs`, `ThreeSlots`).** Two prime modes come back into exact phase, and
  three never do, because factorisation into primes is unique (`no_triple_aligns`). So a registration
  whose holders are prime modes in one exact phase has two holders. The record is the third party,
  each index of the job passes between two of the three, and there are three indices
  (`nine_fourths_of_primes`). The record is given one direction for each index.

`Together.Premises.einstein_of_primes` is the result. A registration between prime modes in one exact
phase has two holders and three indices. Let its record be synchronised and write every phase that its
counts pass through. It holds `n^(9/4)` registrations, and a metric that it reads has signature
`− + + +`. Take the whole as one wave, and a
horizon as a cut of it. Then, at every null crossing, the vacuum leaves the least room under the limit
`η × area`, against a wave that brings the view the energy `δQ` that crosses, to leading order in the size
of the patch, **exactly when** that metric obeys Einstein's equation, with one `Λ` and
`G_N = 1/(4ħη)`. No premise names three, four or `9/4`. The number put in is two: an index passes
between two parties. Without the prime modes the equivalence holds for a record with any number
`m ≥ 2` of directions, in `m + 1` dimensions, and the record holds `n^(m²/(m+1))` registrations
(`Premises.einstein`). Synchronisation is used for that number only: the equivalence holds for what any
record reads (`Gravity.einstein`).

**A cut, not a record (`Cut`).** Nothing is registered at the horizon. The whole wave does not change under
the boost, so it has no clock (`thermalWave_still`), and what is done to the unseen side is not seen
(`cut_blind`). If what is seen has thermal correlations, it is in its thermal state (`gibbs_of_thermal`), and
when the wave changes its von Neumann entropy changes by `δQ/T` to first order (`first_law`). Let a limit
stand over that entropy. If the wave can change in either direction and never leaves less room than the
vacuum does, the limit changes by exactly `δQ/T` (`balance_of_least_room`), whether or not it is reached. If
only one direction is allowed, only an inequality follows (`le_of_least_room_ahead`). The hypothesis is
Jacobson's (2015), that the vacuum's entanglement is maximal, put for a limit.

For a measurer who does keep a record, the same crossings are limits of finite exchanges, each clearing it.
Its entropy tends to `η δA`, the heat to `δQ` and the waste to zero (`Gravity.reversible`). Where the equation
fails, waste measures by how much: on a patch of size `c`, a finite exchange that matches heat and area
exactly wastes `T_U η c (8πG_N T − R)(k, k)` (`waste_is_the_defect`).

The premises hold together. The record of a registration between the prime modes 2 and 3 reads a curved,
expanding universe with matter everywhere. Einstein's equation holds in it, and heat crosses every
horizon (`Expanding.primes_hold`). Any record with two or more directions reads such a universe,
synchronised or not (`Expanding.gravity_holds`).

Two physical identifications are left, and both are about the view from one side of the cut. The energy
that crosses is the energy it gains (`δQ`), and the vacuum leaves the least room under a limit that goes by
the area of the cut (`η δA`). The view has finitely many levels. It is tied to the vacuum's correlations by
its temperature, and is not computed from the field.

---

## 8. The Six-Regime Dimensional Classification (`S7`)

`dimensional_unification_classification` says what six kinds of architecture can and cannot do:

| Regime | Example | Verdict | What is proved |
|---|---|---|---|
| **1. A memoryless equation, or boundedly many states** | One equation with no history | **Fails** | It cannot reproduce one latch (`latchProg_not_memoryless`). At most `C` states cannot reproduce every bank of latches (`fixed_dim_capacity_fails`) |
| **2. Compact extra dimensions** | Kaluza–Klein (`4+1`), strings (`4+6`) | **Do not help** | Read at any finite resolution they fail some bank of latches, as plain `3+1` does (`finite_resolution_fails`). Below `1/R_c` they add no mode (`compact_adds_no_mode`). With four or more directions to orbit in, no circular orbit is stable (`compactified_dim_dilemma`) |
| **3. A finite lossless whole** | Finite reversible automaton | **Fails** | It returns, so it has no arrow (`finite_injective_whole_no_arrow`, `finite_bijection_periodic`) |
| **4. A reversible whole** | Unitary whole with no anchor | **No arrow of its own** | `bijective_no_intrinsic_arrow`. It is not ruled out: every lossless whole with an arrow is a part of a reversible one (`arrow_of_a_part`) |
| **5. Direct `m`-bit collapse** | Fully dissipative interface | **Higher floor** | Its floor is higher by `(m − b) k_B T ln 2` than that of a `b`-bit anchor and reversible expansion |
| **6. An infinite lossless whole with latches** | **This architecture** | **Does both** | One system has an arrow under every drive (`latchTape_arrow`) and does what every finite bank does (`latchTape_holds_every_bank`) |

What limits regimes 1 and 2 is the number of states and not the number of dimensions: one direction
read exactly holds every finite bank (`one_exact_direction_suffices`). That the anchor is
`3+1`-dimensional is not part of this theorem. It comes from the record (§7).

---

## 9. Warrant Boundaries and Open Frontiers

Honest separation between what is proved here and what remains open:
1. **Gravity inputs:** what is still assumed on the way to Einstein's equation is listed in the
   README. Two of the inputs are physical identifications about the record at a horizon (§7.1), and
   they are the ones to remove next.
   The link-metric formulation in `todd866/nine-fourths` (`WholeField.lean`, PR `#448`) reduces
   metric and stress to a `LinkField`, with three named open inputs of its own: `Whole.Links` (sphere
   deficit matches lost links), `Whole.Balanced` (link/matter heat balance in the limit), and
   uniform `Λ`.
2. **Spatial coupling of `LocalAnchorNetwork` to `WholeField`:** `S5` proves differential local
   tick counts and heat floors across independent sites; coupling site-to-site link capacities
   dynamically into `WholeField`'s small-ball family `(W p n)` is the next technical step.
3. **Full analytic Bost–Connes / `ζ(s)` continuation:** `S2` proves the real-axis convergence
   threshold `∑ n^{-β} < ∞ ↔ 1 < β` and global uniqueness of the `primeFlow` alignment. Analytic
   continuation, zeros on `Re(s) = 1/2`, and the full type-III von Neumann algebra are outside
   this minimal spine.
4. **`w = 9/4` (`S6b`):** derived from synchronisation, not input. What remains a hypothesis:
   `SeparationsShared`; synchronisation (`Separates ∧ NoWinding` for every written
   registration); as many directions as index slots (`d = m`, a count: a direction is not a slot),
   with `m = 3` from a registration between two holders (`Hangs/ThreeSlots`). Independence of the directions from distinct primes (`MutualTicks.not_locked`) and
   the matrix-multiplication `ω` machinery (`OmegaNetworks`) stay in `todd866/nine-fourths`.

---

## 9.4. The Thought Experiments Before 1950

The classic puzzles separate the same way as the thesis does: a statement true of the system is read as a statement about a
record, or the reverse. `Hangs/ThoughtExperiments` proves this for the train, the twins, the hole, Loschmidt, Zermelo, Maxwell's
demon, Szilard, two slits, the EPR pair and Schrödinger's cat, from the core's own definitions. In that language the core theorem
reads: Einstein's equation holds exactly when a demon at every horizon breaks even (`einstein_iff_demon_breaks_even`).
[`docs/THOUGHT_EXPERIMENTS.md`](docs/THOUGHT_EXPERIMENTS.md) has the full table, including the experiments not covered. None of it
says which of the possible readings is written.

---

## 9.5. Interpretive Horizon: Intelligence as a Local Bubble and Game-Theoretic Contests

*Explicitly outside the machine-checked theorems in `S0`–`S7`; recorded here as the broader
conceptual lens motivating the companion repositories:*

1. **Oscillators, incompatible records, and finite bridges:** Because an underlying substrate of
   incommensurate oscillators (`S2`) projects onto incompatible low-dimensional records across
   domains, thermodynamic thrift selects **small, finite, higher-dimensional reversible bridges**
   (local bubbles) dipping slightly inward off the `3+1` crust rather than spanning the full
   cosmic `∞`-D core (`S3`, `S5`).
2. **Intelligence as an entangled local bubble:** An intelligent agent can be viewed as a small,
   variable-dimensional local bubble sitting interior to — and entangled with — its low-dimensional
   temporal ticks on the `3+1` crust. The low-D anchor registers discrete decisions and pays
   Landauer heat; the coupled higher-D interior expands reversibly to translate incompatible
   sensory, physical, and internal records between ticks.
3. **Adversarial contests and game theory:** When two such bubbles compete or negotiate, each
   crust-level move forces a response that reveals constraints on the hidden oscillatory dynamics
   inside the opponent's bubble. Repeated exchanges turn two high-dimensional interiors into a
   partially timeless geometric contest — the strategic and ethical domain explored downstream in
   [`todd866/42`](https://github.com/todd866/42) and biologically in
   [`todd866/coherence-time-biosystems`](https://github.com/todd866/coherence-time-biosystems).

---

## 10. Provenance

Distilled cleanly from:
- [`todd866/nine-fourths`](https://github.com/todd866/nine-fourths) (core proofs, `Folds`,
  `PrimeDuality`, `FoldThermo`, `Jacobson`, `WholeField`, `RecordDimension`, and compaction passes
  `spine/compact-pass`)
- [`todd866/coherence-time-biosystems`](https://github.com/todd866/coherence-time-biosystems)
  (biological registration-rate bounds)
- [`todd866/42`](https://github.com/todd866/42) (game-theoretic and social layers)
- [`todd866/deep-thought`](https://github.com/todd866/deep-thought) (topology of local laws and
  global obstructions)

See [DISCOVERIES.md](DISCOVERIES.md) for the full ledger of pruned modules and side discoveries.
