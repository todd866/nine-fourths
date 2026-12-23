# Nine fourths

[![Verify](https://github.com/todd866/nine-fourths/actions/workflows/verify.yml/badge.svg)](https://github.com/todd866/nine-fourths/actions/workflows/verify.yml)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean/mathlib/lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**How can a population of oscillators produce a single event that a cell could remember?** Nine fourths studies how a system with many degrees of freedom can leave a small, durable record. The Lean proofs track what that record preserves, what it hides, and when reusing memory costs heat.

This repository holds the machine-checked Lean 4 mathematics behind *Pulses of dimensional expansion and collapse: intelligence, time and the record of a high-dimensional universe* (Ian Todd, submitted to *BioSystems*, 5 December 2026, BIOSYS-D-26-02095).

**If you are here from *BioSystems*:**

- **The version under review:** [submitted manuscript (PDF)](docs/papers/pulse-submitted/pulse-submitted.pdf), with the code exactly as submitted at the tag [`biosystems-submitted-2026-12-05`](https://github.com/todd866/nine-fourths/tree/biosystems-submitted-2026-12-05). The paper relies on nothing added after that tag.
- **Where the work is now:** the [R1 working draft](https://todd866.github.io/nine-fourths/papers/pulse-r1/) ([PDF](docs/papers/pulse-r1/pulse-r1.pdf), [folder](docs/papers/pulse-r1)). New passages are marked, and each new statement is labelled theorem, hypothesis or reading.
- **Everything else:** `main` also carries work that has moved on in other directions since submission (fluids and Navier–Stokes, the prime clocks, relativity, thermodynamics). It is listed under [For readers of the BioSystems paper](#for-readers-of-the-biosystems-paper) and in the [changelog](CHANGELOG.md), and is marked as added after submission.

[Paper version and proof map](#for-readers-of-the-biosystems-paper) · [Full theorem](#read-this-first) · [Standalone physics unification spine](https://github.com/todd866/dimensional-unification) · [Verification instructions](#check-it-yourself)

## Where Nine fourths fits

**[Deep Thought](https://github.com/todd866/deep-thought) → Nine fourths → [42](https://github.com/todd866/42)**

- **Upstream, Deep Thought** asks how much the underlying mathematical structure can change while each observer sees the same thing.
- **Here, Nine fourths** asks when those hidden differences affect a physical interaction, what a finite system can remember, and what it costs to reuse that memory.
- **Downstream, 42** asks what people can infer from partial records when reasoning about cooperation, ethics, law and politics.
- **Standalone physics unification spine — [Dimensional Unification](https://github.com/todd866/dimensional-unification)** distils the bare-minimum Mathlib-only Lean 4 chain (`S0`–`S11` + `Capstone`, `3,335` lines, `65` core + `18` domain = `83` audited `#print axioms` checks, zero custom axioms) plus pure-`std` Rust evaluators (`domains/rust/`), an 8-page plain-English Field Guide PDF, and four venue-targeted manuscript drafts (`BioSystems`, `Foundations of Physics`, `Entropy/NJP/PRR`, `CPP/JAR`). Covers homogeneous `∞`-D substrate, folds, prime/Bost–Connes thermodynamics, Goldilocks finite higher-D local-bubble bridges, living thermodynamic ingress (`S9`), exact 4×4 Stinespring CNOT dephasing & Bekenstein–Jacobson area/bit (`S10`), dark-bulk excess & fold–crumple–relaxation window (`S11`), emergent `d = 3`, Jacobson gravity, and the six-regime dimensional classification.

**Work in progress lives in the [Workshop](https://github.com/todd866/workshop).** New proofs and unfinished ideas on any of these start there.

This is a reading order. [42 also imports Nine fourths as a Lean dependency](#downstream-42).

## How a shared event becomes a clock

These results came after submission. They illustrate the paper's central question with a model that can be checked by hand.

**One event can require the whole population.** Picture four oscillators as four arrows of length one. Add the arrows, square the length of the sum and divide by four. Four aligned arrows score 4. Any three score at most 9/4, even in perfect alignment. Set the threshold at 3 and every oscillator must participate for the event to register. Some imperfect alignments still qualify, so the event leaves the exact phases unresolved.

For $N$ inputs the exact range of thresholds that accepts full alignment and rejects every smaller group is $(N-1)^2/N < \theta \le N$. The denominator stays fixed when an input goes silent. The 9/4 in this example comes from counting arrows and has no bearing on the matrix multiplication exponent. See [`order_registration_iff`](lean/mathlib/Unification/SharedEvent.lean).

**A shared event can occur without a shared period.** Take two oscillators with angular frequencies $\log 2$ and $\log 3$, starting in phase. At half a beat they cancel. At a full beat they align again, even though they never both return to their starting phases at the same positive time. [`shared_event`](lean/mathlib/Unification/SharedEvent.lean) proves this for any two distinct primes and any threshold $1/2 < \theta < 2$. For two inputs the score is $\|z+w\|^2/2$: a lone input scores 1/2, the cancelled pair 0 and the aligned pair 2.

**Two clocks can then be compared by counting.** In a separate model, count each system's events between consecutive shared events, including the closing event. If one counts six and the other counts two, the ratio is three. Stretching the gaps between step labels leaves that ratio unchanged. [`relative_rate`](lean/mathlib/Unification/EventCount.lean) proves this for an ordered orbit. It assumes an order of steps and leaves open how a physical system establishes that order.

**Research update · proof pending public release.** For two distinct bounded integer combinations of log-prime frequencies starting in phase, we obtained a finite deadline for reaching a relative phase of 120°. At that instant the cubes of their unit phase vectors coincide, so the cubic term in a shared readout $Az+Bz^3$ drops out of the difference. The remaining separation is $\sqrt{3}|A|$ before thermal effects. In the normalized two-sector model the error is at most four times the excitation probability. The bound guarantees distinguishability only when the separation exceeds that error. The public verification below covers only the results already in this repository.

The biological question is whether a cell can retain and reuse such a collective event. The threshold model specifies a detector. It leaves the origin of that detector and the mechanism of durable memory open.

## Read this first

Start at `emergent_spacetime` in [`lean/mathlib/Unification/Spine.lean`](lean/mathlib/Unification/Spine.lean), read its seven-part statement, and follow each part to a module that proves it:

1. `BulkClause` — [`InfiniteWhole.lean`](lean/mathlib/Unification/InfiniteWhole.lean): no global clock and no finite separated-product record of the high-dimensional whole.
2. `FixedSectorClause` — [`Clocks.lean`](lean/mathlib/Unification/Clocks.lean): observables unchanged by local clock shifts are closed-loop invariants.
3. `MobileSectorClause` — [`TimeFromReversibleWhole.lean`](lean/mathlib/Unification/TimeFromReversibleWhole.lean): a finite cut with persistent memory merges generates an update-sensitive local clock and compressing codes.
4. `RecordsClause` — [`RecordRequiresErasure.lean`](lean/mathlib/Unification/RecordRequiresErasure.lean): clean recording on finite memory forces erasure at the thermal bit-erasure floor, alongside unitary-plus-trace measurement.
5. `EmergentSpacetimeClause` — [`MeasuredSpacetime.lean`](lean/mathlib/Unification/MeasuredSpacetime.lean): causal order, unique three space dimensions, local horizon temperature, and the field equation of gravity from horizon heat balance.
6. `ObservationMatchClause` — [`BlackHole.lean`](lean/mathlib/Unification/BlackHole.lean): horizon thermodynamics and matched bounds across quantum correlations, merger areas, clocks, cosmology, turbulence, and transport turnovers.
7. `PerPulseLawsClause` — [`NestedPulse.lean`](lean/mathlib/Unification/NestedPulse.lean): nested oscillator bands squeeze phase space most at a joint pulse, setting the clock grain by the slowest band.

## The capstone theorem

The main theorem, [`Unification.Spine.emergent_spacetime`](lean/mathlib/Unification/Spine.lean), joins the library's seven core results into one machine-checked statement (full module and theorem listings live in [docs/CATALOGUE.md](docs/CATALOGUE.md); the audit of discharged and remaining premises is in [survey/SPINE_ENTRY_AUDIT.md](survey/SPINE_ENTRY_AUDIT.md)):

- **The reversible whole:** no universal clock works across moving frames, a high-dimensional whole cannot be split into independent low-dimensional cuts (scaling at exponent 9/4), and it can change reversibly at zero heat cost (`BulkClause`).
- **What stays fixed:** observables independent of local clock settings are precisely closed-loop invariants, which identify the whole up to basis change and stay conserved under reversible flow (`FixedSectorClause`).
- **Finite observers and steering:** keeping fresh records in finite memory forces collisions, a compressing code, and a local arrow of time whose steering advantage is bounded by mutual information, while leaving the next merge undetermined by the past record (`MobileSectorClause`).
- **Records and measurement:** writing clean records onto finite memory requires erasing old states at Landauer's heat floor, quantum measurement reduces to reversible coupling plus discarding the unread part, and discarding cross-cut correlations forces entropy growth (`RecordsClause`).
- **Emergent spacetime:** causal order and Lorentz symmetry hold without a global clock, bounded record maintenance uniquely selects three spatial dimensions, local horizon heat balance gives Einstein's field equation, and exported erasure heat bounds horizon area from below (`EmergentSpacetimeClause`).
- **Match to observation:** the framework recovers the Born rule, Bell-test entanglement bounds, black-hole and LIGO area laws, optical-clock time dilation, short-range gravity, cosmic expansion, Landauer and Szilard lab bounds, Kolmogorov turbulence scaling, and unimodal chemical and biological turnover laws (`ObservationMatchClause`).
- **Per-pulse laws:** nested oscillator bands squeeze phase space most when they pulse together — setting the clock grain by the slowest band and paying heat per pulse — while an unread stationary whole evolves relationally at zero heat cost (`PerPulseLawsClause`).

Results already proved elsewhere in the library (Landauer's heat floor from finite memory, the Unruh temperature, random-walk escape bounds, Kolmogorov's 3/4 cutoff from a single bath interface, molecular-chaos correlation discard, and the upper 9/4 matrix rank bound) are discharged inside the proof. What remains assumed falls into five classes:

- **Measurements:** published experimental intervals entered as hypotheses, never asserted as theorems — LIGO black-hole merger masses and spins (GW150914 and GW250114), loophole-free Bell-test bounds, optical-clock speeds, short-range torsion-balance gravity bounds (52 μm to 3.0 mm), and 2014 Landauer erasure and 2010 Szilard feedback ceilings.
- **Physics inputs:** the measured constants (Newton's, light speed, Planck's, Boltzmann's); a local patch of spacetime with a measuring field whose heat balances across its horizon; a weak-field limit; one stable circular orbit whose bookkeeping stays bounded (the number of space dimensions is left free and comes out as 3); a turbulent cascade fed from one bath; a finite memory obeying the second law; an expanding universe in balance at its horizon; and a symmetric distribution of tidal shapes for the cosmic web.
- **Proved-but-not-formalized:** Malament's 1977 theorem that, in past- and future-distinguishing spacetimes, any bijection preserving continuous timelike curves in both directions is a homeomorphism (published mathematics not yet formalized in Lean/Mathlib).
- **Proved elsewhere, an input here:** the rank lower bound for matrix multiplication (exponent at least 9/4, a recent external result: see [Status of ω](#status-of-ω)). The upper bound is proved in this library. Our own Lean proof of the lower bound left this repository on 23 December 2026 and now lives in the workshop repository; the last copy here is [`OmegaNetworks/Closed.lean`](https://github.com/todd866/nine-fourths/blob/before-slimming-2026-12-23/lean/mathlib/Unification/OmegaNetworks/Closed.lean) (`separatedOmega_real`). Given that bound, the premises of the entry theorem are jointly satisfiable (`nonempty_spinePremises_iff` in [`SpineWitness`](lean/mathlib/Unification/SpineWitness.lean)). The first witness is a flat, empty model. The premises also hold in a model whose region carries matter, so they do not fix what the region contains (`premises_do_not_fix_matter` in [`SpineWitnessFamily`](lean/mathlib/Unification/SpineWitnessFamily.lean)). Measured-quantity premises hold in these models by construction, and joint satisfiability is consistency, not a claim about the world. An independent formalization remains in [lean/omega-bridge](lean/omega-bridge/README.md).
- **Conjecture:** one physical identification — that the erasure heat dissipated by a local finite-memory cut is bounded by (exported into) the heat flux across the bounding local horizon.

## One assumption, and the two nine-fourths

Start from a single assumption: **a high-dimensional whole leaves a low-dimensional record.** When more possible states are pushed into fewer memory cells, distinct histories must collide in the same cell. Keeping a fresh record in finite memory therefore forces erasure, erasure has a heat price, and the repeated contractions supply beats that act as a local clock.

**Two fields, eighty-five years apart, landed on the same exponent: $9/4$.**

- **Turbulence (Kolmogorov, 1941).** Stir a fluid hard enough and eddies nest inside eddies down to the scale where viscosity smooths them out. Along each axis the flow holds roughly $\mathrm{Re}^{3/4}$ resolved cells, where $\mathrm{Re}$ is the Reynolds number; across three spatial axes that gives $(\mathrm{Re}^{3/4})^3 = \mathrm{Re}^{9/4}$ cells. [Kolmogorov's scaling](https://ufn.ru/en/articles/1968/6/b/)
- **Matrix multiplication (2026).** Multiplying two $n \times n$ tables of numbers takes $n^3$ steps by the schoolbook method. Recent algebraic work pins the asymptotic exponent at $\omega = 9/4$ — a quarter above the $n^2$ numbers in the answer. [Status of ω](#status-of-ω)

### Where the nine-fourths stands

In this library, turbulence's $9/4 = 3 \times 3/4$ is derived from stated premises: finite-variance bath collisions fix both spatial dimension $d = 3$ and the $k^2$ reset law, whose crossing with the cascade transfer law gives the $3/4$ cutoff (`K41FromLedger.lean`, `ResetFromCollisions.lean`). A **third $9/4$** — Quentin Stout's light-cone optimum for no-cancellation matrix multiplication on a 3D nearest-neighbour mesh ([arXiv:2412.14441](https://arxiv.org/abs/2412.14441)) — has exactly turbulence's layout: $n^{9/4}$ cells and $n^{3/4}$ crossing ticks (`MeshBridge.lean`). By contrast, the link to the algebraic matrix-multiplication exponent $\omega = 9/4$ (which relies on additive cancellation over a ring) is a separate open question, stated here strictly as a hypothesis.

## For readers coming from dynamical systems or number theory

The library reads arithmetic as dynamics: each prime is an oscillator with frequency $\log p$, and a record is what a finite cut can keep of their joint motion. A short path through the relevant modules, all under [`lean/mathlib/Unification`](lean/mathlib/Unification):

- **Synchronisation.** The Kuramoto order parameter as a measure of how much of a population keeps one shared clock, at most one and invariant under a common phase shift (`OrderParameter.lean`); onset of coherence in the reduced model, taking the Ott–Antonsen equation for a Lorentzian frequency distribution as its input (`CoherenceOnset.lean`); an arrow of time at the oscillator cut when phases attract (`AlignmentArrow.lean`).
- **Primes as clocks.** Joint return of a finite family of periods is their least common multiple, which is also the number of joint phases visited (`PrimePeriodClocks.lean`); each prime power dividing $n$ contributes $\log p$ to its divisor weight (`PrimeTicks.lean`); one zero's term $x^\rho/\rho$ of the explicit formula, evaluated a mode at a time (`PrimeZeroModes.lean`); a sector measurement at the Bost–Connes critical point (`CriticalClockSectors.lean`).
- **Zeta as a cut-independent residue.** See `ZetaResidue.lean` in the list below.
- **What common statistics cannot decide.** A shared definition of a blind spot (two different systems with the same value of a statistic that differ on a property) and five instances: marginals below order $n$ against joint independence, a population mean against uniform individual response, a stationary snapshot against directed current, a linear correlation against independence, and a likelihood profile against a tail probability under two stopping rules; with a machine-readable registry in `audit/statistics/` (`StatAudit/`).
- **What a record keeps.** For a system with dimension rate $k$ (mean dimension) read through $d$ channels per step, the bound $\lfloor d/(d-k) \rfloor$ on how many states share a record, with its regimes proved and the underlying fibre theorem entered as a named premise (`RecordMultiplicity.lean`); a record that discards each code distinguishes a fixed number of histories while one that inherits them distinguishes exponentially many, and code sequences form a totally disconnected tree (`CodeLayerGeometry.lean`); minus log is the only additive duration (`SurprisalUniqueness.lean`).
- **The tensor side.** The algebraic core of the tripod comparison behind the matrix-multiplication exponent, and the statement that the $k$-leg tripod exponent $2k^2/(k^2-1)$ meets the record-volume exponent $3d/(d+1)$ only at three, where both are $9/4$ (`OmegaBridge.lean`, `CancellationMeet.lean`; see [Status of ω](#status-of-ω)).

What is not here: the main library imports no proof of the Riemann hypothesis, which is proved in Lean on Mathlib's statement and discharged in the companion packages under `lean/mathlib/Bridges/RH` ([external results](docs/EXTERNAL_RESULTS.md)); Montgomery's pair correlation is stated (`MontgomeryPairCorrelationContext`) and is open. The identification of these arithmetic structures with physical ones is argued in the module headers and marked there as a reading or a thesis, separately from what Lean checks.

## For readers of the BioSystems paper

**Working revision** · [Pulses of dimensional expansion and collapse, R1 draft](https://todd866.github.io/nine-fourths/papers/pulse-r1/)
A readable web build of the revision in progress. Its main text argues that a turbulent flow calculates by
quantum rules because it runs no central clock, and that a living system is in the same position. Appendices
connect the argument to Navier–Stokes blow-up and the prime clocks. The last appendix sets out a path to a
unification of physics through one heat law for a quantum collapse and for a horizon; its Lean names refer to revision
`d7ae5b3e`. Main has since cut that appendix's structures to one ball and one whole. The metric is no longer given: it is the one
whose spacelike areas the links count, which at each point says the same as a Lorentzian metric (`LinkField.metric_iff`).
With three stated assumptions about the limit of the cuts (what the links lose, one cosmological constant, and that
nothing is wasted), the heat of every whole reads one conserved stress and Einstein's equation holds on the chart
(`field_equation_of_links`). Four dimensions are put in, and the three assumptions are open ([docs/REGISTRATION_HEAT.md](docs/REGISTRATION_HEAT.md)). The premises are in
[docs/ONTOLOGY.md](docs/ONTOLOGY.md) and the shared core of counts in
[docs/REGISTRATION_CORE.md](docs/REGISTRATION_CORE.md).

**After submission** · [What can we recover from a 3D fluid record?](docs/RESOLVED_SIDE.md)
The K41 cutoff and the matrix rank theorem give logarithmic side exponent one
when linear maps may mix Fourier modes. The guide compares a single-mode
test, a bank of independent products and three detectors sharing a reference.

**After submission** · [Which questions can a fluid clock answer?](docs/PRIME_SHEAR_CLOCK.md)
A single import now connects the Hilbert hydrodynamics modules. The worked
example separates exact recovery, noisy timing and a reliable sign decision.
[How many states can share one record?](docs/ORBIT_DIMENSION.md) explains
why a fixed prime orbit can have zero mean dimension.

[The channel bound](docs/CHANNEL_BOUND.md) gives a converse constraint.
Below the mean dimension, at least one complete history of readings is
compatible with uncountably many initial states. The same proof entry
now checks that each fixed prime orbit has mean dimension zero.

[Reversible prime transport](docs/PRIME_TRANSPORT.md) keeps the same
magnitude at every coordinate while shifting independently prescribed
phases. Its mean dimension is exactly the number of real channels per
tick. The complete record determines the state, but even an exact past
can be followed by readings as different as zero and one.

[Two local oscillator pulses](docs/PRIME_EXCHANGE.md) produce that shift
on a folded chain. A measurement during the second pulse determines
the next reading. The proof gives the optimal error with noise and
shows why the pair can conserve total action while its energy weighted
by the prime frequencies changes temporarily.

**The code as submitted** is the tag [`biosystems-submitted-2026-12-05`](https://github.com/todd866/nine-fourths/tree/biosystems-submitted-2026-12-05): it holds every declaration the manuscript's appendix cites, and continuous integration passed on it. Work added since is on `main` and is marked below as added after submission; the paper does not rely on it.

Every statement the paper labels **Theorem** is a declaration in [`lean/pulse`](lean/pulse/README.md), a
self-contained Lean 4.36.0 / Mathlib v4.36.0 project; the paper's appendix names each one. Statements labelled
**Reading** interpret a checked result, and statements labelled **Hypothesis**, above all that a whole does its
arithmetic at exponent nine fourths, are proposals about physical and biological systems, not checked results.
Lean checks that each conclusion follows from its stated premises; whether a tissue meets those premises is a
biological question.

| Paper section | Lean modules |
|---|---|
| The pulse; the three beats | `DimensionalPulse`, `PulseCycle`, `PulseInstances` |
| Information: collision and code, records of records, dephasing, shared correlations, the grain | `CollisionDimension`, `AliasingCode`, `DataProcessingCount`, `Pinching`, `DephasingRecord`, `MonogamyCHSH`, `TsirelsonBound`, `RecordCopy`, `GrainEntropy` |
| Time: clocks, locking, slips | `TwoOscillatorLock`, `PhaseSlipPeriod`, `RecurrenceDepth`, `ClockEntropyCost`, `GraphConsensus` |
| The primes and the Riemann hypothesis | `PrimePulse`, `PrimeClockGap`, `PrimonGas`, `PrimeGasControl`, `TimeRecordMobius` |
| The grain squeeze in the Riemann hypothesis proof | [`lean/rh-bridge`](lean/rh-bridge/README.md): `rh_cap_is_hadamard`, `rh_floor_is_grain`, `rh_star_is_squeeze` (builds against the proof itself) |
| The same squeeze in the ω = 9/4 proof (added after submission) | [`lean/omega-bridge`](lean/omega-bridge/README.md): `omega_lower_is_squeeze`, `compressed_list_is_squeeze` (builds against the proof itself) |
| Spacetime as an order emerging from records (added after submission) | [`lean/spacetime-bridge`](lean/spacetime-bridge/README.md): `RecordSystem`, `minkowski_is_instance`, `lattice_volume_quartic_bounds` (builds against Physlib) |
| Laws and minds as two sectors of one pulse; the forced prime rate; no re-entry; structure before the clock; a pulse that expands and collapses forces a log clock; oscillators give order, recording gives direction; time is metatime registered at a cut; Page-Wootters as the reversible special case (added after submission) | `FixedSector`, `PulseSectors`, `PrimeRateForced`, `NoReentry`, `StructureBeforeClock`, `NestedPulseClock`, `OscillatorArrow`, `MetatimeArrow`, `PageWootters`, `Ingression` in [`lean/pulse`](lean/pulse/README.md) |
| Prediction and observability of the pulse's records, in the low-dimensional corner (added after submission) | `PulseDynamics` (a collapsed record has its own update exactly when its collision classes are preserved by the dynamics; otherwise grouping states by their full future history is the coarsest repair), `PathProductGeometry` (actual path products have rank-one slices; their records are exactly the matrices of rank at most the inner width, so once the hidden width reaches the record width every matrix is reachable), `PathProductDynamics` (two exact records fix every hidden slice only when the hidden width is at most the record width and the rates are known and distinct); notes in [`writeups/pulse-dynamics-geometry`](writeups/pulse-dynamics-geometry/README.md) |

```sh
(cd lean/pulse && ./verify.sh) # builds, scans for sorry/axioms, audits every cited declaration
python3 checks/verify_weil_control.py   # interval Weil forms for the 27-state control (needs mpmath)
```

The Riemann hypothesis itself is not proved here. It has two machine-checked proofs: Levent Alpöge's (20 Nov 2026), in
Sernau et al.'s short edition `lsernau/grh-lean` and the community edition, and OpenAI's by a different method (family
384, 12 Dec); see [external results](docs/EXTERNAL_RESULTS.md). `lean/rh-bridge` builds against the grh-lean edition and shows its decisive comparison is a squeeze between a cap and a
grain, the collapse of a pulse. Continuous integration builds and audits `lean/pulse` on every change.

## Formal companion to 'Bit from It'

The [Lean companion](lean/mathlib/Unification/BitFromIt.lean) imports twelve modules. The table summarises the seven targets of `bit_from_it_core_bundle` and related results. [The claim guide](docs/BIT_FROM_IT.md) maps selected claims to declarations, distinguishes interpretive theses with no corresponding declaration, and lists axiom dependencies for a subset of the companion.

| Target | Lean module | Main results |
| --- | --- | --- |
| Information vs. idea | `Unification.BitFromIt.InformationVsIdea` | For `n ≥ 2`, the bundle excludes real matrix multiplication via two linear encoders, pointwise multiplication on `n²` channels and a linear decoder. `InformationVsIdea.distinct_wholes_same_cuts` also proves equal flattening ranks. For `n ≥ 1`, the factored expression for `∏ (1 + xᵢ)` uses `2n - 1` binary operations. |
| Proof irrelevance | `Unification.BitFromIt.ProofIrrelevance` | Definitional proof irrelevance and invariance of gear-train certification under padding or stripping idle gears. |
| Certification vs. digestion | `Unification.BitFromIt.CertificationVsDigestion` | When two readers differ in grade or understanding on the same trace, the trace alone cannot determine that outcome. A two-reader example exhibits both differences. |
| Measurability horizon | `Unification.BitFromIt.MeasurabilityHorizon` | `εᵈ → 0` for `0 ≤ ε < 1`. For `ε > 0`, finite covers of `[0, 1]ᵈ` or `[-1, 1]ᵈ` with sup-metric diameters at most `ε` or `2ε`, respectively, require at least `(1 / ε)ᵈ` cells. If `0 < ε < 1` and `N ≥ (1 / ε)ᵈ`, then `d ≤ log N / log (1 / ε)`. |
| Grokking as resonance | `Unification.BitFromIt.GrokkingResonance` | For `n ≠ 0`, `phaseChar_add` sends addition on `ZMod n` to multiplication. The fundamental character `phaseChar n 1` differs from `1` at every `x ≠ 0` (`phaseChar_one_ne_one_of_ne_zero`), and `phaseChar n k 0 = 1` (`phaseChar_zero`). The resonance score peaks uniquely at `c = a + b`. |
| Incompleteness & extender | `Unification.BitFromIt.IncompletenessExtender` | Strict upper bounds lie outside the chain. In the uniform-history thermal model with `1 < card B < (card K)^T`, `thermal_overflow_record_unpredictable` exhibits an instance of `RecordUnpredictability`. Incompleteness and the lift restriction are named premises. |
| The root is time | `Unification.BitFromIt.TimeRoot` | Continuous delay histories `C([-τ, 0], ℝ)` form an infinite-dimensional space for `τ > 0`. Timing sensitivity and synchronous updates enter as named premises. |

The resource corollaries require the cover-cell or sample count to fit the corresponding `LloydResourceBound` budget. For unit-cube covers at diameters `1/10` and `1/2`, the dimension bounds are `120` and `398` under the `10¹²⁰` operations cap, or `90` and `298` under the `10⁹⁰` bits cap. The respective slope bounds of `240` and `180` require at least two samples, a positive correlation sum at `r₁ > 0` and `r₂ ≥ 10 r₁`.

In `FiniteLifts`, finite stages in `ℓ²` approximate the values of any finite family of continuous linear readouts at any target to any positive tolerance. The absence of a countable algebraic basis applies to infinite-dimensional real Banach spaces, using completeness.

```sh
cd lean/mathlib && lake build Unification.BitFromIt && ./verify.sh
```


## What is checked

Lean 4 checks every theorem from its stated premises using only its three standard axioms. File-by-file summaries live in [docs/CATALOGUE.md](docs/CATALOGUE.md); dependencies and physical inputs are in [docs/MAP.md](docs/MAP.md) and [docs/BRIDGES.md](docs/BRIDGES.md). Items marked *(added since submission)* are on `main` after the `BioSystems` tag.

- **[Arrays in contact](docs/ARRAYS.md).** Start from arrays of cells, one reversible law and a wiring, with no clock and no space. See what a record held between arrays keeps, when it survives the reset of one array, what each array gains from the wiring it ends up in, and what a difference of convention costs at a boundary. The page sorts every statement into what is put in by hand, what follows from the law, and what the law leaves open.
- **[Navier–Stokes blowup from premise to theorem](docs/NAVIER_STOKES_ONTOLOGY.md).** Follow a clocked blowup through registered time and growing degrees of freedom to a bounded, global prime-oscillator trajectory whose readout is the blowing-up flow, with every hypothesis named.
- **[Cell biology](docs/BIOLOGY.md).** Find the assumptions behind bounds on motor torque, proofreading costs and feedback, and see when a marker can lag behind tissue decline. The [fungal studies](docs/FUNGI.md) compare reproductive conflict, synchrony and transport with published observations.
- **[Statistics audit](audit/statistics/README.md).** Machine-checked blind spots (`Unification/StatAudit/*.lean`) and a machine-readable registry ([`audit/statistics/registry.json`](audit/statistics/registry.json)) proving what common summaries — proper-subset marginals, group means, stationary snapshots, product-moment correlation, and proportional likelihoods without a stopping rule — cannot decide on their own.
- **Turbulence and K41.** The $3/4$ cascade cutoff is derived from a reset-vs-transfer crossing in a shell ledger without dimensional analysis, and bath collisions pin both $d = 3$ and the $k^2$ reset law *(added since submission)* (`K41FromLedger.lean`, `ResetFromCollisions.lean`). Earlier modules prove the $\mathrm{Re}^{9/4}$ cell count, why three dimensions and diffusive viscosity are selected, and the Fourier triad obstruction (`Turbulence.lean`, `Triads.lean`, `Collapse.lean`, `RecordStabilityD3.lean`, `RecordLocalityD3.lean`).
- **One pulse through a shell cascade** *(added since submission)*. [Two quadratic models](docs/CASCADE_RESPONSE.md) carry the same steady energy flux. One has a rank-one response to small pulses. The other has unbounded response rank. In the discrete model, removing shell $n$ and deeper shells first affects the coupled response at lag $2n$. For `b = 2` and step `2⁻ⁿ`, a single noisy record through lag `2n` fits both predictions exactly when its per-slope error is at least `2^{−n(n−1)}/2` (`common_record_iff`); another experiment may separate them more easily. In [continuous time](docs/CASCADE_TIME.md), one bounded probe has zero Taylor radius at the pulse. Suitable ordinary readings within any positive time window starting at the pulse require arbitrarily many linear state coordinates as precision improves.
- **Three arms against one.** A finite partial order has at most height × width elements, partitioned by level into antichains; the mean of $n$ independent readings has variance $\sigma^2/n$; the arm exponent $9/4 + (3/4)z$ gives $\mathrm{Re}^{11/4}$ at $z = 2/3$, $\mathrm{Re}^{15/4}$ for diffusion ($z = 2$) and exactly $\mathrm{Re}^3$ for a sweeping frame ($z = 1$), with timing uncertainty above spatial uncertainty exactly when $z < 1$; exponential error growth forces precision $\log(1/\varepsilon) + \Lambda T$ against a fixed 18-number snapshot; and for independent couplings in $[0,1]$ the mean obeys a two-sided Hoeffding bound $2e^{-2nt^2}$ while a single coupling's bound is independent of $n$ and cannot be improved (fair-coin witness) *(added since submission)* (`SpaceTimeSplit.lean`). Reading these as a thesis (an infinite-dimensional whole concentrates when packed into three spatial arms and stays open along one time arm) is labelled THESIS in the module; reading an arm's cells as independent is labelled BRIDGE.
- **Self-prediction and the open step.** On a nonempty state space no predictor is right on every system in a class closed under "consult it, then negate" (the diagonal argument). For a computably listed family of finitely specified dynamics that simulates Turing machines (**BRIDGE**, a hypothesis; Moore 1990) no computable procedure decides whether the trajectory from a point ever enters a region, and the non-entry half is not even enumerable. The character of $n$ independent couplings concentrates to within $2e^{-2nt^2}$, while a single next step does not improve with $n$ *(added since submission)* (`SelfPrediction.lean`). Reading a system that contains its own predictor as a mind, and the open next step as free will, is labelled THESIS in the module; no statement in it concerns a living system.
- **Landauer and records.** A finite cut has no native blank register: clean recording merges prior memory states and exports lost distinctions to the unread whole, paying at least $k_B T \ln 2$ per erased bit *(added since submission)* (`RecordRequiresErasure.lean`, `StosszahlFromErasure.lean`, `ErasureIntoGeometry.lean`, `RecordPrice.lean`, `Landauer.lean`). Copying with blank memory before reset costs zero heat.
- **Measurement as erasure.** Finite-dimensional collapse is derived from a globally reversible unitary dilation followed by partial trace, yielding block-diagonalisation pinching at Landauer cost *(added since submission)* (`MeasurementAsErasure.lean`, `Physlib/ChoiKraus.lean`). The Born rule follows from effect additivity and normalisation on finite complex record algebras (`Quantum/Effects.lean`, `Quantum/States.lean`).
- **Time and clocks.** Reversible unitary observable change on a witness can coexist with a separate zero-heat permutation model and constant unitary entropy without a clock, while a finite cut advances `cutTime` and pays at least $k_B T \ln 2$ per step under explicit premises (saturated memory, history-count doubling, and a thermodynamic bridge or clean-record run); Page–Wootters conditioning appears as a stationary special frame *(added since submission)* (`TimeFromReversibleWhole.lean`, `StationaryWholeClock.lean`). Earlier modules cover clock-origin gauge invariance (the clock theorem), nested rhythms, locking, and metatime (`ClockTheorem.lean`, `Clocks.lean`, `Scale.lean`, `Metatime.lean`).
- **Time and clocks.** A reversible whole undergoes genuine observable change at zero Landauer cost and without a clock, while a finite cut builds an arrow of time from paid registered ticks; Page–Wootters conditioning appears as the stationary special frame *(added since submission)* (`TimeFromReversibleWhole.lean`, `StationaryWholeClock.lean`). Earlier modules cover clock-origin gauge invariance (the clock theorem), nested rhythms, locking, and metatime (`ClockTheorem.lean`, `Clocks.lean`, `Scale.lean`, `Metatime.lean`).
- **One registration clock** *(added since submission)*. [One tick count](docs/REGISTRATION_CLOCK.md) is the modular parameter of a Gibbs state, pays at least `k_B T ln 2` per tick (action `ħ ln 2`), and in a static field at Tolman–Ehrenfest equilibrium runs uniformly in Killing time with proper time as its local reading (`RegistrationClock.lean`).
- **Computation and dequantisation.** No-cancellation matrix multiplication on a 3D nearest-neighbour mesh (Stout, [arXiv:2412.14441](https://arxiv.org/abs/2412.14441)) has turbulence's exact $n^{9/4}$ volume and $n^{3/4}$ time layout, and Maslov's zero-temperature / classical limit lands in a zero-sum-free semiring without additive cancellation, separating it from ring schemes like Strassen's *(added since submission)* (`MeshBridge.lean`, `CancellationMeet.lean`, `Dequantization.lean`, `PhysicalMatMulFloor.lean`). Cuts alone never determine matrix multiplication (`Whole/CutsVsWhole.lean`, `lean/core/NineFourths.lean`).
- **Entanglement.** Whether a fixed state is entangled or separable depends on the choice of cut; registration at a cut destroys entanglement at Landauer cost, and bipartite shared structure peaks at intermediate coupling *(added since submission)* (`EntanglementSharedStructure.lean`, `MonogamyCHSH.lean`, `Quantum/Entanglement.lean`).
- **Chemistry and living systems.** One unimodal turnover principle unifies environment-assisted quantum transport (ENAQT), Kramers friction turnover, Marcus electron transfer (including the inverted region), and paid kinetic proofreading *(added since submission)* (`RegistrationAssistedTransport.lean`, `CodesFromCollisions.lean`). Feedback bounds how much heat a steering code can save (`FeedbackBound.lean`); applying this to intelligence is hypothesis H2 ([docs/H2.md](docs/H2.md)).
- **Multicellular life, surveillance, and ageing.** Coarse-graining semigroup laws, multiscale Sample Entropy profiles, and single-scale underdetermination connected directly to `Whole/CutsVsWhole.lean`; the multicellular contract of somatic restraint and fitness transfer vs. single-axis replicator cheating, marker masquerade (PD-L1 analogue), and integrated counterfactual surveillance; kinetic proofreading error bounds (`q ^ (C * L)`), Landauer registration cost, interactive probing, and graceful degradation under `ε`-forgeable commitments; ageing as declining multiscale complexity with lagging buffered markers and two-sided immunosenescence (**CONJECTURE**); and the **Honest Limit Theorem** proving every computable complexity measure is a gameable readout tied to cuts-vs-whole ([docs/MULTICELLULAR.md](docs/MULTICELLULAR.md), `Unification/Multicellular/{ComplexityProfile,Contract,Surveillance,Ageing,HonestLimit}.lean`).
- **Zeta as what survives the cut.** $\zeta(4) = \pi^4/90$ and $\zeta(-3) = 1/120$ are proved and tied to the Stefan–Boltzmann and Casimir coefficients, read as two ends of one statement: a cut-off sum splits into a cut-dependent term and a zeta value that no choice of cut changes. The general split is a named premise, not yet a theorem *(added since submission)* (`ZetaResidue.lean`). A clock built from coincidences alone has expected duration equal to its scale times Shannon entropy, and pairwise comparisons recover order only up to reversal (`ClockFromComparisons.lean`); a number is transcendental exactly when the field it generates is infinite-dimensional (`TranscendenceIsDimension.lean`).
- **Primes, horizons, and interlock chains.** Integer factorisation gives a collision-free prime-gas record whose 27-state control moves zeros off the critical line (`Primes.lean`, `PrimeGasControl.lean`). Jacobson's horizon balance and erasure-to-area accounting connect cut erasure to horizon area (`Jacobson.lean`, `Geometry.lean`, `ErasureIntoGeometry.lean`), composed into single-conclusion cross-domain inequalities *(added since submission)* (`Interlock.lean`, `InterlockChains.lean`, `Spine.lean`).
- **Cut-relative branches, code selection, mean dimension, slow modes, and modular time.** In finite-dimensional complex state spaces, how many branches a unit state has depends on the chosen orthonormal basis and is fixed only when a cut registers outcomes into a record basis ([`BranchesAreCutRelative.lean`](lean/mathlib/Unification/BranchesAreCutRelative.lean)). A code selected by a cue beats every fixed single-bit code precisely above chance and spreads to fixation from any positive share, while coordination depends on initial shares and between-group covariance can outweigh within-group loss; reading this as biological code selection is labelled THESIS ([`CodeSelection.lean`](lean/mathlib/Unification/CodeSelection.lean)). Under the marker property and countable closed-sum hypothesis, a system whose mean dimension lies below the channel count has a dense $G_\delta$ family of observables with finite, bounded collision classes (and injective orbit records when channels exceed twice the mean dimension), bridging the mean-dimension and channel-bound formulations ([`MeanDimensionBridge.lean`](lean/mathlib/Unification/MeanDimensionBridge.lean)). Any $N$ free oscillators with frequencies in $[0, F]$ ($F > 0$) have a nonzero signed combination whose collective phase moves by at most one turn over a time span of $(2^N - 1)/(N F)$, slower than $F$ by a factor growing like $2^N/N$ ([`SlowCombinations.lean`](lean/mathlib/Unification/SlowCombinations.lean)). In finite dimension, a thermal equilibrium state's modular flow matches unitary time evolution rescaled by inverse temperature and obeys the equilibrium trace condition, whereas every finite matrix algebra carries a faithful positive trace so traceless type III algebras require infinite dimension ([`ModularTime.lean`](lean/mathlib/Unification/ModularTime.lean)).

## What is assumed, and what is proved

Every theorem in Lean is conditional on explicit premises listed in [docs/PREMISES.md](docs/PREMISES.md) and [docs/BRIDGES.md](docs/BRIDGES.md). Physical identifications (such as reading a turbulent flow as a record of matrix arithmetic, or reading cut-level erasure as the source of observed arrows and cosmological bounds) are **hypotheses / conjectures**, not proved theorems.

- **Proved in Lean:** each stated conclusion follows from its stated inputs using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `admit`, user-declared axioms, or `native_decide`.
- **Established physics and external mathematics:** the second law, Navier–Stokes / Kolmogorov inputs where used, complex observable algebra axioms, and external theorems (Stout's mesh model, the Riemann hypothesis proofs) enter as explicit named inputs or separate bridge projects; the $\omega = 9/4$ lower bound is a named input in this repository, proved in OpenAI's Lean, in `lean/omega-bridge` against it, and in our workshop repository ([external results](docs/EXTERNAL_RESULTS.md)).
- **Programme hypotheses:** **P** (each separated scalar product corresponds to a recorded event), **H1** (turbulent records retain the triad obstruction and resolve Kolmogorov cells; preregistered check in [tests/h1-dns](tests/h1-dns)), and **H2** (an intelligence is a coherent whole bound to a low-dimensional steering code).

## Check it yourself

<!-- stats -->
1,235 Lean files, 26,485 theorems and lemmas, 558,109 lines across `lean/` (`lean/core`: 9 files / 433; `Whole/`: 28 files / 339; `Unification/`: 995 files / 21,965; `Speculative/`: 11 files / 195; `Vendor/`: 15 files / 498; `lean/pulse`: 98 files / 2,271; bridges and helpers: 79 files / 784).
<!-- /stats -->

```sh
# Core Lean (needs elan; Lean 4 standard library only)
ELAN_TOOLCHAIN="$(cat lean/mathlib/lean-toolchain)" bash lean/core/verify.sh

# Lean + Mathlib (first run downloads the prebuilt Mathlib cache)
(cd lean/mathlib && lake exe cache get && ./verify.sh)

# Rust exact-arithmetic checks and repository tooling checks
cargo test --release --locked --manifest-path rust/Cargo.toml
python3 tools/stats.py --check && python3 tools/catalogue.py --check
```

[docs/CONNECTIVITY.md](docs/CONNECTIVITY.md) measures how the Lean modules join by theorem use (not imports) and lists the field pairs no theorem yet joins; regenerate it with `python3 tools/connectivity.py --update` after `lake build Unification`.

For the [`v2026.12.03e`](https://github.com/todd866/nine-fourths/tree/v2026.12.03e) snapshot, `Whole`, `Unification`, `Audit`, and their Mathlib dependencies were exported with `lean4export` and accepted by two independent kernels (`con-leche` and `con-ron`, 708,449 declarations; see [reproduction notes](writeups/records-without-a-clock/records.md#proof-index-and-reproduction)).

## Status of ω

OpenAI's 24 November 2026 result gives $\omega = 9/4$ for division-free circuits computing formal matrix multiplication over every field. Rebuilt at OpenAI commit `3344da5`, `omega_eq` and `square_exponent` use only Lean's three standard axioms with no `sorry`. [OpenAI's formalisation](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md) · Independent upper bounds: [Amanov, van den Berg and Zuiddam](https://arxiv.org/abs/2610.30054) · [Doğan, Lysikov, Sakabe and Walter](https://arxiv.org/abs/2611.09716)

## Papers, guides, and layout

- **Papers:** *Pulses of dimensional expansion and collapse* ([submitted to *BioSystems*, 5 December 2026](docs/papers/pulse-submitted/pulse-submitted.pdf); [R1 working draft](https://todd866.github.io/nine-fourths/papers/pulse-r1/); [all versions](docs/papers/README.md)); earlier drafts [Why a Warm Living System Requires a Quantum Description](paper/whole-nine-fourths-draft.pdf) and [Records Without a Clock](paper/records-without-a-clock-draft.pdf).
- **Reader tracks:** [biologists](docs/tracks/BIOLOGISTS.md) · [physicists](docs/tracks/PHYSICISTS.md) · [mathematicians](docs/tracks/MATHEMATICIANS.md) · [sceptics](docs/tracks/SKEPTICS.md) · [illustrated guides](docs/README.md#illustrated-guides) · [module catalogue](docs/CATALOGUE.md) · [changelog](CHANGELOG.md).
- **Layout:**
  - `lean/core/` — Core Lean 4 proofs (standard library only).
  - `lean/mathlib/` — Main Lean 4 + Mathlib library (`Whole/`, `Unification/` including [`Unification/Multicellular/`](docs/MULTICELLULAR.md), `Speculative/`, `Bridges/`, `Vendor/`, [`NeuroImaging/`](lean/mathlib/NeuroImaging/README.md): MR physics and biological physics for neuroimaging in the whole–record ontology, [`Games/`](docs/GAMES.md): finite normal-form games, replicator dynamics, ESS, cyclic RPS, and strategic models).
  - `rust/neuroimaging/` — Rust evaluators checked against the NeuroImaging golden values.
  - `rust/games/`, `rust/state-formation/`, `rust/highd-games/` — Exact-rational game-theory evaluators checked against Lean golden vectors, state-formation Hopf/early-warning simulations, and high-dimensional learning/metatime simulations.
  - `lean/pulse/`, `lean/rh-bridge/`, `lean/omega-bridge/`, `lean/spacetime-bridge/` — BioSystems companion project and bridges to external formalisations.
  - `rust/`, `checks/` — Exact-arithmetic verification scripts in Rust and Python.
  - `docs/`, `guides/`, `paper/`, `note/`, `writeups/` — Module catalogue, premises, bridges, guides, and drafts.
  - `tools/`, `tests/` — Stats/catalogue/workboard scripts, CI selection tests, and preregistered H1 checks.

## Downstream: 42

Nine fourths is the mathematical and physical spine of the programme. [42](https://github.com/todd866/42) is the downstream ethical, legal, political, and religious layer built on top of it, importing these foundation modules as a Lake dependency pinned to tagged nine-fourths releases.

## Licence

Code and proofs: [Apache 2.0](LICENSE). Text: CC BY 4.0. See [CITATION.cff](CITATION.cff) for citation metadata.
