# Nine fourths

This repository holds the machine-checked mathematics behind *Pulses of dimensional expansion and collapse:
intelligence, time and the record of a high-dimensional universe* (Ian Todd, submitted to *BioSystems*, 5 December 2026).
The paper asks how a living system keeps time without a central clock, and why what leaves it is a sparse record.
Readers coming from the paper will want [For readers of the BioSystems paper](#for-readers-of-the-biosystems-paper);
the [manuscript can be read on a phone](https://claude.ai/artifact/Ar3sLAKhKja8cesnB5obju), figures included.
The picture is close to Michael Levin's proposal that minds and forms are patterns from a space outside physical
spacetime that ingress into living and synthetic bodies ([*Ingressing minds*, Philosophies 2026](https://doi.org/10.3390/philosophies11050161));
the pulse is offered as a mechanism for that ingression, and this repository checks parts of it
([how his three hypotheses map onto the proofs](#ingressing-minds-levins-hypotheses-and-what-is-checked-here)).

**Two fields, eighty-five years apart, arrived at the same strange number.**
Kolmogorov's turbulence count grows as the Reynolds number to the nine-fourths
power. The work of multiplying square matrices has the same exponent.

The hypothesis behind the name is that a whole does matrix arithmetic on itself
at the maximum physically possible efficiency, with exponent $9/4$. On this
reading, turbulence is that efficiency seen in a flow. Nested rhythms expand
and contract the matrix of relations, and the collisions at each contraction
make code that shapes the next expansion. The cycle has three beats: multiply,
compress, then stop and resync with the neighbourhood. The thesis is that the
mind and the universe are isomorphic: adimensionally they are one shape, defined
by relations alone, as two flows with the same dimensionless numbers are the
same flow.

## The number

In 1941 Andrei Kolmogorov worked out how much detail a turbulent flow holds. Stir a
fluid hard enough and it breaks into eddies inside eddies, down to a smallest scale
where viscosity smooths everything out. Count the resolved cells between the largest
eddy and the smallest and you get about $\mathrm{Re}^{9/4}$, where the Reynolds
number $\mathrm{Re}$ measures the strength of inertia relative to viscosity. Double
the Reynolds number and the number of cells to resolve goes up almost fivefold.
That growth makes it hard to capture every scale in a jet engine or a weather front.
[Kolmogorov's scaling](https://ufn.ru/en/articles/1968/6/b/)

The nine-fourths has a plain origin. Along each axis the flow holds about
$\mathrm{Re}^{3/4}$ cells, and the flow has three axes:
$(\mathrm{Re}^{3/4})^3 = \mathrm{Re}^{9/4}$. The 9 comes from space having three
dimensions.

In November 2026 a team at OpenAI settled a question from a different world entirely:
how many multiplications it takes to multiply two $n \times n$ tables of numbers.
The schoolbook method uses $n^3$. Decades of cleverness had pushed that down, and the
new result pins the exponent at $9/4$. A square answer holds $n^2$ numbers. The
exponent for the work needed to make it is a quarter higher.
[OpenAI's result](#status-of-ω)

Why should arithmetic on tables and the eddies in a river share an exponent?
This project takes it as a clue. The proposed link is that each separate scalar
product corresponds to a recorded event. That is the recording premise, P.

## For readers of the BioSystems paper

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

```sh
cd lean/pulse && ./verify.sh   # builds, scans for sorry/axioms, audits every cited declaration
python3 checks/verify_weil_control.py   # interval Weil forms for the 27-state control (needs mpmath)
```

The Riemann hypothesis itself is not proved here: its 2026 proof by Levent Alpöge is independent and separately
checked. `lean/rh-bridge` builds against that proof and shows its decisive comparison is a squeeze between a cap and a
grain, the collapse of a pulse. Continuous integration builds and audits `lean/pulse` on every change.

## Ingressing minds: Levin's hypotheses, and what is checked here

Michael Levin's [*Ingressing minds*](https://doi.org/10.3390/philosophies11050161) (*Philosophies* 11(5):161, 2026)
argues that new forms of life and mind cannot be understood from genes and environment alone. They are in-formed by
patterns from a structured latent space, the kind of non-physical structure that Platonist mathematics already takes
for granted. The ontology behind this repository makes the same move. Its high-dimensional bulk is non-physical in his sense: it
is not in spacetime and is not made of the physics spacetime hosts. Spacetime and its laws form from it, and its
relations take form in records. The bulk and spacetime are two aspects of one world, not two worlds. That gives a way to check parts of his proposal. Below, each of his
three hypotheses is set against what has been proved in Lean here, and what has not. Every theorem named builds in
[`lean/pulse`](lean/pulse) and depends only on `propext`, `Classical.choice` and `Quot.sound`.

**1. Patterns span a spectrum of agency, from static mathematical truths to active minds.**
In the [fixed-sector module](lean/pulse/Unification/FixedSector.lean), the bulk is a state space with a family of
allowed changes, and nothing about spacetime goes into its definition. Its *laws* are the relations every allowed
change preserves; the rest is *mobile*. A pattern's place on the spectrum is how much of it lies in each part.
- `record_stable_iff`: a record never changes under any allowed change exactly when it reads only the fixed part.
  This is the static end of the spectrum.
- `twoState_code_changes_laws_fixed`: an allowed change rewrites a sub-system's code, from one class to two, while
  every law holds. A pattern can change, as a mind changes, without the physics changing.
- `laws_forced_by_records`: when records can tell states apart, the laws are exactly the invariant functions of those
  records.

**2. Mind relates to body as causally instructive mathematical facts relate to physics.**
The clearest case proved here is a mathematical fact that fixes a physical rate.
- `record_forced_log`, `record_forced_log_of_coprime` (Erdős 1946) in
  [`PrimeRateForced`](lean/pulse/Unification/PrimeRateForced.lean): suppose windings compose by multiplication, the
  record adds, and more winding never records less. Then the record must be *c* log *n*. Calibrating one prime clock
  therefore fixes every other (`one_calibration_fixes_all`). Selection does not choose the rates: the mathematics
  leaves only one option. `monotone_needed` shows the order assumption cannot be dropped.
- [`lean/rh-bridge`](lean/rh-bridge) and [`lean/omega-bridge`](lean/omega-bridge) show the same pattern in the
  Riemann hypothesis proof and in the ω = 9/4 proof. In each, a cap is forced below a floor that cannot be crossed.

**3. Living beings have no monopoly on these free lunches.**
Nothing in these modules mentions life. The same pulse theorems apply to the integers (`PrimePulse`), to turbulence
and to engineered systems.
- `shared_channel_possible` in [`PulseSectors`](lean/pulse/Unification/PulseSectors.lean): one coarse channel can be
  lawful in two different sectors, while every finer record from either side is incompatible with the other. This is
  a precise form of *partial* ingression: a pattern shapes a body through one channel without fitting its finer code.
- `laws_ssubset_of_extra_change`: allowing more change strictly reduces the laws. What counts as fixed depends on
  the pulse.
- `twoState_feedback_preserves_fixed_changes_code`: the record feeds back into the bulk. The loop keeps the laws
  while the code changes. This is a closed loop between a pattern and the body it in-forms.

**The full model.** [`Ingression.lean`](lean/pulse/Unification/Ingression.lean) builds each part of his
framework inside this ontology. The table in [`INGRESSION_MAP.md`](lean/pulse/INGRESSION_MAP.md) maps each of his
claims to a model and the theorem that checks it, and says whether it fits, fits with a change, or differs.
- *No selection history* (`forced_pattern_history_independent`): two systems built in any way, once they share one
  calibration, carry the same pattern at every scale. This is the formal form of his Xenobot and Anthrobot point.
- *Patterns that pinch off as individuals* (`pinched_off_individual`): a self-maintaining pattern that persists
  through every pulse and is not one of the laws must have left by a one-way step. The step is derived, not assumed.
  It ties pinching off to the irreversibility of collapse, and to [no re-entry](lean/pulse/Unification/NoReentry.lean).
- *A spectrum of agency* (`agency_spectrum_strict`): static, active and agential patterns are strictly separated, and
  each has a concrete example.
- *Peirce's developing forms* (`forms_fixed_within_pulse_vary_across`): the laws are fixed within a pulse and differ
  across pulses.
- *A structured space open to exploration* (`adjacent_possible_lawful`): exploring the adjacent possible moves the
  mobile part and never leaves the class of the laws.

On the central point we agree with him: the bulk is non-physical. Where we may differ is listed neutrally at the end
of the map, for him to judge.

**What is not proved.** These are formal models of the relations, not measurements of agency. Nothing here derives
*which* patterns ingress, or why. Two questions are still open: that spacetime is selected from the bulk with three
spatial axes, and that any real organism carries a return path beyond finite memory. The second is the experimental
question in this programme: can two histories that agree on every present reading respond differently to the same
later stimulus? Levin's synthetic organisms are a natural place to ask it.

## The breathing matrix

Picture a whole as a matrix whose entries describe relations between its parts.
Nested rhythms drive the cycle. During expansion the matrix gets big, with many
entries interacting weakly. When rhythms line up, it contracts onto fewer cells.
Distinct states land in the same cell, and each group of states that lands
together makes a code. The small matrix is the record that survives the
contraction. Then the whole stops and resyncs with its neighbourhood. There is
no central clock, so each part re-locks its phase with its neighbours, passing
only the small records between them. That resync is the beat, and the beats are
time. The code colours the big matrix at the next expansion, shaping how new
activity unfolds. [The idea in more detail](docs/IDEA.md)

## What is checked

Lean 4 checks the proofs from their stated inputs. The map and significance
notes show how the proofs connect and what each one covers.
[Lean 4](https://lean-lang.org) · [Library map](docs/MAP.md) ·
[Significance](docs/SIGNIFICANCE.md)

### Information

- **Collisions and codes.** A readout that maps more possible states to fewer
  cells must put two states in the same cell. The core also gives the condition
  for a code to preserve a future outcome: every pair that collides must have
  the same outcome. In a finite-memory model, an available shorter code that
  keeps some information first pays off when distinct histories exceed capacity.
  [Core collisions](lean/core/NineFourths.lean) ·
  [CodeOrigin](lean/mathlib/Unification/CodeOrigin.lean)
- **Records.** A second readout fed only the first record inherits every
  collision in it. The library gives an example of what a cut, a view that
  groups the parts, can miss. Matrix multiplication and a part-by-part law have
  the same cut ranks, yet the matrix law needs more independent products than
  those ranks suggest. [CutsVsWhole](lean/mathlib/Whole/CutsVsWhole.lean) ·
  [Wholes and cuts](lean/core/WHOLE_AND_CUTS_REPORT.md)
- **The grain.** In an integer record, a nonzero difference is at least one
  unit. Reading contraction as a landing on that grain gives a concrete meaning
  to the smallest distinction an integer record can keep.
  [Pulse and integer-grain proofs](lean/pulse/README.md)

### Time

- **Clocks, beats and locking.** The reading is that time comes from the beats of
  nested rhythms. A slow rhythm can frame many faster ones, and a repeating
  alignment supplies a shared tick. For ideal oscillators with fixed frequencies,
  Lean proves that a common period exists exactly when all frequency ratios are
  rational. In the oscillator-bath model, two excited modes with close
  frequencies force a long wait for an exact return. With evenly spaced excited
  modes in a fixed band this lower bound grows with the number of modes.
  Coupling, locking and phase slips are in [`lean/pulse`](lean/pulse/README.md).
  [Scale](lean/mathlib/Unification/Scale.lean) ·
  [Nested clocks](docs/SCALE.md) · [Return time](docs/RETURN_TIME_DEPTH.md)
- **The clock theorem.** When each part can shift its own clock origin, products
  around a closed loop keep their value. In the model with three link arrays
  that shift in the same way and have no self-links, the only surviving
  three-link terms are the two orientations of a closed triangle. Restricting
  to three disjoint blocks isolates ordinary matrix multiplication.
  [Clocks](lean/mathlib/Unification/Clocks.lean) ·
  [ClockTheorem](lean/core/ClockTheorem.lean) ·
  [Verification report](lean/core/CLOCK_THEOREM_REPORT.md)

### Dynamics

- **The cycle.** Expansion, evolution and contraction are the reading. One
  checked piece is that a state can change under unitary evolution while a
  disconnected clock registers no writes. Another is that, in the finite feedback
  model, a code that steers subsequent inputs can delay memory overflow.
  [Metatime](lean/mathlib/Unification/Metatime.lean) ·
  [CodeOrigin](lean/mathlib/Unification/CodeOrigin.lean) ·
  [Metatime guide](guides/metatime/README.md)
- **Dephasing.** Complete qubit dephasing keeps the diagonal entries and drops the
  off-diagonal ones. Lean verifies that this readout is a completely positive,
  trace-preserving channel. [`lean/pulse`](lean/pulse/README.md) adds a model of how phase coherence
  fades over time. [ChoiKraus](lean/mathlib/Unification/Physlib/ChoiKraus.lean) ·
  [Collapse guide](guides/collapse/README.md)
- **The cost of records.** In a steady finite-memory cycle with one unbiased bit
  erased for each fresh record, the second law gives a heat floor of
  $k_B T \ln 2$ per record, where $T$ is the bath temperature and $k_B$ is
  Boltzmann's constant. The model also gives examples of copying at zero heat
  when memory starts blank and the cycle ends before reset.
  [RecordPrice](lean/mathlib/Unification/RecordPrice.lean) ·
  [Landauer](lean/mathlib/Unification/Landauer.lean)

### One shape at every scale

The hypothesis is an adimensional isomorphism between mind and universe.
The shared shape is the cycle and the relations between its steps. Dynamic
similarity gives a familiar example: flows with matching geometry and relevant
dimensionless numbers have the same form of motion in scaled units.

- **Turbulence.** Given Kolmogorov scaling, the library derives the
  $\mathrm{Re}^{9/4}$ cell count. It also proves that the three-dimensional
  Navier–Stokes interaction on finite Fourier truncations containing a specific
  witness has a closed-triad obstruction to a two-channel separated form. With
  ordinary viscosity, three is the fewest dimensions in which the cell-count
  exponent exceeds the square cut's exponent of two. The reading is that the
  flow we see is a record of the whole doing matrix arithmetic.
  [Turbulence](lean/mathlib/Unification/Turbulence.lean) ·
  [Triads](lean/mathlib/Unification/Triads.lean) ·
  [Collapse](lean/mathlib/Unification/Collapse.lean) · [Why three?](docs/WHY_THREE.md)
- **Quantum networks.** The shared form here is the closed triangle. In the Lean
  model, clock-invariant polynomial records are built from closed loops. In an
  external result, Don et al. exhibit quantum network Bell nonlocality in a
  triangle with independent sources, no measurement choices and two outcomes per
  party. The connection is a reading of the shared geometry.
  [Quantum records](lean/mathlib/Unification/Quantum/Records.lean) ·
  [Don et al., *Physical Review Letters* 137, 230203 (2026)](https://doi.org/10.1103/8dj9-xp98)
- **Primes and the Riemann hypothesis.** The public Lean module proves that
  positive integers are coded by their prime exponents, and that the prime-gas
  partition sum equals zeta and its Euler product for real inverse temperature
  greater than one. `PrimePulse` makes the integers a pulse whose record is
  $\log n$: the record has no collisions, and any finite readout of it does.
  A 27-state control keeps every prime frequency but changes the count of
  states, and moves zeros off the critical line (`PrimeGasControl`), so what
  the record counts, not the frequencies alone, carries the hypothesis.
  The Riemann hypothesis has a separate, independently
  checked Lean proof by Levent Alpöge. **Reading.** Take the logarithms of the
  primes as clock rates, and read the oscillations associated with the zeta
  zeros as their beat pattern. The passage from lifted data to an integral
  volume bound in the proof has the shape of a contraction onto a grain.
  [Primes](lean/mathlib/Unification/Primes.lean) ·
  [Lean and Mathlib verification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) ·
  [Written account of the proof](https://arxiv.org/abs/2611.38136v2)
- **Minds and living tissue.** The reading is that a mind persists through these
  cycles with a code it can learn and remember with. Slow rhythms gating fast
  rhythms in living tissue are one place to look for the pulse. The checked
  feedback model bounds the heat saved below an open-loop heat floor by the
  information the code holds about the input history, scaled by the bath
  temperature and Boltzmann's constant. Applying the model to intelligence is
  hypothesis H2.
  [FeedbackBound](lean/mathlib/Unification/FeedbackBound.lean) ·
  [H2](docs/H2.md) · [Biologists' guide](docs/tracks/BIOLOGISTS.md)

## What kind of theory this is

This is an ontology of time, dynamics and information, an account of what there
is. Time is the beat of nested rhythms. Dynamics is the cycle of expansion,
contraction and feedback. Information is what survives as a record and can shape
the next cycle. A record leaves the activity that produced it underdetermined.
The evidence the programme looks for is structure shared by known results across
fields, expressed through the same ideas of a whole, a clock, a record and a code.

## What is assumed, and what is proved

The programme starts from two premises. A whole is high and variably
dimensional. Measurement contracts it onto a lower-dimensional record. The
ledger and premise notes give the inputs and scope of each theorem.
[Bridges ledger](docs/BRIDGES.md) · [Premises](docs/PREMISES.md)

- **Proved in Lean.** Lean checks the stated conclusion from the stated inputs.
  The audited proofs use only Lean's three standard axioms.
- **Established physics and external mathematics.** The second law,
  Kolmogorov scaling and the matrix-multiplication exponent enter where needed
  as explicit inputs. A steady heat bound also needs a model of memory reuse
  and erasure. The finite quantum representation uses a complex observable
  algebra and positivity, normalisation and additivity of effect probabilities.
- **P (recording).** Each separated scalar product corresponds to a recorded
  event. The heat bound for such events uses the finite-memory conditions above.
- **H1 (turbulence).** A turbulent record retains the triad obstruction of the
  whole and resolves the Kolmogorov cells. Passing to continuum slices takes
  a separate convergence input. [H1 and the two truncations](docs/MAP.md#h1-and-the-two-truncations)
- **H2 (intelligence).** An intelligence is a coherent whole bound to a
  low-dimensional code that reads and steers it. [H2](docs/H2.md)

The [spine theorem](lean/mathlib/Unification/Spine.lean) assembles the bridges
as a conditional conjunction with shared and result-specific inputs. The H1
[simulation check](tests/h1-dns) is a separate, preregistered consistency check.

## The pulse project

The modules behind the pulse are in [`lean/pulse`](lean/pulse/README.md) (Lean 4.36.0, Mathlib v4.36.0):
`DimensionalPulse`, `PulseCycle` (multiply and compress as one contraction; resync; composition; the shape unchanged by
relabelling or rescaling), `PulseInstances`, and the results they use, including `CollisionDimension`, `AliasingCode`,
`DataProcessingCount`, `Pinching`, `DephasingRecord`, `TwoOscillatorLock`, `PhaseSlipPeriod`, `RecurrenceDepth`,
`MonogamyCHSH`, `TsirelsonBound`, `RecordCopy`, `ClockEntropyCost`, `GrainEntropy`, `PrimeClockGap`, `PrimonGas`,
`PrimePulse`, `PrimeGasControl`, `TimeRecordMobius` and `GraphConsensus`.

## The papers

- *Pulses of dimensional expansion and collapse* (submitted to BioSystems, 5 December 2026), the paper this repository accompanies.
  [Read it](https://claude.ai/artifact/Ar3sLAKhKja8cesnB5obju)
- An earlier draft whose material that paper absorbs, kept for the record and not under submission.
  [Why a Warm Living System Requires a Quantum Description](paper/whole-nine-fourths-draft.pdf)
- The formal theory on its own.
  [Records Without a Clock](paper/records-without-a-clock-draft.pdf)
- For more entry points, see the reader tracks for
  [biologists](docs/tracks/BIOLOGISTS.md), [physicists](docs/tracks/PHYSICISTS.md),
  [mathematicians](docs/tracks/MATHEMATICIANS.md) and [sceptics](docs/tracks/SKEPTICS.md),
  the [illustrated guides](docs/README.md#illustrated-guides), and the
  [file-by-file catalogue](docs/CATALOGUE.md).

## Check it yourself

```sh
# Core Lean (needs elan; Lean 4 standard library only)
ELAN_TOOLCHAIN="$(cat lean/mathlib/lean-toolchain)" bash lean/core/verify.sh

# Lean + Mathlib (the first run downloads the Mathlib cache)
(cd lean/mathlib && lake exe cache get && ./verify.sh)

# Rust exact-arithmetic checks
cargo test --release --locked --manifest-path rust/Cargo.toml
```

Each `verify.sh` fails on any `sorry`, `admit`, user-declared axiom or
`native_decide`, and checks that every audited theorem depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Current counts: 265
core theorems, 299 in `Whole/`, 5933 in `Unification/`, and 32 in `Speculative/`
(Orch-OR and other models, kept out of the core and audited separately).

For the snapshot published as [`v2026.12.03e`](https://github.com/todd866/nine-fourths/tree/v2026.12.03e),
the `Whole`, `Unification` and `Audit` libraries and their Mathlib dependencies
were exported with `lean4export`. Two independent kernels, `con-leche` and
`con-ron`, accepted all 708,449 declarations. See the
[reproduction notes](writeups/records-without-a-clock/records.md#proof-index-and-reproduction).

## Status of ω

OpenAI's 24 November 2026 result gives $\omega = 9/4$. Its Lean development
proves the square exponent for division-free circuits computing formal polynomial
identities over every field. We rebuilt the proof at OpenAI commit `3344da5` and
checked that `omega_eq` and `square_exponent` use only the three standard axioms,
with no `sorry`. [OpenAI's formalisation](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md)

The upper bound also has independent proofs.
[Amanov, van den Berg and Zuiddam](https://arxiv.org/abs/2610.30054) ·
[Doğan, Lysikov, Sakabe and Walter](https://arxiv.org/abs/2611.09716)

## Layout

| Folder | Contents |
|---|---|
| `lean/core/` | Core Lean 4 proofs, standard library only |
| `lean/mathlib/` | Lean 4 + Mathlib: `Whole/` (wholes and cuts), `Unification/` (the bridges), `Speculative/` |
| `rust/`, `checks/` | Exact-arithmetic checks in Rust and Python |
| `docs/` | The [catalogue](docs/CATALOGUE.md), premises, bridges, proofs in prose |
| `paper/`, `note/`, `guides/`, `writeups/` | Papers, the short note, guide papers, shorter write-ups |
| `tests/` | The preregistered H1 test pipeline |

## Licence

Code and proofs: MIT. Text: CC BY 4.0.
