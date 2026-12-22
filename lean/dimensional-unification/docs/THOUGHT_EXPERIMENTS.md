# Thought experiments before 1950

The thesis separates a **record**, which is low-dimensional, from the **system** that produces it, which is not. Most of the
famous puzzles of physics before 1950 come from taking a statement that is true of one and applying it to the other. This page sorts
them. For each one it says what the system is, what the record is, and which of the two the puzzling statement belongs to.

The theorems are in [`ThoughtExperiments.lean`](../DimensionalUnification/Hangs/ThoughtExperiments.lean) and
[`ClockRates.lean`](../DimensionalUnification/Hangs/ClockRates.lean) unless another file is named. They use the core's own definitions (`copy`, `Crossing`, `Registers`) and the interval of
[`RecordCone`](../DimensionalUnification/Hangs/RecordCone.lean). Most of the mathematics is old. The claim of
this page is that one distinction, applied the same way each time, sorts them.

## Einstein: where he drew the line, and where he did not

**Rods and clocks: not drawn, and he said so.** Special relativity defines time as what clocks read, and leaves the clock
unexplained. In 1949 he called this inconsistent: "strictly speaking measuring rods and clocks would have to be represented as
solutions of the basic equations […], not, as it were, as theoretically self-sufficient entities". He allowed it "with the
obligation, however, of eliminating it at a later stage of the theory" ([1], quoted in [2]).

`RecordCone` pays part of that debt. The clock is the record's own count and the rods are its own phases. An interval that sees no
more than the record does then has one time direction, and it is Minkowski's in ticks exactly when the record is synchronised
(`interval_eq`, `minkowski_iff`). Two things are still assumed there: that there is an interval and it is quadratic, and that a full
turn is light-like.

**The hole: drawn, after two years.** In 1913 he took the points of the manifold to be real, and concluded that generally
covariant equations could not determine the field. Around New Year 1916 he took it back, in letters to Ehrenfest and Besso: "Nothing is physically real but the totality of
space-time point coincidences" ([3], quoted in [4]). Points belong to the description of the system. Coincidences are what gets
recorded. The theorem is `same_coincidences_iff_relabel`: two systems give the same coincidences, each as often, exactly when one is
the other with its points relabelled.

**The pair: not drawn.** Einstein, Podolsky and Rosen gave this test: "If, without in any way disturbing a system, we can predict
with certainty (i.e., with probability equal to unity) the value of a physical quantity, then there exists an element of reality
corresponding to that quantity" ([5], quoted in [6]). They then placed that element in the distant particle. The certainty is real,
but it is the pair's. The pair is certain in every basis (`pair_every_basis`), each side's record holds nothing (`pair_side`), and
nothing done on one side, reading included, changes the record on the other (`record_unmoved`).

## The list

### Relativity

| Experiment | The system | The record | What belongs to which | Lean |
|---|---|---|---|---|
| Train, 1905 | the displacement between two events, with its interval | the order that one clock gives them | Order is shared by all clocks inside the light cone. Outside it, some clock calls the two events simultaneous. | `order_shared`, `simultaneous_iff` |
| Light clock | the interval | a count | A full turn is light-like, so the count fixes the scale of the phases. | `RecordCone.interval_eq` (light-like turn assumed) |
| Twins, 1911 | the two meetings | the count each twin carries | A count belongs to the path that made it. The bent path has fewer, and equality means it was not bent. | `twins` |
| Hole, 1913–15 | points | coincidences | See above. | `same_coincidences_iff_relabel` |
| Elevator, 1907 | the two held clocks together | the count of each | They agree on every "now", and the higher one still counts more, by the factor `1 + g h`. That gravity looks like this nearby is assumed. | `elevator_now`, `elevator_rate` |
| Rotating disk, 1912–16 | the disk | the clock and the ruler at each place on it | Rim clocks count less and rim rulers measure a longer rim. "Now", passed round the rim, does not close. The disk has a clock at each place and none for the whole. | `disk_clock`, `disk_ruler`, `disk_now_does_not_close` |
| Newton's bucket, 1687; Mach, 1883 | the water, and for Mach all other matter too | the shape of the water | In part. The disk's own records show that it turns, with nothing outside consulted, which is Newton's side. Whether distant matter sets what counts as not turning is not addressed. | `disk_now_does_not_close` |

### Heat

| Experiment | The system | The record | What belongs to which | Lean |
|---|---|---|---|---|
| Laplace's demon, 1814 | the whole state | a reading of it | The state fixes its future. A reading fixes the next reading exactly when the two together are no bigger than the first. | `Thesis.translates_iff_join_card`, with the next reading as the second record |
| Maxwell's demon, 1867 | the gas | what the demon has written | The demon's best gain is its record's waste with a minus sign, so it is never positive. | `gain_eq`, `gain_nonpos` |
| Loschmidt, 1876 | a reversible law | a one-way law | A record with finitely many readings and a law of its own runs both ways. With infinitely many, a reversible system can give it a one-way law. | `own_law_reversible`, `one_way_law` |
| Zermelo, 1896 | a finite system, which returns | anything written in it, which returns too | A permanent record needs a system that is not finite. | `returns`, `S0.finite_injective_whole_no_arrow` |
| Szilard, 1929 | one molecule | one bit | Clearing `n` equally likely readings costs at least `kT ln n`. | `szilard` |
| Gibbs's paradox, 1875 | molecules with labels | a count of molecules | Relabelling changes nothing recorded. The entropy of mixing is not derived. | in part, by `same_coincidences_iff_relabel` |

`gain` takes the work a record is worth to be `kT` times its entropy, which is Szilard's bound.

The demon also gives the plainest statement of the core theorem. If horizon area counts what crossings register, then **Einstein's
equation holds exactly when a demon at every horizon breaks even** (`einstein_iff_demon_breaks_even`).

### Quantum

| Experiment | The system | The record | What belongs to which | Lean |
|---|---|---|---|---|
| Two slits, 1927 | amplitudes over both paths | which path, if anything holds it | Two paths interfere by exactly as much as the record fails to tell them apart. With no record, amplitudes add. With a full one, weights add. | `onScreen_eq`, `unrecorded_adds_amplitudes`, `recorded_adds_weights` |
| Bohr and Einstein's recoiling slit, 1927 | particle and slit together | the slit's recoil | The same theorem. The slit is the record, whether or not anyone looks at it. | `onScreen_eq` |
| Heisenberg's microscope, 1927 | electron and photon together | the scattered photon | The same theorem for the loss of fringes. The size of the kick is not derived. | `onScreen_eq` |
| Photon box, 1930 | box, clock and scale together | the scale's reading | Einstein left the scale out of the system. Put it in, and its height is uncertain, so its clock's rate is too, and `ħ ≤ ΔE ΔT` returns. This is Bohr's reply. The change of rate is `elevator_rate`. | `photon_box` |
| Von Neumann's chain, 1932 | the whole chain | any one link | Every reader has the same weights and no two disagree, so where the cut is placed does not matter. | `reader_weight`, `readers_agree` |
| Einstein, Podolsky, Rosen, 1935 | the pair | each side's reading | See above. | `pair_every_basis`, `pair_side`, `record_unmoved` |
| Schrödinger's cat, 1935 | atom, counter and cat | the cat | The superposition is the whole's. The cat is one more reader, and its own record has weights and no superposition. | `reader_weight`, `Chain.record_is_diagonal` |

## What this does not do

- **It does not say which reading is written.** Every quantum theorem here gives weights. That one reading occurs, and not all of them,
  is not derived.
- **The system behind a quantum record is not a longer list of readings.** `Thesis.lean` counts readings of one finite set of
  states. For the pair that picture is the wrong kind. If each side's readings were fixed in advance, whatever the other side
  measures, they would obey the bound of 2 in Bell's test, and the pair reaches `2√2`. Both are proved in nine-fourths
  ([`TsirelsonBridge`](https://github.com/todd866/nine-fourths/blob/main/lean/mathlib/Unification/TsirelsonBridge.lean):
  `classical_chsh_average_le`, `bell_chsh_eq`). This is Bell's result of 1964, and it is the one place on this page where the earlier
  experiments are not enough.
- **It does not derive the uncertainty of the scale.** `photon_box` assumes `ħ ≤ Δq Δp` for the scale and gets the relation for energy
  and time from it.
- **It adds no input and removes none** from the table in the [README](../README.md).

## Sources

1. A. Einstein, "Autobiographical Notes", in P. A. Schilpp (ed.), *Albert Einstein: Philosopher-Scientist* (1949), p. 59.
2. [But One Must Not Legalize the Mentioned Sin](https://philsci-archive.pitt.edu/10922/4/But_One_Must_Not_Legalize_the_Mentioned_Sin.pdf), PhilSci-Archive 10922.
3. Einstein to Ehrenfest, 26 December 1915, and to Besso, 3 January 1916, *Collected Papers* vol. 8, docs. 173 and 178. In print: "The Foundation of the General Theory of Relativity" (1916), §3.
4. [arXiv:1504.03989](https://arxiv.org/abs/1504.03989). See also the Stanford Encyclopedia on [the hole argument](https://plato.stanford.edu/entries/spacetime-holearg/).
5. A. Einstein, B. Podolsky and N. Rosen (1935), p. 777.
6. Stanford Encyclopedia, [The Einstein-Podolsky-Rosen Argument in Quantum Theory](https://plato.stanford.edu/entries/qt-epr/).

The quotations were checked against 2, 4 and 6, not against the originals.
