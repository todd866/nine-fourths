# Dimensional unification: the working package

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

The smallest form of this lives in its own repository, [`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification):
one theorem and what it assumes, and nothing else. This package is where everything that hangs off it is kept and worked on. It was moved
here on 22 December 2026, whole, so its `Core/` and `Whole` are the longer versions that the rest was built on. It uses nothing but
Mathlib, with no `sorry` and no custom axioms. The assumptions that are left are listed below, and some of them carry a lot.

> **Start here:** [the thought experiments before 1950](docs/THOUGHT_EXPERIMENTS.md) · [the paper](PAPER.md) ·
> [plain-English field guide (PDF)](docs/Dimensional_Unification_Field_Guide.pdf), which covers the chapters too

| Part | What it is |
|---|---|
| [`Whole`](DimensionalUnification/Whole.lean) | The high-dimensional whole: one reversible history of all the prime modes |
| [`Thesis`](DimensionalUnification/Thesis.lean) | One record translates into another exactly when their join is no bigger |
| [`Core/`](DimensionalUnification/Core) | Record, heat, Einstein's equation, in one theorem |
| [`Hangs/`](DimensionalUnification/Hangs) | What derives an assumption of the core, or follows from it |
| [`Chapters/`](Chapters) | Earlier results that the core does not use. Not part of the spine |
| [`domains/`](domains/README.md) | Science modules, built on the chapters |

---

## The Whole, and the Thesis as a Theorem About It

A record and the whole are **one thing**, not two. No high-dimensional layer sits behind the record and drives it. The record is the
whole itself, read at a few of its modes. [`Undivided.lean`](DimensionalUnification/Hangs/Undivided.lean) has one state and no second
system:

- **Nothing is left over.** The finite readings together are the whole, and nothing stands behind them (`undivided`).
- **No one reading is enough.** What it leaves open is as big as the whole (`open_part`).
- **A cut has one spectrum, seen from either side** (`both_sides_share`). So its entropy belongs to the cut, and neither side has it
  first.

A record is made when two modes of the whole beat against each other, and the whole changes with it. Neither mode leads
([`Mutual.lean`](DimensionalUnification/Hangs/Mutual.lean), [`Making.lean`](DimensionalUnification/Hangs/Making.lean)):

- **Each records the other.** Exchange the two modes, and it is the same change of the same state (`both_symm`). Afterwards each
  shows what is read at the other (`each_shows`).
- **The view becomes the record.** Take modes that were made ready to hold a reading, and let them take on what other modes stand at.
  The view of those other modes loses all its interference, and both sides have the weights of the record
  ([`Record`](DimensionalUnification/Hangs/Record.lean): `made`, `holders_hold`). Its entropy goes from `0` to
  `d log N` (`one_record`).
- **No record is free.** If a record shows anything, the whole is no longer what it was (`make_ne`). Yet nothing is lost
  (`norm_make`).
- **A record colours what comes next.** Take a later reading that leaves alone both the record and the way it was made. It has lost
  the interference between the record's alternatives, and nothing more (`next_reading`).
- **The whole never comes back.** Start with it undisturbed, showing nothing at any mode, and let each mode beat with the next, for
  ever. Every record is new (`unending`), and no state comes twice (`unending_never_returns`). That is a before and an after with no
  clock, and only a whole with infinitely many dimensions has room for it (`History.infinite`).

A record is an alignment of phases, which the history below keeps but does not make
([`Record`](DimensionalUnification/Hangs/Record.lean)). If energy is never negative, the primes are the parts,
and then no record is perfect, only as near to it as we like
([`ForwardOnly`](DimensionalUnification/Hangs/ForwardOnly.lean)). So the statement about modes made ready is about a
limit that such a whole comes near and does not reach.

**When is there a record?** This asks for no act and no clock. It asks where in the one state there is a record, and one answer is:
where two modes line up ([`When.lean`](DimensionalUnification/Hangs/When.lean)). What the two carry together depends only on how far one
leads the other (`pair_energy`). In the part of the state where they carry enough for one bit, each holds the record of the other
(`each_holds_the_other`). The undisturbed whole shows no entropy at a mode, because its parts interfere. That one part of it shows a
record in full (`record_in_part`). Lining up is enough, and not needed: any fixed lead gives a record (`any_lead`). So the energy does
not yet do the work that it should. It neither makes the record nor limits what it shows, and here no energy passes. Why we meet that
part of the state, and not the rest, is not shown.

Which modes beat in `Mutual`, and when, is put in by hand, and so is quantum mechanics itself. The change is not yet the history of the whole
described next, which is fixed, and in which no record has a part. The state keeps every alternative, and nothing here says why we meet
one of them.

In [`Whole.lean`](DimensionalUnification/Whole.lean) the whole is one reversible history of infinitely many
oscillators, one for each prime. It never repeats, and it has no clock, position or metric. A record sees a few of its modes, each
to some resolution of `N` steps to a turn. [`WholeJoin.lean`](DimensionalUnification/Hangs/WholeJoin.lean) proves the thesis for
it:

- **Records do not translate.** Two records that see different modes meet every pair of readings, however late in the history
  (`every_pair`). So no rule gives one from the other (`never_translates`).
- **The join is bigger than the records.** Whatever produces two three-dimensional records of different modes has at least `N⁶`
  states (`two_records_need_six`).
- **Nothing finite stands in for the whole.** For every finite system there is a finite record of the whole that it cannot
  reproduce (`no_finite_stand_in`).

[`Thesis.lean`](DimensionalUnification/Thesis.lean) has the exact statement for any system with finitely many states. The *join* of
two records is the set of pairs of readings that occur together, and one record translates into another exactly when the join is no
bigger than the record (`translates_iff_join_card`).

A number of states is not a dimension: one line has room for any number of points, if they may lie as close together as we like.
[`Dimension`](DimensionalUnification/Hangs/Dimension.lean) says it of dimension itself, and counts nothing. Let each phase be **read**
from whatever carries the modes, so that a small change of the carrier is a small change of phase. And let the carrier be compact, so
that states which come ever closer together close in on a state.

- **The whole has no finite dimension.** Nothing of that kind with finitely many dimensions carries it
  (`whole_has_no_finite_dimension`). The bare line of time does, but it is not compact: the history comes back as near as we like to
  where it was, and the line does not (`line_carries`).
- **Dimensions add for independent records.** What carries two records of three primes each, all different, has at least six
  dimensions (`prime_records_need_six`).
- **A line in time winds through many dimensions.** The history of `m` modes is a line, and what it winds through has dimension `m`
  (`history_is_a_line`, `dimH_closure_history`).

These are dimensions of the whole's states, not directions in space.

**Where the third dimension of space is pinned, time stops ticking** ([`Pinned`](DimensionalUnification/Hangs/Pinned.lean)). Take a round
mass with nothing around it, as Schwarzschild found it. Go a small length outward, and the sphere grows by that length times the rate at
which a clock held there ticks (`opens_at_the_rate`). With no mass, space opens fully and every clock ticks alike (`no_mass`). At the
horizon both stop, and the area is still there (`pinned`). The clock there no longer tells one label of the whole's history from another.
Outside, one reading of it leaves a line. At the horizon it leaves the whole, which no finite number of dimensions bounds (`opens_out`),
and near the horizon it leaves nearly that (`nearly_the_whole`). Schwarzschild's solution is taken here, and so is the join between the
label of the history and a clock far away. Why mass pins that dimension is not shown.

The core below can start from the whole and lose nothing. In [`WholeRecord.lean`](DimensionalUnification/Hangs/WholeRecord.lean) a
state of the whole is an amplitude over all the modes at once, and every crossing of the core is a reading of one
(`crossing_from_whole`). Undisturbed, the whole favours no reading, so a record of `d` modes holds `d log N`, whichever modes they
are, and records of different modes add (`undisturbed`, `undisturbed_add`).

That the records of physics see different modes of such a whole is the claim, and is not proved here. Nor is it shown which state
the whole is in at a horizon, or which modes a horizon reads.

---

## The Core, and What Hangs Off It

The core is one theorem, in which each step is about what the step before it defines. It is three files
([`Core/`](DimensionalUnification/Core): `Heat`, `Horizon`, `Chain`) and imports nothing but Mathlib:

1. **Quantum → record.** A reversible copy leaves a diagonal record with the Born weights (`record_is_diagonal`).
2. **Record → heat.** Clearing that record costs at least `kT` times its entropy. Anything paid beyond that is *waste*.
3. **Heat → geometry.** If horizon area counts what crossings register, and the heat through a horizon is the heat of clearing it,
   then **no crossing wastes heat exactly when Einstein's equation holds** (`einstein_iff_nothing_wasted`).

### From prime modes to Einstein's equation

The core takes much of its physics as given. The strongest form so far derives most of that, and starts from prime modes. It is one
theorem, [`Together.Premises.einstein_of_primes`](DimensionalUnification/Hangs/Together.lean), and all that it assumes is in the
second table below:

> Take a registration whose holders are prime modes in one exact phase. It has two holders and three indices. Let its record have
> one direction for each index, be synchronised, and write every phase that its counts pass through. Then the record holds `n^(9/4)`
> registrations, and a metric that it reads has one direction of time and three of space. Now take
> the whole as one wave, and a horizon as a cut of it: one side is seen and the other is not. The most entropy that a view can have is
> `η` times the area of the cut. At every horizon the vacuum leaves the least room under that limit, against a wave that brings the
> energy that crosses, **exactly when** the metric's own curvature obeys Einstein's equation, with one `Λ` and `G = 1/(4ħη)`.

No premise names three, four or `9/4`. The number put in is two: each index passes between two parties. Without the prime modes, the
theorem holds for a record with any number `m ≥ 2` of directions, which then holds `n^(m²/(m+1))` registrations (`Premises.einstein`).
Synchronisation is used for that number only. The part about gravity holds for any record (`Gravity.einstein`).

**Spacetime is not a record.** Nothing is registered at the horizon here, and area is a limit, not a tally
([`Cut`](DimensionalUnification/Hangs/Cut.lean)). The whole wave has no heat and no clock. Those belong to a view of one side of it, whose
entropy changes by energy over temperature, to first order (`Change.first_law`). The limit need not be reached. If a small change of
the wave, in either direction, never leaves less room under it than the vacuum does, then the balance is exact, because a least value
has no slope (`balance_of_least_room`). There can be room to spare throughout (`exists_unreached`). A limit on changes in one direction gives only one side of the equation.

The core tells the same step for a measurer who does keep a record. There each crossing is a limit of finite exchanges whose waste
goes to zero ([`FirstLaw`](DimensionalUnification/Hangs/FirstLaw.lean), `Gravity.reversible`).

![The chain from one wave to Einstein's equation, with what is proved below it and what is still assumed above it](docs/figures/record_to_einstein.png)

The premises hold together. In [`Expanding`](DimensionalUnification/Hangs/Expanding.lean), the record of a registration between the
prime modes 2 and 3 reads a curved, expanding universe with matter everywhere. Einstein's equation holds in it, and heat crosses
every horizon (`primes_hold`). Any record with two or more directions reads such a universe, synchronised or not (`gravity_holds`).

| The core assumes | Now derived in | From |
|---|---|---|
| The second law, and that a record can be cleared with as little waste as we like | `SecondLaw`, `QuasiStatic` | a reversible step on the record and a finite bath, which starts in its thermal state and uncorrelated with the record |
| That a crossing wastes nothing, which is the core's condition for Einstein's equation | `Cut`, `FirstLaw`, to first order | a view in its thermal state, of which the crossing is a small change |
| That a horizon is in its thermal state | `Cut` (`gibbs_of_thermal`) | thermal correlations of what is seen, for finitely many levels |
| Light is focused by curvature; the Bianchi identity | `Focusing`, `Curvature` | any smooth metric |
| Energy is conserved | `Matter` | the wave equation of the matter |
| The temperature of a horizon | `Unruh` | correlations that are an analytic function of the interval alone and have no bound towards the light cone |
| Heat and area carry the same small factor | `AreaCount`, `Together` | the boost and the expansion both vanish at the crossing |
| Three dimensions of space and one of time | `PrimePairs`, `RecordCone`, `Together` | a registration between prime modes in one exact phase, a record with one direction for each of its indices, and an interval for which a full turn of that record is light-like |

**These inputs are still assumed, and removing one is the most valuable thing that can be added:**

| Input | Where | Status |
|---|---|---|
| The energy that crosses a horizon is the energy that the view gains. That is the energy that the boost measures (`energy_through`) | `Cut.Holds`; in the core, `Registers.heat_eq` | assumed. The view has finitely many levels, and is tied to the vacuum below by its temperature only |
| The vacuum leaves the least room under the limit on what a view can hold | `Cut.Holds`; in the core, `Registers.area_counts` | assumed, for a small change of the wave in either direction. The core has a record in its place, whose entropy area counts. In the core it can be put without mentioning area: what a crossing registers is read from the curvature by one linear rule, the same for every observer (`OneRule`). The two are equally strong. It need only hold up to a vanishing share of the area (`WholeCells`). It does not follow from the other rows (`FixedBackground`) |
| The limit adds over the parts of a horizon, is finite on bounded parts and is not zero. No place on a horizon is special, and the limit is one for all horizons | `Capacity` in `AreaCount` | assumed; then it is `η` × area, with one `η`. Its size, and so the strength of gravity, is left free |
| Matter is a scalar field that obeys a wave equation, with any smooth potential | `ScalarField` in `Matter` | assumed; any conserved energy will do (`Together.einstein_iff`) |
| A vacuum's correlations near a horizon are a function of the interval alone, analytic except at time-like separation, and grow without bound towards the light cone. The bath is at a temperature at which they are thermal along the boost, in the sense of the KMS condition | `IsVacuum`, `IsThermal` in `Unruh` | assumed; nothing is asked about the field, its mass or the dimension |
| The record reads one smooth field, over one chart, in units where a tick of its count has interval `−1` | `ReadBy` in `Together` | assumed. This asks exactly for a smooth metric with one direction of time and as many of space as the record has directions (`readBy_iff`). What the record gives is that number |
| Every phase that a registration's own count passes through is written | `S6b.SeparationsShared` | the whole supplies the combinations: one reversible history of all the prime modes, read through distinct primes, visits every combination of windows after every label, at one label for the whole record (`Whole.visits_after`, Kronecker density from the independence of the `log p`), so the visited set shares its separations (`BeatTicks.whole_supplies`). One registration's own beats cannot: read at one `t`, they are locked (`BeatTicks.triangle_not_shared`). A visit registers when `N` modes of the whole outside the record carry at least `E` in their collective mode (premise 20, `Alignment.Registers`); the whole aligns any `N` of them at a visit to every combination after every label, so `BeatTicks.VisitRegisters` holds once `E < N` (`Alignment.visitRegisters`). `E = kT(1 + ln 2)` with `kT = 1` the whole's own mean over a bath of other modes, so `N ≥ 2` (`Threshold.registersB_iff`, `Threshold.registered_sharedB`); named: the bath's mean as `kT` and the excess over it as what transfers |
| Registrations synchronise: a registration's own count separates each direction, without winding | hypothesis `hsync` (`S6b.Separates`, `S6b.NoWinding`) | assumed |
| A registration writes one record; each index of the job is passed between two of the parties, and no two indices between the same two; the record reads each index at some resolution, in full exactly when the index is passed to it; it reads each holder, and merges | `PrimePairs.PrimeRegistration` | assumed |
| Each holder is one prime mode, a different one for each, and the holders share one exact phase at some `t ≠ 0` | `PrimeRegistration.mode`, `.aligned` | assumed; no three primes ever can (`no_triple_aligns`), so with the row above there are **two** holders and **three** indices. The single `t` matters: if each pair of holders may meet at its own `t`, three holders fit (`own_labels_three`) |
| *Reading:* a registration is one event that its holders share, and the record then compares itself with each holder separately, at that holder's own moment | `SharedEvent` | assumed, a reading of two of the programme's premises. It is why the holders share a single `t` above. Three holders that meet only in pairs need three moments (`pairwise_needs_distinct_events`); that this makes three registrations is the reading, not the theorem |
| `S6b`'s readout and that record are two readings of the same job: they merge the same histories, and the readout has one direction for each index | hypothesis `same` of `einstein_of_primes` (`hφ` of `nine_fourths_of_registration`) | assumed; then the count is `n^(9/4)`, and the record reads two indices in full and the third at `n^(1/4)` |
| *Instead of the prime modes:* the count of registrations is `n^(9/4)`, and the record has one time count | hypotheses of `EfficientRecord.shape` | assumed; then two holders, three indices and three directions follow |
| Displacements of the record have an interval, and it is quadratic | `RecordCone.RecordInterval` | assumed (a smooth limit of the record) |
| A full turn of the record is light-like | `RecordInterval.light` | assumed |
| The interval does not tell a phase from its reverse | `RecordInterval.blind` | assumed of the interval; proved of the record (`registers_reverse`) |

`Premises` also fixes what can always be had: `n > 1`, a primitive root of unity to label the phases of each direction, and two scales,
`ħ` and the strength `κ` of each boost. Any positive scales will do.

The rows named `S6b` belong to [`IsotropyFromSync`](DimensionalUnification/Hangs/IsotropyFromSync.lean), which gives `9/4` from three
directions without a clock, a metric or a position. `S6b.witness` shows that its assumptions hold together at every scale `n = s⁴`.

**Rule.** The core never imports what hangs off it. A result may hang if it derives one of the inputs above or follows from the
theorem. So far, in [`Hangs/`](DimensionalUnification/Hangs):

- `IsotropyFromSync`: a synchronised record that writes every phase its counts pass through writes every combination of phases. So a
  job with three indices has `n^(9/4)` registrations.
- `RecordCone`: the horizon's light cone comes from the record. Take an interval that sees no more than the record does, and for which
  a full turn is light-like. It has one time direction and one space direction for each phase direction (`interval_eq`), and in ticks
  it is Minkowski's **exactly when the record is synchronised** (`minkowski_iff`). `einstein_of_record` then joins the two halves: a
  synchronised record with three directions that shares its separations has `V = n^(9/4)`, and with the core's inputs no light-like
  crossing wastes heat exactly when Einstein's equation holds for the record's own interval.
- `AreaFromSync`: the area of a patch of the record is its number of phase combinations **exactly when the record is synchronised**, given
  three or more directions (`area_counts_iff`). If the record also shares its separations, each combination is a registration
  (`patch_written`). So on such a record, if it is flat, "area counts registrations", "synchronised" and "Minkowski's interval" are
  one condition. That a crossing adds area for what it registers is still assumed.
- `Undivided`: the record and the whole as one state. See the top of this page.
- `CommonMode`: **the infinite whole is lonely, and a mode in common is what links things.** A thing here is a state of the entire whole. Any
  one meets the whole's independent levels less and less (`whole_is_lonely`). What meets many things makes some of them meet each other, so
  it is a mode in common (`must_be_common`). Endlessly many things that stay distinct can each have only a small share in one mode
  (`common_is_weak`). Things with only one mode in common meet by the product of their shares (`meet_eq_product`), and the whole has room for
  any shares (`any_shares`). Read the common mode as spacetime and the share as mass, and that is the form of the product of the masses in
  Newton's law. This is a reading, and there is no energy in it. The whole's history never changes how far two things meet
  (`history_links_nothing`). So a link that forms and holds has to be looked for between parts of one state, and that is not shown.
- `When`: where in the one state there is a record. See the top of this page.
- `Making`, `Mutual`: each of two modes records the other. See the top of this page. `WholeMaking` puts
  `Making` in the terms of the prime modes.
- `Dimension`: how many dimensions the whole has, with nothing counted. See the thesis above.
- `Cut`: a horizon as a cut of a wave, with nothing registered. The unseen side has infinitely many dimensions, and only the view
  is finite. The proofs do not use how many. `WholeCut` below takes the wave from the prime modes. It replaces "area counts what is registered" by a limit that need not
  be reached. As an input this is weaker in form and as strong in effect (`holds_iff`). It is Jacobson's maximal vacuum entanglement
  (2015), put for a limit. `AreaFromSync` above, and `OneRule` and `WholeCells` below, are about the core's version, with a record.
- `FixedBackground`: what the premise "spacetime is read from the whole" does. Without it the geometry is a stage. Every view can still
  be thermal, take in the energy that crosses, and stay under `η × area`, but there is no gravity (`limit_without_gravity`). On one
  geometry the vacuum can leave the least room for one amount of matter only (`one_matter`). With the premise, `WholeReadings` below
  gets gravity.
- `MostHeld`: the limit on a view, worked out from the prime modes. With energy at most `E` the whole has `e^E` states, so the most
  entropy it can hold is its energy (`most_log`). That adds, and never falls when the energy grows, which `WholeReadings` below takes as
  given. It needs the infinite whole: the share that finitely many primes can hold goes to zero (`finite_part_holds_none`). `η × area`
  is this limit at every horizon exactly when Einstein's equation holds, for energy that is never negative (`einstein_iff_most`). That
  a horizon's area is this limit is the premise that spacetime is read from the whole, made exact. Why the whole's unit of energy is
  the horizon's temperature is in `OwnTemperature`.
- `Levels`: the phases that `WholeCut` cuts and the levels that `MostHeld` counts are one description. The level `n` is a wave that winds
  round each prime's phase as often as that prime divides `n`. The one history turns it at the rate `log n`, so that is its energy
  (`level_flow`), and different levels do not overlap (`level_orthonormal`). The limit holds for any view of the levels, also when they
  interfere (`entropy_le_most`), and it is reached (`most_reached`). Taken: the whole's states wind forwards only.
- `Record`: what a record is, how it is made and why it lasts. A record is an alignment of phases: the rest of the whole tells the readings
  apart (`Tells`). Then the view has no interference left and is the record (`record`), and with the weight `ε` out of alignment it is
  within `2 √ε` of it (`view_near`). A reversible turn of the holders makes one from ready holders (`made`), and entropy goes from `0` to
  `d log N` (`one_record`). The whole's own history keeps every alignment (`history_keeps`) and makes none (`history_makes_none`). While
  one holder is left alone, no change to the other modes undoes it (`lasts`), and with energy `E` one can touch only the primes up to
  `e^E` (`lasts_beyond`). Not shown: what makes the holders turn, or that a given record comes to be held out of reach.
- `ForwardOnly`: what follows when energy is never negative. The primes are the parts and `p q` is not one (`parts_are_primes`). No record is
  perfect (`never`), because lowest energies add and so two states never multiply to zero (`no_zero_product`). But for every `δ > 0` some
  state has a view within `δ` of a full record, with entropy within `δ` of `d log N` (`forward_record`). So the exact statements of
  `Record` are about a limit. Taken: states wind forwards only. Not shown: what a given nearness costs in energy.
- `HorizonReach`: what a horizon holds is out of reach. Fix any energy. As the whole comes to its own temperature, which is a horizon's, the
  share of it in which only modes within reach are excited goes to zero (`horizon_out_of_reach`). Away from that temperature the share
  is never zero (`within_pos`). It takes the infinite whole.
- `OwnTemperature`: why those units agree. The whole can hold any amount of energy at one temperature only, its own (`own_temperature`), and
  there it holds its energy as entropy (`holds_its_energy`). A horizon takes in any amount and its temperature does not change. So its
  temperature is the whole's (`anySize_iff`), and Einstein's equation follows with the unit left free (`einstein_iff_most_any_size`).
  Finitely many primes have a thermal state at every temperature and so none of their own (`finite_part_any_heat`). Taken: that a
  horizon is a view of the whole in a thermal state, and takes in any amount.
- `LeastWaste`: how little the whole can waste, and why gravity needs its own temperature. Let the whole be in a thermal state at `β₀` and
  let any amount of heat come in. In large amounts at least the share `1 - 1/β₀` is wasted, whatever the state after (`least_waste`), and
  that share is reached (`least_waste_reached`). It goes to nothing only as `β₀` goes to `1`, the whole's own temperature
  (`as_little_as_we_like`). So at a horizon with any other fixed temperature Einstein's equation leaves no matter to cross
  (`no_matter_away`). Taken: a crossing registers no more than the entropy the whole gains, and crossings come in every size. Not
  shown: that a horizon wastes the least it can.
- `OneRule`: why area, and not something else. Suppose that what a crossing registers is read from the curvature by one linear rule, the
  same for every observer and at every point. There is only one such rule, up to a factor, and it reads the change of area
  (`Rule.eq_focusing`). Then Einstein's equation holds exactly when nothing is wasted (`Reads.einstein_iff_nothing_wasted`). About area
  it needs only one crossing that registers something and adds area, which makes gravity attract. The strength of gravity is left
  free. That a crossing registers what it reads from the curvature is still assumed.
- `WholeReadings`: area and registration, joined in the whole. They are not tied to each other. Each is read off one whole of any
  size: it adds over independent doings, and never falls when the whole's energy grows. A whole has only one such reading, up to a
  factor (`one_reading`), so area counts what is registered, with one constant at every horizon (`OneWhole.area_counts`). For the
  prime modes that one reading is `log n` (`prime_whole`). This is as strong as `area_counts`, not weaker (`of_registers`). Why area is
  a reading of the whole is still assumed.
- `WholeCells`: the core asks more than it needs. If registrations come in whole cells, area cannot count them exactly unless nothing
  crosses (`exact_cells_force_vacuum`). Let area count them up to a vanishing share for large crossings, and Einstein's equation
  still holds **exactly**, if and only if the heat wasted is a vanishing share too (`einstein_iff_waste_vanishes`). Every solution in
  which area does not shrink has such crossings, each a whole number of bits (`exists_nearly`).
- `ThreeSlots`: why the job has three indices. Two holders and one record make three parties, and each index is shared by two of
  them. At `9/4` the record reads the index it does not share at `n^(1/4)`: it keeps a quarter of that index's digits. So a
  direction of the record is not an index of the job. Their numbers agree, and nothing more is claimed.
- `EfficientRecord`: the same shape from the other end. A record with one time count that keeps the pace `n^(9/4)` can only have three
  indices and three directions, and two holders (`shape`). With `ThreeSlots` this means that "two holders" and "`9/4`" are one
  assumption, not two: in a record with one direction for each index, either gives the other.
- `PrimePairs`: why two holders. Two prime modes come back into exact phase, and three never do, because factorisation into primes is
  unique (`no_triple_aligns`). If a holder is one prime mode, a registration in one exact phase has two holders, and then three
  indices and `9/4` follow (`nine_fourths_of_primes`). That a holder is a single prime mode is assumed.
- `PrimeMixtures`: what that assumption is worth. Holders may be mixtures of prime modes, and there are still two, if no mode is shared
  and all meet at one `t`. With a shared mode, separate meetings, or only summed signals in agreement, three fit. Also, if the record
  has no frequency of its own, no index passes between three parties; that it passes between at least two is assumed (`pair_of_beats`).
- `SharedEvent`: when things meet. Three holders that meet in pairs, with no mode in common, need three different moments
  (`pairwise_needs_distinct_events`). In one registration, the moment the holders share and the moments at which each comes back to
  the record are all different (`registration_events`). For the primes 2 and 3 they are `2π/log(3/2)`, `2π/log 2` and `2π/log 3`.
- `Whole`: the high-dimensional whole itself, beside the core: one reversible history of all the prime modes on the infinite torus, never
  repeating (`flow_injective`), with the `log p` independent over ℚ (`log_independent`) and every finite reading dense after every label
  (`dense_reading`, Kronecker by Weyl's proof). So any finite record, read through distinct primes at any resolution, is visited in every
  combination (`visits_after`).
- `WholeCut`: the wave that a horizon cuts (`Cut`) and the state of all the prime modes (`Whole`) are one object. A view and a record
  are two readings of it, and the record is the view without its interference (`view_diag`). Undisturbed, the view has no entropy,
  while a record of the same steps holds `d log N` (`view_holds_nothing`). So that entropy belongs to the writing. Which state is a
  horizon's vacuum is not shown.
- `WholeJoin`, `WholeRecord`: the thesis, proved for the whole, and the core's crossings read off it. See the top of this page.
- `BeatTicks`: where a record's combinations come from. Not from one registration's own beats: read at one label, the three beats of two
  holders and the record are locked, so some combinations are never reached (`triangle_not_shared`). From the whole: its history visits
  every combination at one label, so the visited set shares its separations (`whole_supplies`). Open: that a visit is a registration,
  alignment with enough energy (premise 20, `VisitRegisters`).
- `Alignment`: when a visit registers (premise 20). Take any `N` prime modes the record does not read. After every label, at one label,
  the record is in any combination and those `N` modes are as close to the fold's phase as we like, so their collective mode carries
  more than any `E < N` (`aligned_visit`, from the whole's density). With the named threshold "a visit registers when the collective
  mode carries at least `E`", every combination is registered (`visitRegisters`). Above `E = N` nothing registers, by the triangle
  inequality alone (`never_registers`); at `E = N` only the fold does, for `N ≥ 3` (`edge_registers_iff`). `Threshold` takes `E` from the
  whole: the time average of the collective energy of any bath of other modes is exactly `1` (`bath_mean`, the Haar mean, cross terms
  of distinct primes vanish), read as `kT = 1`; erasing a bit costs `kT ln 2` (`erase_bit`). Read against the supply's whole energy,
  one mode registers at every label (`reject_a`); read against its excess over the bath's mean (named), `E = 1 + ln 2`, so one mode
  never registers and two suffice (`two_le_of_registersB`, `aligned_visit_bath`). At exact alignment away from the fold it is exactly
  `PrimePairs`' two (`exact_registers_two`). Named: the bath's mean as `kT`, the excess as what transfers, the coupling `1/N`.
- `NullEnergy`: horizon area never shrinks, light is focused, and the energy that crosses is never negative, all from entropy being nonnegative.
- `ThoughtExperiments`: the puzzles before 1950, sorted by whether a statement belongs to the system or to its record: the train, the
  twins, the hole, Loschmidt, Zermelo, Maxwell's demon, Szilard, two slits, the EPR pair and Schrödinger's cat. The core theorem
  becomes: Einstein's equation holds exactly when a demon at every horizon breaks even. **[Read the page](docs/THOUGHT_EXPERIMENTS.md)**,
  which also lists what is not covered.
- `Pinned`: where the third dimension is pinned, time stops ticking.
- `ClockRates`: the elevator, the rotating disk and the photon box. Each place keeps its own count, and the whole need not have one.
- `ChainWitness`: the inputs hold together with matter present (dust at one point), so the theorem is not empty.
- `ThermalState`, `SecondLaw`: heat is `kT` times the entropy removed plus `kT` times what is left behind in the bath, exactly. So the
  second law is a theorem about reversible steps. A bit that the drive holds a copy of costs nothing to reset. What the drive cannot
  read costs at least `kT` times its entropy.
- `QuasiStatic`: no finite bath clears a record perfectly, and none does it without waste. Both shortfalls can be made as small as we like.
- `FirstLaw`: why a crossing wastes nothing. To first order, a record in its thermal state takes in energy only as `kT` times the
  entropy it gains (`clausius`). So Einstein's equation needs no condition on waste, and none on the sign of the energy
  (`einstein_iff_absorbed`).
- `Geometry`, `Focusing`, `Curvature`: the curvature of a real metric, the focusing of light, and the Clausius relation for them.
- `Einstein`: the core's theorem for real curvature and finite exchanges. What a crossing wastes is the amount by which Einstein's
  equation fails there (`waste_is_the_defect`).
- `Matter`, `Unruh`, `AreaCount`: conserved energy, the temperature of a horizon, and why the count is area.
- `Together`, `Expanding`: all of it in one theorem, for any number of directions and then from the primes, and a universe in which
  every premise holds.

---

## Chapters: Not Yet Connected

These results are proved, and the core theorem uses none of them. Each stays here until it derives an assumption of the core or
follows from it. Then it moves to `Hangs/`.

| Chapter | What it proves | Possible connection |
|---|---|---|
| `S0` Homogeneous substrate | A finite lossless system has no arrow; an infinite one can | Used on the thought-experiments page (Zermelo) |
| `S1` First fold | A fold makes information, at most `β` times the locked energy | The entropy that a crossing registers |
| `S2` Primes | Prime oscillators align once; the Bost–Connes change at `β = 1` | `PrimePairs`, where two primes meet and three do not |
| `S3` Dimensional thermodynamics | Erasure costs `kT ln 2` a bit; the cheapest translator is as big as the job | The heat step of the core |
| `S4` Reversible programs | Hysteresis needs memory, `2^n` states for `n` latches | None yet |
| `S5` Cross-domain cascade | Records that do not translate need a bigger translator | Its translator theorem is superseded by `Thesis`, which gives the exact size |
| `S6` Emergent spacetime | Stable orbits need `d < 4` | A check inside assumed space, not a derivation |
| `S7` Classification | Which of six kinds of architecture hold every memory, and which have a lossless arrow of time | Comparison only |
| `S8`, `S9`, `S11` | Ensembles, living systems, relaxation of a fold | None yet |
| `S10` Quantum horizon bridge | A `CNOT` leaves a dephased record; area per bit | Overlaps `Core/Chain` |

`Chapters/Capstone.lean` bundles their headline results. It is not the core theorem.

---

## Granular Science Modules (`domains/`: Lean 4 + Rust)

Domain-specific formalizations and pure-`std` numerical evaluators live in [`domains/`](domains/README.md), separate from the spine:

| Science | Lean 4 Bridge | Rust Evaluator | What It Checks |
|---|---|---|---|
| **Neurophysiology** | `Domains/Neurophysiology.lean` | `neurophysiology.rs` | Channel hysteresis (`−70 / −55 mV`), `2^n` bank floor, resting hold (`0` ticks) vs. spike cycle (`2` ticks, `≥ 2 k_B T ln 2`), cortical ingress leverage |
| **Molecular Biology** | `Domains/MolecularBio.lean` | `molecular_bio.rs` | Proofreading error decay (`q^r`), ATP budget ceiling, binary membrane/conformational fold (`I ≤ β L`) |
| **Turbulence & Fluids** | `Domains/TurbulenceFluids.lean` | `turbulence_fluids.rs` | K41 `3 × 3/4 = 9/4` exponent & `d = 3` matching, `Re^{9/4}` monotonicity, subgrid erasure floor |
| **Quantum Chemistry** | `Domains/QuantumChemistry.lean` | `quantum_chemistry.rs` | Unimodal Goldilocks turnover (unique min at `k = m`), coherent transport `ΔH = 0`, room-temp `kJ/mol` scale |
| **Machine Learning** | `Domains/MachineLearning.lean` | `machine_learning.rs` | Finite latent space bridging incompatible projections under budget `P`, exhaustive 2-bit mismatch witness |
| **Criticality & Sloppy Layers** | `Domains/Criticality.lean` | `criticality.rs` | Sloppy FIM compression, Barato–Seifert TUR floor, 2D Ising `ν = 1` divergence ([notes](domains/CRITICALITY_STUDIES.md)) |
| **Quantum Horizon Evaluator** | `S10_QuantumHorizonBridge.lean` | `quantum_horizon.rs` | Exact 4×4 CNOT Stinespring dephasing (`1.0 → 0.5` local purity), `4 ln 2 · ℓ_P²` area/bit |
| **Dark Bulk & Relaxation Arch** | `S11_FoldRelaxationAndPredictions.lean` | `cosmology_dark_bulk.rs` | `R_GL = 1 + δA_dark / δA_EM > 1`, fold–crumple–relaxation arch (`0 → >0 → 0`) |

```bash
lake build Domains
cargo test --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml
```

## Build and Verify

```bash
./verify.sh   # source audit, all three Lean libraries, the axioms of every headline theorem, and the Rust tests
```

`#print axioms` is run on every headline theorem and may show only `[propext, Classical.choice, Quot.sound]`.

## Documents

- **[Anomalies, Testable Predictions & Warrant Audit (`docs/ANOMALIES_AND_PREDICTIONS.md`)](docs/ANOMALIES_AND_PREDICTIONS.md)** — Honest separation of lab-testable predictions (Goldilocks V-curve, silent holds vs. spontaneous collapse heating), ensemble cosmology (`w₀–wₐ` hints vs. `ΛCDM`), and speculative structural lenses (neutrinos, dark matter).
- **[docs/Dimensional_Unification_Field_Guide.pdf](docs/Dimensional_Unification_Field_Guide.pdf)** — 8-page illustrated plain-English Field Guide (HTML source: [docs/field_guide.html](docs/field_guide.html)).
- **[PAPER.md](PAPER.md)** — Full exposition, theorem-to-Lean map, explicit warrant boundaries, and interpretive horizon.
- **[docs/THOUGHT_EXPERIMENTS.md](docs/THOUGHT_EXPERIMENTS.md)** — Thought experiments before 1950, sorted into system and record.
- **[DISCOVERIES.md](DISCOVERIES.md)** — Scrap ledger of pruned discoveries and satellite results retained in `todd866/nine-fourths`.
- **[ROADMAP.md](ROADMAP.md)** — Completed milestones (`S0`–`S10`, `Domains`, Rust) and next high-value physics proofs.

## Companion Repositories

- [`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification) — The smallest form of this: one theorem and what it assumes.
- [This repository](../../README.md) — Full research repo (`WholeField.lean`, `RecordDimension`, `OmegaNetworks`, `Program`, and the *BioSystems* paper).
- [`todd866/coherence-time-biosystems`](https://github.com/todd866/coherence-time-biosystems) — Biological oscillator assemblies and registration rate bounds.
- [`todd866/42`](https://github.com/todd866/42) — Low-dimensional game theory, ethics, and social structure above the physics spine.
- [`todd866/deep-thought`](https://github.com/todd866/deep-thought) — High-dimensional topology of local laws and global obstructions.
