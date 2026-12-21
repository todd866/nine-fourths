# Folding time as registrations, counted and then priced

[FOLD_RULES.md](FOLD_RULES.md) says what a fold costs: the rank of its rule set,
and -- once a collapse is priced by the states it merges -- the price of each
registration in it. This page takes both to measured folding rates, writes down
what each predicts before looking, and reports what came back, including the
predictions that failed and the comparisons the model does not win. Five models
were tried in order, each less of a shortcut than the last; the fifth is the one
that survives a held-out test, by about 0.05 of R² on random splits. Held out by
structural class it gains on α and on β and loses as much on α+β.

Tools: [rulerank.py](../tools/folding/rulerank.py) builds the rules from a
structure; [compare.py](../tools/folding/compare.py) puts them against published
rates. Our measurements of the structures are in
[docs/data/folding_depth.csv](data/folding_depth.csv).

## The quantity the ontology picks out

Time is the count of registrations. A fold's total count is its rank -- and that
saturates. A folded protein's contacts take away every rotatable mode, so `rank`
is within a few of `modes` for every chain measured here, which makes it a
function of length and nothing else. The total is not the interesting number.

What the ontology says next is that registrations are not free to happen at
once. Two contacts whose rules share a mode cannot register simultaneously;
contacts with disjoint supports can. A contact's support is an interval along
the chain, so:

> **depth** = the largest number of *independent* contacts whose intervals all
> cover one bond.

That is how many registrations the fold must make **in sequence**, whatever else
happens in parallel. The independence filter is the part that belongs to this
ontology and to nothing else: a contact the others already force registers
nothing (`cost_insert_of_mem`), so it is dropped before the counting.

## What was predicted, before the comparison was run

Written down with four structures seen and no rate looked at:

1. `ln kf` falls with depth, for two-state folders.
2. Depth carries information relative contact order does not.
3. `rank` alone predicts little beyond chain length, because it saturates.

And the conditions for being wrong: if 1 fails the registration reading of
folding time is wrong as stated; if 1 holds and 2 fails, depth is a repackaging
of contact order and earns nothing; if 3 fails the saturation argument is wrong
and the model needs rebuilding rather than tuning.

## The data

126 rows of measured folding rates, compiled from the literature by Censoni
and Martínez and published with their 2018 paper, *Prediction of kinetics of
protein folding with non-redundant contact information*, Bioinformatics
34(23):4034-4038
([doi:10.1093/bioinformatics/bty478](https://doi.org/10.1093/bioinformatics/bty478),
data at [github.com/luciano-censoni/sarw-lnkf](https://github.com/luciano-censoni/sarw-lnkf)).
Eight of the rows name a fragment and one (2BLM A) has only Cα atoms in its file, so
117 rows parsed, which are 116 distinct chains. Their table supplies the rates, the
published contact order, the chain length, and the structural-class and two-state
labels; everything else here is measured from the structure by `rulerank.py`, at a
6 Å heavy-atom cutoff with a least separation of 3. Their file is not copied into
this repository: `compare.py` joins the two at the moment of use.

**Ten of the 116 chains are left out, because the table is not clear about them.**
1RA9 A has no rate. 1HRC A is listed twice, as multi-state at `ln kf` 8.5 and as
two-state at 8.0. Four pairs of chains are given one measurement each, the same rate
at the same temperature and pH: 1BF4 A and 1BNZ A, 1EAL A and 2EAL A, 1O6X A and
1PBA A, 1POH A and 2HPR A. Nothing in the table says which of a pair was measured, so
both go, and `compare.py` prints every exclusion with its reason. That leaves 106
chains, 70 of them two-state.

### What this corrects

An earlier version of this page matched the two tables by PDB id and chain and let a
later row overwrite an earlier one. 1HRC A was in it twice, as two identical
two-state rows at 8.0, and sat on both sides of 180 of the 400 random splits quoted
below. The four shared measurements were in it twice as well. So it had 78 two-state
rows where there are 70 chains to use. Every number below that uses a rate has been
run again. A split now also keeps together the chains the table gives one protein
name, here two acylphosphatases and two yeast cytochromes c.

- **In sample, little moved.** Depth and long-range order changed by less than 0.01
  in `r`. The baseline gained: published contact order went from −0.603 to −0.619.
- **Held out at random, the scores fell:** long-range order from 0.478 to 0.451, and
  with the price per registration from 0.512 to 0.497. The gain from the price is
  what it was, about 0.05.
- **Depth no longer loses to long-range order held out.** They tie, 0.449 to 0.451.
- **On the α+β class the price still makes things worse, by slightly more than it
  did:** scored one way on both sets of rows, it took 0.170 off long-range order's R²
  before and takes 0.180 off now.

## What came back

Correlation with `ln kf`, two-state folders, n = 70. Pearson first, Spearman
second.

| Quantity | r | ρ |
| --- | --- | --- |
| **log depth** | **−0.728** | **−0.713** |
| long-range order (contacts past 12 residues, over length) | −0.721 | −0.733 |
| depth | −0.683 | −0.713 |
| relative contact order (as published) | −0.619 | −0.649 |
| absolute contact order, recomputed here | −0.621 | −0.665 |
| log depth, **without** the independence filter | −0.615 | −0.615 |
| rank: the total registrations | −0.220 | −0.401 |
| chain length | −0.215 | −0.417 |

Fits, same set, R²: log depth 0.529, long-range order 0.520, contact order
0.384, log absolute contact order 0.312, every rival together 0.530, every rival
with log depth 0.576.

Partial correlations with `ln kf`, each controlling for the other:

| | r | ρ |
| --- | --- | --- |
| log depth, controlling for contact order | −0.499 | −0.465 |
| contact order, controlling for log depth | −0.131 | −0.160 |
| log depth, controlling for absolute contact order | −0.566 | −0.522 |
| log depth, controlling for long-range order | −0.308 | −0.193 |
| long-range order, controlling for log depth | −0.279 | −0.270 |
| log depth, controlling for its own no-filter version | −0.514 | −0.483 |
| no-filter depth, controlling for log depth | −0.165 | −0.117 |
| chain length, controlling for log depth | +0.071 | +0.068 |

### Reading the table

**Prediction 1 holds.** Folding rate falls with depth, r = −0.73 on 70 two-state
folders.

**Prediction 3 holds.** The total count of registrations predicts almost nothing
(−0.22), no better than length. The ontology's quantity is the ordering of the
registrations, not how many there are.

**Prediction 2 holds against contact order and fails against long-range order.**
Depth beats relative contact order (R² 0.529 against 0.384) and absolute contact
order (0.312), and once depth is in, contact order has almost nothing left
(−0.131). But long-range order -- the count of contacts reaching past twelve
residues, over length -- does as well as depth (0.520 against 0.529), and
the two split the difference when controlled against each other (−0.28 and
−0.31). Depth adds about 0.05 of R² over every rival together. **On this dataset
depth is not a better predictor than the best existing one.**

**The independence filter is what makes depth work.** This is the one part of
the model that comes from the ontology rather than from topology, and it is
doing the work: counting overlaps without dropping the implied contacts gives
R² 0.378 instead of 0.529, and once the filtered depth is in, the unfiltered one
retains −0.17. A contact the others already force really does behave as though
it costs nothing.

## Why no count of registrations can work here

The model above was put twice more, each time with less left out, and both
attempts failed in the same way. The way they failed is worth more than the
correlations.

**Second attempt: the spectrum.** The chain's modes are oscillations, so the
contacts were projected onto the slowest modes of an elastic network and
weighted by compliance, giving `slow_half`: how many registrations it takes to
collect half the compliance the native set ever collects. On two-state folders
it correlates at −0.173, and controlling for long-range order it is −0.046:
nothing. The flaw is plain once stated -- the network was built on the **native**
structure, so the slow motions it finds are the ones the native contacts have
already killed. It asks a question whose answer is built in.

**Third attempt: fold it, recomputing the spectrum as it goes.** Start from the
bare backbone, find the softest mode still alive, register the contact that takes
the most out of that mode, recompute, repeat. This is the model the ontology
actually asks for. It does not run, for a reason that turns out to be the point.

A bare backbone of `n` residues has `3n` coordinates and `n - 1` springs, and it
has exactly `3n - (n - 1)` zero modes -- measured, not assumed: 197 for a
98-residue chain, 303 for a 151-residue one, both exact. Every spring removes
exactly one degree of freedom. That is not a fact about proteins; it is what
"independent constraint" means in a generic system, and `cost_insert_of_notMem`
is the same statement.

So **in this model class every count is length.** The number of registrations to
rigidify, the number to span any subspace, the rank of the native set: each is
fixed by dimension counting and carries no topology. The measurements agree,
every time:

- rank of the native contact set saturates within a few of the mode count;
- registrations needed to span the ten slowest modes: exactly ten, for every
  chain;
- zero modes of the bare backbone: exactly `2n + 1`.

That has a consequence for the ontology, and it is the real result of this page.
Time is the count of registrations -- but if every registration costs the same,
the count is the dimension, and the dimension is the length. A folding rate that
varies by ten orders of magnitude at fixed length cannot come from such a count.
Either the quantity that matters is **which** registrations are made rather than
how many -- the reach -- or **the price of a registration is not constant**.

`depth` is the first of those: counting overlapping intervals is reach wearing a
count's clothing, which is why it ties long-range order so exactly. The second is
untested here, and it is the next model: a collapse that takes away a global
motion, with many residues moving together, should not cost what a local one
costs. That is a statement about Landauer cost per collapse, and nothing in this
repository yet says what it should be.

## Fourth attempt: a price per registration, derived rather than fitted

The section above ends with a demand: if every registration costs the same, the
count is the length, so the price must vary. That price is not free to choose.
The ontology already says what a collapse is -- states that were distinguishable
become one -- so the price of a collapse is the log of how many it merged. For a
harmonic mode of stiffness `k` at temperature `T` the thermal amplitude is
`sqrt(T/k)`, so registering it to resolution `δ` merges `sqrt(T/k)/δ` states and
costs `½ log(T/(k δ²))`. Nothing is fitted; `Unification.CellBio.Folding.CollapsePrice`
proves the consequence:

    totalPrice T δ k = (m/2) · log(T/δ²) − ½ · Σ log kᵢ

The first term counts modes, so it is fixed by chain length -- it is the unit-price
model, and `totalPrice_const` says a count suffices only when every stiffness is
equal. The second term is a log-determinant. **Two chains of the same length
differ only in the log-determinant of their stiffnesses.** That is the quantity to
measure, and it was measured: `price = −½ Σ log λ` over the elastic-network
spectrum (zero modes skipped), `price_mean` the same per mode, `price_spread`
the spread of `log λ`.

### What came back, against what was written down first

Four predictions were written before any price column met a rate
(`PREDICTION.txt`, second block). The result:

| | prediction | measured (two-state, n=70) | verdict |
|---|---|---|---|
| P1 | `price_mean` correlates **negatively** with ln kf, surviving length | **+0.446**; +0.403 controlling for length | **sign is wrong** |
| P2 | total `price` works mostly through length | partial on length +0.152, against +0.403 for `price_mean` | held |
| P3 | `price_mean` carries something CO, ACO, LRO and length do not | −0.345 controlling for all four | held, with the predicted sign |
| P4 | adding `price_mean` to every rival raises R² | 0.530 → 0.586 | held |

P1 failed on sign and the failure is the informative part. Raw, a *softer*
native spectrum goes with *faster* folding. The reason is that the stiffnesses
measured are those of the **native** structure, and native stiffness is how
tightly the finished fold pins a mode: a chain laced with long-range contacts is
stiff, and long-range order is itself one of the two strongest slow-folding signals
in the table (−0.721). So raw `price_mean` is largely reading tightness backwards
through LRO. Control for LRO and it turns over to −0.350, the sign the
derivation asks for.

That diagnosis is not a rescue, it is a specification error, and it can be
stated exactly. The price law needs `k` along the direction a registration is
actually made, at the moment it is made, with `δ` set by chemistry -- not the
native `k` with a fixed `δ`. If `δ` is instead taken to be the native amplitude
itself, `√(T/k)`, the price per mode is constant and the model collapses back
to a count. Using the native spectrum sits between those two readings, which is
precisely why it behaves like a tightness proxy with a weak residual of the
right sign.

The honest summary of this attempt: the derivation is proved and sharp, and the
proxy used to test it is the wrong measurement, in a way the derivation itself
identifies. It still adds 0.06 of R² over every structural rival together, and
`log_depth` controlling for `price_mean` is −0.647 -- the two are near enough to
independent that they are measuring different things.

## Fifth attempt: the price paid along the fold's own path

The specification error above is fixable, and the fix is the model the law
asks for. In torsion space the free chain has no restoring force but a finite
range, so the substrate contributes one unit of stiffness per torsion and each
registered contact adds a spring on its own distance. Walk the contacts in reach
order; before closing each one, read the compliance the chain still has along it,
`gᵀH⁻¹g`, and pay `½ log(gᵀH⁻¹g / δ²)` if that is positive. Then register it and
go on. The inverse is carried by Sherman-Morrison, one rank-one update a step.
Two things fall out of the construction rather than being added to it: the
stiffness is the one the coordinate has **at the moment it is registered**, and a
contact whose compliance has already fallen below tolerance costs nothing --
`cost_insert_of_mem` with a resolution in place of an exact test.

Four predictions again, written before the join (`PREDICTION.txt`, third block):

| | prediction | measured (two-state, n=70) | verdict |
|---|---|---|---|
| Q1 | `walk_price_mean` correlates negatively with ln kf, surviving length | **+0.149**; +0.083 after length | **sign still wrong** |
| Q2 | its residual after contact order, long-range order, absolute contact order and length is negative, \|r\| ≥ 0.2 | **−0.367** | held -- the largest residual on this page |
| Q3 | the total price tracks length; its post-length partial is weaker than the mean's | −0.421 after length, so *stronger* | **failed, and the other way round** |
| Q4 | the path price beats the native spectrum's price | better residual (−0.367 vs −0.345) and better in combination (R² 0.594 vs 0.586); worse alone (0.022 vs 0.199) | mixed |

Q3's failure is the one that teaches something, because it reverses on a second
control. The total path price looks strong after length (−0.421) and then
collapses to **+0.073** once contact order, long-range order and absolute contact
order are also removed: its apparent signal was contact count, which is what
those three already measure. The price **per registration** does the opposite --
it predicts almost nothing alone (R² 0.022) and keeps −0.367 against all four.

That pattern is what `totalPrice_const` describes. The price per registration is
nearly the same for every chain, so on its own it is close to the unit-price
model and predicts about as much as one. What varies is small, and it is
precisely the part no structural count can reach. Two signs of that, and they are
the result of this attempt:

- Adding the price per registration to every structural rival gives R² 0.594,
  where adding depth gives 0.576. The price is the better addition of the two.
- It does not compete with long-range order; it **sharpens** it, from −0.721 alone
  to −0.761 once the price is controlled. The price is absorbing variance that was
  masking it, which is what a cost term should do to a count. Depth it leaves alone,
  at −0.728 and −0.723. An earlier version said it sharpened depth too, from −0.613;
  that figure is depth's correlation over every chain, not over the two-state ones.

The best combination found is every rival, plus depth, plus both prices: R² 0.604
against 0.530 for the rivals alone.

**Against all of that:** by now many quantities have been tried on the same 70
chains, and in-sample R² at that number of attempts is not evidence. So the
held-out test was run before anything else was added.

## The held-out test

`compare.py --holdout 400` fits on two thirds of the two-state chains and scores
the other third against *its own* mean, 400 random splits, and repeats the whole
thing at three seeds. The table is the mean test R², its spread, and the worst
single split (seed 20261218; at the other two, 7 and 99, every mean is within 0.02
and the order is the same, except that depth and long-range order change places):

| model | mean R² | sd | worst |
|---|---|---|---|
| contact order alone | 0.281 | 0.187 | −0.512 |
| **long-range order alone** | **0.451** | 0.134 | −0.043 |
| log depth alone | 0.449 | 0.146 | −0.215 |
| long-range order + log depth | 0.468 | 0.136 | −0.101 |
| **long-range order + path price per registration** | **0.497** | **0.117** | −0.075 |
| long-range order + log depth + path price | 0.477 | 0.128 | −0.076 |
| every structural rival (4 terms) | 0.370 | 0.299 | −3.429 |
| rivals + log depth | 0.382 | 0.255 | −2.078 |
| rivals + log depth + both prices (7 terms) | 0.333 | 0.327 | −2.299 |

Three things come out of it, and they correct the sections above.

**The big in-sample fits are worthless.** Every rival together scores 0.530 in
sample and 0.370 out of it; the seven-term model that reached 0.604 in sample
scores 0.333, well below long-range order alone. Those numbers were overfitting
and are now labelled as such.

**Depth does not beat long-range order.** They tie in sample, R² 0.529 against
0.520, and they tie out of it: 0.449, 0.456 and 0.460 at the three seeds against
0.451, 0.448 and 0.457. The claim this page made -- that depth explains why
long-range contacts govern folding rate, rather than beating them -- survives, and
the stronger reading does not.

**The price per registration is the addition that helps most.** Added to
long-range order it gives the best held-out score of anything tried, 0.497,
0.494 and 0.509 at the three seeds against 0.451, 0.448 and 0.457 for long-range
order alone, with the smallest spread in the table (0.117). It beats adding depth
(0.468). The native spectrum's price per mode, from the fourth attempt, is close
behind (0.492, 0.490 and 0.497). The three seeds split the same 70 chains, so their
agreement is not evidence about other proteins. Its fitted coefficient is
**−15.8**, the sign the derivation asks for: a fold that pays more per
registration folds slower. And the quantity itself ranges over only 1.01 to 1.45
nats with a standard deviation of 0.076 -- so the price per registration really is
nearly constant, as `totalPrice_const` says, and the whole of its contribution
comes from the small part that varies.

The honest model to carry forward is therefore two terms, not seven:

    ln kf ≈ 32.5 − 4.41 · (long-range order) − 15.8 · (price per registration)

## Sixth attempt: what pays for the registration, and so how long it waits

Everything above prices a registration and says nothing about when the price is
paid. A coordinate does not pay for itself: the waves arriving from the
oscillators around it do, and they arrive at different amplitudes and different
frequencies. Mode `i` delivers `aᵢ (uᵢ ⬝ g)`, so the spread `σ² = Σ aᵢ² (uᵢ ⬝ g)²`
fixes the chance an attempt lands inside `δ` and the arriving speed
`v = Σ aᵢ² ωᵢ² (uᵢ ⬝ g)²` fixes how often attempts come.
`Unification.CellBio.Folding.WaitTime` proves what follows: the waiting time is
`(σ/δ)·(σ/√v)`, the spread enters **squared** (a floppy coordinate merges more
states *and* attempts more slowly), and -- because a fold's time is the sum of its
registrations' waits -- that sum lies between the dearest single wait and the step
count times it. In logs that bracket is `log_total_sub_log_sup_le_log_card`, which
pins the bound to an attained maximum: **a fold's time is its slowest
registration's time, give or take `log` of how many there are.** The plain
`log_total_sub_log_max_le_log_card` takes *any* upper bound, so on its own it says
nothing about the dearest registration.

With thermal amplitudes and unit masses `v = T‖g‖²`, so the per-step log wait is
`log(compliance) − log δ − ½ log T − log‖g‖`, which is what `rulerank.py`
accumulates; at the `T = 1` these runs use the `log T` term drops out.
Four predictions, written before the join (`PREDICTION.txt`, fourth block):

| | prediction | measured (two-state, n=70) | verdict |
|---|---|---|---|
| W1 | ln kf correlates negatively with `wait_total` | −0.142, and `wait_max` −0.350 | held, barely |
| W2 | the slope of ln kf on −`wait_total` is 1, nothing free to set it | **0.953 ± 0.806** | not falsified -- and not evidence either, see below |
| W3 | `wait_max` beats `wait_mean`, because a sum of exponentials is its largest term | \|r\| 0.350 against **0.713** | **failed** |
| W4 | `wait_total` beats the price per registration and depth, held out | −0.099 held out, against 0.497 and 0.449 | **failed** |

**The slope is the interesting number and it is not the good news it looks
like.** 0.953 against a predicted 1 is the first parameter-free number this
programme has put against an experiment, and it is not refuted. But the error on
it is ±0.806, so the measurement is equally consistent with 0.2 and with 1.7,
and -- the real objection -- ln kf spans 15.4 nats across these chains while the
waiting time spans only 3.3. A slope of 1 on a predictor with a fifth of the
range cannot produce the rates, whatever its sign. Held out, `wait_total` alone
scores **−0.099**: worse than the tested chains' own mean.

**W3's failure says where the fault is.** The mean log wait correlates at
**+0.713** -- about as strong as depth and long-range order, and with the wrong
sign, the same inversion `price_mean` had: it is reading native softness, which
tracks long-range order. The dearest wait carries the derived sign (−0.350) and no
variance (held-out R² −0.013). Neither carries anything beyond structure:
controlling for contact order, long-range order, absolute contact order and
length leaves `wait_total` at +0.154 and `wait_max` at +0.036.

The fault is locatable, and it is the assumption the module labels as one.
Thermal amplitudes, `aᵢ = √(T/kᵢ)`, make every mode deliver the same kinetic
energy, so `v = T‖g‖²` -- **the stiffnesses cancel out of the arriving speed
entirely.** All the structure then sits in `σ` and the attempt frequency is the
same for every chain up to a norm. That is why the predicted range came out five
times too small: the model has no way for one chain's oscillators to deliver
their amplitude faster than another's. The general form in `WaitTime` keeps the
mode structure in both terms; it is the thermal choice that flattens it, and that
choice is a bath assumption rather than anything the ontology asks for.

So the next step is not another structural quantity. It is what sets the
amplitudes when there is no bath -- which is the `oscillator-logic` branch's
question (a prime-rooted spectrum, amplitudes fixed by the substrate rather than
by a temperature), not a question a contact map can answer. Until that is
answered this page should say, and now does, that **the registration picture
prices a fold but does not yet time one.**

The best held-out model is unchanged by this attempt: long-range order plus the
price per registration, 0.497. Adding the waiting time to long-range order gives
0.453, against 0.451 for long-range order alone -- nothing.

## Seventh attempt: the alignment law, borrowed from the BioSystems draft

The waiting time above failed because thermal amplitudes gave every chain the
same attempt frequency. The R1 draft of the BioSystems paper (Appendix C.1)
contains the law that does not. **It is not machine-checked here**: the draft is
not on this branch -- it lives at `docs/papers/pulse-r1/` on `main`, and an earlier
version of this page linked a path that does not exist from here -- and no Lean
module in this repository states the exact fraction `(η/π)^(M−1)`. The nearest,
`Unification.AlignmentRare.alignment_fraction_exponential`, proves an exponential
*upper bound* on the upper density of alignment, which is a different statement.
Treat what follows as borrowed and checked by its own author, not as a theorem of
this repository:

> Take `M` uncoupled rhythms running at the prime rates `log p`, from any
> phases. The long-run fraction of the evolution parameter during which every
> rhythm lies within an angle `η ≤ π` of a chosen reference is exactly
> `(η/π)^(M−1)`. If a registration needs that alignment to last a dwell `D`, the
> mean interval between registrations is at least `D (π/η)^(M−1)`.

That is both of the things that differ between oscillators: how many must agree,
and -- through `η` -- how hard each one's wave lands on the coordinate in
question. `Unification.JointPeriod` is the discrete form of the same fact, but it must be
quoted with its hypothesis: `jointPeriod n` is the **least common multiple** of
`1 … n`, not the product of the periods, and `jointPeriod_ge` is
`7 ≤ n → 2^n ≤ jointPeriod n` (Nair 1982). The bound is **false** below that --
at `n = 1, 2, 3, 4` and again at `n = 6`, where `lcm(1..6) = 60 < 64 = 2^6` -- so
five of its first six cases fail. An earlier version of this page, and of
`rulerank.py`'s comments, asserted `2^n ≤ jointPeriod n` flat and called it "the
product of their periods"; both were wrong. What survives is the asymptotic
statement, which is what the argument uses: adding clocks multiplies the wait
rather than adding to it, and that is the only mechanism on offer with enough
range to make ten orders of magnitude of folding rate.

Measured along the same walk. At each step, the rhythms that must agree are the
degrees of freedom still free inside the contact's own support, counted by
`stiffness · Σ_{j ∈ support} (H⁻¹)_{jj}`. That is a *regularised* count, not an
exact one: with `H = k·I + Σ ggᵀ` a singly-registered unit direction still
contributes `1/2` rather than `0`, so the trace overstates how much is free, and
this is the `M` the alignment law is fed. The angle is the resolution turned into a phase, `δ/‖g‖`,
since `x = g ⬝ θ`. So the per-step wait is `(M − 1) · log(π‖g‖/δ)`, and
`WaitTime` says the fold's own wait is dominated by the largest term.

| | prediction | measured (two-state, n=70) | verdict |
|---|---|---|---|
| A1 | ln kf falls with the clocks to align | −0.464 at the rate-limiting step, −0.675 averaged, −0.341 at the worst step | **held, all four columns** |
| A2 | slope at least `log 2` = 0.693 per clock, since `2^n` is a *lower* bound on the joint period -- which holds only for `n ≥ 7`, so the floor applies only to steps aligning at least seven clocks | **0.145 ± 0.034** per clock; 0.040 for the worst step; **0.005 ± 0.002** against a predicted 1 for the law's own wait | **failed, by 5× to 200×** |
| A3 | the worst step over-predicts and should do worse than the rate-limiting one | −0.341 against −0.464, and its residual after the rivals is +0.038 against −0.148 | held |
| A4 | it beats or adds to long-range order, held out | 0.050 alone; long-range order **+** it scores 0.398 against 0.451 for long-range order alone | **failed** |

A5 was written before the join, off the smoke test alone, saying A2 was already
dead on magnitude and that the failure would be the informative part. It is, and
now it has a number.

**The direction is right four times out of four and the magnitude is wrong in
one direction every time.** Spelled out: at `log 2` a clock, the alignment at the
rate-limiting step would need 38 nats of rate range, the worst step 166, and the
alignment law's own wait 1880 -- against the 15.4 nats the rates actually span.
The fitted slope is a fifth of the free-rhythm floor (0.145 against 0.693), a
seventeenth at the worst step, and a two-hundredth for the law proper.

That ratio is the result of this attempt, and it is a measurement rather than an
excuse. **A protein pays about a fifth of what a free rhythm would pay per
clock**, so folding is not rhythms waiting to come into alignment. It is the
other theorem in the same appendix: for coupling `K` and detuning `Δω`, the slip
period is `2π/√((Δω)² − 4K²)`, and **below the locking threshold the relative
phase is stationary** -- a coupled registration does not wait for an alignment,
it locks. The free-rhythm law bounds the time from above; real folding sits far
under that bound, and how far under is a measurement of the coupling. Nothing in
this family adds anything to the structural predictors held out, and the best
model remains long-range order plus the price per registration at 0.497.

So the next model is `Unification.PhaseSlipPeriod` with `K > 0`, not another
count: what a contact must do is drive its own relation below threshold, and the
rate-limiting step is the relation that sits closest to threshold from above.
That is a quantity about couplings, which this walk does not yet carry.

## The price is a heat, and the entropy it charges has been measured

[`FoldHeat.lean`](../lean/mathlib/Unification/CellBio/Folding/FoldHeat.lean) ties
the price to `Unification.Landauer`: the price of a collapse **is** the Shannon
entropy of what it merged (`price_card_eq_shannonEntropy_uniform`), and the second
law already charges `k_B T` times an entropy. So, **given a floor for each mode**,
a fold of total price `P` exports at least `k_B T P`; a register that must be
cleared before it registers again pays that over the cycle; and a contact the
others already force has a floor of zero -- which is not the same as being free,
since `0 ≤ heat` is what remains. No new physical assumption: the only physical
*law* in play is `Landauer.ThermodynamicProcess.second_law`.

That makes the right-hand side checkable, because the entropy a chain loses on
folding has been measured. A registration is charged only when its compliance
still exceeds `δ²`, so the walk's price at resolution `δ` is exactly

    price(δ) = Σ over {cᵢ > δ²} of (1/2) log(cᵢ / δ²)

over the compliance sequence the walk meets. That sequence does not depend on `δ`
-- every contact updates the Hessian whether or not it is charged for -- so one
run fixes the price at every resolution. Holding the charged set fixed gives the
affine law

    price / residue = A − (registrations / residue) · log δ

which is exact only until a compliance crosses `δ²`, and so must not be used to
carry one resolution's price to a distant one: an earlier version of this section
did exactly that, extrapolating from `δ = 0.5 Å` to `δ ≈ 1 Å` -- `δ²` from 0.25 to
about 0.9 -- and so reported a resolution about 6% too small. The numbers below
are solved from the compliance sequences instead. The measured number, quoted
exactly:

> "For ubiquitin, the total change in entropy is `T ΔS_Total` = 1.4 kcal·mol⁻¹ per
> residue at 300 K with only 20% from the loss of side-chain entropy."
> -- Baxa, Haruta, Freed and Sosnick, *Loss of conformational entropy in protein
> folding calculated using realistic ensembles and its implications for NMR-based
> calculations*, PNAS 111(43):15396-15401 (2014), PMID 25313044, PMCID PMC4217416.

`RT` at 300 K is 0.5961 kcal/mol, so that is **2.35 nats per residue**, of which
the 80% they report as *not* side chain is **1.88 nats per residue**. Identifying
that remainder with the backbone is our inference, not their sentence; it is the
part this model can speak for, since the walk is over backbone torsions only.
[`tools/folding/foldheat.py`](../tools/folding/foldheat.py) does the comparison
over all 116 chains with a structure. No rate enters, so the chains left out of the
comparison with rates are in it:

| | over the 116 chains |
|---|---|
| price per residue (nats), at δ = 0.5 Å | median 4.48, sd 0.44, range 2.85–5.24 |
| paid registrations per residue, at δ = 0.5 Å | median 3.96, sd 0.58, range 2.10–5.30 |
| **δ each chain implies, against the backbone part** | **median 1.02 Å, sd 0.05, range 0.78–1.07** |
| δ each chain implies, against the total | median 0.87 Å, sd 0.05, range 0.64–0.93 |

(The affine estimate, which is what extrapolating would give, reads 0.96 Å and
0.86 Å. It is a lower bound here: raising `δ` drops registrations out of the
charged set, and a dropped registration was contributing a non-negative amount.)

**The result is the spread, not the centre.** That a resolution exists which makes
the registrations account for the measured entropy is arithmetic; that it is
close to **the same resolution for every chain** -- a median of 1.02 Å, 97 of the
116 chains within 0.05 Å of it, across proteins from 20 to 524 residues -- is not.
Nothing was fitted to a folding rate, and `δ = 0.5 Å`, the resolution the run used,
was chosen before any of this.

**The centre, though, is not a prediction.** The walk's compliances are computed at
unit stiffness and unit thermal energy, in the ångström units the contact gradients
carry; compliance scales as `T/k`, so the implied resolution scales as `√(T/k)`,
and fixing that substrate amplitude at 1 is what puts the answer near an ångström
at all. It is an input. Worse for any claim of a free test: the price per charged
registration lies in [0.99, 1.45] nats across every chain, and the target per charged
registration in [0.35, 0.90], so the exponent that maps `δ = 0.5 Å` to the answer
is of order one whatever the data, and the result is pinned within roughly a factor
of two of the starting resolution by construction. It could not have come out at
10⁻⁶ Å or at 100 Å, and an earlier version of this section said it could.

So the one heat law of the draft's Appendix D has a third instance, and it is the
instance where the right-hand side can be computed from a structure: `k_B T ×`
registrations, with the registrations counted from the native contacts and the
price per registration fixed by one resolution, which comes out near an ångström
for every chain in the set.

**Where this could still be wrong.** Three assumptions sit under the comparison
before any of its arithmetic. It sets the price *equal* to the measured entropy,
which assumes the floor is **attained**; `FoldHeat` proves only `k_B T P ≤ heat`,
and says outright that nothing there shows a fold comes close to it. It treats the
price as the entropy, which holds for blocks of **equally likely** states; off that
case `shannonEntropy_le_log_card` runs the other way, so the price is an upper
bound on the entropy and the slack is absorbed into `δ`. And no heat was measured
anywhere here: what was measured is an entropy, and `k_B T` times it.

Then the data. Baxa et al. report ubiquitin, from molecular dynamics of a native
and a denatured ensemble, and say their analysis "exhibits mixed agreement with
prior studies"; using their per-residue figure for 116 chains assumes it transfers,
and no calorimetry is cited for it. The 80/20 split is theirs; reading the 80% as
backbone is ours. That a native contact is held to about an ångström is a
plausibility check on the answer, not a measurement cited against it -- and it
cannot be cited as independent support at all, since the ångström is what the
inversion of the Baxa number produced. And the low spread in the implied `δ` partly
follows from the price per residue and the registrations per residue each being
tightly distributed to begin with, so the honest claim is that the price law gets
the per-residue scale right with one constant -- not that there are 116
independent confirmations of it.

## The two legs want different resolutions

The price has been asked to do two things: improve the prediction of folding rates
out of sample, and account for the measured conformational entropy. Both were
reported at `δ = 0.5 Å`, which was chosen before any of this and never varied. With
the compliance sequences in hand the price can be recomputed at any resolution
without rerunning anything, so the obvious check is whether either result depends
on that choice. One does.

Held-out mean R², two-state chains, 400 splits at seed 1 (47 fitted, 23 tested).
The baselines carry no price term and so do not move with `δ`: long-range order
alone 0.460, long-range order with the mean clock count 0.433, every structural
rival 0.371, and with log depth 0.391.
[`tools/folding/pricedecomp.py`](../tools/folding/pricedecomp.py) prints this table.

| δ (Å) | LRO + clocks + price per registration | rivals + price per registration |
|---|---|---|
| 0.2–0.4 | 0.475 | 0.421 |
| 0.5 | 0.476 | 0.423 |
| 0.6 | 0.468 | 0.415 |
| 0.7 | 0.458 | 0.403 |
| 0.8 | 0.424 | 0.365 |
| 0.9 | 0.421 | 0.362 |
| 1.02 | 0.413 | 0.350 |
| 1.2 | 0.413 | 0.351 |

The predictive gain is flat below about 0.6 Å, decays from 0.7 Å, and is **gone by
0.8 Å**: at 1.02 Å the model with the price (0.413) is *below* the same model
without it (0.433), and the same holds at two further seeds, 2 and 3 -- 0.472 and
0.471 at 0.5 Å against 0.397 and 0.403 at 1.02 Å, where the model without it has
0.418 and 0.420.

**So the two legs select different resolutions.** The price that predicts rates
wants a fine one, 0.6 Å or below; the resolution that makes the registrations
account for the measured conformational entropy is about 1.0 Å, and there the
predictive advantage is absent. This does not refute either result on its own --
each stands at its own resolution, and the heat calibration never used a rate --
but it does refute the combined reading, that *one* price both predicts rates and
matches the measured entropy. At no single `δ` is both true. The earlier version of
this page implied the combined reading by reporting both at 0.5 Å without saying
that only one of them survives the move to the calibrated value.

Which leg gives way is not decided here. The honest options are that the rate
signal is carried by something correlated with the fine-resolution price rather
than by the price itself; that the entropy comparison is off by the factor its own
assumptions allow, since it takes the floor to be attained and the merged blocks to
be equally likely, both of which bias `δ`; or that a registration's resolution for
timing a fold and its resolution for pricing one are not the same quantity. The
third would be a claim about the ontology and needs an argument, not a fit.

## Where the rate signal actually lives

The section above left three options for which leg gives way. The first is
testable with what is already on disk, and it is the one that holds.

**At a fine resolution the price per registration is the mean log compliance, and
nothing else.** If `δ` is small enough that every registration is charged, the
charged set is the whole walk and

    price / registration = (1/2) · mean log compliance − log δ

exactly. At `δ = 0.4 Å` every registration of every two-state chain is charged, and the fit
gives a slope of **0.5000** against the predicted 0.5, an intercept of **0.9163**
against the predicted `−log 0.4 = 0.9163`, and a correlation of **1.000000**. The
two are not merely correlated: they are the same feature, up to an affine change of
variable that carries no information.
[`tools/folding/pricedecomp.py`](../tools/folding/pricedecomp.py) runs both tests
of this section. So the quantity that improved the held-out prediction carries
no information about the resolution, about the thresholding, or about collapse
pricing as such: its content is how compliant the contact set is, in the log. The
held-out scores confirm it -- `LRO + clocks + price at 0.4 Å` and
`LRO + clocks + mean log compliance` both score 0.475, sd 0.139, worst −0.358, to
three decimals, over the same 400 splits. (This read 0.517 before, mostly because the
script then scored against the mean of the fitted chains. It now scores against the
tested chains' own mean, like everything else here.)

That is what the price's predictive advantage reduces to, and it explains the
δ-dependence of the previous section exactly: the advantage is flat below 0.6 Å
because nothing is being thresholded there, and it decays above because
thresholding starts to bite.

**Held out by structural class, the price gains on α and β and loses on α+β.**
Random splits mix the classes, so a model can learn class membership from the
fitted set. `compare.py --holdout-class` fits on two of the three large classes in
the published `Structural Class` column and tests on the third, scored against that
class's own mean; `pricedecomp.py` does the same for the columns with clocks. LRO is
long-range order, and the price is taken at 0.5 Å unless it says otherwise:

| tested class | n | LRO | LRO + price | LRO + clocks | + price at 0.4 Å | + price at 1.02 Å | log depth alone |
|---|---|---|---|---|---|---|---|
| A (α) | 19 | 0.001 | 0.199 | −0.060 | 0.111 | −0.020 | 0.449 |
| B (β) | 26 | −0.009 | 0.191 | −0.018 | 0.147 | 0.024 | 0.119 |
| A+B (α+β) | 16 | 0.296 | **0.116** | 0.246 | **0.064** | 0.042 | 0.174 |
| the three pooled | 61 | 0.336 | 0.412 | 0.311 | 0.369 | 0.297 | 0.458 |

The other nine two-state chains -- three designed proteins, one α/β chain and five
with no class label -- are on neither side.

At the resolution that predicts, the price adds 0.20 on α, 0.20 on β, and takes 0.18
off on α+β. Pooled it adds 0.08. At 1.02 Å it adds nothing overall. The classes are
small: resampling the 61 tested chains puts the pooled gain anywhere from −0.15 to
+0.26 (95%), and the change on α+β from −0.53 to +0.09. So neither the gain nor the
loss is established by this test, and the random-split gain cannot be read as holding
in every class.

Two other things are in the table. Long-range order, fitted on the other two
classes, predicts nothing within α or within β. And depth on its own does better
than long-range order on a class it has not seen, though not on α+β, with an interval
on the pooled difference, −0.09 to +0.33, that also includes zero.

An earlier version of this table had the price doing nothing on α. It fitted on every
row outside the tested class, the five unlabelled ones included, and four of those
five are all helix by the published table's own secondary-structure columns. So the
fit had seen α chains when α was the class held out. It also scored against the
fitted chains' mean, which reads higher: 0.66 on α for long-range order with clocks.

**So the predictive claim of this page is weaker than it was stated.** What stands:
on random splits long-range order predicts folding rate, and adding the
log-compliance of the contact set helps. What does not stand: that a quantity
derived as a *collapse price* earns its place by that derivation. At the resolution
where it predicts, it is a log-compliance average wearing the price's name; at the
resolution the heat calibration picks, it does not predict; and across structural
classes it helps on two and hurts on the third. The heat-floor
result in the section above is untouched by this -- it never used a rate -- but the
two are no longer one story.

## What this is and is not

It is: two quantities derived from the ontology and stated in advance -- the
number of registrations that must be made in sequence, and the price each one
costs -- of which the second improves the best structural predictor of folding
rate on random held-out splits, by about 0.05 of R² at three seeds, with the sign
the derivation requires and a coefficient that was not chosen. With two
qualifications established above and not to be dropped when this is quoted: at the
resolution where that gain appears, the price per registration is an exact affine
function of the mean log compliance, so the derivation is not what earns the gain;
and held out by structural class the gain appears on α and β, reverses on α+β, and
is not distinguishable from zero over the three together.

It is also two results that do not hold at the same resolution: the predictive gain
needs `δ ≤ 0.6 Å` and the entropy match needs `δ ≈ 1.0 Å`, as the section above
sets out. Each stands where it stands; the combined reading does not.

It is also, through `FoldHeat`, a heat floor: the price is an entropy the second
law charges `k_B T` for, given a floor for each mode. Calibrating it against the
measured conformational entropy of folding -- which assumes the floor is attained,
and the merged blocks equally likely -- fixes the registration resolution at a
median of 1.02 Å, with a standard deviation of 0.05 Å and a range of 0.78 to
1.07 Å, across the set. The near-constancy is the result; the ångström itself
follows from the unit stiffness and unit thermal energy the walk is computed at.

It is also an attempt at a *rate*, in the section above, which does not work: the
waiting time the ontology derives has a fifth of the range the rates have, and
the reason is traced to the thermal-amplitude assumption rather than left as a
puzzle.

It is not a new best predictor on its own. Depth ties long-range order in sample
and on random held-out splits, and its lead on a class it has not seen is within
what chance allows. The fair summary is that the registration picture
**explains** why long-range contacts govern folding rate -- a long-range
contact's rule covers many modes, so it forces other registrations to wait -- and
that the price law adds something on top of that explanation which no count of
contacts supplies.

## Where it could still be wrong

- **One dataset.** The held-out tests above are splits of the same 70 chains, not
  a second compilation. They tell apart overfitting from signal; they do not tell
  whether either survives a different set of proteins or a different laboratory's
  rates.
- **Six of the 70 rows look wrong in the published table, and are still used.** Three
  rates belong to part of the chain measured here. The table's own fragment columns give
  1PIN A's to 34 residues and 1U5P A's to 110, where our rows are the whole chains
  (153 and 211), and 1FMK A's comes from a paper on the src SH3 domain, where our row
  is a 437-residue kinase. The published contact orders of 1LMB 3 (1.0) and 1URN A
  (2.8), both solved bound to nucleic acid, are far below what their contacts give.
  Without those five the baseline is stronger, published contact order reaching
  −0.669 and 0.346 held out; depth and long-range order stay level (0.467 and 0.464);
  and the price's gain falls from 0.05 to 0.03. The sixth is 1E41 A, whose published
  length is 12 for a structure of 104 residues. It enters only through chain length,
  so it moves the many-term rivals and none of the one- and two-term models.
- **Contact definitions differ.** Relative contact order recomputed here
  correlates at −0.425 where the published column gives −0.619, so our contact
  set is not theirs. Depth is computed from our weaker contacts, which makes the
  comparison conservative, but it is still not like for like.
- **The basis is a choice.** Contacts are tested for independence in order of
  increasing reach -- the order a chain can make them in. A different order
  gives a different basis and could give a different depth. `ticks_eq_cost` says
  the *total* is order-independent; depth is not, and nothing proved here says
  which order a protein uses.
- **The linearisation is a choice.** Rules are the contact Jacobian at the
  native structure. A contact is really a constraint surface.
- **Rates are not all measured alike.** Temperature and pH vary across the
  compilation, and no correction was applied here.
- **Prior art on redundancy, now read.** Censoni and Martinez, *Prediction of
  kinetics of protein folding with non-redundant contact information*,
  Bioinformatics 34(23):4034-4038 (2018), is the source of the rate table used
  here, and it makes a neighbouring claim. Their quantity is not a rank: it is
  the mean information content of a residue pair against a self-avoiding-walk
  null distribution of the Cα-Cα distance at that sequence separation. Their
  redundancy is a sequence rule -- pairs `(i,j)` and `(m,n)` are redundant when
  `|i−m| + |j−n| ≤ 8` -- applied by sorting on information and discarding any
  pair redundant with a more informative one. On 95 proteins they report Pearson
  correlations against `−ln kf` of 0.64 for contact order, 0.69 for their measure
  on all contacts and 0.68 after pruning to 4.1% of contacts, with overlapping
  confidence intervals, and they do hold out (66 train / 29 test, five repeats,
  about 10% drop).

  What that settles for this page: **nothing in their work uses normal modes, an
  elastic network, stiffness, compliance, a Jacobian or matrix rank.** Their
  pruning says most contacts are near-duplicates in index space; the filter here
  says most are linearly dependent on the rest, which is a different statement
  and is the one `cost_insert_of_mem` is about. Their result does show that a
  heavily pruned contact set predicts as well as the full one, which is
  independent support for the premise that the informative part of a contact map
  is small -- arrived at without this ontology. Their held-out test is also a
  standard this page has not yet met.
- **Prior art on the compliance itself, now read.** A log of an inverse-Hessian
  quantity is already an established folding-rate predictor, and this page did not
  cite it. Micheletti, Lattanzi and Maritan, *Elastic properties of proteins:
  insight on the folding process and evolutionary selection of native structures*
  ([arXiv:cond-mat/0204400](https://arxiv.org/abs/cond-mat/0204400)), build a
  harmonic Hamiltonian over Cα contacts at a 7.5 Å cutoff and correlate **the
  logarithm of the slowest relaxation time** `log λ₀ = −log ω₀` with experimental
  folding rates, reporting `r = 0.73` on about 26 to 30 two-state folders, with the
  null probability `2 × 10⁻⁴`. Two caveats they state: the temperature at which the
  correlation peaks was chosen at that peak, so the figure is an in-sample maximum,
  and no held-out test is reported. Also relevant, though it does not touch rates:
  Zhang et al., *Unifying constraints linking protein folding and native dynamics
  decoded from AlphaFold*
  ([bioRxiv 2026.01.08.698426](https://www.biorxiv.org/content/10.64898/2026.01.08.698426v1)),
  which uses `S = log det C` over the eight lowest nonzero modes of an 8 Å Cα
  network and correlates it with contact order and with melting temperature, not
  with `ln kf`.

  What that settles for this page: **the family is not new.** "A log of something
  built from `H⁻¹` predicts folding rate" is 2002 work, at a correlation comparable
  to what is reported here, and the deflation above makes this page's own quantity a
  member of that family rather than a consequence of a collapse price. What is not
  in either paper, as far as these readings go, is the **per-contact** form -- a mean
  over native contacts of `log(gᶜᵀ H⁻¹ gᶜ)`, the compliance along each contact's own
  direction, accumulated along a registration order -- as against a global
  relaxation time or a global log-determinant over modes. That difference is the
  only part of the quantity here that is candidate-new, it is a difference of form
  rather than of mechanism, and on the evidence above a gain across structural
  classes is not established. Neither paper's supplementary material was read, so this
  is not a settled novelty claim in either direction.

## Eighth attempt: the threshold margin, run, and it fails

The seventh attempt's failure is a measurement, and it points at a different
quantity. A protein pays about a fifth of a free rhythm's cost per clock, and the
alignment law bounds the wait from above, so folding sits far under that bound --
which is what a *coupled* registration does: it does not wait for an alignment, it
locks. [`PhaseLock`](../lean/mathlib/Unification/CellBio/Folding/PhaseLock.lean)
proves that side, and `slipPeriod_strictAnti_of_gt` says where the slow step
should be: at the **smallest positive margin**, not the largest detuning.

**One registered definition was corrected before the run, and not by fitting.**
The margin was first written here as `|Δω| − 2K` with `Δω = 1/√(gᵀH⁻¹g)`, the
rate of the contact's own direction. That reading is wrong on its face: it sends an
implied contact, whose compliance goes to zero, to *infinite* detuning, where
`implied_locks_without_coupling` proves its detuning is exactly zero. What replaced
it, before any rate was looked at, is the spread of rates across the contact's own
support: mode `k` runs at `1/√((H⁻¹)_kk)` in the structure as it stands, and the
relation has to bring the modes it joins to a common rate, so

    Δω = max over the support of 1/√((H⁻¹)_kk) − min over the support,
    K  = the contact's own spring, which is 1 in the walk's units,
    margin = Δω − 2K,  slip period = 2π/√(Δω² − 4K²) where that is positive.

Modes already tied together run at the same rate, so this has the limit the theorem
asks for. The three predictions were kept as written.

| | prediction | measured (two-state, n = 70) | verdict |
|---|---|---|---|
| T1 | `ln kf` falls with the largest per-step wait, surviving long-range order and the price per registration | the wait is undefined for all but 4 chains (below); the log of the mean detuning is **−0.63** raw and **−0.094** after those two controls; held out it adds nothing to long-range order, 0.454 against 0.451 | **failed** |
| T2 | the locked-outright set contains every implied contact | holds in the counting form on every chain; in the containment form **12 of 38** implied-to-tolerance contacts do not lock, on 4 chains | **failed in the form that matters** |
| T3 | the slope of `ln kf` on the largest log wait is of order one | only **4** two-state chains have any slipping step at all | **untestable** |

**Why T3 is untestable is the result of this attempt.** At the only coupling the
model itself supplies -- `K = 1`, the same unit the backbone contributes to the
Hessian -- 66 of 70 two-state chains have **every** relation locked, and the median
chain over all 116 locks every one of its contacts. The transition sits between
`K = 0.5` and `K = 1`:

| coupling `K` | chains whose every relation still locks |
|---|---|
| 0.25 | 0 / 70 |
| 0.5 | 10 / 70 |
| 1.0 | 66 / 70 |
| 2.0 | 70 / 70 |

So a folding chain, priced in its own units, sits **deep inside the locked
regime**. That is consistent with the seventh attempt -- it is why a protein pays a
fifth of a free rhythm rather than the whole of it -- and it is fatal to this
model as a theory of the rate: where nothing slips, the slip period supplies no
waiting, and a mechanism that supplies no waiting cannot produce ten orders of
magnitude of rate. Choosing `K` to put chains near threshold would be fitting the
one free scale to the thing it is meant to predict, which is what this page has
refused four times now.

**T2's failure is about the tolerance, not the theorem.**
`implied_locks_without_coupling` is about *exact* membership of the integer span,
where the detuning is exactly zero. The walk's implied set is graded -- compliance
below `δ²` -- and 12 of those contacts still carry a rate spread above `2K`. That
is a statement about identifying "implied to tolerance" with "implied", and it is
the mapping this page supplies, not the Lean statement.

What survives of the attempt: the log of the mean detuning correlates −0.63 with
`ln kf` and is mostly absorbed by long-range order (−0.21 is left after it), which is
the same inversion `price_mean` and `wait_mean` had, and for the same reason -- it is
reading native tightness. The best held-out model is **unchanged**: long-range order plus the
price per registration. Three dynamical models have now been put to these rates --
alignment waiting, the thermal wait, and locking -- and none of them times a fold.
The registration picture prices a fold and does not time one, and the missing
quantity is not a coupling of the chain's either: it is what sets the amplitudes,
which is the `oscillator-logic` branch's question.

## Next

0. **The price along the path, not at the destination.** Done in part: the price
   per collapse is now derived (`CollapsePrice`) and measured on the native
   spectrum, where its raw sign comes out wrong for the reason given above. The
   measurement the law actually asks for is the stiffness along each contact's
   own direction in the **partially folded** structure at the step it registers:
   `k_c = 1 / (gᶜᵀ H⁺ gᶜ)`, with `H` built from the backbone plus the contacts
   registered so far, summed over the registration order `depth` already walks.
   That is one compliance per step rather than one spectrum per chain, and it is
   the next run.
1. **Held out: done, at random and by structural class, and it decided things.** See
   the sections above. What is still missing is a second compilation of rates.
   Anything new added to the table from here is scored out of sample first, not in
   sample.
2. **Same contacts as the baseline.** Recompute depth on the contact definition
   that reproduces the published contact order, so the comparison is like for
   like.
3. **Where depth and long-range order disagree.** They agree on average; the
   chains where they differ are where the registration picture says something
   long-range order cannot. Those chains are the experiment.
4. **Φ-values.** Depth says which contacts register early. Φ-value analysis
   measures which contacts are formed in the transition state. That is a
   per-residue test, and much sharper than a rate correlation.
