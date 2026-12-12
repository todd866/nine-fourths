# Can local timing protect a pattern?

[Regenerative memory](REGENERATION.md) · [Clock-invariant patterns](PLATONIC.md) · [Ring proofs](../lean/mathlib/Speculative/Regeneration/LocalRing.lean) · [Timing proofs](../lean/mathlib/Speculative/Regeneration/PhaseReadout.lean) · [Simulation](../checks/verify_local_ring.py)

Two rings have the same counts of every adjacent pair of input sites. Run the same rule on both, and one produces a single active site while the other produces two. The difference lies in the order of symbols around the ring. No site receives an address, a target pattern or a choice between the two outcomes.

A [relative-delay detector](#reading-relative-delays) reaches the same three-flip limit for an arbitrary start at each site. A separate [wave model](WAVE_CLOCK.md) shows when reciprocal coupling can produce a shared phase.

In these examples, **when a comparison occurs changes how much damage the system can tolerate**. Each detector sees a binary sequence recording whether two passing symbols disagree. The bounds below are exact for the indicated classes of detectors. Every site uses the same function.

| What one site can use | Guaranteed number of input flips across the entire ring | Why one more defeats every rule in that class |
|---|---:|---|
| Total number of disagreements | 2 | With three flips, an intended active site and an intended inactive site can both score 11. |
| Ordered sequence of disagreements | 3 | With four flips, opposite targets can receive identical sequences of all 31 comparisons. |

These are results for a designed binary model. The two outputs are abstract spatial patterns. They do not estimate the number of heads a planarian will regenerate or establish that tissue implements this rule.

## The same damage under two rules

![A simulation of one damaged input. Counting leaves site 17 active. Inverting two comparisons restores site 2 as well. Both tallies return to zero.](local-ring.svg)

In this example, three right-lane symbols change at sites 1, 2 and 4. Both rules switch on a site if its score is at most ten. With ordinary counting, site 2 misses the threshold by one. Reversing the comparison at phases 19 and 27 lowers its score to nine. Both rules leave site 17 active. The traces come from the [tick-by-tick simulator](../checks/verify_local_ring.py).

## What a site does

There are $n$ sites on a ring, numbered from zero. Each stores two passing symbols, a clock of period $2n$, a tally, a display bit and a spare bit. One symbol arrives from each neighbour per tick. At time $t$, site $i$ compares

$$
a(i+t) \quad\text{and}\quad b(i-t)
$$

with indices modulo $n$. For binary symbols the comparison is a two-edge loop product. Represent the bits by signs. The product is $+1$ for agreement and $-1$ for disagreement. The proof [`local_cycle`](../lean/mathlib/Speculative/Regeneration.lean) evaluates this sign through the existing clock-invariant registration channel.

1. **First lap.** Add one for every mismatch between the comparison bit and the local reference. An all-zero reference counts disagreements. The timed version uses ones at exactly two phases.
2. **Read.** At the start of the second lap, toggle the spare bit if the tally is at most the threshold, then exchange the spare with the display. An initially clear spare yields the new pattern, whatever the old display showed.
3. **Second lap.** Subtract the same contributions as the signals pass again. After $2n$ ticks, both signals, every clock and every tally have returned to their starting values. The spare bits now contain the previous display.

The output is corrected while the original input errors persist. Discarding the old display would lose information. Keeping it makes each tick invertible, including on states with occupied spares or clocks out of phase. The recovery theorems start the clocks together at zero with zero tallies and clear spares. Further fresh writes would need storage for the prior outputs.

## Why a distributed computation succeeds

At site $i$, the count after one lap equals the Hamming distance between $b(x)$ and $a(2i-x)$, the reflection of $a$ about $i$. Each input symbol passes each detector once. Changing $e$ symbols across both lanes can therefore move **every** score by at most $e$. This is a worst-case bound, including clustered errors.

More generally, for any ring size, alphabet and target set, a threshold $k$ recovers every target whose clean score is at most $k-e$, while excluding every other site whose clean score exceeds $k+e$. The proof is `recover_pattern`. For a single target, distinct reflections separated by more than $2e$ suffice when the clean right lane is the desired reflection. If two centres have the same double modulo $n$, their reflections coincide. Even full access to both clean lanes cannot distinguish those intended centres.

The seven-site example proves this distinction explicitly. With ones at positions 1, 2 and 4, any two distinct reflections differ in four places. A single flip is correctable. Two erasures can leave only the one at position 5, consistent with either centre 0 or centre 1.

## The 31-site comparison

The left lane marks the nonzero quadratic residues modulo 31. The first right lane is its reflection about site 28. The second was selected by finite search for two well-separated low scores and matching adjacent-site counts. The exact masks are `left31` and `right31`. Each ordered adjacent pair carries four bits, so there are 16 possible blocks. `matched_histograms` provides an explicit pairing of all 31 blocks between the examples. `no_histogram_decoder` rules out recovering the number of active sites from those counts alone. A labelled spatial map carries more information.

| Clean input | Active sites | Count at active sites | Smallest count elsewhere |
|---|---|---:|---:|
| One target | 28 | 0 | 16 |
| Two targets | 2 and 17 | 8 | 14 |

Both examples use threshold ten. The count rule tolerates two errors. Its upper bound comes from two possible damaged inputs, one with right-lane flips at 1, 2 and 4, the other at 2, 3 and 7. Site 2 in the first and site 0 in the second have equal counts and opposite intended labels. This also rules out any alternative function of the count.

For the timed rule the largest clean score at an active site is six and the smallest elsewhere is fourteen. The same threshold now tolerates three flips. At four errors the obstruction is stronger. Flipping right-lane sites 1, 2, 29 and 30 in one input and 6, 7, 16 and 21 in another makes the entire comparison history at site 2 in the first identical to that at site 1 in the second. The proofs `no_count_decoder` and `no_history_decoder` concern a common rule on the stated observations. They allow arbitrary functions, including nonlinear ones. Site labels, the two separate raw signals and communication of intermediate decisions are outside those bounds.

## How important is the time origin?

The two reference phases were chosen on these examples. The simulator searches references with up to two ones in order of size and then lexicographic order. The first that guarantees three corrections is the pair 19 and 27. This is a fitted construction. Its performance on other codes remains open.

Rotating the ring translates the response. Shifting the reference relative to the incoming waves has a different effect. Exhausting all 31 reference offsets gives the following sensitivity for the fixed threshold. A guarantee of zero means the clean outputs are correct but some single flip defeats the rule.

| Guaranteed flips | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Number of offsets | 22 | 5 | 3 | 1 |

The count-only rule retains its guarantee of two at every offset. The fixed reference needs phase alignment for its full advantage. A detector using relative delays can avoid that requirement.

## Reading relative delays

[The relative-time proof](../lean/mathlib/Speculative/Regeneration/RelativeTime.lean) restores the three-error guarantee even if **every site starts recording at a different phase**. It uses one complete period per site, with intact ordering and a common sampling rate. The choice of tick zero is arbitrary.

At most three flips take an intended active site from a clean count of at most eight to at most eleven. They take an intended inactive site from at least fourteen to at least eleven. Only a count of eleven is ambiguous.

* Below eleven, activate. Above eleven, stay inactive.
* At eleven, look for either of the following sets of delays from any starting tick, wrapping modulo 31. Every listed sample must be a disagreement. Other samples are unconstrained.

| Pattern | Delays in ticks |
|---|---|
| A | 0, 4, 5, 8, 11, 14 |
| B | 0, 6, 9, 17, 18, 21 |

At eleven, **activate if either pattern occurs**. A clean positive at the boundary must have gained three disagreements and lost none. Its pattern survives. A clean negative at the boundary must have lost three and gained none. It cannot have acquired a new pattern. The two delay sets were selected on the clean examples by searching subsets in order of size, then preferring the shortest span. The simulator reproduces that search. The Lean proof checks both certificates and derives the bound for arbitrary errors within budget.

The proof `arbitrary_origins` allows a different offset at each site. The four-error impossibility still holds because the aligned case is included. Here the price of removing the shared origin is more local memory. The reversible implementation `relative_echo` stores 31 comparisons in clear slots, toggles a separate response bit, then clears the trace by observing a second identical period. A changing signal or missing ticks would require a different analysis.

[The reversible clock wave](WAVE_CLOCK.md) asks a separate question. If a common reading **is** needed, can reciprocal interactions produce it? The wave gives an exact answer for a designed family of prime rings. Neither that result nor this readout explains how the two incoming patterns form in tissue. Both are independent of the global transport chosen for [the planarian example](REGENERATION.md).

## Reproduce

From the repository root with the pinned Lean dependencies available, run

```sh
python3 checks/verify_local_ring.py
(cd lean/mathlib && lake build Speculative.Regeneration)
```

The simulator exhausts the two fixed inputs with up to two flips across 62 incoming bits for counting (3,908 cases) and up to three for timing (79,548 cases). It also checks the counterexamples, rotations, reference search, clock offsets and figure. Use `--write-figure` to regenerate the SVG. The relative-time check covers all 62 example site histories, each with all 4,992 possible sets of up to three comparison errors and all 31 starting phases, for 9,594,624 cases. The offset table and search order are numerical checks. Lean proves recovery for arbitrary old displays and verifies the two impossibility results for the selected masks.
