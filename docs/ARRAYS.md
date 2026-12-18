# Arrays in contact

These files start from very little: arrays of cells, one reversible update law, and a wiring that
says which array a cell moves to next. There is no clock, no space and no rate. Indices count
rounds. The question is what such a system can keep as a record, what happens to that record
when one array is wiped, and what the arrays gain or lose from the way they are wired together.

Every file states its own inputs in its header. This page collects them, so that what is put in
by hand, what follows from the law, and what the law leaves open can be told apart.

## The files, in order

| File | What it shows |
| --- | --- |
| [ArrayOrigin](../lean/mathlib/Unification/ArrayOrigin.lean) | An array can hold more histories than any one cell can tell apart. Past that point some histories must share a state, and reading a few cells (the ports) still keeps information. Capacity does not say which cells are the ports. |
| [ArrayExchange](../lean/mathlib/Unification/ArrayExchange.lean) | Each arrival acts at one cell, then the array is rearranged by a fixed permutation. A rotation brings a fresh cell to the port until the first circuit is complete. |
| [ArrayCopy](../lean/mathlib/Unification/ArrayCopy.lean) | Counting gives a smallest array that can tell all histories apart, and an error threshold gives a largest array that can be restored under a heat budget. The target word is assumed and no decoder is supplied. |
| [ArraySteer](../lean/mathlib/Unification/ArraySteer.lean) | What an array reads can set how it is kicked next. Different arrivals can give the same kick, so counting kicks and counting arrivals answer different questions. |
| [ArrayCouple](../lean/mathlib/Unification/ArrayCouple.lean) | Several arrays under one law, in contact only through the wiring. In the worked example neither array alone recovers its own history, and the two together recover both. Keeping the arrays apart restores local recovery. |
| [ArrayPersist](../lean/mathlib/Unification/ArrayPersist.lean) | One array is reset from outside. For two wired arrays the file says exactly when the first arrivals can still be recovered, and that for separate arrays they never can. It tabulates the ring of three. |
| [ArrayCausal](../lean/mathlib/Unification/ArrayCausal.lean) | The wiring gives a graph of which arrival can affect which later event. The graph bounds dependence even when a kick ignores its arrival. |
| [ArrayCompete](../lean/mathlib/Unification/ArrayCompete.lean) | Arrays propose partners, and the wiring follows a proposal only where proposals close into a cycle. An array's payoff counts the quiet rounds, out of thirty, at which its own first arrival survives its own reset: none alone, twenty in a pair, twenty-six in a ring of three. |
| [ArrayBoundary](../lean/mathlib/Unification/ArrayBoundary.lean) | Two groups of arrays with different conventions meet across a wire. A difference that only renames cell values costs nothing. A difference that gates the kick halves what a mixed pair registers. |

## What is put in by hand

- The law itself: a kick at the port cell followed by a fixed rearrangement, reversible at every round.
- The size of the worked cases: two-cell binary arrays, and cycles of at most three arrays wherever a payoff is counted.
- The rule that turns proposals into a wiring, and the choice of payoff.
- In the boundary file: the two conventions, the cells each array starts with, the cost of adopting the other convention, and the two intermediaries that translate.

## What follows from the law

- A record can be held between arrays and in no single one of them. The cells are sums modulo two of arrivals, and a cell that is a sum of several arrivals determines none of them.
- Whether a record survives the reset of one array depends on the wiring and on the count of quiet rounds, and the files give the exact counts.
- Changing one proposal in a wiring never lengthens the changer's own cycle.
- With gated kicks, an array registers an arrival exactly while the cell at its read position started in an array of its own convention. Over a full period on a cycle it registers twice for each array that shares its convention.

## What the law leaves open

- Which cells serve as ports.
- Which of two arrays adopts the other's convention. When adopting costs less than two registrations, exactly one array adopts, and the two outcomes are mirror images: the law does not pick the side.
- Which wiring the arrays end up in. That is the subject of a later file.

## What is not shown

No file here derives a code. The conventions, the translator and the costs are inputs, and nothing
shows a convention arising, closing on itself or being kept by the arrays that use it. Nothing is
shown about arrays being made or removed, about cycles longer than three in the payoff tables, or
about any process by which proposals change. No metric, dimension or field equation is derived.

**Thesis (a proposal, not a checked result).** A world that keeps records and the first cells face
the same sorting problem: some features follow from any reversible law that leaves a record, some
are one of several outcomes the law permits, and some depend on where things started. These files
are a small exact setting in which the three kinds can be separated.
