# One reversible clock, many possible histories

A rule can predict a relation exactly while allowing a whole sequence of
outcomes to depend on the preparation. The
[parity clock](../lean/mathlib/Unification/HilbertHydrodynamics/ParityClock.lean)
makes this distinction explicit for two phase oscillators.

## Three switches

Start the pair in phase. A zero keeps their relative phase unchanged
during one step. A one turns it by half a cycle.

| Initial switch words, equally likely within each row | Final relation |
| --- | --- |
| 000, 011, 101, 110 | aligned |
| 001, 010, 100, 111 | opposed |

In both rows every individual switch is fair. Looking at any two positions
gives 00, 01, 10 and 11 once each. The final relation is nevertheless
certain and opposite in the two preparations. The distinction lives in
the product of all three signs. Seeing all the switches of one realization
would resolve it.

## A rule that works for every length

The state is a fixed two-sided sequence \(u\) of bits, an integer cursor
\(i\) and a bit \(b\) denoting phase opposition. One step is
\[
 (u,i,b)\mapsto(u,i+1,b\mathbin{\mathrm{xor}}u_i).
\]
Step back one site and apply the same flip to undo it. For primes \(p<q\),
take a step of duration \(\pi/(\log q-\log p)\). The reference runs at
\(\log p\). The other oscillator runs at \(\log p\) on zero and \(\log q\)
on one. The two possible relative phase increments are zero and a half turn.
Theorems `rate_order`, `oscillator_step` and `synchronized` check the
complex rotations at the sampling times.

* `matching` applies the repository's [proper-subset parity result](../lean/mathlib/Unification/BitFromIt/InformationVsIdea.lean).
  For every positive \(n\), the two ensembles separated by the final
  alignment have identical counts for each pattern on **every proper subset**
  of the \(n\) initial switches. This includes all correlations through
  order \(n-1\). `no_predictor` rules out any function of one such subset
  that predicts every outcome.
* `same_history` pairs each word with the word obtained by flipping the
  last switch. Their visible states at steps zero through \(n-1\) agree
  exactly. At step \(n\) the results differ. This also gives equal prefix
  counts by the involution on words.
* `any_history` realizes any two-sided binary record \(h\) with this same
  reversible step. Set \(u_i=h_i\mathbin{\mathrm{xor}}h_{i+1}\) and
  start at the corresponding phase. Conversely, `recover_switch` reads
  the switch from the two consecutive observations. A history of high
  complexity can require a preparation of high complexity.
* `full` and `overflow_without_merges` use the existing
  [finite-cut definitions](../lean/mathlib/Unification/TimeFromReversibleWhole.lean).
  Allowing both initial phases gives \(2^t\) distinct records of length
  \(t\). For \(t\ge1\), the excess over a one-bit memory is \(t-1\) bits.
  A reversible XOR memory update has zero merged bits in the same test.
  This count is a capacity bound on possible histories. No probability
  law or heat production follows from the count.

## Which predictions survive an arbitrary preparation?

Assign probability \(\lambda\) to the odd row and \(1-\lambda\) to the
even row, uniformly within each row. Every proper-subset distribution
and every visible prefix distribution stays fixed for
\(0\le\lambda\le1\). Theorem `conditional` proves that after observing
**any pattern on any proper subset**, the probability of final opposition
is still exactly \(\lambda\). It gives each odd word weight \(\lambda\)
and each even word weight \(1-\lambda\). The total weight of the observed
pattern is positive and independent of \(\lambda\), so the common
normalizing constant cancels from the conditional probability.

There is no fixed order of correlations that suffices for every horizon.
For any proposed order \(k\), take \(k+1\) switches. This distinction
depends on where the observations stop. The full joint distribution for
a given horizon determines the outcome distribution at that horizon.

Theorem `intervene` gives a prediction shared by every preparation.
Flipping any one switch while holding the others fixed reverses the
final relative sign. The law can therefore be tested even when the next
outcome is unknown.

The model is related to the marker flips in the
[Kac ring](https://doi.org/10.1007/s10701-020-00373-1). Here the markers
are on an infinite sequence and the observed variable is a phase relation.

The [exhaustive control](../checks/verify_parity_clock.py) compares all
subsets, histories and the independent complex rotations for lengths one
through eight. The two angular rates, gating mechanism and sampling interval
are specified. Any two distinct rates with the same half-turn timing would
work. The proof establishes a limit on inference from restricted data.
It does not derive the switch sequence, equate agency with correlation,
establish randomness or select a thermodynamic direction.
