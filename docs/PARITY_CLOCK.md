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

## A choice can change which distinctions survive

**Ontological premise.** This research program takes free will to be real.
An agent contributes to the constraint formed in an encounter with the world,
upstream of the measured record. A switch can represent a physical effect
of that contribution. The tape records specified inputs. No step in the
proof generates the act of choosing or identifies it with chance.

Consider four equally likely histories and a device that retains one bit.
Each bit drives the probe for one interval from the same initial phase.

| History | Keep first bit | Reverse that reading | Keep second bit |
| --- | --- | --- | --- |
| 00 | 0 | 1 | 0 |
| 01 | 0 | 1 | 1 |
| 10 | 1 | 0 | 0 |
| 11 | 1 | 0 | 1 |

All three readings are evenly split. Reversing the first reading preserves
every pairwise distinction. Keeping the second bit instead makes 00 and 01
distinguishable and makes 00 and 10 indistinguishable. That changes which
differences can affect the next recorded phase.

Theorem `relabel` proves the first observation. Theorem `phase_partitions`
strengthens the binary case of
[`Premises.FW.not_which`](../lean/mathlib/Unification/Premises.lean).
Fix a registered past and a common initial oscillator state. For uniformly
weighted histories that outnumber the two register states, there is a single
output distribution and a single minimum heat cost with this property.
**For any two distinct histories**, an encoding at that cost and distribution
can give them equal final phases, and another can give them different phases.
The encodings may depend on the pair. The theorem makes no promise that
arbitrary decisions about every pair can be satisfied together.

The proof permutes histories under a minimum-heat encoding. Permutations
preserve the uniform distribution. The model allows every binary encoding
and assumes ideal thermal processes can attain the entropy bound. The heat
is for [registration](PREMISES.md), with the old history erased and the
output retained. The calculation assigns no heat cost to choosing or to the
oscillator drive. A physical implementation with restricted couplings could
support fewer encodings.

## Looking one step ahead

Suppose the agent can compare two possible near-term continuations before
committing to either. What would the agent need to sense now?

Take the [continuum oscillator orbit](../lean/mathlib/Unification/HilbertHydrodynamics/Bath.lean)
with complex overlap \(Z(x)=1/(1-ix)\). Here \(x\) is the current relative
phase parameter. The intensity is \(S=|Z|^2=1/(1+x^2)\). A second reading,
the signed quadrature relative to a reference, is \(Q=\mathrm{Im}\,Z=xS\).
Suppose two drives can change the relative phase parameter by \(-h\) or
\(+h\) over the same positive interval, with \(h>0\).

| Current state | Intensity \(S\) | Signed reading \(Q\) | After subtracting ¼ | After adding ¼ |
| --- | --- | --- | --- | --- |
| \(x=+1/2\) | 4/5 | +2/5 | 16/17 | 16/25 |
| \(x=-1/2\) | 4/5 | −2/5 | 16/25 | 16/17 |

The last two columns are conditional intensities. Both can be computed
*now* by substituting \(x=Q/S\) in \(S(x\pm h)\). Just the sign of
\(Q\) suffices to rank them. The stronger branch subtracts \(h\) for
positive \(Q\), adds it for negative \(Q\), and ties at zero. Even the
better move improves on the present exactly when \(h<2|x|\).
At \(x=0\) either shift reduces alignment. A system able to hold still
has a third option.

There is a cost in information to forgetting the route. Starting from
\(+h\) and \(-h\), the two moves toward the peak both reach zero. The
endpoint alone leaves the starting point ambiguous. Retain the drive
label and the inverse shift recovers the start. Theorems
`HilbertSpine.Prospect.exact_preview`, `better`, `improvement`, `undo` and
`opposite_routes` establish these statements on this orbit.

The calculation distinguishes access to **conditional consequences** from
advance knowledge of which one will occur. It assumes a phase reference,
an accessible quadrature and two available drives. The amplitude is a
collective observable. Local access to it by a particular physical system
still needs a mechanism. The intensity obstruction is for one snapshot.
Past measurements could also reveal a direction.

The continuum here is a limit of changing preparations. A fixed discrete
prime spectrum can recur. Even two ordinary rotors permit a local comparison
if their phase difference \(d\) is available, since
\(\cos(d-h)-\cos(d+h)=2\sin d\sin h\). This comparison alone cannot
establish the need for infinitely many modes, a signal from the actual
future or a law that decides which continuation an agent pursues.
