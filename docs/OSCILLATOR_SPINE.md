# One oscillator orbit, three ways to observe it

Start with one real square-summable vector. At every cycle its total
energy is unchanged. For a nonnegative preparation every fixed finite
projection eventually sees arbitrarily little of that energy. The same
is true of the signal from any fixed inner product, even if the test
vector has infinitely many nonzero entries. Yet the full noiseless
history of the first coordinate's energy can identify the initial
vector.

The [Lean entry point](../lean/mathlib/Unification/HilbertHydrodynamics/OscillatorSpine.lean)
is `Unification.HilbertHydrodynamics.OscillatorSpine`. In namespace
`HilbertSpine.Harmonic`, start with `oscillator_spine`,
`finite_registrar_limit` and `calibrated_orbit`. The first collects
conclusions for one trajectory. The second compares a predictor with
the next observation. The third compares two entire records.

## One state and one reversible step

Use [the existing real Hilbert space](../lean/mathlib/Unification/BitFromIt/FiniteLifts.lean)
$H=\ell^2(\mathbb N,\mathbb R)$ and its standard basis. The map
$P(u)_j=(u_{2j},u_{2j+1})$ groups consecutive coordinates. The
[coordinate proofs](../lean/mathlib/Unification/HilbertHydrodynamics/LadderSpace.lean)
show that this map is injective and has exactly the finite-energy
ladders as its image. The cell energy sum is $\|u\|^2$. Applied to a
difference this gives $\|u-v\|^2$, so the two descriptions also agree
on distances.

Let $C$ be the [alternating nonlinear cycle](HARMONIC_CASCADE.md).
Conservation in both directions makes $T=P^{-1}CP$ a bijection of $H$.
The [transport proof](../lean/mathlib/Unification/HilbertHydrodynamics/LadderFlow.lean)
gives $P(T^n u)=C^n P(u)$ and $\|T^n u\|=\|u\|$ for **all** signed
states. No linearity or preservation of distances by $T$ is asserted.
One tick is one application of the sampled gate with the specified
pairing order. It need not equal a fixed interval of laboratory time.

## Two orders of observation

Write $Q_m$ for the existing `finiteTrunc` projection onto indices
$0,\ldots,m-1$ and $D(m,n)=\|Q_m T^n u\|^2$. The
[projection proof](../lean/mathlib/Unification/HilbertHydrodynamics/LadderProjection.lean)
identifies $D(2j,n)$ and $D(2j+1,n)$ with the two cuts in the transfer
law, including the odd endpoint. For a nonnegative initial vector,

$$
  \lim_{n\to\infty}\lim_{m\to\infty}D(m,n)=\|u\|^2,
  \qquad
  \lim_{m\to\infty}\lim_{n\to\infty}D(m,n)=0 .
$$

The Lean statements give each inner limit for every fixed value of
the other index. The outer limits are constant. For nonzero $u$ they
differ. This locates precisely where a finite observer can see energy
disappear.

The stronger result `weak_escape` uses any fixed $v\in H$. Its finite
part tests only a vanishing projection. The error is bounded uniformly
in $n$ by $\|v-Q_m v\|\,\|u\|$. Therefore
$\langle v,T^n u\rangle\to0$. A detector that tracks the orbit can
give a different answer. Taking $v_n=T^n u$ returns the full energy.
Negative initial coordinates are outside the escape theorem.

This also answers a recurrence question. The polarization identity gives

$$
  \|T^n u-u\|^2 = 2\|u\|^2-2\langle u,T^n u\rangle
    \longrightarrow 2\|u\|^2 .
$$

For the first standard basis vector the limit is exactly two
(`seed_gap`). Hence that single fixed preparation has no arbitrarily
late near-returns in norm. This phenomenon uses the transfer gate.
The [uncoupled prime phases](PRIME_READOUT.md) can still have arbitrarily
late approximate returns. Infinite dimension alone does not decide this.

## One clock and one memory

The [reversible whole and finite cut](../lean/mathlib/Unification/TimeFromReversibleWhole.lean)
read the energy of coordinate zero and update a finite memory once per
tick. The [agency interface](../lean/mathlib/Unification/AgencyClause.lean)
uses the same step, squared norm as invariant and the following energy
as its commit field. Its readout looks back $k$ steps from the present.
[The history calculation](../lean/mathlib/Unification/HilbertHydrodynamics/HistoryCut.lean)
and `present_record` show that it equals the memory folded forward
from the start through the present tick. The lookback uses the inverse
for a mathematical specification. The forward register needs only its
updates.

For each finite horizon, initial memory, update rule and predictor,
there is an aligned input of energy $8/3$ with first coordinate one on
which the predicted next energy is wrong. The past includes the
present reading. The dynamics still fixes one next state for every
complete state. This result concerns hidden state and finite prediction.
It supplies no mechanism for choosing between futures. No thermal
overflow or heat assumption enters it.

For a contrasting question, take *all* exact readings one per cycle,
including the initial reading. On an aligned reference with positive
first coordinate, they identify the initial vector against any competitor
with nonnegative first coordinate. Under the assumed octave law
$\omega_i=2^i\log p$, one independent initial measurement of
$\sum_i u_i^2/\omega_i$ identifies the prime too. This weighted
population tends to zero on the same aligned orbit. The frequency
scale cannot be inferred from the sampled energies alone.
See [the decoder](BOUNDARY_READOUT.md) and [its stability limits](BOUNDARY_SIGNAL.md).

## Where other results enter

* The [prime clock comparison](PRIME_COPY_GEOMETRY.md) uses a tensor
  inequality from the ERH project. It requires an already readable
  label. The Gaussian application in the signal guide uses a different
  lemma from that project. Neither supplies the interaction in $C$.
* The [Fourier field](HILBERT_OSCILLATORS.md) has complex vector
  coefficients on a spatial lattice. An identification of its fluid
  evolution with this real sampled map would require an additional
  dynamical theorem. No such identification or fluid singularity
  follows from the two limits above.
* The proof concerns one specified coupling and preparation. The
  [mirror law](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicMirror.lean)
  and conservation remain in force. A thermodynamic time orientation,
  a gravity law and a physical interpretation of agency need further
  hypotheses and independent tests.

## Checks

Run [the finite regression](../checks/verify_oscillator_spine.py) with
`python3 checks/verify_oscillator_spine.py`. It compares the paired and
unpaired energy sums at each even and odd cutoff, tests the population
identity at three base primes and compares a 19-state forward memory
with a reverse-and-replay calculation. Changing the sign of the second
amplitude gives a control for the direction of transfer. The finite
support and the padding keep the right endpoint outside the calculation.
The limiting results above are proved in Lean.
