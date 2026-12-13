# When can alignment register an event?

A shared receiver can explain both the tendency of phases to line up and
the energy available when they do. It also exposes a problem for a clock.
A reversible exchange can happen in either direction. A trigger, a stored
comparison and an irreversible memory cycle are three distinct events.

The starting point is a finite set of complex amplitudes. No positions,
spacetime metric or duration enter the receiver. The free prime family
below adds an ordered configuration label. Interpreting it as elapsed
time would be a further assumption.

[When does an alignment leave a protected bit?](PHASE_MEMORY.md)
replaces the abstract memory cell with relative phases. It gives the
signal threshold for retention after disconnection and a separate
switching criterion when the bank contributes energy.

## One receiver gives two predictions

Let $x_i$ be the amplitudes of $N$ oscillators, $m=\sum_i x_i/N$ their
mean, and $z$ an adjustable common receiver. Use equal weights and a
quadratic mismatch penalty. Completing the square gives

$$
\sum_i |x_i-z|^2=\underbrace{\sum_i |x_i-m|^2}_{V(x)}+N|z-m|^2.
$$

The unique best setting is $z=m$. A lossless exchange sends each
$x_i$ to $x_i-m+z$ and sends $z$ to $m$. Applying it twice restores
the entire state. It conserves $\sum_i|x_i|^2+N|z|^2$, where the
receiver has the weight of the collective mode. If the receiver starts
blank, it takes $G=N|m|^2$ and leaves $V$ in the differences.

For unit phasors $x_i=e^{i\theta_i}$, the identity $V+G=N$ follows.
If the physical coupling energy is the minimized mismatch $U=JV$
with $J>0$, differentiation with respect to a **phase** gives

$$
-\frac{\partial U}{\partial\theta_i}
=\frac{2J}{N}\sum_j\sin(\theta_j-\theta_i).
$$

A phase lagging behind a group within a half turn feels a strictly
positive pull. At perfect alignment the receiver can take all $N$ units
and the phase force is zero. This derives the attractive Kuramoto term
from a common quadratic penalty. Interpreting the gradient as an actual
equation of motion needs an additional response law. No gravitational
field or spatial force has been derived.

The exchange and the minimized potential give two uses of the same
quantity. Counting both as independent sources of energy would double
count. A full exchange removes the collective component and generally
changes the individual amplitudes. The free phase scan below does not
apply that intervention between samples.

[CommonReceiver](../lean/mathlib/Unification/RegistrationSpine/CommonReceiver.lean)
and [AlignmentPotential](../lean/mathlib/Unification/RegistrationSpine/AlignmentPotential.lean)
prove these identities and connect them to the existing
[phase potential](../lean/mathlib/Unification/AlignmentArrow.lean).

## A dimension bound without a clock

Fix the phases and let each oscillator independently keep its sign or
take a half turn. Fix one reference sign since reversing all signs
preserves $G$. There are $2^{N-1}$ relative assignments.

**At most one assignment can deliver $G>N-1$.** To see why, the receiver
must leave less than one unit of residual energy. For any two amplitudes,

$$
|x_i-x_j|^2\leq 2V < 2.
$$

For a fixed reference $a$ and another unit amplitude $b$,
$|a-b|^2+|a+b|^2=4$. Only one sign can put the squared distance below
two. The reference therefore fixes every accepted relative sign.
[AlignmentCount](../lean/mathlib/Unification/RegistrationSpine/AlignmentCount.lean)
proves that bound, recovers the signs by comparing the two distances,
and proves attainability even at arbitrarily large prime labels.

| Participating modes | Maximum accepted fraction of relative signs |
|---:|---:|
| 2 | 1/2 |
| 4 | 1/8 |
| 8 | 1/128 |
| 16 | 1/32,768 |
| 32 | 1/2,147,483,648 |

The fraction becomes a probability under uniform sign sampling. It
gives no duration, independent trials or waiting-time law. The one-unit
residual budget is a model choice. The threshold approaches a larger
fraction of total energy as $N$ grows. The numerical comparison below
also tests a fixed fractional threshold.

## Distinct encounters without exact reunion

Following [PrimePhaseCycles](../lean/mathlib/Unification/PrimePhaseCycles.lean)
take $\theta_i(s)=s\log p_i$ from a common initial phase. These slopes
are prime logarithms. Literal square roots of primes appear as a
separate numerical control.

* Three distinct log primes cannot have identical phases modulo a
  whole turn at any $s\ne0$. Two independent relative turns would
  give a rational relation among the three logarithms.
* For any positive integer $Q$ and fixed label increment $h$, some
  $1\leq j\leq Q^{N-1}$ gives
  $G(jh)>N[1-(2\pi/Q)^2]$. This uses simultaneous approximation on
  the relative phases. The proximity bound itself needs no primality.
* Every threshold below $N$ is exceeded at arbitrarily large labels.
  A distinct pair also reaches opposition arbitrarily far out. This
  leaves at least two units behind, giving $G\leq N-2$. For thresholds
  from $N-2$ up to but excluding $N$, Lean constructs an infinite
  sequence of separated low and high configurations.

The ordered labels select a traversal for this last construction.
$G(-s)=G(s)$, so it cannot select a preferred direction. The fixed
logarithmic slopes describe free configurations. Attraction or a
receiver that changes the modes could alter the recurrence.

[PrimeCapture](../lean/mathlib/Unification/RegistrationSpine/PrimeCapture.lean)
and [PrimeEncounters](../lean/mathlib/Unification/RegistrationSpine/PrimeEncounters.lean)
contain the separation, search and rearming proofs.

## What information is acquired?

Two coherent banks can encode a relative sign by producing outputs
$a$ and $b=\pm a$. Either sign gives the same receiver energy.
Comparing $|a+b|^2$ and $|a-b|^2$ recovers the sign for $a\ne0$.
The comparison survives multiplying both ports by the same nonzero
complex number. It needs a second signal but no absolute phase.

[CommitInformation](../lean/mathlib/Unification/RegistrationSpine/CommitInformation.lean)
gates a reversible bit flip on sufficient received energy. An enabled
write into a blank cell copies the sign. For an equiprobable input
the cell gains one bit of correlation with the source and joint entropy
is unchanged. Applying the same operation again undoes the write. A
durable copy requires protection from that inverse. A single bank with
no second distinguishable alternative can transfer energy without
conveying this bit.

## When does departure need external work?

Leaving a more aligned configuration costs potential energy. An ideal
approach releases exactly the same amount. If the system retained that
energy, it can pay for departure. For three distinct prime logarithms
and a free family starting at the origin, the available drop from a
configuration $x$ to some arbitrarily late label can meet any demand
$q<JV(x)$. Equality is excluded by the absence of exact reunion.

Now include a supply $W$, change in other stored energy $\Delta$, and
heat $Q$ delivered to the bath. Assume mean energy balance in consistent
units and $m$ complete uniform binary write/reset cycles in the
[specified memory model](../lean/mathlib/Unification/Landauer.lean).
The reset returns each cell to blank without using source side
information. The blank write alone has no positive lower bound here.
For context on the role of the memory model, see
[Sagawa and Ueda (2009)](https://doi.org/10.1103/PhysRevLett.102.250602).

$$
W=J[V(y)-V(x)]+\Delta+Q,\qquad
m k_BT\log 2+\Delta\leq W+J[G(y)-G(x)].
$$

[CommitWork](../lean/mathlib/Unification/RegistrationSpine/CommitWork.lean)
gives three consequences.

1. If $W\leq0$ and other energy stores do not decrease, a nonempty
   batch of these resets strictly increases $G$. This gives a direction
   on allowed comparisons. At most $JV(x)/(k_BT\log 2)$ such bits can be
   recycled from this reserve.
2. Returning to $x$ without depleting other stores requires
   $W\geq m k_BT\log 2$. Reversible alignment alone has zero net
   potential cost over the round trip.
3. On the departure leg from $G>N-1$ to $G\leq N-2$,
   $W-\Delta>J+m k_BT\log 2$ when these resets are charged to that leg.
   The strictly positive $J$ contribution can come from an earlier
   deposit. The reset heat cannot also be spent on departure.

This gives an obstruction to an indefinitely self-powered recycling
clock with finite stored energy. It does not price a reversible copy
as an erasure, or derive an arrow from the sign of the phase force.

## Numerical comparison at fixed fractional thresholds

To check whether the count falls only because the residual allowance
stays fixed, use a second test. Trigger at $G/N>0.75$, then rearm only
at $G/N\leq0.5$. Start disarmed and scan $0\leq s\leq100{,}000$.
This counts separated opportunities for comparison, with no feedback
or readout cost in the free phase family.

| Modes | Log primes | Equally spaced | Square roots of primes | Curved spacing |
|---:|---:|---:|---:|---:|
| 3 | 5,199 | 7,291 | 5,231 | 5,241 |
| 4 | 2,718 | 6,646 | 2,688 | 2,679 |
| 6 | 580 | 5,958 | 560 | 533 |
| 8 | 89 | 5,118 | 101 | 78 |
| 12 | 2 | 4,221 | 1 | 0 |
| 16 | 0 | 3,477 | 0 | 0 |

For each $N$ all four lists of slopes have the same span as the
logarithms of the first $N$ primes. Subtract the common offset and
rescale each list to this span. The non-prime controls use $u$ and
$(e^u-1)/(e-1)$ with $u=i/(N-1)$, $0\le i<N$. The equally spaced
differences all share a fundamental. The curved control also exhibits
rare encounters. This experiment does not establish a unique role for
primes or a universal scaling exponent. Zero means no rearmed hit in this
finite range. It is consistent with the unbounded-label theorem.

**Sampling matters.** With eight log primes, steps of one and one half
gave 59 and 81 hits. The adaptive check found 89.
[CaptureResolution](../lean/mathlib/Unification/RegistrationSpine/CaptureResolution.lean)
proves that the change in $G/N$ is at most the slope span times the
absolute label difference. The Rust experiment bounds each interval
using its midpoint, subdivides when a state change remains undecided
and fails explicitly if the interval cannot be resolved. Starting
subdivision at widths 1 and 7 gave identical counts in every column.
The analytic envelope is formalized. The numerical evaluation uses
floating point with a guard band and is not a certified interval proof.

Run [prime_capture.rs](../rust/src/bin/prime_capture.rs) from the repository root.

```sh
cargo run --release --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin prime_capture
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin prime_capture
```

The [registration spine](REGISTRATION_SPINE.md#source-map-and-replay)
includes the Lean modules. The next physical problem is to show
that the receiver, the mode changes it causes and the replenishment
of its energy reserve can sustain these encounters in one coupled
model. The free labels and the balance laws impose separate constraints.
