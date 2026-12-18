# What a measurement between ticks can reveal

A detector reads one number between zero and one at the end of each
cycle. Even an exact record of every past cycle leaves its next reading
completely open. In this model one additional measurement, taken
three quarters of the way through the cycle, determines that reading.

The two measurements have different physical meanings. The usual
detector reads a phase quadrature. The extra sensor measures the
squared magnitude of the same port. With a bound on the error of the
extra sensor, we can calculate the best prediction attainable from the
entire past and that measurement.

The [common Lean entry](../lean/mathlib/Unification/HilbertHydrodynamics/OscillatorySpine.lean)
imports [the exchange proof](../lean/mathlib/Unification/PrimePulseSpine.lean).
The earlier [transport example](PRIME_TRANSPORT.md) specified a shift.
Here two successively activated sets of neighbouring oscillators produce
the same update. The choice of neighbours, timing of the switches and
the independent initial phases are still inputs.

## How one pair moves

Consider two ports with positive baseline actions A and B, where action
means squared magnitude. In each port remove its fixed phase offset
and write the resulting unit phase as exp(iθ) or exp(iφ). The permitted
angles run from 0 to π/2. The detector value corresponding to θ is
cos θ. Set c = min(A,B)/π.

Hold the mean angle fixed. For the relative angle q and signed action
change J at the first port use the Hamiltonian

```text
H(q,J) = J²/(2c) + c q²/2
q′ = J/c                  J′ = −c q
q(0) = θ − φ              J(0) = 0.
```

The [equations](../lean/mathlib/Unification/PrimeExchange.lean)
have a [unique differentiable solution](../lean/mathlib/Unification/PrimeExchangeUnique.lean)
on the real line. It is q(t) = (θ−φ) cos t and J(t) = c(φ−θ) sin t.
The angles are (θ+φ±q)/2 and the actions are A+J and B−J.

| Time | Angles in the local frames | First action | First action rate |
|---|---|---|---|
| 0 | θ, φ | A | c(φ−θ) |
| π/2 | both (θ+φ)/2 | A+c(φ−θ) | 0 |
| π | φ, θ | A | c(θ−φ) |

At alignment the amount transferred has its greatest magnitude.
The instantaneous rate vanishes. The aligned angles are measured
relative to the local frames, so the raw complex phases can differ.
The port actions return to baseline while the angles exchange places.
For a physical comparison, [Smerzi and colleagues](https://arxiv.org/abs/cond-mat/9706221)
study a phase difference and a population imbalance in a different
two-mode model. The quadratic law here is a modelling choice.

## How local interactions produce the shift

On each of d channels place the integer sites in this order along a
half-line. The brackets show the pairs active during each interval.

```text
position       0    1    2    3    4    5    6   …
site           0   −1   +1   −2   +2   −3   +3   …
first          0  [−1   +1] [−2   +2] [−3   +3]  …
second        [0   −1] [+1   −2] [+2   −3] [+3   …
```

For the first π units of time pair j with −j, leaving zero idle.
For the next π pair j with −j−1. The value arriving at j started at
−(−j−1) = j+1. [The ordering proof](../lean/mathlib/Unification/PrimeFolding.lean)
shows that the edges are adjacent in this layout. It also tracks the
inward and outward motion through the reflecting end. The construction
changes the geometry of the wire. It gives no local implementation on
the original straight integer line. A related issue for quantum walks
and cellular automata is treated by [Gross, Nesme, Vogts and Werner](https://arxiv.org/abs/0910.3675).
The model here is a classical dynamics on a restricted set of states.

Each site and channel is assigned a different prime p. Its baseline is
A = log(p)/p^σ with σ > 1. The static phase offsets ensure that
the normalised complex value arrives from the next site with the
factor exp(−ia log p). The rest of the von Mangoldt preparation,
including higher prime powers, stays fixed. The assignment of primes
to sites is arbitrary. Setting a = 0 gives the same transport rate.

The [Hilbert path](../lean/mathlib/Unification/PrimePulse.lean)
is jointly continuous in the initial sequence and the pulse time.
Every positive port retains at least half its baseline action.
The sum of all actions stays constant throughout both pulses.
[At time 2π](../lean/mathlib/Unification/PrimePulseCycle.lean)
the sampled map is reversible and has mean dimension d per cycle.
The proof concerns successive completed cycles. It gives no autonomous
flow on the whole ambient Hilbert space.

## Which energy is conserved?

- The two actions sum to A+B throughout a pulse.
- Each active pair keeps H fixed. Summing H over ports counts each
  edge twice. This [sum is finite](../lean/mathlib/Unification/PrimePulseBudget.lean)
  and at most π/8 times the total prepared action. Changing the active
  edges can change the Hamiltonian. Also 1/c grows without bound along
  the wire, so a common pulse duration entails a nonuniform coefficient.
- Weight the actions by their original log frequencies. For distinct
  primes p and r, the change in this two-port energy is
  (log p − log r)J. It resets to zero at each pulse boundary. At the
  detector's alignment it is nonzero [exactly when the next reading
  differs from the current one](../lean/mathlib/Unification/PrimePulseEnergy.lean).

This gives a test across whole families of initial states. Take any
surjective dynamics represented injectively in this model, with one
update corresponding to a completed cycle. If every observed pair has
its baseline frequency-weighted energy at alignment on every represented
state, the dynamics is the identity. Indeed each reading then agrees
with the next one. Surjectivity propagates this equality through the
past as well, and the two-sided record determines the state.

Consequently a positive mean dimension on a compact metric subsystem
requires a transient change somewhere in this two-port energy. The model
leaves open how a controller or other modes would balance that change.
There is no conclusion about net dissipation, heat or a preferred time
direction.

## The exact noise limit

At time 3π/2 the second pairing puts the origin beside the incoming
phase. Write x for the current quadrature and y for the next one.
With θ = arccos x, φ = arccos y, the origin's action is

```text
M = A + c(φ−θ)            y = cos(θ + (M−A)/c).
```

Assume an exact clock, calibration and completed past. Only m, the
extra action reading, has uncertain error, with |m−M| ≤ ε. Clip the
interval θ + (m−A)/c ± ε/c to [0,π/2]. Average the cosines of its two
endpoints. The [sharp worst-case error](../lean/mathlib/Unification/PrimePulseRisk.lean)
of that estimator is

```text
sin(min(2ε/c, π/2)) / 2.
```

No estimator can improve it, even one chosen separately for each
complete past. The widest possible spread of cosines occurs at the
π/2 end of the angle interval. Two such angles can produce the same
noisy action measurement, and both occur on actual Hilbert states
having that past. This supplies the lower bound.

At ε = min(A,B)/12 the optimal error is 1/4. At ε = min(A,B)/4
it reaches 1/2, the error of always answering 1/2. The threshold is
sharp for this measurement protocol. The extra reading is a causal
signal obtained after the incoming phase has started interacting with
the detector. It gives no access to information from a later time.

## Replay

```sh
(cd lean/mathlib && lake build +Unification.HilbertHydrodynamics.OscillatorySpine)
python3 checks/verify_prime_exchange.py
```
