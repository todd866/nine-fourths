# Which questions can a fluid clock answer?

Four position readings can identify when a particular fluid band was
prepared, given exact data and a calibrated model. Now allow a small
error in every reading. Even a bank of detectors watched forever can
give an arbitrarily large timing error. Yet the same four readings can still
settle which side of zero a specified amplitude lies on, provided it
is far enough from zero.

The common Lean entry point is
[OscillatorySpine](../lean/mathlib/Unification/HilbertHydrodynamics/OscillatorySpine.lean).
For the experiment start with
[ClockSpine](../lean/mathlib/Unification/HilbertHydrodynamics/ClockSpine.lean).
The clock results are in `HilbertSpine.ShearSector`.

## Two times in one experiment

Use `s` for time spent preparing the state and `t` for time since
the detector was released. Fix a known exponent σ > 1. The prescribed shear carries
coefficients ±ib at ±(0,0,2). Prepare the variable part on modes
(0,1,2j), with their conjugate partners.

```text
x_j(0) = sqrt(Λ(j) / j^σ) sin(s log j)       for j ≥ 2
x_j(0) = 0                                  for j ≤ 1
Λ(p^a) = log p for p prime and a ≥ 1, and Λ vanishes elsewhere.
```

The [initial field](../lean/mathlib/Unification/HilbertHydrodynamics/ClockPreparation.lean)
uses one quadrature of a square-summable arithmetic orbit. The other
quadrature accounts for the rest of its squared norm. In the chosen
[phase law](../lean/mathlib/Unification/HilbertHydrodynamics/ClockBeat.lean),
the difference between the rates at j and 1 is log j. A unit reference
phase is supplied separately because the amplitude at 1 starts at zero.
This construction imposes a prime-weighted preparation. It gives no
reason why an arbitrary flow would select it.

After release use the [reciprocally coupled shear](RECIPROCAL_SENSING.md)
with zero fluid viscosity. The detector starts at rest at the origin.

```text
x'_j = b(x_{j-1} − x_{j+1}) − g p 1_{j=1}
q'   = p
p'   = 2g x_1 − ω² q − γ p
```

Here q is the measured position. A cube of radius 2n retains |j| ≤ n
with exterior zeros. For n ≥ 1 these are actual Galerkin solutions in
the specified shear sector. For each fixed preparation they converge
to the bilateral solution uniformly on bounded forward time intervals
(`clock_experiment`).

The [octave test](../lean/mathlib/Unification/HilbertHydrodynamics/ClockOctaves.lean)
keeps phase and transport distinct. At j = p^(2^k), squaring the relative
phase gives the phase at j². For a separate test with an isolated input
of amplitude a at j, the initial amplitude derivative is ba at j+1 and
zero at j². The first possible position response is derivative j+1,
equal to 2g(−b)^(j−1)a. Doubling the preparation frequency supplies
no direct transfer term in this evolution.

## What is exact?

Assume known dynamics with b and g nonzero.

| Question | Checked result |
| --- | --- |
| What is the smallest even cube radius for which the entire exact position trace on (0,T) identifies s, for T > 0? | **10**. For n ≤ 4, arbitrarily late pairs produce identical projected trajectories. For n ≥ 5, derivatives through order six suffice. See `clock_cutoff_iff` and [ClockThreshold](../lean/mathlib/Unification/HilbertHydrodynamics/ClockThreshold.lean). |
| How many ordinary observations suffice at radius 10? | Some fixed set of at most four times inside (0,T) works for every s. The schedule works separately for each known σ. The inverse is uniformly continuous on any fixed compact preparation range. See [clock_schedule](../lean/mathlib/Unification/HilbertHydrodynamics/ClockReadout.lean). |
| What does the uncut system reveal? | An exact position trace on any nonempty open interval determines s in this family (`full_clock_unique`). General shear bands have an invisible symmetry. |
| How large is the conventional full record? | At radius 10 the three-component cube has 3 × 21³ = 27,783 slots, counting redundancies. Under the two explicit rate and balance premises in `clock_at_record_scale`, the ratio of the full count to R^(9/4) tends to 24 and the largest even subcube eventually identifies s. |

The [reason for the cutoff](../lean/mathlib/Unification/HilbertHydrodynamics/ClockSines.lean)
is visible in the indices. Two times can differ by a full turn at 2
and hence two turns at 4, while their angles at 3 are reflections
with equal sine. Site 5 supplies a third independent prime. Of the
three equalities of sines, at least two must agree on the same
alternative, whole turns or reflections. Distinct prime logs have
irrational ratio, ruling out joint reflections and forcing zero time
difference for joint whole turns. Successive derivatives of the detector
position isolate the sites in order.

These are statements about one family of initial conditions. Four is a
sufficient sample count. The full record count gives no lower bound on
that number, on bits, or on heat. The rate laws do not follow from this
experiment. The results address neither general three-dimensional
regularity nor the cost of matrix multiplication. For context on stable
recovery of a whole state from time samples, see
[Dynamical Sampling: A Survey](https://link.springer.com/article/10.1007/s44007-026-00215-y).

## What survives noise?

Assume ω > 0 and γ ≥ 0. Give a decoder the entire forward trace of
(q,p,x₂) from the infinite band together with q from **every** cube
n ≥ 1. Allow every coordinate at every time an absolute error below
the same ε > 0. Fix any earlier preparation. Arbitrarily late
preparations give records within ε of that earlier record. A decoder
handed the earlier record has a fixed answer, so its worst possible
timing error is unbounded. This is a deterministic worst-case claim
on an unbounded preparation range.

The proof combines a norm return of the prime preparation with the
energy inequality for differences of solutions, uniformly in observation
time and cutoff. See [unbounded_clock_error](../lean/mathlib/Unification/HilbertHydrodynamics/ClockFuture.lean).
An infinite list of incommensurate frequencies in this model still
permits arbitrarily good returns. No irreversible loss follows from
infinite dimension alone. The [mean dimension calculation](ORBIT_DIMENSION.md)
shows why even a generic faithful history would not fix this timing problem.

## A concrete task with an error guarantee

Take n = 5, b = 1, g = 3/4, ω = log 2 and γ = 3/25. Measure q at
H/4, H/2, 3H/4 and H. Write A for the four-by-four linear map from the
initial amplitudes at 2,3,4,5 to these readings. The following bounds
come from a separate [rational arithmetic check](../checks/verify_prime_clock.py).
The Lean existence theorem leaves the times unspecified.

| H | Bounds on the infinity norm of the true inverse | Upper bounds on absolute row sums of the printed decoder, sites 2 to 5 |
| --- | ---: | --- |
| 1 | 447,654 to 447,655 | 1,249 · 23,143 · 166,735 · 447,655 |
| 8 | 38 to 39 | 26 · 31 · 39 · 25 |

At H = 8, position errors at most 0.0001 give amplitude errors below
0.0039 plus 10⁻²⁰ for inputs bounded by one. **Any site whose initial
magnitude is at least 0.004 therefore has a reliable sign.** The site
can be chosen after the readings have been taken. The guarantee assumes
the exact stated dynamics and sampling times. Calibration and timing
errors would need their own bounds.

The check encloses log 2 by the atanh series at 1/3. It propagates
integer rounding and coefficient errors through 160 Taylor terms for
each response column, bounding the tail by twice the first omitted
scalar term at 24. The generator has infinity norm at most 3 and times
are at most 8. For the candidate decoder C it bounds the maximum row
sum of |I − CA| by r < 10⁻²⁰. Thus the error for input x and additive
noise e is at most r‖x‖∞ + ‖C‖∞‖e‖∞. The residual also bounds the true
inverse norm between ‖C‖∞/(1+r) and ‖C‖∞/(1−r).

As a numerical illustration at σ = 2, set k = 110534 and choose two
preparation times with difference 2πk/log 2 and sum (4k+1)π/log 3.
They are over a million time units apart. In the radius-10 cube their
first three populated sites agree and site 5 differs by about 2.49 × 10⁻⁷.
The maximum sampled position gap at H = 8 is about 2.65 × 10⁻⁷. This
particular finite example is separate from the all-cutoff existence proof.

## Reproduce from the repository root

```sh
python3 checks/verify_oscillatory_spine.py
python3 checks/verify_prime_clock.py --matrices
(cd lean/mathlib && lake build +Unification.HilbertHydrodynamics.OscillatorySpine)
```

The first check follows the imports from the single entry point and
fails on a disconnected Hilbert module or a local import cycle. The
second uses Python 3.10+ with the standard library. The final command
builds the common Lean dependency graph. The repository-wide audit
remains a separate check.
