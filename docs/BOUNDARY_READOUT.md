# How much does one oscillator reveal?

Place a detector on the lowest mode of the [reversible octave cascade](HARMONIC_CASCADE.md).
It measures only that mode's energy once per cycle. For every finite horizon there
are records that leave the next reading undecided. Yet under explicit conditions the
entire exact future record identifies the infinite initial state.

A detector with a fixed positive floor has a different limit. It can
miss a whole unit of energy forever, even with perfect measurements
above the floor and unlimited time. These three conclusions concern the
same evolution.

## Model and measurement

Work in the real rotating frame. Cell $j$ contains the signed
amplitudes $(a_j,b_j)$ of modes $2j$ and $2j+1$. The total energy
$\sum_j(a_j^2+b_j^2)$ is finite. A cycle acts on the disjoint pairs
within cells and then on the pairs joining successive cells, leaving
the lowest mode untouched in the second layer. The gate on either
layer is

$$
 G(a,b)=(L,U)=\left(\frac{a}{s+b}, b+\frac{a^2}{s+b}\right),
 \qquad s=\sqrt{1+a^2+b^2}.
$$

It is invertible and preserves pair energy. The interaction strength,
the energy-dependent choice of sampling time and the order of the
layers are fixed as in the cascade. Results below refer to integer
cycles of this specified map. The observation is $R_t=a_0(t)^2$.

## What consecutive samples reveal

Take $A=a^2$ and $B=L^2$. Whenever $a\ne0$, the positive denominator
$D=s+b$ is $\sqrt{A/B}$. Since $(s-b)(s+b)=1+A$, we obtain

$$
 b=\frac{D^2-1-A}{2D},\qquad U=b+\frac{A}{D}.
$$

The [decoder](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryGate.lean)
recovers the **sign** of the neighbor even though the two observations
are energies. On the lowest mode these are just $R_t,R_{t+1}$. At the
next layer, $U_j(t)$ is the lower input and $b_j(t+1)$ its output.
Applying the same identity recovers $L_{j+1}(t)$ and $a_{j+1}(t+1)$.
Repeat until the readings run out.

The [finite window theorem](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryCone.lean)
compares two trajectories with the same data. With $N$ consecutive
readings starting at zero, the first $N$ amplitudes at time
$\lfloor(N-1)/2\rfloor$ agree, apart from the sign of the fundamental.
In particular three readings determine modes 0 through 2 at tick 1,
with this sign qualification. This is a reconstruction at the center
of the observation window. Its samples include times later than the
state being reconstructed.

The [probe condition](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryTrace.lean)
requires $a_j(t)$ and $U_j(t)$ on the reference trajectory to be
nonzero for $j\le t$. It follows automatically from an aligned initial
state (all amplitudes nonnegative) with $a_0(0)>0$. The competing
trajectory can have arbitrary signs. Without a probe the conclusion
can fail. For example, if $a_0(0)=0$ every observation is zero.

## Why an infinite future suffices

Taking increasingly long windows recovers cell $j$ at all times
$t\ge j$, subject to the same sign ambiguity. This still leaves a
question about cells far from the detector at time zero.

The key [two-point identity](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryLipschitz.lean)
uses the nonlinearity of the gate. With $s_b=\sqrt{1+a^2+b^2}$,

$$
 (L(a,b)-L(a,c))(s_b+s_c)=(c-b)(L(a,b)+L(a,c)).
$$

If both pair energies are bounded by $M$, the magnitude of each
lower output divided by its $s$ is at most $q=\sqrt{M/(1+M)}<1$.
Thus varying the second input at fixed first input changes the lower
output by at most $q|b-c|$. The inverse uses the same formula with a sign
change. This contraction concerns a particular input and output with
the other input fixed. It is compatible with conserved total energy.

Now suppose the two records agree and the states agree through
$j\le t+k$, allowing the boundary sign. On the next diagonal
$j=t+k+1$ the inverse across-cell update has a known common first input.
The within-cell inverse also has a common first input, fixed by the
already recovered cells. Consequently the absolute difference $d_t$
of the two even amplitudes on this diagonal satisfies
$d_t\le q^2 d_{t+1}\le q d_{t+1}$. Both trajectories have finite,
conserved energy, so $d_t$ is bounded at all future times. Iteration
forces $d_t=0$. Undoing the two gates recovers the odd amplitude too.

[Induction on the diagonals](../lean/mathlib/Unification/HilbertHydrodynamics/BoundarySweep.lean)
reaches every initial cell. The [exact record theorem](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryReadout.lean)
proves both directions. With the probe condition, the whole record
agrees exactly if and only if the two initial states agree up to the
fundamental sign. A known nonnegative sign fixes the remaining ambiguity.
The proof gives uniqueness from an infinite record. It supplies no
finite stopping rule for reconstructing the infinite initial state.

## Why prediction can still fail

Fix one reference state $a_j=b_j=2^{-j}$ with total energy $8/3$.
For any $k\ge0$ there are two alternative preparations.

* Swap $b_k$ and $b_{k+1}$. Both preparations remain aligned and
  have exactly the same total energy.
* Negate only $b_k$. Now even the individual mode energies and the
  initial inverse-frequency weighted population agree.

In both cases the first difference in the boundary reading occurs
**exactly at tick $k+1$**. The [first arrival proof](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryFront.lean)
propagates a difference through the intervening gates and shows that
it survives every step. Hence [no function of the readings through
tick k](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryForecast.lean)
predicts the next reading correctly on the entire aligned class, even
with the stated fixed total and initial fundamental. The alternative
depends on the horizon. An exact difference can be very small.

## A detector that waits forever

Report zero whenever $R_t<\varepsilon$ and report $R_t$ exactly
otherwise. Choose the seed with unit fundamental and everything else
zero. Its reading decreases to zero. Take $k$ with $R_k<\varepsilon$.
Add a unit pulse at the odd mode of any cell $r>k$.

Before and through tick $k$ the extra pulse cannot yet affect the
record. From then on, monotonicity keeps every one of these readings
below the floor. The [floor theorem](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryPrecision.lean)
therefore gives infinitely many states of total energy two with
identical reported futures. Two different pulse locations differ by
a full unit in one coordinate. The exact record theorem forces their
uncensored readings to differ eventually. This also rules out uniform
recovery of the full state in norm from uniformly approximate readings
on this class.

## A jump without a singularity

Consider the family of initial amplitudes
$(1,s,\sqrt{1-s^2},0,\ldots)$ for $0\le s\le 1$. Every preparation
has total energy 2 and the same initial reading 1. After one cycle,

$$
 R_1(s)=\frac{1}{(\sqrt{2+s^2}+s)^2}.
$$

As $s$ decreases to zero, the raw histories converge **uniformly over
all future ticks** to the history at zero. To see this, choose a tick
when the reference reading is small. Continuity covers the finite
prefix through that tick. Monotonicity keeps both tails small thereafter.

With a detector that reports zero below $1/2$ and passes all other
values unchanged, the reported first reading after the initial one is
$1/2$ at $s=0$ and zero for every $s>0$. The
[proof](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryThreshold.lean)
combines `bend_ready`, `raw_uniform` and `threshold_jump`. The jump is
in the reported value as the preparation varies. This discrete example
establishes no singularity of a continuous-time trajectory or fluid.

There is a direct way to test that explanation. Move the detector floor
to $f$. Solving $R_1(s)=f$ places the crossing at
$s=(1-2f)/(2\sqrt f)$ when that value lies in the preparation interval.
The numerical control brackets the predicted crossing at floors 0.4,
0.3 and 0.2. This numerical check uses the formula derived above.

## What fixes the prime?

For a prime $p$ use $\omega_i=2^i\log p$ for mode $i$. The update in
energy amplitudes $z_{2j}=a_j,z_{2j+1}=b_j$ does not contain $p$.
The boundary energy alone cannot distinguish two assignments of this
scale. One independent measurement of the initial population
$P_p=\sum_i z_i^2/\omega_i$ gives

$$
 (\log p)P_p=\sum_i 2^{-i} z_i^2 .
$$

The [calibration theorem](../lean/mathlib/Unification/HilbertHydrodynamics/BoundaryCalibration.lean)
combines this identity with exact identification. Given the assumed
frequency law, a nonzero aligned fundamental, a complete exact trace
and one such population reading, the state and prime are unique among
finite-energy alternatives with nonnegative fundamental. The argument
also works at the level of a positive base frequency. It does not
explain why nature should choose prime labels.

## Checks and scope

Import `Unification.HilbertHydrodynamics.BoundaryCalibration`.
The main declarations in `HilbertSpine.Harmonic` are `center_prefix`,
`center_extra`, `exact_record`, `no_finite_forecast`,
`permanently_hidden`, `raw_uniform`, `threshold_jump` and
`joint_identification`.

Run [the numerical control](../checks/verify_boundary_readout.py) with
`python3 checks/verify_boundary_readout.py`. It compares direct evolution
and reconstruction, varies the arithmetic precision and tests both
alternatives above. The right endpoint is beyond the range needed for
each observation. With a floor of 0.01 the seed falls below threshold
at tick 7. Adding a unit pulse at mode 17 or mode 19 gives identical
reported records. Their uncensored energies at tick 24 differ by
about $4.07\times10^{-27}$. The calculation checks a finite interval.
The Lean theorem covers every later tick as well.

For context, [Dynamical Sampling: A Survey](https://doi.org/10.1007/s44007-026-00215-y)
discusses recovery from repeated observations. [Beinert and Hasannasab](https://arxiv.org/abs/2103.10086)
study recovery of signals and systems from phaseless data via Prony's
method. The proof here uses the specific nonlinear gate and alternating
layers above. The loss of information at a threshold is an observation
effect. The results do not select a thermodynamic arrow or give an
observer access to future measurements.
