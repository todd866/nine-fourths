# From alternating prime oscillators to a continuous flow

Start with a unit pulse at mode zero. The [two-layer gate](HARMONIC_CASCADE.md)
can move it at most two sites in a tick. In the continuous model, **mode
three is positive at every positive time**. So are all the higher modes.
This gives a way of distinguishing the two dynamics even when they agree
on total energy and the long-time fate of every finite projection.

There is also an exact connection. Rescale the strength of the original
gate by the step length. For any fixed positive duration the resulting
trajectories converge in Hilbert norm to the continuous solution as the
step length tends to zero. No truncation of the Hilbert space is needed.

The [Lean entry point](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousSpine.lean)
is `Unification.HilbertHydrodynamics.ContinuousSpine`. All the statements
below use the namespace `HilbertSpine.Harmonic`.

## Where the equation comes from

Use the real energy amplitudes $x_j$ in the rotating frame of the
[existing ladder](OSCILLATOR_SPINE.md), with $x\in\ell^2(\mathbb N;\mathbb R)$.
For a prime $p$, the occupation labels are $p^{2^j}$ and the angular
frequencies are $2^j\log p$. Doubling the phase makes one mode's square
resonant with the next mode.

The [classification](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicSpectrum.lean)
restricts a real quadratic interaction that respects free phase rotation
and preserves the pair energy to one complex coefficient per bond.
Normalize the upper response at $(1,0)$ to one at every bond. On real
inputs the two contributions become $(-ab,a^2)$. Now add the rates
from both incident bonds at the same time. With $x_{-1}=0$ this gives

$$
   \dot x_j=x_{j-1}^2-x_j x_{j+1},\qquad j\ge 0.
$$

`unit_bonds` gives an example satisfying the premises. `incident_eq` and
`driven_unique` show that *every* family obeying them and the specified
addition rule gives the same unique global trajectory from each input.

These assumptions fix which products interact, their strength and how
they combine. A zero coefficient is possible before calibration. Equal
strength across the ladder is an extra restriction even after fixing the
time unit. The prime scale drops out of this rotating-frame equation and
returns in the frequency-weighted population. The dynamics alone cannot
identify the base prime.

## Existence on the full space

For the [velocity](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousLadder.lean)
$V$, shifting the index in an absolutely convergent series gives
$\langle x,V(x)\rangle=0$. The bilinear product bound gives

$$
 \|V(x)\|\le 2\|x\|^2,\qquad
 \|V(x)-V(y)\|\le 2(\|x\|+\|y\|)\|x-y\|.
$$

[First solve](../lean/mathlib/Unification/HilbertHydrodynamics/BoundedEvolution.lean)
the auxiliary equation with velocity $V(x)/(1+\|x\|)^2$. This field is
[bounded and globally Lipschitz](../lean/mathlib/Unification/HilbertHydrodynamics/RadialControl.lean).
Picard solutions on expanding intervals agree on their overlaps. The
norm stays constant, so one constant time change for the entire state
recovers the original equation. [The resulting flow](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousEvolution.lean)
$S_t$ exists for every real $t$, has inverse $S_{-t}$ and satisfies
$S_t(cu)=cS_{ct}(u)$ for any real $c$. All these statements allow signed data.

## What a finite observer sees

Write $P_j=\sum_{i=0}^j x_i^2$. For nonnegative initial data an integrating
factor preserves nonnegativity for forward time. The interior currents cancel, giving
[the exact flux](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousFlux.lean)

$$
  P_j'=-2x_j^2x_{j+1}.
$$

This makes each $P_j$ nonincreasing. Why must its limit be zero?
Let $R=\|x(0)\|$. If $x_j^2$ stayed above some $c>0$, the combination
$c x_{j+1}-R P_j$ would grow at rate at least $c^2$, yet remain bounded
above by $cR$. This contradiction and induction over $j$ give
[escape through every fixed cut](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousEscape.lean).

For a nonnegative initial state $u$ and energy $E=\|u\|^2$, the same trajectory satisfies

$$
 \|S_tu\|^2=E,\qquad
 \langle v,S_tu\rangle\to0 \quad(v\text{ fixed}),\qquad
 \|S_tu-u\|^2\to2E \quad(t\to+\infty).
$$

The [test-vector proof](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousReadout.lean)
allows $v$ to have infinite support. The population
$\sum_j x_j^2/(2^j\log p)$ also tends to zero. Taking resolution to infinity
at each finite time recovers $E$. Taking time to infinity with resolution
fixed gives zero. No energy is lost at a finite time.

[Time reversal](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousFront.lean)
keeps the fundamental and negates every higher amplitude. It conjugates
$S_t$ to $S_{-t}$. On the unit pulse every prefix energy is exactly even
in time. The same disappearance occurs in both directions away from the
preparation. A thermodynamic orientation requires further input.

## How the two dynamics agree and differ

Let $C$ be the earlier `hilbertCycle`, and apply the [scaled step](../lean/mathlib/Unification/HilbertHydrodynamics/RescaledCycle.lean)
$C_h(u)=C(hu)/h$ for $h>0$. Thus $C_1=C$. For $T>0$, $n\ge1$ and
$R=\|u\|$, the [refinement theorem](../lean/mathlib/Unification/HilbertHydrodynamics/FlowRefinement.lean)
gives the following bound for **every** coordinate $j$, including on signed data.

$$
 \left|(C_{T/n}^{\,n}u)_j-(S_Tu)_j\right|
 \le \frac{30 T^2 R^3 \exp(4TR)}{n}.
$$

The [pair estimate](../lean/mathlib/Unification/HilbertHydrodynamics/BondEstimate.lean)
keeps the change between the layers in the [cycle estimate](../lean/mathlib/Unification/HilbertHydrodynamics/CycleEstimate.lean).
A [mean-value estimate](../lean/mathlib/Unification/HilbertHydrodynamics/FlowEstimate.lean)
bounds the continuous remainder. Discrete Grönwall then controls the
accumulation of the two errors. Coordinate convergence and equality of
norms imply strong convergence to $S_Tu$. The displayed rate concerns
individual coordinates. It gives no uniform-in-time bound.

For nonnegative data with $u_0>0$, multiplying each coordinate by
$\exp(\int_0^t x_{j+1}(s)\,ds)$ gives a derivative equal to that factor
times $x_{j-1}^2$. Starting from the fundamental, this proves strict
positivity at every higher index for $t>0$. For the discrete gate, `tick_third`
gives exactly zero for mode three of the unit pulse after a single
tick. `tick_ne_stream` excludes equality with the continuous state at
*any* positive time. The discrete [finite-history result](BOUNDARY_READOUT.md)
uses finite propagation. Its proof cannot simply be carried across this limit.

## Checks and scope

Run `python3 checks/verify_continuous_transfer.py` for a 20-site numerical
comparison against independent fourth-order Runge–Kutta integration.
The final site retains energy. For the aligned test at time one, the
Euclidean discrepancy decreases from about 0.385 for one step to
0.000781 for 512 steps. The pulse gives mode-three amplitude about
0.00883 in the continuous calculation. These numbers describe the finite
control. The infinite results above are proved in Lean.

After building the library, run `lake env lean ../../checks/OscillatorEdges.lean`
from `lean/mathlib` to check the compiled dependencies of the old and
new proofs. This optional check remains outside the proof library.

The interaction has the form of a dyadic shell model. The unit coefficients
are important. [Barbato, Flandoli and Morandin](https://arxiv.org/abs/0811.1689)
study dissipation in an inviscid model with growing transfer coefficients.
[Zhang's 2026 preprint](https://arxiv.org/abs/2609.21312) studies regularity
thresholds in viscous dyadic models. Those settings require different
estimates. Here the real amplitudes have no specified three-dimensional
spatial velocity field or viscous term. The proof supplies no Navier–Stokes
singularity or identification with the Fourier flow.
