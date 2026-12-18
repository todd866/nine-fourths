# When moving a sensor reveals more than waiting

Two smooth periodic flows can agree at every point of a uniform sampling
grid throughout their entire inviscid history. A single reading between
the grid planes can distinguish them. In a related viscous calculation,
waiting at one point can also work. The difference comes from diffusion.

This example separates two questions. What does a flow make observable
at a given position? What could a moving system learn by changing that
position?

## The fixed grid

Use periodic coordinates $(X,Y,Z)$ with period $2\pi$. For a positive
integer $L$, set $M=4+2L$, choose $a=+1$ or $-1$, and write

$$
V(Z)=-2b\sin(2Z),\qquad
F_a(Y,Z)=2\cos(Y+2Z)+2a[\cos(Y+4Z)-\cos(Y+MZ)].
$$

Take the velocity to be $(U,V,0)$ with $U(t,Y,Z)=F_a(Y-tV(Z),Z)$.
There is no dependence on $X$. The velocity is divergence-free.
With constant pressure the Euler equation reduces to
$U_t+V U_Y=0$. The shear transports each plane at its own velocity.

On every plane $Z=j\pi/L$, the two arguments inside the brackets
differ by $2\pi j$. The hidden part cancels for every $Y$ and every
real time. A fixed sensor on any of these planes has the same past
and future in both flows. At $Z=\pi/(2L)$ the two terms instead
reinforce each other. At $Y=-4Z+tV(Z)$ the first velocity components
differ by eight in these units.

[ShearTransport](../lean/mathlib/Unification/HilbertHydrodynamics/ShearTransport.lean)
checks the reduced equation, cancellation, displaced reading and two
limits on interpretation.

* The hidden wave changes with $L$. If both profiles are Lipschitz
  in $Z$ with a common constant $B$, this fixed contrast requires
  $B\pi\ge 8L$. Each individual example is smooth. This family has
  no uniform gradient bound as resolution grows.
* For the same initial fields at viscosity $\nu$, the difference of
  the first-component viscous rates at the origin is
  $4\nu(M^2-16)$. With positive viscosity it is strictly positive.
  The theorem `waiting` concerns time traces with those derivatives.
  The explicit transported profile above solves the inviscid equation.

## Which direction will energy move?

In the [original Fourier sector](ORBIT_SECTOR.md) the advection term
vanishes. Add the shear pair $s=\pm(0,0,2)$ with second-component
coefficient $ib$ at the positive wave. Let $r_n=(0,1,n)$ carry
first-component coefficient $x_n$ and impose conjugate symmetry.

[ShearSector](../lean/mathlib/Unification/HilbertHydrodynamics/ShearSector.lean)
computes the actual projected Galerkin interaction at $r_{n+2}$.
Its first component is $b(x_{n+4}-x_n)$, with missing inputs set to
zero by the truncation. The signed logarithmic frequencies at
$s,r_2,-r_4$ sum to zero. Thus $2+2=4$ gives a closed, nonzero
interaction with $\log 2+\log 2=\log 4$. The logarithmic rotation
describes preparation of phases. It does not generate the fluid evolution.

Use the convention of [FilteredBalance](../lean/mathlib/Unification/HilbertHydrodynamics/FilteredBalance.lean),
$u'=-N(u,u)-\nu |k|^2 u$ on each mode. The separate
`Triads.navierStokesRHS` helper uses the opposite sign for $N$.

Set $x_2=1$ and $x_4=a$ with $x_0=0$. The energy of one signed
low mode is $|x_2|^2/2$. Its initial slope is

$$
-b a-5\nu.
$$

For $b=1$ and $\nu=0.05$ the two signs give $+0.75$ and $-1.25$.
The nonlinear terms conserve total energy. Viscosity dissipates it.
Changing the sign of $x_4$ preserves every modal energy and all the
complex Fourier coefficients through squared wave number five.

[ShearExistence](../lean/mathlib/Unification/HilbertHydrodynamics/ShearExistence.lean)
constructs local real incompressible solution curves.
[ShearEvolution](../lean/mathlib/Unification/HilbertHydrodynamics/ShearEvolution.lean)
shows that one low energy rises and the other falls for all sufficiently
small positive times when $b>5\nu\ge0$. The result holds on every
finite symmetric truncation containing these waves, in particular
every cube of radius at least four. The time interval may shrink with
the truncation. The statement gives no singularity or regularity result
for general three-dimensional Navier–Stokes flow.

## Which observation predicts the sign?

[ShearPrediction](../lean/mathlib/Unification/HilbertHydrodynamics/ShearPrediction.lean)
proves that the combined low field and full energy spectrum at one time
cannot decide whether this mode gains energy. For the specified
three-wave family a single mixed intensity suffices. For coefficients
$A=ib$, $x=1$ and $y=a$, use $|Ax+iy|^2$. It retains the cross term
lost when the three intensities are taken separately. It is invariant
under translation and the matched logarithmic phase rotation.

[ShearProbe](../lean/mathlib/Unification/HilbertHydrodynamics/ShearProbe.lean)
recovers the current on this support from real velocity measurements at
$Y=0,\pi/2$ and $Z=0,\pi/4,\pi/2,3\pi/4$. The theorem
`sensing_and_motion` then adds the wave $r_M$ with amplitude $-a$.
Now the on-grid samples agree at the initial instant, yet the two
local Galerkin solutions still have opposite low-energy changes.
An offset site distinguishes them. This is an initial sampling theorem
for the finite equations. The all-time identity above uses the explicit
continuous Euler flow.

## A controlled choice between two sites

The Python check also enumerates a separate, deliberately constructed
decision problem. A probe can query the same frozen field twice. The
second site can be one of two equally distant locations. This isolates
the information gained by choosing a site. It ignores travel time and
the influence of a moving body on the fluid.

Let $b,a,d$ be signs. The shear sign is $b$, the hidden amplitude at
index 4 is $a$, and $d$ selects the informative side. In the positive
ray take $x_2=1$. The high modes have combined amplitude

$$
a e^{i(Y+4Z)} (1-w)(1-idw), \quad w=e^{2iLZ}.
$$

These are waves at indices $4,4+2L,4+4L$. At $Z=\pi/4$ and $Y=-4Z$,
with $L$ a multiple of four, the high modes cancel. The second
velocity component gives $-2b$. A step of $\pm\pi/(4L)$ in $Z$,
keeping $Y=-4Z$, gives $w=\pm i$. Subtracting the known low wave
from the real first component gives $4a$ on side $d$ and zero on
the other. The target is the sign of $-ba-5\nu$, evaluated by full
Fourier convolution. The chosen viscosities obey $5\nu<1$.

| Second query | Side set by shear, $d=b$ | Side independent of shear |
|---|---:|---:|
| Stay in place | 50% | 50% |
| Always left or always right | 75% | 75% |
| Choose from the first velocity reading | 100% | 75% |
| Take the opposite action | 50% | 75% |

These are exact fractions of the enumerated sign cases with a balanced
prior, reproduced at five grid sizes and three viscosities. A fixed
direction encounters the informative side half the time and must
guess otherwise. The controller uses the observed shear to choose
the side. The advantage disappears when that cue carries no information
about the side. This is a check of a specified policy on a designed
task. It measures neither learning nor animal performance. Other
sampling geometries could remove the benefit of choosing between
these two sites.

## What would count as biological evidence?

A flexible body can extract energy passively from a wake, as
[Beal et al. demonstrated](https://doi.org/10.1017/S0022112005007925).
[Li et al.](https://www.nature.com/articles/s41467-020-19086-0) measured
energy use in robotic fish and found phase matching in live pairs.
[Afridi et al.](https://pubmed.ncbi.nlm.nih.gov/41157883/) reported
that muscle activity in fish could lead or lag body motion in vortex
wakes. These results motivate a control experiment. They do not show
that animals implement this estimator.

For a test with a moving body, present the two hidden signs equally often and score
prediction of low-mode energy gain before showing the next state.
Compare the fixed array, a predetermined displaced site and a controller
allowed to reposition. Match the number of readings, noise, elapsed
time and motion budget. Randomize the origin and vary the grid spacing
on held-out trials. Include a passive body and a replay of movements
from unrelated trials. A gain over passive motion alone could come
from geometry. A gain over matched replay would test whether coupling
movement to the current observations improves prediction. At positive
viscosity include an equal-duration stationary control.

On the exact inviscid pair, a rule seeing only the common fixed-grid
history cannot select the hidden sign above chance under an equal prior.
The specified offset already distinguishes this pair without learning.
A moving sensor, by itself, is therefore insufficient evidence of
biological intelligence.

## Reproduce

From the repository root run

```sh
(cd lean/mathlib && lake build Unification.HilbertHydrodynamics.ShearProbe Unification.HilbertHydrodynamics.ShearTransport)
python3 -B checks/verify_shear_sector.py
```

The [independent calculation](../checks/verify_shear_sector.py) enumerates
ordered Fourier pairs, projects each output, and evaluates the real
velocity by direct Fourier summation. It checks viscous and inviscid
signs, translated samples, interactions outside the smaller mask, and
nine grid sizes. The printed filtered slopes include the conjugate
waves, the filter weights and dissipation of the shear. They differ
from the single-mode slopes above.
