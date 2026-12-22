# A single velocity reading can answer the wrong question perfectly

A sensor in a shear flow can recover a hidden sign without choosing
where to look. Even perfect recovery leaves another question open.
Will the low Fourier mode gain or lose energy? Reversing the transverse
flow changes the answer while preserving the recorded sign.

This is a control for experiments about sensing. It gives a precise
reason to compare an adaptive animal with a body moved by the flow and
with a predetermined path. It models a smooth shear. It supplies no
evidence about learning or generic turbulent flows.

## What moves the probe?

Use the [periodic shear](SHEAR_SENSING.md) with $L=4m>0$. The initial
site is $(Y_0,Z_0)=(-\pi/2,\pi/4)$. The readout is the first velocity
component $U$. Its two possible values, for hidden coefficient $a=1$
and $a=-1$, have difference $G$. The transverse flow is
$V(Z)=-2b\sin(2Z)$. At release both readings are 2.

* A fluid tracer keeps $Z$ fixed. It samples its initial value forever
  in the exact Euler solution. Every path in that same plane stays
  blind to the sign.
* Constrain a slider to $Y-Y_0=Z-Z_0$ at fixed $X$. Assume isotropic
  linear drag, negligible inertia and no feedback on the fluid. The
  velocity along each allowed coordinate is $V/2$. The rail supplies
  a normal reaction and drag dissipates slip. The exact motion
  $Z(t)=\arctan(\exp(-2bt))$ is independent of $a$. A measurement
  of position alone therefore misses what the velocity sensor sees.
* For a slider with inertia, put $Z'=v$ and
  $v'=\gamma(V/2-v)-\omega^2(Z-Z_0)$. Release it from rest at the
  spring equilibrium. The local solution satisfies
  $(v^2+\omega^2(Z-Z_0)^2)'=\gamma(Vv-2v^2)$. The prescribed flow
  supplies the driving term. This is a one-way coupling.

For any path starting there with continuous $Y$ and differentiable $Z$,
the initial derivative of the gap is $G'(0)=8L Z'(0)$. The proof
factors the gap exactly as a continuous gain times $Z-Z_0$. The gain
tends to $8L$. Thus the massless slider has $G'(0)=-8Lb$. With inertia
the derivative is zero, but $G(t)/t^2$ tends to $-4L\gamma b$ from
the right. With positive drag and positive $b$ both separate the
signs for sufficiently small positive time. This need not last.

At this starting phase both initial Laplacians equal $-10$. Diffusion
adds the same initial rate to each reading. The theorem on viscous
traces assumes those material derivatives. The finite-time formula
above applies to the inviscid profile only.

## Changing the question

Prescribe $Y=Y_0-t$ and $Z=Z_0-t$ independently of all measurements.
This path may require a drive. At $t=1/(20L)$ and $|b|\le 2$, Lean proves

$$a(2-U)\ge 189/1000.$$

Return $+1$ below 2 and $-1$ otherwise. The rule tolerates any additive
error of magnitude strictly below 0.189. It needs the resolution $L$
for timing. The uniform bound is for a family with increasing spatial
gradients, as detailed in [the fixed-grid argument](SHEAR_SENSING.md).

On the matching initial Galerkin field, the mode at $(0,1,2)$ has
instantaneous kinetic-energy rate $-ba-5\nu$. Take $a=1$ and $\nu=0$.
For $b=1$ and $b=-1$ the threshold bit agrees, yet the rates are $-1$
and $+1$. No function of that bit alone answers the second question
on both trials. Keeping the initial transverse reading $V(Z_0)=-2b$
alongside the bit suffices to recover the rate exactly for known
viscosity. This is retrospective reconstruction from the same family
of initial coefficients. The two evolution laws are distinct.

## Reproduce

From the repository root, with the pinned Lean dependencies available, run

```sh
python3 -B checks/verify_passive_rail.py
(cd lean/mathlib && lake build +Unification.HilbertHydrodynamics.ShearBody)
```

The [capstone](../lean/mathlib/Unification/HilbertHydrodynamics/ShearBody.lean)
imports the earlier Galerkin and continuum work. Key results are
`script_noise`, `two_readings`, `changed_question` and `moving_gap`.
[ShearRail](../lean/mathlib/Unification/HilbertHydrodynamics/ShearRail.lean)
and [ShearDrag](../lean/mathlib/Unification/HilbertHydrodynamics/ShearDrag.lean)
specify the mechanics. [ShearSignal](../lean/mathlib/Unification/HilbertHydrodynamics/ShearSignal.lean)
proves the two onset laws.
[ShearScript](../lean/mathlib/Unification/HilbertHydrodynamics/ShearScript.lean)
proves the uniform threshold margin.
[ShearViscousRail](../lean/mathlib/Unification/HilbertHydrodynamics/ShearViscousRail.lean)
computes the Laplacian. The independent numerical check integrates the
drag equations, checks a replay of the path and shows re-entry into a
blind plane for $L=8$, $b=1$.
