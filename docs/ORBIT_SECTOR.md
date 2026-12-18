# An arithmetic signal with zero advection

Can the [prime-power signal](PRIME_ORBIT_READOUT.md) live on the same
three-dimensional Fourier field as the fluid calculation? Yes. Does
that field then transfer energy between its modes by advection? In
this construction the answer is exactly zero.

## Where the signal lives

For a square-summable sequence $x$, put $(x_n,0,0)$ at wave vector
$(0,1,n)$ and its conjugate at $(0,-1,-n)$. The two rays are disjoint
even at zero. Conjugate symmetry makes the field real and every
velocity is perpendicular to its wave vector. The squared norm is
$2\lVert x\rVert^2$.

The bounded linear map $R$ reads the first component on the positive
ray. It sees countably many coordinates. The identities
`read_lift` and `read_flow` show that $R$ recovers $x$ and intertwines
the prescribed diagonal Fourier flow $U_t$ with the prime phase
evolution, even if other modes are present.

For $\sigma>1$, prepare $x_n=\sqrt{\Lambda(n)n^{-\sigma}}$ for
$n\ge 1$ and $x_0=0$. For its lift $u$, `fourier_autocorrelation` gives

$$
\langle Ru,R U_t u\rangle =
-\frac{\zeta'(\sigma+it)}{\zeta(\sigma+it)}.
$$

By `log_derivative_returns`, one sequence of shifts tending to
infinity brings this expression arbitrarily close to its initial
value at every fixed pair $(\sigma,t)$ in that domain. This is
pointwise convergence. The argument gives no continuation across
$\sigma=1$ and no claim about zeros.

## Why the fluid term vanishes

In each ordered interaction the first velocity is parallel to the
first coordinate axis. Every occupied wave vector of the second
field has zero first coordinate. The dot product driving advection
therefore vanishes term by term. [`advection_zero`](../lean/mathlib/Unification/HilbertHydrodynamics/OrbitSector.lean)
proves this for every Galerkin truncation, any two lifted states and
arbitrary diagonal phase rates. Extra modes outside these rays can
affect advection even when the readout ignores them.

The imposed phase motion thus gives a control example for a proposed
cascade mechanism. Any explanation of transfer must identify which
additional interactions make the contraction nonzero.

## What changes when another wave is present?

[A shear and a displaced sensor](SHEAR_SENSING.md) adds one conjugate
pair polarized along the second axis. It makes the transfer nonzero.
The calculation compares fields that agree on every modal energy.

## Reproduce

From the repository root run

```sh
(cd lean/mathlib && lake build Unification.HilbertHydrodynamics.OrbitSector)
```

The module includes axiom reports for all 22 theorems.
