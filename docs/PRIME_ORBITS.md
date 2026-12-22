# What does a prime overlap predict for a circular orbit?

For the calibrated continuum model, one intensity fixes both the local
force slope and the curvature of the effective potential at a circular
orbit. At one core radius the intensity is 1/2. The force then falls
locally with exponent 1/2, and the normalized orbital curvature is 5/2.

## Model and inputs

The [prime occupation readout](../lean/mathlib/Unification/HilbertHydrodynamics/PrimePotential.lean)
assigns the spatial lag $r/a$ to a centered sum over all occupation levels
from 1 to $N$. Prime factorization includes composites and repeated factors.
Its limiting squared overlap is $S=1/(1+(r/a)^2)$. We use the [softened
potential](../lean/mathlib/Unification/HilbertHydrodynamics/PhasePotential.lean)

$$
U(r)=-\frac{\mu}{\sqrt{a^2+r^2}},\qquad U'(r)=\frac{\mu r}{(a^2+r^2)^{3/2}}.
$$

The spatial calibration, positive strength $\mu$, positive width $a$,
positive mass $m$ and central-force mechanics are inputs. All orbit
statements concern $r>0$.

## Force and orbit tests

[EffectiveDimensionOrbits](../lean/mathlib/Unification/EffectiveDimensionOrbits.lean)
defines the local force dimension as one plus the local decay exponent of
the force magnitude. [OrbitReadout](../lean/mathlib/Unification/HilbertHydrodynamics/OrbitReadout.lean)
substitutes the prime occupation limit and proves

$$
d_{\rm eff}=1-r\frac{U''}{U'}=\frac{3r^2}{a^2+r^2}=3(1-S).
$$

This quantity runs from the harmonic core limit of zero toward the
inverse-square limit of three. At $r=a/\sqrt 2$ the radial force
magnitude stops increasing and starts decreasing. There $d_{\rm eff}=1$.
This change in slope does not count dimensions of space or of the
underlying Hilbert space.

For each radius choose the circular angular momentum with
$L^2=m r^3 U'(r)$. Hold that momentum fixed when perturbing the radius.
Then for $V_{\rm eff}(x)=U(x)+L^2/(2mx^2)$,

$$
\frac{V_{\rm eff}''(r)}{U'(r)/r}=4-d_{\rm eff}=1+3S.
$$

Consequently every positive radius supports a linearly stable circular
orbit and a strict local minimum of the effective potential for a suitable
angular momentum. The normalized curvature is positive even where the
radial tidal derivative changes sign. The result concerns linear radial
stability. It does not establish global stability under arbitrary forcing.

| Radius in core widths | Limiting intensity | Local force dimension | Normalized curvature |
| ---: | ---: | ---: | ---: |
| 1/2 | 0.8 | 0.6 | 3.4 |
| 1 | 0.5 | 1.5 | 2.5 |
| 2 | 0.2 | 2.4 | 1.6 |

The Lean theorem `occupation_limit` proves convergence of the two intensity
estimates to the continuum diagnostics. It does not exchange two radial
derivatives with the occupation limit. The finite recurrence model can
behave differently.

Run `python3 checks/verify_orbit_readout.py` to compare finite differences
of the force and effective potential gradient with the limiting identities,
and to check a 4,000-level occupation sum at six radii. The computation
uses three choices of mass, strength and width. These identities hold for
the Plummer profile independently of how that profile was obtained, so
matching them alone could not distinguish a prime origin.
