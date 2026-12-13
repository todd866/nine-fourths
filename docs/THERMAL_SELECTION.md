# Can thermal confinement select the dimension of a record?

A measurement could register when its fluctuations have a normalizable
equilibrium. That idea has different consequences depending on what
confines the fluctuations. This note tests the hypothesis without assigning
the probes a spatial position, a proper time or a physical horizon.

**Repeat test.** Add four identical copies of an intensity record. A
reversible phase array multiplies its local reading by 16. The density
of thermal fluctuations at zero multiplies by $2^d$, where $d$ is the
real dimension of the accessible probe space. One common calibration
at those two settings therefore requires $d=4$.

**Failure case.** An instrument that supplies its own confinement can
register a pulse that leaves a direction completely free. With two
complex modes, an experiment using zero, one and two copies removes
any fixed positive definite quadratic background exactly at the density
level. This correction has a controlled finite-resolution limit.

[Recovery under reversible mixing](SHEAR_SELECTION.md) gives a second
route. It derives agreement on all records without assuming any calibration
product. A one-sensor control passes every balanced repeat below and fails
when intensities are unequal.

## What the measurement assumes

The [detector model](DETECTOR_SELECTION.md) combines complex linear
amplitudes into a nonnegative intensity table $r(x)=\sum_j|p_j(x)|^2$.
The variable $x$ is a possible fluctuation in a probe, with all directions
invisible to the whole instrument already removed. A pulse is blind if
it misses a nonzero direction **in this remaining space**. We assume a
finite-dimensional accessible space, with no specified dimension.
The upstream space may still be infinite-dimensional.

Here we model the table as an energy penalty. The base measure is
translation-invariant volume on the unbounded vector space. Take a
common profile $w$ and write

$$
 Z(r)=\int w(r(x))\,dx .
$$

For the Gibbs model $w(u)=\exp(-\beta u)$, with $\beta=1/(k_BT)>0$.
A positive finite $Z$ gives a density with value $1/Z$ at zero. A
measured phase response $F$ and this value have the same calibration
if $F(r)Z(r)$ stays fixed and nonzero. This proposed identification
must be tested independently. Nothing in the second law alone imposes it.

The phase variables in the [reversible controls](REVERSIBLE_LOOPS.md)
may be periodic. The new assumption is that the accessible fluctuations
being penalized have unbounded complex amplitudes. If the physical
variables are only compact angles, a free angle has finite volume and
the following obstruction need not hold.

## From a missed direction to divergent mass

If $r(v)=0$, every constituent amplitude vanishes on $v$. Consequently
$r(x+v)=r(x)$. A strictly positive continuous weight with this symmetry
cannot be integrable when $v\ne0$.

[ThermalStability.no_shift](../lean/mathlib/Unification/RegistrationSpine/ThermalStability.lean)
proves this by choosing a linear functional positive on $v$ and taking
its arctangent. Translation by $v$ strictly increases that bounded
observable everywhere. A finite invariant equilibrium would have to
leave its expectation unchanged. Thus if a live reading requires a
finite equilibrium supplied by the record alone, blindness forces silence.
This gives one physical interpretation of the earlier detector rule.
There is no proof here that every durable memory requires such an equilibrium.

## A dimension test from a single repeat

Write $4r$ for the sum of four identical intensity tables. This choice
lets the proof compare a factor of two in amplitude with a factor of
four in energy. It does not specify four channels.

1. The identity $(4r)(x)=r(2x)$ and a change of variables give
   $Z(4r)=2^{-d}Z(r)$ for any common profile with finite mass.
2. The [phase array](../lean/mathlib/Unification/RegistrationSpine/PhaseArray.lean)
   feeds linear readings of the table to reversible controls. Each local
   diagonal term is quadratic in that input, so $F(4r)=16F(r)$. The
   comparison concerns the small-control coefficient. Large finite
   loops can respond differently.
3. For one live table the ratio of the two calibration products is
   $R=F(4r)Z(4r)/(F(r)Z(r))=16/2^d$.

| Real probe dimension | Peak ratio | Calibration ratio $R$ |
|---:|---:|---:|
| 2 | 4 | 4 |
| 4 | 16 | 1 |
| 6 | 64 | 1/4 |
| 8 | 256 | 1/16 |

[ThermalSelection.dimension](../lean/mathlib/Unification/RegistrationSpine/ThermalSelection.lean)
infers four from exact agreement without a single-pulse blindness axiom.
[ThermalLink.tolerance](../lean/mathlib/Unification/RegistrationSpine/ThermalLink.lean)
shows that among complex spaces, $1/4<R<4$ holds exactly for two
complex modes. This is a separation of ideal predictions. For noisy
data, the full uncertainty interval for the true ratio must lie inside
those thresholds to use this classification.

Dimension selection uses only the two calibration products. Deriving
the earlier four-counter minimum also requires every live table to
admit a finite equilibrium, with a positive continuous weight, and
summability of the array response. The proof then supplies the missing
blindness conditions to the previous [storage argument](DETECTOR_SELECTION.md).
The number of real probe coordinates and the minimum number of real
storage counters are separate conclusions.

## An exact realization and its limit

For two complex coordinates and ordinary Lebesgue measure, write
$v=(I,D,U,V)$ for the recovered table and $J(v)=I^2-D^2-U^2-V^2$.
On attainable records, Lean proves

$$
 Z_\beta(v)<\infty \quad\Longleftrightarrow\quad J(v)>0,
 \qquad
 Z_\beta(v)=\frac{4\pi^2}{\beta^2J(v)}\quad\text{when }J(v)>0.
$$

[ThermalGaussian](../lean/mathlib/Unification/RegistrationSpine/ThermalGaussian.lean)
integrates a translated two-mode Gaussian.
[ThermalInterval](../lean/mathlib/Unification/RegistrationSpine/ThermalInterval.lean)
proves integrability before using the formula. This is the standard
complex Gaussian determinant identity in the table coordinates. See
[Gallager, equation 13](https://www.rle.mit.edu/rgallager/documents/CircSymGauss.pdf#page=7).
The calibrated phase preparation realizes the required correspondence
on every complete record. No normalized density exists for the free
direction of a blind signal alone.

**Apparatus confinement matters.** Let $b$ be a fixed attainable table
with $J(b)>0$. Its energy is added to the signal. Even the incomplete
pulse $(1,1,0,0)$ triples the raw peak when $b=(1,0,0,0)$.
Simple baseline subtraction therefore fails.

Set $P_j$ to the normalized density at the origin for $b+jv$. For the
same temperature and background in all runs,

$$
 C_b(v)=\frac{P_2-2P_1+P_0}{2}=\frac{\beta^2}{4\pi^2}J(v).
$$

[ThermalBackground](../lean/mathlib/Unification/RegistrationSpine/ThermalBackground.lean)
proves this for general fixed positive quadratic backgrounds, including
interference terms. All three distributions are normalizable. Dividing
by $C_b(1,0,0,0)$ removes the gain and reproduces both the product of
the [order brackets](RECORD_GEOMETRY.md) and the calibrated phase
response. Absolute error at most $\varepsilon$ in each peak gives at
most $2\varepsilon$ in the uncalibrated difference. The ratio also
requires a reference bounded away from zero. These claims do not cover
a drifting trap or changing temperature. This two-mode correction
cannot itself be used as evidence that there were only two modes.

## A finite detector

The origin is a point of zero probability. For resolution $\rho>0$ take
the probability in a product of two complex disks of radius $\rho$
and divide by its volume. Denote this average density by $W_\rho$ and
the peak by $P$. For the **total** table of intensity $I$,

$$
 e^{-2\beta I\rho^2}P \le W_\rho \le P .
$$

[ThermalPeak](../lean/mathlib/Unification/RegistrationSpine/ThermalPeak.lean)
proves the bound and convergence of the corrected measurement as the
window shrinks. A finite difference of three underestimates can have
either sign. The following values come from deterministic numerical
integration in [thermal_window.rs](../rust/src/bin/thermal_window.rs).
The program integrates the intensity penalty in polar coordinates.
It only uses the determinant in the tests to score the results.

| Radius | Calibrated blind signal | Calibrated complete signal |
|---:|---:|---:|
| 0.20 | −0.101634 | 2.573030 |
| 0.05 | −0.005784 | 2.823587 |
| 0.01 | −0.000230 | 2.839344 |
| Analytic limit | 0 | 2.84 |

The example uses $\beta=1$, $b=(2.5,0.2,0.4,0.5)$, signal tables
$(1,1,0,0)$ and $(2,0.8,-0.4,0.6)$, and unit balanced calibration.
The numerical mass has a finite radial cutoff of 10. The exact Lean
calculation uses the full unbounded domain. The numerical checks concern
only the model.

## Free energy and reset heat

For the untrapped Gibbs repeat with finite positive mass,
[ThermalWork](../lean/mathlib/Unification/RegistrationSpine/ThermalWork.lean)
gives $\Delta A=-k_BT\log[Z(4r)/Z(r)]=d k_BT\log 2$.
Restoring the original energy function cancels the free-energy change.
For a **separate** reset of $d$ independent uniform bits the repository's
[Landauer theorem](../lean/mathlib/Unification/Landauer.lean) gives
this same number as a lower bound on heat delivered to the bath.
The two calculations count different quantities. The scaling argument establishes no
erasure, actual heat flow, irreversible commit or physical time direction.

## Reproduce

Use the [Lean replay instructions](REGISTRATION_SPINE.md#source-map-and-replay).

~~~sh
cargo run --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin thermal_window
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin thermal_window
~~~
