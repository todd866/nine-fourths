# How much geometry can a record determine?

Suppose we see two oscillator amplitudes and can compare their phases to
two calibrated pairs of reference oscillators. We can ask whether a record
can be extended to another by adding more outputs. For the readout below,
**two extremal comparisons recover a Lorentzian interval**. That part
requires no pre-existing spacetime.

A second argument identifies when a scalar response to combining records
must be proportional to this interval. The third, conditional step compares
that law to Jacobson's thermodynamics in a supplied spacetime. Only this
last step speaks about physical heat flux, Ricci curvature or Einstein's
equation.

| Lean module | Input | Main conclusion |
|---|---|---|
| [RecordCone](../lean/mathlib/Unification/RegistrationSpine/RecordCone.lean) | Unsigned comparisons, two amplitudes, additive output | The record order and a balanced reference give the interval |
| [RecordTests](../lean/mathlib/Unification/RegistrationSpine/RecordTests.lean) | Symmetric quadratic response | Nine boundary tests leave one scalar undetermined |
| [Composition](../lean/mathlib/Unification/RegistrationSpine/Composition.lean) | Continuous response with pairwise composition | Four more tests remove the need to assume a quadratic response |
| [HorizonTests](../lean/mathlib/Unification/RegistrationSpine/HorizonTests.lean) | A horizon model and a correspondence on nonzero boundary records | An equivalence with Einstein's field equation in that model |

## 1. What is put in before spacetime?

Take amplitudes a and q, both nonnegative, and an angle measured relative
to the reference pairs. Write b and d for the two quadratures of the second
amplitude. The [orientation decoder](REGISTRATION_SPINE.md#can-unsigned-readings-supply-their-own-orientation)
provides their normalized projections using unsigned overlaps. It requires
two nonparallel pairs of opposite references. Reflection of the entire
configuration leaves the measured frame-relative output unchanged.

The chosen readout retains total intensity, intensity difference and
two interference terms. In those labels a single pulse gives

$$
k=(I,D,U,V)=(a^2+b^2+d^2,\ a^2-b^2-d^2,\ 2ab,\ 2ad).
$$

The factor 2 and the four reported channels are part of the instrument
model. This is a Stokes-type construction. Its Lorentzian geometry has
a substantial history, including [Han, Kim and Noz (1997)](https://arxiv.org/abs/physics/9707016).
The model assumes the two-channel interface, arbitrary real precision,
freedom to prepare the amplitudes and phases, and addition of outputs.
[Detector selection](DETECTOR_SELECTION.md) gives independent conditions
under which two complex probe modes and four real counters are forced.
The origin of those conditions and the choice of references remain open.

**Compare records by addition.** Write $x\preceq y$ when the difference
$y-x$ can be assembled from a finite sum of pulses. Lean proves reflexivity,
transitivity and antisymmetry. Strict extension increases total intensity.
The construction is continuous and differs from the locally finite order
of query subsets in [Intervals](../lean/mathlib/Unification/RegistrationSpine/Intervals.lean).
No identification of the two orders is assumed.

Define $J(k)=I^2-D^2-U^2-V^2$. Lean proves both directions in each row.

| Preparation | Exact characterization |
|---|---|
| One pulse, including zero | $I\ge 0$ and $J=0$ |
| Any finite sum | $I\ge 0$ and $J\ge 0$ |
| Two pulses, allowing zero | The whole finite-sum set |

The reverse direction matters. The proof constructs the amplitudes and
shows that unsigned tables can realize them. It gives no dynamics
guaranteeing that an actual oscillator population visits all preparations.

**Measure the interval without fitting a metric.** Make a balanced reference
$B(s)=(s,0,0,0)$ from two separate equal-intensity single-channel outputs
for $s\ge0$. Signed levels represent differences. For any difference k,
use the addition order to find the largest level below it and the smallest
level above it.

$$
B(s)\preceq k\iff s\le l,\qquad k\preceq B(s)\iff h\le s.
$$

The levels exist uniquely. Their mean gives I and their product gives J.
A single pulse is exactly a record with $l=0$. The convention in
[Jacobson.lean](../lean/mathlib/Unification/Jacobson.lean) uses the
opposite sign for the metric, so $g(k,k)=-lh$.

For example, an intensity of one in the first channel alone gives
$(1,1,0,0)$ with levels 0 and 2. A second unit in the same channel
leaves the product zero. A second unit in the other channel gives
$(2,0,0,0)$ with levels 2 and 2, hence product 4. Equal total intensity
can carry different intervals. The reference fixes a scale. Interpreting
intensity as elapsed seconds would require a further law.

## 2. What makes a thermodynamic interpretation possible?

Let F be a continuous scalar response on **all signed record differences**,
including differences that cannot be prepared as positive outputs. Set its
baseline to zero. Require the same merge rule for every triple, including
repeats.

$$
F(x+y+z)+F(x)+F(y)+F(z)=F(x+y)+F(x+z)+F(y+z).
$$

This excludes a separate three-record contribution. The algebra resembles
[Sorkin's interference sum rule](https://arxiv.org/abs/gr-qc/9401003).
Here it is a hypothesis for signed vectors with ordinary addition. Sorkin's
rule for disjoint events does not establish it for this detector.

The proof shows that half the joint excess
$[F(x+y)-F(x)-F(y)]/2$ is additive in each argument. Continuity makes
it bilinear over the reals. Subtracting its diagonal leaves a linear
response. No response tensor is supplied to this step.

**The finite experiment.** Index the four detector channels by 0 through
3 in the order given above. The vectors $e_i$ name channel settings.
Let $c$ be the measured cosine between the reference axes and set
$t=\sqrt{1-c^2}/2$. For a nondegenerate frame, $0<t\le 1/2$.

| Number | Records on which F must vanish | Role |
|---:|---|---|
| 6 | $e_0\pm e_i$ for $i=1,2,3$ | For a quadratic response, fix diagonal sums and intensity cross terms |
| 3 | $(1+t^2)e_0+(1-t^2)e_i+2t e_j$ for $1\le i<j\le3$ | Isolate the other three cross terms |
| 4 | Twice each of $e_0+e_1,e_0+e_2,e_0+e_3,e_0-e_1$ | Compare two scales on a basis to remove the linear part |

All thirteen are single-pulse preparations. For the first nine, the
classical principle of recovering a metric up to scale from null directions
also appears in [Ehlers, Pirani and Schild](https://bpfoundations.org/plans/ehlers2012.pdf#page=13)
and [Martinez, Rodriguez-Ruiz and Rodriguez](https://arxiv.org/pdf/2602.00422#page=13).
The present construction chooses the mixtures from the measured frame.
For a perpendicular frame the mixtures are proportional to (5,3,4).
As the frame collapses, the coefficient $4t(1-t^2)$ used to recover
a cross term tends to zero. These equivalences use exact balance.

Theorems *thirteen_iff* and *from_composition* show that the thirteen
tests suffice for balance on every single pulse and force

$$
F(k)=F(B(1))\,l(k)h(k).
$$

If the balanced response is positive, *order_from_response* recovers
$x\preceq y$ precisely from $I(x)\le I(y)$ and $F(y-x)\ge0$. The sign
of F alone cannot distinguish opposite directions. The unit response
can vanish, so calibrating its sign is a separate assumption.

**How to challenge the model.** Fix a nonzero unit response of one.
Both $J$ and $I J$ vanish on every single pulse and agree on $B(1)$.
At $B(2)$ they predict 4 and 8 respectively. Lean verifies that the
second response violates the triple rule. Thus even perfect single-pulse
data do not justify the rule. A measurement at twice balanced intensity
can falsify the prediction. Agreement there alone cannot prove it.
An independently defined response is essential. Computing F from the
interval itself would merely reproduce the input.

**Why expect the triple rule?** [Reversible phase loops](REVERSIBLE_LOOPS.md)
construct a response from two additive controls. A state-independent
real reading faces a boundedness obstruction. With a fixed preparation,
a periodic sensor gives a quadratic local response. Three paired settings
and one reference setting identify the interval in this model. A finite
loop can disagree on a pulse even if the local test passes exactly.

## 3. Where does Jacobson enter?

[Jacobson (1995)](https://arxiv.org/abs/gr-qc/9504004) imposes
$\delta Q=T_U\,dS$ on all local Rindler horizons. The coordinate model
in [Geometry](../lean/mathlib/Unification/Geometry.lean) supplies a
region with local Lorentz frames and equilibrium pencils. At each point,
the first-order heat flux and area change on null generators are symmetric
quadratic contractions. Temperature, entropy density and the shared pencil
weight are direction independent there.

* **Nine checks per point.** Theorem *nine_registration* replaces
  equilibrium balance in every null direction by nine equalities in the
  repository's signed registration units. The field on the right is the
  Einstein equation with a single cosmological constant on the region.
  The geometry and constitutive laws are still supplied for all null
  directions. These are nine directions at **each** point, not nine
  observations of an entire universe.
* **The conditional link.** Theorem *einstein_iff_record_law* assumes
  a continuous pairwise F at every point. Identify its value on nonzero
  single-pulse outputs with $T_U\eta\,\delta A-\delta Q$ in the corresponding
  local frame. Under this identification and the supplied field model,
  Einstein's equation is equivalent to the product law for F on every
  signed difference. No thermodynamic reading is prescribed off the boundary.

The field model supplies or requires local geometry, symmetric stress
and Ricci tensors, focusing, heat flux, the Unruh relation, area entropy,
conservation, metric compatibility, contracted Bianchi and connectedness.
Boundary agreement fixes neither the balanced response nor the value
of the cosmological constant. There is no derivation here of a smooth
manifold, gravity from oscillators alone, or the physical dimension of
the substrate. A central open problem is to derive the boundary
identification and merge rule from an independently specified detector
and energy accounting.

## Verification

See [the integrated replay instructions](REGISTRATION_SPINE.md#source-map-and-replay).
The Rust test *record_design* in [phase_orientation.rs](../rust/src/bin/phase_orientation.rs)
prepares the thirteen records from unsigned samples at 358 reference
angles, including both orientations. It checks the recovered outputs and
numerical ranks 9, 13 and 14 after the final balanced calibration. The
grid tests the implementation. The Lean arguments cover all nondegenerate
reference pairs under the stated assumptions.

~~~sh
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_orientation
~~~
