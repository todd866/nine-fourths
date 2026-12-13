# Can a reversible phase measurement recover the interval?

Yes, locally, in a specified sensor model. Changing just the starting
phases can give the Lorentzian interval, a definite quadratic form, or
no signal. Three paired readings distinguish the first case from other
signatures when the reference has nonzero gain. A large finite loop
can disagree even on a record whose interval is exactly zero.

This is a second way to obtain the polynomial in
[record geometry](RECORD_GEOMETRY.md). The original derivation uses
addition of pulse records and comparisons with a balanced record. The
calculation here starts with two reversible operations. The labels
0 through 3 refer to those four output channels. We assume access to
four independently controllable channels and a common reference.
The loop calculation alone cannot select that number.
[Detector selection](DETECTOR_SELECTION.md) proves this for arbitrarily
many leaves and gives an additional test that forces four real counters.

## Why a uniform register shift fails

[Loop](../lean/mathlib/Unification/RegistrationSpine/Loop.lean)
uses an arbitrary hidden state and a real register. Each control family
composes by addition and commutes with register offsets. Apply A at x,
B at y, undo A, then undo B. Reversing this word undoes the whole
operation. No control is assigned a location or duration.

Suppose every such loop restores its hidden state and adds the same
amount $w(x,y)$ for every starting state. Exchanging A with B then
changes only the register. Exchanging a sum one term at a time proves
additivity in both inputs. For the general group calculation see
[the discussion of central extensions on page 7](https://arxiv.org/pdf/1902.08264#page=7). Consequently $w(x,x)$ obeys the pairwise composition law,
and doubling the input quadruples the reading. With continuity, the
nine single-pulse tests of RecordTests suffice to recover the interval.
The four extra repeat tests in Composition follow automatically.

[LoopBounds](../lean/mathlib/Unification/RegistrationSpine/LoopBounds.lean)
gives a reason to question the assumption. If one A action at x and
one B action at y can change the register by at most a and b respectively,
then the two orders of n repeated actions can differ by at most
$2n(a+b)$. The uniform shift law instead gives $n^2 w(x,y)$. Thus

$$
 n |w(x,y)| \le 2(a+b).
$$

For all positive integers n this forces zero. The finite bound also
applies at a single scale where the exchange is measured. Continuous
register increments on any product of compact phase spaces are bounded
for fixed controls, even for infinitely many oscillators. This argument
uses a passive real accumulator and additive control families. It does
not rule out a phase-valued register or a reading relative to a preparation.

## A working local model

[LoopModel](../lean/mathlib/Unification/RegistrationSpine/LoopModel.lean)
lets A shift the phases by x and B add the scalar product of y with a
sensor vector $g(q)$ to the register. The loop returns the phases and
adds $y\cdot(g(q+x)-g(q))$. An unbounded identity sensor gives an exact
uniform reading. A nonlinear sensor can implement the cubic counterexample
from Composition, so reversibility alone does not imply the pairwise law.

For each phase offset use the contrast of two unsigned overlap readings
against opposite references. Orientation.projection gives $g_i(q)=\cos q_i$.
Changing a phase representative by an integer number of turns changes
nothing. The register is signed and the controls can apply signed phase
displacements. An unsigned snapshot alone does not specify these operations.

[SmallSignal](../lean/mathlib/Unification/RegistrationSpine/SmallSignal.lean)
scales **both** inputs by h, a control strength. There is no time index.
For the actual register increment the two-sided limit is

$$
 R_q(h;x,y)=\sum_i h y_i[\cos(q_i+h x_i)-\cos q_i],
 \qquad
 T_q(x,y)=\lim_{h\to0}\frac{R_q(h;x,y)}{h^2}
 =-\sum_i \sin(q_i)x_i y_i .
$$

The diagonal $D_q(x)=T_q(x,x)$ obeys pairwise composition for every q.
Independence of the sensor channels explains the absence of cross terms.
Nonlinear coupled sensors would need a separate derivation.

## Which phase relations select one sign against three?

[PhaseBalance.parity_iff](../lean/mathlib/Unification/RegistrationSpine/PhaseBalance.lean)
starts with any set of oscillator labels. A link is an observed minimum
unsigned overlap of $1/2$. It forces opposite phases. A path length
counts comparisons. It has no units of distance or duration.

Select four outputs, with paths from output 0 to each of the other three.
Write $c=-\sin q_0$. Provided $c\ne0$, the following are equivalent.

1. All three paths have odd length.
2. For **every** input, $D_q(x)=c(x_0^2-x_1^2-x_2^2-x_3^2)$.

Each link flips the gain. An even path to channel i makes the test
$D_q(e_0+e_i)$ read $2c$ instead of zero. Three direct minimum overlaps
are one sufficient preparation. Without certified paths other preparations
can also have the same gains. When all phases are equal with nonzero gain
the response is definite. When the reference gain is zero and the paths
exist every gain vanishes.

With positive c the sign of the diagonal and the original intensity
comparison recover the record order. Choosing which channel is the
intensity, and orienting it, still matter. The sign of a quadratic form
alone cannot order two records.

## A finite experiment and a way to falsify the extrapolation

[FiniteProbe](../lean/mathlib/Unification/RegistrationSpine/FiniteProbe.lean)
uses the same preparation for each run. Form the paired reading

$$
 P(k)=\frac{R_q(\pi/2;k,k)+R_q(-\pi/2;k,k)}{\pi}.
$$

For masks with entries zero or one, $P(k)=D_q(k)$ exactly. Two runs
on $e_0$ give the reference gain. Six more runs, two on each
$e_0+e_i$, give discrepancies $a_i=P(e_0+e_i)$. For arbitrary phases
the entire error is determined by those readings.

$$
 D_q(x)-P(e_0)(x_0^2-x_1^2-x_2^2-x_3^2)=
 \sum_{i=1}^3 a_i x_i^2 .
$$

The mixed version also holds. The cancellation of cosine terms at
opposite shifts is related to [parameter-shift differentiation](https://arxiv.org/abs/1811.11184).
Here it is an elementary trigonometric identity in a classical sensor. If each true discrepancy is at most
$\varepsilon$ in absolute value, the absolute error is bounded by
$\varepsilon(x_1^2+x_2^2+x_3^2)$. Instrument noise and preparation
drift require their own budgets. Vanishing discrepancies with zero
reference gain do not certify a nondegenerate interval.

For $q=(-\pi/2,\pi/2,\pi/2,\pi/2)$, the reference loop reads
$h\sin h$. For $x=(5,3,4,0)$ the interval and local diagonal both
vanish, yet $R_q(\pi/2;x,x)=4\pi$. This is an exact counterexample
to extending the local law to every finite strength.

## Where the physics still enters

[Jacobson (1995)](https://arxiv.org/abs/gr-qc/9504004) takes local
causal horizons in a spacetime and requires thermodynamic balance to
obtain a gravitational equation of state. PhaseBalance.conditional_field
supplies the record identity to the existing conditional field theorem.
It still assumes a spacetime horizon field, nondegenerate detector axes
and equality of the local response with the horizon defect on every
nonzero captured pulse. Since the calibrated response vanishes on those
pulses, that last identification already carries the physical balance
condition. The loop register has not been identified with heat.

The available paths need not be spatial and the index set need not be
finite. Four measured channels alone cannot establish that infinitely
many oscillators participate. Explaining the selection and maintenance
of these phase relationships and deriving the heat identification remain
open. This calculation gives no conclusion about fluid singularities.

## Running the experiment

The decoder sees only the paired readings. It subtracts the measured
reference from each paired channel response to recover all four signed
coefficients. For the same input $(5,3,4,0)$, changing the preparation
alone gives the following predictions.

| Phase offsets in units of $\pi/2$ | Recovered gains | Local response |
|---|---|---:|
| $(-1,1,1,1)$ | $(1,-1,-1,-1)$ | 0 |
| $(-1,-1,1,1)$ | $(1,1,-1,-1)$ | 18 |
| $(-1,-1,-1,-1)$ | $(1,1,1,1)$ | 50 |
| $(0,2,2,2)$ | $(0,0,0,0)$ | 0 |

The last row shows why the reference check is necessary. The program
prints the prediction, finite reading and scaled reading at six strengths
for each preparation.

~~~sh
cargo run --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_orientation -- --phase-loops
~~~

## Replay

Use [the spine replay](REGISTRATION_SPINE.md#source-map-and-replay).
The [Rust checks](../rust/src/bin/phase_orientation.rs) implement both
control orders, check the finite counterexample, and test every relative
sign pattern at 64 reference phases.

~~~sh
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_orientation
~~~
