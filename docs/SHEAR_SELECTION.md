# When does an oscillator reading measure confinement?

A reversible operation on amplitudes can destroy information in a single
number. In this model, requiring that number to suffice for undoing a
change of labels selects exactly the calibrated confinement reading.

**Main result.** Take a live finite array of [phase sensors](REVERSIBLE_LOOPS.md)
with continuous linear inputs. Allow at least one nontrivial shear of the
complex probe space, with no upper bound on its dimension. The following
conditions are equivalent.

1. Given the substitution and a fixed partner, the new scalar interaction
   suffices to recover the old one for every shear that fixes that partner.
2. For each such experiment some decoder has a finite worst-case absolute
   error over all input amplitudes. The error and decoder may depend on
   the substitution and partner.
3. In two complex probe coordinates the response on **every** attainable
   table agrees, up to one nonzero gain, with the calibrated Gibbs reading
   for every positive inverse temperature and every fixed positive
   quadratic background.

[ShearRecall.oscillator and robust_iff](../lean/mathlib/Unification/RegistrationSpine/ShearRecall.lean)
give the equivalences. [ShearArray](../lean/mathlib/Unification/RegistrationSpine/ShearArray.lean)
supplies the algebra of the sensor and proves the four-counter minimum.
The two complex coordinates are a conclusion. The dimension of the whole
upstream system remains open.

## What the scalar has to remember

An amplitude is a complex linear functional $p$ on a probe space $E$.
A record $r$ is a finite sum of intensities $I_p(x)=|p(x)|^2$.
The local phase response and the interaction of two pulses are

$$
F(r)=\sum_i -\sin(\theta_i)\,f_i(r)^2,\qquad
S(u,q)=F(I_u+I_q)-F(I_u)-F(I_q).
$$

The settings $\theta_i$ need no clock. Each $f_i$ is real linear on
tables, continuous for pointwise convergence. The response is the
small-control coefficient of the reversible loop. Some finite record
must give a nonzero response. No sign, number of sensors, preferred
basis or thermal agreement is prescribed. A registration means $F(r)\ne0$.
Its sign depends on the reference gain. The proof treats a local
oscillator response, without assigning a bit erasure or an elapsed
time to a nonzero reading.

Choose $v\ne0$ with $p(v)=q(v)=0$. The substitution
$x\mapsto x+p(x)v$ has inverse $x\mapsto x-p(x)v$. It takes $u$ to
$u'=u+u(v)p$ and leaves $q$ fixed. A decoder knows $v,p,q$ and receives
only $S(u',q)$. The exact requirement is simply that a tie in this
number implies a tie in $S(u,q)$. The values may change.

This is a physical assumption about which changes count as passive
and how much memory a completed interaction carries. Reversibility of
the full amplitudes alone leaves it undecided. An apparatus that
retains extra information or actively drives the modes can evade it.

## Why a shared blind direction forces zero

Take $a(v)=1$. Along $u_t=a+tp$, the shear replaces $t$ by $t+1$.
Here $t$ labels a linear combination, with no duration or trajectory.
Continuity and additivity of the interaction in the intensity tables give

$$
s(t)=S(u_t,q)=A+Bt+Ct^2,\qquad C=S(p,q).
$$

Suppose $C\ne0$. Choose any real separation $d$ and put
$z=-(B+dC)/(2C)$. Then

$$
s(z)=s(z+d),\qquad s(z-1)-s(z+d-1)=2dC.
$$

The same decoder input would have to recover both old readings. At
least one error is at least $|dC|$. Since $d$ is unrestricted, even a
finite error guarantee forces $C=0$. This last step uses unbounded
amplitudes. The collision at any specified separation is finite.

There is also a direct finite test. If both changes $s(\pm n)-s(0)$
have magnitude at most $\varepsilon$, then
$n^2|S(p,q)|\leq\varepsilon$ by the second difference.
[ShearSelection.finite_bound](../lean/mathlib/Unification/RegistrationSpine/ShearSelection.lean)
applies to ideal scores. Measurement uncertainty must be included in
the bound on each change.

Every summand of a nonnegative table that misses $v$ also misses $v$.
Adding the pair interactions now forces $F(r)=0$ on every such table,
since $F(2r)-2F(r)=2F(r)$. This derives the silence premise of
[detector selection](DETECTOR_SELECTION.md). A live pair must separate
all directions, so at most two complex modes are accessible. A nontrivial
shear needs at least two. Four real counters suffice and are necessary
for continuous additive storage, even to predict this one scalar after
arbitrary additions. Undoing a passive substitution and predicting an
additional pulse are different tasks.

In a resulting basis let $H_r$ be the Hermitian matrix of $r$ and
let $r_\star$ have matrix $\tfrac12\mathrm{Id}$. The uniqueness theorem gives
$F(r)=F(r_\star)J(r)$ with $J(r)=4\det H_r$. In particular the pair
interaction is $4F(r_\star)|u_1q_2-u_2q_1|^2$. Every shear preserves this
quantity exactly. This proves the converse and makes the identity
decoder sufficient. [ShearThermal](../lean/mathlib/Unification/RegistrationSpine/ShearThermal.lean)
also proves equivalence to bounded interaction under repeated mixing.

## What is thermal about it?

Introduce a separate model for the fluctuations of the same accessible
probe. Give an amplitude $x$ relative weight $w(r(x))$ and use ordinary
translation-invariant volume on the unbounded complex amplitudes. Assume
$w$ is continuous, strictly positive and gives positive finite mass to
the reference table. Write $Z_w(r)=\int w(r(x))\,dx$.

[ThermalShape.universal](../lean/mathlib/Unification/RegistrationSpine/ThermalShape.lean)
proves, in a common chart for all such profiles,

$$
F(r)\ne0\ \Longleftrightarrow\ Z_w(r)<\infty,
\qquad
\frac{F(r)}{F(r_\star)}=\frac{Z_w(r_\star)}{Z_w(r)}
\quad\text{when confined}.
$$

A missing direction permits unlimited translation at fixed weight.
For a complete record, a single invertible linear change takes the
energy table to a balanced one. Its volume factor is the same for every
profile. The proof evaluates this factor with a Gaussian as a convenient
test function. Since the normalized density at zero is $w(0)/Z_w(r)$,
the right side is also the ratio of those densities. No normalized
density is assigned to a free mode.

For Gibbs weights a [three-setting measurement](THERMAL_SELECTION.md)
on the tables $b,b+r,b+2r$ removes any fixed positive quadratic trap
$b$. Divide its second difference of densities at zero by that for
$r_\star$. The result is $J(r)$ even on a blind table.

**Temperature needs more information.** If separate nonnegative
penalties combine by multiplying their weights, $w(x+y)=w(x)w(y)$,
and $w(1)<1$, then continuity and positivity force
$w(x)=\exp(-\beta x)$ for $x\geq0$ with $\beta=-\log w(1)>0$.
[ThermalProduct](../lean/mathlib/Unification/RegistrationSpine/ThermalProduct.lean)
also establishes finite reference mass in this case. Interpreting
$\beta$ as inverse physical temperature requires a choice of energy
units and a physical bath. The normalized reading cannot determine it.

## A control that breaks the identification

[ShearTests](../lean/mathlib/Unification/RegistrationSpine/ShearTests.lean)
uses a genuine one-sensor phase response $F_{\mathrm{total}}=(\operatorname{tr}H_r)^2$.
It agrees with $J$ on every balanced table, including every repeat of
the reference. For diagonal intensities $(3/4,1/4)$ it gives 1 while
$J=3/4$. Both modes are confined.

Take $q(z,w)=z$ and $u_t(z,w)=tz+w$. The same substitution
$(z,w)\mapsto(z,w+z)$ sends $t$ to $t+1$. The single sensor gives
interaction $2(1+t^2)$. The following numbers are interaction scores,
with individual pulse readings subtracted.

| Input pair | Coefficient | Single sensor | Four phase sensors | Gibbs | Modified weight |
|---|---:|---:|---:|---:|---:|
| A | −2 | 10 | 4 | 4 | 4 |
| B | 0 | 2 | 4 | 4 | 4 |
| A after substitution | −1 | 4 | 4 | 4 | 4 |
| B after substitution | 1 | 4 | 4 | 4 | 4 |

The last two columns use direct numerical integration with the fixed trap
from the repeat test. The modified weight is $(1+x)e^{-x}$ for
nonnegative $x$. Its mass on the tested complete table is three times
the Gibbs mass. Calibration cancels that difference. The phase controls
use a finite amplitude of $10^{-6}$. Numbers are rounded to eight decimal
places. The Rust checks test quadrature and finite controls independently
of the symbolic determinant formula.

Run [thermal_window.rs](../rust/src/bin/thermal_window.rs) from the repository root.

```sh
cargo run --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin thermal_window -- --shear
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin thermal_window
```

## What a physical application still needs

The [integrated replay](REGISTRATION_SPINE.md#source-map-and-replay)
checks the Lean results. The next physical test is to specify which
probe substitutions a proposed device treats as changes of description,
then check for collisions without giving the decoder hidden memory.
A shear can change a pre-existing amplitude norm. If that norm is
physically distinguished, treating all shears as passive is a strong
assumption. One must also show why the same intensity table controls
the fluctuation weights. Compact phase variables, an independent energy
penalty or a second stored reading can change the conclusion.

The count concerns directions accessible to one registration. An
infinite family of different queries may still access an
[infinite-dimensional whole](DETECTOR_SELECTION.md). Neither the
physical existence of that whole nor a spacetime horizon follows
from this calculation.
