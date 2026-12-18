# When the clock returns and the local energy does not

A phase reading can come arbitrarily close to its old value while the
energy in a local oscillator tends to zero. This example separates two
questions. When does a coupling turn on? Where does its output go?

Use `import Unification.HilbertHydrodynamics.ResonantBath` and namespace
`HilbertSpine.Scattering`. The [whole](../lean/mathlib/Unification/HilbertHydrodynamics/ResonantBath.lean)
is an instance of [ReversibleWhole](../lean/mathlib/Unification/TimeFromReversibleWhole.lean).
Every output is retained. Its inverse recovers the old clock before
undoing the most recent collision.

## Which assumption matters?

Consider one cavity, a line with cells indexed in both directions,
and the [fixed prime detector](PRIME_READOUT.md). At each tick the cavity
interacts with the next incoming cell. The cell then travels away. A line
of this kind is a model assumption in the spirit of
[repeated interactions](https://arxiv.org/abs/1305.2472).
Here the state consists of complex amplitudes and the controller is
deterministic. We assume the clock receives no feedback from the ports.

In [the uncoupled field](../lean/mathlib/Unification/HilbertHydrodynamics/FieldReturn.lean),
every fixed square-summable preparation has arbitrarily late approximate
returns in norm. Even an infinite list of independent prime phases allows
this. In the model below, one active clock mode already suffices for
escape. For example, set $r=2$, $c_2=\sqrt{2}$ and all other amplitudes
to zero. Then $|z_n|^2=1/2$ at every tick. With blank input the local
energy is exactly $(2/3)^n$ times its initial value. The return path
matters even when the clock has no phase differences at all.

| Time after preparation | Normalized detector intensity | Local share on the line | Local share with an eight-tick return |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 |
| 8 | 0.260731 | 0.066247 | 0.066247 |
| 9 | 0.505580 | 0.054788 | 0.025926 |
| 53 | 0.986793 | 6.77 × 10⁻⁸ | 0.039692 |
| 57 | 0.267097 | 1.63 × 10⁻⁸ | 0.622247 |

[The finite control](../checks/verify_resonant_bath.py) uses primes 2, 3
and 5, with positive amplitudes proportional to $1/p$ and reference 2.
The last two columns give the fraction of the initial cavity energy
remaining before each collision. They agree until an old output can
affect the cavity. The detector column divides by its own initial
intensity. The example tests 16 combinations of clock size and return
delay, including a single prime and a loop longer than the experiment.
It reverses all 80 steps from the final clock, cavity and channel.

## The reversible exchange

For a reference prime $r$ use the period $T_r=2\pi/\log r$. With
$\sum_p |c_p|^2=2$ the complex detector reads

$$
 z_n=\sum_p \frac{c_p}{p}\exp(-i n T_r\log p).
$$

For a cavity amplitude $x_n$ and incoming cell $y_n$, the
[chosen interaction](../lean/mathlib/Unification/HilbertHydrodynamics/ResonantGate.lean)
produces a new cavity amplitude and a departing cell $q_n$ by

$$
 \binom{x_{n+1}}{q_n}
 = \frac{1}{\sqrt{1+|z_n|^2}}
 \begin{pmatrix}1&-\overline{z_n}\\ z_n&1\end{pmatrix}
 \binom{x_n}{y_n}.
$$

Replacing $z_n$ by $-z_n$ inverts the collision. For each fixed $z_n$
the matrix is unitary. The joint evolution including the control is
generally nonlinear. This choice of interaction is additional physics
in the model. The prime frequencies alone do not specify it.

With zero incident amplitude the emitted fraction is
$F(z)=|z|^2/(1+|z|^2)$. Increasing the magnitude of the weighted
alignment increases this fraction. A coherent incoming signal can also
refill the cavity. For instance, the two incoming amplitudes $0.6$ and
$-0.6$ give different futures at the same real $x=0.8$, with identical
total energy and the same nonzero real control.

All transport cells and the cavity have bare frequency $\log r$.
Their free phase is one at the sampling interval. The clock modes
carry weights $\log p$. The theorem `conserved_energy` assumes the
clock has finite weighted energy and both half-lines have finite squared
norm. It preserves their combined energy in one step. A square-summable
clock alone need not have finite weighted energy.

Why equal frequencies? If only two unequal modes change, conservation
of both population and weighted energy implies

$$
 (\log p-\log q)\,\Delta |x|^2=0.
$$

The theorem `distinct_frequencies` rules out any net two-mode transfer
under those conditions. A model for exchange between unequal prime
frequencies needs another degree of freedom, a work term, or a change
to one of the conservation laws.

## Why the cavity empties

1. [Extract one coefficient](../lean/mathlib/Unification/HilbertHydrodynamics/PrimeExcitation.lean)
   by averaging the complex record against the inverse phase of that
   prime. The limit is $c_p/p$. The sampled nodes are distinct and the
   weights are summable after multiplication by the amplitudes. Hence
   the record cannot vanish identically. The common delays from
   [UniformReadout](../lean/mathlib/Unification/HilbertHydrodynamics/UniformReadout.lean)
   repeat a nonzero reading arbitrarily late. The positive threshold
   depends on the preparation.
2. [Sum the collision balances](../lean/mathlib/Unification/HilbertHydrodynamics/ScatteringLimit.lean).
   With square-summable input the output is square-summable too, and
   $|x_n|^2$ has a limit. Whenever $|z_n|>b>0$,
   $b^2|x_n|^2\le 2(1+b^2)(|q_n|^2+|y_n|^2)$.
   The right side tends to zero. Arbitrarily late crossings force the
   whole limit to vanish.
3. [Keep both halves of the channel](../lean/mathlib/Unification/HilbertHydrodynamics/ResonantPorts.lean).
   The actual step and its inverse give the two escape theorems. In the
   forward direction the total emitted population equals
   $|x_0|^2+\sum_{n\ge0}|y_n|^2$. The reverse statement exchanges the
   roles of the two streams.

The joint theorem `local_decay` gives constant total energy at every
forward tick and an empty cavity in the limit towards **both** temporal infinities
when both streams have finite energy. Zero incoming data give monotone
forward decay. Reversing a finite run feeds the stored output back in
the required order and restores the starting state. A preparation with
both streams blank picks out a special instant, with decay on either
side. Selecting one direction as the future requires additional boundary
information. No heat law or irreversible global update follows here.

## What can be reused from the extended Riemann proof?

The [response bound](../lean/mathlib/Unification/HilbertHydrodynamics/GateResponse.lean)
gives $|F(z)-F(w)|\le |z-w|$. With zero incoming amplitude this
controls the error in the emitted fraction. It also applies when the
control is supplied by a different detector.

For a Gaussian window of nonnegative width and variance at least one,
moving the centre by $\delta$ changes this fraction by at most
$|\delta|\sum_p|a_p|$ for absolutely summable complex coefficients.
This is a one-collision calibration bound. It neither identifies
zeta-zero frequencies with prime clocks nor needs a zero-location result.

The following optional check composes the same `GateResponse.lean`
with [GaussianReadout](https://github.com/todd866/nine-fourths/blob/82bcb1a615222efc7a86e0bd928d761575598c14/checks/prime_joins/GaussianReadout.lean)
on the [pinned upstream library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Gaussian)
using Lean 4.34.1. The main 4.36 build has no dependency on that library.

```lean
import GaussianReadout
import Unification.HilbertHydrodynamics.GateResponse

/-!
# Tuning a Gaussian frequency window before a collision
-/

noncomputable section
namespace PrimeJoins
open HilbertSpine.Scattering

/-- At fixed input the same calibration bound holds for the fraction
of local energy emitted into an empty port. -/
theorem gaussian_exchange {a : Nat.Primes → ℂ} (ha : Summable fun p => ‖a p‖)
    {b v : ℝ} (hb : 0 ≤ b) (hv : 1 ≤ v) (x y : ℝ) :
    |fraction (readout a b v x) - fraction (readout a b v y)| ≤
      (∑' p, ‖a p‖) * |x - y| :=
  (fraction_change _ _).trans (readout_change ha hb hv x y)

end PrimeJoins

#print axioms PrimeJoins.gaussian_exchange
```
