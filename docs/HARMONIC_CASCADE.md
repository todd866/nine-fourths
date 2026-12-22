# What fixes the interaction between two harmonics?

If two modes carry equal energy in two preparations, can the direction
of exchange be different? Yes. In this model the real pairs $(1,1)$
and $(1,-1)$ give opposite signs for the next transfer, even though
the energy of each mode agrees. The missing information is the relative
phase.

We can derive the local generator up to one complex coefficient under
three assumptions. A further choice of sample time and of which pairs
interact gives a reversible cascade on infinitely many modes.
[The reflecting chain](REFLECTING_CHAIN.md) moved signals along separate
outgoing and incoming streams. Here the amplitudes stay on their own
labels and exchange energy with their neighbors.

## Which frequencies can interact?

The [prime gas](../lean/mathlib/Unification/Primes.lean) assigns angular
frequency $\omega_n=\log n$ to occupation label $n$. Write
$U_n(t)=\exp(-it\omega_n)$. Then for positive integers

$$
U_m(t)U_n(t)=U_k(t)\text{ for every real }t
\quad\Longleftrightarrow\quad mn=k.
$$

[HarmonicLabels](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicLabels.lean)
uses a half-turn at the difference frequency to exclude a mismatch.
Matching at just one time would permit aliases. For second harmonics
the next label is forced to be $n^2$. Starting with a prime $p$ gives

$$
n_j=p^{2^j},\qquad \omega_j=2^j\log p.
$$

The repeated self-interaction is a choice. Other products such as
$2\times3=6$ also meet the resonance rule. The octave ratio itself
would work for any positive base frequency. The logarithmic spectrum
embeds this ladder in the full set of prime occupation states.

## The local law

Use energy amplitudes $(a,b)\in\mathbb C^2$ in a rotating frame. The
squared norm is the energy of the pair. Write $F=(F_1,F_2)$ for its
interaction derivative. Require the following.

1. The law is quadratic over the reals. The proof uses scaling by
   real numbers and a vanishing third finite difference. Every map
   $F(v)=B(v,v)$ for a real bilinear $B$ satisfies these identities.
2. Free evolution commutes with the interaction field.
   For $u=e^{-i\omega_j t}$ the condition is
   $F(ua,u^2b)=(uF_1(a,b),u^2F_2(a,b))$ at every real time.
3. The field is tangent to every energy sphere, so
   $\operatorname{Re}(\bar a F_1+\bar b F_2)=0$ at every state.

[HarmonicQuadratic](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicQuadratic.lean)
and [HarmonicSpectrum](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicSpectrum.lean)
prove that these conditions are equivalent to

$$
\dot a=-\bar g\,\bar a b,\qquad \dot b=g a^2
$$

for a single complex constant $g=F_2(1,0)$. The proof tests the
energy equation at $a$ and at $(1+i)a$ to recover both real components.
[HarmonicConserve](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicConserve.lean)
checks the converse and the derivative of $\operatorname{Im}(a^2\bar b)$
at unit coupling. Even $g=0$ is allowed. Symmetry alone does not
force an interaction or determine how quickly it happens.

## One sampled collision

Set $g=1$ and restrict to real amplitudes. For $(1,0)$ the
[explicit pulse](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicPulse.lean)
is $(\operatorname{sech}t,\tanh t)$. With arbitrary real initial data
of radius $r=\sqrt{a^2+b^2}>0$, take the sample at
$\tau(r)=\operatorname{arsinh}(r)/r$. The
[exact trajectory](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicFlight.lean)
at that instant is

$$
s=\sqrt{1+a^2+b^2},\qquad
G(a,b)=\left(\frac a{s+b},\ b+\frac{a^2}{s+b}\right).
$$

The zero pair stays fixed. This is an energy-dependent sampling
convention. One full update of the ladder is a discrete step.
It does not assert that all pairs share one elapsed continuous time.
The [gate](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicPair.lean)
preserves $a^2+b^2$ and has inverse $RGR$ for $R(a,b)=(a,-b)$.
At $b=0$, $G(a,0)$ coincides with the previous resonant mixer applied
to $(a,0)$ with control $a$. The maps differ in general. With both
inputs one and control one, the mixer's lower output is zero while
$G$ gives $1/(\sqrt3+1)$.

[HarmonicReversal](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicReversal.lean)
uses the same isolated gate repeatedly. The orbit of $(1,0)$ approaches
the fixed point $(0,1)$ while staying distinct from it at every finite
step. At any fixed positive resolution, eventually both outputs fall
within that distance of one another. Their exact inverse images still
differ by one in the first coordinate. The proof uses the maximum
of the two coordinate differences. The numerical check uses Euclidean
distance, which also tends to zero. Invertibility and energy
conservation alone cannot guarantee recurrence, even in two real
dimensions. This nonlinear map need not preserve area.

## From one bond to the whole ladder

In the [first layer](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicLayers.lean)
apply $G$ to $(0,1),(2,3),\ldots$ in parallel. In the second, apply it
to $(1,2),(3,4),\ldots$ and leave the fundamental fixed. Here the pairs
are indices. This rule acts on a fixed signed real sequence $x_j$ with
$\sum_j x_j^2=E<\infty$. The inverse undoes the layers in reverse order.

An aligned preparation means $x_j\ge0$ in this frame. Each update
preserves this condition. On an active pair $(a,b)$ with $b\ge0$,
the energy leaving the lower mode obeys

$$
a^4\le 4(1+E)\left(a^2-G_1(a,b)^2\right).
$$

Each finite prefix has exactly one boundary interaction per cycle.
[HarmonicCuts](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicCuts.lean)
identifies the prefix decrease and
[HarmonicEscape](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicEscape.lean)
sums the bound in time. Thus every fixed mode has summable fourth
powers over time. At late times every finite prefix has vanishing
energy. The same trajectory keeps energy $E$ at every finite time.

In the original amplitudes $A_j=x_j/\sqrt{\omega_j}$, the population
$\sum_j |A_j|^2$ tends to zero while $\sum_j \omega_j |A_j|^2=E$.
The tail population from index $J$ onwards is bounded by
$E/(2^J\log p)$. The infinite sum is controlled by
[the same weighted limit](../lean/mathlib/Unification/HilbertHydrodynamics/ChainTail.lean)
as the detector in the reflecting chain.

## Which way is forward?

The nonnegative sector gives a monotone forward record. The
[time reversal](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicMirror.lean)
negates all amplitudes except the fundamental and applies the second
layer. This operation is an involution and conjugates the cycle to
its inverse. The single pulse at level zero is fixed by it.

Let $C_k(n)$ be the energy in the first $k$ modes at integer time $n$
for that pulse. For $n,j\ge0$ the exact identities are

$$
 C_{2j+1}(-n)=C_{2j+1}(n),\qquad
 C_{2j}(-n-1)=C_{2j}(n).
$$

The one-tick shift comes from the order of the two layers. The same
local loss occurs looking away from the preparation in either direction.
Selecting a preparation is consequential. These identities do not pick
a universal thermodynamic arrow or establish fluid blowup.

## Reproduction and related work

Import [Unification.HilbertHydrodynamics.HarmonicCascade](../lean/mathlib/Unification/HilbertHydrodynamics/HarmonicCascade.lean).
The main results in namespace `HilbertSpine.Harmonic` are `generator`,
`flight_sample`, `inverse_resolution`, `cascade` and `past_seed`.
Run the [control](../checks/verify_harmonic_cascade.py) with
`python3 checks/verify_harmonic_cascade.py`. The finite simulation
starts with one unit pulse and pads beyond two sites per cycle.
At 256 cycles the first eight sites retain about 0.000519 units of
energy. The full energy is one. A signed reversal test compares
binary64 and 70-digit arithmetic for the same input.

Second-harmonic exchange has a long history in
[nonlinear optics](https://doi.org/10.1103/PhysRev.127.1918). Logarithmic
spectra and driven resonant cascades are also studied in
[number-theoretic traps](https://arxiv.org/abs/2410.13988).
[Inviscid dyadic shell models](https://arxiv.org/abs/0811.1689) use
related quadratic transfer terms in simultaneous differential equations.
Our two-layer map has its own sampling rule and conservation proof.
