# When does an alignment leave a protected bit?

A strong encounter can select the right answer and still leave it
energetically open to reversal. In this model there is an exact boundary.
It depends on both the fraction of energy collected and the strength of
the signal applied to the memory. The two quantities play different roles.

Consider a bank of four modes with phases $s\log p$ for $p=2,3,5,7$.
Use the same coupling $g=0.02$ and the same input sign on both sides of a later near-reunion
and at its sampled peak.

| Label $s$ | Captured fraction $q$ | Correct sign at driven minimum | Energy on removing the signal | A route to both signs at this energy? |
|---:|---:|:---:|---:|:---:|
| 540.86 | 0.866451 | yes | 3.983969 | no |
| 541.61 | 0.987070 | yes | 4.004753 | yes |
| 542.36 | 0.864973 | yes | 3.983554 | no |

Each row is a separate numerical preparation. A step of 0.01 locates a
sampled maximum above 0.98, starting the search beyond label 100.
The search does not track one memory through the encounter.
The classification below holds for every
$0<q<1$, every positive gain and both signs. A route means a connected set
of allowed configurations. The upper bounds construct continuous arcs.
They permit a fall and a later rise up to the initial energy. A purely
dissipative evolution might stop at the first minimum instead.

## The memory consists of three oscillators

Take the [shared receiver](PRIME_CAPTURE.md) $m=N^{-1}\sum_i e^{i\theta_i}$
with $q=|m|^2$. Treat the middle oscillator of a separate memory loop as
the phase reference. Its two neighbours have relative phasors $x,y$ of
unit modulus. Each compares both its phase and the phase acting on the
receiver with the reference. For example, the first mismatch is
$|x-1|^2+|mx-m|^2$. The closing link favours opposition. In memory energy units,

$$
E_q(x,y)=(1+q)(|x-1|^2+|y-1|^2)+|x+y|^2
=4-(1-q)^2+|x+y-(1+q)|^2.
$$

This choice introduces frustration. All three preferences cannot be met.
Replacing the last plus by a minus leaves just one ground state. With
the inverted link and $q<1$ the two minima have
$\Re x=\Re y=(1+q)/2$ and opposite imaginary parts. Read the sign
of $\Im x$. The two minima coincide at $q=1$.

**The separating energy is exactly 4.** Every connected way of changing
sign contains a state with $\Im x=0$. Even after optimizing $y$, that
state costs at least 4. An arc with $y=\bar x$ attains the bound through
$(1,1)$. The height above either well is $(1-q)^2$. The absolute ceiling
stays at 4 as the bank changes. Any connected family below 4 preserves
the sign. A decrease in $q$ at fixed memory phases only lowers $E_q$.

There is a direct precedent. Dividing the energy by $2(1+q)$ gives the
half-flux three-junction potential with $\alpha=1/(1+q)$, up to phase
conventions. [Orlando et al. (1999)](https://arxiv.org/abs/cond-mat/9908283)
already describe the double well and the bifurcation at $\alpha=1/2$.
The questions here concern the receiver, the drive and its removal.
The model uses classical relative phases. It assumes no junction hardware,
quantum tunnelling, spatial locations or external clock.

## What selects the sign?

Changing $q$ alone treats the two wells equally. To select a message, feed
a second port $z=m$ or $z=-m$ and couple the difference of interference
powers to the imaginary component of the first relative phasor. The
coupling is a model assumption. For a requested sign $\sigma=\pm1$,
take $z=-\sigma m$ and $g>0$. The driven potential is

$$
D=E_q+g\bigl(|m+z|^2-|m-z|^2\bigr)\Im x
  = E_q-4gq\,\sigma\Im x .
$$

Prepare **any global minimum** of $D$, then remove just the signed
interaction at fixed phases and fixed $q$. Such minima exist by
compactness. Comparing with the favoured undriven well proves that
every minimum reads correctly. Whether a physical device reaches one,
and how it disconnects, remain open.

Define $a=(3q-1)/(1+q)$. For $1/3<q<1$ write

$$
g_*(q)=\frac{(1+q)(1-q)\sqrt{1-a^2}}{2 q (2-q)a}.
$$

| Input | After disconnection |
|---|---|
| $0<q\le 1/3$, any finite $g>0$ | The sign is protected by a positive energy gap. |
| $1/3<q<1$, $0<g<g_*(q)$ | The sign is protected by a positive energy gap. |
| $g=g_*(q)$ | The energy is exactly 4 and both wells are accessible. |
| $g>g_*(q)$ | The energy exceeds 4 and both wells are accessible. |

Lean uses the equivalent sign of a margin, avoiding division by $a$.
All rows involving $g_*$ assume $q>1/3$.
For $q=0$ the signal vanishes. At $q=1$ the undriven wells merge.
Substitution into the formula gives $g_*(q)\sim\sqrt{2}(1-q)^{3/2}$
as $q$ approaches 1 from below. This asymptotic is an algebraic reading
of the checked boundary. A fixed positive gain eventually exceeds it.

### Why this is an exact escape test

For $q\ge 1/3$, put $h=\sqrt{1-a^2}$. Orient imaginary components toward
the desired sign. The trial configuration $x=a+ih$,
$y=(1+q-x)/(2-q)$ has energy 4. For any valid pair, writing $r=\Re x$
and $w=\sigma\Im x$, completing another square gives

$$
(2-q)(E_q-4)\ge 2(1+q)(1-q)(a-r).
$$

The unit circle gives $2a(a-r)\ge 2h(w-h)+(w-h)^2$. Compare the driven
minimum with the trial pair. Equality at the trial pair requires stationarity
under a change of the first phase, which fixes $4gq\,a(2-q)=2(1+q)(1-q)h$.
These bounds determine the sign of $E_q-4$ on each side. Below $q=1/3$,
one may compare directly with $x=i,y=(4-3i)/5$ in oriented coordinates.

A high energy by itself need not imply an escape route on an arbitrary
landscape. Here the drive only involves $x$. At any driven minimum, $y$
must point along $1+q-x$. Keep it pointing that way and increase $r$ to
one along the unit semicircle. The excess above the well floor is

$$
\left(\sqrt{1+(1+q)^2-2(1+q)r}-1\right)^2 .
$$

The inner square root decreases to $q$. The maximum cost along the
curve occurs at an endpoint. The far endpoint is $(1,1)$, from which
the two symmetric arcs reach both wells at cost at most 4.
This supplies the route whenever the starting energy is at least 4.

**Prime recurrence.** With any finite bank containing at least three
distinct primes, the log-prime family never reunites exactly at nonzero
$s$. Yet for every fixed $g>0$ and every lower label bound there is a
larger $s$ where the selected bit is correct and a route to both signs
exists after release. The threshold is generic to the memory. The prime
argument supplies recurring configurations. The label orders possible
configurations without assigning a duration or deriving the order itself.

## What changes when the bank can supply energy?

This is a different experiment. Remove the signed drive and allow $q$ to
vary. Let $j$ be the bank energy per mode in memory units and $c=Nj$.
The potential of the combined system is

$$
H=c(1-q)+E_q .
$$

Start at a well with fraction $r$. Switch to the opposite well at the same
$r$, allowing $0\le q\le Q$ and $r\le Q\le 1$. The least possible
maximum rise above the initial $H$ equals

$$
\max\left\{\bigl(\max(0,1-r-c/2)\bigr)^2,\ (1-r)^2-c(Q-r)\right\}.
$$

The first term prices entry along the moving well floor. The second
prices the sign change. Starting at $r=0$ and allowing $Q=1/2$ is enough
to change signs at no rise above initial energy exactly when $c\ge2$.
Half the captured **energy fraction** corresponds to mean amplitude
$1/\sqrt{2}$. Both endpoints have equal total potential, so a cycle that
dissipates energy needs replenishment.

The [prime encounter theorem](../lean/mathlib/Unification/RegistrationSpine/MemoryEncounter.lean)
lifts this test to actual configurations $q(s)$, with at least two distinct
primes. Choose $r=1-2/N$. There are arbitrarily far excursions from $r$
to above $1-1/N$ and back to $r$. On each constructed excursion the
zero-rise criterion is exactly $jN^2\ge4$. The choice of starting level
depends on $N$. The result does not give a universal law for increasing
dimension. A connected passage can keep the bank label fixed while the
memory changes.

For example, take $N=4$ with distinct primes, so $r=1/2$. The same
excursion argument allows any peak threshold strictly below one. For
$0<g<\sqrt{2}=g_*(1/2)$ the released state is protected at both
endpoints. Choosing the peak sufficiently near one makes it open to
both signs there. This is a corollary for separate preparations at
those labels. Tracking a single driven state is a further problem.

## What would make a clock?

The memory distinguishes a readable sign from a protected record.
At fixed gain the same bank can support either result. A possible
protocol is to reduce the drive as alignment tightens or disconnect it
on the declining side of an encounter. A physical account still has to
produce the protocol, the energy balance during switching and a source
of directionality. No relaxation law, noise model, spontaneous arrow,
gravity law or metric follows here. An energy barrier alone supplies
neither a lifetime nor an irreversible increase in entropy.

[Reliable write intervals](COMMIT_WINDOWS.md) extends this model to
finite preparation error, arbitrary initial phases and a fixed disturbance
margin. It compares the histories and update costs of two registers
observing the same availability signal.

## Replay and numerical checks

The [registration spine](REGISTRATION_SPINE.md#source-map-and-replay)
includes the proofs. The following entry points are under
`Unification.RegistrationSpine`.

| Question | Lean entry points |
|---|---|
| Where do the wells come from? | [PhaseMemory](../lean/mathlib/Unification/RegistrationSpine/PhaseMemory.lean) `receiver`, `ground`, `ordinary` |
| What is the fixed-input barrier? | [PhaseBarrier](../lean/mathlib/Unification/RegistrationSpine/PhaseBarrier.lean) `exact_height` |
| Can the bank pay for switching? | [MemoryControl](../lean/mathlib/Unification/RegistrationSpine/MemoryControl.lean) `lower`, [MemoryRoute](../lean/mathlib/Unification/RegistrationSpine/MemoryRoute.lean) `exact`, `no_climb` |
| Can actual prime configurations do this? | [MemoryLift](../lean/mathlib/Unification/RegistrationSpine/MemoryLift.lean) `passage`, [MemoryEncounter](../lean/mathlib/Unification/RegistrationSpine/MemoryEncounter.lean) `joint`, `prime_window` |
| What selects and protects the bit? | [MemorySelection](../lean/mathlib/Unification/RegistrationSpine/MemorySelection.lean) `interference`, `select`, `protected_read` |
| What is the exact signal threshold? | [MemoryBoundary](../lean/mathlib/Unification/RegistrationSpine/MemoryBoundary.lean) `support`, [MemoryThreshold](../lean/mathlib/Unification/RegistrationSpine/MemoryThreshold.lean) `release`, `overdrive` |
| Is there a route to both signs? | [MemoryValley](../lean/mathlib/Unification/RegistrationSpine/MemoryValley.lean) `on_curve`, [MemoryRelease](../lean/mathlib/Unification/RegistrationSpine/MemoryRelease.lean) `exact_release`, `prime_escape` |

[The Rust experiment](../rust/src/bin/phase_memory.rs) searches both
angles independently on a periodic grid, refines the minimum and bisects
the gain. It also solves a discrete minimax path problem using both
angles and the bank fraction. These floating-point searches check the
formulas independently of the Lean construction. They give no formal
bounds on discretization error.

| $q$ | Critical gain from formula | Angular search |
|---:|---:|---:|
| 0.50 | 1.414213562 | 1.414213463 |
| 0.90 | 0.047896716 | 0.047896719 |
| 0.99 | 0.001421552 | 0.001421555 |

For $r=0$, $Q=1/2$, $c=2$, the continuum barrier is zero. The
$72\times72$ angle grid with 32 bank intervals gives 0.00380530.
Doubling the resolution on all three axes gives 0.00095178.

```sh
cargo run --release --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_memory
cargo test --locked --manifest-path rust/Cargo.toml -p turbulence_ninefourths_sim --bin phase_memory
```
