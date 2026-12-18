# What can one oscillator reveal?

Watch only the energy of the fundamental, $R_u(t)=x_0(t)^2$, in the
[continuous ladder](CONTINUOUS_TRANSFER.md) starting from $u$.
Assume real nonnegative initial amplitudes with $u_0>0$ and finite
total energy. All times use the same calibrated unit of interaction.

**With exact data**, the trace on any nonempty open interval of positive
times determines the entire rotating-frame path, including its past and
future. **With any fixed positive error tolerance**, even the trace over
the whole future can be compatible with two initial states at least one
unit apart in Hilbert norm. Both can have energy exactly two.

The [Lean entry point](../lean/mathlib/Unification/HilbertHydrodynamics/TraceSpine.lean)
is `Unification.HilbertHydrodynamics.TraceSpine`. The proofs below use
`HilbertSpine.Harmonic`.

## Recovering a path

[Every coordinate is positive](../lean/mathlib/Unification/HilbertHydrodynamics/ContinuousFront.lean)
at every positive time. On the observation interval take the positive
square root of $R_u$ to recover $x_0$. The differential equation gives

$$
x_{j+1}(t)=\frac{x_{j-1}(t)^2-\dot{x}_j(t)}{x_j(t)},\qquad x_{-1}=0.
$$

If two traces agree, the two fundamental amplitudes agree throughout the
interval. Their derivatives there agree as well, so the formula forces
equality of the next amplitudes. Repeat on the same interval for every
index. The two states now agree at an interior time. Applying the inverse
flow gives the same initial state.

[The proof](../lean/mathlib/Unification/HilbertHydrodynamics/WindowReadout.lean)
uses equality of functions on an open set. It gives no reconstruction
from finitely many samples or finite-order derivatives. The
[discrete proof](BOUNDARY_READOUT.md) uses the finite distance a signal
travels per tick. That premise fails for this flow.

[The comparison across primes](../lean/mathlib/Unification/HilbertHydrodynamics/TraceSpine.lean)
also permits different prime labels and different names for the
calibrated pair laws. They all induce the same equation on the real
amplitudes. The trace determines that path. The free rotation frequency
has dropped out, so a measurement sensitive to the phase or another
frequency-dependent quantity would be needed to distinguish the labels.

## How little a distant pulse changes the trace

Put one unit of amplitude at zero, giving the state $e_0$. Compare
this with $u_n=e_0+e_{n+1}$. For any two inputs $u,v$ with norms at
most two that agree on the first $n$ coordinates, the
[locality estimate](../lean/mathlib/Unification/HilbertHydrodynamics/WindowEstimate.lean)
gives

$$
  |R_u(t)-R_v(t)| \le 16\exp(16t)\,2^{-n},\qquad t\ge 0.
$$

Each derivative at a site uses only the two adjacent products. If all
amplitudes differ by at most $D$ on those sites, the derivative difference
is at most $8D$. The same product estimate controls the
[alternating gate](../lean/mathlib/Unification/HilbertHydrodynamics/BondEstimate.lean).
Induction with the envelope $4\exp(16t)2^{-n}$ for amplitude differences
pays for one additional matching site at each step. The bound grows
with time. It suffices for any fixed observation window.

To cover **all** future times, first wait until the trace for $e_0$ is
small at a time $T$. Then choose $n$ large enough for the bound to
be small throughout $[0,T]$. Both traces are now small at $T$.
Each remains nonnegative and nonincreasing, so neither can have a
large excursion later. This [tail argument](../lean/mathlib/Unification/HilbertHydrodynamics/DistantPulse.lean)
gives uniform convergence of the entire forward traces to that of $e_0$.
The two successive preparations $u_n,u_{n+1}$ have the same energy
and differ by one at coordinate $n+1$. Their traces can therefore be
arbitrarily close while their states stay separated.

## A limit for every decoder

Allow a time-dependent scalar detector $g_t$ with
$|g_t(a)-g_t(b)|\le |a-b|$ for all real $a,b$ and $t\ge0$.
The identity works. The [Gaussian window from the ERH project](BOUNDARY_SIGNAL.md#a-smooth-detector-from-the-erh-proof)
also has this property under its stated variance condition.

[The decoder theorem](../lean/mathlib/Unification/HilbertHydrodynamics/TraceResolution.lean)
allows **any** fixed rule $D$ from a trace to an initial state. For
each $\varepsilon>0$ there is a prepared input $u$ of total energy two
and a record $z$ such that

$$
  |g_t(R_u(t))-z(t)|<\varepsilon\quad(t\ge0),\qquad
  \|D(z)-u\|\ge\tfrac12.
$$

Use the exact record of one of the two preparations as the common record.
It is admissible for both. By the triangle inequality the decoder misses
at least one of them by half their separation or more. This is a
worst-case statement for a bounded error, with no probability law,
sampling schedule or assumptions on the decoder's computing power.
It does not say that a particular detector fails on every state.
The proof addresses inference about one reversible evolution. It
supplies no physical mechanism for choosing between future evolutions.

## A finite precision check

Run `python3 checks/verify_trace_resolution.py` from the repository root.
In a closed finite chain at time four, moving the second pulse from
site 5 to 6 changes the first energy by about $1.24\times 10^{-5}$.
Moving it from site 8 to 9 changes it by about $4.51\times 10^{-21}$.
The latter two computed energies round to the same binary64 number.
The check compares 14 and 20 sites, 512 and 1024 Runge–Kutta steps,
and 55 and 75 decimal digits. This is a numerical comparison at one time.
The all-time bound above comes from the proof.
