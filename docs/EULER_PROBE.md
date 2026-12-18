# What can a single Euler probe see?

**One smooth inviscid flow has a compact, infinite-dimensional closure of simultaneous spatial samples.** A stationary sensor reads those samples later, one by one. The theorem fixes the metric and asserts one fixed choice of sampling locations. It holds for one solution, even if the observer misses an arbitrarily long initial part of the run.

[Lean module](../lean/mathlib/Unification/EulerProbeDimension.lean) · [Rust experiment](../rust/examples/euler_probe.rs) · [Prime flow theorem](../lean/mathlib/Unification/TimeInfiniteD.lean) · [Related clock and inverse concentration proofs](https://github.com/todd866/registration-clocks/blob/25f091e3e46aca68bb146eaf462e9acce9929791/docs/prime-time.md)

![Two readings per turn from one exact Euler signal. The prime-ratio pair visits points across a square. The rational pair visits three points.](euler-probe.svg)

## A field, an instant and a later measurement

Take the incompressible Euler equations at constant pressure on the periodic three-dimensional box of side $2\pi$. Write the velocity as

$$
u(t,x,y,z)=\left(1,\sin(x-t),\sin\big(y-t\sin(x-t)\big)\right).
$$

This is a translating version of the explicit shears studied by [Bardos and Titi (2010)](https://doi.org/10.3934/dcdss.2010.3.185). The profile travels along $x$ at speed one. Its transverse velocity advects the vertical component along $y$. All components stay within $[-1,1]$. Along $x=t,y=0$ the spatial derivative $\partial_x u_3$ is exactly $-t$. Shear creates fine structure over time while the solution remains smooth at every finite time.

Place a vertical velocity probe at the origin. The resulting scalar time series is

$$
h(t)=u_3(t,0,0,0)=\sin(t\sin t).
$$

At any whole turn $s=2\pi k$ and any delay $d$, transport gives

$$
\boxed{u_3(s,-d,d\sin d,0)=h(s+d).}
$$

The left side is a spatial sample at the **start** of the observation. The right side is a later reading at the **same sensor**. Choose a list of delays and the entire list of future readings already exists as a simultaneous spatial pattern. No fit or reconstruction algorithm enters this equality.

Lean checks the material derivatives, divergence, spatial periodicity, component bounds, gradient and transport identity in *solves_euler*, *periodic*, *bounded*, *gradient*, *one_run* and *upstream_sample*.

## Where the primes enter

Take $m$ distinct primes $p_i$ and a prime $q$ larger than all of them. Set

$$
r_i=\frac{\log p_i}{\log q}, \qquad d_i=\pi-\arcsin r_i.
$$

Every delay lies in the same interval $(\pi/2,\pi)$. At turn $k$ the readings are

$$
h(2\pi k+d_i)=\sin(2\pi k r_i+d_i r_i).
$$

These phases visit arbitrarily close to any simultaneous target. The proof uses *dense_primeFlow_tail* in the existing time-line development. Approximate the anchor phase at $q$ near $\pi$, away from the cut at zero. Subtract its representative in $[0,2\pi)$ to return exactly to a whole turn. Correct the target phases at the other primes for this subtraction and for the fixed delays. The starting time can be chosen late enough to absorb a correction of one turn. This proves *turn_cube*.

Thus **for every $m$, every target vector in $[-1,1]^m$, every positive tolerance and every starting threshold**, there is a later whole turn whose vector matches the target to that tolerance. The delays are fixed before choosing the target. The proof gives no waiting-time bound.

The logarithms enter through the choice of probes. The Euler law itself has no prime parameters. Other rationally independent choices can serve the same purpose if the rates together with 1 are rationally independent. With rates $i/(m+1)$ for $1\le i\le m$, the pattern repeats after $m+1$ turns.

## Which object has infinite dimension?

Fix one such block of locations for every $m$. At one time $s$ collect all blocks into a countable array $X(s)$. Use Mathlib's countable product metric, a sum of block sup distances truncated at $2^{-\mathrm{encode}(m)}$. This is the topology of convergence on every finite collection of blocks. Define

$$
K_a=\overline{\{X(2\pi k):k\in\mathbb Z,\ 2\pi k\ge a\}}.
$$

The theorem *infinite_snapshots* gives one fixed choice of locations for which **every $K_a$ is compact and $\dim_H K_a=\infty$**. Every block projection is locally Lipschitz. Its image is compact and contains a dense subset of the $m$-cube, so it contains that entire cube. Hausdorff dimension cannot increase under the projection. The lower bound holds for every $m$. The blocks may be dependent.

| Object | What the proof says |
|---|---|
| Spacetime domain $(t,x,y,z)$ | Four input coordinates are assumed. This particular flow is independent of $z$. |
| Actual finite delay curve | Hausdorff dimension at most one before closure (*unclosed_curve*). |
| Closure of one selected $m$-delay curve | Hausdorff dimension $m$ (*closure_dimension*). |
| Simultaneous spatial samples at whole turns | Countably many snapshots. Their closure in the specified metric has infinite Hausdorff dimension. |
| Candidate state with locally Lipschitz finite readouts of closed range | Exact coverage of all late windows requires infinite Hausdorff dimension (*single_run_dimension*). |
| Unbounded absolute time | One scalar and the explicit formula suffice. This decoder escapes the closed-range assumption. |

A limit in $K_a$ need not extend to a smooth field. No dimension claim is made here about the closure in kinetic energy norm, a Navier–Stokes attractor, or the number of coordinates needed to write the solution formula.

## Resolution and the cost of recording

For each $m$, a finite codebook that covers all late windows with uniform error $\varepsilon<1$ in every coordinate needs at least $2^m$ entries (*bits_required*). Near each corner of the cube the signs must all be correct. This is a worst-case bound of $m$ bits for those windows. It gives no entropy rate per second.

Even in this globally smooth flow, after any time there are two samples closer than any specified timing tolerance whose values differ by almost two (*late_gap*). On a compact state space a jointly continuous readout on the closed delay interval would have a common modulus of continuity. Hence such a readout cannot work in **any** dimension (*no_joint_decoder*). The compact closure above supports fixed coordinate observations. Joint continuity as the sensor location or delay varies is a stronger demand.

A separate experiment varies the initial transverse profile while keeping $u_3(0,x,y,z)=\sin y$. Polynomial interpolation inside a bounded sine profile gives exact control of any finite list of readings at distinct delays in the window (*prescribe*). This family has no common bound on initial derivatives. The single-flow argument above uses just the zero polynomial.

## Numerical check

Rust enumerates 100,000 turns starting at zero. The margin column counts sign patterns seen at least once with every absolute reading at least 0.5. The control uses the same flow with rationally locked rates.

| Delays | Possible signs | Prime signs | With margin | First turn with all signs seen | Rational signs |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 4 | 4 | 6 | 3 |
| 4 | 16 | 16 | 16 | 33 | 5 |
| 6 | 64 | 64 | 64 | 183 | 7 |
| 8 | 256 | 256 | 256 | 1,249 | 9 |
| 10 | 1,024 | 1,024 | 861 | 9,050 | 11 |

A common delay shift of $10^{-6}$ in model time changes the eight readings by an RMS of 0.00186 over turns 0–999 and 1.01244 over turns 1,000,000–1,000,999. With zero shift the two evaluation methods agree to within $10^{-8}$ RMS in these runs. The rational control and the timing shift test different things. One changes the phase relations, the other tests sensitivity to a fixed measurement error.

## What this establishes for turbulence

The calculation gives a concrete route from a spatial state to a temporal record. It also supplies a control for claims about turbulence. A shear with one-way advection already passes the dimension test. The test alone cannot diagnose a turbulent cascade. Arbitrarily late observation and increasingly fine resolution are essential to the result.

A more discriminating test would keep bandwidth, viscosity, timing error and the observation horizon explicit. Compare the number of distinguishable windows against a shear control matched for gradient growth, and independently measure signed energy transfer between shells. The relevant question is whether transfer sustains new distinguishable patterns beyond the control at the same resolution. Neither the four spacetime coordinates nor a physical infinite-dimensional substrate is derived here.

## Reproduce

Run from the repository root with the pinned Lean dependencies available.

```sh
(cd lean/mathlib && lake build Unification.EulerProbeDimension)
cargo test --locked --release --manifest-path rust/Cargo.toml --example euler_probe
cargo run --locked --release --manifest-path rust/Cargo.toml --example euler_probe
cargo run --locked --release --manifest-path rust/Cargo.toml --example euler_probe -- --svg > docs/euler-probe.svg
```
