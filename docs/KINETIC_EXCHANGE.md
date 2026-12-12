# What a time trace can reveal about a gas

Suppose a detector records just one shear wave. Can its history require infinitely many state variables? Can the same kind of measurement nevertheless be predicted accurately by a heat equation?

The distinction is between **exact reproduction** and **approximation at finite accuracy**. We study a gas in which collisions swap the transverse velocities of two particles, then a continuum model for the harmonic amplitudes. The detector sees the average transverse momentum, resolved into the sine and cosine coefficients of one spatial harmonic. The hidden variables describe how that momentum is distributed among longitudinal velocities.

[Finite gas](../lean/mathlib/Unification/KineticExchange.lean) · [Viscous limit](../lean/mathlib/Unification/ExchangeDiffusion.lean) · [Continuum gas](../lean/mathlib/Unification/ContinuumShear.lean) · [Numerical test](../rust/examples/kinetic_exchange.rs) · [Earlier work on closure](SHEAR_CLOSURE.md)

## A gas with a known microscopic rule

Choose $n\ge 1$, set $D=n+1$ and take the $2D$ velocities $(v_j,\sigma)$ with $v_j=j-n/2$ for $0\le j\le n$ and $\sigma=\pm1$. Each collision swaps the transverse signs. This preserves total vector momentum and kinetic energy. It also preserves each longitudinal stream's population, an extra constraint specific to the model.

Write $x$ for position on a circle of length $2\pi$, $d$ for the transport multiplier and $r\ge 0$ for the exchange rate. Let $\bar f^\sigma$ denote the average over $j$ at fixed $x,t$. The two factors in each term count possible pairs for gain and loss.

$$
\partial_t f_j^\sigma + d v_j \partial_x f_j^\sigma
= \frac{r}{2B}
\left(f_j^{-\sigma}\bar f^\sigma - f_j^\sigma\bar f^{-\sigma}\right).
$$

There is a family on which the quadratic terms cancel exactly. Put
$f_j^\sigma=B+\sigma\operatorname{Re}(e^{ix}h_j(t))$ and $\bar h=D^{-1}\sum_j h_j$.
Then the dynamics reduce to

$$
h'_j=-i d v_j h_j+r(\bar h-h_j),\qquad
\frac{d}{dt}\sum_j |h_j|^2=-2r\sum_j|h_j-\bar h|^2.
$$

The decaying quantity measures harmonic amplitudes. Physical kinetic energy is conserved in each encounter. Choose $B>\sqrt{\sum_j |h_j(0)|^2}$. Every population then stays strictly positive for all forward time. Lean checks the matrix exponential solution, collision equation and these bounds in *solves*, *exchange_invariants*, *kinetic_equation*, *dissipation* and *positive*.

Set $M_k=\sum_j v_j^k h_j$. The density is $2DB$, the transverse momentum is $2\operatorname{Re}(e^{ix}M_0)$ and the velocity is $\operatorname{Re}(e^{ix}M_0)/(DB)$.

## How long can the hidden difference stay out of the record?

Prepare the gas in two ways, with initial amplitudes $+w$ or $-w$ where $w_j=(-1)^{n-j}\binom{n}{j}$. For $n=4$ the weights are $(1,-4,6,-4,1)$. This is the finite difference that annihilates every polynomial of degree below $n$ and sends the monomial of degree $n$ to $n!$.

Consequently both preparations have identical moment fields
$R_{a,b}(x)=\sum_{j,\sigma}v_j^a\sigma^b f_j^\sigma(x)$
at every position for $a+b\le n$. Yet the omitted flux $R_{n,1}(0)$ differs by $4n!$. The hierarchy explains why this matters.

$$
M_k'=-idM_{k+1}+r\left(\bar h\sum_j v_j^k-M_k\right).
$$

For $d\ne0$ no function of the retained fields can give the correct initial derivative of $M_{n-1}$ for both preparations, even with access to the entire spatial domain. Each differentiation can carry information down one level. For the positive choice of sign,

$$
M_0^{(k)}(0)=0\quad (k<n),\qquad
M_0^{(n)}(0)=(-id)^n n!.
$$

The other sign reverses the response. The first difference is independent of the collision rate. Its phase determines which spatial quadrature sees it. The delay counts derivatives at the initial instant. It implies no waiting interval of exactly equal signals.

See *matching*, *next_flux*, *no_law*, *first_response* and *difference* in the finite gas. The number of velocities here grows with the requested order. A fixed finite gas can always be described by keeping all its populations.

## One fixed system and one time trace

A stronger test keeps the velocity model fixed. In *ContinuumShear*, the amplitude $h(t,\theta)$ is continuous on one circle with uniform probability measure. Use $\theta$ in radians here, equivalent to $2\pi$ times the unit-period label in Lean. The longitudinal velocity is $\cos\theta$. The operator acts on amplitudes by

$$
Gh=-id\cos\theta\,h+r(\langle h\rangle-h),
\qquad y_h(t)=\langle \exp(tG)h\rangle.
$$

This is the continuum version of the harmonic evolution law. It has a bounded generator on continuous functions. The continuum proof starts from this operator. The population construction above belongs to the finite gas. The [continuum shear estimate](CONTINUUM_DIFFUSION.md) proves a viscous limit directly for the angular model from a uniform preparation.

Write $w_j=\cos(j\theta)$ and $\alpha=-id/2$. Multiplying by $\cos\theta$ couples only neighbouring harmonics.

$$
Gw_0=2\alpha w_1,\qquad
Gw_j=\alpha(w_{j-1}+w_{j+1})-r w_j\quad(j\ge1).
$$

A hidden harmonic $w_n$ first reaches the mean at derivative $n$, with coefficient $\alpha^n$. This holds simultaneously for all $n$ in **one system**. For $d\ne0$ the derivative sequences for these preparations are linearly independent. A proposed finite linear relation fails at the first index with a nonzero coefficient (*first_response*, *independent*).

Now keep even the initial state fixed at $w_0=1$. Let $s_k=y_{w_0}^{(k)}(0)$. Advancing the sequence by one index corresponds to applying $G$ to the initial state. The recurrence therefore recovers the entire sequence for $w_1$ from a shift of $s$, then the sequence for $w_2$ from those for $w_0,w_1$, and so on.

**This particular scalar trace requires infinitely many linear state variables for exact prediction.** Any linear space of sequences containing $s$ and closed under a one-step shift must be infinite dimensional (*infinite_record*). In particular, no finite-dimensional complex vector space, fixed linear map $A$, vector $b$ and linear functional $c$ can satisfy

$$
s_k=c(A^k b)\qquad\text{for all } k\ge0.
$$

This is *no_finite_realization*. It rules out exact reproduction by an autonomous finite-dimensional linear system with constant coefficients and a linear readout. A match on a forward interval starting at zero would match those derivatives. The theorem uses a scalar complex amplitude, equivalent to the two spatial quadratures. Nonlinear encodings, time-dependent rules and finite-precision approximations fall outside this obstruction. The inference rests on the structure of the derivative sequence. A one-dimensional time parameter alone gives no such lower bound.

A useful control keeps time continuous and replaces the circle by two velocities $+1,-1$ with equal weights. Adding and subtracting their two equations gives $y''+r y'+d^2 y=0$. Two variables now suffice. In both models the clock is infinitely divisible. Only the circle permits an unending chain of coupled harmonics.

The angular operator also describes a spatial Fourier mode of a particle travelling in a plane whose heading resets uniformly at rate $r$. Between resets, streaming contributes the cosine term. Averaging over new headings contributes the relaxation term. [Kolesnik and Orsingher](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/planar-random-motion-with-an-infinite-number-of-directions-controlled-by-the-damped-wave-equation/A88145FC8F15626FC4BCA568C9BDA818) study this random flight. The probabilistic interpretation and two-velocity control are explanatory calculations outside the formal proof.

### What could a finite record test?

For $d=2$ and $r=1$, Rust computes the derivatives at zero by repeatedly applying the generator in the basis $(-i)^j w_j$. At order $k$, modes above $k$ cannot contribute. This yields exact integer arithmetic without a closure approximation. Form the $m$ by $m$ Hankel matrix $H_{ij}=s_{i+j}$ with indices starting at zero. A realization in dimension $q$ factors it through $q$ columns and has rank at most $q$.

The first ten leading determinants are $1,-2,-4,8,16,-32,-64,128,256,-512$. For example, derivatives of orders 0 through 18 already rule out dimension below ten for an exact linear realization. This is a finite arithmetic check of the mechanism. Inferring derivatives of such high order from noisy measurements is a separate problem.

## Why the viscous prediction can still work

Return to the finite gas and fix $n$ and the initial amplitudes. Take $d=1/\varepsilon$ and $r=1/\varepsilon^2$. The effective viscosity is $\mu=D^{-1}\sum_j v_j^2>0$. Define a corrected measurement

$$
Q=M_0-i\varepsilon M_1-\varepsilon^2 M_2.
$$

Differentiating gives **exactly** $Q'=-\mu M_0+i\varepsilon M_3$. The singular coefficients disappear because the velocities are centred and the correction retains two extra moments. No equilibrium assumption on the initial data enters this calculation.

Let $C_k=\sqrt{\sum_j|h_j(0)|^2}\sum_j|v_j|^k$ and $\Delta=\varepsilon C_1+\varepsilon^2 C_2$. Dissipation gives $|Q-M_0|\le\Delta$. Applying the integrating factor $e^{\mu t}$ to the corrected equation yields, for every $t\ge0$,

$$
\left|M_0(t)-e^{-\mu t}M_0(0)\right|
\le 2\Delta + \frac{\varepsilon C_3}{\mu}.
$$

In *ExchangeDiffusion*, *cancellation*, *viscous_limit_bound*, *uniform_shear_limit*, *field_limit* and *shear_heat* establish the estimate and uniform convergence in space and forward time of the momentum field to a heat solution. Dividing by the constant density gives the velocity version. The constants depend on the velocity set and initial state.

For the hidden preparation the limiting field is zero. At the same time, the initial derivative of order $n$ of its momentum coefficient has magnitude $n!/\varepsilon^n$. The theorem *initial_layer* puts both statements under the same quantifiers. Given any tolerance and any derivative threshold, every sufficiently small positive $\varepsilon$ meets both conditions at once.

## A reproducible numerical check

The Rust example integrates the finite gas with fourth-order Runge–Kutta. It resolves the collision time, checks grid refinement and independently applies the generator repeatedly to the initial preparation. The derivative column below uses the exact formula. Peaks are over sampled times in $[0,1]$, with the spatial maximum computed from the harmonic amplitude.

| $\varepsilon$ | $\lvert M_0^{(4)}(0)\rvert$ for $+w$ | Peak velocity gap between $+w$ and $-w$ | Peak heat error for a unit initial mean |
|---:|---:|---:|---:|
| 1/2 | 384 | 0.018606 | 0.221803 |
| 1/4 | 6,144 | 0.002391 | 0.086541 |
| 1/8 | 98,304 | 0.0002076 | 0.027085 |
| 1/16 | 1,572,864 | 0.00001471 | 0.007434 |
| 1/32 | 25,165,824 | 0.0000009591 | 0.001922 |

Here $n=4$, $B=1+\sqrt{70}$ and $\mu=2$. The velocity gap is $2|M_0|/(DB)$. The final column is a separate run with all $h_j(0)=1$, comparing the mean amplitude $M_0/D$ with $e^{-2t}$. At $\varepsilon=1/32$ the evolving mean at $t=1$ is $0.135441$ against $0.135335$ for heat. This checks a nonzero limit as well as a vanishing signal.

## What this says about Navier–Stokes

The limiting shear $u=(0,U(t,x),0)$ with constant pressure solves the unforced periodic incompressible equations when $U_t=\mu U_{xx}$. It is divergence free and its advective term is zero. The Lean result proves the scalar heat equation. The embedding above is the direct substitution into the vector equation.

The initial layer is a singular **parameter limit** in a family of smooth models. It supplies no finite-time singularity at fixed parameters. It also shows why information loss alone cannot establish blow-up. The large initial derivative here coexists with a uniformly accurate velocity prediction.

A regularity argument would need estimates that survive arbitrarily fine spatial scales and control nonlinear vortex stretching at fixed viscosity. This example uses one spatial harmonic, and the constants in the finite-gas estimate can grow with $n$. The [conditional enstrophy estimate](SHEAR_CLOSURE.md#what-would-count-as-progress-on-regularity) identifies a separate quantity that would need control for a general three-dimensional flow.

Other kinetic models have rigorous fluid limits. For context, [Bellouquid on nonlinear discrete velocity models](https://arxiv.org/abs/nlin/0306036) treats data near a global Maxwellian. [Golse and Saint-Raymond](https://www.sciencedirect.com/science/article/pii/S0021782409000154) treat a Boltzmann limit. The restricted collision rule and single harmonic used here let us compare exact observability, a small error in value and a large time derivative explicitly.

## Reproduce

From the repository root, with the pinned Mathlib dependencies installed, run

```sh
(cd lean/mathlib && lake build Unification.KineticExchange Unification.ExchangeDiffusion Unification.ContinuumShear)
cargo run --release --locked --manifest-path rust/Cargo.toml --example kinetic_exchange
cargo test --release --locked --manifest-path rust/Cargo.toml --example kinetic_exchange
```
