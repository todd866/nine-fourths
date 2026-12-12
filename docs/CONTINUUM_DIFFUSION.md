# A shear wave that needs infinitely many modes and still looks viscous

A single measurement can require an infinite-dimensional linear evolution for exact prediction and admit a simple heat equation at finite accuracy. **Both claims hold for the same signal, from the same initial state.** The error depends on which wavelengths the measurement preserves.

[ContinuumDiffusion.lean](../lean/mathlib/Unification/ContinuumDiffusion.lean) · [SpectralDefect.lean](../lean/mathlib/Unification/SpectralDefect.lean) · [Rust experiment](../rust/examples/continuum_diffusion.rs) · [Model and linear dimension](KINETIC_EXCHANGE.md#one-fixed-system-and-one-time-trace)

## One velocity circle, one preparation

Let $\theta$ label the direction of motion, with uniform probability measure on a circle. For one spatial Fourier wave with positive wavenumber $k$, let $h$ be its amplitude as a function of direction. Start with $h(0,\theta)=1$. The detector averages over all directions.

$$
\partial_t h=-id\cos\theta\,h + r(\langle h\rangle-h),
\qquad u_j(t)=\langle\cos(j\theta)h(t,\theta)\rangle .
$$

The signal is $u_0$. The positive rates $d=k/\varepsilon$ and $r=1/\varepsilon^2$ give the dimensionless ratio $q=d/r=\varepsilon k$. The heat approximation is $y(t)=e^{-k^2t/2}$ with viscosity $1/2$. The same calculation applies for independent $d,r>0$ with rate $\mu=d^2/(2r)$.

The theorem *single_record* combines the approximation bounds and the earlier impossibility of matching every derivative of $u_0$ at zero by $c(A^m b)$ in finite dimension. This concerns constant-coefficient autonomous linear dynamics with a linear measurement. The model assumes a continuum of velocity directions.

For $0<q\le1$,

$$
\frac{3}{40}q^2
\ \le\ |u_0(1/(2r))-y(1/(2r))|
\ \le\ \sup_{t\ge0}|u_0(t)-y(t)|
\ \le\ 3q^2.
$$

The power of $q$ is sharp. The constants need not be optimal. The upper bound $|u_0-y|\le\min(2,3q^2)$ holds at every positive $q$.

## Why the estimates work

1. **No amplification.** The exact integrating factor along each velocity has magnitude $e^{rt}$. Up to a time at which the largest amplitude $M$ on a finite time interval occurs, the mean is bounded by $M$. At that instant the pointwise amplitude is at most $e^{-rt}\|h(0)\|_\infty+(1-e^{-rt})M$. Taking the maximum gives $M\le\|h(0)\|_\infty$. This proof of *contraction* applies to arbitrary continuous initial amplitudes.
2. **Hidden harmonics.** The measured mode satisfies $u_0'=-id u_1$. For $j\ge1$ the hierarchy is $u_j'=-id(u_{j-1}+u_{j+1})/2-r u_j$. Every higher mode starts at zero. Repeated damped estimates yield $|u_j(t)|\le\min(1,q^j)$ for all forward times (*geometric*).
3. **Heat approximation.** Set $Q=u_0-iq u_1$. Differentiating cancels the fast term exactly, giving $Q'=-\mu(u_0+u_2)$. Hence $|Q-u_0|\le q^2$ and $|Q'+\mu Q|\le2\mu q^2$. Integrating with $Q(0)=1$ gives the upper bound (*cancellation*, *heat_bound*).
4. **Initial discrepancy.** Since $|u_1(t)|\le dt$, the gas moves by at most $d^2t^2/2$ from its initial value. At $t=1/(2r)$ this is $q^2/8$, while heat has already decayed by $1-e^{-q^2/4}\ge q^2/5$ for $q\le1$. Subtracting gives the lower bound (*quadratic_start*, *heat_drop*, *heat_lower*).

The initial derivatives are informative. The gas starts with zero slope and $u_0''(0)=-d^2/2$ (*curvature*). At fixed $k$ the curvature diverges as $\varepsilon$ vanishes even as the values converge uniformly on the whole forward time axis. Each evolution at fixed parameters has a bounded generator and is smooth.

## What a detector at changing resolution sees

Take integer $k$ increasing without bound. Write $g_k(t)=|u_0(t)-y(t)|$ and use an initial amplitude $1/k$. Its velocity error is $g_k/k$. Its spatial gradient error in amplitude is $g_k$.

| Choice of scale | Consequence |
|---|---|
| $\varepsilon=1/k$ | Velocity error is at most $2/k$ at all times. Gradient error is at least $3/40$ at $t=1/(2k^2)$. |
| $\varepsilon=1/k^2$ | Gradient error is at most $3/k^2$ at all times. |

Both sequences start with unit gradient amplitude in the moving mode. Changing resolution relative to wavelength decides whether the gradient can be recovered (*small_velocity_large_gradient*, *resolved_mode*). The initial data change with $k$. There is no production of new spatial frequencies by the dynamics in this example.

## A whole spectrum and the energy beyond a cutoff

For nonnegative summable weights $w_k$ set

$$
\mathcal E_\varepsilon(w,t)=\sum_{k\ge1}w_k g_k(t)^2.
$$

Here the gap is computed separately at each $k$ with the same $\varepsilon$. Lean indexes the positive frequencies by $j=k-1$. The zero spatial frequency has no error. Weights $|a_k|^2$ give a squared velocity error in Fourier amplitudes, and $k^2|a_k|^2$ give the corresponding squared gradient error. This spectral reading assumes the independent harmonics of the model. The formal result is about the weighted series.

**Fixed data.** For every fixed summable $w$, $\mathcal E_\varepsilon$ tends uniformly to zero in forward time. The summable majorant is $4w_k$ (*fixed_spectrum*). With one more squared derivative available, *gradient_budget* gives an explicit estimate,

$$
\mathcal E_\varepsilon(w,t)\le 6\varepsilon^2\sum_{k\ge1} k^2 w_k .
$$

**Changing data.** Suppose $W_{n,k}\to w_k$ for each fixed $k$ and $\sum_k W_{n,k}\to\sum_k w_k+D$, with all weights nonnegative and each spectrum summable. The number $D$ is the excess in the limiting total. For $T_K(w)=\sum_{k>K}w_k$,

$$
\lim_{K\to\infty}\lim_{n\to\infty} T_K(W_n)=D,
\qquad
\lim_{n\to\infty}\lim_{K\to\infty} T_K(W_n)=0.
$$

*SpectralDefect* proves the following consequences.

- *limit_order* and *escapes* show that $D\ge0$ and that any amount strictly below $D$ eventually lies beyond every **fixed** cutoff.
- *higher_diverges* shows that if $D>0$ and $p_k\ge0$ tends to infinity, then $\sum_k p_k W_{n,k}\to\infty$ provided each sum is finite. This part is independent of the shear dynamics. Stronger norms can also diverge when $D=0$. For example, place weight $1/n$ at frequency $n$ and choose $p_k=k^2$.
- *shear_budget* proves that for every positive sequence $\varepsilon_n\to0$ and every $\delta>0$, eventually $\mathcal E_{\varepsilon_n}(W_n,t)<4D+\delta$ for **all** $t\ge0$. The proof separates finitely many resolved modes from the remaining weight. The two moving-mode examples above show why $D>0$ alone cannot force a prediction error.

## Implications for a regularity argument

For Fourier shell energies with a positive lower frequency growing from shell to shell, positive excess energy forces a divergent gradient-weighted sum along the approximations. This is a test on a sequence, with no assertion about blow-up at a time in a single solution. A uniform bound on the gradient-weighted sum excludes such an energy excess. The converse fails.

The shear sector has no nonlinear transfer between spatial frequencies. General three-dimensional Navier–Stokes requires a mechanism that bounds the transfer into fine scales from fixed data at fixed viscosity. The [conditional enstrophy estimate](SHEAR_CLOSURE.md#what-would-count-as-progress-on-regularity) leaves this control open. The spectral results identify what a model can hide from fixed observations and which higher norms would have to pay for it.

## Numerical cross-check

The [Rust example](../rust/examples/continuum_diffusion.rs) evolves 16 angular harmonics with classical fourth-order Runge–Kutta in collision time $\tau=rt$. It samples to $\tau=8/q^2$. The tests double the angular cutoff and halve the step separately. An independent calculation applies the angular generator on 64 uniformly spaced directions to compute 32 Taylor terms at $\tau=1/2$. Each term has degree at most 32, so quadrature introduces no aliasing in this average in exact arithmetic. The code uses floating point. The inequalities above come from Lean.

| $q$ | Gap at $\tau=1/2$ | Sampled peak | Peak divided by $q^2$ |
|---:|---:|---:|---:|
| 1 | 0.168707 | 0.220292 | 0.22029 |
| 1/2 | 0.047319 | 0.085881 | 0.34352 |
| 1/4 | 0.012178 | 0.026935 | 0.43096 |
| 1/8 | 0.003067 | 0.007413 | 0.47444 |
| 1/16 | 0.000768 | 0.001920 | 0.49152 |
| 1/32 | 0.000192 | 0.000486 | 0.49736 |
| 1/64 | 0.000048 | 0.000122 | 0.49921 |

The sampled ratio approaches $1/2$ over this range. An optimal asymptotic prefactor remains open in these proofs.

### Reproduce

```sh
(cd lean/mathlib && lake build Unification.ContinuumDiffusion Unification.SpectralDefect)
cargo run --release --locked --manifest-path rust/Cargo.toml --example continuum_diffusion
cargo test --release --locked --manifest-path rust/Cargo.toml --example continuum_diffusion
```
