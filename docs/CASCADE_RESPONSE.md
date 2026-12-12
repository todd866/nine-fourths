# What one pulse reveals about a cascade

Two forced shell models have exactly the same steady energy at every scale, the same forward flux across every cut and the same constant reading at the largest scale. Give the largest shell a small kick, then listen at that same shell. One model has a geometric first-order response. The other requires arbitrarily many state coordinates to reproduce that response with a differentiable model at a fixed point.

**An extra shell can be invisible for two different reasons.** The response path may be broken at first order. Or the path may be intact and its first signal smaller than the measurement error. The calculation separates those cases.

[Lean proofs](../lean/mathlib/Unification/CascadeResponse.lean) · [Rust experiment](../rust/examples/cascade_response.rs) · [Related Euler probe work](https://github.com/todd866/nine-fourths/pull/93)

## One observation channel

Label shells $j=0,1,\ldots$ from large to small spatial scales. Let $b>1$ set the ratio of successive rates. In normalized coordinates, define

$$
E_j=\frac{x_j^2}{2b^j},\qquad
\Phi_j=x_jx_{j+1}\big((1-\beta)x_j+\beta x_{j+1}\big).
$$

The output term is $O_j=(1-\beta)x_jx_{j+1}+\beta x_{j+1}^2$. The input is $I_0=1$ and $I_{j+1}=(1-\beta)x_j^2+\beta x_jx_{j+1}$. The continuous vector field is

$$
\dot x_j=F_j(x)=b^j(I_j-O_j),\qquad
\frac{d}{dt}\sum_{j=0}^{n} E_j=x_0-\Phi_n.
$$

At $x_j=1$, the total energy is $1/[2(1-b^{-1})]$, every flux is one and every component is stationary. The cut balance holds for arbitrary instantaneous profiles. These are *budget*, *energy_rate*, *balanced* and *finite_energy* in Lean.

The $\beta=0$ case is a normalized inviscid dyadic cascade. Compare equation (1.2) of [Cheskidov and Friedlander](https://arxiv.org/abs/0810.3718). With their parameter $c$, take $b=2^{2c/3}$, $a_j=b^{-j/2}x_j$, forcing $f_0=b^{-1/2}$ and rescale time by $b^{-1/2}$. The mixed family and the signed control here are comparison models. We do not assume that all profiles carry positive flux or that the control describes a real fluid.

## The dimension test

At the stationary profile the componentwise linearization $A$ has nearest-neighbour coefficients

$$
A_{j+1,j}=b^{j+1}(2-\beta),\qquad A_{j,j+1}=-b^j(1+\beta).
$$

Consider a discrete experiment with a fixed nonzero step $\tau$. Start with $x(0)=\mathbf{1}+r e_0$, update by $x(k+1)=x(k)+\tau F(x(k))$, and measure the derivative of shell zero with respect to kick size at $r=0$.

$$
h_k=\left.\frac{d x_0(k)}{dr}\right|_{r=0}
    = e_0^\top (I+\tau A)^k e_0.
$$

The equality follows by differentiating the nonlinear updates (*pulse_derivative*, *response_eq*). Each finite lag uses only finitely many neighbours. The discrete map is an explicit Euler step. It does not inherit the continuous energy identity exactly. A fixed step need not be stable at unbounded shell depth.

For the first $2N-1$ slopes, form the $N\times N$ Hankel matrix $H_{ij}=h_{i+j}$, starting at zero. This is the [classical realization test](https://doi.org/10.1524/auto.1966.14.112.545) applied to this shell response. The Lean argument is elementary.

1. The impulse reaches shell $j$ for the first time at step $j$ with a coefficient equal to the product of the outward links. This gives a triangular family of distinguishable perturbations.
2. If the first $N$ observations of a perturbation all vanish, nonzero return links force its first $N$ coordinates to vanish. Combining the two directions proves that $H$ has trivial kernel.
3. A differentiable hidden model has a kick map, a time-independent update and a scalar readout. If its unperturbed hidden state is fixed by the update, the chain rule factors $H$ through its state space. Full rank therefore forces dimension at least $N$.

For $\beta\notin\{-1,2\}$, both links are present at every depth. **No fixed finite-dimensional differentiable model with those properties can match the entire sequence.** Lean proves *hankel_kernel*, *size_bound*, *model_derivative*, *nonlinear_bound* and *no_finite_model*. A time-dependent response table or an auxiliary clock moving under a constant output violates the fixed-point or time-independence assumptions. The bound concerns exact slopes measured across kicks. A single unperturbed trajectory provides no such test.

For continuous time, *infinite_response* gives the corresponding obstruction for the generator moments $e_0^\top A^k e_0$. In *time_derivatives* these are derivatives at time zero given a componentwise solution of the linearized equation through the pulse. For $b=2$ and $\beta=0$, the [continuous-time proof](CASCADE_TIME.md) now constructs the unique energy-bounded forward tangent response, proves zero Taylor radius at onset and gives a dimension test using ordinary readings at positive times. Differentiability of the full infinite nonlinear solution map remains open here.

## A control that hides a link

At $\beta=-1$, the forward coupling is nonzero but the return derivative vanishes. The entire response reduces to $h_k=(1-2\tau)^k$ (*control_response*). A scalar linear model suffices at first order.

Leaving shell one free and resetting it to one at the second update give different results at finite kick size. Write $d=\tau b r(3+2r)$ for its first deviation. The free reading minus the clamped reading is exactly

$$
\tau d\big[d-2(1-2\tau)r\big].
$$

This is *hidden_link*. With $b=2$ and $\tau=1/16$, Rust obtains a gap of $-3.24\times10^{-6}$ at kick 0.01 and $-3.22\times10^{-8}$ at kick 0.001. The first derivative loses information that a finite kick can recover.

## First return and precision

Keep shells $0,\ldots,n-1$ and clamp deeper perturbations to zero. Lags below $2n$ agree exactly with the infinite tangent chain. Reaching the first omitted shell and coming back takes at least $n$ steps each way. At lag $2n$ only the shortest round trip contributes. Multiplying the outgoing and returning coefficients gives the signed difference between full and truncated slopes

$$
\Delta_n=\big[-\tau^2(2-\beta)(1+\beta)\big]^n b^{n^2}.
$$

See *gap_zero*, *first_path*, *first_echo* and *cascade_echo*. With $\beta=0$ and $\tau=b^{-n}$, the magnitude is $(2/b^n)^n$. For $b=2$ this is $2^{-n(n-1)}$. A single noisy sequence through lag $2n$ can fit both predictions within absolute error $\varepsilon$ per slope **if and only if** $2\varepsilon\ge 2^{-n(n-1)}$ (*common_record_iff*). This is the exact threshold for these two predictions on this horizon. A different experiment may distinguish them more easily.

| Retained shells | First different lag | Absolute gap at $b=2$ | Coupled rank | Control rank |
|---:|---:|---:|---:|---:|
| 2 | 4 | $2^{-2}$ | 2 | 1 |
| 4 | 8 | $2^{-12}$ | 4 | 1 |
| 8 | 16 | $2^{-56}$ | 8 | 1 |
| 12 | 24 | $2^{-132}$ | 12 | 1 |
| 16 | 32 | $2^{-240}$ | 16 | 1 |

In this table each row uses its own step $2^{-n}$. The rank test uses lags through $2n-2$. The first difference compares the $n$-shell and $(n+1)$-shell chains, the latter being exact for the infinite response through $2n$. Rust propagates integer numerators scaled at lag $k$ by $2^{nk}$. This rescales the Hankel rows and columns by nonzero factors. Full rank modulo 1,000,000,007 certifies full rational rank. The control's rank-one upper bound follows analytically from its geometric response.

## The nine-fourths comparison

Let $K=2^n$. Impose the K41 transfer rate $(b^n)^3=K^2$ and the cutoff balance $\mathrm{Re}\, b^n=K^2$ from the [shell ledger](../lean/mathlib/Unification/K41FromLedger.lean). With $\beta=0$ and $\tau=b^{-n}$, Lean proves both identities in *cutoff_resolution*.

$$
(K^3)^4=\mathrm{Re}^9,\qquad
|\Delta_n|^2\,\mathrm{Re}^n=K^2.
$$

The first is the three-dimensional cell count. The second gives the precision required for this particular first return. At $n=12$ the K41 rate is $2^8$, the Reynolds number is $2^{16}$, the cell count is $2^{36}$ and the first gap is $2^{-84}$. The table uses a different rate ratio, $b=2$, so its gap at 12 is smaller. Viscosity enters the cutoff selection only.

The model assumes an infinite chain and proves that a restricted class of exact finite descriptions cannot replace its measured response. It gives a mechanism for hiding deep scales and a way to falsify finite descriptions. It does not derive the existence of infinitely many physical scales, the dimensionality of spacetime or an actual turbulent Navier–Stokes solution. In a measured flow the next test is whether the pulse obeys a repeatable two-way coupling law above the measured uncertainty in the slopes.

## Reproduce

```sh
(cd lean/mathlib && lake build Unification.CascadeResponse)
cargo test --locked --release --manifest-path rust/Cargo.toml --example cascade_response
cargo run --locked --release --manifest-path rust/Cargo.toml --example cascade_response
```
