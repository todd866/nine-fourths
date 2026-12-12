# When a fluid record stops predicting its own evolution

Two states can give identical readings and require different predictions. To test whether an observation $P$ of a system $\dot X=F(X)$ has its own instantaneous evolution law, compare two states with $P(X_1)=P(X_2)$. If the projected derivatives $DP(X_i)F(X_i)$ differ, no single-valued rule $\dot Y=G(Y)$ can work for both. This is a failure of closure for the chosen record. Either full trajectory can still be smooth.

Here are three tests. The first concerns the geometry of a projection. The second identifies a missing physical quantity. The third uses a family of incompressible viscous Navier–Stokes flows.

[Free transport in Lean](../lean/mathlib/Unification/KineticFold.lean) · [Viscous shear in Lean](../lean/mathlib/Unification/ShearClosure.lean) · [Rust experiment](../rust/examples/shear_closure.rs)

## 1. A velocity graph breaks while all the particles move smoothly

Label particles on the line by $a$ and let them pass freely through one another.

$$
X_t(a)=a-t\sin a,\qquad V(a)=-\sin a.
$$

The phase state $(X,V)$ recovers the label by $a=X-tV$. Even its derivative with respect to $a$ satisfies $X'_t-tV'=1$. Thus two labels never coincide in phase space and the phase curve always has a nonzero tangent. Every velocity is bounded by one.

A single velocity graph must satisfy $u_t(X_t(a))=V(a)$ for **all** labels. The symbol $u_t$ here denotes a snapshot.

| Time | What the velocity graph can represent |
|---|---|
| $0\le t<1$ | The position map is bijective. Every consistent graph has slope $-1/(1-t)$ at the origin. |
| $t=1$ | Positions still distinguish the labels. A graph exists, but none is differentiable at the origin. |
| $t>1$ | At least two particles have the same position and different velocities. No such graph exists. |

For example, at $t=\pi/2$ the labels $0$ and $\pi/2$ both arrive at zero, with speeds $0$ and $-1$. Lean checks the three regimes in *pre_bijective*, *pre_slope*, *slope_unbounded*, *critical*, *graph_iff* and *crossing*.

Before crossing these are the characteristics of inviscid Burgers. Free passage afterwards and an entropy shock are different physical rules. Reinstating velocity keeps the free trajectories regular. It gives no bound on the projected particle density at the caustic. Incompressible Navier–Stokes has a different flow map and a different equation.

## 2. Which quantity did the record lose?

Take two equally weighted streams with velocities $\pm r$ and initial total density $f(x)=2+\cos x$. Write $f_\pm=f(x\mp rt)$. The exact density, momentum and momentum flux are

$$
\rho=(f_++f_-)/2,\qquad J=r(f_+-f_-)/2,\qquad S=r^2\rho .
$$

At time zero **the entire density and momentum fields coincide** for every $r$. At $x=\pi/2$, however, $\partial_t J(0,\pi/2)=r^2$. Choosing speeds one and two gives rates one and four. A predictor may inspect both fields everywhere and still cannot tell which rate applies.

The missing quantity is the second velocity moment. Lean checks $\partial_t J=-\partial_x S$ at every time (*momentum_balance*, *no_density_momentum_law*). Including the flux suffices for this derivative. The [colliding gas extension](KINETIC_EXCHANGE.md) tests all finite orders of the moment hierarchy and asks how much information one shear signal can carry.

## 3. Hidden waves in viscous Navier–Stokes

On a periodic box of side $2\pi$, use velocity $(U(y,t),0,W(x,y,t))$, independent of $z$, at constant pressure. The divergence vanishes. Substitution into the unforced incompressible equations gives

$$
U_t=\nu U_{yy},\qquad W_t+U W_x=\nu(W_{xx}+W_{yy}).
$$

This is the shear reduction studied by [Bardos, Titi and Wiedemann, pp. 3–4](https://arxiv.org/pdf/1208.2352). It has three velocity components and only two active spatial variables. The first component is independent of the third. The one-way coupling makes this a useful control case for studying information loss without singular evolution.

Take an integer $N\ge1$, viscosity $\nu>0$ and

$$
a(t)=e^{-\nu N^2 t},\qquad U=2a(t)\cos(N y),\qquad
\psi_j(x,y)=\cos(x+j(Ny+\pi/2)),\quad j\in\mathbb Z.
$$

Prepare two flows with $W(0)=\pm\psi_m$ for some positive integer $m$. Their kinetic energy density is identical pointwise initially. A detector sees only the coefficient $b_0$ of $\cos x$ in $W$. The two initial readings are zero. Both also have the same initial low-frequency velocity field under any spectral cutoff strictly below $N$, since the initial waves have transverse frequencies $N$ and $mN$.

### Why information moves into the detector

The equation preserves the first horizontal harmonic. For functions in that harmonic, sampling at $x=0$ and $x=\pi/2$ gives both coefficients of $\cos x$ and $\sin x$. Define the pairing

$$
\langle W,f\rangle_*=\frac1{2\pi}\int_0^{2\pi}
[W(0,y)f(0,y)+W(\pi/2,y)f(\pi/2,y)]\,dy.
$$

On this subspace it equals twice the spatially averaged product. Our waves are orthonormal for this pairing. Set $b_j(t)=\langle W(t),\psi_j\rangle_*$. Moving derivatives onto the periodic test function gives

$$
(\nu\Delta+U\partial_x)\psi_j
=-\nu(1+j^2N^2)\psi_j+a(t)(\psi_{j+1}-\psi_{j-1}).
$$

Consequently

$$
b'_j=-\nu(1+j^2N^2)b_j+a(t)(b_{j+1}-b_{j-1}).
$$

The first missing term in the detector equation is exactly $a(t)(b_1-b_{-1})$. For $m=1$ the two initial projected rates are $+1$ and $-1$, independently of $\nu$ and $N$. The direct comparison in *hidden_stress* and *no_instantaneous_law* uses the tested vector field at these initial states and requires no trajectory assumption.

### An arbitrarily long delay in derivative order

At any depth $m$, for initial sign $s\in\{-1,1\}$, the detector satisfies

$$
b_0^{(k)}(0^+)=0\quad(0\le k<m),\qquad b_0^{(m)}(0^+)=s.
$$

To handle the time-dependent shear, lift the state to $a^p b_j$ for $p\ge0$. One derivative increases the wave index by at most one. Only the path that increases the index at every step reaches $m$ in $m$ derivatives. Damping terms cannot contribute on that path. The coefficient is one since $a(0)=1$.

Thus no fixed finite list of derivatives at the initial instant determines the detector's future across this family. The two readings differ somewhere inside **every** positive time window starting at zero. There is no interval of exact agreement implied by the matching derivatives. This is a statement about a single detector, not all possible history-dependent or nonlinear predictors.

### Viscosity limits the size of the effect

If $b_0(0)=0$ and $|b_1-b_{-1}|\le B$, comparison with the integrated source gives

$$
|b_0(t)|\le \frac{B}{\nu N^2}(1-e^{-\nu N^2 t}).
$$

For unit initial waves, the ordinary passive scalar energy identity bounds each coefficient by one, so $B=2$ suffices. For a finite symmetric cut this also follows from the skew off-diagonal entries. The difference between the two probes is at most $4/(\nu N^2)$. The slope gap stays two for $m=1$ while the entire value gap tends uniformly to zero as $N$ increases at fixed viscosity. This reconciles exact loss of closure with accurate coarse predictions.

### Proof boundaries

- *heat*, *wave_derivs*, *transport*, *adjoint* and *orthogonal* check the spatial identities. *test_coeff* and *weak_to_modes* derive the coefficient evolution from *Tested*, the weak equation on this set of test waves.
- *first_signal* and *separate* assume that tested evolution and the stated initial field. *damped_response* additionally takes the bound on the two neighbours as a hypothesis. Smooth existence, the reduction of the full PDE to this shear, integration by parts to obtain *Tested* and the energy argument giving $B=2$ are mathematical inputs outside this Lean file.
- The particle systems and the viscous shear describe different dynamics. No microscopic derivation of Navier–Stokes is assumed or proved.

## What the numerical experiment sees

Rust integrates the coefficient equation on $-J\le j\le J$ with zero exterior values and fourth-order Runge–Kutta. It also computes the initial derivatives by applying the lifted operator directly, without finite differencing. These are numerical diagnostics of the cut. They do not certify the infinite trajectory.

For $\nu=0.01$, $J=12$ and $m=1$ the initial slope difference is two in every row. The last column bounds the two-probe difference using $B=2$ for each solution.

| $N$ | Largest sampled gap over $[0,1]$ | Upper bound $4/(\nu N^2)$ |
|---:|---:|---:|
| 4 | 1.09337 | 25 |
| 8 | 0.87792 | 6.25 |
| 16 | 0.36841 | 1.5625 |
| 32 | 0.09698 | 0.390625 |
| 64 | 0.02438 | 0.09765625 |

At $N=8$ and time $0.25$, increasing the initial wave index $m$ from one to six reduces the observed gap from about $0.416$ to $7.0\times10^{-8}$. In each case the first different derivative has gap two, at order $m$. The tests vary the step and cutoff separately and check energy dissipation, signs, and the short-time coefficient.

## What would count as progress on regularity?

A hidden wave can cause prediction failure in a smooth solution. That fact alone gives no reason to expect a singularity. The [official Navier–Stokes question](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf) concerns smoothness in the time variable of the specified equations. The missing estimate for general flows must control growth at every scale.

[FourierBudget.lean](../lean/mathlib/Unification/FourierBudget.lean) isolates a conditional test for the unforced periodic problem. Use normalized volume and write

$$
Z(t)=\|\nabla u(t)\|_2^2,\quad E\ge\|u(0)\|_2^2,\quad
M(t)=\# S(t),\qquad C(t)=\int_0^t M(s)\,ds.
$$

Take $E>0$. Let $S(t)$ be any finite selection of Fourier modes at time $t$, with locally integrable count. Their sum must approximate the velocity to absolute accuracy $\varepsilon$ **at a point of maximum speed**. Uniform accuracy everywhere suffices. The selected terms are the actual Fourier coefficients times their phases. A fit with unconstrained amplitudes would not work here.

1. Energy dissipation and Parseval give $\sum_{k\in S(t)}|\widehat u_k(t)|^2\le E$. At a spatial maximum Cauchy–Schwarz gives $\|u(t)\|_\infty^2\le 2\varepsilon^2+2E M(t)$.
2. For a smooth incompressible solution, pair the equation with $-\Delta u$. The pressure term drops out. The transport term is bounded by $\|u\|_\infty\sqrt{Z}\|\Delta u\|_2$. Absorbing half the diffusion by Young's inequality gives $\nu Z'\le\|u\|_\infty^2 Z$.
3. Divide by $1+Z$ and integrate. The result is

$$
\nu\log\frac{1+Z(t)}{1+Z(0)}
\le 2\varepsilon^2t+2E C(t).
$$

The hypotheses in *Estimate* include the differential inequality, continuity of $Z$ and its rate, and a squared norm budget for the vectors used at the peak. Lean checks the reconstruction bound, the integration step, and that $Z(t)\to\infty$ at finite $T$ forces $C(t)\to\infty$ (*peak_bound*, *budget*, *divergent_cost*). Neither the selected set nor a power law for the smallest eddy is fixed in advance.

For the PDE application, the energy and enstrophy inequalities and [the periodic continuation result, Tao, Corollary 5.2](https://arxiv.org/pdf/1108.1165) are external inputs. A finite maximal smooth time would force the $H^1$ norm to diverge. The bounded kinetic energy then forces $Z$ to diverge. Conversely, a smooth extension to a compact time interval has uniformly decaying Fourier tails, so one finite cutoff suffices for any **positive** tolerance there. This converse follows, for example, by Cauchy–Schwarz with a uniform spatial $H^2$ bound and the summable weights $(1+|k|^2)^{-2}$ in three dimensions. It is an existence statement about a good choice of modes, since a wasteful choice can always add modes.

The open task is to derive a finite upper bound on $C$ for an accurate reconstruction from the dynamics and initial data, without assuming smoothness through the endpoint. This reformulates the difficulty. It does not solve it. The [registration-clock model](METATIME_BLOWUP.md) applies if the count is charged per unit physical time. Tracking a coefficient, predicting it from previous values and writing a measurement are different operations. A cost in physical writes needs its own law.

## Reproduce

```sh
(cd lean/mathlib && lake build Unification.KineticFold Unification.ShearClosure Unification.FourierBudget)
cargo run --release --locked --manifest-path rust/Cargo.toml --example shear_closure
cargo test --release --locked --manifest-path rust/Cargo.toml --example shear_closure
```
