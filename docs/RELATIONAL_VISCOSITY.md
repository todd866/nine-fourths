# The viscous rate from relational registration

[OSCILLATOR_NAVIER_STOKES.md](OSCILLATOR_NAVIER_STOKES.md) obtains Galerkin Navier–Stokes as the
Markov limit of a conservative oscillator whole. There the bath of wavevector $k$ was given the
coupling density $\gamma_k=\nu|k|^2$. This note derives that density. The Lean module is
[`RelationalViscosity`](../lean/mathlib/Unification/OscillatorNavierStokes/RelationalViscosity.lean),
imported from `Unification.OscillatorNavierStokes`. The capstone is `relational_viscosity`.

Every result below is proved in Lean with no `sorry`. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. Every gap is a named hypothesis structure.

## The premise

The advection term is infinite-dimensional, reversible and upstream of what is measured. Viscosity
is what does the measuring: it registers the flow. The input to this note is one sentence:

> **A measurement registers only relative motion, locally and isotropically.**

"Relative motion only" is Galilean relativity: uniform motion is not observable. "Locally" means
a registration channel reads the velocity at finitely many points near each other. "Isotropically"
means the set of channels looks the same in every lattice direction. These three words are the
whole input. What comes out is the form $\nu|k|^2$, its first correction, and the scaling limit
in which the correction vanishes. **The value of $\nu$ is a material constant and is not derived.**
It is fixed by the channel weights $c(r)$, which are data.

## 1. What a channel reads

A channel reads a finite linear stencil $\sum_r w(r)\,u(x+r)$ of the velocity field. On the plane
wave $e^{i\kappa\cdot x}$ it multiplies by its symbol $m(\kappa)=\sum_r w(r)e^{i\kappa\cdot r}$
(`stencil_plane_wave`). On a uniform velocity $U$ it reads $m(0)\,U$ (`stencil_uniform`). The
channel's registration rate is $|m(\kappa)|^2$, the coupling strength of mode $\kappa$ to the
channel.

| Statement | Theorem |
| --- | --- |
| a channel is blind to uniform motion iff $m(0)=0$ | `uniformBlind_iff` |
| a blind channel reads only differences: $m(\kappa)=\sum_r w(r)(e^{i\kappa\cdot r}-1)$ | `stencilSymbol_eq_differences`, `diff_plane_wave` |
| a blind channel does not register uniform motion: $|m(0)|^2=0$ | `blind_rate_zero` |
| a blind channel registers at most quadratically: $|m(\kappa)|^2\le(\sum_r|w(r)||r|)^2|\kappa|^2$ | `blind_rate_le` |
| a channel coupled to the velocity itself (drag, $w=\sqrt c\,\delta_0$) has rate $c$ at every $\kappa$, including $\kappa=0$ | `drag_rate` |
| so drag with $c>0$ is not blind | `drag_not_blind` |

So the premise forces difference couplings, and difference couplings force the rate to vanish at
$k=0$ and to start no earlier than second order. Drag is the coupling the premise rules out: it
damps uniform motion.

## 2. Difference channels and the registration rate

Take a finite set $R$ of displacements with weights $c(r)\ge 0$. The channel of displacement $r$
has amplitude $\sqrt{c(r)/2}\,(e^{i\kappa\cdot r}-1)$ (`channelAmp`), so strength
$c(r)(1-\cos\kappa\cdot r)$ (`normSq_channelAmp`, from $|e^{i\theta}-1|^2=2(1-\cos\theta)$,
`normSq_diffAmp`). The factor $\tfrac12$ is a normalisation. In a symmetric set the channels $r$
and $-r$ read the same pair of points, so each pair is counted once. The registration rate is

$$\gamma(\kappa)=\sum_{r\in R}c(r)\,(1-\cos\kappa\cdot r)$$

(`regRate`; `regRate_eq_sum_normSq` says it is the summed strength of the channels). With this
normalisation $\gamma$ is the symbol of the generator of a random walk with jump rate $c(r)$ to
displacement $r$.

| Statement | Theorem |
| --- | --- |
| $\gamma(0)=0$ | `regRate_zero` |
| $0\le\gamma(\kappa)\le 2\sum_r c(r)$ | `regRate_nonneg`, `regRate_le_total` |
| $\gamma(\kappa)\le\tfrac12\sum_r c(r)(\kappa\cdot r)^2$ | `regRate_le_half_moment` |
| $\tfrac12\sum_r c(r)(\kappa\cdot r)^2-\gamma(\kappa)\le C|\kappa|^4$, $C=\sum_r c(r)|r|^4/24$ | `half_moment_sub_regRate_le` |

The last two come from $x^2/2-x^4/24\le 1-\cos x\le x^2/2$ for all real $x$
(`quartic_le_one_sub_cos`, `one_sub_cos_le`) and Cauchy–Schwarz $(\kappa\cdot r)^2\le|\kappa|^2|r|^2$.
No symmetry is needed yet. The bound $2\sum c$ is a lattice cutoff: no mode is registered faster.

## 3. Isotropy gives $\nu|k|^2$

`CubicStencil R c`: the set and its weights are invariant under coordinate reflections and
coordinate exchanges, which generate the cubic group, and the weights are nonnegative.
Reflections kill the off-diagonal second moments, and exchanges equalise the diagonal ones
(`CubicStencil.moment2_offdiag`, `CubicStencil.moment2_diag`). So

$$\sum_r c(r)(\kappa\cdot r)^2=\Big(\tfrac13\sum_r c(r)|r|^2\Big)|\kappa|^2\qquad(\texttt{cubic\_second\_moment}).$$

Set $\nu=\sum_r c(r)|r|^2/6$ (`viscosityOf`) and $C=\sum_r c(r)|r|^4/24$ (`quarticConst`).

| Statement | Theorem |
| --- | --- |
| $\nu|\kappa|^2-C|\kappa|^4\le\gamma(\kappa)\le\nu|\kappa|^2$ | `regRate_sandwich` |
| $|\gamma(\kappa)-\nu|\kappa|^2|\le C|\kappa|^4$ | `abs_regRate_sub_le` |

$\nu=\sum_r c(r)|r|^2/(2\cdot 3)$ is the diffusion coefficient of the random walk in three
dimensions. The fourth-order term is $\sum_r c(r)(\kappa\cdot r)^4/24$. A cubic stencil need not make
it isotropic: it depends on $\sum_i\kappa_i^4$ as well as on $|\kappa|^4$. Only its bound is used.

**The hypothesis is satisfiable.** The six nearest neighbours $\pm e_i$ with a constant weight
$c_0\ge0$ form a cubic stencil (`nnStencil_cubic`) with $\nu=c_0$ (`nnStencil_viscosity`). Their
rate is $\gamma(\kappa)=2c_0\sum_i(1-\cos\kappa_i)$, the symbol of the lattice Laplacian
(`nnStencil_regRate`).

## 4. The scaling limit

At lattice spacing $a$ the displacements are $a r$ and the weights $c(r)/a^2$:

$$\gamma_a(\kappa)=\sum_r\frac{c(r)}{a^2}\big(1-\cos\kappa\cdot(ar)\big)\qquad(\texttt{latticeRate},\ \texttt{latticeRate\_eq}).$$

$\nu$ is the same at every $a$, because $|ar|^2\cdot c(r)/a^2=|r|^2c(r)$.

| Statement | Theorem |
| --- | --- |
| $|\gamma_a(\kappa)-\nu|\kappa|^2|\le a^2C|\kappa|^4$ for $a\ne0$ | `abs_latticeRate_sub_le` |
| $\gamma_a(\kappa)\to\nu|\kappa|^2$ as $a\to0$, for every fixed $\kappa$ | `latticeRate_tendsto` |

So $\nu|k|^2$ is exact in the scaling limit. At finite spacing the first departure is of order
$a^2|k|^4$, and its sign is fixed: the lattice registers less than Navier–Stokes damps.

## 5. Into the whole

Every resolved mode $k$ of the Galerkin truncation gets one copy of a base bath, with frequencies
$\Omega_{0,j}$ and couplings $d_j$, per displacement $r$. The coupling of mode $k$ to oscillator
$(r,j)$ is the difference amplitude times the base coupling,
$\sqrt{c(r)/(2a^2)}\,(e^{ik\cdot(ar)}-1)\,d_j$ (`relCoupling`, `relWhole`). The base bath is the
same for every $k$. No density in $k$ is put in.

| Statement | Theorem |
| --- | --- |
| the exact memory kernel factors: $K_k(\tau)=\gamma_a(k)\sum_j|d_j|^2e^{-i\Omega_{0,j}\tau}$ | `relational_memoryKernel` |
| the Gaussian band of density $\gamma$ is $\gamma$ times the unit band | `continuumKernel_gaussianDensity`, `rateMemory_eq` |
| the exact memory converges, dense base baths then flat band, to $\gamma_a(k)\hat u_k(t)$ | `relational_whole_markov_limit` |
| `Viscosity.bandMemory` is the case $\gamma=\nu|k|^2$; the Markov limit holds for any $\gamma$ | `bandMemory_eq_rateMemory`, `rate_markov_limit` |
| the mode $k=0$ is undamped at every spacing | `relRate_zero_mode` |
| $\gamma_a(k)\le\nu|k|^2$ and $|\gamma_a(k)-\nu|k|^2|\le a^2C|k|^4$ on the torus modes | `relRate_le_viscousRate`, `abs_relRate_sub_le` |
| as $a\to0$: $N_k(\hat u,\hat u)-\gamma_a(k)\hat u_k\to N_k(\hat u,\hat u)-\nu|k|^2\hat u_k$ | `relational_navier_stokes` |
| first departure: the two fields differ by at most $a^2C|k|^4|\hat u_k|$ | `relational_departure` |
| the bath gains $2\sum_k\gamma_a(k)|\hat u_k|^2$ in the Markov limit | `rate_markov_bath_gain` |
| which is at most the viscous loss $2\nu\sum_k|k|^2|\hat u_k|^2$ and tends to it as $a\to0$ | `rateLoss_le_viscousLoss`, `relational_loss_tendsto` |
| all of the above together | `relational_viscosity` |

The hypothesis `UnitBandFamily` is about one scalar bath: its finite kernels converge uniformly on
$[0,t]$ to the kernel of the unit Gaussian band. `Viscosity.ViscousBathFamily` needed one such
family per wavevector, with the density $\nu|k|^2$ built in. Here the $k$-dependence is derived, and
the remaining hypothesis does not mention $k$.

The limits are iterated: the base baths become dense ($n\to\infty$), then the band becomes flat
($L\to\infty$), then the lattice becomes fine ($a\to0$).

## 6. $\nu=\ell^2/(6\tau)$

If every displacement has length $\ell$ and the total weight is $\sum_r c(r)=1/\tau$, then
$\nu=\ell^2/(6\tau)$ exactly (`shell_viscosity`). At spacing $a$ the shell has length $a\ell$ and
total weight $1/(a^2\tau)$, and the same $\nu$ (`lattice_shell_viscosity`). This is the
random-walk diffusion coefficient $\ell^2/(2d\,\tau)$ in $d=3$. $\tau$ is the mean time between
registrations, and $\ell$ is the registration length. The nearest-neighbour stencil is the case
$\ell=1$, $1/\tau=6c_0$.

## 7. The channel clock

Branch `premise-p` ([PREMISE_P.md](https://github.com/todd866/nine-fourths/blob/premise-p/docs/PREMISE_P.md),
`ChannelCount`, `RegistrationClock`; not merged here) defines a channel clock that weights each
registering mode by its leak rate $\nu|k|^2$ and sums over the active modes. That leak rate is the
registration rate of this note in the limit $a\to0$, and at spacing $a$ it is $\gamma_a(k)$. The
clock's tick rate $\sum_{\text{active }k}\nu|k|^2$ is the total registration rate of the active
modes. *Observation, not proved here:* at finite $a$, `regRate_sandwich` gives
$\gamma_a(k)\ge\nu|k|^2/2$ for $|k|^2\le\nu/(2a^2C)$, so the packing floor of `premise-p` survives,
up to a factor $2$, for modes below the lattice cutoff. Above it, $\gamma_a\le 2\sum_r c(r)/a^2$
caps every tick. A divergence of the channel clock therefore needs the lattice to refine with the
flow.

## 8. A viscosity floor

The question is whether $\tau\ge\hbar\beta$ (the thermal time $\hbar/k_BT$) and
$\ell\ge\lambda_{\rm th}$ (the thermal de Broglie length $\hbar\sqrt{2\pi/(mk_BT)}$) bound $\nu$
below.

**Not by themselves.** $\nu=\ell^2/(6\tau)$ decreases as $\tau$ grows, so a lower bound on $\tau$
bounds $\nu$ above, not below. For every $t_0>0$, every $\lambda$ and every $\varepsilon>0$ there are
$\ell\ge\lambda$, $\tau\ge t_0$ with $\ell^2/(6\tau)<\varepsilon$ (`no_floor_without_ballistic`).

**With ballistic registration.** Add the hypothesis `BallisticRegistration`: the registration
length is covered at a speed $v\ge0$ in the registration time, $\ell=v\tau$. Then
$\nu=v^2\tau/6=v\ell/6$ (`BallisticRegistration.viscosity_eq`), and

| Hypotheses | Floor | Theorem |
| --- | --- | --- |
| $v^2=k_BT/m$, $\tau\ge\hbar/(k_BT)$ | $\nu\ge\hbar/(6m)$ | `planckian_floor` |
| $v=\sqrt{k_BT/m}$, $\ell\ge\hbar\sqrt{2\pi/(mk_BT)}$ | $\nu\ge\sqrt{2\pi}\,\hbar/(6m)$ | `de_broglie_floor` |

Both floors are of order $\hbar/m$, the scale that appears in proposed quantum lower bounds on
kinematic viscosity. Each needs the ballistic hypothesis. Identifying $\hbar/k_BT$ with a registration tick,
and $\ell$ and $\tau$ with the step of a thermal particle, is an interpretation. The theorems are
the algebra in the table. Whether registration in a real fluid is ballistic at the thermal speed
is open here.

## What is assumed

* The premise: channels read finite linear stencils of the velocity field, and isotropy is the
  cubic invariance of `CubicStencil`. "Relative motion only" is not assumed as the difference form:
  `stencilSymbol_eq_differences` derives the difference form from blindness to uniform motion.
* `UnitBandFamily`: the base baths converge to the unit Gaussian band, as `DenseBathLimit`.
* `BallisticRegistration`, for the floor only.
* The weights $c(r)$, so the value of $\nu$.

## What is not shown

* The value of $\nu$ for any real fluid.
* Isotropy beyond the cubic group. The $k^4$ term is not isotropic in general.
* Convergence of solutions. As in `Viscosity`, the limits are of the vector field along a fixed
  continuous path, not of solutions of the whole. The three limits are iterated, not joint.
* That `premise-p`'s divergence survives at finite lattice spacing (section 7, an observation).
* A lower bound on $\nu$ from $\tau\ge\hbar\beta$ and $\ell\ge\lambda_{\rm th}$ alone. Section 8
  shows that none exists without a further relation between $\ell$ and $\tau$.
