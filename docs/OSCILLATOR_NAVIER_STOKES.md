# Navier–Stokes as the resolved shadow of a conservative oscillator whole

Viscous dissipation is taken here as energy leaving the resolved shadow into degrees of freedom
that the shadow does not resolve. The whole is conservative. This note derives Galerkin
Navier–Stokes on any finite Fourier truncation from a conservative whole: resolved Fourier modes
with their triad advection, each coupled linearly to a bath of oscillators. The bath is
eliminated exactly, and the viscous law appears in a Markov limit of the bath. The
[Lean entry point](../lean/mathlib/Unification/OscillatorNavierStokes.lean) is
`Unification.OscillatorNavierStokes`. The capstone is `oscillator_navier_stokes` in
[`Derivation`](../lean/mathlib/Unification/OscillatorNavierStokes/Derivation.lean).

Every result below is proved in Lean with no `sorry`. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`. Every gap is a named hypothesis structure. The gaps are
listed at the end.

## 1. The resolved sector

Fix a Galerkin truncation $T$: a finite set $K\subset\mathbb Z^3$ closed under $k\mapsto -k$.
A resolved coordinate is a pair $(k,a)$ of a wavevector $k\in K$ and a component
$a\in\{0,1,2\}$ (`Coord T`). The resolved nonlinearity is the Leray-projected triad advection
`Triads.navierQuad`,

$$N_k(\hat u,\hat u)=P_k\sum_{p+q=k} i\,(\hat u(p)\cdot q)\,\hat u(q).$$

On solenoidal real fields it does no work: $\operatorname{Re}\sum_k
\overline{\hat u_k}\cdot N_k(\hat u,\hat u)=0$ (`Triads.energy_conservation`; restated for the
whole as `galerkin_power_eq_triForm` and `galerkin_power_eq_zero`).

**The prime orbit sector.** The transverse prime orbit sector of
`HilbertSpine.OrbitSector` lies in the resolved sector. Its lifts, rotated by the logarithmic prime
flow, sample on $T$ to solenoidal real fields (`prime_lift_physical`), and the triad term vanishes on
them identically (`prime_sector_force_free`, from `OrbitSector.advection_zero`). On this sector the
resolved law of the whole is linear, with frequencies $\log n$ (`OrbitSector.ray_rate`).

## 2. The unresolved sector

Each resolved coordinate $(k,a)$ is coupled to its own oscillators $b_{(k,a),j}$, $j\in J$, with
frequencies $\Omega_{k,j}$ and couplings $c_{k,j}$ that depend on the wavevector only (an
isotropic bath). The whole is (`Whole`, `IsWholeSolution`, `galerkinWhole`)

$$\dot{\hat u}_{k} = -i\omega_k\hat u_k + N_k(\hat u,\hat u) - i\sum_j c_{k,j}\,b_{k,j},\qquad
\dot b_{k,j} = -i\Omega_{k,j}\, b_{k,j} - i\,\overline{c_{k,j}}\,\hat u_k .$$

The linear part is Hermitian. It extends the one-mode star bath of
[`BathLeak`](../lean/mathlib/Unification/BathLeak.lean) to every resolved mode, with the triad term
acting on the resolved modes. The general elimination in
[`Elimination`](../lean/mathlib/Unification/OscillatorNavierStokes/Elimination.lean) allows any
finite index set and any nonlinearity $F$.

## 3. Exact elimination

| Statement | Theorem |
| --- | --- |
| $b_{k,j}(t)=e^{-i\Omega t}b_{k,j}(0)-i\overline{c}\int_0^t e^{-i\Omega(t-s)}\hat u_k(s)\,ds$ | `bath_variation_of_constants` |
| $-i\sum_j c\,b(t)=\eta_k(t)-\int_0^tK_k(t-s)\hat u_k(s)\,ds$ | `exchange_eq_noise_sub_memory` |
| $\dot{\hat u}_k=-i\omega_k\hat u_k+F_k(\hat u)-\int_0^tK_k(t-s)\hat u_k(s)\,ds+\eta_k(t)$ | `generalized_langevin`, `galerkin_generalized_langevin` |
| empty initial bath gives $\eta=0$ | `noise_of_empty_bath`, `generalized_langevin_empty_bath` |

The memory kernel is $K_k(\tau)=\sum_j|c_{k,j}|^2e^{-i\Omega_{k,j}\tau}$ (`memoryKernel`). The noise
is $\eta_k(t)=-i\sum_jc_{k,j}e^{-i\Omega_{k,j}t}b_{k,j}(0)$ (`noise`). The equation holds exactly,
for every solution and every real $t$. Nothing is approximated.

**Energy balance.** Write $E_{\rm res}=\sum|\hat u|^2$ and $E_{\rm bath}=\sum|b|^2$.

| Statement | Theorem |
| --- | --- |
| $\tfrac{d}{dt}(E_{\rm res}+E_{\rm bath})=2\sum_k\operatorname{Re}(\overline{\hat u_k}F_k)$ | `total_energy_hasDerivAt` |
| $E_{\rm res}+E_{\rm bath}$ is constant if $F$ does no work | `total_energy_conserved` |
| the same for the triad term along a solenoidal real trajectory | `galerkin_energy_conserved` |
| $\tfrac{d}{dt}E_{\rm res}=2P+2X$ and $\tfrac{d}{dt}E_{\rm bath}=-2X$ | `shadow_energy_hasDerivAt`, `bath_energy_hasDerivAt` |
| $\tfrac{d}{dt}E_{\rm bath}=2\sum\operatorname{Re}\big(\overline{\hat u}\,(\int K\hat u-\eta)\big)$ | `bath_gain_eq_shadow_exchange`, `galerkin_bath_gain` |

## 4. Markov limit

A continuum bath with spectral density $J$ has kernel $K_J(\tau)=\int J(\Omega)e^{-i\Omega\tau}d\Omega$
(`continuumKernel`). A finite bath with couplings $|c_j|^2=J(\Omega_j)\Delta$ has the Riemann sum
of this integral as its kernel (`galerkin_memoryKernel_riemann`). The flat Wigner–Weisskopf density
$J=\gamma/\pi$ gives the couplings $|c|^2=\gamma\Delta/\pi$. A flat band has no convergent kernel
integral, so it is reached through Gaussian bands $J_L(\Omega)=(\gamma/\pi)e^{-(\Omega/L)^2}$
(`gaussianDensity`). As $L\to\infty$ these become flat at density $\gamma/\pi$
(`gaussianDensity_tendsto_flat`).

| Statement | Theorem |
| --- | --- |
| for $\varphi$ integrable on $(0,\infty)$, $g$ continuous, $t>0$: $\int_0^tL\varphi(L(t-s))g(s)\,ds\to(\int_0^\infty\varphi)\,g(t)$ | `markov_limit` |
| $K_{J_L}(\tau)=L\varphi(L\tau)$ with $\varphi(x)=(\gamma/\sqrt\pi)e^{-x^2/4}$ | `gaussian_continuumKernel` |
| $\int_0^\infty\varphi=\gamma$ | `gaussianProfile_integral` |
| $\int_0^tK_{J_L}(t-s)g(s)\,ds\to\gamma\,g(t)$ | `gaussian_markov_limit` |
| finite-bath kernels converging uniformly on $[0,t]$ give converging memory terms | `DenseBathLimit.tendsto_kernelAction` |

The kernel tends to $2\gamma\,\delta(\tau)$. The memory integral runs from $0$ to $t$ and sees half
of it, which gives $\gamma$. That is the usual factor of Wigner–Weisskopf.

## 5. Viscosity

Give the bath of wavevector $k$ the coupling density $\gamma_k=\nu|k|^2$ (`viscousRate`). This density
is derived in [RELATIONAL_VISCOSITY.md](RELATIONAL_VISCOSITY.md) from registration channels that read
only velocity differences, isotropically; see the end of this section. Set the resolved frequencies
to $0$ and start with an empty bath.

| Statement | Theorem |
| --- | --- |
| the band memory tends to $\nu|k|^2\hat u_k(t)$ | `viscous_markov_limit` |
| $N_k(\hat u,\hat u)-\int_0^tK_k\hat u_k\to N_k(\hat u,\hat u)-\nu|k|^2\hat u_k$ | `navier_stokes_markov_limit` |
| the exact memory of finite wholes converges in the iterated limit | `galerkin_whole_markov_limit` |
| the bath gain rate tends to $2\nu\sum_k|k|^2|\hat u_k|^2$ | `markov_bath_gain` |
| the viscous term removes energy at exactly that rate | `viscous_power_eq`, `bath_gain_eq_viscous_loss` |
| on solenoidal real fields all energy loss of Galerkin NS is viscous | `navier_stokes_energy_rate` |

The limit vector field is the Galerkin Navier–Stokes field
$N_k(\hat u,\hat u)-\nu|k|^2\hat u_k$ of `Triads.navierStokesRHS` (`navierQuad` plus
`viscousTerm`), Leray-projected as `navierQuad` already is. The capstone
`oscillator_navier_stokes` collects the exact law, exact conservation, the Markov limit of the
vector field and the energy bookkeeping.

**Where $\nu|k|^2$ comes from.** The premise is that viscosity is measurement, and that a measurement
registers only relative motion, locally and isotropically. A channel blind to uniform motion reads
only velocity differences $u(x+r)-u(x)$ (`stencilSymbol_eq_differences`). Coupling every mode to
such channels, with weights $c(r)$ on a cubic set of displacements, makes the exact memory kernel
factor as $\gamma_a(k)$ times one base kernel (`relational_memoryKernel`), with
$\gamma_a(k)=\sum_r c(r)(1-\cos k\cdot(ar))/a^2$. This rate vanishes at $k=0$, lies within
$a^2C|k|^4$ below $\nu|k|^2$ with $\nu=\sum_rc(r)|r|^2/6$, and tends to $\nu|k|^2$ as $a\to0$. The
Markov limit then gives Galerkin Navier–Stokes with this $\nu$ (`relational_navier_stokes`,
`relational_viscosity`). The form $\nu|k|^2$ is derived. The value of $\nu$ is a material constant:
the weights $c(r)$ are data. Every theorem of this section also holds with any other density
$\gamma_k$ in place of $\nu|k|^2$ (`rate_markov_limit`).

## 6. The viscous arrow and the prime bath

Give every wavevector one bath oscillator per prime $p$ of a finite set $s$, at frequency $\log p$
(`primeWhole`). The memory kernel is the cut amplitude of
[`PrimeBathArrow`](../lean/mathlib/Unification/PrimeBathArrow.lean) run backwards,
$K_k(\tau)=\sum_{p\in s}|c_k(p)|^2p^{-i\tau}$ (`primeWhole_memoryKernel`).

| Statement | Theorem |
| --- | --- |
| a finite prime bath's memory returns within any $\varepsilon$ at arbitrarily late times | `primeKernel_returns` |
| with any nonzero coupling it never tends to $0$, so no finite prime cut is Markovian | `primeKernel_not_tendsto_zero` |
| the infinite prime kernel, normalised with no dominant prime, has $|K_\infty(0)|^2=1$ and mean $|K_\infty|^2=\sum_p|c_p|^4<1$ | `infinitePrimeKernel_drops` |
| together with the return of the prime whole itself | `viscous_arrow` |

*Reading.* The energy that the bath gains in step 5 goes into these oscillators. In a finite prime
cut it returns, because the memory returns. With all primes it does not return on average,
although the whole returns along one sequence of times to every state
(`OrbitSector.simultaneous_return`). The arrow of viscous time is therefore the arrow at the prime
cut, which `PrimeBathArrow` reads as registration. The identification of the two arrows is an
interpretation. The theorems are the statements in the table.

## 7. Where the Markov limit fails

The Markov limit needs the resolved motion to be slow compared with the bath bandwidth $L$. At
finite $L$ a mode of frequency $\Omega$ is damped at the golden-rule rate
$\gamma e^{-(\Omega/L)^2}$, not at $\gamma$. A Leray blowup pushes the viscous-scale frequency
$U^2/\nu$ past every finite $L$ strictly before the blowup time. On that last interval the
classical law overstates the damping by a factor that diverges, while the exact law stays
reversible. See [`REVERSIBLE_HANDOVER.md`](REVERSIBLE_HANDOVER.md) and the capstone
`classical_fails_before_blowup`.
## The registration clock

The bath model also fixes a registration clock. [PREMISE_P.md](PREMISE_P.md) proves that a clock
counting bath energy in fixed quanta converges (`EnergyClock`), and so does a channel count with a
fixed energy threshold. A leak-weighted count of the bath channels that register a fixed fraction
of the ℓ¹ readout (`ChannelCount.channelClock`) diverges under Leray's bound at least like
$(T_\star-t)^{-5/3}$. With it, `RegistrationClock.bath_channel_clock_global` makes a blowup
global in registered time without Premise P.

## What is assumed

* `PhysicalPath`: the resolved field stays solenoidal and real along the trajectory. It is needed
  only for the energy statements, because the triad term does no work only on such fields. It is
  not proved that the coupled law preserves this subspace. That would need symmetric bath data
  ($\Omega_{-k,j}=-\Omega_{k,j}$, $c_{-k,j}=\overline{c_{k,j}}$, a real solenoidal initial bath).
* `DenseBathLimit` and `ViscousBathFamily`: the chosen finite baths have kernels that converge
  uniformly on $[0,t]$ to the Gaussian-band kernel. For lattice baths this is a Riemann-sum
  statement for a smooth, rapidly decaying integrand. It is standard, but it is not proved here.
* $\gamma_k=\nu|k|^2$ is taken as the density in `Viscosity`. `RelationalViscosity` derives its form
  from the registration premise, under `CubicStencil` and `UnitBandFamily`; the value of $\nu$ is
  not derived.

## What is not shown

* Convergence of solutions. The Markov limit is proved for the action of the memory term on a fixed
  continuous path, so for the vector field. It is not proved that solutions of the whole converge
  to the solution of Galerkin Navier–Stokes. That needs a Grönwall estimate for the nonlinear
  memory equation.
* Existence of solutions of the whole is not used. Every statement is about any solution.
* The infinite prime bath is not a solved system here. $K_\infty$ is the kernel such a bath would
  have. Log-prime frequencies are not dense on a band, so the prime bath does not by itself give the
  flat band of step 4. The Markov limit is a separate dense-bath limit.
* Nothing here concerns the continuum Navier–Stokes equations or their regularity. The truncation
  $T$ is finite throughout.

## Bridges

Zwanzig, J. Stat. Phys. 9, 215 (1973), doi:10.1007/BF01008729; Caldeira and Leggett, Ann. Phys.
149, 374 (1983), doi:10.1016/0003-4916(83)90202-6; Ford, Kac and Mazur, J. Math. Phys. 6, 504
(1965), doi:10.1063/1.1704304; Weisskopf and Wigner, Z. Phys. 63, 54 (1930),
doi:10.1007/BF01336768; van Hove, Physica 21, 517 (1955), doi:10.1016/S0031-8914(55)92596-9.
