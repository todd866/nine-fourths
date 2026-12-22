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
`Classical.choice` and `Quot.sound`. Every remaining gap is a named hypothesis structure or an
explicit existence hypothesis. The gaps are listed at the end.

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

**Dense lattice baths** ([`DenseBath`](../lean/mathlib/Unification/OscillatorNavierStokes/DenseBath.lean)).
The lattice bath of density $J$ has frequencies $\Omega_j=j\Delta$ for $|j|\le N$ and couplings
$|c_j|^2=J(j\Delta)\Delta$; its kernel is $K_{\Delta,N}(\tau)=\sum_{|j|\le N}J(j\Delta)\Delta
e^{-ij\Delta\tau}$ (`latticeKernel`).

| Statement | Theorem |
| --- | --- |
| for $C^1$ $f$ with $\lVert f'\rVert\le g$: $\lVert\int_a^{a+M\Delta}f-\sum_{k<M}\Delta f(a+k\Delta)\rVert\le\Delta\int_a^{a+M\Delta}g$ | `cell_error`, `riemann_error` |
| for $0\le J\le B$, $J,J'$ integrable, $\lvert\tau\rvert\le t$: $\lVert K_{\Delta,N}(\tau)-K_J(\tau)\rVert\le\Delta\int(\lvert J'\rvert+tJ)+\Delta B+(\int J-\int_{-N\Delta}^{N\Delta}J)$ | `latticeKernel_error` |
| as $\Delta\to0$ and $N\Delta\to\infty$, $K_{\Delta,N}\to K_J$ uniformly on $[-t,t]$ | `latticeKernel_tendstoUniformlyOn` |
| the same for the Gaussian band $J_L$, $\gamma\ge0$: `DenseBathLimit` holds | `gaussian_latticeKernel_denseBathLimit` |
| $\Delta_n=1/(n+1)$, $N_n=(n+1)^2$, $c_{k,j}=\sqrt{J_L(j\Delta_n)\Delta_n}$ with $\gamma_k=\nu\lvert k\rvert^2$, $\nu\ge0$: a `ViscousBathFamily` | `viscousLattice_family` |
| the iterated Markov limit of the exact memory for these baths, with no hypothesis | `galerkin_lattice_markov_limit` |

The Riemann bound uses the total variation of the integrand, $\Delta\int\lvert f'\rvert$, not a
global Lipschitz constant times the number of cells, so it does not grow with $N$.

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
`viscousTerm`), Leray-projected as `navierQuad` already is.

**The solenoidal real sector is invariant**
([`Reflection`](../lean/mathlib/Unification/OscillatorNavierStokes/Reflection.lean)). Call bath data
symmetric (`SymmetricBath`) if an involution $\sigma$ of the oscillators gives
$\omega_{-k}=-\omega_k$, $\Omega_{-k,\sigma j}=-\Omega_{k,j}$ and $c_{-k,\sigma j}=\overline{c_{k,j}}$.

| Statement | Theorem |
| --- | --- |
| the triad term commutes with $\hat u\mapsto(k\mapsto\overline{\hat u_{-k}})$ | `navierQuad_reflField` |
| two global solutions of a $C^1$ autonomous ODE that agree once agree always | `ode_unique` |
| the vector field of the Galerkin whole is $C^1$; the triad term is Lipschitz on balls | `contDiff_wholeField`, `galerkinF_lipschitzOnWith` |
| for symmetric data, $(\overline{\hat u_{-k}},\,-\overline{b_{-k,\sigma j}})$ is again a solution | `IsWholeSolution.reflect` |
| a real initial field with a reflection-fixed initial bath stays real | `real_of_symmetric` |
| $k\cdot\hat u_k$ and $k\cdot b_{k,j}$ solve a linear conservative whole, so solenoidal data stay solenoidal (no symmetry needed) | `IsWholeSolution.divergence`, `incomp_of_initial` |
| empty bath plus solenoidal real initial field gives `PhysicalPath` | `physicalPath_of_empty_bath` |
| the lattice baths are symmetric with $\sigma=$ `Fin.rev` ($j\mapsto-j$) | `viscousLattice_symmetric` |

The bath reflection carries a sign, $\tilde b_{k,j}=-\overline{b_{-k,\sigma j}}$. With that sign
the condition on the couplings is $c_{-k,\sigma j}=\overline{c_{k,j}}$; without it it would be
$c_{-k,\sigma j}=-\overline{c_{k,j}}$.

## 6. Convergence of solutions

[`SolutionLimit`](../lean/mathlib/Unification/OscillatorNavierStokes/SolutionLimit.lean) compares
$\dot u=N(u)-\int_0^sK(s-r)u(r)\,dr$ with $\dot v=N(v)-\gamma v$ on a finite space, one kernel
$K_p$ and one rate $\gamma_p$ per coordinate.

| Statement | Theorem |
| --- | --- |
| if $N$ is `Lip`-Lipschitz on a ball holding both solutions on $[0,t]$, $\int_0^t\lvert K_p\rvert\le\Gamma$ and $u(0)=v(0)$, then $\lVert u(s)-v(s)\rVert\le2e^{\kappa t}\int_0^t\lVert\int_0^rK(r-q)v(q)\,dq-\gamma v(r)\rVert dr$ on $[0,t]$, $\kappa=2(\mathrm{Lip}+\Gamma)+1$ | `memory_stability` |
| a family with common constants whose defects tend to $0$ converges uniformly on $[0,t]$ | `memory_solutions_tendstoUniformlyOn` |
| $\int_0^t\lvert K_{J_L}\rvert\le\gamma$ for every $L$ | `integral_norm_gaussianKernel_le` |
| the defect of a continuous path tends to $0$ as $L\to\infty$ | `gaussian_defect_tendsto` |
| solutions of the resolved memory law with Gaussian bands converge to the Galerkin NS solution | `memory_shadow_tendsto_navier_stokes` |
| there is a diagonal refinement $m(L)$ with lattice kernels within $1/L$ of the band kernels | `exists_diagonal_refinement` |
| along it, solutions of the exact finite wholes converge to the Galerkin NS solution | `finite_wholes_tendsto_navier_stokes` |

The proof is a Grönwall argument in the weighted norm $\sup_{[0,t]}\lVert u-v\rVert e^{-\kappa s}$.
The memory term depends on the whole past, so the pointwise Grönwall lemma of Mathlib does not
apply directly; the weight absorbs the history, since
$\int_0^r\lvert K(r-q)\rvert e^{\kappa q}dq\le\Gamma e^{\kappa r}$. For the finite wholes the
uniform bound is not assumed: along the physical path, resolved plus bath energy is conserved and
the bath starts empty, so $\lVert\hat u(s)\rVert\le\sqrt{E_{\rm res}(0)}$.

## 7. The capstone

`oscillator_navier_stokes` (for $\nu\ge0$, $t>0$ and the concrete wholes `viscousWhole T ν L n`)
collects: (1) the exact law with an empty bath; (2) the physical path and conservation of energy
from solenoidal real initial data; (3) the Markov limit of the exact memory and of the vector
field; (4) bath gain equals viscous loss; (5) along a diagonal refinement, solutions of the wholes
converge uniformly on $[0,t]$ to the Galerkin NS solution with the same initial field. Part 5 assumes
only that the solutions exist. `oscillator_navier_stokes_of_family` keeps the earlier form, parts
1–4 for any `ViscousBathFamily`, with `PhysicalPath` as a hypothesis.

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

## 8. The viscous arrow and the prime bath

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

## What moved from assumed to proved

| Before | Now |
| --- | --- |
| `DenseBathLimit` and `ViscousBathFamily` were hypotheses | proved for lattice baths (`gaussian_latticeKernel_denseBathLimit`, `viscousLattice_family`) |
| `PhysicalPath` was a hypothesis | proved from solenoidal real initial data and an empty bath, for symmetric baths (`physicalPath_of_empty_bath`) |
| only the vector field converged along a fixed path | solutions converge (`memory_shadow_tendsto_navier_stokes`, `finite_wholes_tendsto_navier_stokes`) |

## What is assumed

* Existence of solutions. `finite_wholes_tendsto_navier_stokes` and part 5 of the capstone assume
  that each finite whole has a solution for all times and that Galerkin Navier–Stokes has one on
  $[0,t]$. Both follow in principle from Picard–Lindelöf and the energy bounds; that extension to
  global solutions is not proved here. `memory_shadow_tendsto_navier_stokes` also assumes solutions
  of the continuum memory law with a bound uniform in $L$ (`MemoryShadowSolutions`), and
  `GalerkinNSSolution`.
* $\gamma_k=\nu|k|^2$ is taken as the density in `Viscosity`, with $\nu\ge0$ so that the couplings are real. `RelationalViscosity` derives its form
  from the registration premise, under `CubicStencil` and `UnitBandFamily`; the value of $\nu$ is
  not derived.
* `PhysicalPath` remains a hypothesis in the general statements (`galerkin_energy_conserved`,
  `oscillator_navier_stokes_of_family`) that allow any bath. It is discharged for symmetric baths.

## What is not shown

* The diagonal refinement $m(L)$ is shown to exist, not computed. An explicit rate would follow from
  `latticeKernel_error` with a Gaussian tail estimate.
* Convergence is uniform on bounded $[0,t]$; nothing is claimed for $t\to\infty$.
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
