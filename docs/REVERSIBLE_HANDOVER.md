# Where classical Navier–Stokes stops: the reversible handover

[`OSCILLATOR_NAVIER_STOKES.md`](OSCILLATOR_NAVIER_STOKES.md) derives Galerkin Navier–Stokes as the
Markov limit of the exact law of a conservative oscillator whole. The viscous term is energy
leaving the resolved shadow for a bath. The whole is reversible: it conserves energy, and for a
finite prime cut the energy returns. The Markov limit takes the bath bandwidth $L\to\infty$. At
finite $L$ it is valid only for resolved motion slow compared with $L$. This note works out what
fails at finite $L$, and shows that a blowup reaches that regime strictly before the blowup time.

The Lean module is
[`ReversibleHandover`](../lean/mathlib/Unification/OscillatorNavierStokes/ReversibleHandover.lean),
imported from `Unification.OscillatorNavierStokes`. The capstone is
`classical_fails_before_blowup`. Every result is proved with no `sorry`. `#print axioms` shows
only `propext`, `Classical.choice` and `Quot.sound`.

## 1. The golden rule at finite bandwidth

The Gaussian band of width $L$ and flat density $\gamma/\pi$ has spectral density
$J_L(\Omega)=(\gamma/\pi)e^{-(\Omega/L)^2}$ and memory kernel $K_L(\tau)=L\varphi(L\tau)$, with
$\varphi(x)=(\gamma/\sqrt\pi)e^{-x^2/4}$ (`gaussian_continuumKernel`). Let a mode oscillate freely
at frequency $\Omega$, $g(s)=e^{-i\Omega s}$. Its memory term factorises exactly:

$$\int_0^tK_L(t-s)\,g(s)\,ds=R_L(\Omega,t)\,g(t),\qquad R_L(\Omega,t)=\int_0^tK_L(\sigma)e^{i\Omega\sigma}d\sigma .$$

As $t\to\infty$, $R_L(\Omega,t)\to\Lambda_L(\Omega)=\int_0^\infty K_L(\sigma)e^{i\Omega\sigma}d\sigma$.
The real part of $\Lambda_L(\Omega)$ is the decay rate. The imaginary part is a frequency shift,
which is not computed here. The kernel is real and even, so the real part of the half-line
integral is half the full-line Fourier transform:

$$\operatorname{Re}\Lambda_L(\Omega)=\tfrac12\int_{\mathbb R}K_L(\sigma)e^{i\Omega\sigma}d\sigma
=\gamma\,e^{-(\Omega/L)^2}=\pi J_L(\Omega)=:\Gamma_L(\Omega).$$

This is the golden rule: the decay rate is set by the bath's spectral density at the mode's
frequency.

| Statement | Theorem |
| --- | --- |
| memory on $e^{-i\Omega s}$ is $R_L(\Omega,t)\,e^{-i\Omega t}$, for every kernel | `kernelAction_rot`, `bandAction_eq` |
| $R_L(\Omega,t)\to\Lambda_L(\Omega)$; memory $-\Lambda_L(\Omega)g(t)\to0$ | `bandResponse_tendsto`, `bandAction_late` |
| $\int_{\mathbb R}K_L(\sigma)e^{i\Omega\sigma}d\sigma=2\gamma e^{-(\Omega/L)^2}$ | `bandKernel_fourier` |
| $\operatorname{Re}\Lambda_L(\Omega)=\gamma e^{-(\Omega/L)^2}$ | `lateResponse_re` |
| the damping $\operatorname{Re}(\bar g\cdot\text{memory})\to\Gamma_L(\Omega)$ | `bandDamping_tendsto` |
| $\Gamma_L(\Omega)\to\gamma$ as $L\to\infty$ (Markov regime) | `goldenRate_tendsto_markov` |
| $\Gamma_L(\Omega)\to0$ as $\Omega\to\infty$ at fixed $L$ | `goldenRate_tendsto_zero` |

A mode faster than the bandwidth decouples from the bath. It stops giving its energy away, and
its evolution is the reversible evolution of the whole.

## 2. The Markov error

The Markov law replaces the memory term by $\gamma g(t)$. In the damping part,
$\operatorname{Re}\big(\overline{g(t)}\,(\gamma g(t)-\text{memory}(t))\big)$ (`markovError`), the
Markov law overstates the damping by

$$\gamma\big(1-e^{-(\Omega/L)^2}\big)\quad\text{as }t\to\infty\qquad(\texttt{markovError\_tendsto}),$$

and, at every finite $t>0$, by at least

$$\gamma\big(1-e^{-(\Omega/L)^2}\big)-\frac{4|\gamma|}{\sqrt\pi\,Lt}\,e^{-(Lt)^2/4}
\qquad(\texttt{markovError\_ge}).$$

The correction is the Gaussian tail of the kernel beyond $t$ (`markovError_sub_le`,
`bandKernel_tail_le`). It is negligible once $t$ is a few memory times $1/L$.

## 3. A blowup drives the shadow past the bandwidth

A `LerayBlowup` carries Leray's bound $U(t)\ge A(T_\star-t)^{-1/2}$ on the peak speed, with
$A=c\sqrt\nu$. The bound is taken as given; it is being proved on the `leray-bound` branch. The
viscous scale is $\nu/U$, where the local Reynolds number is one. Viscosity acts across it in time
$\nu/U^2$, so the viscous-scale frequency is

$$\Omega(t)=\frac{U(t)^2}{\nu}\ \ge\ \frac{A^2}{\nu\,(T_\star-t)}\qquad(\texttt{viscousFrequency\_ge}),$$

which diverges as $t\to T_\star^-$ (`viscousFrequency_tendsto`). For any finite bandwidth $L$ put

$$t_c=\max\Big(0,\ T_\star-\frac{A^2}{\nu L}\Big)\qquad(\texttt{handoverTime}).$$

Then $t_c<T_\star$ (`handoverTime_lt`) and $\Omega(t)>L$ for every $t\in(t_c,T_\star)$
(`viscousFrequency_gt`). On that interval:

* the golden-rule damping of a mode at $\Omega(t)$ is below $\gamma/e$ (`goldenRate_lt_of_gt`);
* the Markov error tends to $\gamma(1-e^{-(\Omega/L)^2})>\gamma(1-1/e)$;
* the classical damping overstates the true damping by the factor
  $\gamma/\Gamma_L(\Omega)=e^{(\Omega/L)^2}$ (`damping_ratio_eq`), and this factor diverges as
  $t\to T_\star^-$ (`damping_ratio_tendsto`).

With $A=c\sqrt\nu$ the window is $T_\star-t_c=c^2/L$ when that is less than $T_\star$. The
viscosity cancels out.

## 4. The exact law is reversible; the Markov law is not

Reverse a solution of the whole and conjugate it: $\tilde u(t)=\overline{u(-t)}$,
$\tilde b(t)=\overline{b(-t)}$. This solves the reversed whole, which has the same frequencies,
conjugate couplings and the nonlinearity $x\mapsto-\overline{F(\bar x)}$ (`Whole.reverse`,
`IsWholeSolution.reverse`). Since $|\bar c|^2=|c|^2$, the reversed whole has **the same memory
kernels** (`memoryKernel_reverse`). Reversal is an involution (`Whole.reverse_reverse`,
`reverseShadow_reverseShadow`, `reverseBath_reverseBath`) and keeps both energies
(`shadowEnergy_reverse`, `bathEnergy_reverse`). The class of exact laws is closed under time
reversal, and along a solution the total energy is constant when $F$ does no work
(`total_energy_conserved`). For a finite prime cut the memory returns (`primeKernel_returns`).
`exact_law_reversible` collects these.

The Markov law is not closed under reversal. Reversal turns $\dot u=-\gamma u$ into
$\dot{\tilde u}=+\gamma\tilde u$. If a solution and its reversal both obey the damped law with
$\gamma\neq0$, the solution is zero (`markov_damping_irreversible`).

So on $(t_c,T_\star)$ what happens next is set by the reversible whole. The damping that the
Markov law needs is absent, the bath's state is not discarded, and the shadow's history matters
through a kernel that has not yet decayed on the shadow's own timescale. A classical, dissipative
model has no access to this information.

## 5. The physical bandwidth

The Markov property needs the bath to forget faster than the shadow moves. In
[`GLOBAL_MARKOV.md`](GLOBAL_MARKOV.md) (`MarkovTick`), Kim's Markov bound for a Gibbs state reads
the dynamics over about one modular tick, the thermal time $\hbar\beta$. The reading here
identifies the bandwidth of registration with its inverse:

$$L=\frac{k_BT}{\hbar}=\frac1{\hbar\beta}\qquad(\texttt{thermalBandwidth},\ \texttt{thermalBandwidth\_mul\_markovTime}).$$

That identification is a physical reading; Lean proves only the arithmetic. The classical
validity condition $\Omega<L$ becomes

$$\frac{U^2}{\nu}<\frac{k_BT}{\hbar}\iff|U|<\sqrt{\nu k_BT/\hbar}\qquad(\texttt{classical\_valid\_iff}),$$

and the handover window is $T_\star-t_c=c^2\hbar\beta$, that is, $c^2$ thermal times
(`handover_window_thermal`).

**Water at room temperature.** $\nu\approx1.0\times10^{-6}\,\mathrm{m^2/s}$ and
$k_BT/\hbar\approx3.8\times10^{13}\,\mathrm{s^{-1}}$ at $293\,\mathrm K$ (about $4\times10^{13}$).
The threshold speed is

$$U_\star=\sqrt{\nu k_BT/\hbar}\approx6\times10^{3}\ \mathrm{m/s}.$$

At that speed the viscous scale $\nu/U_\star$ is about $1.6\times10^{-10}\,\mathrm m$, below the
size of a water molecule ($\approx3\times10^{-10}\,\mathrm m$). The thermal time is
$\hbar\beta\approx2.6\times10^{-14}\,\mathrm s$.

**Other physics intervenes first in real water.** The sound speed is about
$1.5\times10^{3}\,\mathrm{m/s}$, so $U_\star$ is about Mach 4. Compressibility matters well before
that, from roughly Mach 0.3. The continuum description fails once the viscous scale reaches
molecular size, near $U\sim3\times10^{3}\,\mathrm{m/s}$. The bandwidth threshold is therefore an
**upper bound** on how long the classical incompressible model can stay valid. Even if
compressibility and molecular structure were removed, the Markov (viscous) law would still fail at
$U_\star$, because at that point the shadow outruns the bath it dissipates into.

## What is assumed

* `LerayBlowup`: Leray's lower bound, as a hypothesis structure.
* The bath is a Gaussian band. Every other band that decays at high frequency gives the same
  qualitative result through $\Gamma(\Omega)=\pi J(\Omega)$, but only the Gaussian is proved.
* $L=k_BT/\hbar$ is a reading, as above.

## What is not shown

* **Convergence or deviation of nonlinear solutions.** The rates in §1–2 are for the memory term
  acting on a free mode $e^{-i\Omega s}$ of fixed frequency. §3 reads them at $\Omega=\Omega(t)$.
  That treats the viscous-scale mode as oscillating at its instantaneous frequency for many memory
  times $1/L$, a frozen-frequency reading that is not proved. It is not shown that a solution of
  the whole deviates from the Navier–Stokes solution by a computed amount on $(t_c,T_\star)$. The
  Markov limit itself is proved only for the vector field along a fixed path (see
  `OSCILLATOR_NAVIER_STOKES.md`).
* The frequency shift $\operatorname{Im}\Lambda_L(\Omega)$, a Dawson function, is not computed.
* Time reversal is shown as a symmetry of the law. Backward uniqueness of solutions, which would
  need a Lipschitz nonlinearity, is not proved.
* The continuum Navier–Stokes equations enter only through Leray's bound on $U(t)$. The whole is
  finite throughout.

## Bridges

Fermi's golden rule and the Wigner–Weisskopf decay rate: Weisskopf and Wigner, Z. Phys. 63, 54
(1930), doi:10.1007/BF01336768. Caldeira and Leggett, Ann. Phys. 149, 374 (1983),
doi:10.1016/0003-4916(83)90202-6. Leray, Acta Math. 63, 193 (1934).
Robinson, Sadowski and Silva, J. Math. Phys. 53, 115618 (2012).
