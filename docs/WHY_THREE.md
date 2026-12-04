# Why Our Universe Is 3D: Records, Dimension and Dissipation

**Framing.** Space is the record of a high-dimensional whole. The question this document addresses is why that record, our 3D universe, is 3D. It is asked of the record and never of the whole: the whole has no dimension, and no dimension is privileged. Below, "two-dimensional" and "three-dimensional" name the dimension of the record domain, not of the whole.

Kolmogorov's 1941 scaling theory takes two physical inputs: the flow is three-dimensional, and the mean energy dissipation rate $\varepsilon$ stays finite and positive as kinematic viscosity $\nu \to 0$ (Kolmogorov 1941). In the record-accounting framework, persistent dissipation is what lets a flow write irreversible records in the inviscid limit. It is textbook fluid mechanics that these two inputs belong together: in two dimensions, vorticity conservation blocks a finite dissipation rate as $\nu \to 0$, whereas three dimensions is the lowest dimension where vortex stretching breaks that bound. We do not present the two-dimensional bound as new; the companion formalisation puts both halves of this classical contrast into machine-checked form for the exact finite-dimensional models used in the rest of the library.

## 1. Two-dimensional flow writes no record in the inviscid limit

In two-dimensional incompressible flow on a closed surface, scalar vorticity is advected without stretching, so every integrated power of vorticity is conserved by the ideal Euler dynamics. Zeitlin's $N \times N$ anti-Hermitian matrix truncation (Zeitlin 1991), $\dot{W} = [\Delta^{-1} W, W]$, preserves this full Casimir tower: every trace power $\operatorname{tr}(W^k)$ is constant, together with kinetic energy $E = \tfrac{1}{2}\langle W, \Delta^{-1} W \rangle$ and enstrophy $\Omega = \langle W, W \rangle$ in the Frobenius inner product $\langle A, B \rangle = \operatorname{Re}\operatorname{tr}(A^\dagger B)$.

Adding Navier–Stokes viscosity, $\dot{W} = [\Delta^{-1} W, W] - \nu \Delta W$ with self-adjoint $\Delta \ge 0$ and self-adjoint $\Delta^{-1}$ (modulo scalars), changes the Casimirs solely through the viscous term. The commutator drops out of every $\frac{d}{dt}\operatorname{tr}(W^k)$, and the positive-definite quadratic Casimir $\Omega = -\operatorname{Re}\operatorname{tr}(W^2) = \operatorname{Re}\operatorname{tr}((iW)^2)$ obeys

$$\frac{d\Omega}{dt} = -2\nu \langle W, \Delta W \rangle \le 0,$$

so $\Omega(t) \le \Omega(0)$ for all $t \ge 0$. Energy satisfies $\dot{E} = -\varepsilon(t)$ with $\varepsilon(t) = \nu \langle \Delta^{-1} W, \Delta W \rangle$. On the invariant trace-zero subspace $\operatorname{tr}(W) = 0$ (and up to a non-negative scalar defect $|\operatorname{tr} W|^2 / N$ when $\Delta^{-1} 1 = 0$), $\langle \Delta^{-1} W, \Delta W \rangle \le \Omega(W)$, giving

$$0 \le \varepsilon(t) \le \nu\,\Omega(0) \qquad (t \ge 0)$$

uniformly in the matrix size $N$. This holds for any self-adjoint Laplacian with an inverse modulo scalars, and is instantiated concretely for the double-commutator torus Laplacian at every $N \ge 1$. For any family with uniformly bounded initial enstrophy, $\varepsilon(t) \to 0$ as $\nu \to 0$ uniformly in $N$ and $t \ge 0$: in physical two-dimensional turbulence, energy cascades inversely while enstrophy cascades to small scales (Kraichnan 1967; Batchelor 1969), and smooth unforced two-dimensional flow admits no dissipative anomaly and writes no record in the inviscid limit.

## 2. A record domain of dimension 3 is where the bound fails

On any finite Fourier–Galerkin truncation of incompressible flow, the curl of the Leray-projected advection splits identically into vorticity advection minus vortex stretching. Vorticity advection is skew-symmetric across closed triads and drops out of the enstrophy balance, leaving

$$\frac{d\Omega_T}{dt} = \operatorname{Re}\sum_{k \in K} \overline{\hat{\omega}_k} \cdot \widehat{(\omega \cdot \nabla) u}_k - \nu \sum_{k \in K} |k|^4 |\hat{u}_k|^2.$$

For any planar two-dimensional field ($k_z = 0$, $u_z = 0$), vorticity $\hat{\omega}_k = i k \times \hat{u}_k$ is perpendicular to every active wavevector ($\hat{\omega}_p \cdot q = 0$), so stretching vanishes term by term on every finite truncation and enstrophy remains non-increasing.

Allowing the third velocity component breaks this orthogonality. On the six-mode closed triad $\{\pm(1,0,0), \pm(0,1,0), \pm(-1,-1,0)\}$ (and every truncation containing it), the divergence-free real field $u(x,y,z) = (0, 2\cos x, 2\cos y + 2\sin(x+y))$ has exact integer amplitudes and inviscid enstrophy production $+2 > 0$. Any inviscid three-dimensional Galerkin Euler trajectory starting there has strictly positive enstrophy derivative at $t = 0$, so enstrophy is not monotone and the two-dimensional bound has no three-dimensional analogue.

This witness proves only that the two-dimensional enstrophy barrier fails once $d \ge 3$. It does **not** prove the three-dimensional dissipative anomaly itself ($\liminf_{\nu \to 0^+} \varepsilon_\nu > 0$): that is the zeroth law of turbulence. It is observed in laboratory grid and wind-tunnel measurements and in direct numerical simulations (Sreenivasan 1984, 1998). It is also **proved to occur** in two settings, which this library takes as bridges (named inputs with sources):
- **Forced Navier–Stokes with a 3D record domain.** Bruè and De Lellis construct classical solutions on $\mathbb{T}^3$, with uniformly bounded forcing, whose energy dissipation stays bounded away from zero as $\nu \to 0$ (arXiv:2207.06301).
- **Onsager's threshold.** 3D Euler weak solutions of Hölder regularity below $1/3$ can fail to conserve energy (Isett, arXiv:1608.08301; Buckmaster, De Lellis, Székelyhidi and Vicol, arXiv:1701.08678, for admissible solutions).

The generic unforced vanishing-viscosity case remains open. The convex-integration proofs are not formalised here.

## 3. Computational cost versus record-writing

Theorem A shows that evaluating the two-dimensional Euler–Zeitlin field $W \mapsto [\Delta^{-1} W, W]$ encodes an $\lfloor N/2 \rfloor \times \lfloor N/2 \rfloor$ matrix product on both the sphere and the torus, fixing its algebraic cost at $\Theta(N^\omega)$. Paired with Section 1, this separates computational cost from irreversible record-writing: the two-dimensional matrix fluid costs $N^\omega$ to compute yet writes nothing in the vanishing-viscosity limit, whereas three dimensions is the lowest dimension where both non-trivial triadic cost and a surviving dissipation rate occur together.

## 4. What remains open: why not $d \ge 4$?

The failure of scalar vorticity conservation rules out $d = 2$ (and collinear $d = 1$ shear), leaving $d \ge 3$, but does **not** select $d = 3$ over $d \ge 4$. Higher-dimensional incompressible Euler flows also support vortex stretching and break the two-dimensional bound; selecting $d = 3$ over $d \ge 4$ remains open and requires input beyond the breaking of the enstrophy barrier.

---

## Formalisation map (`Unification/RecordAnomaly.lean`)

| Result | Lean declarations (`Unification/RecordAnomaly.lean`) |
| --- | --- |
| Ideal Euler–Zeitlin conserves Casimirs, $E$, $\Omega$ | `euler_casimir_deriv_zero`, `euler_enstrophy_deriv_zero`, `euler_energy_deriv_zero`, `ViscousZeitlin.inviscid_conservation` |
| Only viscosity changes Casimirs ($\frac{d}{dt}\operatorname{tr}(W^{k+1})$, $\Omega = -\operatorname{Re}\operatorname{tr}(W^2)$) | `ViscousZeitlin.casimir_hasDerivAt`, `ViscousZeitlin.trace_sq_hasDerivAt`, `ViscousZeitlin.neg_trace_sq_re_hasDerivAt`, `ViscousZeitlin.hermitian_trace_sq_hasDerivAt` |
| Enstrophy non-increasing ($\dot{\Omega} = -2\nu\langle W, \Delta W\rangle \le 0$) | `ViscousZeitlin.omega_hasDerivAt`, `ViscousZeitlin.omega_antitone`, `ViscousZeitlin.omega_le_initial` |
| Energy balance ($\dot{E} = -\nu\Omega$ for $\operatorname{tr}(W)=0$; scalar defect for $\Delta^{-1} 1 = 0$) | `ViscousZeitlin.energy_hasDerivAt`, `ViscousZeitlin.energy_hasDerivAt_trace_zero`, `ViscousZeitlin.hsInner_inv_laplacian_of_inv_one` |
| Uniform-in-$N$ vanishing dissipation ($0 \le \varepsilon(t) \le \nu\Omega(0)$) | `zeitlin_no_dissipative_anomaly`, `zeitlin_dissipation_tendsto_zero` |
| Double-commutator torus instantiation ($N \ge 1$) | `doubleCommTorus_selfAdj_posSemidef`, `doubleCommTorusInv`, `doubleCommTorus_no_dissipative_anomaly` |
| Galerkin vorticity split and enstrophy balance | `curl_navierQuad_eq`, `enstrophyProduction_eq_vortexStretching`, `galerkin_enstrophy_hasDerivAt` |
| 2D stretching vanishes; enstrophy antitone | `stretching_zero_2d`, `galerkin_2d_enstrophy_antitone` |
| 3D rational witness has stretching $+2 > 0$; not monotone | `stretching_positive_3d`, `stretching_positive_3d_not_antitone` |

## References

- Batchelor, G. K. (1969). *Physics of Fluids*, 12(12), II-233–II-239. <https://doi.org/10.1063/1.1692443>
- Isett, P. (2018). *Annals of Mathematics*, 188(3), 871–963. <https://doi.org/10.4007/annals.2018.188.3.4>
- Kolmogorov, A. N. (1941 / 1991). *Dokl. Akad. Nauk SSSR*, 30, 301–305; *Proc. R. Soc. Lond. A*, 434(1890), 9–13. <https://doi.org/10.1098/rspa.1991.0075>
- Kraichnan, R. H. (1967). *Physics of Fluids*, 10(7), 1417–1423. <https://doi.org/10.1063/1.1762301>
- Sreenivasan, K. R. (1984). *Physics of Fluids*, 27(5), 1048–1051. <https://doi.org/10.1063/1.864731>
- Sreenivasan, K. R. (1998). *Physics of Fluids*, 10(2), 528–529. <https://doi.org/10.1063/1.869575>
- Zeitlin, V. (1991). *Physica D*, 49(3), 353–362. <https://doi.org/10.1016/0167-2789(91)90152-Y>
