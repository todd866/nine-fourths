# Casimir Norms and Dissipative Anomalies in Euler–Arnold Closures

This note documents `Unification/CasimirNoAnomaly.lean`, the **algebraic counterpart of the two-dimensional / three-dimensional split in [`WHY_THREE.md`](WHY_THREE.md)** and the Lie-algebraic half of the compact-closure barrier noted in [`SIM_DELTA.md`](SIM_DELTA.md) ("D1 has a structural side").

Where [`WHY_THREE.md`](WHY_THREE.md) (`Unification/RecordAnomaly.lean`) contrasts two concrete finite-dimensional models—Zeitlin's $N \times N$ matrix vorticity equation in 2D against a six-mode Fourier–Galerkin triad with positive vortex stretching in 3D—the present module lifts the mechanism to V. I. Arnold's geometric hydrodynamics (Arnold 1966; Arnold and Khesin 1998, 2021). Ideal incompressible fluid motion on a manifold $M$ is geodesic flow on the group of volume-preserving diffeomorphisms, whose Eulerian reduction is a Lie–Poisson / Euler–Arnold equation on the Lie algebra of divergence-free fields. At the level of finite-dimensional structure-preserving closures, the presence or absence of a positive-definite ad-invariant Casimir norm cleanly separates compact-type 2D closures from non-compact 3D-like semidirect closures.

---

## 1. Compact-type closures forbid a dissipative anomaly

Let $\mathfrak{g}$ be a finite-dimensional real Lie algebra equipped with an inner product $\langle \cdot, \cdot \rangle$ and norm $\|x\|^2 = \langle x, x \rangle$. We say $(\mathfrak{g}, \langle \cdot, \cdot \rangle)$ is of **compact type** (`AdInvariantInner`) when every adjoint map $\operatorname{ad}_x = [x, \cdot]$ is skew-adjoint:

$$\langle [x, y], z \rangle + \langle y, [x, z] \rangle = 0 \qquad (\forall\, x, y, z \in \mathfrak{g}).$$

Consider the viscous Euler–Arnold equation on $\mathfrak{g}$,

$$\frac{dW}{dt} = [\psi(W), W] - \nu \Delta W, \qquad \nu \ge 0,$$

where $\Delta : \mathfrak{g} \to \mathfrak{g}$ is self-adjoint and positive semidefinite ($\langle x, \Delta x \rangle \ge 0$), and $\psi : \mathfrak{g} \to \mathfrak{g}$ is a linear stream / inverse operator satisfying the hypothesis structure `EulerArnoldInverse`: $\psi$ is self-adjoint and contracts the Casimir norm against $\Delta$,

$$0 \le \langle \psi(x), \Delta x \rangle \le \|x\|^2.$$

Both an exact left inverse $\psi(\Delta x) = x$ (`EulerArnoldInverse.of_leftInverse`, giving $\langle \psi(x), \Delta x \rangle = \|x\|^2$) and an orthogonal pseudoinverse modulo $\ker \Delta$ (`EulerArnoldInverse.of_orthogonalProj`, giving $\langle \psi(x), \Delta x \rangle = \|\psi(\Delta x)\|^2 \le \|x\|^2$) satisfy this hypothesis.

From ad-invariance alone, without using any matrix-specific identity:
- $\langle W, [x, W] \rangle = 0$ for all $x, W \in \mathfrak{g}$ (`inner_bracket_self_right`), so the nonlinear Euler–Arnold bracket drops out of the Casimir norm balance for *any* map $\psi$;
- $\langle x, [x, W] \rangle = 0$ from $[x, x] = 0$ plus ad-invariance (`inner_bracket_self_left`), so the bracket also conserves kinetic energy $E(W) = \tfrac{1}{2}\langle W, \psi(W) \rangle$ when $\nu = 0$.

Consequently (`casimir_norm_dissipates`), along any viscous Euler–Arnold trajectory on a compact-type Lie algebra,

$$\frac{d}{dt}\|W(t)\|^2 = -2\nu \langle W(t), \Delta W(t) \rangle \le 0, \qquad \|W(t)\|^2 \le \|W(0)\|^2 \quad (t \ge 0).$$

Integrating over $[0, T]$ ($T \ge 0$) separates two distinct dissipation bounds (`compactType_no_dissipative_anomaly`), both completely independent of $\dim \mathfrak{g}$ and $\|\Delta\|$:

1. **Time-integrated Casimir (palinstrophy) dissipation:**
   $$0 \le \nu \int_0^T \langle W(s), \Delta W(s) \rangle\,ds = \frac{\|W(0)\|^2 - \|W(T)\|^2}{2} \le \frac{\|W(0)\|^2}{2}.$$
   On any fixed finite closure with spectral ceiling $\langle x, \Delta x \rangle \le \Lambda \|x\|^2$, this integral also obeys $\le \nu \Lambda T \|W(0)\|^2 \to 0$ as $\nu \to 0$ (`ViscousEulerArnold.casimir_integrated_le_of_opBound`). Across a family of closures where $\|\Delta\|$ grows without bound as $\dim \mathfrak{g} \to \infty$, the uniform $\|W(0)\|^2 / 2$ bound remains $O(1)$—matching the two-dimensional enstrophy cascade, just as Leray's energy bound $\nu \int \|\nabla u\|^2 \le \tfrac{1}{2}\|u(0)\|^2$ remains $O(1)$ in velocity variables.
2. **Instantaneous and time-integrated kinetic-energy dissipation:**
   Because kinetic energy $E(W) = \tfrac{1}{2}\langle W, \psi(W) \rangle$ sits one inverse map $\psi$ below the conserved Casimir norm $\|W\|^2$, its dissipation rate $\varepsilon(t) = -\dot{E}(t) = \nu \langle \psi(W(t)), \Delta W(t) \rangle$ obeys
   $$0 \le \varepsilon(t) \le \nu \|W(0)\|^2 \quad (t \ge 0), \qquad 0 \le \int_0^T \varepsilon(s)\,ds = E(0) - E(T) \le \nu T \|W(0)\|^2 \quad (T \ge 0),$$
   uniformly in $\dim \mathfrak{g}$. At fixed initial Casimir norm $\|W(0)\|^2 \le \Omega_0$, both $\varepsilon(t)$ and $\int_0^T \varepsilon(s)\,ds$ converge to $0$ as $\nu \to 0$ uniformly across all compact-type Lie algebras (`compactType_no_dissipative_anomaly`, `compactType_dissipation_tendsto_zero`).

### Instantiation for Zeitlin $\mathfrak{su}(N)$ and $\mathfrak{u}(N)$

Equipping trace-free anti-Hermitian matrices $\mathfrak{su}(N)$ (`SpecialUnitaryLie N`) and anti-Hermitian matrices $\mathfrak{u}(N)$ (`UnitaryLie N`) with the Frobenius inner product $\langle A, B \rangle = \operatorname{Re}\operatorname{tr}(A^\dagger B)$ yields compact-type finite-dimensional real Lie algebras (`hsInner_ad_skew`). Every trace-zero `ViscousZeitlin N` trajectory from `Unification/RecordAnomaly.lean` lifts directly to `ViscousEulerArnold (SpecialUnitaryLie N)` (`zeitlinToSuEulerArnold`), and the concrete double-commutator torus system lifts to `ViscousEulerArnold (UnitaryLie N)` (`doubleCommTorusToUnitaryEulerArnold`), recovering the headline theorems of `Unification/RecordAnomaly.lean` as immediate corollaries (`zeitlin_headline_from_compactType`, `doubleCommTorus_from_compactType`).

---

## 2. Contrapositive bridge: an anomaly requires a non-compact closure

Theorem `anomaly_needs_noncompact_closure` turns Section 1 into a structural constraint on structure-preserving discretisations:

- Let $\{\mathfrak{g}_a, S_a\}_{a \in \alpha}$ be any family of finite-dimensional viscous Euler–Arnold closures along a vanishing-viscosity filter $\nu_a \to 0$ with uniformly bounded initial norm $\|W_a(0)\|^2 \le \Omega_0$.
- If every $\mathfrak{g}_a$ is of compact type (`∀ a, AdInvariantInner (g a)`), then neither a pointwise dissipative anomaly (`HasPointwiseAnomaly`) nor a time-integrated dissipative anomaly (`HasIntegratedAnomaly`) can occur.
- **Contrapositive:** if the family exhibits a pointwise or time-integrated dissipative anomaly, then the family cannot be of compact type ($\exists a,\; \neg\,\mathrm{AdInvariantInner}(\mathfrak{g}_a)$). Under a positive $\liminf$ dissipation floor $\liminf_a \int_0^T \varepsilon_a(s)\,ds \ge \varepsilon_0 > 0$ (`HasUniformAnomalyFloor`), *eventually every* closure along the vanishing-viscosity sequence must fail ad-invariance.

Paired with [`SIM_DELTA.md`](SIM_DELTA.md), this explains *why* compact-type Zeitlin quantisation works for 2D Euler on $S^2$ and $\mathbb{T}^2$ (where enstrophy is a positive-definite Casimir) yet cannot serve as an anomaly-bearing 3D closure.

---

## 3. Non-compact semidirect closures: $\mathfrak{se}(3)$ and Modin–Preston $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$

Known finite-dimensional Lie–Poisson closures for 3D-type flows with stretching or swirl take a **semidirect-product** form $\mathfrak{l} \ltimes V_{\mathrm{ab}}$ (`AbelianSemidirect L V`), with bracket

$$[(x_1, v_1), (x_2, v_2)] = ([x_1, x_2],\; x_1 \cdot v_2 - x_2 \cdot v_1)$$

on a Lie algebra $\mathfrak{l}$ acting on an abelian ideal $V_{\mathrm{ab}}$ (Arnold and Khesin 1998, Ch. I; Modin and Preston 2025).

1. **Universal abelian-ideal obstruction (`semidirect_no_posDef_adInvariant`).**
   For *any* ad-invariant bilinear form $\Phi$ on $\mathfrak{l} \ltimes V_{\mathrm{ab}}$, applying ad-invariance to $p = (0, v)$, $q = (x, 0)$, $r = (0, w)$ uses $[(0, v), (x, 0)] = -(0, x \cdot v)$ and $[(0, v), (0, w)] = 0$ to force
   $$\Phi\big((0, x \cdot v),\, (0, w)\big) = 0 \qquad (\forall\, x \in \mathfrak{l},\; v, w \in V).$$
   Whenever the action is non-trivial ($\exists x, v,\; x \cdot v \ne 0$), $(0, x \cdot v)$ is a nonzero isotropic vector ($\Phi(p, p) = 0$), so **no positive-definite ad-invariant bilinear form exists** on $\mathfrak{l} \ltimes V_{\mathrm{ab}}$.

2. **Six-dimensional prototype $\mathfrak{se}(3) = \mathfrak{so}(3) \ltimes \mathbb{R}^3$ (`Se3Lie`).**
   - The natural Euclidean inner product $\|\omega\|^2 + \|b\|^2$ is not ad-invariant (`Se3Lie.not_adInvariantInner`).
   - Every symmetric ad-invariant bilinear form $\Phi$ on $\mathfrak{se}(3)$ belongs to the exact two-parameter family (`Se3Lie.se3_adInvariant_symm_eq`)
     $$\Phi\big((\omega_1, b_1), (\omega_2, b_2)\big) = \alpha\,(\omega_1 \cdot \omega_2) + \beta\,(\omega_1 \cdot b_2 + b_1 \cdot \omega_2).$$
     When $\Phi|_{\mathfrak{so}(3)} = 0$ ($\alpha = 0$), $\Phi$ is a scalar multiple of the cross/helicity pairing $\omega_1 \cdot b_2 + b_1 \cdot \omega_2$, whose quadratic Casimir $\omega \cdot b$ is strictly indefinite (`Se3Lie.crossCasimir_indefinite`); when $\beta = 0$, $\Phi$ degenerates on all $(0, b)$; and for every $(\alpha, \beta)$ there is a nonzero isotropic vector (`Se3Lie.se3_no_posDef_adInvariant`).
   - **Dynamical witness (`Se3Lie.se3_unbounded_trajectory`):** for the self-adjoint linear stream map $\psi(\omega, b) = ((-b_1, 0, 0), (0, -\omega_0, 0))$, the smooth curve $x(t) = ((1, 0, 0), (0, 0, t))$ solves the inviscid Euler–Arnold equation $\dot{x} = [\psi(x), x]$ for all $t \in \mathbb{R}$, conserving both kinetic energy $\tfrac{1}{2}\langle x, \psi(x) \rangle = 0$ and cross Casimir $\omega \cdot b = 0$ while $\|x(t)\|^2 = 1 + t^2 \to +\infty$ as $t \to +\infty$.

3. **Modin–Preston axisymmetric $S^3$ closure $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$ (`ModinPrestonLie N`).**
   Modin and Preston (2025) quantise axisymmetric 3D Euler flow on $S^3$ on the finite-dimensional semidirect product $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$, pairing poloidal vorticity $W \in \mathfrak{su}(N)$ with an advected swirl variable $B \in \mathfrak{u}(N)_{\mathrm{ab}}$:
   - The cross Casimir $\langle W, B \rangle = \operatorname{Re}\operatorname{tr}(W^\dagger B)$ polarises to a symmetric ad-invariant bilinear form for every $N$ (`ModinPrestonLie.mpCrossForm_adInvariant`)—the matrix counterpart of 3D Moreau–Moffatt helicity (Arnold and Khesin 1998, Ch. III)—and is **strictly indefinite** for every $N \ge 2$ (`ModinPrestonLie.mpCrossCasimir_indefinite`).
   - The positive-definite Frobenius norm $\|W\|^2 + \|B\|^2$ fails ad-invariance for every $N \ge 2$ through the swirl-stretching commutator $-\langle B, [W, \psi_B] \rangle$ (`ModinPrestonLie.mpFrobenius_not_adInvariant`).
   - By the general semidirect obstruction, **no positive-definite ad-invariant bilinear form exists** on $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$ for any $N \ge 2$ (`ModinPrestonLie.modinPreston_no_posDef_adInvariant`), so the compact-type barrier of Section 1 never applies.

---

## 4. What is NOT claimed

- **The dissipative anomaly on a 3D record domain is NOT proved.** Theorem `anomaly_needs_noncompact_closure` is an implication ($A \Rightarrow B$): *if* a structure-preserving Euler–Arnold discretisation exhibits a dissipative anomaly as $\nu \to 0$, *then* its Lie algebra cannot be of compact type. Whether Navier–Stokes on a 3D record domain (or any closure for a 3D record such as $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$) actually sustains $\liminf_{\nu \to 0^+} \varepsilon_\nu > 0$ is **not** proved here; for turbulence, whose record domain is 3D, that remains the empirical zeroth law, and non-compactness is a necessary condition, not a sufficient one (axisymmetric flows without swirl and integrable non-compact tops do not exhibit anomalous dissipation).
- **Nothing is claimed for $d \ge 4$, and $d = 3$ is not selected over $d \ge 4$.** Exactly as in [`WHY_THREE.md`](WHY_THREE.md), the loss of a positive-definite conserved vorticity Casimir distinguishes 2D compact-type closures from $d \ge 3$ stretching dynamics, without singling out $d = 3$ among dimensions $d \ge 3$.
- **Continuum PDE existence and closure convergence are not claimed.** Every theorem in `Unification/CasimirNoAnomaly.lean` takes differentiable trajectories on finite-dimensional Lie algebras as explicit hypotheses.

---

## Formalisation map (`Unification/CasimirNoAnomaly.lean`)

| Result | Lean declarations (`Unification/CasimirNoAnomaly.lean`) |
| --- | --- |
| Compact-type ad-invariance and bracket orthogonality | `AdInvariantInner`, `ad_invariant_eq_neg`, `inner_bracket_self_right`, `inner_bracket_self_left` |
| Inverse / stream operator hypothesis and constructors | `EulerArnoldInverse`, `EulerArnoldInverse.of_leftInverse`, `EulerArnoldInverse.of_orthogonalProj`, `ViscousEulerArnold` |
| Casimir norm dissipation $\frac{d}{dt}\|W\|^2 = -2\nu\langle W, \Delta W\rangle \le 0$ | `casimir_norm_dissipates_raw`, `ViscousEulerArnold.casimir_norm_dissipates`, `casimir_norm_dissipates` |
| Uniform Casimir & energy dissipation bounds; $\nu \to 0$ limit | `ViscousEulerArnold.casimir_integrated_le`, `ViscousEulerArnold.energy_integrated_le`, `compactType_no_dissipative_anomaly`, `compactType_dissipation_tendsto_zero` |
| Contrapositive bridge: anomaly $\Rightarrow$ non-compact closure | `HasPointwiseAnomaly`, `HasIntegratedAnomaly`, `HasUniformAnomalyFloor`, `anomaly_needs_noncompact_closure` |
| Zeitlin $\mathfrak{u}(N)$ / $\mathfrak{su}(N)$ instances and `RecordAnomaly` corollaries | `UnitaryLie`, `SpecialUnitaryLie`, `zeitlinToSuEulerArnold`, `zeitlin_headline_from_compactType`, `doubleCommTorus_from_compactType` |
| Abelian-ideal obstruction on $\mathfrak{l} \ltimes V_{\mathrm{ab}}$ | `AbelianSemidirect`, `semidirect_adInvariant_vanishes_on_derived`, `semidirect_no_posDef_adInvariant` |
| $\mathfrak{se}(3) = \mathfrak{so}(3) \ltimes \mathbb{R}^3$ classification & unbounded trajectory | `Se3Lie`, `Se3Lie.crossForm_adInvariant`, `Se3Lie.crossCasimir_indefinite`, `Se3Lie.se3_adInvariant_symm_eq`, `Se3Lie.se3_no_posDef_adInvariant`, `Se3Lie.se3_unbounded_trajectory` |
| Modin–Preston $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$ ($N \ge 2$) | `ModinPrestonLie`, `ModinPrestonLie.mpCrossForm_adInvariant`, `ModinPrestonLie.mpCrossCasimir_indefinite`, `ModinPrestonLie.mpFrobenius_not_adInvariant`, `ModinPrestonLie.modinPreston_no_posDef_adInvariant` |

## References

- Arnold, V. I. (1966). Sur la géométrie différentielle des groupes de Lie de dimension infinie et ses applications à l'hydrodynamique des fluides parfaits. *Annales de l'Institut Fourier*, 16(1), 319–361. <https://doi.org/10.5802/aif.233>
- Arnold, V. I., & Khesin, B. A. (1998; 2nd ed. 2021). *Topological Methods in Hydrodynamics*. Applied Mathematical Sciences, Vol. 125. Springer. <https://doi.org/10.1007/978-3-030-74278-2>
- Modin, K., & Preston, S. C. (2025). Zeitlin's model for axisymmetric 3D Euler equations. *Nonlinearity*, 38, 025008. Full text: <https://research.chalmers.se/publication/544893/file/544893_Fulltext.pdf>
- Zeitlin, V. (1991). Finite-mode analogs of 2D ideal hydrodynamics: coadjoint orbits and local canonical structure. *Physica D*, 49(3), 353–362. <https://doi.org/10.1016/0167-2789(91)90152-Y>
