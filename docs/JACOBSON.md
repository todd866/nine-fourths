# Jacobson's Derivation of Einstein's Equation in Lean 4

This document describes the machine-checked formalisation of Ted Jacobson's 1995 derivation of the Einstein field equation from local Rindler horizon thermodynamics (*Thermodynamics of Spacetime: The Einstein Equation of State*, Phys. Rev. Lett. **75**, 1260).

The formalisation lives in these Lean 4 + Mathlib modules:

- `Unification/Jacobson.lean` — the Minkowski null-cone lemma, pointwise local Rindler horizon thermodynamics, the field-level Bianchi determination of the scalar term, Newton's constant $G_N = 1/(4\hbar\eta)$, and the two-way equivalence $\text{Clausius} \iff \text{Einstein}$.
- `Unification/EntanglementEquilibrium.lean` — the 2016 entanglement-equilibrium argument gives a contracted stationarity relation with the same $G_N$. Stationarity in every rest frame and a common small-radius limit give the chart field equation. Contracted Bianchi and stress-energy conservation then give constancy of the limiting coefficient on connected open charts. See [Entanglement equilibrium (2016)](#entanglement-equilibrium-2016).
- `Unification/Geometry.lean` — smooth coordinate differential geometry on $\mathbb{R}^d$ from a metric $g_{ab}$: Christoffel symbols, Riemann and Ricci curvature, the contracted second Bianchi identity in normal coordinates, and Raychaudhuri focusing of an equilibrium null congruence. With a region, pencils and Clausius balance, `einstein_of_coordinate_pencils` gives the field equation in $d\ge3$.
- `Unification/MeasuredSpacetime.lean` — the same argument read as the thermodynamics of measurement. See [Reading: the thermodynamics of measurement](#reading-the-thermodynamics-of-measurement).
- `Unification/Unruh.lean` — under `RindlerModeReading`, `gibbs_iff_unruhTemperature` says the squared amplitudes equal the Gibbs weights at every level exactly at $T_U = \hbar\kappa/(2\pi)$. `HorizonThermo.ofUnruh` sets `unruh_temp` by `rfl`. `Geometry.Pencils.unruh_temp` stays caller-supplied. See §7.
- `Unification/RegistrationHeat/CutEntropy.lean` and `Unification/RegistrationHeat/CutEquilibrium.lean`: the 2016 argument with the entropy of a cut of the exchange in place of a horizon record. Nothing at the cut registers anything. `Unification/RegistrationHeat/CutStationarity.lean`: stationarity for reversible changes inside the ball, and why those carry no matter. `Unification/RegistrationHeat/UnboundedModes.lean`: whole links moved into a matter sector with unbounded charge, Einstein's time–time equation with an explicit remainder, and why the remainder does not vanish for the prime cuts on the cold side. `Unification/RegistrationHeat/HotSide.lean`: the unit from the ball's conformal Killing field, the remainder vanishing on the hot side and for many systems, and the window of ball sizes. `Unification/RegistrationHeat/IntegerLadder.lean`: the integers as the matter, entropy linear in the charge and the coupling $G_N/\beta_0$. `Unification/RegistrationHeat/WeakLinks.lean`: the window with the link entanglement free, a weak link's three horizon counts and the two routes' Newton constants, and the averaged whole-link equation. See [The exchange route: gravity without registration](#the-exchange-route-gravity-without-registration).

`Unification/Chain.lean` re-expresses the Clausius horizon balance using signed entropy variations in bits (`bridge_three_einstein_of_registration_clausius`, `bridge_three_horizon_gravity`, `bridge_three_canonical_horizon_gravity`).

These files use the pinned Lean 4 toolchain (`v4.36.0`). The foundation audits list dependencies from Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

---

## Reading: the thermodynamics of measurement

Jacobson (1995) calls this the thermodynamics of spacetime. This repository reads that argument as the thermodynamics of measurement, and `Unification/MeasuredSpacetime.lean` (namespace `Unification.MeasuredSpacetime`) is built that way.

A `Measurer` specifies a resolution length $\ell>0$. Its proper acceleration is defined as $c^2/\ell$. Expanding the definitions of its boost $c/\ell$ and the Unruh temperature gives $T=\hbar c/(2\pi\ell)$ in `measurer_temperature`. Separately, `bit_cost_ge` gives the Landauer lower bound on heat dissipated by a process that resets a uniform bit to a fixed state in that bath. The bound is $\hbar c\ln 2/(2\pi\ell)$ with $k_B=1$, and `bit_cost_tendsto_atTop` proves it diverges as $\ell\to0^+$ at fixed positive $\hbar$ and $c$.

The Clausius ledger uses the signed entropy variation $\eta\,\delta A$. In registration notation this is $b=\eta\,\delta A/\ln 2$, and `reg.minHeat b` is the linear expression `reg.kT` $\cdot\ln 2\cdot b$. For a temperature-matched registrar its value is $T\eta\,\delta A$. `Measurer.toHorizonThermo` builds a `HorizonThermo` when that balance holds. `same_temperature_different_ledgers` pairs a balanced vacuum witness with an unbalanced measurer at the same $\ell$, $c$ and $\hbar$.

For a supplied `MeasurerField` on a coordinate region and a family of temperature-matched registrars, `einstein_iff_all_ledgers_balance` equates signed ledger balance at every point and null direction with the field equation at coupling $8\pi G_N$, for some constant $\Lambda$. The shared input $\eta$ sets $G_N=1/(4\hbar\eta)$. Ian Todd's 4 December 2026 reading takes gravity as upstream of measurement and reads the implication from the field equation to ledger balance. The equivalence is proved in both directions. The direction from gravity to the ledgers is the reading: a hypothesis of this programme, not a consequence of the equivalence or of general relativity.

The same distinction applies to the event horizon. General relativity makes the horizon a causal boundary. An exterior receiver gets only finitely many of an infaller's pulses and their arrival times diverge, while the infaller's own clock reaches the horizon in finite proper time and keeps running. Pulses scheduled after the crossing still occur, inside the horizon. These are theorems of `Unification.ClockComparison` (`outgoingRadialNull_start_exterior`, `receivedPulse_iff`, `receivedPulses_finite`, `infall_arrivalTime_along_worldline_tendsto_atTop`, `infall_horizonCrossing`, `infall_localPulse_after_crossing`, `infall_localPulses_continue`), and the finite proper time of collapse goes back to Oppenheimer and Snyder. [J. R. Oppenheimer and H. Snyder, “On Continued Gravitational Contraction,” Physical Review 56 (1939), 455–459.](https://doi.org/10.1103/PhysRev.56.455) The programme adds the hypothesis that the horizon is where gravity's own record saturates $A/(4\hbar G)$. The link between the two is that the horizon closes the exterior record at the radius where the budget saturates. That is a reading of those theorems, not the theorems. The horizon does not measure the infaller and does not stop the infaller's clock. A clock frozen at the horizon is the exterior view, not a fact about the clock.

At a fixed ball radius $\ell$, `BallMeasurer.ledgerBalances` is defined as first-order entropy stationarity in every rest frame. `ballMeasurer_stationarity_iff_ledger` applies the tensor equivalence from `EntanglementEquilibrium`, returns the supplied `area_deficit` formula, and proves that its coefficient differs from the value at zero radius. Expanding the ball temperature definition likewise gives $\hbar c/(2\pi\ell)$.

---

## 1. Jacobson's 1995 argument, step by step

Work in spacetime dimension $d \ge 3$ with Minkowski signature $(-, +, \dots, +)$ (`Jacobson.minkowskiMatrix`). At each spacetime point $p$, consider a local Rindler horizon with affine parameter increasing from $\lambda < 0$ toward the bifurcation point $\lambda = 0$ and null generator $k^a$ (`Jacobson.IsNull k`: $g(k, k) = 0$ and $k \neq 0$).

| Step | Physical / mathematical statement | Lean file and name | Status in Lean |
| --- | --- | --- | --- |
| 1. Heat flux | $\delta Q(k) = \kappa c \, k^\top T k$ across the past horizon, with pencil weight $c = \int (-\lambda)\, d\lambda\, dA$ | `Unification/Jacobson.lean`: `HorizonGeometry.heat_flux`; `Unification/Geometry.lean`: `Pencils.heat_flux` | Input (Jacobson 1995, Eq. 3) |
| 2. Unruh temperature | $T_U = \dfrac{\hbar \kappa}{2\pi}$ for boost acceleration $\kappa > 0$ | `Unification/Unruh.lean` defines `unruhTemperature` and `RindlerModeReading` and proves `gibbs_iff_unruhTemperature`. `HorizonThermo.ofUnruh` sets `unruh_temp` by `rfl`. `Geometry.Pencils.unruh_temp` is still a coordinate-level field | Under `RindlerModeReading`, the squared amplitudes equal the Gibbs weights at every level exactly at $T_U$. `jacobson_pointwise` rewrites the `unruh_temp` field. |
| 3. Entropy–area law | $dS = \eta \, \delta A$ with universal $\eta > 0$ | `Unification/Jacobson.lean`: `HorizonGeometry.η`, `HorizonGeometry.η_pos`; `Unification/Geometry.lean`: `Pencils.η`, `Pencils.η_pos` | Input (Bekenstein 1973; Hawking 1975; Jacobson 1995) |
| 4. Raychaudhuri focusing | At an equilibrium cross section ($\theta = \sigma = \omega = 0$), $d\theta/d\lambda = -R_{ab} k^a k^b$; integrating the linearised expansion over $[-L, 0]$ gives $\delta A(k) = c \, k^\top R k$ per unit transverse area with $c = L^2/2$ | `Unification/Jacobson.lean`: `HorizonGeometry.raychaudhuri_area` (field); discharged in `Unification/Geometry.lean` by `raychaudhuri_focusing` and `raychaudhuri_area` | Proved from a normal frame and `Geometry.Equilibrium` (first-order focusing) |
| 5. Clausius relation | $\delta Q(k) = T_U \eta \, \delta A(k)$ for every null generator $k$ | `Unification/Jacobson.lean`: `HorizonThermo.clausius`; `Unification/Geometry.lean`: `Clausius.balance` | Input (Clausius 1865; Jacobson 1995, Eq. 1) |
| 6. Null-vector lemma | For $d \ge 3$ and symmetric $A$, if $k^\top A k = 0$ for all null $k$, then $\exists!\, f \in \mathbb{R},\, A = f G$ | `Unification/Jacobson.lean`: `symm_eq_smul_minkowski_of_null_vanish` (via `isNull_time_add_space`, `isNull_pythagorean`) | Proved |
| 7. Pointwise proportionality | Boost acceleration $\kappa$ and pencil weight $c$ cancel, giving $\exists!\, f \in \mathbb{R}$ such that $\dfrac{2\pi}{\hbar\eta} T = R + f G$ | `Unification/Jacobson.lean`: `jacobson_pointwise`, `jacobson_pointwise_standard` | Proved |
| 8. Contracted Bianchi identity | $\nabla^a R_{ab} = \frac{1}{2} \nabla_b (\mathrm{tr}_G R)$, equivalently $\nabla^a (R_{ab} - \frac{1}{2} R g_{ab}) = 0$ | `Unification/Jacobson.lean`: `SpacetimeDiffGeom.contracted_bianchi` (field); discharged in `Unification/Geometry.lean` by `contracted_bianchi_normal`, `einstein_divergence_zero`, `region_contracted_bianchi` | Proved from metric in normal coordinates |
| 9. Fixing $f$ and Einstein's equation | With $\nabla^a T_{ab} = 0$, $\nabla^a(f g_{ab}) = \nabla_b f$, and connectedness ($df = 0 \Rightarrow f$ const), $f(x) = -\frac{1}{2}\mathrm{tr}_G R(x) + \Lambda$ and $R - \frac{1}{2}(\mathrm{tr}_G R) G + \Lambda G = \dfrac{2\pi}{\hbar\eta} T$ | `Unification/Jacobson.lean`: `bianchi_determines_scalar`, `einstein_of_proportional_and_bianchi`, `jacobson_einstein_equation`, `jacobson_einstein_equation_standard`; `Unification/Geometry.lean`: `einstein_of_coordinate_pencils` | Proved (from conservation, metric compatibility, connectedness, and Steps 1–8) |
| 10. Newton's constant | For every positive pencil weight, $\dfrac{2\pi}{\hbar\eta} = 8\pi G_N$ with $G_N = \dfrac{1}{4\hbar\eta}$ in Jacobson's thermodynamic units. Matching the Bekenstein–Hawking density gives $G_N = G$ when $c_{\rm light} = 1$ | `Unification/Jacobson.lean`: `couplingConstant`, `newtonG`, `couplingConstant_eq_eight_pi_newtonG`; `Unification/BlackHole.lean`: `jacobson_newtonG_consistent_c_eq_one` | Proved |
| 11. Converse & equivalence | Einstein's equation implies $\delta Q(k) = T_U \eta \, \delta A(k)$ for every null $k$ at every point; hence $\text{Clausius} \iff \text{Einstein}$ | `Unification/Jacobson.lean`: `clausius_of_proportional_plus_metric`, `clausius_of_einstein_pointwise`, `clausius_iff_proportional_plus_metric`, `clausius_of_einstein_field`, `clausius_iff_einstein`, `clausius_iff_einstein_standard` | Proved |

---

## 2. How the core algebraic steps work in `Unification/Jacobson.lean`

### The null-cone lemma (`symm_eq_smul_minkowski_of_null_vanish`)

The proof avoids trigonometry and square roots completely by probing the symmetric matrix $A$ with rational null vectors in $d \ge 3$ dimensions:

1. For each spatial index $i \ge 1$, `isNull_time_add_space` constructs $k_\pm = e_0 \pm e_i$. Expanding $k_\pm^\top A k_\pm = 0$ via `symm_quad_two` gives $A_{00} \pm 2 A_{0i} + A_{ii} = 0$, forcing $A_{ii} = -A_{00}$ and $A_{0i} = 0$.
2. For any two distinct spatial indices $i, j \ge 1$ (which exist because $d \ge 3$), `isNull_pythagorean` constructs the Pythagorean null vector $k = 5 e_0 + 3 e_i + 4 e_j$. Expanding $k^\top A k = 0$ via `symm_quad_three` and substituting $A_{ii} = A_{jj} = -A_{00}$ and $A_{0i} = A_{0j} = 0$ leaves $24 A_{ij} = 0$, so $A_{ij} = 0$.

Therefore $A = (-A_{00}) G$ where $G = \mathrm{diag}(-1, 1, \dots, 1)$ is `minkowskiMatrix d`, and the scalar factor $f = -A_{00}$ is unique.

### Cancellation of $\kappa$ and pointwise proportionality (`jacobson_pointwise`)

Given `HorizonThermo d`, substituting `heat_flux`, `unruh_temp`, and `raychaudhuri_area` into `clausius` gives, for every null $k$,

$$\kappa c \, (k^\top T k) = \frac{\hbar \kappa}{2\pi} \cdot \eta \cdot c \, (k^\top R k).$$

Since $\kappa$, $\hbar$, $\eta$ and $c$ are positive, cancelling the boost parameter and the shared pencil weight gives

$$k^\top \left(\frac{2\pi}{\hbar \eta} T - R\right) k = 0 \qquad \forall\, k \text{ null}.$$

Symmetry of $T$ and $R$ (`T_symm`, `R_symm`) makes $\alpha T - R$ symmetric, where $\alpha = 2\pi / (\hbar \eta)$ is `couplingConstant ħ η`. Applying `symm_eq_smul_minkowski_of_null_vanish` yields a unique $f \in \mathbb{R}$ with $\alpha T = R + f G$. Then `couplingConstant_eq_eight_pi_newtonG` rewrites $\alpha = 8\pi G_N$ with `newtonG ħ η = 1 / (4 * ħ * η)`, yielding `jacobson_pointwise_standard`.

### Bianchi determination and the converse (`bianchi_determines_scalar`, `clausius_iff_einstein`)

Over a region $M$ with a `SpacetimeHorizonField M d` extending `SpacetimeDiffGeom M d` and Clausius balance at each point, `jacobson_pointwise` produces a scalar field $f : M \to \mathbb{R}$ satisfying $\alpha T(x) = R(x) + f(x) G$. Taking the linear divergence `div` and applying:

- `div_T_eq_zero`: $\mathrm{div}\, T = 0$,
- `contracted_bianchi`: $\mathrm{div}\, R = \frac{1}{2} d(\mathrm{tr}_G R)$,
- `div_scalar_metric`: $\mathrm{div}(f G) = df$,

gives $d\left(f + \frac{1}{2} \mathrm{tr}_G R\right) = 0$. By `connected_const`, there exists a constant $\Lambda \in \mathbb{R}$ such that $f(x) = -\frac{1}{2} \mathrm{tr}_G R(x) + \Lambda$ for all $x \in M$ (`bianchi_determines_scalar`). Substituting back gives Einstein's equation (`einstein_of_proportional_and_bianchi`, `jacobson_einstein_equation`, `jacobson_einstein_equation_standard`):

$$R(x) - \frac{1}{2} (\mathrm{tr}_G R(x)) G + \Lambda G = \frac{2\pi}{\hbar \eta} T(x).$$

Conversely, if Einstein's equation holds for any $\Lambda \in \mathbb{R}$, contracting both sides with any null vector $k$ kills the metric terms because $k^\top G k = 0$, leaving $\alpha (k^\top T k) = k^\top R k$. Restoring $\kappa c$ using `heat_flux`, `unruh_temp`, and `raychaudhuri_area` recovers $\delta Q(k) = T_U \eta \, \delta A(k)$ (`clausius_of_proportional_plus_metric`, `clausius_of_einstein_pointwise`, `clausius_of_einstein_field`). Together, `clausius_iff_einstein` and `clausius_iff_einstein_standard` establish the equivalence $\text{Clausius} \iff \text{Einstein}$ for the supplied horizon field in dimension $d \ge 3$.

---

## Entanglement equilibrium (2016)

`Unification/EntanglementEquilibrium.lean` formalises the stationarity and divergence steps of Jacobson's 2016 argument. The 1995 derivation probes a local Rindler horizon with null generators. The 2016 derivation probes a small geodesic ball in every rest frame. The Minkowski matrix is `Jacobson.minkowskiMatrix`, signature $(-,+,\dots,+)$. [Ted Jacobson, *Entanglement Equilibrium and the Einstein Equation*, Phys. Rev. Lett. **116**, 201101 (2016)](https://doi.org/10.1103/PhysRevLett.116.201101)

Here $d$ is the spacetime dimension, with $d-1$ spatial coordinates. The stationarity theorem uses three inputs, each supplied as a field of `BallVariation` or as a theorem hypothesis.

1. **First-order stationarity.** For the fixed-volume variation, $\delta S_{\mathrm{area}} + \delta S_{\mathrm{matter}} = 0$ for every ball rest frame, with $\delta S_{\mathrm{area}} = \eta\,\delta A$ and $\eta > 0$.
2. **The area-deficit formula.** At fixed volume, relative to a maximally symmetric reference of curvature scale $\lambda$ (`referenceCurvature`), the leading area change of a ball of radius $\ell$ is
   $$\delta A = -\frac{\Omega_{d-2}\,\ell^{d}}{d^{2}-1}\,(G_{ab} + \lambda g_{ab})\,u^{a}u^{b},$$
   which is eq. (22) of arXiv:1505.04753v4. The reference Einstein tensor is $-\lambda g_{ab}$. The Minkowski reference is $\lambda = 0$, and then the formula is eq. (7). $\Omega_{d-2} = 2\pi^{(d-1)/2}/\Gamma((d-1)/2)$ is the area of the unit $(d-2)$-sphere (`unitSphereArea (d - 1)`). This is `area_deficit`, with coefficient `areaDeficitCoefficient`. Terms of order $\ell^{d+2}$ are not part of the identity.
3. **The modular Hamiltonian of the ball.** $\delta S_{\mathrm{matter}} = (2\pi/\hbar)\,\delta\langle K\rangle$, and in the same small-ball weight
   $$\delta\langle K\rangle = \frac{\Omega_{d-2}\,\ell^{d}}{d^{2}-1}\bigl(T_{ab}u^{a}u^{b} + X\bigr).$$
   For a conformal field, $X = 0$ and $\delta\langle K\rangle$ is proportional to $T_{ab}u^{a}u^{b}$. The scalar $X$ is Jacobson's nonconformal correction. It is independent of the rest frame and may vary from ball to ball. Because $g_{ab}u^{a}u^{b} = -1$, adding $X$ to $T_{ab}u^{a}u^{b}$ produces $+(2\pi/(\hbar\eta)) X\, g_{ab}$ on the left of the stationarity relation. Printed (24) places $\delta X\, g_{ab}$ on the right. The Lean statement follows (23).

### The timelike lemma

A ball rest frame is a future unit timelike vector: $u^\top G u = -1$ and $u^0 > 0$ (`IsRestFrame`). Jacobson requires the variation in every such frame.

In $d$-dimensional Minkowski spacetime, a symmetric matrix $M$ with $u^\top M u = 0$ on every future unit timelike vector is zero (`symm_eq_zero_of_restFrame_vanish`). The unit-timelike formulation for both sheets follows in `symm_eq_zero_of_timelike_vanish`. The proof uses $e_0$, $(5/4)e_0 \pm (3/4)e_i$, and $3e_0 + 2e_i + 2e_j$ to recover the time, mixed and spatial entries. For $d \ge 2$, `exists_nonzero_symm_vanishing_on_one_restFrame` asserts that a nonzero symmetric matrix and a rest frame with zero contraction exist. Its proof uses the projector onto $e_1$, with $M_{11}=1$, and the rest frame $e_0$.

### The equation

`ball_contraction_of_stationarity` cancels the positive factor $\Omega_{d-2}\ell^d/(d^2-1)$ for one stationary ball at $\ell > 0$ and one rest frame $u$. With $\alpha = 2\pi/(\hbar\eta) = 8\pi G_N$ and $G_N = 1/(4\hbar\eta)$, it yields $(G_{ab}-\alpha T_{ab})u^a u^b = \lambda+\alpha X$. When the same tensor data and coefficient apply in every rest frame, `einstein_of_restFrame_contractions` uses $g(u,u)=-1$ and the timelike lemma to recover the tensor equation. For `BallVariation`, `entanglement_equilibrium_einstein` gives
$$G_{ab} + \lambda g_{ab} + \frac{2\pi}{\hbar\eta}\, X\, g_{ab} = \frac{2\pi}{\hbar\eta}\, T_{ab}.$$
This is the tensor form of (23). The equilibrium condition fixes $\lambda$ for this ball, given its $G_{ab}$, $T_{ab}$ and $X$. The converse and equivalence for this relation are `entanglement_equilibrium_of_einstein` and `entanglement_equilibrium_iff_einstein`.

For the Minkowski reference $\lambda = 0$, `entanglement_equilibrium_minkowski` is
$$G_{ab} + \frac{2\pi}{\hbar\eta}\, X\, g_{ab} = \frac{2\pi}{\hbar\eta}\, T_{ab}.$$
For conformal matter, $X = 0$, and `conformal_entanglement_equilibrium_einstein` gives $G_{ab} + \lambda g_{ab} = 8\pi G_N T_{ab}$ at the ball centre. Setting the reference to Minkowski gives $G_{ab} = 8\pi G_N T_{ab}$ (`conformal_entanglement_equilibrium_minkowski`).

### From small balls to the chart equation

`SmallBallStationarityOn` supplies a Lorentz frame at every chart point, symmetric stress, and a coefficient $c(p,u,\ell)$. For every centre $p$ and future unit timelike vector $u$, it assumes that $c(p,u,\ell)$ tends to the same finite $L(p)$ and that the residual $(G_{ab}(p)-\alpha T_{ab}(p))u^a u^b - c(p,u,\ell)$ tends to zero as $\ell\to0^+$. The coefficient can depend on radius before the limit. For example, $c(p,u,\ell)=L(p)+\ell$ converges to $L(p)$ even with that dependence. Jacobson requires the $\Lambda$ in (26) to be independent of $\ell$. [Jacobson, §V, equations (23)–(26)](https://arxiv.org/pdf/1505.04753v4#page=4)

For the supplied Lorentz frame, the two limit inputs are jointly equivalent to the contracted field equation $(G_{ab}(p)-\alpha T_{ab}(p))u^a u^b=L(p)$ in every rest frame. Uniqueness of the residual's limit gives the contraction. Conversely, $c(p,u,\ell)=L(p)$ makes the coefficient constant and the residual identically zero. The structure requires no link between this witness and a ball's entropy variation.

For exact first-order `BallVariation` data at a positive radius, `ball_contraction_of_stationarity` gives a zero residual with $c=\lambda+\alpha X$ when the tensors and coupling agree with the chart data. For a physical family of balls, supplying the residual limit would require control of the error after division by the area factor. For conformal matter the effective coefficient is $\lambda$. With the sign convention in printed (24)–(25) it is $\lambda-\alpha\,\delta X$.

The substantive step from the limit inputs to the tensor equation is polarisation. `einstein_of_small_ball_limit` applies the timelike lemma to the contractions in all rest frames. `chart_equation_of_small_ball_limit` expresses the resulting identity as $G_{ab}+f g_{ab}=\alpha T_{ab}$ in chart coordinates, using the smooth trace $f=\tfrac{1}{d}g^{ab}(\alpha T_{ab}-G_{ab})$ and proving $f(p)=L(p)$.

### Constancy across spacetime points

`CosmologicalFieldOn` takes the pointwise field equation on an open chart and has named fields for contracted Bianchi, $\nabla^a G_{ab} = 0$, and stress-energy conservation, $\nabla^a T_{ab} = 0$. Contracted Bianchi is an input on general charts. At a normal point, `cosmologicalTerm_partial_eq_stress_divergence_normal` takes it from `Curvature.einsteinTrace_divergence_zero_normal`. `div_scalar_metric` uses coordinate Levi-Civita metric compatibility (`Geometry.firstKind_add_swap`) and $g^{ia}g_{ab}=\delta^i_b$ to prove
$$\nabla^a(f g_{ab}) = g^{ia}\bigl((\partial_i f)g_{ab} + f\nabla_i g_{ab}\bigr) = \partial_b f.$$
Taking the divergence and using Bianchi leaves $\partial_b f = \alpha\,\nabla^a T_{ab}$. Conservation sets the right-hand side to zero in `cosmologicalTerm_partial_eq_zero`. In flat spacetime any smooth nonconstant $f$ and $T_{ab} = f g_{ab}/\alpha$ for $\alpha \ne 0$ satisfy the field equation and Bianchi, with $\nabla^a T_{ab} = (\partial_b f)/\alpha$.

`cosmologicalTerm_constant_on_chart_of_small_ball_limit` combines the derived chart equation with contracted Bianchi and stress-energy conservation to prove that $L$ is constant on each connected open chart domain. `cosmologicalTerm_constant_on_spacetime` gives one constant across spacetime points when the charts represent the same field. The small-radius convergence above remains a separate input. [Jacobson, §V, immediately after (26)](https://arxiv.org/pdf/1505.04753v4#page=4)

At the chosen radius, `referenceCurvature_constant_of_constant_variation` gives constancy of $\lambda$ across points if the combination $\lambda + \alpha X$ and the correction $X$ are both constant across points. Conformal matter satisfies the latter condition with $X = 0$.

### Comparison with 1995

`couplingConstant` and `newtonG` are the same formulae as `Jacobson.couplingConstant` and `Jacobson.newtonG` (`couplingConstant_eq_jacobson`, `newtonG_eq_jacobson`). `eight_pi_newtonG_eq_jacobson_coupling` is $8\pi G_N = 2\pi/(\hbar\eta)$. `entanglement_matches_jacobson` unfolds the Einstein tensor and rewrites the coupling for a supplied scalar $\Lambda$. This puts
$$G_{ab} + \Lambda g_{ab} = 8\pi G_N T_{ab}$$
in the 1995 form
$$R_{ab} - \tfrac12(\mathrm{tr}_G R)\,g_{ab} + \Lambda g_{ab} = \frac{2\pi}{\hbar\eta} T_{ab}.$$
The two derivations use the same $G_N$.

### The exchange route: gravity without registration

`Unification/RegistrationHeat/CutEntropy.lean` and `Unification/RegistrationHeat/CutEquilibrium.lean` instantiate `BallVariation` from a finite exchange: sites joined by links, each link a pure two-party state, the whole the tensor product of the links. Details and the comparison with the registration route are in [REGISTRATION_HEAT.md, section Z](REGISTRATION_HEAT.md#z-gravity-without-registration-the-entropy-of-a-cut-of-the-exchange).

| `BallVariation` input | Exchange route | Status |
| --- | --- | --- |
| $\delta S_{\mathrm{area}} = \eta\,\delta A$, $\eta > 0$ | The entropy of a cut is the sum of the cut links' entanglement (`ExchangeGraph.cut_entropy`), $E\times$ links for uniform links (`cut_entropy_uniform`), $\log\lvert S\rvert\times$ links for maximally entangled links (`cut_entropy_maxEnt`). With area $a$ per link, $\eta = E/a$ (`area_law`, `deltaS_area_eq`). | Theorem. The link state and uniformity are fields of `ExchangeBall`. |
| $\delta S_{\mathrm{matter}} = (2\pi/\hbar)\,\delta\langle K\rangle$ | The first-order derivative of the region's entropy along any line of states (`matter_hasDerivAt`, `deltaS_matter_eq`), from the finite first law (`EntropyFirstLaw.first_law`) under `ModularIsBoost`. The change need not be registered. | Theorem for a faithful finite-dimensional state. |
| Small-ball weight of $\delta\langle K\rangle$ (CHM) | `BallModularEnergy` | Named hypothesis. |
| Area deficit | `ExactLinkDeficit` (link gain $\times a$ equals the formula) or `LinkDeficit τ` (to within $\tau$). For the slices of constant curvature the geometry is proved: $\lvert\delta A + (4\pi\ell^4/15)\,3K\rvert \le (6\pi/5)K^2\ell^6$ at fixed volume (`SmallBall.area_deficit_bound`, limit `tendsto_area_deficit`), $G_{ab}u^au^b = 3K$ in every rest frame at a maximally symmetric centre (`SymmetricCentre.einstein_restFrame`), and `linkDeficit_of_spheres` derives `LinkDeficit` from `SpheresCounted` (each geodesic sphere's crossing links number its area over $a$, to within $\tau/a$). Capstones `einstein_symmetric` (vacuum energy only, `einstein_symmetric_vacuum`) and `time_time_within_links`. [REGISTRATION_HEAT.md, section AE](REGISTRATION_HEAT.md#ae-the-area-deficit-of-a-small-ball-proved-for-constant-curvature-slices). With matter, one frame: `LinkHamiltonian.G00_of_slice` computes $G(e_0, e_0) = \tfrac12 R[h] = 3K$ for the static metric $-N^2dt^2 + e^{2V}\delta$ with $R[h] = 6K$ (discharging the comparison in `time_time_within_links`, `time_time_static`); `hamiltonian_from_links` gives the Hamiltonian constraint $\lvert R[h] - 2\alpha\rho - 2(3K' + \alpha X)\rvert \le 2\,\mathrm{tol}/\mathrm{coef}$ from the static frame's sphere counts; in the Einstein static universe with dust `esu_time_time` and `esu_link_lambda` fix $3K' + 8\pi G_N X$ to the exact $\Lambda = 1/a^2$, and boosted frames are not constant-curvature balls (`esu_boosted_counts`). [Section AK](REGISTRATION_HEAT.md#ak-the-timetime-equation-from-link-counts-with-matter). Every rest frame, with matter: the slice orthogonal to $u$ with no extrinsic curvature at the point has $R[h_u] = 2G(u,u)$ (`GaussPoint.gauss_scalar`), and its fixed-volume deficit at order $\ell^4$ is $(4\pi\ell^4/15)R[h_u]/2$ with only the scalar entering (`NormalJet.only_scalar`, `jet_deficit`). With each frame's links counting its own slice, ten frames with $u^0 \le 3$ give every entry of $G_{ab} + (3K' + 8\pi G_N X)g_{ab} - 8\pi G_N T_{ab}$ to within $8\,\mathrm{tol}/\mathrm{coef}$ (`BoostedDeficit.einstein_within_window`); `SecondOrderCounted` in every frame gives `LinkDeficit` and the exact equation (`einstein_every_slice`; Einstein static universe: $8\pi G_N\rho_0 = 2/a^2$, $\Lambda = 1/a^2$, `esu_every_slice`). The slices' curvatures are bounded over all frames iff $G \propto g$ (`slice_window_bounded_iff`): with matter, exactness uses frames outside the small-ball window. [Section AN](REGISTRATION_HEAT.md#an-the-link-deficit-in-every-rest-frame). | Named hypothesis in general; theorem for constant-curvature slices given `SpheresCounted`; in the static frame with matter (Einstein static universe), theorem given the static frame's sphere counts; in every frame with matter at second order, theorem given each frame's own slice counts (`SliceCountedIn`, within the window) or `SecondOrderCounted` (exact). |
| Stationarity | `Equilibrium`: $\delta S_{\mathrm{area}} + \delta S_{\mathrm{matter}} = 0$ in every rest frame. `stationary_iff` proves it is fixed total modular energy; `max_entropy_at_fixed_modEnergy` proves the state maximises entropy at fixed modular energy. It is not derived from the state being thermal for its own flow. For variations that are reversible changes inside the ball (`CutStationarity.ReversibleInside`) it is a theorem (`reversible_inside_stationary`, `equilibrium_iff_no_link_gain`), but those variations carry no matter: $\delta\langle K\rangle = 0$ and, with the CHM input, $T_{ab} = X g_{ab}$ (`reversible_inside_forces_vacuum`). Variations that carry matter change the matter's spectrum and must cross the cut; for them stationarity is the crossing balance $E\cdot(\text{link gain}) = -\delta S_{\mathrm{crossing}}$. Finite whole-link moves balance exactly (`finite_equilibrium`, `witness_exact`), but a finite matter sector cannot carry the boosted stress (`finite_charge_forces_vacuum`). | Theorem for reversible changes inside the ball (vacuum only); named hypothesis for variations carrying matter. See [section AD](REGISTRATION_HEAT.md#ad-stationarity-locking-energy-inside-a-region-cannot-change-its-entanglement-with-the-outside). |
| Stationarity, whole links (section AH) | For product-to-product reversible changes of the ball, `UnboundedModes.WholeLinkBall.whole_link_equation` replaces `Equilibrium`: $E\,k = (2\pi/\hbar)\Delta\langle B\rangle - D(\sigma_u\Vert\rho)$ exactly, $k$ the links lost, under `SectorIsArea` (the link sector's entropy change is $E$ times the link gain). With `LinkDeficit τ` and a finite `BallModularEnergy`, `einstein_remainder`: $\lvert(G_{ab}+\lambda g_{ab})u^a u^b - 8\pi G_N(T_{ab}u^a u^b + X)\rvert \le (\tau + 4\hbar G_N D)/\mathrm{coef}$. The prime cuts carry any bounded set of frames (`capacity_cut`, `carries_frames`: charge $\ge (N/2)\sum_{p\in S}\log p$, $N \propto \gamma^2$), but on the cold side $D$ does not vanish: $\beta_1 D \ge (\beta-\beta_1)\Delta S - \beta\ln\zeta(\beta_1)$ uniformly in $N, S$ (`prime_cold_obstruction`), and at $\beta = 2\pi$, $D \ge \Delta S/3$ once one qubit link moves (`two_pi_third`). | Theorem with remainder under `SectorIsArea`; the remainder's vanishing is an obstruction for one prime system at $\beta > 1$ and NOT SHOWN for many systems or $\beta \le 1$. See [section AH](REGISTRATION_HEAT.md#ah-unboundedly-many-modes-the-whole-link-equation-with-its-remainder). |
| Remainder and unit (section AL) | `HotSide`: `BallModularEnergy`'s coefficient is $\int_{\mathrm{ball}}\zeta^t\,dV$ for the ball's conformal Killing field at unit surface gravity (`coef_eq_integral`), which fixes the unit: the matter's inverse temperature in the ball's flow is $\beta(\ell) = 2\pi\varepsilon_0\ell/((d+1)\hbar)$ (`ball_unit`), so a ball smaller than $\ell_1 = (d+1)\hbar/(2\pi\varepsilon_0)$ has its matter on the hot side (`hot_iff_small`). There $\ln Z$ and the heat capacity grow as $\sum_{p\in S}1/p$ (`logPartition_bounded_iff`: bounded iff $\beta > 1$), and every signal is moved with $D \le rQ$ (`hot_side_room`), with exactly $k$ whole links $D = Q - Ek \le rQ + E$ (`hot_side_whole_links`); $M$ independent systems do the same at any $\beta$ (`many_systems`). Relative error of the time–time equation $\le E/Q + r$ (`einstein_relative`). The hot side and whole links meet iff the first-fold ball holds $\ge K\ln 2$ quanta $\varepsilon_0$ (`window_quanta`, `small_ball_hot_side`). | Theorem under `SectorIsArea`, `LinkDeficit`, `BallModularEnergy`; the window is open for ordinary matter only if $\varepsilon_0 \lesssim (q(\hbar c)^3)^{1/4}$ (COMPUTATION). See [section AL](REGISTRATION_HEAT.md#al-a-small-balls-matter-is-on-the-hot-side). |
| Stationarity, untruncated ladder (section AM) | `InfiniteLadder`: states diagonal in the ladder basis, no truncation. One untruncated mode carries the boost charge of every rest frame (`every_frame`; dust, which no finite sector carries, `ladder_carries_dust`), so AD's `finite_charge_forces_vacuum` has no analogue. The whole-link equation and its remainder hold with the matter a ladder (`LadderLinkBall.whole_link_equation`, `einstein_remainder`). But the remainder is almost all of the signal: one mode's entropy is at most $\log(2 + \langle n\rangle) + 1$ (`entropy_le_log`), so $D \ge Q - \log(2 + \bar n + Q/x) - 1$ and $D/Q \to 1$ (`remainder_ge`, `remainder_ratio_tendsto`); the same for any fixed number of modes (`entropy_le_log_modes`). Then $G_{ab} + \lambda g_{ab} \propto g_{ab}$ (`one_mode_curvature_vacuum`, `modes_curvature_vacuum`). Independently, a finite link sector caps the links lost at $S(\rho_L)/E$ in every frame, and $G_{ab} + \lambda g_{ab} \propto g_{ab}$ whatever the matter (`curvature_vacuum_finite_links`, for AH's `WholeLinkBall` too). | Theorem: the matter-side wall is removed for diagonal states; the curvature side is vacuum under `SectorIsArea` and `LinkDeficit τ` for a finite link sector or finitely many matter modes. A field's worth of modes and an unbounded link sector: NOT SHOWN. See [section AM](REGISTRATION_HEAT.md#am-the-untruncated-ladder-one-object-for-every-rest-frame). |
| Link sector and area (section AP) | `SectorArea`: in an explicit swap of $k$ maximally mixed link ends with a matter subsystem, $\Delta S_{\rm links} = -kE + S(\rho_P)$, so `SectorIsArea` holds iff the swapped-in state is pure (`swap_sectorIsArea_iff`); the outside partners end entangled with the matter (`outsideAfter_marginals`). For every product-to-product change $E\,k_{\rm eff} = Q - D$ with $k_{\rm eff} = -\Delta S_{\rm links}/E$ and no hypothesis (`kEff_equation`); `SectorIsArea` reduces to `SectorDeficit τ` (the deficit is $a\,k_{\rm eff}$), implied by `SectorIsArea` + `LinkDeficit τ`; no whole-link rounding, so AL's $E/Q$ term goes (`einstein_relative_eff`). Correlated end states: $E\,k_{\rm eff} = Q - D - I$, $I \ge 0$ (`mutualInfo_nonneg`, subadditivity for faithful marginals), one-sided remainder (`einstein_signed`). If the area were the boundary's total entanglement the geometry would not see matter (`readingB_no_gravity`). | Theorem; `SectorDeficit τ` is the named hypothesis left. See [section AP](REGISTRATION_HEAT.md#ap-when-a-links-entanglement-moves-into-matter). |
| How entangled is a link (section AO) | `WeakLinks`: with the link entanglement $E$ free the window is open iff $E \le qV(\ell_1)/(K\varepsilon_0)$ (`window_iff_le`), so for every density there is $E_0 > 0$ below which the time–time equation holds to any accuracy in a hot-side ball (`weak_links_accuracy`); links per Planck area $1/(4E)$ (`links_per_planck_area`). A qubit link with Schmidt weights $(1-\lambda,\lambda)$: entropy $h(\lambda)$, forced $\ln 2$, information $\ln 2 - h(\lambda)$, capacity $\beta\lambda + \ln(1+e^{-\beta})$; $G_{\text{capacity}}/G_{\text{entropy}} = S/(S + D(\sigma\|\rho_\beta))$ (`newtonG_ratio`), $h(\lambda)/\ln 2$ at the unfolded reference (`newtonG_ratio_unfolded`). Maximal entanglement: $\varepsilon_0^4 \le 125\,q(\hbar c)^3/(6\pi^2 K\ln n)$ (`window_max_entangled`). Averaged fractional links: $\bar D \ge E\sum_i p_i\,\mathrm{fract}(Q_i/E)$ (`mean_remainder_ge_fract`). | Theorem; with folds 1–2's unfolded reference at the horizon, one Newton constant forces $E = \ln n$ and AL's conflict stands (READING M); weak links need the horizon's capacity measured from the cut's own state (READING W). See [section AO](REGISTRATION_HEAT.md#ao-how-entangled-is-a-link). |
| Stationarity, the integers (section AR) | `IntegerLadder`: the ladder's levels are the whole prime system's configurations, `n` with energy $\log n$ (density of levels $e^E$). A state exists iff $\beta > 1$ (`partitionSummable_iff`); $\langle H\rangle_\beta, S_\beta \to \infty$ as $\beta \to 1^+$. Against a reference at $\beta_0 > 1$: every charge is moved with $D \le (1 - 1/\beta_0)Q + c(\beta_0)$ (`hagedorn_upper`), no state does better than $D \ge (1 - \beta'/\beta_0)Q - \log\zeta(\beta')$ (`remainder_ge`), so $D/Q \to 1 - 1/\beta_0$ (`ratio_tendsto`) and a uniform relative remainder $r$ needs $\beta_0 \le 1/(1-r)$ (`fraction_iff`). One integer ladder carries every rest frame with that relative remainder (`every_frame_int`); per frame $\lvert(G_{ab}+\lambda g_{ab})u^au^b - (1-c')8\pi G_N(T_{ab}u^au^b + X)\rvert \le (\tau + 4\hbar G_N\lvert D_u - c'Q_u\rvert)/\mathrm{coef}$ (`einstein_rescaled`), and at large signal the coupling is $G_N/\beta_0$ (`coupling_tendsto`, `coupling_limsup`). In AL's ball $1/\beta(\ell) = \ell_1/\ell$ (`inv_ballBeta`). A finite link sector with entropy-linear matter forces $T_{ab} \propto g_{ab}$ (`int_ball_stress_vacuum`); the ten-frame window carries the rescaled coupling (`window_rescaled`). | Theorem; the running coupling $G_N\ell_1/\ell$ for one ladder per ball is a CONFLICT, reconciled if the signal is shared among many independent systems (NOT SHOWN for the integer ladder). See [section AR](REGISTRATION_HEAT.md#ar-the-integers-at-the-first-fold-entropy-linear-in-the-charge). |

`toBallVariation` assembles the data, `newtonG_eq` gives $G_N = a/(4\hbar E)$, and `einstein_without_registration` is the 2016 equation. Link counts are integers. `exact_link_deficit_forces_metric` proves that an exact integer deficit in every rest frame forces $G_{ab} + \lambda g_{ab} \propto g_{ab}$, and with `Equilibrium` the stress is a multiple of the metric (`exact_link_deficit_stress`): exact counting leaves vacuum energy only. With the deficit held to within $\tau$ (one link: $\tau = a$), `einstein_within_links` gives the field equation exactly, $G_{ab} + \Lambda g_{ab} = 8\pi G_N T_{ab}$, with $\lvert\Lambda - (\lambda + 8\pi G_N X)\rvert \le \tau/\mathrm{coef}$. The count's error goes into the cosmological term, not into the tensor equation. The proof uses rest frames boosted without bound (`symm_eq_smul_of_restFrame_bounded`).

Compared with the 1995 route read as a horizon record, this route uses no `NoInterior`, `CrossedAreLost`, `LinkMetric`, `EnergyIsTickCost` or balance of registrations. It keeps three inputs: the area deficit in link counts, the CHM modular generator with $2\pi$ (`ModularIsBoost`), and stationarity. Section AD proves stationarity for reversible changes inside the ball and proves that those changes carry only vacuum energy; the stationarity that carries matter is a statement about exchange across the cut. Section AH replaces stationarity, for whole links moved into the matter, by an exact equation whose remainder is the matter's relative entropy; the remainder is small only for a matter sector whose heat capacity is large against one link's entanglement, which one prime system on the cold side is not. Section AM takes the matter to the untruncated ladder: one mode then carries every rest frame's charge, but with one ball for all frames two walls remain, a link sector of finite capacity and a matter sector whose entropy grows only logarithmically in its charge; either forces $G_{ab} + \lambda g_{ab} \propto g_{ab}$. Section AR takes the whole prime system as the matter: its entropy is linear in its charge, the remainder is the fraction $1 - 1/\beta_0$ of the signal, and the coupling becomes $G_N/\beta_0$, equal to $G_N$ only with the reference at the first fold.

---

## 3. What `Unification/Geometry.lean` proves from the metric

In `Jacobson.lean`, three differential-geometric facts appear as structure fields: symmetry of the Ricci tensor (`HorizonGeometry.R_symm`), first-order Raychaudhuri focusing (`HorizonGeometry.raychaudhuri_area`), and the contracted second Bianchi identity (`SpacetimeDiffGeom.contracted_bianchi`). `Unification/Geometry.lean` derives all three from a smooth symmetric nondegenerate metric $g_{ab}$ on a coordinate domain $\mathbb{R}^d$, using normal frames for contracted Bianchi and an equilibrium congruence for focusing.

### Smooth coordinate calculus and curvature

- **Smooth ring and inverse metric.** `smoothRing d` is the subring of $C^\infty(\mathbb{R}^d, \mathbb{R})$ functions, with coordinate partial derivative `D i` satisfying the Leibniz rule (`D_mul`) and symmetry of mixed partials (`D_comm`, proved from Mathlib's `ContDiffAt.isSymmSndFDerivAt`). Given smooth symmetric components $g(p)$ with $\det g(p) \neq 0$ everywhere, `Metric.ofComponents` constructs the smooth inverse metric $g^{ab}$ directly inside `Matrix (Fin d) (Fin d) (Scalar d)` and proves `inverse_derivative`: $\partial_i g^{-1} = -g^{-1} (\partial_i g) g^{-1}$.
- **Christoffel symbols and Riemann curvature.** `firstKind` defines $\Gamma_{abc} = \frac{1}{2}(\partial_b g_{ac} + \partial_c g_{ab} - \partial_a g_{bc})$, `gamma` defines $\Gamma^a{}_{bc} = g^{ae}\Gamma_{ebc}$, `riemann` defines $R^a{}_{bct}$, `ricci` defines $R_{bt} = \sum_a R^a{}_{bat}$, and `scalarCurvature` defines $R = g^{ab} R_{ab}$. Without assuming normal coordinates or a specific signature, `Geometry.lean` proves torsion-freeness (`gamma_symm`), antisymmetry in the last two indices (`riemann_skew`), the algebraic first Bianchi identity (`first_bianchi`), vanishing of the connection-curvature trace (`traceGamma_eq`, `traceGamma_closed`, `curvature_trace_zero`), and symmetry of the Ricci tensor (`ricci_symmetric`, `ricci_at_symmetric`).

### Contracted Bianchi in normal coordinates

A normal Lorentz frame at $p \in \mathbb{R}^d$ (`NormalAt m p`) has $g_{ab}(p) = \eta_{ab}$ and $\partial_i g_{ab}(p) = 0$. From this alone, `Geometry.lean` proves:

- $g^{ab}(p) = \eta^{ab}$ (`NormalAt.inverse_at`), $\partial_i g^{ab}(p) = 0$ (`inverse_partial_zero`), and $\Gamma_{abc}(p) = \Gamma^a{}_{bc}(p) = 0$ (`firstKind_zero`, `gamma_zero`).
- The Levi-Civita divergence `divTensor` simplifies at $p$ to $\sum_a \mathrm{sign}(a)\, \partial_a A_{ab}(p)$ (`div_normal`), and $\partial_b R(p) = \sum_a \mathrm{sign}(a)\, \partial_b R_{aa}(p)$ (`scalar_partial_normal`).
- Expanding the third-order metric derivatives in `ricci_partial_normal`, the pure algebraic identity `jet_cancellation` pairs the summed indices so that third derivatives cancel identically, yielding:
  - `contracted_bianchi_normal`: $\mathrm{div}(R)_b(p) = \frac{1}{2} \partial_b (\mathrm{scalarCurvature})(p)$,
  - `einstein_divergence_zero`: $\mathrm{div}(G_{\mathrm{Ein}})_b(p) = 0$ for `einsteinTensor m`.

### Raychaudhuri focusing from an equilibrium null congruence

For a smooth vector field $k$ on $\mathbb{R}^d$, `deformation m k` is the covariant velocity gradient $B^a{}_i = \nabla_i k^a$, `acceleration m k` is $k^i \nabla_i k^a$, and `expansion m k` is $\theta = \mathrm{tr}(B)$. In a normal frame at $p$:

- Commuting partial derivatives yields `deformation_commutator`, and tracing the differentiated geodesic equation gives the exact transport identity `expansion_transport`:

$$\sum_a \partial_a (k^i \nabla_i k^a)(p) = (k \cdot \nabla \theta)(p) + \mathrm{tr}(B(p)^2) + k(p)^\top R(p) k(p).$$

- An equilibrium local horizon pencil (`Equilibrium m p u`) supplies a smooth congruence $k$ with $k(p) = u \neq 0$, null on a neighbourhood of $p$ (`null_near`), affinely geodesic on a neighbourhood of $p$ (`geodesic`), and with vanishing induced optical endomorphism on the screen $u^\perp / \langle u \rangle$ (`screen_zero`: zero expansion, shear, and twist at $p$).
- Differentiating `null_near` forces $\mathrm{im}(B(p)) \subseteq u^\perp$ (`deformation_perpendicular`). Combining this with `screen_zero` ($B(p)(u^\perp) \subseteq \langle u \rangle$) and the geodesic equation ($B(p) u = 0$) proves nilpotency along the flag $V \to u^\perp \to \langle u \rangle \to 0$: $B(p)^3 = 0$ (`optical_cube_zero`).
- Because $B(p)$ and $B(p)^2$ are nilpotent, $\theta(p) = \mathrm{tr}(B(p)) = 0$ (`expansion_zero`) and $\mathrm{tr}(B(p)^2) = 0$. Substituting into `expansion_transport` proves Raychaudhuri focusing at equilibrium (`raychaudhuri_focusing`):

$$(k \cdot \nabla \theta)(p) = -u^\top R(p) u.$$

- Along any integral curve $\gamma(t)$ with $\gamma(t) = p$ and $\gamma'(t) = u$, `affine_expansion_derivative` gives $\frac{d}{dt}(\theta \circ \gamma)(t) = -u^\top R(p) u$, and for any transverse area element obeying $A' = \theta A$ near $p$, `area_second_derivative` proves $A''(t) = -(u^\top R(p) u) A(t)$.
- Defining the first-order past-horizon area coefficient `areaCoefficient m p c generators u := -c * (k · ∇θ)(p)`, `raychaudhuri_area` proves `areaCoefficient = c * (u ⬝ R u)`, and `integrated_linearized_area` verifies that integrating the first-order Taylor expansion $\theta(0) + t \theta'(0)$ over $[-L, 0]$ gives exact weight $c = L^2 / 2$.

### Discharging `Jacobson.lean` via `einstein_of_coordinate_pencils`

`Geometry.Region M d` equips each point $x \in M$ with a metric and a normal point (`Frames`), a stress-energy field $T$, and global linear `div` / `extDeriv` operators identified in each frame on Ricci and its trace, respectively (`div_in_frame`, `dtrace_in_frame`), together with stress-energy conservation (`conserved`), metric compatibility (`div_scalar_metric`), and connectedness (`connected_const`).

- `region_contracted_bianchi` discharges `SpacetimeDiffGeom.contracted_bianchi` pointwise from `contracted_bianchi_normal`, producing `Region.toDiffGeom : SpacetimeDiffGeom M d`.
- `Geometry.Pencils s` supplies the physical horizon data ($\eta$, $\hbar$, $c$, $\kappa$, `T_symm`, `generators`, `heat_flux`, `unruh_temp`). `Pencils.horizon` constructs `Jacobson.HorizonGeometry d` by discharging `R_symm` with `ricci_at_symmetric` and `raychaudhuri_area` with `Geometry.raychaudhuri_area`.
- `Pencils.toHorizonField` assembles `Jacobson.SpacetimeHorizonField M d`. Given `Region`, `Pencils`, $d \ge 3$, and `Clausius.balance`, `einstein_of_coordinate_pencils` applies `Jacobson.jacobson_einstein_equation` to obtain a constant $\Lambda$ and Einstein's equation.
- `flat_clausius` witnesses the interface in flat Minkowski space with constant metric-proportional stress, including vacuum. The global operators in `flatRegion` use base-point differences.

What remains an input to `einstein_of_coordinate_pencils` is transparent in the types of `Region`, `Pencils`, and `Clausius`:

1. Smooth coordinate metrics with a normal frame at each point (`Frames`), and the two frame-identification fields (`div_in_frame`, `dtrace_in_frame`) linking abstract global operators to local coordinate derivatives on Ricci and its trace.
2. Local stress-energy symmetry (`T_symm`) and conservation (`conserved`), metric compatibility (`div_scalar_metric`), and connectedness (`connected_const`).
3. Existence of an equilibrium null congruence (`Equilibrium`) for every null direction at every point, and restriction to the first-order area variation (`areaCoefficient`).
4. The physical thermodynamic laws: heat flux (`heat_flux`), Unruh temperature (`unruh_temp`), entropy density $\eta > 0$, and the Clausius balance (`Clausius.balance`).

---

## 4. Sign check against Jacobson (1995)

In Jacobson (1995), Eqs. (3) and (6), the local Rindler horizon is the past horizon approaching the bifurcation two-surface at affine parameter $\lambda = 0$ from negative affine parameter $\lambda < 0$:

- The approximate boost Killing vector is $\chi^a = -\kappa \lambda k^a$. The heat flux across the past horizon is

$$\delta Q = \int_{\mathcal{H}} T_{ab} \chi^a d\Sigma^b = -\kappa \int \lambda \, T_{ab} k^a k^b \, d\lambda \, dA = \kappa \left(\int (-\lambda)\, d\lambda \, dA\right) T_{ab} k^a k^b.$$

Because $\lambda < 0$ on the past horizon, the pencil weight $c = \int (-\lambda)\, d\lambda\, dA$ is positive for a pencil of positive length and transverse area. Dividing the heat flux by this weight gives $\delta Q/c = \kappa T_{kk}$.

- By `Geometry.raychaudhuri_focusing`, $d\theta/d\lambda = -R_{ab}k^ak^b$ at $\lambda=0$. With $\theta(0)=0$ (`Geometry.expansion_zero`), the linearised expansion $\theta_{\rm lin}(\lambda)=-\lambda R_{ab}k^ak^b$ is positive on the past horizon when $R_{ab}k^ak^b>0$. Integrating per unit transverse area over $[-L,0]$ gives

$$\delta A_{\rm lin} = \int_{-L}^{0} \theta_{\rm lin}(\lambda)\, d\lambda = \frac{L^2}{2} \, R_{ab} k^a k^b.$$

`Geometry.integrated_linearized_area` checks this exact integral over $[-L, 0]$ and shows it equals `areaCoefficient m p (L^2 / 2) generators u`, which `Geometry.raychaudhuri_area` evaluates to $(L^2 / 2)(u^\top R u)$.

Both $\delta Q$ and $\delta A$ carry the same positive weight $\int (-\lambda)\, d\lambda\, dA > 0$. At first order, Clausius balance gives $R_{ab}k^ak^b = +8\pi G_N T_{ab}k^ak^b$. The field-level inputs then give

$$R_{ab} - \frac{1}{2} R g_{ab} + \Lambda g_{ab} = +8\pi G_N T_{ab},$$

with the sign of attractive gravity for positive null stress ($d\theta/d\lambda<0$ at equilibrium). With matching constants and $c_{\rm light}=1$, the Bekenstein–Hawking density gives the field coupling $8\pi G$ (`BlackHole.jacobson_field_consistent_with_bh`).

---

## 5. How to check it

From the Mathlib Lean project directory (containing `lakefile.toml` and `Unification/`), with the pinned Lean 4.36.0 toolchain and Mathlib cache in place:

```bash
lake env lean Unification/Jacobson.lean
lake env lean Unification/Geometry.lean
lake build Unification.EntanglementEquilibrium
```

Each file ends with `#print axioms` commands for its theorems. Running either command prints the exact axiom set for each listed theorem, a subset of `[propext, Classical.choice, Quot.sound]` (possibly empty).

To inspect a single master theorem directly in a scratch Lean file or via stdin:

```bash
lake env lean --stdin <<'EOF'
import Unification.Geometry
#print axioms Unification.Jacobson.clausius_iff_einstein_standard
#print axioms Unification.Geometry.einstein_of_coordinate_pencils
EOF
```

To run the full repository audit (building `Whole` and `Unification`, grepping all sources for `sorry`, `admit`, `axiom`, and `native_decide`, and verifying every `#print axioms` line automatically):

```bash
./verify.sh
```

---

## 6. Relation to prior formalisations

As far as a public search found on 3 December 2026 — checking PhysLean (formerly HepLean), physlib, Mathlib, and other public Lean 4 physics repositories — no earlier machine-checked formalisation of Jacobson's 1995 thermodynamic derivation of Einstein's equation exists in those libraries. If an earlier formalisation in Lean or another proof assistant exists, please open an issue or pull request with a reference so this note can be corrected.

---

## 7. What it would take to go further

### Unruh temperature derived (Unification/Unruh.lean)

Under `RindlerModeReading`, `gibbs_iff_unruhTemperature` characterizes $T_U = \hbar\kappa/(2\pi)$ by equality of the squared amplitudes and Gibbs weights at every level. `HorizonThermo.ofUnruh` defines `TU` as that quotient, so `unruh_temp` follows by `rfl`. `jacobson_pointwise` rewrites the field. `Geometry.Pencils.unruh_temp` stays caller-supplied.

Mathlib's `Complex.cpow` uses the principal branch, with $z^w = \exp(\log z \cdot w)$ for $z \neq 0$ and $\arg \in (-\pi, \pi]$. For $x > 0$, the point $-x$ lies on the cut and has argument $\pi$ (`arg_neg_real_of_pos`). The lower edge $-\pi$ would give the factor $e^{+\pi y}$. The upper edge gives the continuation identity `neg_cpow_I`.

\[
(-x)^{iy} = e^{-\pi y}\, x^{iy}.
\]

The modulus of the continuation from the right-wedge point $1$ to the left-wedge point $-1$ is `bogoliubovRatio y` (`bogoliubovRatio_eq`). At $y = \omega/\kappa$ this is $e^{-\pi\omega/\kappa}$ (`bogoliubovRatio_frequency`). `RindlerModeReading.modulus_is_continuation` equates this modulus with the Bogoliubov modulus $|\beta/\alpha|$. Squaring the continuation modulus gives the geometric base $e^{-2\pi\omega/\kappa}$, whose exponent has coefficient $2\pi$.

The two-mode squeezed vacuum has amplitudes $(\tanh r)^n / \cosh r$ (`squeezeAmplitude`). Their squares are $c_n = (1-q) q^n$ with $q = \tanh^2 r$ (`squeezeAmplitude_sq`). For $q \in [0,1)$ the series sums to 1 (`hasSum_schmidt`, `schmidt_tsum`), and for $q \in (0,1)$ the consecutive ratio is $q$ (`schmidt_ratio`). Setting $\tanh r = e^{-\pi\omega/\kappa}$ (`squeezeRapidity`, `tanh_squeezeRapidity`) solves $|\alpha|^2 - |\beta|^2 = 1$ with $\alpha = \cosh r$ and $\beta = \sinh r$, and gives $\cosh^2 r = 1/(1 - e^{-2\pi\omega/\kappa})$ (`bogoliubov_solved`). The geometric base is $q = e^{-2\pi\omega/\kappa}$ (`rindlerBase_eq_tanh_sq`, `rindlerBase_eq_continuation`).

Those weights are the Gibbs weights $(1 - e^{-\beta\hbar\omega}) e^{-n\beta\hbar\omega}$ of $H = \hbar\omega n$ if and only if $\beta\hbar\omega = 2\pi\omega/\kappa$ (`gibbs_iff_exponent`). For $\omega, \kappa, \hbar > 0$ this is $T = 1/\beta = \hbar\kappa/(2\pi)$ (`gibbs_iff_unruhTemperature`). The same $T$ works for every frequency, and it is the only one that does (`one_temperature`, `temperature_unique`). `unruhTemperature ħ κ` is defined to be that value.

The entanglement entropy $S = -\sum_n c_n \log c_n$ converges (`hasSum_schmidt_log`, `summable_entanglement`) and equals the Bose entropy $(\bar n+1)\log(\bar n+1) - \bar n\log\bar n$ with $\bar n = q/(1-q)$ (`entanglementEntropy_eq_bose`). For $0 < q < 1$ it is positive (`entanglementEntropy_pos`).

Conventions, separate from the reading: $k_B = 1$ is the unit in `gibbsWeight` (the exponent is $-\beta\hbar\omega$), $\kappa > 0$ is the sign of the boost, and the branch is the upper edge $\arg = \pi$.

`ofUnruh_temperature` pairs the defining equation for `TU` with `one_temperature`, which gives equality of the squared amplitudes and Gibbs weights at inverse temperature $1/T_U$.

`RindlerModeReading` fixes the scalar continuation exponent parameter to $\omega/\kappa$, sets $|\beta/\alpha|$ to the continuation modulus, and supplies the positive-branch `squeezeAmplitude` at each level. The single-mode squeeze amplitudes enter through this reading. The Bisognano–Wichmann theorem identifies the wedge algebra's modular flow with Lorentz boosts that preserve the wedge. [Bisognano and Wichmann (1975)](https://doi.org/10.1063/1.522605), [Bisognano and Wichmann (1976)](https://doi.org/10.1063/1.522898).

Two clear extensions would lift this formalisation from local normal charts and first-order pencils to full global Lorentzian geometry:

1. **Global manifold version on Mathlib's manifold library.** Replace the chart-based `Frames` with a smooth Lorentzian manifold `(M, g)` on Mathlib, deriving the Ricci and trace identifications (`div_in_frame`, `dtrace_in_frame`), `div_scalar_metric` and `connected_const` for a connected manifold. This requires formalising:
   - the global Levi-Civita connection $\nabla$ and covariant divergence on tensor bundles over a pseudo-Riemannian manifold,
   - the geodesic exponential map and existence of Riemann normal coordinates (`NormalAt`) at every $p \in M$,
   - connectedness on a manifold ($df = 0 \Rightarrow f$ locally constant, hence constant on a connected manifold), and
   - local construction of an equilibrium null geodesic congruence (`Equilibrium`) through any null direction $u \in T_p M$ by solving the geodesic equation from an initially zero-expansion, zero-shear, hypersurface-orthogonal local cross-section.
2. **Second-order and nonlinear focusing terms.** `Geometry.area_second_derivative` already proves $A''(t) = -(u^\top R u) A(t)$ at equilibrium for any smooth nonlinear area element obeying $A' = \theta A$ near $p$. Extending `integrated_linearized_area` to full nonlinear pencils means keeping the Raychaudhuri quadratic terms $-\frac{1}{d-2}\theta^2 - \sigma_{ab}\sigma^{ab}$ along $\lambda \in [-L, 0]$, bounding the $O(L^3)$ remainder rigorously, and (for non-equilibrium extensions such as Eling–Guedens–Jacobson 2006) adding shear-squared internal entropy production to the Clausius balance.
