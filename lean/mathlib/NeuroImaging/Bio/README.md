# NeuroImaging.Bio — Biological Physics for Neuroimaging

Machine-checked Lean 4 formalization of the cellular, vascular, and glial physics upstream of
MRI and fMRI, organized under namespace `NeuroImaging.Bio`.

Every module can be read and used by an imaging scientist directly from its standard textbook
equations, SI/CGS unit conventions, and named theorem statements without first adopting the
repository's ontology. Each module also proves an explicit **ontology reading** linking those
equations to the repository's existing `Unification.Registration`, `Unification.Restoring`, and
`Unification.ThresholdRecord` interfaces.

## Plain-words guide to the ontology (for imaging scientists)

The library distinguishes two kinds of physical object:

1. **The upstream whole:** continuous, high-dimensional dynamics that remain reversible or
   carry-forward (distinct inputs stay distinguishable; e.g., subthreshold passive membrane
   relaxation, static susceptibility phase dispersion before an echo, or coupled haemodynamic
   and astrocytic state dynamics).
2. **A record (cut):** an irreversible, finite, thermodynamically paid-for projection that
   collapses many upstream configurations onto a discrete or low-dimensional readout (e.g., an
   action-potential threshold crossing, a single-`b`-value voxel ADC, an unrefocused
   gradient-echo BOLD magnitude, or a low-pass filtered BOLD time series).

In biological neuroimaging:
- **Membranes and cables** are where discrete cellular cuts are made, localized by branching
  geometry, and paid for metabolically.
- **Diffusion and branching dendrites** contrast flat Euclidean propagation against confined,
  tortuous, or branched geometry.
- **Haemodynamics, susceptibility, neurovascular coupling, and astrocytic syncytia** form the
  slow physiological whole that fMRI reads through a low-pass filtered, non-invertible record.

Every physical identification that goes beyond the proved mathematics is explicitly labelled
**CONJECTURE** both in source docstrings and in the scope notes below.

---

## Module reference

### 1. `Membrane.lean` (`NeuroImaging.Bio.Membrane`)

* **Standard formulas (SI units):**
  * Nernst equilibrium potential from transmembrane Boltzmann balance:
    $$c_{\text{in}} = c_{\text{out}} \exp\!\left(-\frac{z F V}{R T}\right) \iff V = \frac{R T}{z F} \ln\!\left(\frac{c_{\text{out}}}{c_{\text{in}}}\right).$$
  * Goldman–Hodgkin–Katz (GHK) voltage equation for monovalent $\text{K}^+$, $\text{Na}^+$, $\text{Cl}^-$:
    $$V_m = \frac{R T}{F} \ln\!\left(\frac{P_K [K]_o + P_{Na} [Na]_o + P_{Cl} [Cl]_i}{P_K [K]_i + P_{Na} [Na]_i + P_{Cl} [Cl]_o}\right).$$
  * Passive isopotential membrane RC circuit with time constant $\tau = R_m C_m$:
    $$C_m \frac{dV}{dt} + \frac{V - V_{\text{rest}}}{R_m} = I_{\text{ext}}, \qquad E_{\text{cap}} = \frac{1}{2} C_m (\Delta V)^2.$$
* **Ontology reading:** Subthreshold passive RC evolution is carry-forward (injective on initial
  potentials, no restoring cut written). Firing at threshold $\theta$ applies
  `Unification.ThresholdRecord.threshold` — a restoring cut collapsing continuous subthreshold
  variation — and registering $N$ membrane cut events into a bath at $k_B T > 0$ obeys the
  Landauer lower bound $N k_B T \ln 2 \le Q$ via `Unification.Registration.Registrar`.
  **CONJECTURE:** equating macroscopic $\text{Na}^+/\text{K}^+$-ATPase metabolic recovery cost
  with the microscopic Landauer floor of a single registered bit.
* **Key proved theorems:** `nernst_iff_boltzmann_equilibrium`, `ghk_reduces_to_nernst_K`,
  `ghk_reduces_to_nernst_Na`, `ghk_reduces_to_nernst_Cl`, `MembraneRC.rcVoltage_hasDerivAt`,
  `MembraneRC.rcVoltage_current_balance`, `MembraneRC.rcVoltage_tendsto_steady`,
  `rc_subthreshold_carry_forward`, `membrane_threshold_restores`,
  `membrane_cut_heat_ge_landauer`, `membrane_cut_irreversible`.
* **Computable `ℚ` counterparts:** `ghkRatioQ`, `MembraneRC.tauQ`, `capacitorEnergyQ`.
* **Scope:** Single-patch passive membrane and exact equilibrium electrochemistry; active
  voltage-gated Hodgkin–Huxley channel kinetics are outside this module.
* **Verified sources:** Goldman (1943, DOI `10.1085/jgp.27.1.37`); Hodgkin & Katz (1949,
  DOI `10.1113/jphysiol.1949.sp004310`); Hille (2001, ISBN `978-0-87893-321-1`);
  Nelson (2004/2020, ISBN `978-0-7167-9897-2` / `978-0-578-68702-5`).

---

### 2. `Cable.lean` (`NeuroImaging.Bio.Cable`)

* **Standard formulas:**
  * Passive cable constants: $\lambda = \sqrt{r_m / r_i}$, $\tau = r_m c_m$, electrotonic
    distance $X = x / \lambda$, cylinder scaling $\lambda = \sqrt{R_m d / (4 R_i)}$.
  * Steady-state cable equation $\lambda^2 V''(x) = V(x)$ solved by
    $V(x) = V_0 \exp(-x / \lambda)$, and time-dependent PDE predicate
    $\tau \partial_t V = \lambda^2 \partial_{xx} V - V$.
  * Rall's $3/2$ power law at a dendritic bifurcation:
    $$d_{\text{parent}}^{3/2} = \sum_j d_j^{3/2}, \qquad G_\infty(d) = \frac{\pi}{2 \sqrt{R_m R_i}} d^{3/2}.$$
  * Finite sealed-end dendritic tree conductance recursion:
    $$G_{\text{in}} = G_\infty \frac{G_{\text{load}} + G_\infty \tanh l}{G_\infty + G_{\text{load}} \tanh l}.$$
* **Ontology reading:** Flat vs branching geometry. A Rall-matched finite tree with uniform
  root-to-tip electrotonic length $L$ collapses identically to a single flat cylinder of input
  conductance $G_\infty(d_{\text{root}}) \tanh L$ with zero branch-point reflection. Breaking
  the $3/2$ match isolates dendritic compartments where local cuts can be written and paid for;
  collapsing $k$ independent compartment cuts to one somatic registration cell lowers the
  Landauer floor from $k k_B T \ln 2$ to $k_B T \ln 2$.
* **Key proved theorems:** `steadyDecay_solves_cable_ode`, `steadyDecay_satisfies_pde`,
  `steadyDecay_strictAnti`, `cylinder_lengthConst_sq`, `rall_impedance_match`, `tanh_add`,
  `DendriteTree.rall_tree_equivalent_cylinder`, `rallSqrtCheckQ_iff_rallMatch`,
  `rall_collapse_reduces_cut_floor`.
* **Computable `ℚ` counterparts:** `lengthConstSqQ`, `timeConstQ`, `rallSqrtCheckQ`,
  `cableSegmentConductanceQ`.
* **Scope:** Exact steady-state ODE and arbitrary-depth finite sealed-end dendritic trees;
  time-dependent cable PDE is stated as the named predicate `SatisfiesPassiveCablePDE`.
* **Verified sources:** Hodgkin & Rushton (1946, DOI `10.1098/rspb.1946.0024`);
  Rall (1959, DOI `10.1016/0014-4886(59)90046-9`);
  Rall (1962, DOI `10.1111/j.1749-6632.1962.tb54120.x`); Hille (2001, ISBN `978-0-87893-321-1`).

---

### 3. `Diffusion.lean` (`NeuroImaging.Bio.Diffusion`)

* **Standard formulas:**
  * Fick's laws: $J = -D \nabla c$ and $\partial_t c = D \partial_{xx} c$.
  * Free 1D Gaussian propagator:
    $$G(D, t, x) = \frac{1}{\sqrt{4 \pi D t}} \exp\!\left(-\frac{x^2}{4 D t}\right), \qquad \int_{\mathbb{R}} G = 1, \qquad \langle \|x\|^2 \rangle = 2 d D t.$$
  * Einstein–Stokes diffusivity: $D = k_B T / (6 \pi \eta r)$.
  * Restricted diffusion (exact two-compartment exchange model):
    $$\text{MSD}(t) = \frac{a^2}{2}\left(1 - e^{-2 k t}\right), \qquad \lim_{t \to 0^+} \frac{\text{MSD}(t)}{t} = k a^2, \qquad \lim_{t \to \infty} \text{MSD}(t) = \frac{a^2}{2}.$$
  * Continuum limits (named hypothesis `RestrictedDiffusionContinuum`): parallel plates of
    spacing $L$ ($\text{MSD} \to L^2 / 6$) and spheres of radius $R$ ($\text{MSD} \to \tfrac{6}{5} R^2$).
  * Extracellular tortuosity $\lambda = \sqrt{D_{\text{free}} / D^*}$ ($D^* = D_{\text{free}} / \lambda^2$)
    and volume fraction $\alpha = V_{\text{ECS}} / V_{\text{total}}$.
* **Ontology reading:** Flat Euclidean diffusion grows linearly forever, while confining
  biological boundaries cap long-time displacement and drive apparent diffusivity $D_{\text{app}}(t)$
  to zero. A single-`b`-value voxel ADC readout is a lossy `Unification.Registration.RecordMap`:
  distinct $(D_{\text{free}}, \lambda)$ microstructures with equal $D_{\text{free}} / \lambda^2$
  yield identical scalar records.
* **Key proved theorems:** `gaussianPropagator1D_solves_diffusion`,
  `gaussianPropagator1D_integral_eq_one`, `integral_sq_mul_exp_neg_mul_sq`,
  `gaussianPropagator1D_msd`, `msd_nd`, `einsteinStokesD_anti_radius`,
  `twoCompartmentMSD_short_time`, `twoCompartmentMSD_long_time`,
  `twoCompartmentApparentD_tendsto_zero`, `tortuosity_ge_one_iff`,
  `adc_not_injective_on_microstructure`.
* **Computable `ℚ` counterparts:** `msdQ`, `plateLongTimeMSDQ`, `sphereLongTimeMSDQ`,
  `effectiveDiffusivityQ`, `volumeFractionQ`.
* **Scope:** Exact 1D/$d$D free-diffusion PDE and moments and exact finite-compartment
  restricted limits are proved; continuum reflecting-wall eigenfunction expansions for plates
  and spheres are entered as the named hypothesis `RestrictedDiffusionContinuum`.
* **Verified sources:** Fick (1855, DOI `10.1002/andp.18551700105`);
  Einstein (1905, DOI `10.1002/andp.19053220806`);
  Callaghan (1991, ISBN `978-0-19-853944-5`, DOI `10.1093/oso/9780198539445.001.0001`);
  Nicholson & Syková (1998, DOI `10.1016/S0166-2236(98)01261-2`);
  Syková & Nicholson (2008, DOI `10.1152/physrev.00027.2007`).

---

### 4. `Haemodynamics.lean` (`NeuroImaging.Bio.Haemodynamics`)

* **Standard formulas:**
  * Hill haemoglobin dissociation curve: $Y(p\text{O}_2) = p\text{O}_2^n / (p\text{O}_2^n + P_{50}^n)$,
    strictly increasing on $[0, \infty)$ with $Y(P_{50}) = 1/2$.
  * Oxygen extraction fraction and Fick principle:
    $$\text{OEF} = \frac{C_a \text{O}_2 - C_v \text{O}_2}{C_a \text{O}_2}, \qquad \text{CMRO}_2 = \text{OEF} \cdot \text{CBF} \cdot C_a \text{O}_2.$$
  * Poiseuille laminar flow from the parabolic profile $v(r) = \frac{\Delta P}{4 \mu L}(R^2 - r^2)$:
    $$Q = \int_0^R 2 \pi r\, v(r)\, dr = \frac{\pi \Delta P R^4}{8 \mu L}.$$
  * Grubb's CBV–CBF power law (named hypothesis `GrubbLaw`): $v = f^\alpha$ ($\alpha \approx 0.38$).
* **Ontology reading:** Haemodynamic delivery forms the upstream metabolic supply layer and
  slow vascular whole. Conditional on a metabolic coupling hypothesis
  `MetabolicRegistrarCoupling`, sustaining a `Registrar` writing $|S|$ neural cut cells over
  window $\Delta t$ bounds $\text{OEF} \cdot \text{CBF} \cdot C_a \text{O}_2$ below by the
  Landauer floor. **CONJECTURE:** identifying macroscopic $\text{CMRO}_2$ directly with
  microscopic Landauer erasure heat.
* **Key proved theorems:** `hillSaturation_half`, `hillSaturation_bounds`,
  `hillSaturation_strictMono`, `oef_bounds`, `fick_principle`, `poiseuille_flow_from_profile`,
  `poiseuille_fourth_power_scaling`, `poiseuille_ohm_law`, `GrubbLaw.baseline`,
  `GrubbLaw.strictMono`, `min_oxygen_delivery_for_registration`.
* **Computable `ℚ` counterparts:** `hillSaturationQ`, `oefQ`, `cmro2Q`, `poiseuilleFlowDivPiQ`.
* **Scope:** Steady-state mass balance, exact laminar cylinder flow, Hill curve, and Grubb's
  empirical law; pulsatile Windkessel compliance is treated in `NeurovascularCoupling.lean`.
* **Verified sources:** Hill (1910, *J. Physiol.* 40:iv–vii); Fick (1870);
  Poiseuille (1846); Grubb et al. (1974, DOI `10.1161/01.STR.5.5.630`);
  Buxton (2009, ISBN `978-0-521-89995-6`, DOI `10.1017/CBO9780511605505`).

---

### 5. `Susceptibility.lean` (`NeuroImaging.Bio.Susceptibility`)

* **Standard formulas:**
  * Blood volume susceptibility difference: $\Delta \chi_{\text{blood}} = \text{Hct} \cdot (1 - Y) \cdot \Delta \chi_{\text{do}}$
    (cited CGS values $\Delta\chi_{\text{do}} = 0.18\text{ ppm}$, Weisskoff & Kiihne 1992;
    $0.27\text{ ppm}$, Spees et al. 2001; SI conversion $\chi_{\text{SI}} = 4 \pi \chi_{\text{CGS}}$).
  * Exterior 2D field offset around an infinite cylinder ($r \ge R$):
    $$\Delta B_{\text{SI}}(r, \theta, \phi) = \frac{\Delta \chi_{\text{SI}}}{2} B_0 \left(\frac{R}{r}\right)^2 \sin^2\theta \cos(2\phi) = 2 \pi \Delta \chi_{\text{CGS}} B_0 \left(\frac{R}{r}\right)^2 \sin^2\theta \cos(2\phi).$$
  * Static dephasing regime (Yablonskiy & Haacke 1994, randomly oriented cylinders,
    $TE > t_c$, negligible diffusion averaging):
    $$R_2^* = R_{2,0} + R_2', \qquad R_2' = \frac{1}{3} \zeta \gamma B_0 \Delta\chi_{\text{SI}} = \frac{4\pi}{3} \zeta \gamma B_0 \Delta\chi_{\text{CGS}}.$$
* **Ontology reading:** Static dephasing around deoxyhaemoglobin vessels is a reversible
  phase re-labelling of the transverse spin whole (`staticDephase_carry_forward`,
  `IsCarryForward`). A spin echo runs it completely back (`spin_echo_refocuses_static`),
  whereas an unrefocused gradient-echo BOLD readout records only the collapsed magnitude
  `greMagnitude`, which can vanish identically even when every spin retains unit magnitude
  (`spin_echo_recovers_canceled_gre`).
* **Key proved theorems:** `deltaChiBlood_fully_oxygenated`, `deltaChiBlood_strictMono_deoxy`,
  `cylinderFieldOffset_cgs_eq_si`, `cylinderFieldOffset_parallel_zero`,
  `cylinderFieldOffset_azimuthal_pi_periodic`, `cylinderFieldOffset_azimuthal_quadrupole_flip`,
  `cylinderFieldOffset_azimuthal_mean_zero`, `isotropic_sin_sq_average`,
  `StaticDephasingModel.r2star_eq_affine`, `StaticDephasingModel.r2star_strictMono_deoxy`,
  `staticDephase_carry_forward`, `spin_echo_refocuses_static`, `greMagnitude_le_card`,
  `spin_echo_recovers_canceled_gre`.
* **Computable `ℚ` counterparts:** `deltaChiDoWeisskoff1992CGSQ`, `deltaChiDoSpees2001CGSQ`,
  `deltaChiBloodQ`, `r2primeQ`, `r2starQ`.
* **Scope:** Exact angular/quadrupole/orientation-average properties and linear $R_2^*$
  dependence are proved; the 2D magnetostatic boundary-value derivation and static-dephasing
  regime scope are stated as named hypotheses (`InfiniteCylinderMagnetostatics`,
  `StaticDephasingModel`).
* **Verified sources:** Pauling & Coryell (1936, DOI `10.1073/pnas.22.4.210`);
  Weisskoff & Kiihne (1992, DOI `10.1002/mrm.1910240219`);
  Spees et al. (2001, DOI `10.1002/mrm.1072`);
  Yablonskiy & Haacke (1994, DOI `10.1002/mrm.1910320610`);
  Brown, Cheng, Haacke, Thompson & Venkatesan (2014, ISBN `978-0-471-72085-0`,
  DOI `10.1002/9781118633953`).

---

### 6. `NeurovascularCoupling.lean` (`NeuroImaging.Bio.NeurovascularCoupling`)

* **Standard formulas:**
  * Balloon–Windkessel ODEs (Buxton, Wong & Frank 1998; Mandeville et al. 1999; pure Balloon
    at $\tau_v = 0$):
    $$(\tau_0 + \tau_v)\frac{dv}{dt} = f_{\text{in}} - v^{1/\alpha}, \qquad \tau_0 \frac{dq}{dt} = f_{\text{in}} \frac{E(f_{\text{in}})}{E_0} - f_{\text{out}} \frac{q}{v}, \qquad E(f_{\text{in}}) = 1 - (1 - E_0)^{1 / f_{\text{in}}}.$$
  * Baseline steady state $(v, q) = (1, 1)$ with exact lower-triangular Jacobian eigenvalues
    $\lambda_1 = -1 / (\alpha (\tau_0 + \tau_v)) < 0$ and $\lambda_2 = -1 / \tau_0 < 0$.
  * Obata et al. (2004) BOLD signal equation:
    $$\frac{\Delta S}{S_0} = V_0 \left[k_1 (1 - q) + k_2 \left(1 - \frac{q}{v}\right) + k_3 (1 - v)\right].$$
  * Gradient-echo BOLD linearisation with proved quadratic error bound for $|TE \cdot \Delta R_2^*| \le 1$:
    $$\left|\left(e^{-TE \cdot \Delta R_2^*} - 1\right) - (-TE \cdot \Delta R_2^*)\right| \le (TE \cdot \Delta R_2^*)^2.$$
  * Canonical double-gamma HRF convolution (Glover 1999; Friston et al. 1998) with proved
    superposition and time-shift invariance (both discrete causal and continuous).
  * Brain-state-dependent astrocytic neurovascular coupling (`AstrocyteNVCHypothesis`).
* **Ontology reading:** BOLD reads the slow haemodynamic and astrocytic whole through a
  damped, low-pass filtered record. Causal smoothing annihilates rapid alternating neural drive
  (`twoTapSmooth_annihilates_alternating`), proving that distinct upstream neural histories
  collapse onto identical finite-window BOLD records (`bold_filtered_record_not_injective`).
* **Key proved theorems:** `BalloonParams.windkessel_balance`,
  `BalloonParams.pure_balloon_reduction`, `BalloonParams.steady_state_iff`,
  `BalloonParams.steady_state_baseline`, `BalloonParams.dvdt_hasDerivAt_v_baseline`,
  `BalloonParams.dqdt_hasDerivAt_v_baseline`, `BalloonParams.dqdt_hasDerivAt_q_baseline`,
  `BalloonParams.jacobian_stable`, `boldObata_baseline`, `bold_linearisation_error_bound`,
  `doubleGammaHRF_causal`, `discreteConvolve_superposition`, `discreteConvolve_shift`,
  `continuousConvolve_superposition`, `continuousConvolve_shift`, `astrocyte_dual_sign_flow`,
  `twoTapSmooth_annihilates_alternating`, `bold_filtered_record_not_injective`.
* **Computable `ℚ` counterparts:** `balloonEigenvaluesQ`, `boldObataQ`, `boldLinearApproxQ`,
  `discreteConvolveQ`.
* **Scope:** Exact equilibrium, local linear stability, BOLD linearisation bound, and LTI
  convolution axioms are proved; global nonlinear phase-plane trajectories and astrocytic
  signalling cascades are entered as named hypotheses.
* **Verified sources:** Buxton, Wong & Frank (1998, DOI `10.1002/mrm.1910390602`);
  Mandeville et al. (1999, DOI `10.1097/00004647-199906000-00012`);
  Obata et al. (2004, DOI `10.1016/j.neuroimage.2003.08.040`);
  Glover (1999, DOI `10.1006/nimg.1998.0419`);
  Friston et al. (1998, DOI `10.1006/nimg.1997.0306`);
  Attwell et al. (2010, DOI `10.1038/nature09613`);
  Mishra et al. (2016, DOI `10.1038/nn.4428`);
  Wang, He, Sejnowski & Yu (2018, DOI `10.1073/pnas.1711692115`);
  Buxton (2009, ISBN `978-0-521-89995-6`, DOI `10.1017/CBO9780511605505`).

---

### 7. `Astrocyte.lean` (`NeuroImaging.Bio.Astrocyte`)

* **Standard formulas:**
  * Gap-junction-coupled syncytium as diffusion on a finite weighted graph $(V, w)$ with
    weighted Laplacian $(L x)_i = \sum_j w_{ij} (x_i - x_j)$ and Dirichlet form
    $$x^\top L x = \frac{1}{2} \sum_{i, j} w_{ij} (x_i - x_j)^2 \ge 0.$$
  * Eigenvalue monotonicity: $w_1 \le w_2 \implies \lambda_k(L_1) \le \lambda_k(L_2)$ for every
    sorted eigenvalue index $k$.
  * Exact zero-mode multiplicity: $\dim \ker(L) = |\pi_0(G_{\text{support}})|$ ($k$ connected
    syncytial components yield exactly $k$ zero modes).
  * Minimal 2D Li–Rinzel (1994) $\text{IP}_3 / \text{Ca}^{2+}$ intracellular oscillator equations
    (`dcdt`, `dhdt`) with closed-cell calcium conservation $c + c_1 c_{\text{ER}} = c_0$.
* **Ontology reading:** A gap-junction-coupled astrocytic syncytium is a spatially extended
  slow whole. Strengthening connexin coupling raises all Laplacian eigenvalues and locks cells
  into shared slow modes; severing gap junctions splits components and adds zero modes. A
  coarse spatial-mean voxel readout (`syncytiumMeanRecordMap`) discards all internal
  mean-zero syncytial modes (`syncytium_mean_record_discards_internal_modes`).
* **Key proved theorems:** `SyncytiumGraph.laplacian_mulVec_apply`,
  `SyncytiumGraph.laplacian_isSymm`, `SyncytiumGraph.laplacian_quadForm`,
  `SyncytiumGraph.laplacian_posSemidef`, `SyncytiumGraph.laplacian_quadForm_mono`,
  `SyncytiumGraph.symmetric_eigenvalues₀_mono`, `SyncytiumGraph.laplacian_eigenvalues_mono`,
  `SyncytiumGraph.laplacian_eigenvalues_nonneg`,
  `SyncytiumGraph.finrank_ker_laplacian_eq_card_components`,
  `LiRinzelParams.total_calcium_conserved`, `LiRinzelParams.gates_bounds`,
  `LiRinzelParams.jPump_bounds`, `syncytium_mean_record_discards_internal_modes`.
* **Computable `ℚ` counterparts:** `laplacianQ`, `quadFormQ` (with exact cast theorem
  `laplacianQ_cast`).
* **Scope:** Exact finite-graph weighted spectral theory (all sizes $n$) and Li–Rinzel ODE
  formulation with gate/pump bounds; limit-cycle bifurcation analysis of Li–Rinzel is outside
  this module.
* **Verified sources:** Giaume et al. (2010, DOI `10.1038/nrn2757`);
  Verkhratsky & Nedergaard (2018, DOI `10.1152/physrev.00042.2016`);
  Li & Rinzel (1994, DOI `10.1006/jtbi.1994.1041`).

---

## Verification

From `lean/mathlib/`:

```bash
lake build NeuroImaging
```

Exact rational golden vectors and cross-module `#print axioms` checks live in
`NeuroImaging/Bio/Audit.lean`. Every theorem in `NeuroImaging.Bio` depends solely on Lean's
standard kernel foundations (`propext`, `Classical.choice`, `Quot.sound`).
