# Physlib bridge survey

The survey uses a shallow checkout of Physlib
pinned at `1b49d81f276190985bdbfa272af364e2db43965d` (2026-12-03). Physlib combines
PhysLean/HepLean and Lean-QuantumInfo. Its Lake libraries include `Physlib`,
`QuantumInfo` and `PhyslibAlpha`. The upstream license is Apache-2.0, reproduced
below. [Pinned upstream tree][upstream]

| Source | Lean toolchain | Mathlib revision |
| --- | --- | --- |
| Physlib | `leanprover/lean4:v4.36.0` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`) |
| This library | `leanprover/lean4:v4.34.1` | `d13f23b723b8a846827a245b89c10fc7d3f11612` |

The pins come from each checkout's `lean-toolchain` and `lake-manifest.json`.
Ports were made from a shallow Physlib source checkout
at commit `1b49d81f276190985bdbfa272af364e2db43965d` (1,682 `.lean` files: 745 in
`Physlib/`, 856 in `PhyslibAlpha/`, 81 in `QuantumInfo/`).

## Integration

Use local ports. Lean 4.35.0 falls between the two toolchains, and a Lake
workspace must compile the packages against a shared toolchain and Mathlib.
The 4.36.0 Physlib checkout therefore requires more than a single minor
toolchain bump from the 4.34.1 pin. [Lean 4.35.0 release][lean435]

[The ports](../Unification/Physlib/) give the exact upstream file and
declaration provenance at the top of each file. They share the
`Unification.Physlib` namespace:
* **Baseline ports**: `Lorentz.lean`, `QuantumInfo.lean`, `Channels.lean` (plus
  `ChoiKraus.lean`, `ReversibleUnitary.lean`, and `Bridges.lean`).
* **Round 1 ports**: `CanonicalEnsemble.lean` (statistical mechanics & thermodynamics),
  `NewtonianGravity.lean` (vis-viva two-body energy, Newtonian inverse-square force, Kepler
  conservation), `Relativity.lean` (causal cones, proper time, twin paradox, Schwarzschild
  interior/exterior sphere & Buchdahl bound, FLRW Friedmann continuity & de Sitter),
  `RelativeEntropy.lean` (partial traces, spectral matrix logarithm, quantum Klein inequality,
  Umegaki `qRelativeEnt`, `qMutualInfo`), and `QuantumMechanics.lean` (Hilbert-space `LinearPMap`
  uncertainty & covariance, finite `EffectValuedMeasure` & `probabilityLaw`).

## Top-level Physlib coverage map

Across all top-level areas of the pinned tree (`1b49d81f`), the table below records
(i) what is already ported under `Unification/Physlib/`, (ii) what else is portable to
Lean `v4.34.1` with local adaptations and estimated effort, (iii) what is blocked by
Lean/Mathlib `4.34.1 → 4.36.0` API drift (or absent upstream), and (iv) which rows of
`turbulence-ninefourths/docs/BRIDGES.md` each area serves.

| Top-level area (files at pin) | (i) Already ported (`Unification.Physlib.*`) | (ii) Portable to `4.34.1` with local changes (effort) | (iii) Blocked by API drift / upstream gaps | (iv) `BRIDGES.md` rows served |
| --- | --- | --- | --- | --- |
| **Relativity, SpaceAndTime & Cosmology** (`Physlib/Relativity` 114, `PhyslibAlpha/Relativity` 36, `SpaceAndTime` 73, `Cosmology` 16) | `Lorentz.lean` (`minkowskiMatrix`, `LorentzGroup`, `boostMatrix`, `minkowskiProduct`) and `Relativity.lean` (`CausalCharacter`, `Causality.causallyFollows`, reverse Cauchy–Schwarz & triangle inequality, `Causality.properTime`, `InstantaneousTwinParadox`, `IncompressibleSphere` exterior/interior Schwarzschild metric & Buchdahl `9/8 r_s < R_a`, `CosmologyFLRW.FirstOrderFriedmann`, `SecondOrderFriedmann`, `ContinuityEquation`, `continuityEquation_of_friedmann`, `density_scaling`, `deSitterScaleFactor`). | `SL(2,ℂ)` / Pauli spinor maps, Einstein–de Sitter & radiation FLRW solutions, Schwarzschild radial effective-potential orbits (1–3 days; flatten `SpaceTime` / `Time` / `WithDim` wrappers to `ℝ`). | `Relativity/Tensors/RealTensor` index-contraction elaborators (`module` + Lean 4.36 `Lean.Elab` & `TensorSpecies` category-theory drift). Upstream has **no** Christoffel, Riemann, Ricci, Bianchi, Kerr–Newman, Unruh, or Hawking radiation modules. | **Lorentz group** `(c)`, **No invariant clock** `(a)`, **Friedmann continuity** (`(b) → (c)`), **Friedmann equation from registration** `(a)`, `deSitterRadius` half of **de Sitter radius and Gibbons–Hawking temperature** `(b)`, plus Schwarzschild limit of `BlackHole.redshift` and `KerrNewman.blStaticFactor`. |
| **QuantumMechanics & ProbabilisticTheory** (`Physlib/QuantumMechanics` 76, `PhyslibAlpha/QuantumMechanics` 45, `ProbabilisticTheory` 289) | `QuantumMechanics.lean`: Hilbert-space `QuantumOperators` (`IsSymmetric`, `IsEigenvector`, `expectedValue`, `centered`, `variance`, `standardDeviation`, `covariance`, `state_uncertainty_squared_with_covariance_of_centered_commutator`, `state_uncertainty_of_centered_commutator`) and `EffectValuedMeasure` (`atomSum`, `ofFintype`, `map_union_of_disjoint`, `coe_apply_eq_atomSum`, `probabilityLaw`), bridged to `Quantum.obsMean`/`obsVariance`, `WriteRate.energySpread`, `POVM.measure`, and `Quantum.EffectProbability.born_rule`. | Finite-dimensional Weyl/CCR relations, algebraic 1D harmonic oscillator ladder operators, C*-algebraic Robertson–Schrödinger (`ProbabilisticTheory/CStarAlgebra/Uncertainty.lean`), and finite GPT state-space convexity (2–4 days). | Unbounded differential operators (`OneDimension/Position`, `Momentum`, `HarmonicOscillator/TISE` on Schwartz space) and infinite-dimensional `OrderUnitSpace` / `NormalChannel` hierarchy (`module`, `grind`, 4.36 CFC APIs). Upstream has **no** Busch representation theorem and **no** Mandelstam–Tamm or Margolus–Levitin speed limit. | **Born rule** `(a)`, **Busch additivity and normalisation** `(b)` (measurement direction), **Finite quantum states and POVMs** `(c)`, **Mandelstam–Tamm bound** `(a)` (`energySpread` standard-deviation bridge). |
| **ClassicalMechanics & FluidDynamics** (`Physlib/ClassicalMechanics` 65, `PhyslibAlpha/ClassicalMechanics` 47, `FluidDynamics` 17) | `NewtonianGravity.lean`: `VisViva` (`specificOrbitalEnergy`, `speedCircular`, `periodTwoBody`, `speedEscape`, Kepler III), `NewtonianGravity.pairGravityForce`, and `KeplerArc` (`radius_deriv`, `angular_deriv_zero`, `energy_deriv_zero`, `energy_conserved`, `angular_conserved`), bridged to `WriteRate.newtonianEnergy`, `WriteRate.gravitational_write_time_ge`, `BlackHole.schwarzschildRadius`, and `KerrNewman.outerHorizon`. | Harmonic oscillator, pendulum, Hohmann transfer delta-v optimality, and smooth Euler / Navier–Stokes PDE definitions (`CauchyFlow/NavierStokes.lean`, `FluidFlow/Incompressible.lean`) (1–3 days; unwrap `Space d` and `Time`). | Variational Euler–Lagrange gateaux-derivative tactics (`ClassicalMechanics/EulerLagrange`, coupled to 4.36 `Physlib.Meta`). Upstream has **no** Kolmogorov K41 scaling, **no** weak Navier–Stokes theory, and **no** Zeitlin `su(N)` truncation. | **Newtonian two-branch potential** (`(b) → (c)`), **Newtonian gap and gravitational write time** `(a)`. (`FluidDynamics` PDE definitions touch **Continuum Navier–Stokes bridge** `(b)` without resolving the analysis gap.) |
| **Thermodynamics & StatisticalMechanics** (`Physlib/Thermodynamics` 4, `Physlib/StatisticalMechanics` 8) | `CanonicalEnsemble.lean`: `BoltzmannConstant`, `Temperature`, `CanonicalEnsemble`, `IsDiscrete`, `partitionFunction`, `probability`, `meanEnergy`, `helmholtzFreeEnergy`, `shannonEntropy`, `thermodynamicEntropy`, `energyVariance`, `heatCapacity`, `thermodynamicEntropy_eq_shannonEntropy`, `helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy`, `fluctuation_dissipation_theorem_finite`, bridged to `Landauer`, `WriteFluctuation`, and `GibbsClausius`. | Measure-theoretic continuous `CanonicalEnsemble` (`Basic.lean`), `MicroCanonicalEnsemble` (`entropyS`), and ideal-gas / Carnot relations in `Physlib/Thermodynamics` (1–2 days; standard `MeasureTheory` integrals once `WithDim` is flattened). | Minimal (`grind` calls in 2 files, replaceable by `linarith`/`field_simp`). Upstream has **no** Jarzynski equality, **no** Sagawa–Ueda feedback bound, **no** Landauer erasure cycle, and **no** horizon thermodynamics. | **Finite Clausius for Gibbs relaxation and detailed-balance protocols** `(a)`, **Landauer heat** `(a)`. |
| **Electromagnetism & Optics** (`Physlib/Electromagnetism` 36, `PhyslibAlpha/Electromagnetism` 2, `Optics` 4) | None (no electromagnetic laws enter the 31-row spine). | Electrostatic Coulomb potential, point-charge fields, Poynting vector algebra, and flat-space coordinate Maxwell equations (2–4 days). | Covariant `F^{μν}` tensor modules importing `Relativity/Tensors/RealTensor` and 4.36 `Space d` vector-calculus helpers. Upstream has **no** curved Einstein–Maxwell or Kerr–Newman metric. | None among the 31 spine rows (tangential to the algebraic charge parameter `q` in `Unification.KerrNewman`). |
| **QFT, StandardModel/Particles, ClassicalFieldTheory, CondensedMatter & StringTheory** (`QFT` 76, `Particles` 166, `ClassicalFieldTheory` 151, `CondensedMatter` 85, `LatticeQFT` 1, `StringTheory` 13) | None in `Unification/Physlib/` (anomaly polynomials are handled separately in `Unification.RecordAnomaly`). | `QFT/AnomalyCancellation` Diophantine hypercharge equations, Standard Model gauge representation combinatorics, Wick list contractions, and finite tight-binding / Kitaev chain Hamiltonians (2–5 days per subpackage). | Perturbative Feynman/Wick tensor macros (`Relativity/Tensors` + `Physlib.Meta`), Schwartz-space Wightman distributions (Mathlib 4.36 `Distribution`), and `PhyslibAlpha/ClassicalFieldTheory` jet bundles (`module` + `grind`). Upstream has **no** curved-spacetime QFT, **no** Unruh KMS/Bogoliubov derivation, and **no** Hawking or Gibbons–Hawking radiation. | None of the 31 spine rows (**Horizon Clausius**, **Horizon entropy and Hawking temperature**, **Unruh temperature**, and **Gibbons–Hawking temperature** remain `(b)` for lack of curved-spacetime QFT). |
| **QuantumInfo** (`QuantumInfo/` 81: `ForMathlib` 48, `States` 9, `Channels` 7, `ClassicalInfo` 6, `Entropy` 4, `ResourceTheory` 3, `Capacity` 2, `Measurements` 1, `Operators` 1) | `QuantumInfo.lean` (`HermitianMat`, `Prob`, `ProbDistribution`, `H₁`, `Hₛ`, `MState`, `Sᵥₙ`, `POVM`, `POVM.measure`), `Channels.lean` (`CPTPMap`, `CPTPMap.ofUnitary`), `ChoiKraus.lean`, `ReversibleUnitary.lean`, and `RelativeEntropy.lean` (`HermitianMat.traceLeft`/`traceRight`/`kronecker`/`log`, `MState.traceLeft`/`traceRight`/`prod`/`swap`, `Sᵥₙ_nonneg`, `Sᵥₙ_le_log_d`, `Sᵥₙ_eq_neg_trace_log`, `qConditionalEnt`, `qMutualInfo`, `qMutualInfo_symm`, `inner_log_sub_log_nonneg`, `qRelativeEnt`, `qRelativeEnt_ker`, `qRelEntropy_self`), bridged to `Quantum`, `Landauer`, `PageCurve`, `FeedbackBound`, and `GibbsClausius`. | Trace norm / Schatten norms (`ForMathlib/HermitianMat/Schatten.lean`), Uhlmann fidelity (`States/Fidelity`), CPTP data-processing inequality via Stinespring dilation, and channel capacity definitions (3–5 days). | Generic `IsMaximalSelfAdjoint` `HermitianMat.cfc` / `rpow` (~2,000 lines using Mathlib 4.36 `ContinuousFunctionalCalculus` & `grind`) and asymptotic `ResourceTheory/SteinsLemma.lean` (`GeneralizedQSteinsLemma`). Upstream has **no** Haar 2-design Page curve. | **Finite quantum states and POVMs** `(c)`, **Born rule** `(a)`, **Finite Clausius for Gibbs relaxation and detailed-balance protocols** `(a)` (`klDiv` = classical `qRelativeEnt`), **Landauer heat** `(a)`, **Page-time cap** `(a)` (`partialTrace` bridge). |
| **Meta, Units & Mathematics** (`Physlib/Meta` 17, `Physlib/Units` 25, `Mathematics` 234) | Specific physical-constant wrappers (`BoltzmannConstant` in `CanonicalEnsemble.lean`, `SpeedOfLight` in `Relativity.lean`), bridged to `Landauer.ThermalBath` and `BlackHole.PhysicalConstants`. | `Units/Basic` rational dimension-exponent group and standalone real-analysis / special-function lemmas in `Mathematics` (1–2 days on demand). | `Physlib/Meta` custom linters, `@[informal_lemma]` / `@[physlib_doc]` attributes, and variational tactic macros (`Lean.Elab` API changes across Lean 4.35–4.36; unnecessary here). | Infrastructure only (supports unit-safe wrappers in **Finite Clausius**, **Landauer heat**, and **Friedmann continuity**). |

## Inventory

Module paths and declaration names are as spelled at the pinned revision.
Some rows list nearby mathematics even where there is no direct counterpart.

| Upstream module(s) | Upstream declarations | Our counterpart and relationship |
| --- | --- | --- |
| `Physlib/Relativity/LorentzGroup/Basic.lean`, `Boosts/Basic.lean` and `Physlib/SpaceAndTime/SpaceTime/Boosts.lean` | `LorentzGroup`, `LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self`, `LorentzGroup.γ`, `LorentzGroup.boost`, `SpaceTime.boost_x_smul` | `Unification/Simultaneity.lean`. Our 1+1 and 1+3 boosts use the upstream matrices. The no-central-clock theorem transfers to this Lorentz group for every positive spatial dimension. |
| `Physlib/Relativity/MinkowskiMatrix.lean` and `Physlib/Relativity/Tensors/RealTensor/Vector/MinkowskiProduct.lean` | `minkowskiMatrix`, `minkowskiMatrix.as_diagonal`, `Lorentz.Vector.minkowskiProductMap`, `Lorentz.Vector.minkowskiProductMap_toCoord` | `Unification/Simultaneity.lean` and `Unification/Jacobson.lean`. Our intervals use the negative of the upstream form. The Jacobson metric also changes index type from `Fin 1 ⊕ Fin d` to `Fin (d + 1)`. |
| `Physlib/SpaceAndTime/SpaceTime/Basic.lean` and `Physlib/Relativity/Special/ProperTime.lean` | `SpaceTime`, `SpaceTime.toTimeAndSpace`, `SpaceTime.properTime` | `Unification/Simultaneity.lean` for flat spacetime. The bridge compares coordinates at light speed one. |
| `Physlib/Cosmology/FLRW/Basic.lean`, `Solutions.lean` and `SpecificCases/EinsteinDeSitter.lean` | `Cosmology.FLRW`, `Cosmology.SpatialGeometry.curvature`, `Cosmology.FLRW.FriedmannEquation.FirstOrderFriedmann`, `Cosmology.FLRW.FriedmannEquation.SecondOrderFriedmann`, `Cosmology.FLRW.FriedmannSolution`, `Cosmology.FLRW.friedmannSolution_einsteinDeSitter` | `Unification/Geometry.lean` and `Unification/Jacobson.lean` are the related GR modules. Upstream has homogeneous cosmology and a spatial curvature **parameter**. Upstream's `Solutions.lean` says the FLRW metric is still missing. The tree has no corresponding Christoffel, Riemann, Ricci or Bianchi API or tensor-level Einstein equation. |
| `Physlib/QuantumMechanics/HilbertSpaces/Basic.lean` and `Effect.lean` | `QuantumMechanics.QuantumHilbertSpace`, `ProbabilisticTheory.quantum`, `QuantumMechanics.QuantumChannel`, `Submodule.toEffect` | `Unification/Quantum/States.lean` and `Effects.lean` give finite matrix-algebra states and effects. The bridge uses the finite QuantumInfo API below. |
| `Physlib/QuantumMechanics/HarmonicOscillator/Basic.lean`, `OneDimension/Basic.lean` and `OneDimension/TISE.lean` | `QuantumMechanics.HarmonicOscillator`, `QuantumMechanics.OneDimension.HarmonicOscillator`, `QuantumMechanics.OneDimension.HarmonicOscillator.schrodingerOperator`, `QuantumMechanics.OneDimension.HarmonicOscillator.eigenValue`, `QuantumMechanics.OneDimension.HarmonicOscillator.schrodingerOperator_eigenfunction` | None for the oscillator. `Unification/Quantum/Dynamics.lean` evolves finite matrices for a given Hamiltonian. |
| `Physlib/QuantumMechanics/Operators/Basic.lean`, `OneDimension/Position.lean` and `OneDimension/Momentum.lean` | `LinearPMap.HasDenseDomain`, `LinearPMap.hasDenseDomain_iff_closure_hasDenseDomain`, `QuantumMechanics.OneDimension.positionOperatorUnbounded`, `QuantumMechanics.OneDimension.momentumOperatorUnbounded` | None for unbounded operators. `Unification/Quantum/Dynamics.lean` uses finite matrix operators. |
| `QuantumInfo/States/Mixed/MState.lean` and `QuantumInfo/Measurements/POVM.lean` | `MState`, `MState.m`, `MState.psd`, `MState.tr'`, `MState.exp_val`, `MState.exp_val_ℂ`, `POVM`, `POVM.measure` | `Unification/Quantum/States.lean` and `Effects.lean`. Two equivalences identify finite mixed states with our density matrices and with our record functionals. Busch probabilities agree with QuantumInfo's POVM distributions. |
| `QuantumInfo/Channels/Unbundled.lean`, `Bundled.lean`, `CPTP.lean` and `QuantumInfo/Operators/Unitary.lean` | `MatrixMap.IsTracePreserving`, `MatrixMap.IsCompletelyPositive`, `MatrixMap.conj_isCompletelyPositive`, `CPTPMap`, `CPTPMap.ofUnitary`, `CPTPMap.IsUnitary`, `MState.uConj` | `Unification/Quantum/Dynamics.lean`. The propagator gives a CPTP channel whose orbit solves the von Neumann equation and agrees with every solution at the same initial mixed state. |
| `QuantumInfo/ClassicalInfo/Distribution.lean`, `Entropy.lean`, `QuantumInfo/Entropy/VonNeumann.lean`, `Relative.lean` and `QuantumInfo/States/Entanglement.lean` | `ProbDistribution`, `H₁`, `Hₛ`, `MState.spectrum`, `MState.ofClassical`, `Sᵥₙ`, `Sᵥₙ_ofClassical`, `qRelativeEnt` | `Unification/Landauer.lean` for finite classical entropy, Gibbs entropy and entropy-dependent heat. The classical-state proof here uses characteristic roots, while the upstream theorem uses continuous functional calculus. No local counterpart to quantum relative entropy. |
| `QuantumInfo/ResourceTheory/SteinsLemma.lean` | `SteinsLemma.GeneralizedQSteinsLemma` | None. The separating test in `Whole/SeparatingTest.lean` detects triangle content in a finite law, a different mathematical problem from asymptotic hypothesis testing. |
| `Physlib/FluidDynamics/CauchyFlow/NavierStokes.lean`, `Euler/Basic.lean` and `FluidFlow/Incompressible.lean` | `FluidDynamics.NavierStokes`, `FluidDynamics.ConvectiveNavierStokes`, `FluidDynamics.navier_stokes_iff_convective_navier_stokes`, `FluidDynamics.Euler`, `FluidDynamics.FluidFlow.SmoothIncompressible` | `Unification/Turbulence.lean` for viscosity and Kolmogorov scaling, and `Whole/` for finite laws. No local PDE counterpart and no upstream Kolmogorov turbulence scaling or Zeitlin sine algebra found at the pin. |
| `Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean`, `MicroCanonicalEnsemble/ThermoQuantities.lean` and `BoltzmannConstant.lean` | `CanonicalEnsemble.shannonEntropy`, `CanonicalEnsemble.thermodynamicEntropy_eq_shannonEntropy`, `MicroHamiltonian.entropyS`, `BoltzmannConstant` | `Unification/Landauer.lean` for Shannon entropy scaled by Boltzmann's constant. The bridge covers arbitrary finite distributions through QuantumInfo, while the canonical ensemble result is for the Gibbs distribution. |

The bridges apply to flat spacetime, finite matrix quantum mechanics and
classical registration thermodynamics. Neither H1 (nonzero triangle content)
nor H2 (a rate-independent code map) is needed for these identifications.

## Candidate upstream contributions

The following refer to the pinned source survey. `PhyslibAlpha` already
contains the measurement direction of the Born rule, for example
`PhyslibAlpha.ProbabilisticTheory.EffectValuedMeasure.probabilityLaw_apply`
in `ProbabilisticTheory/Measurement/BornRule.lean`. Physlib also names a
specialized acceleration equation in FLRW. The candidates here are the
finite-dimensional representation theorem and the coordinate optical
identity, respectively.

| Candidate | Local declarations and scope |
| --- | --- |
| Coordinate curvature | `Unification.Geometry.Metric`, `firstKind`, `gamma`, `riemann`, `ricci`, `scalarCurvature`, `first_bianchi`, `ricci_symmetric`, `contracted_bianchi_normal`, `einstein_divergence_zero`, `region_contracted_bianchi`. The divergence proof uses normal charts at the evaluation points. |
| Jacobson 1995 | `Unification.Jacobson.jacobson_einstein_equation_standard`, `clausius_iff_einstein_standard` and `Unification.Geometry.einstein_of_coordinate_pencils`. The latter supplies the geometric identities using coordinate fields and local null generators, with Clausius balance as a hypothesis. |
| Busch representation | `Unification.Quantum.EffectProbability.exists_record_extension`, `born_rule`, and `Unification.Quantum.record_density_unique`. The bridge `Unification.Physlib.Bridges.busch_mstate_unique` expresses the result with the finite mixed-state API. |
| Zeitlin sine bracket | `Unification.Quantum.weylMode_mul`, `weyl_sine_bracket`, `modular_weyl_sine_bracket` and `poisson_coefficient_limit`. The modular theorem tracks the sign introduced by reducing mode labels. The limit is coefficientwise for fixed modes. |
| Raychaudhuri | `Unification.Geometry.deformation_commutator`, `expansion_transport`, `raychaudhuri_focusing`, `affine_expansion_derivative`, `area_second_derivative` and `raychaudhuri_area`. The focusing and area results use local null equilibrium. |
| Finite registration thermodynamics | `Unification.Landauer.heat_ge_of_second_law`, `erasure_to_pointMass_heat_ge`, `RegistrationCycle.totalHeat_ge`. These derive the heat bound from Clausius and the specified write/reset distributions. |

## Verification

Run from `ontology/formal-mathlib` with the pinned prebuilt Mathlib cache.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build Unification.Physlib.Bridges
for f in Unification/Physlib/*.lean; do lake env lean "$f" || exit; done
./verify.sh
```

The eight core port modules (`Lorentz`, `QuantumInfo`, `Channels`, `CanonicalEnsemble`,
`NewtonianGravity`, `Relativity`, `RelativeEntropy`, `QuantumMechanics`), together with
`ChoiKraus`, `ReversibleUnitary` and `Bridges`, compile under Lean `v4.34.1` with zero
`sorry` and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`
(`[propext, Quot.sound]` on `HermitianMat.H` and `HermitianMat.ext`), verified by
`#print axioms` on every theorem and lemma and by `./verify.sh`.

### Round 1 port and bridge summary

| Round 1 module (`Unification/Physlib/`) | Upstream provenance (`1b49d81f`) | Key ported declarations & bridge theorems |
| --- | --- | --- |
| `CanonicalEnsemble.lean` | `Physlib/StatisticalMechanics/BoltzmannConstant.lean`, `Thermodynamics/Temperature/Basic.lean`, `CanonicalEnsemble/{Basic,Finite}.lean` | `BoltzmannConstant`, `Temperature`, `CanonicalEnsemble`, `partitionFunction`, `probability`, `meanEnergy`, `helmholtzFreeEnergy`, `thermodynamicEntropy`, `energyVariance`, `heatCapacity`, `thermodynamicEntropy_eq_shannonEntropy`, `helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy`, `fluctuation_dissipation_theorem_finite`; bridges `Unification.Physlib.CanonicalEnsemble.partitionFunction_eq_writeFluctuation`, `Unification.Physlib.CanonicalEnsemble.probability_eq_gibbs`, `Unification.Physlib.CanonicalEnsemble.meanEnergy_eq_stateEnergy`, `Unification.Physlib.CanonicalEnsemble.helmholtzFreeEnergy_eq_freeEnergy`, `Unification.Physlib.CanonicalEnsemble.thermodynamicEntropy_eq_gibbsEntropy`, `Unification.Physlib.CanonicalEnsemble.gibbsEntropy_gibbs_of_physlib`. |
| `NewtonianGravity.lean` | `Physlib/ClassicalMechanics/OrbitalMechanics/VisViva.lean`, `PhyslibAlpha/ClassicalMechanics/Gravity/NewtonianGravity.lean`, `KeplerConservation.lean` | `VisViva.specificOrbitalEnergy`, `VisViva.speedCircular`, `VisViva.speedEscape`, `VisViva.periodTwoBody_sq`, `NewtonianGravity.pairGravityForce`, `KeplerArc.energy_deriv_zero`, `KeplerArc.energy_conserved`, `KeplerArc.angular_conserved`; bridges `Unification.Physlib.NewtonianGravity.newtonianEnergy_eq_visViva_rest`, `Unification.Physlib.NewtonianGravity.keplerArc_potential_eq_newtonianEnergy`, `Unification.Physlib.NewtonianGravity.gravitational_write_time_ge_of_visViva`, `Unification.Physlib.NewtonianGravity.speedEscape_eq_c_iff_schwarzschildRadius`, `Unification.Physlib.NewtonianGravity.speedEscape_eq_c_iff_kerrNewman_outerHorizon`. |
| `Relativity.lean` | `Physlib/Relativity/Tensors/RealTensor/Vector/Causality.lean`, `Special/{ProperTime,TwinParadox}.lean`, `PhyslibAlpha/Relativity/General/Schwarzschild/InteriorMetric.lean`, `Physlib/Cosmology/FLRW/{Basic,MatterContent,DeSitter}.lean` | `CausalCharacter`, `Causality.causallyFollows`, `Causality.sqrt_add_sqrt_le_sqrt_add_of_causallyFollows`, `Causality.properTime_lorentzGroup_invariant`, `InstantaneousTwinParadox.ageGap_nonneg`, `IncompressibleSphere.one_third_lt_cosChia_iff_rs`, `CosmologyFLRW.ContinuityEquation`, `CosmologyFLRW.continuityEquation_of_friedmann`, `CosmologyFLRW.FLRW.FriedmannSolution.continuityEquation`, `CosmologyFLRW.density_scaling`, `CosmologyFLRW.deSitterScaleFactor`; bridges `Unification.Physlib.RelativityBridges.simultaneity_timelike_iff_causalCharacter`, `Unification.Physlib.RelativityBridges.simultaneity_properTime_boost_and_sq`, `Unification.Physlib.RelativityBridges.schwarzschild_gttOut_eq_redshift_sq`, `Unification.Physlib.RelativityBridges.kerrNewman_blStaticFactor_eq_gttOut`, `Unification.Physlib.RelativityBridges.conservedFLRW_continuity_iff_physlib`, `Unification.Physlib.RelativityBridges.conservedFLRW_of_friedmannSolution`, `Unification.Physlib.RelativityBridges.deSitterHubble_and_radius_eq_physlib`. |
| `RelativeEntropy.lean` | `QuantumInfo/ForMathlib/HermitianMat/{Trace,Inner,CFC}.lean`, `States/Mixed/MState.lean`, `Entropy/{VonNeumann,Relative}.lean` | `HermitianMat.traceLeft`, `HermitianMat.traceRight`, `HermitianMat.log`, `MState.traceLeft`, `MState.traceRight`, `MState.prod`, `Sᵥₙ_nonneg`, `Sᵥₙ_le_log_d`, `Sᵥₙ_eq_neg_trace_log`, `qConditionalEnt`, `qMutualInfo`, `qMutualInfo_symm`, `inner_log_sub_log_nonneg`, `qRelativeEnt`, `qRelativeEnt_ker`, `qRelEntropy_self`; bridges `Unification.Physlib.RelativeEntropyBridges.mstate_partialTrace_eq_pageCurve`, `Unification.Physlib.RelativeEntropyBridges.ofClassical_traceRight_eq_fstMarginal`, `Unification.Physlib.RelativeEntropyBridges.ofClassical_traceLeft_eq_sndMarginal`, `Unification.Physlib.RelativeEntropyBridges.qRelativeEnt_ofClassical_eq_klDiv`, `Unification.Physlib.RelativeEntropyBridges.qMutualInfo_ofClassical_eq_mutualInfo`, `Unification.Physlib.RelativeEntropyBridges.gibbsClausius_relaxation_eq_qRelativeEnt`. |
| `QuantumMechanics.lean` | `Physlib/QuantumMechanics/Operators/{Symmetric,Covariance,Uncertainty}.lean`, `StateObservables/{IsEigenvector,ExpectedValue,Variance}.lean`, `PhyslibAlpha/ProbabilisticTheory/Measurement/{EffectValuedMeasure,BornRule}.lean` | `QuantumOperators.expectedValue`, `QuantumOperators.variance`, `QuantumOperators.standardDeviation`, `QuantumOperators.covariance`, `QuantumOperators.state_uncertainty_squared_with_covariance_of_centered_commutator`, `QuantumOperators.state_uncertainty_of_centered_commutator`, `EffectValuedMeasure`, `EffectValuedMeasure.ofFintype`, `EffectValuedMeasure.probabilityLaw`; bridges `Unification.Physlib.QuantumMechanicsBridges.expectedValue_and_variance_eq_obs`, `Unification.Physlib.QuantumMechanicsBridges.diagonal_standardDeviation_eq_energySpread`, `Unification.Physlib.QuantumMechanicsBridges.probabilityLaw_ofPOVM_singleton`. |

| Port declaration (under `Unification.Physlib`) | Statement and input fields |
| --- | --- |
| `minkowskiMatrix.as_diagonal` | The matrix is diagonal with signs `(+,-,…,-)`. |
| `minkowskiMatrix.inl_inl`, `inr_inr`, `inl_inr`, `inr_inl` | The time block is the identity, the spatial block is minus the identity, and the cross blocks are zero. |
| `minkowskiMatrix.sq`, `eq_transpose` | The matrix is its own inverse and transpose. |
| `LorentzGroup.mem_iff_self_mul_dual`, `mem_iff_dual_mul_self` | Membership is equivalent to a right or a left inverse given by the Minkowski dual. |
| `LorentzGroup.mem_iff_transpose_mul_minkowskiMatrix_mul_self` | Membership is equivalent to preserving the Minkowski matrix. |
| `LorentzGroup.γ_sq`, `boost_mem` | At subluminal speed, the squared Lorentz factor is `1 / (1 - β²)` and the boost belongs to the Lorentz group. |
| `minkowskiProduct_toCoord` | The Minkowski product is the time product minus the spatial dot product. |
| `HermitianMat.H`, `HermitianMat.ext` | The underlying matrix is Hermitian by the subtype proof, and underlying matrices determine the subtype. |
| `HermitianMat.mat_add`, `mat_sub`, `mat_zero`, `mat_one`, `mat_finset_sum` | The underlying matrix map preserves addition, subtraction, zero, one and finite sums. |
| `HermitianMat.le_iff`, `zero_le_iff` | Order is positive semidefiniteness of the difference, and nonnegativity is positive semidefiniteness of the underlying matrix. |
| `HermitianMat.inner_def`, `diagonal_mat` | The inner product is the real part of the trace pairing, and the underlying diagonal matrix has the supplied real diagonal. |
| `ProbDistribution.mk'_apply`, `sum_eq_one` | The constructor preserves the input probabilities, and the normalization subtype proof gives sum one. |
| `MState.psd`, `MState.tr'`, `MState.m_inj` | `nonneg` gives positive semidefiniteness, `tr` and `nonneg` give complex trace one, and the underlying matrix determines the state. |
| `MatrixMap.stdBasis_repr`, `kron_def` | The standard basis coordinates are the entries, and the Kronecker map has the entrywise expansion in matrix units. |
| `MatrixMap.conj_apply`, `conj_single_apply`, `conj_kron_one_apply` | Conjugation acts by `Y X Yᴴ`, has the corresponding product on matrix units and agrees with conjugation by `Y ⊗ I` after amplification. |
| `MatrixMap.conj_isPositive`, `conj_isCompletelyPositive` | Matrix conjugation preserves positivity before and after every finite amplification. |
| `CPTPMap.isPositive`, `apply_m` | The field `cp` gives positivity at ancillary dimension one, and applying the channel acts on the state's matrix by its linear map. |

The port results use mathematical inputs only.

[upstream]: https://github.com/leanprover-community/physlib/tree/1b49d81f276190985bdbfa272af364e2db43965d
[lean435]: https://github.com/leanprover/lean4/releases/tag/v4.35.0

## Upstream license

<details>
<summary>Apache License, Version 2.0</summary>

```text
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

</details>
