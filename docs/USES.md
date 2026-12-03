# Ways to Use the Library and Results

The repository is built to be reused piecemeal as well as read as one chain. Each section below describes a concrete way to apply the theorems or build on the Lean files, and lists the exact files and theorem names to start from.

---

## 1. The separating test as an experimental and numerical assay

Given any three-way response table (state $\times$ drive $\times$ readout) of cut dimension $c$, pick three $c \times c$ slices $(M_0, M_1, M_2)$ with $M_0$ well-conditioned and compute the finite commutator (`Whole.separatingTest`) in $O(c^3)$ arithmetic:

$$S(M_0, M_1, M_2) = M_1 \, \mathrm{adj}(M_0) \, M_2 - M_2 \, \mathrm{adj}(M_0) \, M_1.$$

By `Whole.separatingTest_simultaneous_diagonal` and `Whole.separatingTest_limit_real`, $S = 0$ on every bank of $c$ independent channels $M_i = U D_i V$ and on every limit of such banks. Conversely, $S \neq 0$ certifies that the response law is not part-by-part (`QuantumClassical.carriesWhole_of_separatingTest`) and that its border rank strictly exceeds $c$ (`CodeShadow.borderRank_gt_cut_of_triangleContent`).

### Concrete data settings

- **Turbulence data (DNS or laboratory PIV/PTV):** polarise the quadratic forcing-to-velocity or triad-transfer response across a retained wavevector sector, evaluate $S$ on three probe slices, and verify that changing viscosity $\nu$ leaves the polarised quadratic tensor unchanged (`Whole.symBilinearOfQuad_indep_linear`, `Triads.navierStokes_symBilinear_indep_viscosity`, `Triads.nsSlicesR_separatingTest_eq`, `Triads.truncated_navierStokes_carries_triangle_content`) while lowering the active side $\mathrm{Re}$ (`Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells`).
- **Neural recordings:** from paired-perturbation multi-unit or optical voltage-imaging response tables, test $S \neq 0$ across states and compare the high-dimensional coupled response against low-dimensional behavioural or spike-code readouts (`CodeShadow.triangleObstruction`, `CodeShadow.shadow_vs_decoherence_contrast`, `CodeTiming.CodeLayer`).
- **Protein or tissue response tables:** on bioelectric voltage-dye tables across gap-junctionally coupled tissue or allosteric double-mutant / double-perturbation residue tables, test $S \neq 0$ at a single size $c$ and, across sizes, test the parameter-free scaling $r \sim c^{9/8}$ against the independent-channel baseline $r = c$ (`OBJECTIONS.md` #5 and #6). Note that purely ohmic endpoint-difference drive $G_{ij}(V_i - V_j)$ has identically zero closed-triangle sum (`Whole.ohmic_triangle_sum_zero`) and serves as a built-in negative control.

### Why a clocked/unclocked contrast is mandatory

A clocked digital computer multiplying matrices also yields $S \neq 0$, because its central clock schedules products sequentially (`OBJECTIONS.md` #21; `Whole.clockEquiv_entry_not_invariant`, `Clocks.entry_not_shiftInvariant`). The test separates a coupled whole from any $c$-channel factorisation; to test the thesis on a physical or living system, pair the assay with a **clocked/unclocked contrast**:

- Measure $S$ and the effective separated-product rank $r$ vs cut rank $c$ in the native unpaced regime.
- Repeat on the same system under rigid external pacing, global voltage clamp, uniform screening, or raised synchronising dissipation (`QuantumClassical.ClockedSinglePartLaw.partByPart`, `Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells`), where imposing a central clock should collapse $S \to 0$ (or shrink the unclocked side toward $r = c$).
- Because noisy matrices inflate rank and $\mathrm{adj}(M_0)$ amplifies ill-conditioning (`OBJECTIONS.md` #6 and #20), report the condition number of $M_0$, fix the singular-value noise floor before fitting, and compare $\|S\|$ against a trial-shuffled null distribution.

**Files to start from:** `Whole/SeparatingTest.lean`, `Whole/Objections.lean`, `Unification/QuantumClassical.lean`, `Unification/Triads.lean`, `OBJECTIONS.md` (items 5, 6, 18, 20, 21), `rust/src/whole.rs`.

---

## 2. `Jacobson.lean` and `Geometry.lean` as a base for formal general relativity in Lean

`Unification/Geometry.lean` and `Unification/Jacobson.lean` do not depend on turbulence, clocks, or any hypothesis from `Hinge.lean`. They form a standalone, sorry-free Lean 4 + Mathlib coordinate-GR library that can be imported directly for other Lorentzian-geometry projects:

- **Coordinate metric and curvature API (`Unification/Geometry.lean`):** `Metric.ofComponents` builds a smooth inverse metric inside `Matrix (Fin d) (Fin d) (Scalar d)` from smooth components with $\det g(p) \neq 0$; `firstKind`, `gamma`, `riemann`, `ricci`, `scalarCurvature`, and `einsteinTensor` compute all standard tensors with `gamma_symm`, `riemann_skew`, `first_bianchi`, `ricci_symmetric`, `contracted_bianchi_normal`, and `einstein_divergence_zero` already proved.
- **Null-cone algebra (`Unification/Jacobson.lean`):** `symm_eq_smul_minkowski_of_null_vanish` works in any dimension $d \ge 3$ and any proof requiring that a symmetric tensor vanishing on null vectors be proportional to $g_{ab}$.
- **Congruence optics and focusing (`Unification/Geometry.lean`):** `expansion_transport`, `optical_cube_zero`, `raychaudhuri_focusing`, `affine_expansion_derivative`, and `area_second_derivative` provide a ready starting point for formalising the Null Energy Condition (NEC) focusing theorem, conjugate-point bounds, linearised Einstein perturbations, or exact coordinate verifications of Schwarzschild and FLRW metrics via `Metric.ofComponents`.

**Files to start from:** `Unification/Geometry.lean`, `Unification/Jacobson.lean`, [JACOBSON.md](JACOBSON.md).

---

## 3. The quantum-from-records chain for teaching

`Unification/Quantum.lean` and the seven files under `Unification/Quantum/` form a self-contained, machine-checked course in finite-dimensional quantum mechanics that requires only finite linear algebra and basic calculus — no unbounded operators, no measure-theoretic spectral theorem, and no postulated Born rule.

A natural teaching sequence through the files:

1. **Gauge symmetry and loop records:** `Unification/Clocks.lean` (`shiftInvariant_iff_factors_through_cycles`, `entry_not_shiftInvariant`) followed by `Unification/Quantum/Records.lean` (`clockRecord_iff_closedLoops`, `wordTrace_clockRecord`, `closed_walk_trace`). Shows why matrix traces are the natural observables when part clock origins are unfixed.
2. **States as density matrices and purification:** `Unification/Quantum/States.lean` (`trace_recordDensity`, `record_density_unique`, `record_hilbert_realization`, `pure_projector`, `pure_born_probability`). Derives density matrices, GNS-style purification on $\mathbb{C}^{n^2}$, and $|\langle \psi, e\rangle|^2$ directly from positivity on $A^\dagger A$.
3. **Busch's Born rule from effect additivity:** `Unification/Quantum/Effects.lean` (`exists_cone_extension`, `exists_record_extension`, `born_rule`, `projective_born_rule`) and `Unification/Quantum.lean` (`born_unitary_transport`). A short, complete proof of the finite-dimensional POVM Born rule (far simpler than Gleason's theorem).
4. **Commutator dynamics and semiclassical limit:** `Unification/Quantum/Dynamics.lean` (`weyl_sine_bracket`, `rescaled_weyl_bracket`, `poisson_coefficient_limit`, `lax_isospectral`, `von_neumann_solution`, `propagator_preserves_density`) and `Unification/Quantum/Scale.lean` (`record_side_classical_limit`). Shows $\hbar = 2\pi / N$, unitary evolution, and the Poisson limit concretely on $\mathbb{Z}/N\mathbb{Z}$.
5. **Entanglement and tripartite non-factorisability:** `Unification/Quantum/Entanglement.lean` (`product_iff_schmidt_one`, `reduced_pure_iff_product`, `reduced_projector_iff_product`, `multiplication_cut_ranks`, `multiplication_product_lower_bound`, `separating_excludes_channel_closure`). Connects standard bipartite Schmidt rank and purity directly to tripartite cut-vs-whole complexity.

**Files to start from:** `Unification/Quantum.lean`, `Unification/Quantum/Records.lean`, `Unification/Quantum/States.lean`, `Unification/Quantum/Effects.lean`, `Unification/Quantum/Dynamics.lean`, `Unification/Quantum/Scale.lean`, `Unification/Quantum/Entanglement.lean`.

---

## 4. Registration-cost and bandwidth bounds for record-keeping systems

Any physical system that writes irreversible records into a finite memory coupled to a thermal bath — sensors, neural circuits, biological signalling pathways, or digital hardware — obeys the bounds in `Landauer.lean`, `Registration.lean`, `CodeShadow.lean`, `CodeTiming.lean`, and `Speculative/Consciousness.lean`:

- **Memory erasure and write/reset cycles:** `Landauer.heat_ge_of_second_law` ($Q \ge k_B T (S(p) - S(q))$), `Landauer.landauer_m_bit_erasure` ($Q \ge m k_B T \ln 2$), and `Landauer.BitRegistrationCycle.totalHeat_ge_landauer` (copying onto a blank cell costs $\ge 0$, resetting costs $\ge k_B T \ln 2$). `Landauer.MemoryRegistrarModel.toRegistrar` turns any concrete cycle model into a `Registration.Registrar`.
- **Whole vs shadow architecture trade-off:** for a coupled system with border rank $r$ (or $n^{9/4}$ scaling) and a $k$-dimensional shadow encoder, `CodeShadow.shadow_registration_cost_le` bounds shadow writes at $\le k \cdot k_B T \ln 2$, `Registration.whole_to_cut_heat_ratio_ge` proves whole-to-cut heat grows at least as $n^{1/4}$, and `CodeShadow.intelligence_resists_decoherence` / `intelligence_resists_decoherence_of_cut` formalise why recording a low-dimensional rate-independent shadow beats full state readout on both energy and preservation of coupled dynamics.
- **Bandwidth-limited sensors and brains:** `CodeTiming.CodeLayer` models a thresholded, bandwidth-capped encoder ($\dot{t} = \min(v/\theta, B)$). Use `push_writes_record_of_bandwidth_window` and `push_writes_record_unsaturated` for minimum stimulus duration to emit a record, `highway_hypnosis_interval` for inter-event divergence at low input rate, and `time_dilation_ratio_tendsto_zero` / `upstream_fraction_tendsto_one` / `Speculative.Consciousness.hinge_recordTime_blind_above_saturation` for saturation blindness under overload.

**Files to start from:** `Unification/Landauer.lean`, `Unification/Registration.lean`, `Unification/CodeShadow.lean`, `Unification/CodeTiming.lean`, `Speculative/Consciousness.lean`.

---

## 5. The entanglement-witness reading of $S \neq 0$

Under the Chitambar–Duan–Shi (2008) correspondence, SLOCC convertibility of tripartite pure states over $\mathbb{C}$ is identical to linear restriction of tensors (`OBJECTIONS.md` #4). In that dictionary:

- The diagonal law $D_r = \sum_{s=1}^r e_s \otimes e_s \otimes e_s$ is the $r$-level GHZ state $\mathrm{GHZ}_r$.
- The matrix-multiplication tensor `Quantum.multiplicationVector n` ($T_n$) is a closed triangle of three $n$-dimensional EPR pairs whose three bipartite cuts all have Schmidt rank $n^2$ (`Quantum.multiplication_cut_ranks`) yet cannot be written as a sum of $n^2$ product terms (`Quantum.multiplication_product_lower_bound`).
- The separating test `Whole.separatingTest` acts as a polynomial entanglement witness for tripartite tensors of arbitrary first-leg dimension: `Quantum.separating_excludes_channel_closure` and `Quantum.tensor_excluded_by_slices` prove that if any three selected slices give $S \neq 0$, the tensor lies outside the topological closure of `Quantum.productChannels` (states of border rank $\le c$, i.e. degenerations of $\mathrm{GHZ}_c$).
- `Quantum.triangleDensity` (`Unification/Quantum/Preparation.lean`) further turns any nonzero witness $S$ into a unitarily covariant density matrix $S^\dagger S / \mathrm{tr}(S^\dagger S)$ (`triangle_preparation`, `triangleDensity_conjugate`).

**Files to start from:** `Whole/SeparatingTest.lean`, `Whole/CutsVsWhole.lean`, `Unification/Quantum/Entanglement.lean`, `Unification/Quantum/Preparation.lean`, `Unification/CodeShadow.lean`.

---

## 6. Open problems a reader can take on

Each problem below is well-posed, sits directly at an explicit boundary of the current Lean proofs, and has clear starting files.

### 6.1 Global manifold Jacobson and second-order focusing

Lift `Unification/Geometry.lean` and `Unification/Jacobson.lean` onto Mathlib's smooth manifold library (`SmoothManifoldWithCorners`): construct the global Levi-Civita connection and geodesic exponential map, prove existence of Riemann normal coordinates (`NormalAt`) and local equilibrium null congruences (`Equilibrium`) at every point of a smooth Lorentzian manifold, replace the chart-identification fields `div_in_frame` and `dtrace_in_frame` with theorems, and bound the quadratic Raychaudhuri remainder beyond `integrated_linearized_area` (and its non-equilibrium shear-viscosity extension).

**Start from:** `Unification/Geometry.lean`, `Unification/Jacobson.lean`, [JACOBSON.md](JACOBSON.md).

### 6.2 Continuum Navier–Stokes beyond finite truncations

`Unification/Triads.lean` proves $S \neq 0$ for every finite Fourier truncation $K \supseteq K_w$ and packages the continuum limit as the explicit hypothesis `Triads.ContinuumTurbulenceBridge`. `Unification/InfiniteWhole.lean` proves `borderRank = ⊤` on finitely supported Fourier modes (`fullSymTriadLaw`) and finitely supported infinite matrices (`infMatMulLaw`). Open mathematical and formalisation steps:

- extend the triad/separating-test analysis from finitely supported Fourier modes to Sobolev/Besov spaces ($H^s(\mathbb{T}^3)$) and weak/strong Navier–Stokes solutions;
- prove trajectory convergence in $C([0,T], L^2 \oplus L^2)$ for the structure-preserving 3D matrix-fluid models on circle bundles over $S^2$ (currently open even by hand; `OBJECTIONS.md` #12);
- determine numerically or analytically whether dynamically selected response tables in forced 3D DNS exhibit $c \sim \mathrm{Re}^2$ and $r \sim \mathrm{Re}^{9/4}$ (`OBJECTIONS.md` #6 and #7).

**Start from:** `Unification/Triads.lean`, `Unification/InfiniteWhole.lean`, `Whole/BlockMul.lean`, `Whole/ZeitlinSphere.lean`, `Whole/RecordMatch.lean`, `OBJECTIONS.md` (items 1, 7, 9, 12).

### 6.3 Montgomery pair correlation and loop-ensemble spectra

Clock-free polynomial records are matrix traces (`Quantum.wordTrace_clockRecord`, `Quantum.clockRecord_iff_closedLoops`), while clocked single-part laws are diagonal (`QuantumClassical.singlePartLaw_partByPart`). Diagonal random ensembles have uncorrelated (Poisson) eigenvalue spacings, whereas noncommuting Hermitian/unitary matrix ensembles (GUE/CUE) exhibit level repulsion whose two-point pair correlation matches Montgomery's pair correlation conjecture for the nontrivial zeros of the Riemann zeta function. Formalising finite-$N$ unitary/Weyl trace identities, Haar-averaged loop moments, and testing whether unclocked Zeitlin / matrix-whole spectra exhibit GUE-type pair correlation against clocked diagonal controls is an open problem not yet touched in this library.

**Start from:** `Unification/Quantum/Records.lean`, `Unification/Quantum/Dynamics.lean`, `Unification/Clocks.lean`.

### 6.4 The curved-manifold step of the 3D Lie-bracket classification

On $\mathbb{R}^3$, the library machine-checks the full $\mathrm{SL}(3,\mathbb{R})$ equivariant jet classification: no pointwise bilinear vector law (`Whole.no_pointwise_law`), unique first-order trace-free contraction (`Whole.first_order_trace_free`, `Whole.first_solenoidal_law`, `Whole.first_order_antisymmetrization`), vanishing at every homogeneous order $r \neq 1$ (`Whole.no_higher_sl_law`, `Whole.no_higher_solenoidal_law`), and $C^2$ diffeomorphism pullback of the Lie bracket (`Whole.bracket_relabelling`). As recorded in `REPORT.md` and `OBJECTIONS.md` (#12), passing from flat $\mathbb{R}^3$ jets to a connected closed curved volume three-manifold remains a hand proof because Mathlib lacks Moser/Darboux volume coordinates, extension of local volume-preserving germs to global elements of $\mathrm{SDiff}_\mu^0$, a volume-preserving flow-box theorem for nonvanishing divergence-free vector fields, and continuity across the zero set. Formalising those four differential-geometric lemmas would complete the 3D uniqueness theorem end to end in Lean.

**Start from:** `Whole/NoPointwiseLaw.lean`, `Whole/FirstOrderLaw.lean`, `Whole/HigherOrder.lean`, `Whole/Bracket.lean`, `REPORT.md`, `OBJECTIONS.md` (item 12).
