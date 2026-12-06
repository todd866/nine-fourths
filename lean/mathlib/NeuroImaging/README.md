# NeuroImaging

Machine-checked magnetic resonance (MR) physics and neuroimaging core in Lean 4 + Mathlib, written in the repository's whole–record ontology. Every standard textbook result is stated and proved in standard imaging-science conventions and units so an MR physicist or neuroimaging scientist can read and use the formulas directly without first adopting the ontology; each module also proves its ontology theorems against the existing `Whole` and `Unification` APIs.

## Finalised Public API & Module Names

Downstream modules should import `NeuroImaging` (or individual submodules) and build on these finalised names:

| Module | Namespace | Key Types & Definitions | Key Exported Theorems |
| --- | --- | --- | --- |
| `NeuroImaging.Ontology` | `NeuroImaging.Ontology` | `pauliX`, `pauliY`, `pauliZ`, `blochDensity`, `blochMState`, `phaseRotationMat`, `phaseRotationUnitary`, `t2DephasingChannel`, `ImageRecord`, `ImageRegistration`, `blochPurityQ`, `transverseNormSqQ`, `Conjecture_TransverseCoherenceIsWhole`, `Conjecture_BiologicalCutsPayLandauer`, `Conjecture_BOLDFilteredRecord` | `blochDensity_eq_pauli`, `blochDensity_offDiag`, `blochDensity_trace`, `blochDensity_isHermitian`, `blochDensity_posSemidef`, `blochDensity_defines_record`, `blochDensity_purity`, `phaseRotation_blochDensity`, `phaseRotationUnitary_reversible`, `t2Dephasing_blochDensity`, `t2Dephasing_eq_generator_flow`, `t2Dephasing_solves_gksl`, `t2Dephasing_purity_lt`, `t2Dephasing_irreversible`, `completeDephasing_blockDiagonalises`, `imageRecord_landauer_floor`, `finite_voxel_channel_lower`, `voxel_diagonal_is_partByPart` |
| `NeuroImaging.Spin` | `NeuroImaging.Spin` | `Vec3`, `mkVec3`, `normSq3`, `transverseNormSq`, `rotZ`, `rotX`, `rotY`, `Nucleus`, `NucleusSpec`, `nucleusSpec`, `gammaBarMHzPerT`, `gammaRadPerST`, `larmorOmega`, `larmorFreqMHz`, `larmorFreqMHzQ`, `zeemanHamiltonian`, `larmorUnitary`, `zeemanEnsemble`, `thermalPolarisation`, `equilibriumM0`, `curieM0`, `curieM0Q`, `thermalEquilibriumDensity` | `rotZ_add`, `rotZ_preserves_normSq3`, `rotX_add`, `rotX_preserves_normSq3`, `rotY_add`, `rotY_preserves_normSq3`, `gammaBarMHzPerT_ne_zero`, `larmorOmega_eq_two_pi_freq`, `precession_expectation_is_rotZ`, `larmor_precession_is_reversible_whole`, `boltzmann_polarisation_eq_tanh`, `tanh_high_temp_nonneg_bound`, `tanh_high_temp_error`, `equilibriumM0_curie_error`, `thermalEquilibrium_isDiag_and_psd` |
| `NeuroImaging.Bloch` | `NeuroImaging.Bloch` | `BlochParams`, `BlochParams.PhysicalRelaxation`, `IsBlochSolution`, `toRotatingFrame`, `fromRotatingFrame`, `freeRelaxation`, `flipAngle`, `flipAngleQ`, `rfPulseX`, `rfPulseY`, `rfPulseXMat`, `rfPulseXUnitary`, `spoiledStepMz`, `spoiledSteadyMz`, `spoiledSteadyTransverse`, `spoiledSteadyMzQ`, `spoiledSteadyTransverseQ`, `ernstAngle` | `isBlochSolution_iff_rotating`, `freeRelaxation_zero`, `freeRelaxation_add`, `freeRelaxation_solves`, `freeRelaxation_unique`, `rfPulseX_pi_half_equilibrium`, `rfPulseY_pi_half_equilibrium`, `rfPulseX_pi_inverts_z`, `rfPulseX_blochDensity`, `rfPulseX_is_reversible_whole`, `freeRelaxation_transverse_matches_t2Dephasing`, `spoiledSteadyMz_unique_fixed_point`, `spoiledSteadyTransverse_at_ernstAngle`, `ernstAngle_maximises_spoiledSignal` |
| `NeuroImaging.Echo` | `NeuroImaging.Echo` | `transverseComplex`, `SpinEnsemble`, `fidIsochromat`, `fidSignal`, `invT2Star`, `T2Star`, `T2StarQ`, `LorentzianT2StarScope`, `spinEchoIsochromat`, `spinEchoSignal`, `staticSpinEcho`, `randomPhaseExpectation`, `cpmgBlock`, `cpmgIsochromat`, `cpmgSignal`, `stimulatedEchoPathwayY` | `transverseComplex_freeRelaxation`, `transverseComplex_rfPulseX_pi`, `transverseComplex_rfPulseY_pi`, `fid_norm_le_t2_envelope`, `T2Star_le_T2`, `T2Star_lt_T2`, `lorentzianT2Star_decay`, `spinEchoIsochromat_eq`, `spinEcho_refocuses_static_offsets`, `spinEcho_pure_static_perfect_recovery`, `randomPhase_normSq_identity`, `randomPhase_strict_decay`, `independentRandomPhase_echo_decays`, `no_pulse_restores_irreversible_dephasing`, `cpmgEcho_refocuses_all_n`, `stimulatedEcho_exact_decomposition` |
| `NeuroImaging.KSpace` | `NeuroImaging.KSpace` | `kRadDiscrete`, `kCyclesDiscrete`, `kStepQ`, `ContinuumKSpaceTrajectory`, `fov`, `resolution`, `fovQ`, `resolutionQ`, `kSpaceSignal1D`, `reconstructImage1D`, `kSpaceSignal3D`, `reconstructImage3D`, `foldObject`, `undersampleKSpace`, `snrVoxel`, `snrSqQ`, `JohnsonNyquistNoiseModel`, `kSpaceRegistration` | `continuumKSpace_constant_gradient`, `fov_eq_N_mul_resolution`, `dft1D_inversion`, `kSpace3D_inversion`, `undersampleKSpace_eq_dft_fold`, `aliasing_wrapAround`, `nyquist_no_aliasing`, `aliasing_creates_record_collision`, `kSpace1D_hermitian_symmetry`, `kSpace3D_hermitian_symmetry`, `partialFourier_reconstructs_real_object`, `uncorrelated_avg_variance`, `snr_scales_voxelVolume_and_sqrt_time`, `snr_discrete_averages`, `kSpace_registration_landauer_floor`, `kSpace_channel_rank_lower` |
| `NeuroImaging.Sequences` | `NeuroImaging.Sequences` | `spgrSignal`, `spgrSignalQ`, `spinEchoSignal`, `spinEchoSignalQ`, `spinEchoSignalExact`, `inversionRecoveryMz`, `inversionRecoveryMzQ`, `nullPointTI`, `ContrastRegime` | `spgrSignal_from_bloch`, `spgrSignal_maximised_at_ernst`, `spinEchoSignal_from_bloch`, `spinEchoSignalExact_from_bloch`, `inversionRecovery_from_bloch`, `inversionRecovery_null_point_iff`, `inversionRecovery_sign_around_null`, `t1w_shorter_T1_brighter`, `t2w_longer_T2_brighter`, `pdw_higher_M0_brighter`, `pdw_long_TR_limit`, `inversion_nulling_in_record_kernel` |
| `NeuroImaging.Axioms` | `NeuroImaging.Axioms` | Exact rational golden vectors & central `#print axioms` checks | `golden_blochPurityQ`, `golden_larmorFreqMHzQ_3T`, `golden_curieM0Q`, `golden_flipAngleQ`, `golden_spoiledSteady_ernst345`, `golden_T2StarQ`, `golden_kSpaceQ`, `golden_snrSqQ`, `golden_sequencesQ` |

---

## Module-by-Module Guide

### 1. `Ontology.lean` — Bloch Density Operator, Dephasing Channels, and Finite Records

* **Standard physics formulas:**
  * Spin-1/2 ensemble density matrix: $\rho = \frac{1}{2}(I + m_x \sigma_x + m_y \sigma_y + m_z \sigma_z)$, positive semidefinite for $m_x^2 + m_y^2 + m_z^2 \le 1$, unit trace, purity $\mathrm{Tr}(\rho^2) = \frac{1}{2}(1 + m_x^2 + m_y^2 + m_z^2)$.
  * Off-diagonal transverse coherence: $\rho_{01} = \frac{1}{2}(m_x - i m_y)$.
  * Unitary $z$-phase rotation: $U(\varphi) = \mathrm{diag}(e^{i\varphi/2}, e^{-i\varphi/2})$ rotates $(m_x, m_y)$ clockwise by $\varphi$.
  * $T_2$ dephasing channel: scales off-diagonal entries by $e^{-t/T_2}$, solves the GKSL Lindblad equation with jump operator $\sqrt{1/(2 T_2)}\,\sigma_z$, and block-diagonalises $\rho \mapsto \mathrm{diag}(\rho)$ as $t \to \infty$ (Choi rank $2$).
* **Ontology reading:**
  Reuses `Unification.DephasingChannel`, `Unification.DephasingGenerator`, `Unification.Physlib.ChoiKraus`, `Unification.Physlib.ReversibleUnitary`, `Unification.Quantum.States`, `Unification.Registration`, `Whole.RecordRank`, and `Unification.QuantumClassical` without redefining whole, cut, record, registration, or Landauer cost. Proves that unitary phase rotation is reversible (`phaseRotationUnitary_reversible`), whereas $T_2$ dephasing strictly reduces purity (`t2Dephasing_purity_lt`) and admits no CPTP inverse (`t2Dephasing_irreversible`). Finite imaging records (`ImageRecord`) pay the Landauer heat floor (`imageRecord_landauer_floor`) and obey the channel-rank lower bound (`finite_voxel_channel_lower`).
* **Scope & CONJECTURE:**
  The channel, purity, and Landauer theorems are exact for finite-dimensional spin-1/2 density operators and finite registrars. Macroscopic biological identifications (`Conjecture_TransverseCoherenceIsWhole`, `Conjecture_BiologicalCutsPayLandauer`, `Conjecture_BOLDFilteredRecord`) are explicitly labelled `CONJECTURE`.

### 2. `Spin.lean` — Spin-1/2 in $B_0$, Larmor Precession, and Curie Magnetisation

* **Standard physics formulas:**
  * Larmor frequency: $\omega_0 = \gamma B_0$ (rad/s), $f_0 = \bar{\gamma} B_0$ (MHz for $B_0$ in T), with tabulated signed $\bar{\gamma} = \gamma/(2\pi)$ (IUPAC 2001 / Bernstein et al. 2004):
    * $^1\mathrm{H}$ (spin $1/2$): $+42.577478\ \mathrm{MHz/T}$
    * $^{13}\mathrm{C}$ (spin $1/2$): $+10.7084\ \mathrm{MHz/T}$
    * $^{23}\mathrm{Na}$ (spin $3/2$): $+11.262\ \mathrm{MHz/T}$
    * $^{31}\mathrm{P}$ (spin $1/2$): $+17.235\ \mathrm{MHz/T}$
    * $^{19}\mathrm{F}$ (spin $1/2$): $+40.078\ \mathrm{MHz/T}$
    * $^{129}\mathrm{Xe}$ (spin $1/2$): $-11.777\ \mathrm{MHz/T}$
  * Precession: $U(t) = e^{i(\omega_0 t / 2)\sigma_z}$ rotates $(M_x, M_y, M_z)$ by `rotZ (ω₀ t)` (`precession_expectation_is_rotZ`).
  * Thermal polarisation (Boltzmann distribution via `Unification.Physlib.CanonicalEnsemble`): $P = \tanh\!\left(\frac{\hbar \gamma B_0}{2 k_B T}\right)$ (`boltzmann_polarisation_eq_tanh`), with exact high-temperature error bound $|\tanh x - x| \le |x|^3 / 3$ (`tanh_high_temp_error`).
  * Equilibrium magnetisation (Curie law): $M_0 = n \frac{\hbar \gamma}{2} \tanh\!\left(\frac{\hbar \gamma B_0}{2 k_B T}\right) \approx \frac{n \hbar^2 \gamma^2 B_0}{4 k_B T}$ with exact cubic remainder bound (`equilibriumM0_curie_error`).
* **Ontology reading:**
  Free Larmor precession is unitary and reversible (`larmor_precession_is_reversible_whole`); thermal equilibrium is diagonal in the Zeeman basis (`thermalEquilibrium_isDiag_and_psd`), fixed by complete dephasing.
* **Scope:**
  Exact for non-interacting spin-1/2 Zeeman ensembles; quadrupolar coupling for spin-$3/2$ $^{23}\mathrm{Na}$ is noted in `NucleusSpec.spinTwice = 3` and left to downstream quadrupolar modules.

### 3. `Bloch.lean` — Bloch Equations, Rotating Frame, RF Pulses, and Ernst Angle

* **Standard physics formulas:**
  * Bloch ODE (`IsBlochSolution`):
    $$\frac{dM_x}{dt} = \omega M_y - \frac{M_x}{T_2}, \qquad \frac{dM_y}{dt} = -\omega M_x - \frac{M_y}{T_2}, \qquad \frac{dM_z}{dt} = \frac{M_0 - M_z}{T_1}.$$
  * Rotating frame at $\omega_{\mathrm{rf}}$ shifts $\omega_0 \mapsto \Delta\omega = \omega_0 - \omega_{\mathrm{rf}}$ (`isBlochSolution_iff_rotating`).
  * Exact closed-form free relaxation (`freeRelaxation`), proved to solve the ODE (`freeRelaxation_solves`) and to be unique for every initial condition (`freeRelaxation_unique`).
  * Ideal RF pulse flip angle $\alpha = \gamma B_1 \tau$ (`flipAngle`), acting as exact $SO(3)$ rotation (`rfPulseX`, `rfPulseY`) and $SU(2)$ unitary conjugation (`rfPulseX_blochDensity`).
  * Spoiled steady state ($E_1 = e^{-\mathrm{TR}/T_1}$):
    $$M_{z,\mathrm{ss}} = \frac{M_0 (1 - E_1)}{1 - E_1 \cos\alpha}, \qquad M_{xy,\mathrm{ss}} = \frac{M_0 (1 - E_1)\sin\alpha}{1 - E_1 \cos\alpha},$$
    globally maximised over all $\alpha \in \mathbb{R}$ at the Ernst angle $\alpha_E = \arccos E_1$ (`ernstAngle_maximises_spoiledSignal`).
* **Ontology reading:**
  RF pulses are unitary, purity-preserving, reversible whole operations (`rfPulseX_is_reversible_whole`); on-resonance $T_2$ transverse decay coincides with `Ontology.t2DephasingChannel` (`freeRelaxation_transverse_matches_t2Dephasing`).
* **Scope:**
  Hard (instantaneous) RF pulse approximation; radiation damping and diffusion terms are excluded from the single-isochromat ODE.

### 4. `Echo.lean` — FID, $T_2^*$, Hahn Spin Echo, CPMG, and Stimulated Echo

* **Standard physics formulas:**
  * FID envelope bound for any finite isochromat ensemble: $\|\mathrm{FID}(t)\| \le \|m_0\| e^{-t/T_2}$ (`fid_norm_le_t2_envelope`).
  * Effective transverse relaxation rate: $1/T_2^* = 1/T_2 + \gamma \Delta B_0$, with $0 < T_2^* \le T_2$ (`T2Star_le_T2`) and explicit Lorentzian continuum scope (`LorentzianT2StarScope`, `lorentzianT2Star_decay`).
  * Hahn spin echo ($180^\circ_x$ at $\tau$): exact cancellation of all static offsets $\Delta\omega_i$ at $\mathrm{TE} = 2\tau$ for any finite ensemble, yielding $\overline{m_0} e^{-2\tau / T_2}$ (`spinEcho_refocuses_static_offsets`).
  * Environment-coupled random phase model (`Unification.Landauer.ProbDist`): exact variance-drop identity (`randomPhase_normSq_identity`), strict decay $\|\mathbb{E}[e^{i\varphi}]\| < 1$ (`randomPhase_strict_decay`), independent two-interval echo decay $|\mathbb{E}[e^{i\varphi}]|^2 < 1$ (`independentRandomPhase_echo_decays`), and non-restorability by any pulse or CPTP inverse (`no_pulse_restores_irreversible_dephasing`).
  * Meiboom–Gill CPMG ($90^\circ_x - (\tau - 180^\circ_y - \tau)_n$): every echo $n$ refocuses all static offsets with $-i M_0 e^{-2n\tau/T_2}$ (`cpmgEcho_refocuses_all_n`).
  * Stimulated echo ($90^\circ - \tau - 90^\circ - \mathrm{TM} - 90^\circ - \tau$): exact decomposition into the refocused $\frac{1}{2} M_0 e^{-2\tau/T_2} e^{-\mathrm{TM}/T_1}$ component plus the $\cos(2\Delta\omega \tau)$ dephased component (`stimulatedEcho_exact_decomposition`).
* **Ontology reading:**
  Static off-resonance dephasing is a reversible re-labelling of the whole (fully undone by the $180^\circ$ echo, `spinEcho_pure_static_perfect_recovery`), whereas stochastic environment phase coupling is irreversible record formation (`no_pulse_restores_irreversible_dephasing`).
* **Scope:**
  Exact for finite isochromat ensembles and finite environment phase distributions; continuum exponential $T_2^*$ decay is scoped to Lorentzian field-inhomogeneity spectra (`LorentzianT2StarScope`).

### 5. `KSpace.lean` — Gradients, k-Space DFT, Nyquist Aliasing, Partial Fourier, and SNR

* **Standard physics formulas:**
  * Gradient k-space trajectory: $k(t) = \gamma \int_0^t G(t')\,dt'$ (rad/m) and $\bar{k}(t) = \frac{\gamma}{2\pi}\int_0^t G(t')\,dt'$ (cycles/m) (`kRadDiscrete`, `kCyclesDiscrete`, `ContinuumKSpaceTrajectory`, `continuumKSpace_constant_gradient`).
  * Sampling geometry: $\mathrm{FOV} = 1/\Delta k$, $\Delta x = 1/(2 k_{\max})$, and $\mathrm{FOV} = N \Delta x$ for $k_{\max} = N\Delta k / 2$ (`fov_eq_N_mul_resolution`).
  * Finite 1D (`ZMod.dft`) and 3D (`Whole.RecordGrid.gridPhase`) Fourier encoding and exact inversion (`dft1D_inversion`, `kSpace3D_inversion`).
  * Nyquist and aliasing as exact wrap-around: stride-$r$ k-space undersampling reconstructs $\sum_{j=0}^{r-1} \rho(x + jN)$ (`aliasing_wrapAround`), giving exact reconstruction when object support fits inside one FOV (`nyquist_no_aliasing`).
  * Partial Fourier / Hermitian symmetry for real objects: $S[-k] = \overline{S[k]}$ in 1D (`kSpace1D_hermitian_symmetry`) and 3D (`kSpace3D_hermitian_symmetry`), enabling exact half-k-space reconstruction (`partialFourier_reconstructs_real_object`).
  * Receiver thermal-noise SNR scaling: $\mathrm{SNR} \propto \Delta V \sqrt{T_{\mathrm{acq}}}$ (`snr_scales_voxelVolume_and_sqrt_time`), proved with exact finite uncorrelated averaging (`uncorrelated_avg_variance`, `snr_discrete_averages`) and continuum Johnson–Nyquist scope (`JohnsonNyquistNoiseModel`). Here "thermal noise" refers strictly to **measurement thermal noise** (receiver coil and sample Johnson–Nyquist fluctuations), not natural biological variation.
* **Ontology reading:**
  An $N$-sample k-space acquisition is a finite registration (`kSpaceRegistration`) of the spatially extended spin whole paying at least $N k_B T \ln 2$ in Landauer heat (`kSpace_registration_landauer_floor`); resolving $N$ independent voxels requires at least $N$ channels (`kSpace_channel_rank_lower`), and undersampling ($r \ge 2$) produces exact record collisions (`aliasing_creates_record_collision`).
* **Scope:**
  Exact for finite discrete Cartesian grids (1D `ZMod N`, 3D `Whole.RectGrid`) and uncorrelated receiver thermal noise; non-Cartesian gridding and continuous-time Johnson–Nyquist spectral density are represented via `ContinuumKSpaceTrajectory` and `JohnsonNyquistNoiseModel`.

### 6. `Sequences.lean` — SPGR, Spin Echo, Inversion Recovery, and Contrast Weighting

* **Standard physics formulas:**
  * SPGR / FLASH: $S = M_0 \sin\alpha \frac{1 - e^{-\mathrm{TR}/T_1}}{1 - e^{-\mathrm{TR}/T_1}\cos\alpha} e^{-\mathrm{TE}/T_2^*}$, derived from Bloch (`spgrSignal_from_bloch`) and maximised at the Ernst angle (`spgrSignal_maximised_at_ernst`).
  * Spin echo: $S = M_0 (1 - e^{-\mathrm{TR}/T_1}) e^{-\mathrm{TE}/T_2}$ (`spinEchoSignal_from_bloch`) and exact finite-$\mathrm{TE}$ form $M_0 (1 - 2 e^{-(\mathrm{TR}-\mathrm{TE}/2)/T_1} + e^{-\mathrm{TR}/T_1}) e^{-\mathrm{TE}/T_2}$ (`spinEchoSignalExact_from_bloch`).
  * Inversion recovery: $M_z(\mathrm{TI}) = M_0 (1 - 2 e^{-\mathrm{TI}/T_1})$ (`inversionRecovery_from_bloch`), unique null point $\mathrm{TI}_{\mathrm{null}} = T_1 \ln 2$ (`inversionRecovery_null_point_iff`), and sign change across $\mathrm{TI}_{\mathrm{null}}$ (`inversionRecovery_sign_around_null`).
  * Contrast weighting: $T_1\mathrm{w}$ (shorter $T_1$ brighter, `t1w_shorter_T1_brighter`), $T_2\mathrm{w}$ (longer $T_2$ brighter, `t2w_longer_T2_brighter`), and $\mathrm{PDw}$ ($\mathrm{TR} \to \infty, \mathrm{TE} = 0 \implies S \to M_0$, `pdw_long_TR_limit`, `pdw_higher_M0_brighter`).
* **Ontology reading:**
  Each pulse sequence selects a parameter-weighted cut of the same tissue whole; inversion nulling explicitly places a target compartment in the zero-signal kernel of the record (`inversion_nulling_in_record_kernel`).
* **Scope:**
  Ideal instantaneous pulses, homogeneous $B_1$, and complete transverse spoiling before each $\mathrm{TR}$ (with explicit steady-state assumptions in each theorem).

---

## The Whole–Record Ontology for Imaging Scientists

An imaging scientist can use every equation in `NeuroImaging` as standard MR physics. For readers curious about the repository's unifying framework, the ontology distinguishes two kinds of physical structure:

1. **The whole (upstream):** coherent, high-dimensional dynamics that evolve reversibly (unitarily), carry relative phases that can interfere, and can in principle be run back. In MRI, the phase-coherent transverse spin ensemble, Larmor precession, RF rotations, and static $B_0$ dispersion live here: a $180^\circ$ pulse reverses static dephasing cleanly because no irreversible cut has yet been written.
2. **A record (cut):** a lower-dimensional, flat, block-diagonal outcome produced by irreversible dephasing or finite sampling. Once spin–spin fluctuations ($T_2$) or receiver detection destroy off-diagonal phase coherences, no pulse can run the state back (`t2Dephasing_irreversible`, `no_pulse_restores_irreversible_dephasing`). Likewise, k-space sampling writes a finite $N$-cell record: undersampling causes distinct spatial objects to collide into the same record (`aliasing_creates_record_collision`), and registering each cell into a thermal bath carries a Landauer heat floor (`imageRecord_landauer_floor`).

Statements that go beyond what Lean proves from the mathematical models (such as identifying macroscopic in vivo coherence or BOLD haemodynamics with a specific physical cut) are always marked `CONJECTURE`.

---

## Verification

From `lean/mathlib/`:

```sh
lake build NeuroImaging
./verify.sh
```

Every theorem in `NeuroImaging` is audited against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `admit`, no user-declared axioms, and no `native_decide`. Computable rational counterparts (`*Q`) are verified against exact golden vectors in `NeuroImaging/Axioms.lean`.

## References

* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan, *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed., Wiley-Blackwell (2014), ISBN 978-0-471-72085-0.
* M. H. Levitt, *Spin Dynamics: Basics of Nuclear Magnetic Resonance*, 2nd ed., Wiley (2008), ISBN 978-0-470-51117-6.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*, Academic Press / Elsevier (2004), ISBN 978-0-12-092861-3.
* R. B. Buxton, *Introduction to Functional Magnetic Resonance Imaging: Principles and Techniques*, 2nd ed., Cambridge University Press (2009), ISBN 978-0-521-89995-6.
* P. T. Callaghan, *Principles of Nuclear Magnetic Resonance Microscopy*, Oxford University Press (1991/1993), ISBN 978-0-19-853997-1.
* B. Hille, *Ion Channels of Excitable Membranes*, 3rd ed., Sinauer Associates (2001), ISBN 978-0-87893-321-1.
* P. Nelson, *Biological Physics: Energy, Information, Life*, Updated 1st ed., W. H. Freeman (2008), ISBN 978-0-7167-9897-2 (Student Edition, Chiliagon Science 2020, ISBN 978-0-578-68702-5).
* R. K. Harris, E. D. Becker, S. M. Cabral de Menezes, R. Goodfellow, and P. Granger, *NMR nomenclature: Nuclear spin properties and conventions for chemical shifts (IUPAC Recommendations 2001)*, Pure Appl. Chem. 73(11), 1795–1818 (2001), DOI `10.1351/pac200173111795`.
* F. Bloch, *Nuclear Induction*, Phys. Rev. 70, 460–474 (1946), DOI `10.1103/PhysRev.70.460`.
* E. L. Hahn, *Spin Echoes*, Phys. Rev. 80, 580–594 (1950), DOI `10.1103/PhysRev.80.580`.
* H. Y. Carr and E. M. Purcell, *Effects of Diffusion on Free Precession in Nuclear Magnetic Resonance Experiments*, Phys. Rev. 94, 630–638 (1954), DOI `10.1103/PhysRev.94.630`.
* S. Meiboom and D. Gill, *Modified Spin-Echo Method for Measuring Nuclear Relaxation Times*, Rev. Sci. Instrum. 29, 688–691 (1958), DOI `10.1063/1.1716296`.
* R. R. Ernst and W. A. Anderson, *Application of Fourier Transform Spectroscopy to Magnetic Resonance*, Rev. Sci. Instrum. 37, 93–102 (1966), DOI `10.1063/1.1719961`.
* W. A. Edelstein, G. H. Glover, C. J. Hardy, and R. W. Redington, *The intrinsic signal-to-noise ratio in NMR imaging*, Magn. Reson. Med. 3(4), 604–618 (1986), DOI `10.1002/mrm.1910030413`.
