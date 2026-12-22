# Claim census: N. Craig, "Hamiltonian Formulation of Chiral Lattice Gauge Theories" (2026)

22 December 2026. 224 pp.: an 8-page letter (pp. 1–8) and a 213-page supplement (S1–S213; PDF page = S page + 11).
Done with OpenAI's GPT-Ada (letter, AI Use Disclosure, p. 7: "the supplement was primarily AI-written and
human-edited"). Unrefereed. Format follows [OPENAI_94_CENSUS.md](OPENAI_94_CENSUS.md); the Lean is in
`lean/mathlib/Unification/ChiralLattice/` and extends `Unification.PairingRead` (PR #442).

Status 22 Dec: the Lean is being written; PLANNED marks rows to be promoted after compilation. Classes: **E** exact identity, **P** proved statement (the paper gives a proof), **N** numerical result, **S** estimate
(analytic bound with constants, or a leading-order calculation), **A** assumption or choice. Lean status: **PLANNED**
(the statement as the paper gives it, or more general), **PLANNED** (proved for a general finite model of which
the paper's object is an instance), **INPUT** (a named hypothesis of the Lean statements), **NOT FORMALISED**.

## 1. The paper's summary of results (letter pp. 1–5; Scope table p. S2)

| # | Claim | Where | Class | Lean |
| --- | --- | --- | --- | --- |
| R1 | A Hamiltonian lattice formulation of chiral SU(5) gauge theory in 3+1 dimensions, three generations of 10 ⊕ 5̄, mirrors gapped by a pairing field that preserves the gauge symmetry. | Abstract; p. 1 | headline | spine S1–S8 cover its exact skeleton |
| R2 | Gauss's law: invariance under common rotation of incident links and all generations at each site; both Hamiltonians preserve it. | p. 2; Eq. (S2), p. S3 | E | PLANNED (`Gauge.wilsonLoop_gauge`, `Gauge.physical_invariant`) |
| R3 | H self-adjoint, bounded below on physical states; evolution unitary; Euclidean correlators reflection positive. | p. 2; p. S4 | P (RP: E) | RP PLANNED (`Gauge.reflection_positive`, `Gauge.reflection_positive_exp`); self-adjointness on `L²(G^{3n³})` NOT FORMALISED (unbounded electric term) |
| R4 | Mirror exclusion: for SU(5), at fixed `0 < g₀ ≤ 10⁻⁴²⁴`, a single gauge-invariant change of basis `U_dec` maps every physical state with energy below `0.995 E_mir` into the factorized form Eq. (8), for every even `n > 2M`, uniformly in volume. | p. 4; Eq. (S33), p. S25 | P (by S-class estimates) | Threshold value `γ` PLANNED (S5); the volume-uniform bound NOT FORMALISED; its structural step "gap survives averaging" PLANNED (`PairedLattice.average_gap`) |
| R5 | Upper bound on the threshold `≤ 1.002 E_mir + √3π/L` from singlet spectroscopy; both bounds within 1% for `L E_mir ≥ 10³`. | p. 4; p. S2, S25 | S | NOT FORMALISED |
| R6 | Low-energy spectrum matches three Weyl generations plus transverse gauge waves; 54 singlets (SU(5)) and 252 (SM subgroup) at total momentum `3p`. | p. 4; S4, S5, S8B | N | NOT FORMALISED (count recorded, CANDIDATE) |
| R7 | Handedness: the 2π/3 rotation about the body diagonal gives phase `e^{iπ/3}` for total helicity −1/2; the reflected theory gives `e^{−iπ/3}`; helicities ±3/2 both give −1. | p. 4; S5 | E (phase arithmetic) + N (state selection) | phases PLANNED (`Spectrum.rotation_phase_*`) |
| R8 | Fermion doubling evaded without violating the generalised Nielsen–Ninomiya theorem: Wilson mass lifts the seven doublers; net Berry flux forces a singular inverse propagator for any finite set of local fields. | p. 4; S2B, S6 | E (free) + P (interacting) | free-lattice count PLANNED (`Spectrum.net_chirality_zero`, `Spectrum.wilson_lifts_doublers`); interacting Berry-flux statement NOT FORMALISED |
| R9 | Vacuum polarisation: logarithmic screening coefficient of three Weyl generations; static transverse polarisation vanishes. | p. 4–5; S6 | S + N | NOT FORMALISED |
| R10 | SU(5) gauge anomaly cancels; fermion number changes by `(ΔN₁₀, ΔN₅̄) = (3,1)ν` per generation; twelve fermions per unit cycle over three generations, recovered without holes. | p. 5; Eqs. (S109)–(S111), S7 | E (traces) + N (spectral flow) | traces PLANNED for every `SU(N)` (`Anomaly.antisym_cube`, `Anomaly.antisym_square`, `Anomaly.su5_cancels`); counts PLANNED as index arithmetic (`Anomaly.zero_mode_counts`); real-time recovery N, NOT FORMALISED |
| R11 | SM subgroup: global SU(2) anomaly cancels (four doublets per generation); `ΔB = ΔL_lep = 3` per unit cycle. | p. 5; S8A | E | PLANNED (`Anomaly.hypercharge_*`, `Anomaly.witten_even`, `Anomaly.baryon_lepton_three`) |
| R12 | Approximate microcausality: commutator of unit-norm local observables `≪ 1` outside the light cone enlarged by a small fraction of L, `|t| ≤ L`. | p. 5; S9 | S | NOT FORMALISED |
| R13 | Practical construction: rotors on spacing `4a`, 948 complex fermion modes per gauge site, flat-background spectrum below `1/a` built from the Weyl branch; on `32³` at `g₀ = 0.01` the pairing field stays disordered (weak-coupling estimates). | pp. 5–6; S11–S12 | E (count) + S + N | NOT FORMALISED |
| R14 | Real-time conversion of a gauge wave: interference sign reverses with chirality; tree-level matrix elements within 5% of continuum. | p. 6; S14 | N | NOT FORMALISED |
| R15 | Anomalous production in the practical construction: `9ν` in the 10 and `3ν` in the 5̄ over three generations; `ν = 0` control gives no net gain; SM pulse gives `B = L = 3` with probability ≈ 80% on `192³`. | p. 6; S16 | N | counts PLANNED as index arithmetic (`Anomaly.zero_mode_counts`); the simulation N, NOT FORMALISED |
| R16 | Rotor excitation energy grows as `1/a`, correlation time → 0 in the continuum, equal-time fluctuations survive. | p. 2; S17 | S | NOT FORMALISED |

## 2. Load-bearing equations, one row each

| Eq. | Page | Statement | Class | Lean |
| --- | --- | --- | --- | --- |
| (1), (S3), (S26) | p. 2; S3, S20 | Kogut–Susskind Hamiltonian `aH = g₀²/2 Σ(E^α_ℓ)² + 10/g₀² Σ_p (1 − Re tr U_p/5) + Σ_A D_A[U]`. | A (definition) | plaquette term: gauge invariance PLANNED (`Gauge.plaquette_gauge`) |
| (S2) | S3 | `(kU)_{ji} = k_j U_{ji} k_{j+î}⁻¹`, `Ψ(kU) = D(ρk)Ψ(U)`; projections at adjacent sites commute. | E | `Gauge.gaugeLink`, `Gauge.pathProd_gauge`, `Gauge.physical_invariant` |
| p. S4 | S4 | `D_A[ρ(kU)] = D(ρk) D_A[ρU] D(ρk)†` (covariance of the matter Hamiltonian). | E (by construction) | INPUT `Covariant` in `Gauge.physical_invariant` |
| p. S4 | S4 | Reflection positivity `Σ_{ij}⟨ψ_i, e^{−(t_i+t_j)H}ψ_j⟩ = ‖Σ_j e^{−t_j H}ψ_j‖² ≥ 0`, needing no microscopic time reversal. | E | PLANNED |
| (2) | p. 2 | Pairing Hamiltonian `h_pair(X)` for `X ∈ S⁹ ⊂ ℂ⁵`. | A (definition) | not needed: enters only through the unitaries `V(X)` |
| (3) | p. 2 | `|Ψ₀⟩ = ∫[dX] |X⟩ ⊗ |Ω(X)⟩`, independent uniform orientations. | A (target state) | finite form `PairingRead.pairedVacuum` on the configuration space `∀ j, N j` |
| (4) | p. 3 | `D_ideal = V[D₀ + δ Σ_j (1 − P_j)]V†` keeps every excitation energy. | E | PLANNED: `PairedLattice.ideal_charpoly`, `PairedLattice.ideal_vacuum` |
| (5) | p. 3 | `⟨X'_j|V P_j V†|X_j⟩ = V(X')V(X)†` | E | PLANNED on the lattice (`PairedLattice.conj_siteProj`) |
| p. 3 | p. 3 | "Any state orthogonal to this vacuum costs at least the gap energy for each rotated Hamiltonian and hence for their average." | E | PLANNED (`PairedLattice.average_gap`) |
| p. 2 | p. 2 | Average of `X` vanishes, of `X_a X_b*` is `δ_ab/5`. | E | already in `PairingRead.avg_direction*` (finite set of `4n` directions) |
| (6), (S34) | p. 3; S25 | Block `[[σ·k, b₀],[b₀, −vσ·k]]`; helicity-λ energies `λu₋r ± √(b₀² + u₊²r²)`, `u± = (1 ± v)/2`; `aE_low = δ(√(b₀² + u₊²r²) − u₋r)`. | E | PLANNED (`Spectrum.block_eigen`, `Spectrum.helicity_block`) |
| (7), (S32) | p. 4; S25 | `E_mir = (δ b₀/a)·2√v/(1+v)` (minimum over momenta), attained at nonzero momentum when `v < 1`. | E | PLANNED (`Spectrum.low_ge_gamma`, `Spectrum.low_attains_gamma`, `Spectrum.minimiser_ne_zero`) |
| (S32) | S25 | `v = 0.19`, `b₀ = 0.218`, `δ = 62204 × 10⁻⁴⁸`, so `γ = aE_mir ≃ 9.93424 × 10⁻⁴⁵`. | N (exact arithmetic) | PLANNED by `norm_num` bounds (`Spectrum.gamma_value`) |
| (S7), p. S6 | S5–S6 | `h_LL = −Σσ_i F_kin(k_i)`, Wilson mixing `d(k) = Σ_i d₁(k_i)`; kinetic zeros at `{0,π}³`, Wilson lifts the seven doublers. | E | PLANNED for `sin` and `1 − cos` (`Spectrum.naive_zeros`, `Spectrum.wilson_lifts_doublers`) |
| (10) | p. 5 | `a²E_D² = 1 + 2Σ(1 − cos k_i)`, so the Dirac fermion costs at least `1/a`. | E | PLANNED (`Spectrum.practical_dirac_ge`) |
| (11) | p. 6 | `H_rot = (2/a) Σ_j (1 − P_j)` | A | same object as `PairedLattice.rotorEnergy` with `δ = 2/a` |
| (S5) | S4 | Three fermions at `√3π/L`: `3√3π ≃ 16.324 < n_b γ ≃ 16.579`. | N | NOT FORMALISED (`n_b` is a construction choice) |
| (S6) and p. S5, S114 | S5, S114 | `24π²B_f = 11C_A − 2T_f`: 43, −20, 10, 21; `m₅ = 1/10`, `m_Y = 11/36`, `m₂ = m₃ = 1/12`; `ΣY² = 10/3` per generation. | E | PLANNED (`Anomaly.beta_coefficients`, `Anomaly.squared_lengths`, `Anomaly.sum_Y_sq`) |
| (S109) | S107 | `tr₁₀ Z³ = (5−4)Σu_i³`, `tr₅̄ Z³ = −Σu_i³` for traceless diagonal `Z`. | E | PLANNED for every N: `Σ_{i<j}(u_i+u_j)³ = (N−4)Σu_i³` |
| (S110) | S107 | `tr₁₀ Z² = 3Σu_i²`, `tr₅̄ Z² = Σu_i²`. | E | PLANNED for every N: `(N−2)Σu_i²` |
| (S111) | S107 | `(ΔN₁₀, ΔN₅̄) = (3,1)ν` per generation. | E (given the index theorem) | INPUT: index = `2T(R)ν`; counts PLANNED from it |
| p. S107 | S107 | `U(1)_χ` with charges 1, −3: mixed `SU(5)²U(1)_χ` vanishes, `tr χ = −5`, `tr χ³ = −125`; a singlet of charge 5 cancels both; at `α = π/2` all fifteen acquire phase `i`. | E | PLANNED (`Anomaly.chi_*`) |
| p. S113 | S113 | SM content `Q=(3,2)₁, uᶜ=(3,1)₋₄, dᶜ=(3,1)₂, ℓ=(1,2)₋₃, eᶜ=(1,1)₆` (subscript 6Y); `χ = 5(B − L) − 4Y`; four doublets per generation. | E | PLANNED (`Anomaly.chi_eq`, `Anomaly.hypercharge_*`, `Anomaly.witten_even`) |
| (S33) | S25 | `U_dec ran Π_{≤(1−ε)γ} ⊂ Y`, `ε = 0.005`. | P via S | NOT FORMALISED. Rests on η-bounds `η₀.₂ ≤ .01`, `Δ(O) ≤ 2s·6.6×10⁻⁷` (S-class). |
| (S27) | S20 | `gap H(u) ≥ (1 − 10⁻⁹/4)γ` on the test torus | S | NOT FORMALISED |
| (S115), (S120) | S108, S113 | Creation-operator transport error `< n⁻²⁹⁰`; twelve fermions recovered to `< 13N⁻⁸`. | S | NOT FORMALISED |

## 3. What the paper assumes

* **A1** Compact gauge group, Haar measure, Kogut–Susskind electric term (unbounded): the self-adjointness argument (p. S4) is standard and not formalised here.
* **A2** The matter Hamiltonian is gauge covariant (p. S4). In Lean this is the hypothesis `Covariant` (INPUT), from which invariance of the physical subspace is a theorem.
* **A3** The pairing unitaries `V(X)` exist with the stated locality (S2D–S2F: Berry phases fixed so that `Ψ₀` is a global singlet). In Lean `V` is any family of unitaries; everything proved holds for every such family.
* **A4** Extreme parameters: `g₀ ≤ 10⁻⁴²⁴`, `δ = 62204×10⁻⁴⁸`, `K = 19`, `q_b = 10¹²⁴`, ranges up to `10⁴⁴` (S1–S2, S10). They enter only the S-class estimates.
* **A5** Index theorem for spectral flow (S7A): the number of upward crossings for a Weyl fermion in representation R over a cycle of charge ν is `2T(R)ν`. INPUT in `Anomaly.zero_mode_counts`.

## 4. Built properly: the spine

Each item is general (any finite index sets, any unitaries, any N), and the paper's object is an instance.

1. **Gauge invariance on any graph** (`ChiralLattice/Gauge.lean`). The ordered link product along any path transforms by the gauge rotations at its two ends; around a closed path it is conjugated, so the plaquette energy `1 − Re tr U_p / N` is gauge invariant. A covariant Hamiltonian maps the physical (Gauss-law) subspace to itself.
2. **Reflection positivity** for any family of Hermitian operators with `T(s)T(t) = T(s+t)`, and for `T(t) = exp(−tH)` with `H` Hermitian.
3. **The paired lattice** (`ChiralLattice/PairedLattice.lean`). Sites `J`, a finite set of directions `N j` per site, configurations `∀ j, N j`. Eq. (5) is a theorem for the conjugated site projectors; the paired vacuum of `PairingRead` on the configuration space is fixed by every one of them; `D_ideal` has the same characteristic polynomial as `D₀ + δΣ(1 − P_j)` (every excitation energy unchanged) and the paired vacuum is an eigenvector with `D₀`'s ground energy.
4. **The gap survives averaging.** If every member of a family of Hermitian operators has the same vacuum and gap `Δ`, so does every convex average.
5. **The mirror threshold** (`ChiralLattice/Spectrum.lean`). The helicity block's eigenvalues, the minimum `δ b₀·2√v/(1+v)` of the lower branch, attained at nonzero momentum when `v < 1`, and `γ ≃ 9.93424×10⁻⁴⁵` by `norm_num`.
6. **Doublers.** The naive lattice Weyl operator has zeros at the eight corners, their chiralities sum to zero, and the Wilson term vanishes at exactly one of them.
7. **Anomalies** (`ChiralLattice/Anomaly.lean`). Eqs. (S109)–(S110) for every `SU(N)`; SU(5) cancellation; `U(1)_χ`; Standard Model hypercharge anomalies, Witten's parity, `χ = 5(B−L) − 4Y`; one-loop coefficients; zero-mode counts `9ν, 3ν` and `ΔB = ΔL = 3` from the index INPUT.

**Stays INPUT, and why.** Gauge covariance of the matter Hamiltonian (true by construction in the paper, but its construction is 20 pages of interpolation); the index theorem (standard, outside the scope of finite algebra); the volume-uniform mirror exclusion (S3: hundreds of pages of S-class estimates with constants such as `10⁻²⁶⁸⁰`; a faithful formalisation is a project of its own).

## 5. Ontology contact (`ChiralLattice/Reading.lean`)

See the module docstring; each reading is stated once there.

## 6. Candidates

| # | Ref | Status | Note |
| --- | --- | --- | --- |
| C1 | Eq. (S33), p. S25 | CANDIDATE | Volume-uniform mirror exclusion through `0.995γ`. Unrefereed; constants at `10⁻⁴²⁴`. |
| C2 | S6D, p. S98ff | CANDIDATE | No finite set of local fields removes all propagator zeros (net Berry flux). |
| C3 | S4–S5, S8B | CANDIDATE | 54 and 252 singlets at total momentum `3p`; handedness phase from the state selection. |
| C4 | S7E | CANDIDATE | Twelve fermions recovered without holes in the proof-of-principle model. |
