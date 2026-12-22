# Claim census: N. Craig, "Hamiltonian Formulation of Chiral Lattice Gauge Theories" (2026)

22 December 2026. 224 pp.: an 8-page letter (pp. 1–8) and a 213-page supplement (S1–S213; PDF page = S page + 11).
Done with OpenAI's GPT-Ada (letter, AI Use Disclosure, p. 7: "the supplement was primarily AI-written and
human-edited"). Format follows [OPENAI_94_CENSUS.md](OPENAI_94_CENSUS.md). The Lean is in
`lean/mathlib/Unification/ChiralLattice/` (`Gauge`, `Spectrum`, `Anomaly`, `PairedLattice`, `Reading`) and extends
`Unification.PairingRead` (PR #442).

Classes: **E** exact identity, **P** proved statement (the paper gives a proof), **N** numerical result, **S** estimate
(analytic bound with constants, or a leading-order calculation), **A** assumption or choice. Lean status:
**PROVED** (the paper's statement, or a statement of which it is an instance), **PROVED-WEAKER** (proved for a finite
analogue of the paper's object, or for one part of the claim), **INPUT** (a named hypothesis of the Lean statements),
**NOT FORMALISED**. Every PROVED row compiled on the box with only `propext`, `Classical.choice`, `Quot.sound`.

## 1. The paper's summary of results (letter pp. 1–6; Scope table p. S2)

| # | Claim | Where | Class | Lean |
| --- | --- | --- | --- | --- |
| R1 | A Hamiltonian lattice formulation of chiral SU(5) gauge theory in 3+1 dimensions, three generations of 10 ⊕ 5̄, mirrors gapped by a pairing field that preserves the gauge symmetry. | Abstract; p. 1 | headline | its exact skeleton: §4 |
| R2 | Gauss's law: invariance under common rotation of incident links and all generations at each site; both Hamiltonians preserve it. | p. 2; Eq. (S2), p. S3 | E | PROVED: `Gauge.pathProd_gauge`, `Gauge.plaquette_gauge` (any graph, any monoid of link values); `Gauge.physical_invariant` with covariance as INPUT |
| R3 | H self-adjoint, bounded below on physical states; evolution unitary; Euclidean correlators reflection positive. | p. 2; p. S4 | P (RP: E) | RP PROVED-WEAKER (vector Gram form; operator-string correlators by `ψⱼ = OⱼΩ`, not stated): `Gauge.reflection_positive` (any inner-product space, semigroup as INPUT), joint satisfiability `Gauge.reflection_positive_scalar`. Self-adjointness on `L²(G^{3n³})`: NOT FORMALISED |
| R4 | Mirror exclusion: for SU(5), at fixed `0 < g₀ ≤ 10⁻⁴²⁴`, a single gauge-invariant change of basis maps every physical state below `0.995 E_mir` into the factorised form Eq. (8), for every even `n > 2M`, uniformly in volume. | p. 4; Eq. (S33), p. S25 | P (by S-class estimates) | The threshold `γ = aE_mir` PROVED (`Spectrum.low_ge_gamma`, `low_attains_gamma`, `gamma_value`). The structural step "gap survives averaging" PROVED (`PairedLattice.average_gap`). The volume-uniform bound: NOT FORMALISED |
| R5 | Upper bound `≤ 1.002 E_mir + √3π/L` from singlet spectroscopy; both bounds within 1% for `L E_mir ≥ 10³`. | p. 4; S25 | S | NOT FORMALISED |
| R6 | Low-energy spectrum matches three Weyl generations plus transverse gauge waves; 54 singlets (SU(5)) and 252 (SM subgroup) at total momentum `3p`. | p. 4; S4, S5, S8B | N | NOT FORMALISED |
| R7 | Handedness: the 2π/3 rotation about the body diagonal gives `e^{iπ/3}` for total helicity −1/2, `e^{−iπ/3}` in the reflected theory; ±3/2 both give −1. | p. 4; S5 | E (phases) + N (state selection) | phases PROVED (`Spectrum.rotation_phase_three_halves`, `rotation_phase_half`); the state selection NOT FORMALISED |
| R8 | Doubling evaded without violating the generalised Nielsen–Ninomiya theorem: Wilson mixing lifts the seven doublers; net Berry flux forces a singular inverse propagator for any finite set of local fields. | p. 4; S2B, S6 | E (free) + P (interacting) | free corner count PROVED-WEAKER (`Spectrum.net_chirality_zero`, `naive_net_chirality`, `wilson_lifts_doublers`, `wilson_doubler_count`; any dimension, any `d₁ ≥ 0` with `d₁ 0 = 0 < d₁ π`); the interacting Berry-flux statement NOT FORMALISED |
| R9 | Vacuum polarisation: screening coefficient of three Weyl generations; static transverse polarisation vanishes. | pp. 4–5; S6 | S + N | NOT FORMALISED |
| R10 | SU(5) gauge anomaly cancels; `(ΔN₁₀, ΔN₅̄) = (3,1)ν` per generation; twelve fermions per unit cycle over three generations, recovered without holes. | p. 5; Eqs. (S109)–(S111), S7 | E (traces, counts) + N (real-time recovery) | traces PROVED for every `SU(N)` (`Anomaly.antisym_cube`, `antisym_bilinear`, `su5_cancels`, `su5_squares`); crossing count PROVED (`crossings_ten`, `crossings_fivebar`, `no_downward_ten`, `crossings_from_trace`); `(3ν, ν)` and `(9ν, 3ν)` PROVED from the Landau-level INPUT (`zero_mode_counts`); real-time recovery NOT FORMALISED |
| R11 | SM subgroup: perturbative anomalies and the global SU(2) anomaly cancel; `ΔB = ΔL_lep = 3` per unit cycle. | p. 5; S8A | E | PROVED (`Anomaly.hypercharge_cubic`, `hypercharge_linear`, `mixed_su3`, `mixed_su2`, `su3_cubic`, `witten_even`, `chi_eq`; `baryon_lepton_three` reads `B` and `L` of each crossing weight off the `S(U(3)×U(2))` split) |
| R12 | Approximate microcausality outside the light cone enlarged by a small fraction of L, `|t| ≤ L`. | p. 5; S9 | S | NOT FORMALISED |
| R13 | Practical construction: rotors on spacing `4a`, 948 complex fermion modes per gauge site; on `32³` at `g₀ = 0.01` the pairing field stays disordered. | pp. 5–6; S11–S12 | E (count) + S + N | Eq. (10) bound PROVED (`Spectrum.practical_dirac_ge`); the rest NOT FORMALISED |
| R14 | Real-time conversion of a gauge wave: interference sign reverses with chirality; matrix elements within 5% of continuum. | p. 6; S14 | N | NOT FORMALISED |
| R15 | Anomalous production in the practical construction: `9ν` and `3ν`; `ν = 0` control gives none; SM pulse gives `B = L = 3` with probability ≈ 80% on `192³`. | p. 6; S16 | N | the counts are R10's; the simulation NOT FORMALISED |
| R16 | Rotor excitation energy grows as `1/a`; equal-time fluctuations survive the continuum limit. | p. 2; S17 | S | NOT FORMALISED |

## 2. Load-bearing equations

| Eq. | Page | Statement | Class | Lean |
| --- | --- | --- | --- | --- |
| (1), (S3), (S26) | p. 2; S3, S20 | Kogut–Susskind Hamiltonian with plaquette term `1 − Re tr U_p/5`. | A | plaquette gauge invariance PROVED (`Gauge.plaquette_gauge`) |
| (S2) | S3 | `(kU)_{ji} = k_j U_{ji} k_{j+î}⁻¹`, `Ψ(kU) = D(ρk)Ψ(U)`. | E | `Gauge.gaugeLink`, `Gauge.physical` |
| p. S4 | S4 | `D_A[ρ(kU)] = D(ρk) D_A[ρU] D(ρk)†`. | E (by construction) | INPUT `hcov` of `Gauge.physical_invariant`: commutation with the joint link-and-matter action of Eq. (S2) |
| p. S4 | S4 | `Σᵢⱼ⟨ψᵢ, e^{−(tᵢ+tⱼ)H}ψⱼ⟩ = ‖Σⱼ e^{−tⱼH}ψⱼ‖² ≥ 0`, with no time reversal assumed. | E | PROVED (`Gauge.reflection_positive`, `reflection_positive_nonneg`) |
| (2) | p. 2 | Pairing Hamiltonian `h_pair(X)`, `X ∈ S⁹ ⊂ ℂ⁵`. | A | enters only through the unitaries `V X`; not needed |
| (3) | p. 2 | `|Ψ₀⟩ = ∫[dX] |X⟩ ⊗ |Ω(X)⟩` | A | finite form: `PairingRead.pairedVacuum` on `∀ j, N j` |
| (4) | p. 3 | `D_ideal = V[D₀ + δΣⱼ(1 − Pⱼ)]V†` keeps every excitation energy; its ground state is Eq. (3). | E | PROVED-WEAKER (finite direction sets): `PairedLattice.ideal_charpoly`; Eq. (3) is an eigenvector with `D₀`'s eigenvalue (`ideal_vacuum`). That it is the ground state, and the gap statement (every state orthogonal to Eq. (3) costs at least `min(δ, gap D₀)`) NOT FORMALISED |
| (5) | p. 3 | `⟨X′|V Pⱼ V†|X⟩ = V(X′)V(X)†` | E | PROVED-WEAKER: `PairedLattice.conj_siteProj`, `conj_rotor` (counting measure: `Pⱼ X′X = |N j|⁻¹`); the site-by-site split of `PairingRead.dressedProj`: one step `siteProj_mul_avgOver`, and `dress_avgOver_univ` |
| p. 3 | p. 3 | "Any state orthogonal to this vacuum costs at least the gap energy for each rotated Hamiltonian and hence for their average." | E | PROVED-WEAKER: finite convex combinations in place of the Haar average over `SU(5)` (`PairedLattice.average_gap`) |
| p. 2 | p. 2 | Average of `X` vanishes, of `X_a X_b*` is `δ_ab/5`. | E | `PairingRead.avg_direction*` (PR #442; finite set of `4n` directions, PROVED-WEAKER) |
| (6), (S34) | p. 3; S25 | Helicity-λ energies `λu₋r ± √(b₀² + u₊²r²)`, `u± = (1±v)/2`; `aE_low = δ(√(b₀² + u₊²r²) − u₋r)`. | E | PROVED (`Spectrum.helicity_block` over any commutative ring, so `ℂ` for the Pauli matrices; `block_eigen`) |
| (7), (S32) | p. 4; S25–S26 | `E_mir = (δb₀/a)·2√v/(1+v)`, minimum attained at `k_mir = u₋b₀/(u₊√v)`. | E | PROVED (`Spectrum.gammaOf_eq`, `low_ge_gamma`, `low_attains_gamma`, `kMir_nonneg` for `v ≤ 1`, `minimiser_pos`) |
| (S32) | S25–S26 | `v = 0.19`, `b₀ = 0.218`, `δ = 62204×10⁻⁴⁸`: `γ ≃ 9.93424×10⁻⁴⁵`, `k_mir ≃ 0.34042 ≤ 0.72`. | N (exact arithmetic) | PROVED: `9.934×10⁻⁴⁵ < γ < 9.9343×10⁻⁴⁵` (`gamma_value`), `0.3404 < k_mir < 0.3405` (`kmir_value`) |
| S3B | S26 | The minimum lies below all competing mirror excitations. | S | NOT FORMALISED |
| (S7), p. S6 | S5–S6 | Kinetic zeros at `{0,π}³`; Wilson mixing lifts the seven doublers. | E | PROVED-WEAKER (free corner count, above) |
| (10) | p. 5 | `a²E_D² = 1 + 2Σ(1 − cos kᵢ) ≥ 1` | E | PROVED-WEAKER: the bound `1 + 2Σ(1 − cos kᵢ) ≥ 1`; the dispersion itself is not derived (`Spectrum.practical_dirac_ge`) |
| (11) | p. 6 | `H_rot = (2/a)Σⱼ(1 − Pⱼ)` | A | `PairedLattice.rotorH` with `δ = 2/a` |
| (S6), p. S5, S114 | S5, S114 | `24π²B_f = 11C_A − 2T_f` = 43, −20, 10, 21; `m₅ = 1/10`, `m_Y = 11/36`, `m₂ = m₃ = 1/12`; `ΣY² = 10/3` per generation. | E | PROVED (`Anomaly.beta_coefficients` with `T_Y`, the doublet and triplet counts computed from `generation`; `sum_Y_sq`; `squared_lengths` is arithmetic on the stated lengths) |
| (S109) | S107 | `tr₁₀Z³ = (5−4)Σuᵢ³`, `tr₅̄Z³ = −Σuᵢ³` | E | PROVED for every N: `Σ_{i<j}(uᵢ+uⱼ)³ = (N−4)Σuᵢ³` |
| (S110) | S107 | `tr₁₀Z² = 3Σuᵢ²`, `tr₅̄Z² = Σuᵢ²` | E | PROVED for every N, polarised: `(N−2)Σmᵢhᵢ` |
| (S111), S108 | S107–S108 | `(ΔN₁₀, ΔN₅̄) = (3,1)ν`; weights 24, 34, 15 and 4̄ carry the crossings for `m = P₄ − P₅`, `h_el = P₄ − P₁`. | E + INPUT | count PROVED by `decide`; one upward (downward) crossing per weight with `bq = 1` (`−1`) (Eq. (S114)) is INPUT; no weight has `bq = −1` (proved) |
| p. S107 | S107 | `U(1)_χ` with charges 1, −3: mixed trace 0, `tr χ = −5`, `tr χ³ = −125`, singlet of charge 5 cancels both; `α = π/2` gives `i` on all fifteen, the Majorana pair changes sign. | E | PROVED (`Anomaly.chi_mixed`, `chi_traces`, `chi_phase`) |
| p. S113 | S113 | `Q=(3,2)₁, uᶜ=(3̄,1)₋₄, dᶜ=(3̄,1)₂, ℓ=(1,2)₋₃, eᶜ=(1,1)₆` (6Y); `χ = 5(B−L) − 4Y`; four doublets per generation. | E | PROVED (above) |
| (S33) | S25 | `U_dec ran Π_{≤(1−ε)γ} ⊂ Y`, `ε = 0.005` | P via S | NOT FORMALISED; rests on `η₀.₂ ≤ .01`, `Δ(O) ≤ 2s·6.6×10⁻⁷` |
| (S27), (S35) | S20, S26 | `gap H(u) ≥ (1 − 10⁻⁹/4)γ`; defect counting `C ≥ .9γX` | S | NOT FORMALISED |
| (S115), (S120) | S108, S113 | transport error `< n⁻²⁹⁰`; twelve fermions recovered to `< 13N⁻⁸` | S | NOT FORMALISED |

## 3. What stays INPUT, and why

* **Gauge covariance of the matter Hamiltonian** (p. S4). True by construction in the paper, but the construction is the
  interpolation and transport of S2E (twenty pages). `Gauge.physical_invariant` takes it as a hypothesis and needs nothing else.
* **The semigroup `e^{−tH}`** for reflection positivity. For the unbounded Kogut–Susskind `H` its existence is the
  spectral theorem; `reflection_positive` uses only symmetry and the semigroup law.
* **One upward (downward) crossing per weight with `bq = 1` (`−1`)** (Landau levels, Eq. (S114)). Standard physics of a chiral Landau level
  in a constant field; the count of such weights is proved.
* **Finite direction sets.** The rotor lives on `S⁹`; `PairedLattice` uses a finite set `N j` per site, as `PairingRead`
  did. Every statement holds for every such set and every family of unitaries `V X`.
* **The volume-uniform mirror exclusion** (S3, roughly 50 pages of estimates with constants such as `10⁻²⁶⁸⁰`). A faithful
  formalisation is a project of its own. Its inputs, if it is done: the decoupling unitary of (S33) with its locality
  strength `η`, the curvature cutoff `t∞`, and the defect-counting bound (S35).

## 4. The spine as proved

1. `Gauge.pathProd_gauge`, `plaquette_gauge`: on any graph, a gauge rotation changes a path product only at its ends, and
   the plaquette energy is invariant. `physical_invariant`: a covariant operator keeps Gauss's law.
2. `Gauge.reflection_positive`: the reflection-positivity Gram sum is `‖Σⱼ T(tⱼ)ψⱼ‖²`.
3. `PairedLattice.conj_siteProj` (Eq. (5)), `siteProj_mul_avgOver` and `dress_avgOver_univ` (the one-node projector of
   `PairingRead` is the product of the site projectors), `ideal_charpoly` and `ideal_vacuum` (Eq. (4)).
4. `PairedLattice.read_energy`: reading the directions at a set `S` of sites of the paired vacuum gives mean energy
   `E₀ + δΣ_{j∈S}(1 − 1/|N j|)`, for every `D₀`.
5. `PairedLattice.average_gap`: the gap survives averaging.
6. `Spectrum.low_ge_gamma`, `low_attains_gamma`, `gamma_value`: the mirror threshold of Eq. (7) and its value.
7. `Spectrum.net_chirality_zero`, `wilson_lifts_doublers`: the free corner count.
8. `Anomaly.antisym_cube`, `antisym_bilinear`, `su5_cancels`, `crossings_from_trace`, `zero_mode_counts`, and the
   Standard Model rows.

## 5. Ontology contact (`ChiralLattice/Reading.lean`)

* `read_cost_ge_half`: reading the pairing direction at any nonempty set of sites (each with at least two
  directions) gives the paired vacuum mean energy at least `E₀ + δ/2` under `D_ideal`, for every `D₀`.
  Corollary `read_above_threshold`, `read_above_threshold_paper`: this exceeds `E₀ + δb√v/u₊` whenever
  `b√v/u₊ < 1/2`; at the paper's `b₀, v` the ratio is about 0.16. The `δ` of Eq. (4) is the `δ` of Eq. (7)
  (letter pp. 3–4, both in lattice units). The threshold is taken at the paper's value, not derived from `D₀`, and the
  statement is about the mean energy of one read state, not every low state.
* `label_not_read_time`: a real parameter, read as a count, is unending; every count of registered pairing directions
  indexed by it ends at `Σⱼ log₂|N j|` (`readCount_ends`); by `RegistrationCore.no_shared_clock` they share no clock.
  This uses only the finiteness of the record. Instantiating `Metatime.unitary_change_without_records` on `D_ideal`
  (reversible change with no record) is not done.
* `read_tick_iff`: a reader's count advances exactly when a site with at least two directions is read for the first time.

READING (stated once each, in the module docstring): the `t` of the paper is a label and each register keeps its own
count; lattice sites are degrees of freedom; chirality in the record is held up by unregistered pairing directions.
`RecordAnomaly` and `CasimirNoAnomaly` concern dissipative (Onsager) anomalies of fluids, a different object; no link
to them is claimed.

## 6. Candidates

| # | Ref | Status | Note |
| --- | --- | --- | --- |
| C1 | Eq. (S33), p. S25 | CANDIDATE | Volume-uniform mirror exclusion through `0.995γ`, at `g₀ ≤ 10⁻⁴²⁴`. |
| C2 | S6D, p. S98ff | CANDIDATE | No finite set of local fields removes all propagator zeros (net Berry flux). |
| C3 | S4–S5, S8B | CANDIDATE | 54 and 252 singlets at total momentum `3p`; handedness from the state selection. |
| C4 | S7E | CANDIDATE | Twelve fermions recovered without holes in the proof-of-principle model. |
