# Anomalies, Testable Predictions, and Warrant Audit

*Honest grading under our research standards: separating **Theorem**, **Testable Prediction**, **Model Demonstration**, **Hypothesis**, and **Speculative Anomaly Lens**. Each row names what is proved, what external input is assumed, the strongest rival explanation, and what observation would reduce confidence or falsify the claim.*

---

## Summary Scorecard

| Candidate Seam | Warrant Class | Current Empirical Status | Where Testable | Verdict |
|---|---|---|---|---|
| **1. Landauer–hysteresis V-curve (`k = m` minimum)** | Conditional theorem + prediction | Consistent with non-equilibrium Landauer microresonator/nanomagnet work | Trapped ions, superconducting qubits, microresonators | **Strongest lab test (NOW)** |
| **2. Silent holds vs. spontaneous collapse heating** | Model demonstration + contrast | Ongoing underground & optomechanical heating bounds constrain CSL/DP | Cantilevers, levitated nanoparticles, germanium detectors | **Clean discriminator** |
| **3. Evolving dark energy (`w₀ > -1`, `wₐ < 0`)** | Ensemble hypothesis | ~2.5–3.2σ multi-probe hints (DESI + SNe + CMB); **not** 5σ | DESI full survey, Euclid, Vera C. Rubin (LSST) | **Plausible ensemble seam** |
| **4. Neutrino oscillations & decoherence heat** | Structural lens (speculative) | Standard 3-flavor PMNS already explains ordinary oscillations | Long-baseline wave-packet decoherence (JUNO, DUNE) | **Analogy, not derivation** |
| **5. Dark matter & `S₈` clustering tension** | Structural lens (speculative) | `Ω_c h² ≈ 0.12`, CMB peaks, and halo profiles **not** derived | Weak lensing + CMB + direct detection | **Conceptual frame only** |

---

## 1. Mesoscopic Landauer–Hysteresis V-Curve *(Strongest Immediate Lab Test)*

- **Anchored Lean theorems:** `S3.landauer_m_bit_erasure`, `S3.dimensional_compression_heat_floor`, `S3.goldilocks_translator_dimension`, `S4.closed_hold_zero_ticks_preserves_state`, `S4.open_hysteresis_cycle_ticks_and_heat`, `S8.ensemble_bridge_heat_scaling`.
- **What is predicted:** When an `m`-bit state is routed across an incompatible basis change using a tunable `k`-bit auxiliary memory (mediator/ancilla) coupled to a thermal bath at temperature `T`:
  1. For `k < m`, minimum dissipation rises linearly with slope `−k_B T ln 2` per missing bit (mandatory erasure floor `(m − k) k_B T ln 2`).
  2. At the **finite Goldilocks dimension `k = m`**, mandatory erasure hits zero and total cost reaches a unique minimum (given any positive per-bit active upkeep `α k_B T ln 2`, `0 < α < 1`).
  3. For `k > m`, expanding the active mediator further yields zero additional erasure savings while raising baseline heat linearly (`+α k_B T ln 2` per extra bit).
  4. Across `N` heterogeneous sites (`m_i > b`), adaptive per-site mediation (`k_i = m_i`) strictly beats fixed crust-width mediation (`k_i = b`) by `∑ (1 − α)(m_i − b) k_B T ln 2`.
- **Required external assumptions:** Valid second-law heat accounting for the bath; well-defined active per-bit maintenance energy `α k_B T ln 2` per cycle. (Note: feedback-assisted / demon-biased non-equilibrium baths can shift the effective baseline below `k_B T ln 2` for individual biased resets, so protocols must account for the full controller/bath energy budget.)
- **Strongest rival:** Standard finite-time Markovian Landauer optimization without mediator-dimensionality scaling.
- **What falsifies it:** A closed, fully accounted isothermal protocol that reliably transfers an `m`-bit uniform state through a `k < m`-bit memory without paying `(m − k) k_B T ln 2` across the combined system + controller bath, OR absence of a positive marginal upkeep cost when actively maintaining unused mediator bits (`k > m`) at fixed fidelity.

---

## 2. Reversible Silent Holds vs. Spontaneous Collapse Heating

- **Anchored Lean theorems:** `S3.reversible_bijection_zero_entropy_change`, `S4.programmable_metatime_decoupling`, `S4.closed_hold_zero_ticks_preserves_state`, `S4.open_hysteresis_cycle_ticks_and_heat`.
- **What is predicted:** A low-dimensional anchor that switches (crossing threshold `θ_lo` or `θ_hi`) and overwrites a bit that its drive cannot predict must release heat (`S4.switch_heat_ge_overwritten`). During isolated, deadband-protected reversible holds (`AllHold`), a system can evolve through arbitrarily many internal unitary steps with **zero** tick count and **zero** mandatory Landauer heat (`ΔH = 0`).
- **Strongest rival:** Objective spontaneous-collapse models (CSL, Diósi–Penrose), which predict continuous, unprompted Brownian/radiation heating even for completely isolated systems with no measurement anchor flipping.
- **What reduces confidence / falsifies:** Positive detection of spontaneous collapse heating in an isolated, anchor-free system whose energy budget cannot be attributed to environmental noise or registration coupling.

---

## 3. Evolving Dark Energy (`w₀ > -1`, `wₐ < 0`) & Cosmological Tensions *(Ensemble Hypothesis)*

- **Anchored Lean theorems:** `S2.bost_connes_hot_cold_transition`, `S6.clausius_iff_einstein_standard`, `S8.ensemble_tick_fraction_heat_density`.
- **How the argument works (and where the assumption sits):**
  1. `S6` proves Jacobson's conditional equivalence `Clausius ⇔ Einstein` with `G_N = 1/(4ħη)` and cosmological term `Λ`.
  2. `S8` proves that mean dissipative heat density `q = (activeCount / N) · b k_B T ln 2` vanishes iff all anchor sites sit in silent reversible holds, increases strictly with active tick fraction, and — **if** linearly coupled into an effective equation of state via `w_eff = -1 + c · q` (`c > 0`) — satisfies `w_eff > -1` whenever any dissipative tick occurs and relaxes toward `w_eff = -1` as active ticks freeze out.
  3. This qualitatively mirrors the direction of recent DESI BAO + Supernova + CMB multi-probe hints favoring `w₀ > -1`, `wₐ < 0` (evolving/weakening dark energy relative to static `Λ`).
- **Explicit caveats and honesty check:**
  - DESI multi-probe deviations sit around `~2.5–3.2σ`, well short of `5σ` discovery, and systematic calibration/dust uncertainties remain active debates.
  - Standard late-time `w₀–wₐ` evolution does **not** resolve the Hubble tension (`H₀`: ~67–68 km/s/Mpc CMB vs. ~73 km/s/Mpc local distance ladder) on its own — resolving `H₀` generally requires early-universe or interacting-sector physics.
  - The linear map `w_eff = -1 + c · q` is a **named phenomenological bridge** (`effectiveEoS`), not derived from a microscopic cosmological action in `S0`–`S8`.
- **Strongest rival:** Static `ΛCDM` (`w = -1`, `wₐ = 0`) plus observational systematics; or standard quintessence scalar fields.
- **What falsifies it:** Next-generation DESI, Euclid, and Vera C. Rubin (LSST) datasets converging tightly onto `w₀ = -1.00`, `wₐ = 0.00` (static cosmological constant), or demonstrating phantom behavior (`w_eff < -1`) at high confidence while dissipative density remains strictly nonnegative (`c q ≥ 0`).

---

## 4. Neutrino Oscillations & Flavor/Mass Basis Incompatibility *(Speculative Structural Lens)*

- **Anchored Lean theorems:** `S2.primeFlow_injective`, `S5.incompatible_low_dim_needs_higher_dim_translator`, `S8.oscillator_projection_incompatibility`.
- **What matches structurally:** Neutrino propagation occurs in the mass eigenbasis (oscillators with distinct frequencies), while detection projects onto the incompatible flavor basis. That is a textbook physical instance of two misaligned low-dimensional projections of a higher-dimensional oscillatory state (`oscillator_projection_incompatibility`).
- **What is NOT claimed:** This framework does **not** derive the three neutrino masses, the PMNS mixing angles, the mass ordering, or sterile neutrinos. Standard 3-flavor quantum mechanics already predicts ordinary neutrino oscillations accurately.
- **Potential future seam:** Long-baseline wave-packet decoherence bounds (e.g., JUNO, DUNE) constrain how much irreversible registration occurs between source and detector. Zero extra heat/decoherence during coherent flight is consistent with `ΔH = 0` reversible evolution; any anomalous baseline-dependent damping beyond standard wave-packet separation would need dedicated modeling.

---

## 5. Dark Matter & the `S₈` Clustering Tension *(Speculative Structural Lens)*

- **Anchored Lean theorems:** `S4.closed_hold_zero_ticks_preserves_state`, `S5.local_network_differential_proper_time`, `S6.clausius_iff_einstein_standard`, `S11.dark_bulk_gravitational_excess`.
- **Quantitative signature & discriminator:** `S11.dark_bulk_gravitational_excess` proves that whenever silent interior bulk modes contribute positive horizon area `δA_dark > 0` with zero additional EM crust ticks, the gravitational-to-luminous area ratio satisfies `R_GL = δA_total / δA_EM = 1 + δA_dark / δA_EM > 1` and grows strictly with `δA_dark` (consistent qualitatively with an uncoupled non-radiating sector, and **predicting persistent null results in direct EM/nuclear recoil dark-matter detectors** if the dark sector truly carries zero EM crust coupling — contrasted with WIMPs/axions).
- **What is NOT claimed:** This is strictly a conditional structural bound. It does **not** derive the cold dark matter relic abundance (`Ω_c h² ≈ 0.12`, `Ω_DM/Ω_b ≈ 5.36 ⇒ R_GL ≈ 6.36`), the CMB acoustic peak ratios, galaxy rotation curves, Bullet Cluster lensing offsets, or the `S₈` weak-lensing tension.
- **Strongest rival:** Standard particulate cold dark matter (WIMPs, axions) in `ΛCDM`.

---

## 6. Fold–Crumple–Heat-Death Mid-Epoch Window *(Thermodynamic Architecture)*

- **Anchored Lean theorems:** `S1.fold_info_eq_zero_iff`, `S9.zero_effort_trapped_at_crust`, `S9.living_dimensional_ingress`, `S11.fold_crumple_relaxation_cycle`, `S11.living_window_requires_mid_epoch_gradient`.
- **What is proved:** An unfolded state (`β = 0`) and a fully relaxed flat-energy heat-death state (`∀ i j, E i = E j`) both carry **zero structural information** (`foldInfo = 0`) and trap active mediator dimensionality at `k = 0`. Structural information and locked energy are strictly positive **only** in the mid-epoch folded phase (`β > 0` with non-degenerate `E`), where sustained gradients fund living dimensional ingress (`k₁ → k₂ ≤ m`, `× 2^Δk` reversible state gain, strict net dissipation savings) while cumulative Landauer heat export grows monotonically with tick count.
- **Falsifiable implication:** Any living or intelligent system deprived of sustained free-energy gradient (`P → 0`) must collapse its active high-dimensional mediation back toward low-dimensional equilibrium.

---

## Recommended Priority Order

1. **Test first (highest signal-to-noise):** The mesoscopic **Goldilocks V-curve** (`S3`, `S4`, `S8`) on an existing trapped-ion, superconducting-qubit, or microresonator Landauer platform.
2. **Watch empirically (no claim yet):** DESI / Euclid / Rubin constraints on `w₀–wₐ` vs. static `ΛCDM`, plus underground spontaneous-collapse heating bounds.
3. **Keep strictly framed as interpretive lenses:** Neutrino mass/flavor origins and dark matter microphysics until explicit quantitative derivations exist.
