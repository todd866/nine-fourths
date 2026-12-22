# Critical Translation Layers: Rigorous Studies at Hard-to-Falsify Boundaries

*Curated companion notes to `domains/lean/Domains/Criticality.lean` and `domains/rust/src/criticality.rs`. These four literatures study exactly the regime highlighted by this ontology: **low-dimensional macroscopic laws emerging across a translation boundary near a critical point, where interior microscopic parameters are difficult or impossible to isolate from coarse records alone.***

---

## 1. Sloppy Models & Renormalization-Group Parameter Compression

- **Key paper:** Machta, B. B., Chachra, R., Transtrum, M. K., & Sethna, J. P. (2013). *Parameter space compression underlies emergent theories and predictive models.* **Science**, 342(6158), 604–607.
- **Why it fits:** Using the Fisher Information Matrix (FIM) on Kadanoff block-spin coarse-graining (Ising & diffusion models), Machta et al. prove that as you move outward from microscopic interior states to macroscopic records, eigenvalues spread exponentially across orders of magnitude. Only a handful of "stiff" combinations survive above noise; the vast "sloppy" tail becomes **empirically invisible from low-dimensional crust measurements**.
- **Lean bridge:** `Domains.Criticality.sloppy_fim_eigenvalue_compression` — geometric decay `λ₀ r^j` falls strictly below any finite measurement floor `ε > 0` past cutoff `j_c`.
- **Rust check:** For `λ₀ = 1`, `r = 0.5`, `ε = 10⁻⁴`, only **14 of 100** modes remain stiff; **86 interior modes** are hidden below the resolution floor.
- **Warrant note:** Exact theorem on the assumed geometric spectrum; whether a given biological/physical model has a geometric FIM spectrum is an empirical diagnostic.

---

## 2. Thermodynamic Uncertainty Relation (TUR) for Precision Clocks

- **Key paper:** Barato, A. C., & Seifert, U. (2015). *Thermodynamic uncertainty relation for biomolecular processes.* **Physical Review Letters**, 114, 158101.
- **Why it fits:** On any non-equilibrium steady-state Markov network (e.g., molecular clocks, biochemical oscillators, metabolic sensors), achieving a given signal-to-noise precision in a low-dimensional output current requires a **minimum entropy production rate** `σ ≥ 2 k_B J² / var(J)`. High precision on the crust literally costs quadratic heat.
- **Lean bridge:** `Domains.Criticality.tur_precision_requires_dissipation` — proves `σ > 0`, exact quadratic lower bound, and strict monotonicity as variance tightens.
- **Rust check:** Tightening relative error by `10×` (`0.1 → 0.01`) multiplies the minimum entropy production floor by exactly **`100×`**.
- **Warrant note:** Exact implication of the Barato–Seifert TUR inequality (which itself holds under continuous-time Markovian non-equilibrium steady states; underdamped, periodic, or quantum-coherent systems require generalized TUR bounds).

---

## 3. Plasma-Membrane 2D Ising Criticality

- **Key papers:**
  - Veatch, S. L., et al. (2008). *Critical fluctuations in plasma membrane vesicles.* **ACS Chemical Biology**, 3(5), 287–293.
  - Machta, B. B., Papanikolaou, S., Sethna, J. P., & Veatch, S. L. (2011). *Minimal model of plasma membrane heterogeneity requires coupling cortical actin to criticality.* **Biophysical Journal**, 100(7), 1668–1677.
- **Why it fits:** Living cell membranes sit remarkably close to a 2D liquid–liquid miscibility critical point in the **2D Ising universality class (`ν = 1`)**. Coupling to the cortical actin cytoskeleton prevents macroscopic collapse while stabilizing long-range critical fluctuations that mediate protein clustering and allosteric regulation—literally a living critical translation layer separating interior biochemistry from exterior signals.
- **Lean bridge:** `Domains.Criticality.critical_correlation_divergence` — `ξ(δ) = ξ₀ / δ` increases strictly as reduced temperature `δ → 0+` and surpasses every finite length `L`.
- **Rust check:** At `ξ₀ = 1 nm`, reducing `δ` from `0.1` to `0.01` expands correlation length from `10 nm` to `100 nm`.
- **Warrant note:** `ν = 1` is exact for the 2D Ising class; how closely intact living membranes sit to `T_c` across cell types and temperatures remains an active experimental measurement.

---

## 4. Criticality in Living Systems — and Healthy Falsification Skepticism

- **Key papers:**
  - Mora, T., & Bialek, W. (2011). *Are biological systems poised at criticality?* **Journal of Statistical Physics**, 144, 268–302.
  - Hidalgo, J., Grilli, J., Suweis, S., Muñoz, M. A., Banavar, J. R., & Maritan, A. (2014). *Information-based fitness and the emergence of criticality in living systems.* **PNAS**, 111(28), 10095–10100.
  - Muñoz, M. A. (2018). *Colloquium: Criticality and dynamical scaling in living systems.* **Reviews of Modern Physics**, 90, 031001.
- **Why it fits:** Hidalgo et al. formalize why co-evolving systems maximizing representation accuracy + flexibility self-tune toward critical boundaries—directly echoing `S9_LivingIngress` (lifting dimensionality inward against an incompatible environment). Crucially, Muñoz (2018) provides the **best self-critique in the field**: power laws alone are easy to fake (e.g., latent common drives, sub-critical mixtures, or finite-size sampling artifacts), which is why distinguishing genuine criticality from sloppy/mundane rivals requires scaling collapse, susceptibility divergence, and strict negative controls.
- **Honest rule:** Never treat a single power-law plot or "looks critical" fit as proof of our ontology. Use `S3`/`S9` Landauer heat accounting, TUR precision bounds, and sloppy-model FIM spectra as quantitative discriminators.
