# Track C — For Biologists & Neuroscientists (Wholes, Code Shadows, and Assays)

**Core question:** Why can a warm, unclocked living system carry coherent high-dimensional dynamics without paying the K41 $\mathrm{Re}^{9/4} = (L/\eta)^3$ thermal cost of recording every degree of freedom?

> **Standalone fast-track:** See [`S9_LivingIngress.lean`](https://github.com/todd866/dimensional-unification/blob/main/DimensionalUnification/S9_LivingIngress.lean), [`domains/lean/Domains/Neurophysiology.lean`](https://github.com/todd866/dimensional-unification/blob/main/domains/lean/Domains/Neurophysiology.lean), [`Criticality.lean`](https://github.com/todd866/dimensional-unification/blob/main/domains/lean/Domains/Criticality.lean), and the [*BioSystems* Part II draft](https://github.com/todd866/dimensional-unification/blob/main/papers/biosystems/manuscript.md) in **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)**.

### 1. A code shadow preserves triangle content at low heat
- Under `Unification.Hinge.H2`, a low-dimensional, rate-independent linear shadow map (`Unification.CodeShadow.CodeLayer`) writes $\le \text{codeDim}$ cells at minimum erasure heat $\le k_B T \ln 2 \cdot \text{codeDim}$ (beyond the sustaining free-energy flow of the coherent interior) while leaving the underlying whole's triangle content ($S \neq 0$) intact (`Unification.CodeShadow.intelligence_resists_decoherence_of_cut`).
- By contrast, trying to write the whole into separated products (`Unification.CodeShadow.SeparatedProductPolicy`) incurs diverging heat ratio (`Unification.Registration.whole_to_cut_heat_ratio_tendsto_atTop`) and erases the separating witness ($S = 0$).

### 2. Why registered time compresses and dilates
- On the thresholded rate law $\min(v/\theta, B)$ (`Unification.CodeTiming.PushResponse`), a static whole writes zero records; low positive change rate drives `registeredRate → 0` and `interRecordInterval → +∞` (highway hypnosis); hard pushes past bandwidth $B$ saturate writes and drive the unregistered activity fraction toward $1$ (`Unification.CodeTiming.pushResponse_time_dilation`).
- Weakly coupled oscillators with an irrational frequency ratio never share a global period (`Unification.Scale.Hierarchy.common_period_iff_rational_ratios`), and bounded-rate discrete counters always leave continuous change between writes (`Unification.Metatime.metatime_from_nine_fourths`).

### 3. How to test this empirically (and what controls are mandatory)
1. **Pick a 3-way perturbation–state–readout response table** (voltage-dye imaging, multi-unit electrophysiology, or double-mutant residue tables) with cut size $c$.
2. **Compute $S(M_0,M_1,M_2)$** (`Whole.separatingTest`) and test effective rank $r$ vs. $c$.
3. **Always run two negative controls:**
   - **Ohmic difference control:** Pure endpoint differences $G_{ij}(V_i - V_j)$ have identically zero closed-triangle sum (`Whole.ohmic_triangle_sum_zero`).
   - **Clocked-vs-unclocked contrast:** A clocked computer also yields $S \neq 0$, so compare native unpaced tissue against a paced/clamped regime (`USES.md` §1).
4. **Separate damping from phase locking:** Viscosity/damping shrinks active cell count without changing the bilinear interaction tensor (`Unification.Turbulence.TurbulentFlow.raising_syncRate_lowers_whole_and_cells`, `Whole.symBilinearOfQuad_indep_linear`).

### 4. Further reading
- [USES.md](../USES.md) · [Metatime guide](../../metatime/metatime.pdf) · [Paper draft (PDF)](https://github.com/todd866/nine-fourths/blob/main/paper/whole-nine-fourths-draft.pdf)
