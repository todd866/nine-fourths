# Reader Tracks through the Proof Spine

Choose a 10-minute entry route based on your background. Every claim in these tracks cites its exact Lean 4 declaration in [`lean/mathlib/`](../../lean/mathlib/) and links to the interactive explorer and physics toys on Coherence Dynamics.

Every route ends at [`Unification.Spine.emergent_spacetime`](../../lean/mathlib/Unification/Spine.lean), and earlier bundles are steps toward it.

> **Fastest standalone start:** **[`todd866/dimensional-unification`](https://github.com/todd866/dimensional-unification)** distils the minimal `S0`–`S11` spine (`3,335` lines, Mathlib only) alongside an [8-page plain-English Field Guide PDF](https://github.com/todd866/dimensional-unification/blob/main/docs/Dimensional_Unification_Field_Guide.pdf) and 6 granular Lean + Rust science modules (`domains/`).

| Track | Audience | Core Entry Question | Interactive Companion |
|---|---|---|---|
| [Mathematicians](MATHEMATICIANS.md) | Algebra, complexity, PDEs | Why do $n^2$ cuts fail to determine $T_n$, and why does Galerkin have zero excess while Zeitlin embeds $T_{\lfloor N/2\rfloor}$? | Separating Test & Zeitlin Fluid |
| [Physicists](PHYSICISTS.md) | Relativity, QM, stat mech, GR | How do clock-free loop records yield density matrices, Busch's Born rule, Jacobson's $G_{ab} = 8\pi G T_{ab}$, and Kerr–Newman/Page/FLRW horizons? | Clocks, Horizon & Page Curve |
| [Biologists & Neuroscientists](BIOLOGISTS.md) | Tissue electrophysiology, neural dynamics | What does "high-dimensional whole bound to a low-dimensional code shadow" mean, and how do you test it with a clocked/unclocked control? | Separating Test & Code Shadow |
| [Skeptics](SKEPTICS.md) | Referees & critics | Which statements are pure math (0 assumptions), which are conditional on $\omega = 9/4$ (2026 preprint) or the Second Law, and which depend on `P`, `H1`, or `H2`? | Hypothesis X-Ray (Pure Math filter) |

All cited Lean theorems are checked under Lean 4.36.0 from their stated premises, and depend only on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
