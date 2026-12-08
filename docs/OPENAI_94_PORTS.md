# Audit and Improvements for Section 4 of OpenAI's 9/4 Preprint: Ports, Proof Chain, Constants, and Lemma 4.1

This document reports an audit and Lean 4 formalization of the partial proofs and case-split structure in Section 4 (`build/list.tex`) of OpenAI's unrefereed preprint *The matrix multiplication exponent is nine fourths* (24 November 2026) and its two companion preprints from [`openai/math`](https://github.com/openai/math):

- `[oaG]`: *Euclidean geometry in the asymptotic spectrum of tensors* (24 Nov 2026)
- `[oaP]`: *Circuit lower bounds for Hamiltonian cycle and the permanent* (24 Nov 2026)

We also inspected OpenAI's companion Lean 4 development (`lean/docs/107.md`, `lean/docs/379.md`, `lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/`) and Daniel Weis's translation to Boolean circuit libraries ([`danielweis/list-distinctness-circuits`](https://github.com/danielweis/list-distinctness-circuits)) to avoid duplication and compare proof routes.

All Lean declarations live in:
- `lean/mathlib/Unification/OpenAI94/Ports.lean`
- `lean/mathlib/Unification/OpenAI94/Section4Chain.lean`

Every theorem below is verified by `lean/mathlib/verify.sh` using only Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom global `axiom` declarations, and zero `native_decide`. **Important epistemic distinction:** the standalone analytic/combinatorial lemmas (`classHasPorts_mono`, `tree_poincare_le_four_scalar` for a supplied `TreeMedianPlacement`, `hadamard_sq_inQuadCone`, `pseudometric_inQuadCone`, `quad_poincare_ge_avg_graph_dist` for `pairVarianceD ρ ≤ γ`, `barycenter_variance_le_half_pairVariance`, `replacement_step_bound`, `replacement_fixed_point`, `port_seed_order_lower_bound`, `trivalent_size_volume_equiv`, `minimax_to_l1_lower_bound`, `geometric_recurrence_bound`, `geometric_recurrence_le`, `lemma_4_1_l2_to_l1_barrier`, `sqrt_log_lt_log`, and finite-graph `InQuadCone` primal/dual certificates `cycle4_quad_upper_bound`, `cycle5_quad_upper_bound`, `cycle5QuadWitness_*`, `petersenQuadWitness_*`) are **PROVED** unconditionally from definitions, whereas `single_seed_implies_hasPorts` (on `ReplacementProductStep`), the $\mathbb{F}_2 \leftrightarrow \mathbb{F}_4$ ports equivalence (`fieldHasPorts_iff_of_same_char`, on `SameCharSameSpectralClass`), and the Section 4 chain (`lemma_4_1_tag_lower_bound`, `theorem_2_2_no_ports`, `theorem_2_2_with_ports`, `theorem_2_2_from_section4_chain`, `explicit_sigma_no_ports`, `explicit_sigma_from_oracle_exponent`) are **CONDITIONAL** on explicit unproved **NAMED PREMISES** (`ReplacementProductStep`, `SameCharSameSpectralClass`, `Import_*`, `Section4_*`, plus `hVolGeExt` where applicable) passed as `Prop` hypotheses.

---

## Target 1: The Ports Question

### 1.1 Exact Definitions (`ClassHasPorts`, `FieldHasPorts`, and `σ(k)`)

From `[oaG]` (`port-graphs.tex`, Definition `def:ports`), `[oaP]` (`prices.tex` and `entropy.tex`), and `9/4` (`list.tex`):

- Given a finite `d`-regular symmetric multigraph $G = (V, A)$ (with nonnegative integer arc multiplicities $A_{uv} = A_{vu}$, row sums $\sum_v A_{uv} = d$, normalized kernel $G_{uv} = A_{uv}/d$, and self-loops/holding arcs counted once) and a placement $x : V \to X$ into a pseudometric space $(X, d_X)$, define the mean squared edge length and independent pair variance:
  $$\mathcal E_G(x) = \frac{1}{|V|}\sum_{u,v \in V} G_{uv}\,d_X(x_u, x_v)^2, \qquad \mathcal V(x) = \frac{1}{|V|^2}\sum_{u,v \in V} d_X(x_u, x_v)^2.$$
- A class $\mathcal C$ of Hadamard (complete $\mathrm{CAT}(0)$) spaces **has ports** (or **admits ports**) iff there exist a fixed degree $D \ge 1$ and a uniform Poincaré constant $\gamma > 0$ such that for every $M \in \mathbb{N}$ there is a $D$-regular symmetric multigraph $G$ with $|V(G)| \ge M$ satisfying $\mathcal V(x) \le \gamma\,\mathcal E_G(x)$ for every $X \in \mathcal C$ and every $x : V(G) \to X$.
  - Lean: `Unification.OpenAI94.RegularMultigraph`, `RegularMultigraph.edgeEnergy`, `RegularMultigraph.pairVariance`, `SatisfiesPoincare`, `ClassHasPorts`.
- A field $k$ **has ports** iff its class $\mathcal X_k$ of Hadamard spectral spaces (complete $\mathrm{CAT}(0)$ metric spaces induced by Strassen spectral wire prices $d_F(a,b) = \log_2 F(E_{ab}(2))$) has ports (`FieldHasPorts`).
- The exponent $\sigma(k) > 0$ in Theorem 2.2 (`thm:many`, `obstruction.tex`) is any positive real such that for all sufficiently large $w$ and all $1 \le t \le 2^w$, $\operatorname{vol}_k(D_w^{\otimes t}) > t n_w w^\sigma$, where $n_w = 2w \cdot 2^w$ (`listBits`, `Theorem_2_2_Statement`, `Theorem_2_2_WithExponent`).

### 1.2 What Was Decided, Reduced, and Remains Open for $\mathbb{F}_2$, $\mathbb{F}_3$, and $\mathbb{F}_4$

| Question | Status | Exact Result / Reduction | Lean Declaration(s) |
| --- | --- | --- | --- |
| Does $\mathbb{F}_2$ vs $\mathbb{F}_4$ differ? | **CONDITIONAL** on **NAMED PREMISE** `SameCharSameSpectralClass` (`[oaG]` Lemma `lem:comparison`, unproved here) | Conditional on `SameCharSameSpectralClass` ($\mathcal X_k$ depends only on $\operatorname{char}(k)$), **$\mathbb{F}_2$ has ports $\iff$ $\mathbb{F}_4$ has ports** (and $\mathbb{F}_{p^r}$ agrees with $\mathbb{F}_p$ for every $r \ge 1$). | `SameCharSameSpectralClass` (NAMED PREMISE), `fieldHasPorts_iff_of_same_char` (CONDITIONAL) |
| Do $\mathbb{F}_2$ ($\mathbb{F}_4$) or $\mathbb{F}_3$ have ports? | **OPEN** (reduced via **PROVED** `classHasPorts_mono` and **CONDITIONAL** `single_seed_implies_hasPorts` on `ReplacementProductStep`) | Neither $\mathbb{F}_2$ nor $\mathbb{F}_3$ is decided here or in `[oaG]`/`[oaP]`. `[oaG]` Proposition `lem:ports` proves ports only under the contradiction hypothesis that $F$ has a finite maximal spectral flat dimension (which `[oaG]` Theorem `thm:flats` rules out). Since $\mathcal X_p \subseteq \mathsf{Hadamard}$, a positive answer to Mendel–Naor's open Hadamard expander problem (`[MendelNaorHadamard]`, `[EMN]`) would immediately give `FieldHasPorts` for **every** field via `classHasPorts_mono`. Conversely, proving `¬ FieldHasPorts F_p` requires both a negative answer to Mendel–Naor and realizing expander-defeating Hadamard spaces as $\mathbb{F}_p$-spectral spaces. | `classHasPorts_mono` (PROVED), `ReplacementProductStep` (NAMED PREMISE), `single_seed_implies_hasPorts` (CONDITIONAL on `ReplacementProductStep`) |
| Can trees or Euclidean spaces obstruct ports? | **PROVED-WEAKER** (supplied `TreeMedianPlacement` only) | For any regular multigraph $G$ obeying a scalar ($\mathbb{R}$) Poincaré constant $\gamma \ge 0$ and any supplied `T : TreeMedianPlacement G`, `tree_poincare_le_four_scalar` proves $\mathcal V_T \le 4\gamma\,\mathcal E_{G,T}$. *(What is not formalized in Lean: constructing a `TreeMedianPlacement` for every finite metric tree, lifting to finite $\ell_2$-products and Hilbert spaces, and ruling out trees/Hilbert spaces as witnesses to `¬ FieldHasPorts`.)* | `TreeMedianPlacement` (DEFINITION), `tree_poincare_le_four_scalar` (PROVED-WEAKER for universal trees; PROVED for supplied `TreeMedianPlacement`) |
| Can a single finite graph certify `ClassHasPorts`? | **CONDITIONAL** on **NAMED PREMISE** `ReplacementProductStep` | Given a regular multigraph $H$ of order $n \ge 2$, $\beta \in \mathbb{R}$, $t \in \mathbb{N}$ with $0 < t$ and $3456\max(1,\beta) \le t$, and the named premise `ReplacementProductStep C H β t` (packaging the balanced replacement-product step of `[oaP]` Theorem `thm:loggraph`, whose construction from even $t \ge 2$, `SatisfiesPoincare C H β`, and $(2d+1)^t \le n/2$ is not formalized here), `single_seed_implies_hasPorts` proves `ClassHasPorts C` via $2d$-regular multigraphs of order $n^k$ and Poincaré constant $876\max(1,\beta)$. Independently, `port_seed_order_lower_bound` proves the arithmetic bound $1 \le d \land 3456 \le t \land (2d+1)^t \le n/2 \implies 2 \cdot 3^{3456} \le n$. | `barycenter_variance_le_half_pairVariance` (PROVED), `replacement_step_bound` (PROVED), `replacement_fixed_point` (PROVED), `ReplacementProductStep` (NAMED PREMISE), `single_seed_implies_hasPorts` (CONDITIONAL on `ReplacementProductStep`), `port_seed_order_lower_bound` (PROVED) |
| Can 4-point $\mathrm{CAT}(0)$ inequalities alone certify a port seed? | **PROVED-WEAKER** (per-pseudometric inequality `G.pairVarianceD ρ ≤ γ` only) | Every squared-distance table in a `HadamardSpaceData` (`hadamard_sq_inQuadCone`) and every *unsquared* pseudometric $\rho$ (`pseudometric_inQuadCone`) belong to `InQuadCone`. For any regular multigraph $G$, any pseudometric $\rho$ obeying $\rho(u,v) \le 1$ on arcs, and any $\gamma \ge 0$ satisfying `∀ D, InQuadCone D → G.pairVarianceD D ≤ γ * G.edgeEnergyD D`, `quad_poincare_ge_avg_graph_dist` proves `G.pairVarianceD ρ ≤ γ` (via `G.edgeEnergyD ρ ≤ 1`). *(What is not formalized in Lean: defining shortest-path graph distance $d_G$ on connected regular multigraphs, proving $\bar d_G = \Omega(\log n / \log d)$, and deriving port-seed non-certifiability.)* | `InQuadCone` (DEFINITION), `hadamard_sq_inQuadCone` (PROVED), `pseudometric_inQuadCone` (PROVED), `quad_poincare_ge_avg_graph_dist` (PROVED-WEAKER for $\Omega(\log n / \log d)$ obstruction; PROVED for `pairVarianceD ρ ≤ γ`) |

### 1.3 Exhaustive Exact-Arithmetic Computer Search on Small Regular Graphs

The deterministic, pure-Python exact-rational (`fractions.Fraction`) solver and independent full-graph primal+dual verifier lives at [`tools/quad_poincare_cert.py`](../tools/quad_poincare_cert.py), with its reproducible certified output in [`tools/quad_poincare_results.json`](../tools/quad_poincare_results.json) and unit tests in [`tests/test_quad_poincare_cert.py`](../tests/test_quad_poincare_cert.py). Re-verify from the repository root via:

```sh
python3 tools/quad_poincare_cert.py --verify-json tools/quad_poincare_results.json
python3 -m unittest tests/test_quad_poincare_cert.py
```

It certifies both primal feasibility in `InQuadCone` (exact scaled-integer check across all $n^4$ quadruples for $n \le 16$, and exact girth $\ge 5$ / `{0, 1, 3}` check plus orbit brute-force for Hoffman–Singleton) and exact rational dual optimality certificates on the full graph over:
1. **All 31 non-isomorphic connected $d$-regular simple graphs for $3 \le n \le 8$** ($n=3$: 1; $n=4$: 2; $n=5$: 2; $n=6$: 5; $n=7$: 4; $n=8$: 17), plus
2. **Four canonical distance-transitive expanders**: Petersen ($n=10, d=3$), Heawood ($n=14, d=3$), Clebsch ($n=16, d=5$), and Hoffman–Singleton ($n=50, d=7$).

Selected results. The columns $\bar d$, $\gamma_{\mathrm{cut}}$ and $\gamma_{\mathrm{quad}}$ are certified in exact rational arithmetic by `tools/quad_poincare_cert.py` for all 35 graphs (epistemic status: **exact-rational Python-certified**); the $\gamma_{\ell_2}$ column is a floating-point Jacobi eigenvalue computation (`gamma_l2_approx`) shown with the textbook closed form of the spectrum, not a solver certificate; with `C_4`, `C_5`, and Petersen additionally **Lean-checked** as noted below):

| Graph | $n$ | $d$ | $\bar d(G)$ (exact) | $\gamma_{\mathrm{cut}}(G)$ (exact) | $\gamma_{\ell_2}(G) = \frac{1}{1-\lambda_2}$ (approx.) | $\gamma_{\mathrm{quad}}(G)$ (exact) | $\frac{\log n}{\log(2d+1)}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $K_3$ | 3 | 2 | $2/3$ | $2/3$ | $2/3$ | $2/3$ | 0.683 |
| $C_4$ | 4 | 2 | $1$ | $1$ | $1$ | $1$ | 0.861 |
| $K_4$ | 4 | 3 | $3/4$ | $3/4$ | $3/4$ | $3/4$ | 0.712 |
| $C_5$ | 5 | 2 | $6/5$ | $6/5$ | $\frac{5+\sqrt{5}}{5} \approx 1.447$ | **$8/5 = 1.600$** | 1.000 |
| $K_{3,3}$ | 6 | 3 | $7/6$ | $1$ | $1$ | **$7/6 \approx 1.167$** | 0.921 |
| $Q_3$ (3-cube) | 8 | 3 | $3/2$ | $3/2$ | $3/2$ | $3/2$ | 1.069 |
| $K_{4,4}$ | 8 | 4 | $5/4$ | $1$ | $1$ | **$5/4 = 1.250$** | 0.946 |
| Petersen | 10 | 3 | $3/2$ | $3/2$ | $3/2 = 1.500$ | **$21/10 = 2.100$** | 1.183 |
| Heawood | 14 | 3 | $27/14$ | — | $\frac{3}{3-\sqrt{2}} \approx 1.892$ | **$47/14 \approx 3.357$** | 1.356 |
| Clebsch | 16 | 5 | $25/16$ | — | $5/4 = 1.250$ | **$25/16 = 1.5625$** | 1.156 |
| Hoffman–Singleton | 50 | 7 | $91/50$ | — | $7/5 = 1.400$ | **$133/50 = 2.660$** | 1.445 |

**Key findings from the exact search:**
- Every single graph on $n \le 8$ and all four distance-transitive expanders up to $n = 50$ fail the finite-seed threshold by more than three orders of magnitude ($\log n / \log(2d+1) \le 1.445 \ll 3456 \max(1, \gamma_{\ell_2})$, the Lean threshold in `ReplacementProductStep`).
- The 4-point $\mathrm{CAT}(0)$ cone already strictly separates from $\gamma_{\ell_2}$ at $n = 5$ ($C_5$: $8/5$ vs $\frac{5+\sqrt{5}}{5}$) and on girth-5 expanders (Petersen: $21/10$ vs $3/2$; Hoffman–Singleton: $133/50$ vs $7/5$). The small-graph certificates verified directly in Lean (`Ports.lean`) are:
  - `cycle4_quad_upper_bound` (**PROVED**): exact dual upper bound $\mathcal V(D) \le 1 \cdot \mathcal E_{C_4}(D)$ for all $D \in \mathrm{InQuadCone}$ on $C_4$.
  - `cycle5_quad_upper_bound`, `cycle5QuadWitness_quad_nat`, `cycle5QuadWitness_inQuadCone`, `cycle5QuadWitness_ratio` (**PROVED**): matching exact dual upper bound and primal `InQuadCone` witness ($V = 8/5, E = 1$) certifying $\gamma_{\mathrm{quad}}(C_5) = 8/5$ in Lean.
  - `petersenQuadWitness_quad_nat`, `petersenQuadWitness_inQuadCone`, `petersenQuadWitness_ratio` (**PROVED**): primal `InQuadCone` witness ($V = 21/10, E = 1$) on the Petersen graph (with the matching dual optimality bound certified in exact rational arithmetic by `tools/quad_poincare_cert.py`).
- *(Literature context, not formalized in Lean)*: By Reshetnyak's majorization theorem on 5-cycles, in any genuine $\mathrm{CAT}(0)$ space every 5-cycle obeys $\sum_i d(v_i, v_{i+2})^2 \le \phi^2 \sum_i d(v_i, v_{i+1})^2$ ($\phi^2 = \frac{3+\sqrt{5}}{2} \approx 2.618 < 3$), ruling out the `D_2 = 3` quadrilateral witness on both $C_5$ and the Petersen graph.

### 1.4 Conditional Consequences for Theorem 2.2 and Lemma 4.1 (and Comparison with OpenAI's Lean Proof)

*(The two branches below summarize the conditional Section 4 case split formalized in Target 2 for an abstract `(C, Mnet)`; none of the Target 2 named premises is proved in this repository.)*

- **If $k$ has NO ports ($\neg\text{FieldHasPorts } k$):**
  - **Lemma 4.1 (`lem:uniform-demand`) is active and non-vacuous**, giving $\Omega(r\sqrt{\log q})$ fixed-topology permutation routing lower bounds over $k$.
  - **Theorem 2.2 (`thm:many`)** follows from Section 4.2 alone (using `[oaP]`'s `prod:main` and `cor:graph-entropy`, without needing `prop:oracle-descent` or `thm:batches`), yielding **every fixed $\sigma \in (0, 1/2)$** uniformly for all $t \ge 1$.
- **If $k$ HAS ports ($\text{FieldHasPorts } k$):**
  - **Lemma 4.1 (`lem:uniform-demand`) becomes vacuous** (its hypothesis `"Let the field have no ports"` is false).
  - **Theorem 2.2 (`thm:many`)** relies on Section 4.3 (`prop:oracle-descent` from `[oaG]` and `thm:batches` from `[oaP]`), yielding $\sigma \in (0, a)$ where $a$ is the oracle-descent exponent (smaller than $0.02$ in `[oaG]` `exact.tex`).
- **Notable discovery in OpenAI's own Lean formalization (`openai/math`, `BatchDescent/Hard.lean` & `Packing/Beat.lean`):**
  OpenAI's machine-checked proof of `ManyList` actually **bypasses the ports case split altogether** for Theorem 2.2. Instead of splitting on ports (`ClassHasPorts`), `choose_rotor (.inr ht)` uses the negation `¬ Tagged.Hard F` directly to obtain cheap routing gadgets (`Rotor`s) driving batch descent into the diagonal contradiction (`Processor.hard_of_descent`). That route proves `ManyList` without `prod:main` or `cor:graph-entropy` (with a tiny non-explicit $\eta$), whereas **Lemma 4.1** and `[oaP]`'s arithmetic-circuit case split still depend on the ports dichotomy.

---

## Target 2: Conditional Section 4 Proof Chain in Lean

In `lean/mathlib/Unification/OpenAI94/Section4Chain.lean`, every unproved companion import and local bridge used in Section 4 is stated as an explicit **NAMED PREMISE** (`Prop` hypothesis, not a global Lean `axiom` and **not** proved in this repository), and `Theorem_2_2_Statement` is proved **CONDITIONALLY** from those named premises via the excluded-middle case split on `ClassHasPorts`:

| Preprint Ref | Lean Named Premise (`Prop`) | Status | Role in Conditional Proof |
| --- | --- | --- | --- |
| `[oaP]` Theorem `prod:main` | `Import_oaP_ProductTheorem` | **NAMED PREMISE** | Extracts a nonempty no-ports subclass `M ⊆ C` closed under positive rescaling and convex combinations of squared-distance tables (`ℓ₂` products + rescaling). |
| `[oaP]` Corollary `cor:graph-entropy` | `Import_oaP_GraphEntropyBound` | **NAMED PREMISE** | Uniform squared-distance lower bound for rescaling-closed `M` without ports, `α` with undirected support max degree `≤ d_max` (`d_max ≥ 2`), and `μ` obeying both `μ.prob p ≤ 1 / (r * q)` and the conditional row-mass bound `μ.prob (u, v) ≤ (1 / q) * ∑ w, μ.prob (u, w)` (`r ≥ 1`, `q ≥ 2`), for every `ν ≤ 2μ`. |
| `[oaG]` Proposition `prop:oracle-descent` | `Import_oaG_OracleDescentWithSubstitution` | **NAMED PREMISE** | Single-step descent on `volUniversal ℓ j` with `t`-batched `Tag(h, h)` substitution and replication `d ≤ 2^{C_d (log h)^2}`. |
| `[oaP]` Theorem `thm:batches` | `Import_oaP_ExactBatchLowerBound` | **NAMED PREMISE** | Polynomial 1-copy upper bound `C_poly * ℓ^{A₀}` + submultiplicativity + exact batch lower bound `vol((U_ℓ^*)^{⊗j}) > j ℓ^{1+δ}` for `j ≤ 2^{ℓ^ξ}`. |
| Section 4.1 (`list.tex` lines 11–43) | `Section4_TwoListTagReduction` | **NAMED PREMISE** | Two-list reduction `volTag h t ≤ 2 * volDistinct (h+1) t + C₀ * t * 2^h * h`. |
| Section 4.2 (`list.tex` lines 66–80, 109–116) | `Section4_RoutingMinimaxBridge` | **NAMED PREMISE** | Graph augmentation (`α` undirected support max degree `≤ 5`), uniform-destination pair-mass (`μ.prob p ≤ 1 / (r * q)`) and conditional row-mass (`μ(u, v) ≤ (1 / q) μ_X(u)`) bounds, spectral price monotonicity `r E_μ[d] ≤ m E_α[d]`, and bilinear minimax on compact convex `K` and `{ν ≤ 2μ}`. |

**Main theorems in `Section4Chain.lean` (with exact epistemic status):**
- **PROVED:** `trivalent_size_volume_equiv`: proves `size ≤ volume ≤ (5/2) * size ≤ 3 * size` from trivalency `2W + e ≤ 3V`.
- **PROVED:** `minimax_to_l1_lower_bound`: proves the full conditioning/Markov + Cauchy–Schwarz step of Lemma 4.1 (`E_μ[√D] ≥ (1/2)√B` and `E_α[√D] ≤ 1`).
- **PROVED:** `geometric_recurrence_bound`, `geometric_recurrence_le`: exact closed-form geometric contraction bounds.
- **PROVED:** `lemma_4_1_l2_to_l1_barrier`, `sqrt_log_lt_log`: exact $L^2 \to L^1$ square-root barrier for Section 4.2.
- **CONDITIONAL (`Import_oaP_ProductTheorem`, `Import_oaP_GraphEntropyBound`, `Section4_RoutingMinimaxBridge`):** `lemma_4_1_tag_lower_bound` proves the `Ω(t 2^h h √h)` lower bound on `tagTopSize h t` in the no-ports branch.
- **CONDITIONAL (`Section4_TwoListTagReduction` + the no-ports premises above):** `theorem_2_2_no_ports` proves `Theorem_2_2_WithExponent Mnet σ` for **every** `0 < σ < 1/2` when `¬ ClassHasPorts C`.
- **CONDITIONAL (`Section4_TwoListTagReduction`, `Import_oaG_OracleDescentWithSubstitution`, `Import_oaP_ExactBatchLowerBound`, `hVolGeExt`):** `theorem_2_2_with_ports` proves the complete `L`-step descent iteration and contradiction with `thm:batches` for **every** `0 < σ < a` when `ClassHasPorts C`.
- **CONDITIONAL (all six named premises above + `hVolGeExt`):** `theorem_2_2_from_section4_chain` combines both branches into `Theorem_2_2_Statement Mnet`.

### Audit Findings (Unstated / Implicit Steps Recorded Exactly)

1. **Spectral price monotonicity for variable vertex tables (`list.tex` lines 74–80):** The proof averages $r \mathbb{E}_\mu[d] \le m \mathbb{E}_\alpha[d]$ across permutations using a fixed topology whose vertex tables depend on $\pi$; this requires that every local vertex tensor over $k$ is a restriction of its incident wires with price $0$ (imported from `[oaG]` Section `sec:spectra`, surfaced explicitly in `Section4_RoutingMinimaxBridge`).
2. **Volume-vs-size conversion in Section 4.3 (`list.tex` lines 177 & 203):** `prop:oracle-descent` bounds *size* while `thm:batches` lower-bounds *volume*; the proof implicitly converts via `volume ≤ 3 * size` (proved in `trivalent_size_volume_equiv`) and absorbs the normalization constant (`list.tex` lines 156–159) into `C'`.
3. **Lower bound `N ≤ s` of the descent size range (`list.tex` line 148 & 198):** At every iteration `k`, `volUniversal ℓ j_k ≥ j_k * ℓ ≥ N^2 ≥ N` requires the mild structural fact that any network with `e` exterior bits has volume `≥ e` (surfaced explicitly as `hVolGeExt : ∀ ℓ j, j * ℓ ≤ Mnet.volUniversal ℓ j`).
4. **Single-`h` sufficiency (`list.tex` lines 162–164):** Section 4.3 states the contradiction hypothesis for `"arbitrarily large w = h + 1"`, and indeed the entire `L`-step iteration runs at a single sufficiently large `h` without needing consecutive values of `h`.
5. **Submultiplicativity of `volUniversal` (`list.tex` line 180):** Starting with `j_0 = N^2` copies of the polynomial-size network for `U_ℓ^*` uses `volUniversal ℓ j_0 ≤ j_0 * volUniversal ℓ 1` (disjoint union of copies; made explicit in `Import_oaP_ExactBatchLowerBound`).

---

## Target 3: Conditional Explicit Constants (Abstract Model; $\sigma(\mathbb{F}_2) = 1/3$ Not Proved)

**Epistemic status for $\mathbb{F}_2$:** **$\sigma(\mathbb{F}_2) = 1/3$ is NOT proved** in this repository (nor is $\sigma(\mathbb{F}_2) = \min(a/2, 1/3)$ proved unconditionally for $\mathbb{F}_2$). Every declaration below quantifies over an abstract `C : Set HadamardSpaceData` and `Mnet : Section4NetworkModel` (not instantiated to $\mathbb{F}_2$) and is **CONDITIONAL** on the listed named premises.

1. **Sharpening of Section 4.3's exponent bound (`theorem_2_2_with_ports`, CONDITIONAL):**
   In `list.tex` lines 161–162, the preprint chooses $b > \max\{2, 2/\xi\}$ and $0 < \sigma < \min\{a/4,\, b\delta/4,\, 1/4\}$. Auditing the `L`-step iteration shows that **$b$ has no upper bound** in Section 4.3: for any fixed $b$, $\ell = h^b = N^{o(1)}$ stays polynomially small compared to $N = 2^h$, so $s_k = N^{2+o(1)} \le N^4$ still holds for all sufficiently large $h$. Choosing
   $$b > \max\!\left(2,\; \frac{2}{\xi},\; 1 + \sigma,\; \frac{\sigma + \varepsilon}{\delta}\right), \qquad \varepsilon = \frac{a - \sigma}{2}$$
   removes $\delta$, $\xi$, and $1/4$ from the cap on $\sigma$, proving `Theorem_2_2_WithExponent Mnet σ` for every $0 < \sigma < a$ conditionally on `ClassHasPorts C`, `Section4_TwoListTagReduction Mnet`, `Import_oaG_OracleDescentWithSubstitution C Mnet a`, `Import_oaP_ExactBatchLowerBound C Mnet`, and `hVolGeExt`.
2. **Conditional explicit formulas proved in Lean (for an abstract `(C, Mnet)`, not instantiated to $\mathbb{F}_2$):**
   - **No-ports branch (`explicit_sigma_no_ports`, CONDITIONAL on `¬ ClassHasPorts C`, `Section4_TwoListTagReduction Mnet`, `Import_oaP_ProductTheorem C`, `Import_oaP_GraphEntropyBound`, `Section4_RoutingMinimaxBridge C Mnet`):** proves `Theorem_2_2_WithExponent Mnet (1 / 3)` (and `theorem_2_2_no_ports` proves every $0 < \sigma < 1/2$). Because `¬ FieldHasPorts F_2` and the named premises are unproved, **$\sigma(\mathbb{F}_2) = 1/3$ is OPEN / NOT PROVED**.
   - **With-ports branch (`theorem_2_2_with_ports`, CONDITIONAL on `ClassHasPorts C`, `Section4_TwoListTagReduction Mnet`, `Import_oaG_OracleDescentWithSubstitution C Mnet a`, `Import_oaP_ExactBatchLowerBound C Mnet`, `hVolGeExt`):** proves `Theorem_2_2_WithExponent Mnet σ` for every $0 < \sigma < a$ (in particular $\sigma = a / 2$).
   - **Across both branches (`explicit_sigma_from_oracle_exponent`, CONDITIONAL on `Section4_TwoListTagReduction Mnet`, `Import_oaP_ProductTheorem C`, `Import_oaP_GraphEntropyBound`, `Section4_RoutingMinimaxBridge C Mnet`, `Import_oaG_OracleDescentWithSubstitution C Mnet a`, `Import_oaP_ExactBatchLowerBound C Mnet`, and `hVolGeExt`):** proves `Theorem_2_2_WithExponent Mnet (min (a / 2) (1 / 3))` across both branches of the case split.
3. **Why no concrete numerical lower bound for $\sigma(\mathbb{F}_2)$ follows unconditionally from Section 4 yet:**
   In `[oaG]` Proposition `prop:oracle-descent` (`exact.tex` line 185), $a \in (0, 0.02)$ is chosen small enough that $2^{O(s)}\operatorname{polylog} h = O(h^{0.1})$ where $s = \lceil 2 a \log h \rceil$; the hidden constant inside $2^{O(s)}$ comes from `[oaG]` Theorem `thm:compressor`, which depends on the **port-graph degree $D$ and Poincaré constant $\gamma$** of $\mathcal X_2$. Until either (i) `¬ FieldHasPorts F_2` is established together with the no-ports premises (which would yield $\sigma(\mathbb{F}_2) = 1/3$), or (ii) an explicit port-graph family $(D, \gamma)$ for $\mathcal X_2$ is constructed (fixing an explicit numerical $a > 0$, hence $\sigma = a/2$), or (iii) OpenAI's port-free Lean proof in `BatchDescent/Hard.lean` has its `choose_rotor` / `gadget_exists` constants extracted numerically, no concrete numerical positive lower bound for $\sigma(\mathbb{F}_2)$ is available from Section 4 alone.

---

## Target 4: The Lemma 4.1 Gap ($\Omega(r\sqrt{\log q})$ vs $\Omega(r\log q)$)

A Beneš network routes every permutation on $r$ bits in size $O(r\log r)$ (so for $q = N = 2^h$ in `Tag(h, h)`, the natural upper bound is $O(r\log q)$), whereas Lemma 4.1 proves only $\Omega(r\sqrt{\log q})$.

**Exact obstacle (proved in Lean as `lemma_4_1_l2_to_l1_barrier` and `sqrt_log_lt_log`):**
Section 4.2 combines two norms of different homogeneity:
1. **Linear ($L^1$) spectral price inequality (`list.tex` line 74):** $r\,\mathbb{E}_\mu[d] \le m\,\mathbb{E}_\alpha[d]$.
2. **Quadratic ($L^2$) graph-entropy / Poincaré bound (`[oaP]` `cor:graph-entropy`):** $\mathbb{E}_\nu[d^2] \ge (c\log q)\,\mathbb{E}_\alpha[d^2]$ for all $\nu \le 2\mu$, derived from the $\mathrm{CAT}(0)$ Cartan barycenter variance inequality (which is inherently quadratic in $d$).

In `lemma_4_1_l2_to_l1_barrier`, we formally prove that for any disjoint edge and demand laws $\alpha, \mu$ and any $B = c\log q \ge 0$, the constant-scale assignment $D \equiv B$ on demand pairs and $D \equiv 1$ on edges satisfies **every** hypothesis of Section 4.2's minimax/Markov/Cauchy–Schwarz step with exact equality ($\mathbb{E}_\alpha[D] = 1$ and $\mathbb{E}_\nu[D] = B$ for all $\nu \le 2\mu$), yet yields the exact ratio
$$\frac{r\,\mathbb{E}_\mu[\sqrt{D}]}{\mathbb{E}_\alpha[\sqrt{D}]} = r\sqrt{B} = r\sqrt{c\log q}.$$
Therefore:
- **No improvement** inside Section 4.2's minimax / conditioning / Cauchy–Schwarz step can push $\Omega(r\sqrt{\log q})$ toward $\Omega(r\log q)$.
- Improving $\sqrt{\log q}$ toward $\log q$ would require replacing `[oaP]`'s quadratic $\mathrm{CAT}(0)$ barycenter calculus (`lem:power`, `thm:loggraph`, `cor:graph-entropy`) with either a genuine **$L^1$ (linear-distance) graph-entropy bound** $\mathbb{E}_\nu[d] \ge c\log q \cdot \mathbb{E}_\alpha[d]$ in spectral spaces (which would have to avoid Hilbert spaces, where $\mathbb{E}_\mu[\|x_u-x_v\|]/\mathbb{E}_\alpha[\|x_u-x_v\|]$ is bounded by $O(\sqrt{\log q})$ on bounded-degree expanders by Matoušek's $L^1$ extrapolation / Gaussian concentration!) or a multi-cut non-$\mathrm{CAT}(0)$ invariant outside `[oaG]`/`[oaP]`'s framework.

---

## Verification

Run from the repository root:

```sh
bash lean/mathlib/verify.sh
```

Both `Unification/OpenAI94/Ports.lean` and `Unification/OpenAI94/Section4Chain.lean` are imported by `Unification.lean` and audited by `verify.sh` for zero forbidden keywords (`sorry`, `admit`, `axiom`, `native_decide`) and full theorem-level foundation audits (`propext`, `Classical.choice`, `Quot.sound` only).
