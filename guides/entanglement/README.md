# Entanglement in Matrix Models of Turbulence

Guide paper ([PDF](entanglement.pdf), [LaTeX](entanglement.tex)) and [citation audit](CITATIONS_CHECKED.md).
Lean sources: `lean/mathlib/Unification/Quantum/*.lean`, `Unification/Quantum.lean`,
`Whole/SeparatingTest.lean`, `Whole/Zeitlin*.lean`, `Whole/RecordMatch.lean`, `Unification/CodeShadow.lean`.

## The claim, at its status

| System | Status | What holds |
| --- | --- | --- |
| Matrix fluids | theorem (Lean) | Half-side lifts are proved on the torus and the sphere; a lift makes $T_{N/2}$ a linear restriction of the vector field. The inverse of the Laplacian up to scalars is supplied by hand. |
| Zeitlin's quantum model | theorem for the finite model | Commutator bracket with $\hbar_N = 2\pi/N$, isospectral Lax flow, unitary state evolution, Poisson limit pointwise on structure constants. |
| Resolved 3D Navier–Stokes vertex | theorem, conditional | At the K41 cut-off, the largest matrix multiplication restriction has side $\mathrm{Re}^{(9/4)/\omega+o(1)}$. |
| Real 3D turbulence, living matter | hypothesis | The separating test can exclude a restricted common-basis model for measured response tables. |

The multiplication tensor $T_n = \sum_{i,j,k} e_{ij}\otimes e_{jk}\otimes e_{ki}$ is a closed triangle of three maximally entangled pairs. Its rank is the least GHZ dimension that restricts to it. The asymptotic cost exponent exceeds the cut exponent by $\omega-2$. Under K41 scaling the finite vertex has a largest matrix multiplication restriction of side $\mathrm{Re}^{1+o(1)}$ if $\omega=9/4$.

## Figures

All stills exist as PDF and PNG in `figures/`. One command regenerates everything, including the animations:

```sh
python3 -m venv .venv && .venv/bin/pip install numpy scipy matplotlib pillow
.venv/bin/python make_figures.py          # add --only rank_vs_ghz,cell_count for a subset
pdflatex entanglement && bibtex entanglement && pdflatex entanglement && pdflatex entanglement
```

`ffmpeg` is used for the MP4 files when it is on the `PATH`; without it only the GIFs are written.

| File | Content |
| --- | --- |
| `figures/fig_rank_vs_ghz` | Rank bounds of $T_{2^k}$ against the cut $n^2$, and the same as qubit GHZ states per cut qubit |
| `figures/fig_cell_count` | Separated products of the resolved vertex against $\mathrm{Re}$: $6(3K+1)^3$ and $\mathrm{retained}(K)$ both track $\mathrm{Re}^{9/4}$; $\hbar_N$ at the record side |
| `figures/fig_separating_test` | $S = M_1\,\mathrm{adj}(M_0)\,M_2 - M_2\,\mathrm{adj}(M_0)\,M_1$ computed on channel banks, on $T_n$, and on $T_2\oplus D_m$ |
| `figures/fig_zeitlin_snapshot` | Zeitlin $\mathfrak{su}(64)$ torus model: vorticity, spectrum change, conservation of spectrum and energy |

![Rank against GHZ cost](figures/fig_rank_vs_ghz.png)

![Cell count against Reynolds number](figures/fig_cell_count.png)

![Separating test](figures/fig_separating_test.png)

![Zeitlin snapshot](figures/fig_zeitlin_snapshot.png)

The EPR triangle for $T_2$ is drawn in TikZ inside `entanglement.tex` (Figure 1).

## Animations

**Zeitlin vorticity, $N = 64$.** The clock-and-shift torus model of `Unification/Quantum/Dynamics.lean`,
integrated with an exponential midpoint method. Every step conjugates $W$ by a unitary, preserving
the $64$ eigenvalues of $W$ up to floating-point error. An explicit
RK4 run at the same step is shown alongside for comparison.

![Zeitlin vorticity, N = 64](figures/zeitlin_vorticity.gif)

MP4: [`figures/zeitlin_vorticity.mp4`](figures/zeitlin_vorticity.mp4)

**A triangle of entangled pairs closing.** The straight path $(1-s)D_4 + sT_2$ in tensor space, from
one shared label of dimension 4 to the triangle of three EPR pairs. Every cut keeps Schmidt rank 4
and has entropy $\log 4$ at both ends; the separating test grows from 0 to its $T_2$ value.

![A triangle of entangled pairs closing](figures/triangle_closing.gif)

MP4: [`figures/triangle_closing.mp4`](figures/triangle_closing.mp4)

## Reading the paper against the library

| Section of the paper | Lean anchors |
| --- | --- |
| 2. The triangle | `Quantum.multiplicationVector`, `mulAmplitude_basis`, `multiplication_cut_ranks`, `multiplication_product_lower_bound`, `Whole.cuts_do_not_fix_whole` |
| 3. GHZ cost | cited: Chitambar–Duan–Shi, Strassen, Winograd; formalised: rank $\ge n^2+1$ |
| 4. The record | `Turbulence.KolmogorovScaling.recordCells_eq_rpow`, `Whole.record_finite_bounds`, `maximalRecordSide_greatest`, `record_rank_sandwich`, `k41_maximal_record_side`, `record_side_nine_fourths` |
| 5. The separating test | `Whole.separatingTest_simultaneous_diagonal`, `separatingTest_limit`, `separatingTest_witness_ne_zero`; `CodeShadow.separatingTest_eq_zero_of_borderRankLe`, `borderRank_gt_cut_of_triangleContent`; `Quantum.separating_excludes_channel_closure`, `tensor_excluded_by_slices` |
| 6. Matrix fluids | `Quantum.clockShiftMode_mul`, `weyl_sine_bracket`, `rescaled_weyl_bracket`, `poisson_coefficient_limit`, `lax_trace_powers`, `lax_isospectral`, `von_neumann_solution`; `Whole.SideLift`, `sideLift_field_restriction`, `twisted_torus_half_side`, `weyl_conjugation_stencil`; `Quantum.record_side_classical_limit`, `hbar_record_side_exponent` |
| 7. Records and states | `Quantum.clockRecord_iff_closedLoops`, `wordTrace_is_loop_sum`, `record_density_unique`, `EffectProbability.born_rule`, `triangle_preparation`, `quantum_from_nine_fourths` |
