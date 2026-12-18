# Prior Art and Novelty Assessment for `note/note.tex`

## Scope of the note under review

`note/note.tex` (*Matrix multiplication inside the ideal fluid*) studies the exact algebraic complexity of evaluating the Euler–Zeitlin vector field $Q_N(W) = [\Delta_N^{-1} W, W]$ on trace-free $N \times N$ matrices for three discrete Laplacians $\Delta_N$: the Hoppe–Yau sphere Laplacian, the double-commutator torus Laplacian, and Zeitlin's centred-symbol torus Laplacian. Its main claims are:

1. **Theorem A and Proposition 4 (tied commutator lower bound at side $\lfloor N/2 \rfloor$):** For each of the three Laplacians and $N \ge 3$, a single exact evaluation of $Q_N$ returns an arbitrary product of two $\lfloor N/2 \rfloor \times \lfloor N/2 \rfloor$ matrices after linear input encoding and linear output decoding, despite the linear constraint $P = \Delta_N^{-1}W$ tying the two arguments of the commutator. Consequently, the polar tensor rank $R(B_{Q_N})$, the nonscalar multiplicative complexity $L(Q_N)$ over $\mathbb{C}$ (and on the real form $\mathfrak{su}(N)$, Remark 3), and the total scalar arithmetic cost for one exact evaluation all have asymptotic exponent $\omega$, the matrix-multiplication exponent.
2. **Proposition 5 and Remark 6 (numerical one-step maps):** By a border-rank specialisation ($h \to 0$) and Bini's theorem, any consistent explicit polynomial one-step map $\Phi_h(W) = W + h Q_N(W) + O(h^2)$ evaluated by a rational straight-line program symbolically over $\mathbb{C}(h)$ has cost exponent at least $\omega$ (and exactly $\omega$ for fixed-stage explicit Runge–Kutta methods). The same lower bound holds for the quadratic part of the Modin–Viviani isospectral midpoint step, and exponent exactly $\omega$ holds for a division-free circuit over $\mathbb{C}(h)$ computing that step unrolled to any fixed number $k$ of fixed-point iterations. Full implicit solves to convergence, general implicit or splitting schemes outside that circuit model, and numerical stability are left open.
3. **Proposition 7 and Sections 5–6 (comparisons, related brackets, and finite-size bounds):** A dealiased 2D Fourier Galerkin truncation on the torus has polar tensor rank linear in the number of retained modes (exponent $2$ in linear resolution $N$, separating it from Zeitlin by $N^{\omega - 2 + o(1)}$). Section 5 classifies independent-input classical Lie brackets ($\mathfrak{so}_N, \mathfrak{su}_N, \mathfrak{sp}_{2N}$), BFSS double commutators, Nahm equations, banded/rigid-body brackets ($O(N)$ despite Casimirs), and Zeitlin MHD/QG. Section 6 treats Modin–Preston axisymmetric 3D flow (Proposition 9), maximal product side for the independent commutator (Proposition 12), and the $N=3$ gap between one evaluation and the polar form (Proposition 13); the note explicitly disclaims novelty for Propositions 12 and 13.

All DOIs and arXiv identifiers below were resolved on 4 December 2026 via `doi.org`, Crossref metadata, and `arxiv.org` (with full-text or abstract inspection for the open-access and arXiv items).

---

## 1. Algebraic complexity: matrix-multiplication reductions, commutators, Lie algebras, and constrained bilinear or quadratic maps

### General algebraic complexity and reductions to single-argument or constrained maps

- **Strassen, V.** (1969). Gaussian elimination is not optimal. *Numerische Mathematik*, 13(4), 354–356. DOI: `10.1007/BF02165411`.
  - *What it proves:* Gives the first subcubic algorithm for $n \times n$ matrix multiplication ($O(n^{\log_2 7})$) and reduces matrix inversion, linear system solving, and determinant evaluation to matrix multiplication with the same exponent.
  - *Relation to the note:* **Distinct.** Provides the foundational definition of $\omega$ and classical linear-algebra reductions, not a reduction from matrix multiplication to a constrained commutator or fluid vector field.

- **Winograd, S.** (1970). On the number of multiplications necessary to compute certain functions. *Communications on Pure and Applied Mathematics*, 23(2), 165–179. DOI: `10.1002/cpa.3160230204`.
  - *What it proves:* Establishes foundational lower bounds on nonscalar multiplications for bilinear and linear-plus-quadratic evaluations via linear independence of columns/slices (the substitution method).
  - *Relation to the note:* **Distinct.** Supplies classical linear-in-dimension slice lower bounds (akin to the lower-bound half of Proposition 7), whereas Theorem A obtains a super-quadratic $\omega$-exponent lower bound via restriction of matrix multiplication.

- **Strassen, V.** (1973). Vermeidung von Divisionen. *Journal für die reine und angewandte Mathematik*, 264, 184–202. DOI: `10.1515/crll.1973.264.184`.
  - *What it proves:* Proves that divisions in a rational straight-line program over an infinite field can be eliminated for homogeneous polynomial components, in particular bounding the quadratic homogeneous part of a rational computation using $L$ nonscalar multiplications and divisions by a sum of at most $L$ products of pairs of linear forms.
  - *Relation to the note:* **Overlaps (reused tool, cited).** Theorem A(ii) and Proposition 5 directly apply Strassen's homogeneous-component extraction and polarisation ($R(B_Q) \le 2L(Q)$); that circuit-to-tensor-rank step is standard prior art.

- **Bini, D.** (1980). Relations between exact and approximate bilinear algorithms. Applications. *Calcolo*, 17(1), 87–97. DOI: `10.1007/BF02575865`.
  - *What it proves:* Proves that the border rank $\underline{R}(\langle n,n,n \rangle)$ has the same asymptotic exponent $\omega$ as exact tensor rank $R(\langle n,n,n \rangle)$.
  - *Relation to the note:* **Overlaps (reused tool, cited).** Proposition 5 and Remark 6 directly invoke Bini's theorem to convert a border-rank bound over $\mathbb{C}(h)$ as $h \to 0$ into an exponent-$\omega$ lower bound.

- **Schönhage, A.** (1981). Partial and total matrix multiplication. *SIAM Journal on Computing*, 10(3), 434–455. DOI: `10.1137/0210032`.
  - *What it proves:* Establishes the asymptotic sum inequality linking border rank of direct sums of matrix multiplication tensors to $\omega$.
  - *Relation to the note:* **Distinct.** Concerns upper bounds on $\omega$ from approximate decompositions rather than lower bounds for evaluating structured physical vector fields.

- **Strassen, V.** (1983). Rank and optimal computation of generic tensors. *Linear Algebra and its Applications*, 52–53, 645–685. DOI: `10.1016/0024-3795(83)80041-X`.
  - *What it proves:* Introduces commutator-based equations (Strassen's equations) on tensor slices to derive border-rank lower bounds, yielding $\underline{R}(\langle n,n,n \rangle) \ge \frac{3}{2}n^2 - 1$.
  - *Relation to the note:* **Distinct.** Uses matrix commutators as an algebraic obstruction to bound the rank of a given tensor, rather than determining the complexity of evaluating a commutator map itself.

- **Bürgisser, P., Clausen, M., & Shokrollahi, M. A.** (1997). *Algebraic Complexity Theory* (Grundlehren der mathematischen Wissenschaften, Vol. 315). Springer. DOI: `10.1007/978-3-662-03338-8`.
  - *What it proves:* Standard reference consolidating restriction, degeneration, border rank, Strassen's division elimination, polarisation of quadratic maps, Bini's theorem, and textbook reductions showing that single-matrix operations such as matrix squaring $X \mapsto X^2$ (via block off-diagonal encoding) and matrix inversion have the same asymptotic complexity exponent $\omega$ as general matrix multiplication.
  - *Relation to the note:* **Overlaps (reused framework, cited).** The reduction of matrix multiplication to a single evaluation of a quadratic map ($X \mapsto X^2$) and all algebraic-complexity machinery in Theorem A(ii)–(iii) and Proposition 5 are textbook here; however, the block-squaring trick relies on a symmetric product ($X^2 \ne 0$) and does not handle an alternating bracket $[P, W]$ constrained by $P = \Delta_N^{-1}W$, where $[W,W] \equiv 0$.

- **Bläser, M.** (2000). Lower bounds for the bilinear complexity of associative algebras. *Computational Complexity*, 9(2), 73–112. DOI: `10.1007/PL00001605`.
  - *What it proves:* Proves general linear-in-dimension lower bounds on the bilinear complexity of finite-dimensional associative algebras, including $R(\langle n,n,n \rangle) \ge \frac{5}{2}n^2 - 3n$.
  - *Relation to the note:* **Distinct.** Proves concrete linear-in-$n^2$ lower bounds for associative algebra products rather than $\omega$-equivalence reductions for constrained Lie brackets.

- **Bläser, M.** (2013). Fast matrix multiplication. *Theory of Computing, Graduate Surveys*, 5, 1–60. DOI: `10.4086/toc.gs.2013.005`.
  - *What it proves:* Surveys tensor rank, border rank, restriction, degeneration, Strassen's laser method, and standard reductions between matrix multiplication, squaring, inversion, and algebra multiplication.
  - *Relation to the note:* **Distinct.** Expository reference for the standard reduction framework; contains no treatment of Euler–Arnold or Laplacian-constrained commutator maps.

- **Landsberg, J. M.** (2017). *Geometry and Complexity Theory* (Cambridge Studies in Advanced Mathematics, Vol. 169). Cambridge University Press. DOI: `10.1017/9781108183192`.
  - *What it proves:* Develops algebraic-geometric and representation-theoretic methods (secant varieties, Koszul/Young flattenings, symmetry groups) for rank and border rank of matrix multiplication and structure tensors of algebras.
  - *Relation to the note:* **Distinct.** Focuses on geometric lower bounds and upper-bound methods for $\omega$ and symmetric/algebra structure tensors, not reductions to Laplacian-coupled quadratic vector fields.

- **Chiantini, L., Hauenstein, J. D., Ikenmeyer, C., Landsberg, J. M., & Ottaviani, G.** (2018). Polynomials and the exponent of matrix multiplication. *Bulletin of the London Mathematical Society*, 50(3), 369–389. DOI: `10.1112/blms.12147`, arXiv:`1706.05074`.
  - *What it proves:* Decomposes $M_{\langle n \rangle} = sM_{\langle n \rangle} + \Lambda M_{\langle n \rangle}$ into the Jordan structure tensor $sM_{\langle n \rangle}(A) = \operatorname{tr}(A^3)$ and the $\mathfrak{gl}_n$ Lie-bracket structure tensor $\Lambda M_{\langle n \rangle}$, and proves that restricting $sM_{\langle n \rangle}$ to structurally constrained linear subspaces—symmetric matrices, traceless symmetric matrices, and zero-diagonal symmetric matrices—preserves the matrix-multiplication exponent $\omega$ (in both tensor rank and Waring rank).
  - *Relation to the note:* **Overlaps in method, distinct in map.** Demonstrates that block embeddings can survive linear subspace constraints on single-argument symmetric matrix maps, which is conceptually adjacent to the note's embeddings, but treats the symmetric cubic $\operatorname{tr}(A^3)$ rather than a skew-symmetric commutator tied by a discrete Laplacian.

### Bilinear complexity of Lie algebras ($\mathfrak{sl}_n$, $\mathfrak{gl}_n$, classical families) and commutators

- **Mirwald, R.** (1986). The algorithmic structure of $\mathfrak{sl}(2,k)$. In *Algebraic Algorithms and Error-Correcting Codes (AAECC-3)*, LNCS 229, pp. 274–287. Springer. DOI: `10.1007/3-540-16776-5_730`.
  - *What it proves:* Determines the exact bilinear complexity ($R = 5$) and characterizes the structure of optimal bilinear algorithms for the Lie bracket of $\mathfrak{sl}_2$.
  - *Relation to the note:* **Distinct.** Fixed-dimension ($N=2$) analysis of the unconstrained $\mathfrak{sl}_2$ bracket; note that the Zeitlin model is trivial or degenerate at $N=2$ and Theorem A concerns asymptotic $N \to \infty$ with the Laplacian constraint.

- **de Groote, H. F., & Heintz, J.** (1986). A lower bound for the bilinear complexity of some semisimple Lie algebras. In *Algebraic Algorithms and Error-Correcting Codes (AAECC-3)*, LNCS 229, pp. 211–222. Springer. DOI: `10.1007/3-540-16776-5_724`.
  - *What it proves:* Proves linear-in-dimension lower bounds on the bilinear complexity of semisimple Lie brackets with independent arguments, including $R(T_{\mathfrak{sl}_n}) \ge 2n^2 - n - 1$.
  - *Relation to the note:* **Distinct (cited).** Yields an $O(n^2)$ lower bound for the unconstrained $\mathfrak{sl}_n$ bracket, which neither establishes exponent $\omega$ nor handles the quadratic Laplacian-coupled field $Q_N(W) = [\Delta_N^{-1}W, W]$.

- **de Groote, H. F.** (1987). *Lectures on the Complexity of Bilinear Problems* (Lecture Notes in Computer Science, Vol. 245). Springer. DOI: `10.1007/BFb0020719`.
  - *What it proves:* Systematic treatise on bilinear complexity of finite-dimensional algebras, tensor rank, isotropy groups, and optimal algorithms for associative and non-associative multiplication maps.
  - *Relation to the note:* **Distinct.** Standard background monograph on bilinear complexity of algebras; does not contain an $\omega$-reduction for Laplacian-tied commutator maps.

- **Ye, K., & Lim, L.-H.** (2018). Fast structured matrix computations: tensor rank and Cohn–Umans method. *Foundations of Computational Mathematics*, 18(1), 45–95. DOI: `10.1007/s10208-016-9332-x`, arXiv:`1601.00292`.
  - *What it proves:* Generalises the Cohn–Umans framework and tensor-rank analysis to bilinear maps on structured matrices (Toeplitz, Hankel, symmetric, skew-symmetric, banded) and proves in Section 16 that the $2 \times 2$ matrix commutator $[A,X]$ has tensor rank $5$ or $6$ and border rank $5$, explicitly leaving $n > 2$ open in that framework.
  - *Relation to the note:* **Overlaps in theme, distinct in result.** Addresses bilinear complexity of structured matrix products and small-size commutators with independent arguments, not asymptotic $\omega$-hardness of the constrained quadratic map $[\Delta_N^{-1}W, W]$.

- **Lim, L.-H., & Ye, K.** (2020). Ubiquity of the exponent of matrix multiplication. In *Proceedings of the 45th International Symposium on Symbolic and Algebraic Computation (ISSAC '20)*, pp. 8–11. ACM. DOI: `10.1145/3373207.3403979`.
  - *What it proves:* Proves that the matrix-multiplication exponent $\omega$ governs: (i) the commutator bracket on $\mathfrak{gl}_n(\mathbb{F})$ (Proposition 2.1); (ii) the bilinear and multiplicative complexity exponents equally, with real and complex exponents agreeing under complexification (Propositions 3.1–3.3, Corollary 3.4); (iii) all classical infinite families of semisimple Lie algebras ($\mathfrak{sl}_{n+1}, \mathfrak{so}_{2n+1}, \mathfrak{sp}_{2n}, \mathfrak{so}_{2n}$), Jordan algebras, and Clifford algebras (Theorems 4.1–4.3); and (iv) the evaluation of any fixed noncommuting matrix polynomial $f(A_1, \dots, A_k)$ or rational function on $n \times n$ matrices (Theorem 5.1). (The 4-page ISSAC paper is an extended abstract stating the theorems and deferring proofs to a preprint.)
  - *Relation to the note:* **Anticipates Section 5 and Remark 3; distinct from Theorem A (cited).** Directly anticipates the asymptotic exponent-$\omega$ statements in Section 5 for independent classical Lie brackets ($\mathfrak{so}_N, \mathfrak{su}_N, \mathfrak{sp}_{2N}$), Nahm equations, and (on unconstrained matrices) BFSS double commutators, as well as the real-versus-complex exponent equivalence in Remark 3. However, it does **not** anticipate Theorem A: Theorem 4.1 treats Lie brackets with independent arguments, and Theorem 5.1 applies only to fixed noncommuting polynomials/rational functions of matrices (for which any univariate polynomial $p(W)$ satisfies $[p(W), W] \equiv 0$), whereas $Q_N(W) = [\Delta_N^{-1}W, W]$ couples the two arguments through a size-dependent linear superoperator $\Delta_N^{-1}$ whose kernel and spectrum are tied to the sphere or torus geometry.

- **Bari, K. K.** (2022). On the structure tensor of $\mathfrak{sl}_n$. *Linear Algebra and its Applications*, 653, 266–286. DOI: `10.1016/j.laa.2022.08.012`, arXiv:`2105.08171`.
  - *What it proves:* Obtains finite-size rank and border-rank bounds for independent Lie-bracket structure tensors using Koszul flattenings, border substitution, border apolarity, and numerical decompositions: $\underline{R}(T_{\mathfrak{sl}_3}) \ge 16$, $R(T_{\mathfrak{sl}_3}) \le 20$, $\underline{R}(T_{\mathfrak{sl}_4}) \ge 28$, $\underline{R}(T_{\mathfrak{so}_4}) \ge 9$, and $\underline{R}(T_{\mathfrak{so}_5}) \ge 19$.
  - *Relation to the note:* **Distinct (cited).** Establishes fixed-size geometric border-rank bounds for the unconstrained $\mathfrak{sl}_n$ bracket, whereas `note.tex` proves an all-$N$ reduction of $\langle \lfloor N/2 \rfloor \rangle$ into the Laplacian-constrained field $Q_N$.

- *Terminological check on "commutator complexity":* In the published literature, the exact phrase "commutator complexity" refers to unrelated problems—primarily the NP-completeness of deciding commutator length in non-abelian groups and universal-algebraic commutator methods in circuit/automata complexity (e.g., Tesson–Thérien)—rather than the bilinear complexity of evaluating matrix commutators, which is indexed under "bilinear complexity of Lie algebras" and "structure tensor of $\mathfrak{sl}_n / \mathfrak{gl}_n$" as covered above.

---

## 2. Computational cost of Zeitlin, sine-bracket, matrix-hydrodynamics, and spectral/FFT fluid solvers

### Quantization, Zeitlin models, and Lie–Poisson integrators

- **Hoppe, J.** (1989). Diffeomorphism groups, quantization, and $\mathrm{SU}(\infty)$. *International Journal of Modern Physics A*, 4(19), 5235–5248. DOI: `10.1142/S0217751X89002235`.
  - *What it proves:* Constructs the matrix-harmonic basis approximating the Poisson algebra of smooth functions on $S^2$ by $\mathfrak{su}(N)$ as $N \to \infty$.
  - *Relation to the note:* **Distinct.** Supplies the algebraic quantization underlying the spherical Zeitlin model without computational complexity analysis.

- **Bordemann, M., Hoppe, J., Schaller, P., & Schlichenmaier, M.** (1991). $\mathrm{gl}(\infty)$ and geometric quantization. *Communications in Mathematical Physics*, 138(2), 209–244. DOI: `10.1007/BF02099490`.
  - *What it proves:* Rigorously establishes the $L_\alpha$-approximation of the Poisson algebra on closed surfaces (including $S^2$ and $\mathbb{T}^2$) by $\mathfrak{su}(N)$ via geometric quantization.
  - *Relation to the note:* **Distinct (cited).** Background justification for the matrix discretization; contains no algorithmic complexity bounds.

- **Zeitlin, V.** (1991). Finite-mode analogs of 2D ideal hydrodynamics: coadjoint orbits and local canonical structure. *Physica D: Nonlinear Phenomena*, 49(3), 353–362. DOI: `10.1016/0167-2789(91)90152-Y`.
  - *What it proves:* Introduces the finite-mode $\mathfrak{su}(N)$ "sine-bracket" discretization of 2D incompressible Euler equations on the flat torus, preserving $N-1$ discrete Casimirs and the Lie–Poisson structure; direct evaluation in the Fourier/sine-bracket basis costs $O(N^4)$ arithmetic, while the matrix commutator form gives an $O(N^3)$ upper bound.
  - *Relation to the note:* **Distinct (cited).** Defines the torus model and centred Laplacian symbol studied in Theorem A, but makes no complexity lower-bound claim.

- **McLachlan, R. I.** (1993). Explicit Lie–Poisson integration and the Euler equations. *Physical Review Letters*, 71(19), 3043–3046. DOI: `10.1103/PhysRevLett.71.3043`, arXiv:`chao-dyn/9304011`.
  - *What it proves:* Constructs an explicit, Casimir-preserving Lie–Poisson splitting integrator for Zeitlin's torus sine-bracket system at odd prime $N$ by splitting the Hamiltonian into $O(N)$ exactly integrable subsystems solved via $3(N^2-1)/2$ one-dimensional FFTs of length $N$, achieving $O(N^3 \log N)$ arithmetic per step (improving over $O(N^4)$ direct sine-bracket evaluation).
  - *Relation to the note:* **Distinct (cited), with a methodological caveat.** McLachlan's integrator is neither polynomial in $(W, h)$ nor does it evaluate $Q_N(W)$ directly, illustrating why Proposition 5's lower bound does not automatically rule out non-polynomial splitting integrators; however, its $O(N^3 \log N)$ cost is strictly worse than cubic (and than $O(N^\omega)$).

- **Hoppe, J., & Yau, S.-T.** (1998). Some properties of matrix harmonics on $S^2$. *Communications in Mathematical Physics*, 195(1), 67–77. DOI: `10.1007/s002200050379`.
  - *What it proves:* Defines the discrete spherical Laplacian $\Delta_N W = \sum_a [S_a, [S_a, W]]$, proves its eigenvalues are $\ell(\ell+1)$ ($0 \le \ell < N$), and exhibits its tridiagonal structure along matrix diagonals.
  - *Relation to the note:* **Distinct (cited).** Supplies the sphere operator and spectral/tridiagonal structure used in Theorem A and Proposition 4, with no complexity lower bound.

- **Zeitlin, V.** (2004). Self-consistent finite-mode approximations for the hydrodynamics of an incompressible fluid on nonrotating and rotating spheres. *Physical Review Letters*, 93(26), 264501. DOI: `10.1103/PhysRevLett.93.264501`.
  - *What it proves:* Formulates the $\mathfrak{su}(N)$ matrix-hydrodynamics discretization of 2D Euler on rotating and non-rotating spheres using Hoppe's matrix harmonics and the Hoppe–Yau Laplacian.
  - *Relation to the note:* **Distinct (cited).** Defines the spherical Euler–Zeitlin system; contains no algorithmic complexity lower bound.

- **Modin, K., & Viviani, M.** (2020). Lie–Poisson methods for isospectral flows. *Foundations of Computational Mathematics*, 20(4), 889–921. DOI: `10.1007/s10208-019-09428-w`, arXiv:`1808.02827`.
  - *What it proves:* Introduces the family of isospectral symplectic Runge–Kutta (ISOSYRK) integrators directly on reductive matrix Lie algebras, preserving coadjoint orbits and Lie–Poisson structure without computing matrix exponentials, at the cost of dense matrix multiplications per nonlinear iteration.
  - *Relation to the note:* **Distinct (not cited directly in `note.bib`, though its scheme is cited via `mv20`).** Establishes the geometric integrator family whose fixed-$k$-unrolled midpoint member is bounded in Remark 6, with no lower-bound proof.

- **Viviani, M.** (2020). A minimal-variable symplectic method for isospectral flows. *BIT Numerical Mathematics*, 60(3), 741–758. DOI: `10.1007/s10543-019-00792-1`, arXiv:`1904.07117`.
  - *What it proves:* Derives the minimal-variable second-order isospectral midpoint scheme on quadratic Lie algebras, minimizing the number of matrix multiplications per nonlinear iteration while preserving isospectrality and Lie–Poisson geometry.
  - *Relation to the note:* **Distinct (not cited in `note.bib`).** Optimises constant factors in the $O(N^3)$ matrix-multiplication count of the midpoint scheme analysed in Remark 6.

- **Modin, K., & Viviani, M.** (2020). A Casimir preserving scheme for long-time simulation of spherical ideal hydrodynamics. *Journal of Fluid Mechanics*, 884, A22. DOI: `10.1017/jfm.2019.944`, arXiv:`1812.11055`.
  - *What it proves:* Applies the isospectral midpoint integrator to Zeitlin's spherical model and shows (Section 2.3) that $\Delta_N^{-1}W$ can be applied in $O(N^2)$ operations via sparse tridiagonal LU factorization, establishing that dense matrix multiplication in the commutator is the $O(N^3)$ bottleneck per time step.
  - *Relation to the note:* **Overlaps on the upper-bound observation (cited).** Identifies the $O(N^2)$ Laplacian solve and $O(N^3)$ commutator upper bound, but proves no lower bound showing that exact evaluation cannot beat $O(N^\omega)$.

- **Cifani, P., Viviani, M., & Modin, K.** (2023). An efficient geometric method for incompressible hydrodynamics on the sphere. *Journal of Computational Physics*, 473, 111772. DOI: `10.1016/j.jcp.2022.111772`, arXiv:`2206.05466`.
  - *What it proves:* Exploits diagonal-block tridiagonal splitting of $\Delta_N$ and parallel ScaLAPACK matrix multiplication to run spherical Zeitlin simulations up to $N = 4096$ at $O(N^3)$ per step; explicitly states (Section 1, p. 3) that constructing a Lie–Poisson integrator with complexity lower than $O(N^3)$ (toward $O(N^2)$) remains an open problem.
  - *Relation to the note:* **Distinct (cited; poses the motivating problem).** Frames the subcubic/$O(N^2)$ open question that `note.tex` partially resolves negatively for exact evaluation of $Q_N$ and for symbolic-in-$h$ polynomial and fixed-$k$-unrolled midpoint steps (showing $O(N^2)$ requires $\omega = 2$).

- **Franken, A. D., Caliaro, M., Cifani, P., & Geurts, B. J.** (2024). Zeitlin truncation of a shallow water quasi-geostrophic model for planetary flow. *Journal of Advances in Modeling Earth Systems*, 16(6), e2023MS003901. DOI: `10.1029/2023MS003901`.
  - *What it proves:* Extends Zeitlin's spherical discretization and isospectral midpoint integration to the shallow-water quasi-geostrophic equation with screened Laplacian $(\Delta_N - \mu)$, at $O(N^3)$ cost per step.
  - *Relation to the note:* **Distinct (not cited in `note.bib`).** Provides the physical QG model whose torus screened-Laplacian hardness is proved in Section 5 of `note.tex`.

- **Pagliantini, C.** (2024; v3 2025). Geometric low-rank approximation of the Zeitlin model of incompressible fluids on the sphere. arXiv:`2412.08182`.
  - *What it proves:* Approximates the spherical Zeitlin model by truncating the initial vorticity matrix $W_0$ to rank $r \le N$ and evolving an $N \times r$ eigenvector frame via Lie-group / implicit-midpoint methods on the Stiefel manifold. The unbanded fixed-spectrum flow solves the exact Zeitlin equation for the truncated start $\Pi_r W_0$, so it equals the full flow exactly when $\operatorname{rank} W_0 \le r$; banding the stream matrix additionally changes the vector field (to a Lie–Poisson flow with modified Hamiltonian). Per step, the implicit midpoint factor scheme costs $O(N^2 r q)$ for $q$ nonlinear iterations, the explicit Cayley scheme $O(N r^2 s^2 + r^3 s^4 + N^2 r s)$ for $s$ stages, and the banded factor variants are linear in $N$ for fixed $r$, bandwidth and solver counts (Props. 4.1, 4.2, 5.2–5.4); all return to cubic scaling at $r = N$. Proposition 3.1 bounds the rank error by the spectral tail of $W_0$, with a factor growing exponentially in time. See [PAGLIANTINI.md](PAGLIANTINI.md) for the agreement conditions, the error bounds and a small-time counterexample to the coefficient in her banded-stream estimate (5.4).
  - *Relation to the note:* **Distinct, and a key missing reference.** A specialist referee will raise this paper directly alongside Cifani–Viviani–Modin (2023): it achieves $O(N^2)$ Lie–Poisson integration of Zeitlin's model by *modifying the problem* to low-rank approximate states ($r \ll N$), which does not contradict Theorem A because a step on supplied low-rank factors, or with a modified stream, is not an exact evaluation on all inputs; at $r = N$ her counts are cubic, and exact evaluation costs $N^{\omega - o(1)}$ by Theorem A. She cites Cifani–Viviani–Modin for the quadratic stream solve and does not claim to settle their question.

- **Modin, K., & Preston, S. C.** (2025). Zeitlin's model for axisymmetric 3D Euler equations. *Nonlinearity*, 38(2), 025008. DOI: `10.1088/1361-6544/ada511`.
  - *What it proves:* Formulates an $\mathfrak{su}(n) \times \mathfrak{u}(n)$ Zeitlin-type matrix discretization of axisymmetric 3D Euler flow with swirl, $F_n(W, B) = (-[P, W+B], -[P, B])$.
  - *Relation to the note:* **Distinct (cited).** Defines the model analysed in Proposition 9 of `note.tex` (where $P$ and $B$ are independent, making the exponent-$\omega$ reduction much simpler than Theorem A).

- **Modin, K., & Viviani, M.** (2026). Two-dimensional fluids via matrix hydrodynamics. *Archive for Rational Mechanics and Analysis*, 250(1), 10. DOI: `10.1007/s00205-025-02154-4`, arXiv:`2405.14282`; and **Modin, K., & Viviani, M.** (2026). A brief introduction to matrix hydrodynamics. *Journal of Computational Dynamics*, 14, 17–35. DOI: `10.3934/jcd.2026001`, arXiv:`2508.07088`.
  - *What they prove:* Comprehensive mathematical survey and hands-on introduction to matrix hydrodynamics, covering convergence as $N \to \infty$, canonical scale separation, $O(N^2)$ tridiagonal spectral/Laplacian transforms, and practical $O(N^3)$ BLAS-based simulation.
  - *Relation to the note:* **Distinct (ARMA survey cited; JCD survey not cited).** Establish the analytical and numerical baseline of the field without algebraic complexity lower bounds.

- **Cifani, P., Modin, K., Pagliantini, C., & Viviani, M.** (2026). Isospectral symplectic Runge–Kutta schemes as Lie group methods. *Journal of Computational Dynamics*, 14, 67–73. DOI: `10.3934/jcd.2026008`, arXiv:`2509.20620`.
  - *What it proves:* Shows that symplectic Runge–Kutta methods applied to the transport formulation on the Lie group are equivalent to ISOSYRK schemes on the Lie algebra and can reduce constant-factor operation counts for multi-stage methods.
  - *Relation to the note:* **Distinct (not cited).** Improves constant factors for higher-order ISOSYRK methods without altering the $O(N^3)$ scaling on full-rank matrices.

- **Roop, M.** (2026). Hamiltonian formulation and matrix discretization for axisymmetric magnetohydrodynamics. arXiv:`2603.10946`.
  - *What it proves:* Extends Zeitlin-type matrix discretization to axisymmetric 3D ideal MHD on $S^3$.
  - *Relation to the note:* **Distinct (cited).** Recent domain extension; contains no complexity lower bound.

### Spectral, pseudospectral, and FFT-based fluid solvers

- **Orszag, S. A.** (1971). On the elimination of aliasing in finite-difference schemes by filtering high-wavenumber components. *Journal of the Atmospheric Sciences*, 28(6), 1074. DOI: `10.1175/1520-0469(1971)028<1074:OTEOAI>2.0.CO;2`.
  - *What it proves:* Introduces the $3/2$-padding dealiasing rule for pseudospectral evaluation of quadratic nonlinearities on periodic domains, yielding exact evaluation of a truncated 2D Fourier Galerkin Euler field in $O(N^2 \log N)$ arithmetic via 2D FFTs.
  - *Relation to the note:* **Overlaps with Proposition 7's upper bound (not cited).** The $(3\kappa+1) \times (3\kappa+1)$ dealiased grid upper bound and $O(N^2 \log N)$ arithmetic cost in Proposition 7 are standard Orszag dealiasing; Proposition 7 adds the matching linear-in-modes polar-tensor-rank lower bound $4\kappa^2 - 2$ to formalize the $N^{\omega - 2 + o(1)}$ separation against Zeitlin.

- **Dullin, H. R., Marangell, R., & Worthington, J.** (2016). Instability of equilibria for the two-dimensional Euler equations on the torus. *SIAM Journal on Applied Mathematics*, 76(4), 1446–1470. DOI: `10.1137/15M1043054`.
  - *What it proves:* Compares spectral stability of equilibria under Zeitlin's sine-bracket truncation versus standard Fourier Galerkin truncation on $\mathbb{T}^2$.
  - *Relation to the note:* **Distinct (cited).** Compares dynamical and spectral properties rather than algebraic evaluation complexity.

- **Driscoll, J. R., & Healy, D. M., Jr.** (1994). Computing Fourier transforms and convolutions on the 2-sphere. *Advances in Applied Mathematics*, 15(2), 202–250. DOI: `10.1006/aama.1994.1008`; **Schaeffer, N.** (2013). Efficient spherical harmonic transforms aimed at pseudospectral numerical simulations. *Geochemistry, Geophysics, Geosystems*, 14(3), 751–758. DOI: `10.1002/ggge.20071`; and **Slevinsky, R. M.** (2019). Fast and backward stable transforms between spherical harmonic expansions and bivariate Fourier series. *Applied and Computational Harmonic Analysis*, 47(3), 585–606. DOI: `10.1016/j.acha.2017.11.001`.
  - *What they prove:* Establish asymptotically fast spherical harmonic transforms in $O(N^2 \log^2 N)$ arithmetic (Driscoll–Healy; backward-stable in Slevinsky), while practical high-performance pseudospectral codes such as SHTns (Schaeffer) use $O(N^3)$ Legendre transforms at moderate resolutions before asymptotic crossover.
  - *Relation to the note:* **Distinct, and relevant to the sphere comparison.** A referee comparing Zeitlin with pseudospectral methods on $S^2$ will note that `note.tex` Proposition 7 only states the Fourier Galerkin comparison on $\mathbb{T}^2$, while Driscoll–Healy and Slevinsky show that standard spherical-harmonic Galerkin evaluation also has asymptotic arithmetic exponent $2$ (polylogarithmic in $N^2$), preserving the asymptotic exponent gap on $S^2$ as well.

---

## 3. Hardness-of-simulation and computational universality results for fluid models

- **Moore, C.** (1990). Unpredictability and undecidability in dynamical systems. *Physical Review Letters*, 64(20), 2354–2357. DOI: `10.1103/PhysRevLett.64.2354`; and **Moore, C.** (1991). Generalized shifts: unpredictability and undecidability in dynamical systems. *Nonlinearity*, 4(2), 199–230. DOI: `10.1088/0951-7715/4/2/002`.
  - *What they prove:* Construct low-dimensional smooth dynamical systems simulating universal Turing machines (establishing undecidable orbits) and explicitly ask whether hydrodynamics can perform universal computation.
  - *Relation to the note:* **Distinct.** Concerns infinite-time Turing undecidability of trajectories in dynamical systems, not finite-size algebraic complexity of evaluating one step of a discretized fluid vector field.

- **Tao, T.** (2016). Finite time blowup for an averaged three-dimensional Navier–Stokes equation. *Journal of the American Mathematical Society*, 29(3), 601–674. DOI: `10.1090/jams/838`, arXiv:`1402.0290`.
  - *What it proves:* Constructs finite-time blowup for a modified 3D Navier–Stokes equation whose averaged bilinear nonlinearity still obeys the energy cancellation identity $\langle \tilde B(u,u), u \rangle = 0$, by embedding a quadratic logic-gate / energy-transfer circuit into a dyadic shell ODE.
  - *Relation to the note:* **Distinct.** Uses an engineered, averaged continuum nonlinearity to construct blowup and motivate fluid-computing heuristics, whereas `note.tex` proves an algebraic complexity lower bound for evaluating the unmodified finite-dimensional Euler–Zeitlin field.

- **Tao, T.** (2018). On the universality of the incompressible Euler equation on compact manifolds. *Discrete and Continuous Dynamical Systems*, 38(3), 1553–1565. DOI: `10.3934/dcds.2018064`, arXiv:`1707.07807`; and **Tao, T.** (2020). On the universality of the incompressible Euler equation on compact manifolds, II. Non-rigidity of Euler flows. *Pure and Applied Functional Analysis*, 5(6), 1425–1443 (verified on Yokohama Publishers; arXiv:`1902.06313`, DataCite DOI: `10.48550/arXiv.1902.06313`).
  - *What they prove:* Part I proves that any finite-dimensional quadratic ODE $\dot y = B(y,y)$ with $\langle B(y,y), y \rangle = 0$ can be linearly embedded into the incompressible Euler equations on *some* compact Riemannian manifold $(M, g)$ (typically high-dimensional with a specially chosen metric). Part II proves non-rigidity of Euler flows on warped products with tori.
  - *Relation to the note:* **Distinct.** Although Part I embeds arbitrary energy-conserving quadratic vector fields into Euler flows, it requires choosing a custom high-dimensional manifold and Riemannian metric for each target ODE and yields no quantitative scaling or complexity bound on a fixed physical domain; by contrast, `note.tex` fixes the standard 2D sphere and torus Laplacians and embeds $\langle \lfloor N/2 \rfloor \rangle$ linearly inside the $N$-mode Zeitlin field.

- **Cardona, R., Miranda, E., Peralta-Salas, D., & Presas, F.** (2021). Constructing Turing complete Euler flows in dimension 3. *Proceedings of the National Academy of Sciences*, 118(19), e2026818118. DOI: `10.1073/pnas.2026818118`, arXiv:`2012.12828`; and **Cardona, R., Miranda, E., Peralta-Salas, D., & Presas, F.** (2023). Universality of Euler flows and flexibility of Reeb embeddings. *Advances in Mathematics*, 428, 109142. DOI: `10.1016/j.aim.2023.109142`, arXiv:`1911.01963`.
  - *What they prove:* Construct smooth stationary (Beltrami) solutions of the 3D incompressible Euler equations on $S^3$ (with tailored Riemannian metrics) and general manifolds via contact/Reeb geometry that simulate a universal Turing machine, establishing undecidability of fluid particle trajectories.
  - *Relation to the note:* **Distinct.** Proves computability-theoretic undecidability of long-time Lagrangian trajectories of tailored steady 3D continuum solutions, rather than algebraic complexity of evaluating a single time-derivative or time-step map in a 2D discrete model.

- **Cardona, R., Miranda, E., & Peralta-Salas, D.** (2022). Turing universality of the incompressible Euler equations and a conjecture of Moore. *International Mathematics Research Notices*, 2022(22), 18092–18109. DOI: `10.1093/imrn/rnab233`, arXiv:`2104.04356`.
  - *What it proves:* Constructs a compact Riemannian manifold of high dimension ($SO(N) \times \mathbb{T}^N$ with a tailored metric) on which the *time-dependent* incompressible Euler equations are Turing complete—deciding whether a global solution enters an open set in velocity space is undecidable—disproving Moore's 1998 conjecture on analytic maps on compact manifolds.
  - *Relation to the note:* **Distinct.** Operates at the level of infinite-time reachability undecidability for continuum PDE solutions on bespoke high-dimensional manifolds, completely separate from single-step bilinear/algebraic complexity on fixed 2D discretizations.

- **Cardona, R., Miranda, E., & Peralta-Salas, D.** (2023). Computability and Beltrami fields in Euclidean space. *Journal de Mathématiques Pures et Appliquées*, 169, 50–81. DOI: `10.1016/j.matpur.2022.11.007`, arXiv:`2111.03559`; and **Cardona, R., Miranda, E., & Peralta-Salas, D.** (2025). Towards a fluid computer. *Foundations of Computational Mathematics*, 25(6), 1921–1937. DOI: `10.1007/s10208-025-09699-6`, arXiv:`2405.20999`.
  - *What they prove:* Construct Turing-complete stationary Beltrami flows in flat Euclidean $\mathbb{R}^3$ (with infinite energy) and prove that arbitrary tape-bounded Turing machines can be robustly simulated by steady Beltrami flows on the flat torus $\mathbb{T}^3$, quantifying the energetic cost of space-bounded simulation.
  - *Relation to the note:* **Distinct.** Even on the flat metric $\mathbb{T}^3$, the result concerns space-bounded Turing simulation along streamlines of steady 3D Beltrami fields rather than exact algebraic complexity of evaluating a finite-mode quadratic vector field.

- **Dyhr, S., González-Prieto, Á., Miranda, E., & Peralta-Salas, D.** (2026). Turing complete Navier–Stokes steady states via cosymplectic geometry. *PNAS Nexus*, 5(5), pgag131. DOI: `10.1093/pnasnexus/pgag131`, arXiv:`2507.07696`.
  - *What it proves:* Constructs Turing-complete stationary solutions of the viscous 3D Navier–Stokes equations on compact Riemannian 3-manifolds admitting nonvanishing harmonic 1-forms via cosymplectic geometry.
  - *Relation to the note:* **Distinct.** Extends continuum steady-state trajectory undecidability to viscous 3D flows; unrelated to the algebraic rank or matrix-multiplication exponent of Zeitlin's 2D matrix discretization.

---

## Verdict

What appears new in `note/note.tex` is the specific reduction in Theorem A and Proposition 4 showing that a single exact evaluation of the *coupled* Euler–Zeitlin quadratic field $Q_N(W) = [\Delta_N^{-1} W, W]$—where the two arguments of an alternating commutator are linearly tied by the discrete Laplacian, ruling out both the independent-argument Lie-bracket reductions and the standard block-squaring trick—still linearly encodes arbitrary $\lfloor N/2 \rfloor \times \lfloor N/2 \rfloor$ matrix multiplication for all three canonical Laplacians (the Hoppe–Yau sphere operator, the double-commutator torus operator, and Zeitlin's centred Fourier symbol), together with the five concrete half-side lift constructions (including the arithmetic mod-2/Borchardt arguments for the nonlocal centred kernel, the twisted Weyl basis for $4 \mid N$, and the perturbed spin-Hermite basis for the even sphere) and the symbolic-in-$h$ border-rank extension to explicit polynomial one-step maps and fixed-$k$-unrolled Modin–Viviani isospectral midpoint steps (Proposition 5 and Remark 6). That links Cifani, Viviani, and Modin's $O(N^2)$ open problem directly to $\omega = 2$ for exact field evaluation and for those specific one-step circuit classes, while contrasting sharply with the linear-in-modes polar rank of 2D Fourier Galerkin truncation (Proposition 7). By contrast, several surrounding ingredients are already known: the circuit-to-tensor-rank extraction and border-rank-to-$\omega$ pipeline are textbook Strassen (1973), Bini (1980), and Bürgisser–Clausen–Shokrollahi (1997); the $O(N^2)$ tridiagonal Laplacian solves and $O(N^3)$ commutator upper bounds are due to Modin–Viviani (2020) and Cifani–Viviani–Modin (2023); the $O(N^2 \log N)$ dealiased Fourier upper bound is Orszag (1971); the exponent-$\omega$ claims in Section 5 for independent classical Lie brackets ($\mathfrak{so}_N, \mathfrak{su}_N, \mathfrak{sp}_{2N}$), Nahm equations, and unconstrained BFSS double commutators—as well as the real-versus-complex asymptotic equivalence of Remark 3—are already covered by Lim and Ye (2020); Propositions 12 and 13 are explicitly disclaimed by the note itself as not claimed new; and any revision should cite Pagliantini (`arXiv:2412.08182`) to clarify that $O(N^2)$ Lie–Poisson Zeitlin integration is already achieved under low-rank state approximation ($r \ll N$), so the $\omega$-exponent barrier proved in the note applies specifically to exact full-rank evaluation. The single closest prior result is **Lim and Ye (2020), *Ubiquity of the exponent of matrix multiplication* (ISSAC '20, DOI `10.1145/3373207.3403979`)**, which establishes exponent $\omega$ for all classical semisimple Lie brackets ($\mathfrak{gl}_n, \mathfrak{sl}_n, \mathfrak{so}_n, \mathfrak{sp}_{2n}$) and for evaluating arbitrary fixed noncommuting matrix polynomials and rational functions, falling short of Theorem A specifically because $Q_N(W) = [\Delta_N^{-1}W, W]$ ties the commutator's two arguments through a size-dependent discrete differential superoperator rather than independent inputs or a fixed matrix polynomial.
