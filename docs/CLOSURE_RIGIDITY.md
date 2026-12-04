# Closure Rigidity on the Sphere

**Headline.** Within this structure-preserving closure class on the round sphere, there is only one method, and it is Zeitlin's; its cost is forced.

## 1. The Objection

Zeitlin's matrix truncation of two-dimensional ideal Euler flow on $S^2$ and $\mathbb{T}^2$ embeds square matrix multiplication and pays exponent $\omega$ per step (`Whole.ZeitlinHardness`). The objection is that the $N^\omega$ cost belongs to Zeitlin's method, not to the flow: perhaps another finite-dimensional Lie–Poisson closure approximates $(C^\infty(S^2)_0, \{\cdot, \cdot\})$ more cheaply.

On the round sphere, any closure in the natural equivariant, enstrophy-preserving, word-consistent class has a unique growing simple factor, which is forced to be $\mathfrak{su}(s)$ in Hoppe–Zeitlin's irreducible $SU(2)$-representation. Ruling out central padding makes that factor the entire algebra, forcing cost exponent $\ge \omega / 2$ in $D = \dim \mathfrak{g}$, which Zeitlin attains.

## 2. The Class

Let $C^\infty(S^2)_0$ be the Poisson algebra of smooth real mean-zero functions on the round sphere with the area-form bracket $\{\cdot, \cdot\}$ and $L^2$ norm. Consider finite-dimensional real Lie algebras $\mathfrak{g}_N$ with linear maps $p_N : C^\infty(S^2)_0 \to \mathfrak{g}_N$ satisfying:

- **Surjective:** $p_N$ is onto (*no redundant copies*).
- **Equivariant:** $SO(3)$ acts continuously on $\mathfrak{g}_N$ by Lie automorphisms and $p_N$ is equivariant (*keeps the sphere's symmetry*).
- **Positive $\operatorname{ad}$-invariant inner product:** $\|p_N f\| \to \|f\|_{L^2}$ for every $f$ (*preserves a positive enstrophy form*).
- **Word consistency:** $\|p_N(w(f_1, \dots, f_k)) - w(p_N f_1, \dots, p_N f_k)\| \to 0$ for every fixed Lie word $w$ (*the bracket is right at every order, not just once*).
- **Zero centre:** $Z(\mathfrak{g}_N) = 0$, e.g. discrete angular momenta generate rotations by brackets (*no idle padding*).

## 3. Theorem

**Structure (text lemma, §4).** Under the first four hypotheses, $\mathfrak{g}_N \cong \mathfrak{su}(s_N) \oplus Z_N$ for all large $N$, with $s_N \to \infty$, $Z_N$ abelian, and $\mathfrak{su}(s_N)$ in Hoppe–Zeitlin's irreducible $SU(2)$-representation. With zero centre, $\mathfrak{g}_N \cong \mathfrak{su}(s_N)$ and $D_N = s_N^2 - 1$.

**Cost (machine-checked in [`Unification/ClosureRigidity.lean`](../lean/mathlib/Unification/ClosureRigidity.lean)).**

- `su_bracket_side` / `sl_bracket_side`: the bracket of $\mathfrak{su}(s)$ restricts real $\lfloor s / 3 \rfloor \times \lfloor s / 3 \rfloor$ matrix multiplication (wrapping `BracketClassification.specialUnitary_restricts_real_matmul`).
- `side_of_derivedDim`: if $(\mathfrak{g}, [\cdot, \cdot])$ contains an ideal / direct summand isomorphic to $\mathfrak{su}(s)$ with derived dimension $a = s^2 - 1$, then $s \ge \sqrt{a}$, the bracket restricts matrix multiplication of side $\lfloor s / 3 \rfloor \ge \lfloor \sqrt{a} / 3 \rfloor$, and its trilinear border rank is at least $\underline{R}(M_{\lfloor \sqrt{a} / 3 \rfloor})$ (via `InfiniteWhole.borderRank_mono_of_restriction`; likewise separated rank $\ge R(M_{\lfloor \sqrt{a} / 3 \rfloor})$).
- `closure_cost_exponent` / `closure_borderRank_exponent`: for any family with `HasSuSummand` at $s_N \to \infty$ and zero centre ($D_N = s_N^2 - 1$), both the separated-rank and border-rank cost exponents in $D_N$ are $\ge \omega / 2$ up to $o(1)$.
- `zeitlin_su_attains_bound`: $\mathfrak{su}(N)$ has $D = N^2 - 1$ and bracket cost sandwiched between $\lfloor N / 3 \rfloor$ and $4 \times$ size-$N$ matrix multiplication, attaining exponent $\omega$ in $N$ and $\omega / 2$ in $D$ (for the tied Euler–Zeitlin field $W \mapsto [\Delta^{-1} W, W]$, see `Whole.odd_sphere_hardness`, `Whole.even_sphere_hardness`, `Whole.zeitlin_exponent`).

## 4. Rigidity Proof (Part 3)

A positive $\operatorname{ad}$-invariant inner product makes $\mathfrak{g}_N$ of compact type: $\mathfrak{g}_N = Z_N \oplus \bigoplus_i \mathfrak{s}_{N,i}$ with centre $Z_N$ and compact simple ideals $\mathfrak{s}_{N,i}$. As an $SO(3)$-module, $C^\infty(S^2)_0 = \bigoplus_{\ell \ge 1} V_\ell$, each integer spin $\ell \ge 1$ once and spin $0$ absent.

**(a) No rotation-trivial simple ideal.** Since $p_N$ is an equivariant surjection from $\bigoplus_{\ell \ge 1} V_\ell$, $\mathfrak{g}_N$ has no nonzero spin-$0$ vector; a pointwise-fixed ideal vanishes.

**(b) At most one simple ideal.** Connected $SO(3)$ preserves each simple ideal $\mathfrak{s}_{N,i}$ and acts by inner automorphisms, whose derivative embeds $\mathfrak{so}(3)$ inside $\mathfrak{s}_{N,i}$ as a spin-$1$ copy. By (a) the action is nontrivial on every simple ideal, while spin-$1$ multiplicity in $\mathfrak{g}_N$ is $\le 1$ (degree-$1$ harmonics only). Hence there is at most one simple ideal $\mathfrak{s}_N$.

**(c) Every fixed degree $\ell \ge 1$ eventually survives.** Given $0 \ne f \in V_\ell$, pick a rotation Hamiltonian $h \in V_1$ with $\{h, f\} \ne 0$. If $p_N(V_\ell) \subseteq Z_N$ along a subsequence, then $[p_N h, p_N f] = 0$, contradicting word consistency and $\|p_N\{h, f\}\| \to \|\{h, f\}\|_{L^2} > 0$. Thus every $V_\ell$ eventually lives in $\mathfrak{s}_N$, so $\dim \mathfrak{s}_N \to \infty$, excluding exceptional types for large $N$.

**(d) Classical type.** For large $N$, $\mathfrak{s}_N$ is classical with defining $SU(2)$-module $V$:
- Two nontrivial irreducible summands of $V$ give spin-$1$ multiplicity $\ge 2$: excluded.
- $\mathfrak{so}(V_j)$ ($j \in \mathbb{Z}_{>0}$): adjoint $\Lambda^2 V_j$ has only odd spins, missing $V_2$.
- $\mathfrak{so}(V_j \oplus V_0)$: adjoint $\Lambda^2 V_j \oplus V_j$ has at most one even spin, whereas both $V_2$ and $V_4$ occur; extra trivial summands produce spin $0$, violating (a).
- $\mathfrak{sp}(V_j)$ ($j \in \mathbb{Z}_{\ge 0} + \tfrac{1}{2}$): adjoint $S^2 V_j$ has only odd spins, missing $V_2$.
- $\mathfrak{su}(V)$: reducible $V$ has a nonzero spin-$0$ centraliser, violating (a); irreducible $V = V_j$ ($s = 2j + 1$) gives adjoint $V_1 \oplus \dots \oplus V_{s - 1}$, each spin once — Hoppe's harmonics up to degree $s - 1$.

Thus $\mathfrak{g}_N \cong \mathfrak{su}(s_N) \oplus Z_N$ (Zeitlin's algebra plus a centre). With $Z_N = 0$, $D_N = s_N^2 - 1$ and the cost exponent in $D_N$ is $\ge \omega / 2$, attained by Zeitlin.

## 5. Delimiting Counterexamples

- **First-jet banks (drops word consistency; `firstJetBank`, Lean).** Sampling $(e_1 f, e_2 f, f)$ at $M$ mesh nodes in oriented unit-area frames with norm $\max_x \max(\varepsilon_M |a|, \varepsilon_M |b|, |c|)$, $\varepsilon_M \downarrow 0$, is surjective by disjoint bumps and achieves single-bracket convergence using either the Heisenberg bracket $(a, b, c), (a', b', c') \mapsto (0, 0, a b' - b a')$ ($\le 2$ products/node, $\le 2M$ total) or the cross product $\mathfrak{so}(3)$ ($\le 6$ products/node, $\le 6M$ total; reusing `BracketClassification.casimirs_do_not_force_cost`). Both have cost $O(M)$ linear in $D = 3M$; double brackets vanish in the Heisenberg bank.
- **Central padding (drops zero centre; `padded`, Lean).** $\mathfrak{g} = \mathfrak{su}(n) \oplus Z$ with abelian $Z$ (e.g. harmonics of degrees $n$ through $\lceil e^n \rceil$ alongside spherical Toeplitz $Q_n$) satisfies the first four hypotheses and achieves any $D \ge n^2 - 1$, while keeping exact rank and border rank identical to $\mathfrak{su}(n)$'s, defeating any bound in $D$.
- **Diagonal $\bigoplus_j \mathfrak{su}(k_j)$ (Fable's diagonal, drops surjectivity; text).** Mapping $f \mapsto (Q_{k_1} f, Q_{k_2} f, \dots)$ with weighted Hilbert–Schmidt norm keeps equivariance, $L^2$ convergence, word consistency, and zero centre while inflating $D$ with redundant copies; surjectivity rules it out.
- **Non-Lie truncations (`galerkin_escapes_closure_floor`, Lean).** Dealiased 2D Fourier–Galerkin drops Jacobi closure and costs $O(\text{cut})$ (`BracketClassification.euler2D_no_excess`).

## 6. Torus and 3D Status

- **Torus ($\mathbb{T}^2$).** Continuous translation equivariance plus surjectivity rules out compact nonabelian approximants: a torus acting on a compact simple ideal fixes a Cartan subalgebra pointwise, while mean-zero torus functions have no translation-fixed vectors. Zeitlin's torus model keeps only discrete $\mathbb{Z}_N^2$ symmetry, leaving the discrete-symmetry torus case open.
- **Axisymmetric 3D (Modin–Preston).** In Modin and Preston (2025, eq. (25)), zero swirl $B = 0$ is invariant and restricts to spherical Euler–Zeitlin, transferring the $\omega$-exponent floor to that model.
- **General 3D.** No structure-preserving finite closure of $\operatorname{SVect}(M^3)$ is known. On $S^3$, within the compact-type, surjective, $SO(4)$-equivariant, word-consistent class, none exists: see `docs/S3_NOGO_PROOF.md` (full text proof) and `Unification.S3Closure.s3_no_compact_closure` (Lean, given one named input: the Killing–Cartan list). Not refereed. It does not cover non-compact closures, such as Modin–Preston's axisymmetric $\mathfrak{su}(N)\ltimes\mathfrak{u}(N)_{ab}$.

## References

- M. Bordemann, E. Meinrenken, and M. Schlichenmaier, *Commun. Math. Phys.* **165** (1994), 281–296, arXiv:hep-th/9309134.
- V. L. Ginzburg and R. Montgomery, *Banach Center Publ.* **51** (2000), 69–77, arXiv:dg-ga/9703010.
- J. Hoppe, Ph.D. thesis, MIT, 1982.
- L. Ioos, D. Kazhdan, and L. Polterovich, *J. Symplectic Geom.* **20** (2022), 1075–1128, arXiv:2005.11693.
- K. Modin and S. C. Preston, *Nonlinearity* **38** (2025), 025008.
- M. Schlichenmaier, *Conférence Moshé Flato 1999*, Vol. II (2000), 289–306, arXiv:math/9910137.
- V. Zeitlin, *Physica D* **49** (1991), 353–362, doi:10.1016/0167-2789(91)90152-Y.
