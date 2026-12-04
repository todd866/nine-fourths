# The S³ Ternary Closure No-Go: Metric 3-Lie Algebras and the Nambu Bracket

Status: text proof attempt, not refereed, no Lean.

**Words.** "2D" and "3D" name the **record domain** — the domain in which a field or flow is
resolved and registered — never the whole system. Here the record domain is the round unit
3-sphere $S^3$ (dimension 3 belongs to the record, never to the whole); the field on $S^3$ is the
record of a high-dimensional whole, not the whole itself. The question settled below is whether
that 3D record admits a faithful finite-dimensional metric 3-Lie model, closing the Euclidean
positive-definite ad-invariant case of the ternary conjecture in `MATRIX_S3.md` §4.

**Scope and inputs.** One external classification theorem enters as a named input (§1.4): the
theorem of Papadopoulos (arXiv:0804.2662) and Gauntlett–Gutowski (arXiv:0804.3078) that every
simple finite-dimensional real Filippov 3-Lie algebra admitting a positive-definite ad-invariant
inner product is isomorphic to the 4-dimensional Euclidean 3-algebra $A_4$. Every other step —
including the Filippov identity and $L^2$ ad-invariance of the continuum Nambu bracket on $S^3$,
the orthogonal center–derived splitting, the uniqueness and $SO(4)$-invariance of the $A_4$ ideals,
the multiplicity bound $m_N \le 1$, and the explicit Nambu triples — is proved in full below. We
make no priority claims; §6 places the theorem against the $A_4$ classification and
Dito–Flato–Sternheimer–Takhtajan (hep-th/9602016) as bridges.

---

## 0. Setting, class, and main theorem

### 0.1 Choice of continuum setting: $(C^\infty(S^3), \{\cdot,\cdot,\cdot\})$ versus $\mathrm{SVect}(S^3)$

Let $S^3 = \{x \in \mathbb{R}^4 : |x|^2 = 1\}$ be the round unit 3-sphere with outward-oriented
Riemannian volume form $dV = j^*\iota_R(dx_1 \wedge dx_2 \wedge dx_3 \wedge dx_4)$, where
$j : S^3 \hookrightarrow \mathbb{R}^4$ is the inclusion and $R = \sum_{a=1}^4 x_a \partial_{x_a}$
is the outward unit normal ($\operatorname{Vol}(S^3) = 2\pi^2$), and with real $L^2$ inner product
$\langle f, g \rangle_{L^2} = \int_{S^3} f g \, dV$. For $f, g, h \in C^\infty(S^3)$, the
**Nambu 3-bracket** $\{f, g, h\} \in C^\infty(S^3)$ is defined by
$$df \wedge dg \wedge dh = \{f, g, h\} \, dV.$$

Between smooth functions $C^\infty(S^3)$ (or mean-zero smooth functions
$C^\infty_0(S^3) := \{f \in C^\infty(S^3) : \int_{S^3} f \, dV = 0\}$) with the Nambu 3-bracket and
divergence-free vector fields $\mathrm{SVect}(S^3)$, **$(C^\infty(S^3), \{\cdot,\cdot,\cdot\})$ (together
with its mean-zero ideal $C^\infty_0(S^3)$) is the mathematically clean and non-vacuous setting**,
for three independent reasons:

1. **Where the Nambu bracket lives on a 3D record domain.** On $S^2$ (a 2D record domain),
   symplectic duality $\iota_{X_f} dA = df$ gives an $SO(3)$-equivariant linear Lie isomorphism
   $C^\infty_0(S^2) \xrightarrow{\sim} \mathrm{SVect}(S^2)$, so Hoppe's matrix regularisation of
   functions and Zeitlin's truncation of divergence-free vector fields share one continuum algebra.
   On $S^3$, interior multiplication $\iota_X dV$ identifies $\mathrm{SVect}(S^3)$ linearly with
   exact 2-forms $d\Omega^1(S^3)$, not with functions; functions map into $\mathrm{SVect}(S^3)$
   **bilinearly** via the Clebsch / Nambu–Hamiltonian pairing $(f, g) \mapsto X_{f,g}$ defined by
   $\iota_{X_{f,g}} dV = df \wedge dg$, whose action on a third function $X_{f,g}(h) = \{f, g, h\}$
   is a ternary bracket on $C^\infty(S^3)$. By contrast, $\mathrm{SVect}(S^3)$ carries no canonical
   Filippov 3-bracket (the cyclic sum $[[X,Y],Z] + [[Y,Z],X] + [[Z,X],Y]$ vanishes identically by
   the Jacobi identity).
2. **The continuum algebra itself belongs to the Euclidean metric 3-Lie prototype.** Unlike
   arbitrary smooth manifolds of dimension $> 3$ (where a triple wedge product is not top-degree),
   on closed 3-dimensional $S^3$ the Nambu bracket satisfies the Filippov Fundamental Identity and
   the $L^2$ inner product is genuinely ad-invariant (Proposition 0.1 below). Asking whether
   finite-dimensional Euclidean metric 3-Lie algebras can approximate
   $(C^\infty(S^3), \{\cdot,\cdot,\cdot\}, \langle \cdot,\cdot\rangle_{L^2})$ therefore matches the
   continuum structure axiom for axiom.
3. **Non-vacuity at finite cutoff ($k = 1$).** In $C^\infty_0(S^3) \subset C^\infty(S^3)$, the
   degree-1 spherical harmonic space $\mathcal{H}_1 = \operatorname{span}_{\mathbb{R}}\{x_1, x_2, x_3, x_4\}$
   is an **exact** 4-dimensional Euclidean 3-Lie subalgebra isomorphic to $A_4$ (§2, Lemma 2.1):
   truncating at $k = 1$ gives the standard Bagger–Lambert–Gustavsson fuzzy 3-sphere, so a single
   equivariant surjective map onto $A_4$ (or $\mathbb{R} \oplus A_4$) exists and only the
   $L^2$-faithful $N \to \infty$ limit is obstructed. By contrast, on $\mathrm{SVect}(S^3)$ the
   irreducible $SO(4)$-types have dimensions $3, 3, 8, 8, 15, 15, \dots$ (`S3_NOGO_PROOF.md` §1),
   and $4$ is not a sum of integers from $\{3, 8, 15, \dots\}$, so not even a single copy of $A_4$
   admits an $SO(4)$-equivariant surjection from $\mathrm{SVect}(S^3)_{\mathrm{fin}}$ (Remark 0.2).

**Proposition 0.1 (Continuum Euclidean 3-Lie structure on $S^3$).**
1. $(C^\infty(S^3), \{\cdot,\cdot,\cdot\})$ is a totally antisymmetric real Filippov 3-Lie algebra:
   for all $f, g, u, v, w \in C^\infty(S^3)$,
   $$\{f, g, \{u, v, w\}\} = \{\{f, g, u\}, v, w\} + \{u, \{f, g, v\}, w\} + \{u, v, \{f, g, w\}\}.$$
2. The $L^2$ inner product on $C^\infty(S^3)$ is positive-definite and **ad-invariant**:
   $$\langle \{f, g, u\}, v \rangle_{L^2} + \langle u, \{f, g, v\} \rangle_{L^2} = 0 \qquad \forall f, g, u, v \in C^\infty(S^3).$$
3. $SO(4)$ acts on $C^\infty(S^3)$ via $(k \cdot f)(x) := f(k^{-1} x)$ by $L^2$-isometric 3-Lie
   algebra automorphisms.
4. $\{C^\infty(S^3), C^\infty(S^3), C^\infty(S^3)\} \subseteq C^\infty_0(S^3)$ and the constants
   $\mathcal{H}_0 = \mathbb{R}\cdot 1$ are central; in particular $C^\infty_0(S^3)$, the
   $SO(4)$-finite polynomials $C^\infty(S^3)_{\mathrm{fin}}$, and
   $C^\infty_0(S^3)_{\mathrm{fin}} = C^\infty(S^3)_{\mathrm{fin}} \cap C^\infty_0(S^3)$ are all
   $SO(4)$-invariant 3-Lie subalgebras.

*Proof.* For fixed $f, g \in C^\infty(S^3)$, $dV$ is nondegenerate of top degree $3$, so
$\iota_{X_{f,g}} dV = df \wedge dg$ defines a unique smooth vector field $X_{f,g} \in \mathfrak{X}(S^3)$.
1. Since $\dim S^3 = 3$, $\Omega^4(S^3) = 0$. For any $h \in C^\infty(S^3)$, $dh \wedge dV = 0$, so
   $0 = \iota_{X_{f,g}}(dh \wedge dV) = (X_{f,g} h)\, dV - dh \wedge \iota_{X_{f,g}} dV
   = (X_{f,g} h)\, dV - df \wedge dg \wedge dh$, giving $X_{f,g}(h) = \{f, g, h\}$. Furthermore,
   Cartan's magic formula gives
   $\mathcal{L}_{X_{f,g}} dV = d(\iota_{X_{f,g}} dV) + \iota_{X_{f,g}}(d\, dV) = d(df \wedge dg) = 0$,
   so $X_{f,g}$ is divergence-free. Applying $\mathcal{L}_{X_{f,g}}$ to
   $\{u, v, w\} dV = du \wedge dv \wedge dw$ and using $\mathcal{L}_{X_{f,g}} dV = 0$ and
   $\mathcal{L}_{X_{f,g}} d = d \mathcal{L}_{X_{f,g}}$ yields
   $$\{f, g, \{u,v,w\}\}\, dV = d(X_{f,g} u) \wedge dv \wedge dw + du \wedge d(X_{f,g} v) \wedge dw + du \wedge dv \wedge d(X_{f,g} w),$$
   which is the Fundamental Identity multiplied by $dV$. Total antisymmetry of $\{f,g,h\}$ is
   immediate from $df \wedge dg \wedge dh$.
2. By Stokes' theorem on closed $S^3$ and $\mathcal{L}_{X_{f,g}} dV = 0$,
   $$\int_{S^3} \big(\{f,g,u\} v + u \{f,g,v\}\big) dV = \int_{S^3} X_{f,g}(u v)\, dV = \int_{S^3} \mathcal{L}_{X_{f,g}}(u v \, dV) = \int_{S^3} d\big(u v \, \iota_{X_{f,g}} dV\big) = 0.$$
3. Every $k \in SO(4)$ is an orientation-preserving isometry of $S^3$, so $(k^{-1})^* dV = dV$ and
   $\|k \cdot f\|_{L^2} = \|f\|_{L^2}$. Pulling $\{f,g,h\} dV = df \wedge dg \wedge dh$ back along
   $k^{-1}$ gives $(k \cdot \{f,g,h\}) dV = d(k\cdot f) \wedge d(k\cdot g) \wedge d(k\cdot h)
   = \{k\cdot f, k\cdot g, k\cdot h\} dV$.
4. For any $f, g, h \in C^\infty(S^3)$, $\int_{S^3} \{f,g,h\} dV = \int_{S^3} d(f \, dg \wedge dh) = 0$
   by Stokes' theorem, and $d(1) = 0$ makes $\mathbb{R}\cdot 1$ central. Closure of
   $C^\infty(S^3)_{\mathrm{fin}}$ (restrictions of polynomials on $\mathbb{R}^4$ to $S^3$) under
   $\{\cdot,\cdot,\cdot\}$ follows immediately from the polynomial determinant formula in Lemma 2.1
   below. $\blacksquare$

### 0.2 Definition of the closure class and main theorem

Recall that a **real Filippov 3-Lie algebra** is a real vector space $t$ equipped with a trilinear,
totally antisymmetric bracket $[\cdot,\cdot,\cdot] : \Lambda^3 t \to t$ satisfying the Fundamental
Identity
$$[x, y, [u, v, w]] = [[x, y, u], v, w] + [u, [x, y, v], w] + [u, v, [x, y, w]] \qquad \forall x,y,u,v,w \in t.$$
An inner product $\langle \cdot, \cdot \rangle$ on $t$ is **ad-invariant** if every inner
derivation $D_{x,y} := [x, y, \cdot]$ is skew-symmetric:
$$\langle [x, y, z], w \rangle + \langle z, [x, y, w] \rangle = 0 \qquad \forall x, y, z, w \in t.$$

Let $X$ be either $C^\infty(S^3)$ or $C^\infty_0(S^3)$, and let $X_{\mathrm{fin}} \subset X$ be its
subspace of $SO(4)$-finite functions (finite sums of elements lying in finite-dimensional
$SO(4)$-invariant subspaces).

**Definition 0.2.** A **Euclidean ternary closure family** on $X$ is a sequence of
finite-dimensional real Filippov 3-Lie algebras $(t_N, [\cdot,\cdot,\cdot]_N)$, each equipped with
a positive-definite ad-invariant inner product $\langle \cdot, \cdot \rangle_N$ with norm
$\|v\|_N := \langle v, v \rangle_N^{1/2}$, together with linear maps $p_N : X_{\mathrm{fin}} \to t_N$
(or $p_N : X \to t_N$), such that:

1. **$SO(4)$-equivariant:** $SO(4)$ acts on each $t_N$ by 3-Lie algebra automorphisms
   ($\rho_N(k)[x,y,z]_N = [\rho_N(k)x, \rho_N(k)y, \rho_N(k)z]_N$) and
   $p_N(k \cdot f) = \rho_N(k) p_N(f)$ for all $k \in SO(4)$ and $f \in X_{\mathrm{fin}}$.
2. **Surjective:** $p_N(X_{\mathrm{fin}}) = t_N$. *(Whenever $p_N : X \to t_N$ is surjective and
   continuous for the $C^\infty$ topology, $p_N(X_{\mathrm{fin}})$ is dense in the
   finite-dimensional space $t_N$, hence equals $t_N$ automatically.)*
3. **Asymptotically bracket-consistent:** For every fixed triple $f, g, h \in X_{\mathrm{fin}}$,
   $$\| p_N(\{f, g, h\}) - [p_N f, p_N g, p_N h]_N \|_N \longrightarrow 0 \qquad (N \to \infty).$$
4. **$L^2$-faithful:** For every fixed $f \in X_{\mathrm{fin}}$,
   $$\| p_N f \|_N \longrightarrow \| f \|_{L^2} \qquad (N \to \infty).$$

**Theorem (S³ Euclidean ternary closure no-go).** *Neither $X = C^\infty(S^3)$ nor
$X = C^\infty_0(S^3)$ admits a Euclidean ternary closure family.*

Notes on the hypotheses:
- **No $SO(4)$-invariance of $\langle \cdot, \cdot \rangle_N$ is assumed**, and **no continuity of
  $\rho_N$ is assumed**: smoothness of $\rho_N$ follows from hypotheses 1–2 (Proposition 1.1), and
  the center–derived splitting uses ad-invariance of $\langle \cdot, \cdot \rangle_N$ alone
  (Lemma 1.2), never metric-preservation by $\rho_N$ on the center.
- **$N$-dependent scalings, within limits.** Rescaling a 3-Lie bracket by a nonzero constant $c_N$
  (analogous to Hoppe–Zeitlin's $N^{3/2}$ commutator scaling on $S^2$), or the metric on each
  simple summand, preserves positive-definite ad-invariance. A family stays inside Definition 0.2
  only if its scales still satisfy Hypotheses 3 and 4, which pin both. The proof covers every such
  family. (Corrected after hostile review, `REVIEW_TERNARY_S3.md`.)
- **Minimal analytical hypotheses used.** Only a single fixed triple $(f, g, h)$ in Hypothesis 3
  (no nested 3-Lie words) and only $\liminf_{N \to \infty} \|p_N u\|_N > 0$ on its output
  $u = \{f, g, h\} \ne 0$ in Hypothesis 4 are used.
- **$\mathrm{Spin}(4)$ equivariance.** Every $SO(4)$-type occurring in $C^\infty(S^3)_{\mathrm{fin}}$
  factors through $SO(4) = \mathrm{Spin}(4)/\{\pm(1,1)\}$ (§1.1), so by surjectivity any
  $\mathrm{Spin}(4)$-equivariant family factors through $SO(4)$ as well.

**Remark 0.2 (What happens if $\mathrm{SVect}(S^3)$ is used as domain).** If one replaces
$X_{\mathrm{fin}}$ by $\mathrm{SVect}(S^3)_{\mathrm{fin}}$ equipped with *any* ternary operation
whatsoever that is nonvanishing on at least one triple (even without requiring the continuum
operation to satisfy the Filippov identity), the impossibility is immediate: by
`S3_NOGO_PROOF.md` §1, $\mathrm{SVect}(S^3)_{\mathrm{fin}} = \bigoplus_{|a-b|=1} U_{a,b}$ has real
irreducible $SO(4)$-types of dimensions $(2a+1)(2b+1) \in \{3, 3, 8, 8, 15, 15, \dots\}$, each with
multiplicity $1$. By Lemma 4.2 below, any copy of $A_4$ in $t_N$ is a 4-dimensional
$SO(4)$-submodule of $t_N$, hence a direct sum of irreducible constituents of dimensions from
$\{3, 8, 15, \dots\}$; since $4$ cannot be partitioned into parts $\in \{3, 8, 15, \dots\}$,
$t_N$ contains zero copies of $A_4$ and is purely abelian ($[\cdot,\cdot,\cdot]_N \equiv 0$) for
every $N$, contradicting consistency and $L^2$-faithfulness on a single nonzero triple. Working on
$C^\infty(S^3)$ and $C^\infty_0(S^3)$ avoids this degeneracy because $\dim_{\mathbb{R}} \mathcal{H}_1 = 4$.

### 0.3 Non-vacuity and the abelian-tail test sequence

Set
$$t_N^{\mathrm{ab\text{-}tail}} := \mathcal{H}_1 \oplus \left(\mathcal{H}_0 \oplus \bigoplus_{k=2}^N \mathcal{H}_k\right)_{\mathrm{ab}},$$
equipped with the exact Nambu 3-bracket on $\mathcal{H}_1 \cong A_4$ (Lemma 2.1), zero 3-bracket
whenever any argument lies in $\mathcal{H}_0 \oplus \bigoplus_{k=2}^N \mathcal{H}_k$, the
$L^2(S^3)$ inner product, and the $L^2$-orthogonal projection $p_N$ onto $\bigoplus_{k=0}^N \mathcal{H}_k$.
Then $(t_N^{\mathrm{ab\text{-}tail}}, p_N)$ is a sequence of Euclidean metric 3-Lie algebras of
dimension $\sum_{k=0}^N (k+1)^2 \to \infty$ satisfying positive-definite ad-invariance (and
$SO(4)$-invariance), Hypothesis 1 ($SO(4)$-equivariance by automorphisms), Hypothesis 2
(surjectivity), Hypothesis 4 ($L^2$-faithfulness, by Peter–Weyl completeness), and exact bracket
consistency on $\mathcal{H}_0 \oplus \mathcal{H}_1$. It fails **only** Hypothesis 3 on modes of
degree $k \ge 2$. This sequence exhibits the exact abelian-summand loophole noted in
`MATRIX_S3.md` §4, and shows that Hypotheses 1, 2, and 4 are jointly non-vacuous and cannot rule
out unbounded growth without Step 1–2 below.

---

## 1. Preliminaries: $SO(4)$-content and Euclidean 3-Lie structure

### 1.1 Spherical harmonic content of $C^\infty(S^3)$ and multiplicity one

Let $V_j$ ($j \in \frac{1}{2}\mathbb{N}$) denote the irreducible complex $SU(2)$-module of
dimension $2j + 1$, and $V_{a,b} := V_a \boxtimes V_b$ the irreducible complex module of
$\mathrm{Spin}(4) = SU(2)_L \times SU(2)_R$, which factors through
$SO(4) = \mathrm{Spin}(4)/\{\pm(1,1)\}$ iff $a + b \in \mathbb{Z}$. Let $\mathcal{H}_k$ ($k \in \mathbb{N}$)
denote the real vector space of restrictions to $S^3$ of homogeneous harmonic polynomials
$P \in \mathbb{R}[x_1, x_2, x_3, x_4]$ of degree $k$ ($\Delta_{\mathbb{R}^4} P = 0$).

**Proposition 1.1 ($SO(4)$-content and automatic smoothness).**
1. $C^\infty(S^3)_{\mathrm{fin}} = \bigoplus_{k=0}^\infty \mathcal{H}_k$ and
   $C^\infty_0(S^3)_{\mathrm{fin}} = \bigoplus_{k=1}^\infty \mathcal{H}_k$, where each $\mathcal{H}_k$
   is a **real-irreducible** $SO(4)$-module with $\mathcal{H}_k \otimes_{\mathbb{R}} \mathbb{C} \cong V_{k/2, k/2}$
   and $\dim_{\mathbb{R}} \mathcal{H}_k = (k + 1)^2$, occurring with **multiplicity one**.
2. For any Euclidean ternary closure family (or any sequence satisfying Hypotheses 1–2), each
   homomorphism $\rho_N : SO(4) \to GL(t_N)$ is automatically smooth, and
   $$t_N = \bigoplus_{k \in S_N} M_{N,k}, \qquad M_{N,k} := p_N(\mathcal{H}_k) \cong \mathcal{H}_k,$$
   for a unique finite subset $S_N \subseteq \mathbb{N}$ (with $S_N \subseteq \mathbb{N}_{\ge 1}$
   when $X = C^\infty_0(S^3)$). In particular, every $\mathcal{H}_k$ occurs **at most once** in
   $t_N$, and every $SO(4)$-submodule $U \subseteq t_N$ has the form
   $U = \bigoplus_{k \in T} M_{N,k}$ for a unique subset $T \subseteq S_N$.

*Proof.*
1. Identifying $S^3$ with $SU(2)$ so that $(g_L, g_R) \cdot x = g_L x g_R^{-1}$, the algebraic
   Peter–Weyl theorem (`S3_NOGO_PROOF.md` §1) gives
   $C^\infty(S^3)_{\mathrm{fin}} \otimes \mathbb{C} \cong \bigoplus_{j \in \frac{1}{2}\mathbb{N}} V_j \boxtimes V_j
   = \bigoplus_{k=0}^\infty V_{k/2, k/2}$, with each $V_{k/2, k/2}$ of complex dimension
   $(k + 1)^2$ and multiplicity $1$. Classical spherical harmonic decomposition on $\mathbb{R}^4$
   gives $\mathbb{R}[x_1,x_2,x_3,x_4]|_{S^3} = \bigoplus_{k=0}^\infty \mathcal{H}_k$ with
   $$\dim_{\mathbb{R}} \mathcal{H}_k = \binom{k+3}{3} - \binom{k+1}{3} = \frac{(k+1)\big((k+3)(k+2) - k(k-1)\big)}{6} = (k+1)^2.$$
   Since $\mathcal{H}_k \otimes \mathbb{C}$ is an $SO(4)$-invariant subspace of
   $C^\infty(S^3)_{\mathrm{fin}} \otimes \mathbb{C}$ on which the Casimir / spherical Laplacian
   takes eigenvalue $-k(k+2)$ and $\dim_{\mathbb{C}}(\mathcal{H}_k \otimes \mathbb{C}) = (k+1)^2$,
   we have $\mathcal{H}_k \otimes \mathbb{C} \cong V_{k/2, k/2}$. Because $V_{k/2, k/2}$ is
   irreducible over $\mathbb{C}$, $\mathcal{H}_k$ is irreducible over $\mathbb{R}$; and for distinct
   $k \ne k'$, $\dim_{\mathbb{R}} \mathcal{H}_k = (k+1)^2 \ne (k'+1)^2 = \dim_{\mathbb{R}} \mathcal{H}_{k'}$,
   so the $\mathcal{H}_k$ are pairwise non-isomorphic real $SO(4)$-modules. Since
   $\mathcal{H}_0 = \mathbb{R}\cdot 1$ and $\mathcal{H}_k \perp_{L^2} \mathcal{H}_0$ for $k \ge 1$,
   imposing the zero-mean condition removes $\mathcal{H}_0$ and nothing else.
2. Since $\dim_{\mathbb{R}} t_N < \infty$ and $p_N(X_{\mathrm{fin}}) = t_N$, there exists $K_N \in \mathbb{N}$
   such that $W_N := \bigoplus_{k \le K_N} \mathcal{H}_k \cap X_{\mathrm{fin}}$ maps onto $t_N$ under
   $p_N$. Choose a linear right-inverse $\iota_N : t_N \to W_N$ ($p_N \circ \iota_N = \mathrm{id}_{t_N}$).
   By Hypothesis 1, $\rho_N(g) v = p_N(g \cdot \iota_N(v))$ for all $g \in SO(4)$ and $v \in t_N$.
   Because $SO(4)$ acts polynomially (hence smoothly) on the finite-dimensional polynomial space
   $W_N$ and $p_N|_{W_N}, \iota_N$ are linear maps between finite-dimensional spaces, $\rho_N$ is
   smooth. Moreover, $W_N$ is a finite direct sum of pairwise non-isomorphic simple $SO(4)$-modules
   $\mathcal{H}_k$. In any module category, every submodule (in particular $\ker(p_N|_{W_N})$) of a
   finite direct sum of pairwise non-isomorphic simple modules is the direct sum of a unique
   subcollection of those summands, and the quotient $t_N \cong W_N / \ker(p_N|_{W_N})$ is the
   direct sum $\bigoplus_{k \in S_N} p_N(\mathcal{H}_k)$ of the complementary subcollection
   $S_N$. The same Jordan–Hölder/Schur uniqueness applies to every $SO(4)$-submodule
   $U \subseteq t_N$. $\blacksquare$

### 1.2 Reductive orthogonal decomposition of Euclidean 3-Lie algebras

For a Filippov 3-Lie algebra $t$, define its **center** and **derived ideal**:
$$z(t) := \{w \in t : [w, x, y] = 0 \;\forall x, y \in t\}, \qquad s(t) := [t, t, t] := \operatorname{span}\{[x, y, z] : x, y, z \in t\}.$$
A subspace $I \subseteq t$ is an **ideal** if $[I, t, t] \subseteq I$; by the Fundamental Identity,
$s(t)$ and $z(t)$ are ideals of $t$. A nonzero 3-Lie algebra $I$ is **simple** if $[I, I, I] \ne 0$
and its only ideals are $\{0\}$ and $I$.

**Lemma 1.2 (Orthogonal splitting and ideal decomposition).** Let $(t, [\cdot,\cdot,\cdot], \langle \cdot,\cdot\rangle)$
be a finite-dimensional real Filippov 3-Lie algebra with a positive-definite ad-invariant inner
product.
1. The 4-linear form $\Omega(x, y, z, w) := \langle [x, y, z], w \rangle$ is totally antisymmetric
   in all four arguments $(x, y, z, w)$. In particular, if $\dim_{\mathbb{R}} t < 4$, then
   $\Omega = 0$ and $t$ is abelian ($[t, t, t] = 0$).
2. $s(t)^\perp = z(t)$, and $t = z(t) \oplus s(t)$ as an orthogonal direct sum. Both $z(t)$ and
   $s(t)$ are characteristic ideals (preserved by every $\alpha \in \operatorname{Aut}(t)$), so the
   projection $\pi : t \to s(t)$ with kernel $z(t)$ is $\operatorname{Aut}(t)$-equivariant.
3. For every ideal $I \subseteq t$, its orthogonal complement $I^\perp$ is also an ideal of $t$,
   $t = I \oplus I^\perp$, and $[I, I^\perp, t] = 0$. Consequently, $s(t)$ decomposes as an
   orthogonal direct sum of ideals
   $$s(t) = I_1 \oplus \cdots \oplus I_m \qquad (m \ge 0),$$
   where each $I_i$ is a **simple** real Filippov 3-Lie algebra with positive-definite ad-invariant
   inner product $\langle \cdot, \cdot \rangle|_{I_i \times I_i}$, and $[I_i, I_j, t] = 0$ for
   $i \ne j$.

*Proof.*
1. $\Omega(x, y, z, w)$ is antisymmetric in $(x, y, z)$ because $[\cdot,\cdot,\cdot]$ is totally
   antisymmetric, and antisymmetric in $(z, w)$ by ad-invariance. Since the adjacent transpositions
   $(12), (23), (34)$ generate the symmetric group $S_4$, $\Omega \in \Lambda^4 t^*$. If
   $\dim t < 4$, $\Lambda^4 t^* = 0$, so $\langle [x,y,z], w \rangle = 0$ for all $w$, forcing
   $[x,y,z] = 0$ by positive-definiteness.
2. Using cyclic symmetry $[x, y, w] = [w, x, y]$ (an even permutation of three slots) and
   ad-invariance,
   $$\langle [x, y, z], w \rangle = -\langle z, [x, y, w] \rangle = -\langle [w, x, y], z \rangle \qquad \forall x, y, z, w \in t.$$
   Since $\langle \cdot, \cdot \rangle$ is nondegenerate, $w \in s(t)^\perp$ iff
   $\langle [w, x, y], z \rangle = 0$ for all $x, y, z \in t$, iff $[w, x, y] = 0$ for all
   $x, y \in t$, iff $w \in z(t)$. Positive-definiteness gives $z(t) \cap s(t) = s(t)^\perp \cap s(t) = \{0\}$
   and $t = z(t) \oplus s(t)$. Any $\alpha \in \operatorname{Aut}(t)$ preserves $z(t)$ and
   $s(t) = [t, t, t]$ directly from $\alpha[x,y,z] = [\alpha x, \alpha y, \alpha z]$, so $\pi$
   commutes with $\alpha$.
3. Let $I \subseteq t$ be an ideal, $w \in I^\perp$, $x, y \in t$, and $v \in I$. Then
   $[x, y, v] = [v, x, y] \in [I, t, t] \subseteq I$, so
   $\langle [w, x, y], v \rangle = \langle [x, y, w], v \rangle = -\langle w, [x, y, v] \rangle = 0$.
   Hence $[I^\perp, t, t] \subseteq I^\perp$; positive-definiteness gives $t = I \oplus I^\perp$,
   and $[I, I^\perp, t] \subseteq I \cap I^\perp = \{0\}$. In particular, for $t = z(t) \oplus s(t)$,
   $[z(t), t, t] = 0$ gives $s(t) = [s(t), s(t), s(t)]$ and $z(s(t)) = s(t) \cap z(t) = \{0\}$.
   Proceeding by induction on $\dim s(t)$: if $s(t) \ne 0$, let $I_1 \subseteq s(t)$ be a minimal
   nonzero ideal of $s(t)$. Writing $s(t) = I_1 \oplus J$ with $J := I_1^\perp \cap s(t)$ and
   $[I_1, J, s(t)] = 0$, every ideal of $I_1$ is an ideal of $s(t)$, so minimality leaves only
   $\{0\}$ and $I_1$. Moreover $[I_1, I_1, I_1] = [I_1, s(t), s(t)] \ne 0$ because
   $z(s(t)) = \{0\}$, so $I_1$ is simple, and $z(J) = \{0\}$ with $J = [J, J, J]$ completes the
   induction. $\blacksquare$

### 1.3 The Euclidean 3-Lie algebra $A_4$

Let $A_4$ be $\mathbb{R}^4$ with standard basis $e_1, e_2, e_3, e_4$, standard inner product
$\langle e_a, e_b \rangle_{\mathrm{std}} = \delta_{ab}$, and totally antisymmetric 3-bracket
$$[e_a, e_b, e_c]_{A_4} := \varepsilon_{abcd} e_d \qquad (\varepsilon_{1234} = +1),$$
equivalently $\langle [x, y, z]_{A_4}, w \rangle_{\mathrm{std}} = \det(x, y, z, w)$ for all
$x, y, z, w \in \mathbb{R}^4$.

**Lemma 1.3 (Properties and automorphisms of $A_4$).**
1. $(A_4, [\cdot,\cdot,\cdot]_{A_4}, \langle \cdot,\cdot\rangle_{\mathrm{std}})$ is a simple real
   Filippov 3-Lie algebra with positive-definite ad-invariant inner product, and
   $[A_4, A_4, A_4]_{A_4} = A_4$.
2. Without assuming metric preservation, the full 3-Lie algebra automorphism group of $A_4$ is
   $$\operatorname{Aut}(A_4) = SO(4).$$

*Proof.*
1. $\langle [x,y,z]_{A_4}, w \rangle_{\mathrm{std}} = \det(x,y,z,w)$ is totally antisymmetric in
   $(x,y,z,w)$, giving ad-invariance. For any $g \in SO(4)$, $\det g = +1$ and $g^\top g = I_4$
   give $\langle [gx, gy, gz]_{A_4}, gw \rangle_{\mathrm{std}} = \det(gx, gy, gz, gw) = \det(x,y,z,w)
   = \langle g[x,y,z]_{A_4}, gw \rangle_{\mathrm{std}}$, so $SO(4) \subseteq \operatorname{Aut}(A_4)$.
   Differentiating along curves in $SO(4)$ shows that every skew-symmetric matrix in
   $\mathfrak{so}(4)$ is a derivation of $A_4$. For $1 \le a < b \le 4$, the inner derivation
   $D_{e_a, e_b}(e_c) = \varepsilon_{abcd} e_d$ is the infinitesimal rotation in the complementary
   plane $\operatorname{span}\{e_p, e_q\}$ ($\{a,b,p,q\} = \{1,2,3,4\}$), so
   $\operatorname{span}\{D_{e_a, e_b}\} = \mathfrak{so}(4) \subseteq \operatorname{Der}(A_4)$,
   proving the Fundamental Identity. Any ideal $J \subseteq A_4$ is invariant under all
   $D_{e_a, e_b}$, hence under $\mathfrak{so}(4)$; since $\mathbb{R}^4$ is irreducible under
   $\mathfrak{so}(4)$ and $e_4 = [e_1, e_2, e_3]_{A_4}$, $A_4$ is simple and equal to its derived
   ideal.
2. Let $T \in GL(4, \mathbb{R})$ be any 3-Lie automorphism of $A_4$. For all $x, y, z, w \in \mathbb{R}^4$,
   $$\langle T^{-1}[Tx, Ty, Tz]_{A_4}, w \rangle_{\mathrm{std}}
   = \langle [Tx, Ty, Tz]_{A_4}, (T^\top)^{-1} w \rangle_{\mathrm{std}}
   = \det\big(Tx, Ty, Tz, (T^\top)^{-1} w\big)
   = (\det T) \det\big(x, y, z, (T^\top T)^{-1} w\big).$$
   Since $T^{-1}[Tx, Ty, Tz]_{A_4} = [x, y, z]_{A_4}$ and $\det$ is nondegenerate, comparing with
   $\langle [x,y,z]_{A_4}, w \rangle_{\mathrm{std}} = \det(x,y,z,w)$ forces
   $(\det T)(T^\top T)^{-1} = I_4$, i.e. $T^\top T = (\det T) I_4$. Because $T^\top T$ is
   positive-definite, $\det T > 0$. Taking determinants in dimension $4$ yields
   $(\det T)^2 = \det(T^\top T) = (\det T)^4$, whence $\det T = 1$ and $T^\top T = I_4$, so
   $T \in SO(4)$. $\blacksquare$

### 1.4 The classification input

**(I1) Classification of Euclidean 3-Lie algebras** (*named input*; Papadopoulos, arXiv:0804.2662;
Gauntlett–Gutowski, arXiv:0804.3078). *Every simple finite-dimensional real Filippov 3-Lie algebra
$(I, [\cdot,\cdot,\cdot], \langle \cdot,\cdot\rangle)$ admitting a positive-definite ad-invariant
inner product is isomorphic as a real 3-Lie algebra to $A_4$ (explicitly: in an
$\langle \cdot,\cdot\rangle$-orthonormal basis $u_1, u_2, u_3, u_4$ of $I$,
$[u_a, u_b, u_c] = \mu \varepsilon_{abcd} u_d$ with $\mu > 0$, and rescaling
$\tilde{u}_a := \mu^{-1/2} u_a$ gives $[\tilde{u}_a, \tilde{u}_b, \tilde{u}_c] = \varepsilon_{abcd} \tilde{u}_d$
with $\langle \tilde{u}_a, \tilde{u}_b \rangle = \mu^{-1} \delta_{ab}$).*

*(Note: for Step 3 below, even the full isomorphism $I \cong A_4$ is more than is needed — only
the dimension conclusion $\dim_{\mathbb{R}} I = 4$ of (I1), together with simplicity from Lemma
1.2(3), enters the counting.)*

Combining Lemma 1.2(2)–(3) with (I1), each $t_N$ in Definition 0.2 decomposes orthogonally as
$$t_N = z_N \oplus s_N, \qquad s_N = [t_N, t_N, t_N]_N = I_{N,1} \oplus \cdots \oplus I_{N, m_N} \qquad (m_N \ge 0),$$
where $z_N = z(t_N)$ is the center and each $I_{N,i} \cong A_4$ ($1 \le i \le m_N$) is a
4-dimensional simple ideal of $s_N$ (and of $t_N$) with $[I_{N,i}, I_{N,j}, t_N]_N = 0$ for
$i \ne j$.

---

## 2. Step 1: Explicit Nambu triples on $S^3$

We first record the ambient-coordinate formula for $\{f, g, h\}$ on $S^3 \subset \mathbb{R}^4$ and
then compute two explicit nonvanishing families in full: one pairing any degree-$k$ harmonic type
$\mathcal{H}_k$ ($k \ge 1$) with two coordinate harmonics in $\mathcal{H}_1$, and a second taking
all three arguments inside the single type $\mathcal{H}_2$ ($\dim_{\mathbb{R}} \mathcal{H}_2 = 9$).
Either family suffices independently for §3.

**Lemma 2.1 (Ambient $4 \times 4$ determinant formula on $S^3$).** Let
$F, G, H \in C^\infty(\mathbb{R}^4)$ have restrictions $f = F|_{S^3}$, $g = G|_{S^3}$,
$h = H|_{S^3}$. For every $x = (x_1, x_2, x_3, x_4) \in S^3$,
$$\{f, g, h\}(x) = \det \begin{pmatrix} x_1 & x_2 & x_3 & x_4 \\ \partial_1 F(x) & \partial_2 F(x) & \partial_3 F(x) & \partial_4 F(x) \\ \partial_1 G(x) & \partial_2 G(x) & \partial_3 G(x) & \partial_4 G(x) \\ \partial_1 H(x) & \partial_2 H(x) & \partial_3 H(x) & \partial_4 H(x) \end{pmatrix}.$$
In particular, on $\mathcal{H}_1 = \operatorname{span}_{\mathbb{R}}\{x_1, x_2, x_3, x_4\}$,
$$\{x_a, x_b, x_c\} = -\varepsilon_{abcd} x_d \qquad (1 \le a, b, c \le 4),$$
so $(\mathcal{H}_1, \{\cdot,\cdot,\cdot\}) \cong A_4$ via $x_1 \mapsto -e_1, \, x_a \mapsto e_a$
($a = 2, 3, 4$).

*Proof.* Set $\alpha := dF \wedge dG \wedge dH \in \Omega^3(\mathbb{R}^4)$ and
$\theta := \sum_{d=1}^4 x_d \, dx_d = \frac{1}{2} d(|x|^2) \in \Omega^1(\mathbb{R}^4)$. On
$\mathbb{R}^4$,
$$\alpha \wedge \theta = \det(\nabla F, \nabla G, \nabla H, x) \, dx_1 \wedge dx_2 \wedge dx_3 \wedge dx_4
= -\det(x, \nabla F, \nabla G, \nabla H) \, dx_1 \wedge dx_2 \wedge dx_3 \wedge dx_4,$$
because moving $x$ from the fourth row to the first row is an odd permutation of four rows
($(4,1,2,3)$ has sign $(-1)^3 = -1$). On the other hand, by the graded Leibniz rule for
$\iota_R$ ($\deg \alpha = 3$),
$$\iota_R(\alpha \wedge \theta) = (\iota_R \alpha) \wedge \theta - (\iota_R \theta) \, \alpha.$$
Pulling back via $j^* : \Omega^3(\mathbb{R}^4) \to \Omega^3(S^3)$ and using $j^* \theta = \frac{1}{2} d(1) = 0$,
$(\iota_R \theta)|_{S^3} = |x|^2|_{S^3} = 1$, $j^* \alpha = df \wedge dg \wedge dh$, and
$dV = j^* \iota_R(dx_1 \wedge dx_2 \wedge dx_3 \wedge dx_4)$ gives
$$-df \wedge dg \wedge dh = j^* \iota_R(\alpha \wedge \theta) = -\det(x, \nabla F, \nabla G, \nabla H) \, dV.$$
Dividing by $-dV$ proves the determinant formula. Specialising to $F = x_a, G = x_b, H = x_c$ gives
$\det(x, e_a, e_b, e_c) = \sum_{d=1}^4 x_d \varepsilon_{dabc} = -\varepsilon_{abcd} x_d$. $\blacksquare$

*(Cross-check in an explicit orthonormal frame on $S^3$.)* Along $S^3 \subset \mathbb{R}^4$, the
three tangent vector fields
$$E_1(x) = (-x_2, x_1, -x_4, x_3), \quad E_2(x) = (-x_3, x_4, x_1, -x_2), \quad E_3(x) = (-x_4, -x_3, x_2, x_1)$$
form, together with $R(x) = (x_1, x_2, x_3, x_4)$, an orthogonal matrix $Q(x) \in SO(4)$ at every
$x \in S^3$ ($Q^\top Q = |x|^2 I_4 = I_4$, $\det Q(e_1) = 1$, hence $\det Q(x) \equiv 1$ by
continuity). Thus $(E_1, E_2, E_3)$ is a global positively oriented orthonormal frame on $S^3$, and
multiplying the matrix with rows $(R, \nabla F, \nabla G, \nabla H)$ on the right by $Q(x)^\top$
yields $\det(x, \nabla F, \nabla G, \nabla H) = \det_{1 \le i \le 3}(E_i f, E_i g, E_i h)$, matching
$df \wedge dg \wedge dh = \{f,g,h\} dV$ identically.

**Lemma 2.2 (Monomial $L^2$ integrals on $S^3$).** For $m_1, m_2, m_3, m_4 \in \mathbb{N}$ with
$M := m_1 + m_2 + m_3 + m_4$,
$$\int_{S^3} x_1^{2 m_1} x_2^{2 m_2} x_3^{2 m_3} x_4^{2 m_4} \, dV = \frac{2 \prod_{a=1}^4 \Gamma(m_a + \tfrac{1}{2})}{(M + 1)!} = \frac{2\pi^2}{(M + 1)!} \prod_{a=1}^4 \frac{(2 m_a - 1)!!}{2^{m_a}}$$
(with $(-1)!! := 1$), while the integral vanishes whenever any exponent is odd.

*Proof.* Odd exponents vanish by reflection $x_a \mapsto -x_a$. For even exponents, integrating in
polar coordinates $x = r \omega$ ($r > 0$, $\omega \in S^3$, $dx = r^3 dr \, dV(\omega)$) against the
Gaussian $e^{-r^2}$ gives
$$\prod_{a=1}^4 \int_{-\infty}^\infty x_a^{2 m_a} e^{-x_a^2} \, dx_a
= \left(\int_0^\infty r^{2M + 3} e^{-r^2} \, dr\right) \int_{S^3} \omega_1^{2 m_1}\omega_2^{2 m_2}\omega_3^{2 m_3}\omega_4^{2 m_4} \, dV(\omega).$$
Using $\int_{-\infty}^\infty t^{2m} e^{-t^2} dt = \Gamma(m + \tfrac{1}{2}) = \frac{(2m-1)!!}{2^m}\sqrt{\pi}$
and $\int_0^\infty r^{2M+3} e^{-r^2} dr = \frac{1}{2}\Gamma(M + 2) = \frac{1}{2}(M + 1)!$ gives the
formula. $\blacksquare$

**Proposition 2.3 (Explicit nonvanishing Nambu triples for high harmonic types).**
1. **Family A ($\mathcal{H}_k \times \mathcal{H}_1 \times \mathcal{H}_1 \to \mathcal{H}_k$, all $k \ge 1$).**
   For every $k \ge 1$, define $f_k(x) := \operatorname{Re}(x_1 + i x_2)^k$ and
   $u_k(x) := \operatorname{Im}(x_1 + i x_2)^k$ on $S^3$. Then $f_k, u_k \in \mathcal{H}_k$ and
   $$\{f_k, \, x_3, \, x_4\} = -k \, u_k \in \mathcal{H}_k, \qquad \|\{f_k, x_3, x_4\}\|_{L^2(S^3)}^2 = \frac{k^2 \pi^2}{k + 1} > 0.$$
   In particular, for $k = 2$ ($\dim_{\mathbb{R}} \mathcal{H}_2 = 9$), taking $f(x) := x_1 x_2 = \frac{1}{2} u_2(x) \in \mathcal{H}_2$,
   $$\{x_1 x_2, \, x_3, \, x_4\} = x_1^2 - x_2^2 \in \mathcal{H}_2, \qquad \|x_1 x_2\|_{L^2}^2 = \frac{\pi^2}{12}, \qquad \|\{x_1 x_2, x_3, x_4\}\|_{L^2}^2 = \frac{\pi^2}{3} > 0.$$
2. **Family B ($\mathcal{H}_2 \times \mathcal{H}_2 \times \mathcal{H}_2 \to \mathcal{H}_4$, all three slots in $\mathcal{H}_2$).**
   For $f_1 := x_1 x_2$, $f_2 := x_2 x_3$, $f_3 := x_3 x_1 \in \mathcal{H}_2$,
   $$\{x_1 x_2, \, x_2 x_3, \, x_3 x_1\} = -2 x_1 x_2 x_3 x_4 \in \mathcal{H}_4, \qquad \|\{x_1 x_2, x_2 x_3, x_3 x_1\}\|_{L^2(S^3)}^2 = \frac{\pi^2}{240} > 0.$$

*Proof.*
1. Since $(x_1 + i x_2)^k$ is holomorphic in $z = x_1 + i x_2$ and independent of $x_3, x_4$,
   $\Delta_{\mathbb{R}^4}(x_1 + i x_2)^k = (\partial_1^2 + \partial_2^2) z^k = 4 \partial_z \partial_{\bar{z}} z^k = 0$,
   so its real and imaginary parts $f_k, u_k$ are homogeneous harmonic polynomials of degree $k$,
   hence lie in $\mathcal{H}_k$. By Lemma 2.1, for any smooth $F$,
   $$\{F|_{S^3}, \, x_3, \, x_4\}(x) = \det \begin{pmatrix} x_1 & x_2 & x_3 & x_4 \\ \partial_1 F & \partial_2 F & \partial_3 F & \partial_4 F \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix} = (x_1 \partial_2 - x_2 \partial_1) F(x)$$
   (the infinitesimal Killing rotation in the $(x_1, x_2)$-plane). Since
   $(x_1 \partial_2 - x_2 \partial_1)(x_1 + i x_2)^k = (x_1(i k) - x_2 k)(x_1 + i x_2)^{k-1} = i k (x_1 + i x_2)^k$,
   taking real and imaginary parts gives $\{f_k, x_3, x_4\} = -k u_k$ and $\{u_k, x_3, x_4\} = k f_k$
   (for $k = 2$, $u_2 = 2 x_1 x_2$ and $f_2 = x_1^2 - x_2^2$, so $\{x_1 x_2, x_3, x_4\} = x_1^2 - x_2^2$).
   For the $L^2$ norm, write $x_1 + i x_2 = \cos\theta \, e^{i\phi_1}$ and
   $x_3 + i x_4 = \sin\theta \, e^{i\phi_2}$ ($\theta \in [0, \pi/2]$, $\phi_1, \phi_2 \in [0, 2\pi)$,
   $dV = \sin\theta \cos\theta \, d\theta \, d\phi_1 \, d\phi_2$): for $k \ge 1$,
   $$\|u_k\|_{L^2}^2 = \int_0^{2\pi} \sin^2(k\phi_1)\,d\phi_1 \int_0^{2\pi} d\phi_2 \int_0^{\pi/2} \cos^{2k+1}\theta \sin\theta \, d\theta = \pi \cdot 2\pi \cdot \frac{1}{2k+2} = \frac{\pi^2}{k+1}.$$
   (Check at $k = 2$ via Lemma 2.2: $\int_{S^3} x_1^4 dV = \frac{2\pi^2}{3!}\cdot\frac{3}{4} = \frac{\pi^2}{4}$
   and $\int_{S^3} x_1^2 x_2^2 dV = \frac{2\pi^2}{3!}\cdot\frac{1}{4} = \frac{\pi^2}{12}$, so
   $\|x_1^2 - x_2^2\|_{L^2}^2 = \frac{\pi^2}{4} - \frac{2\pi^2}{12} + \frac{\pi^2}{4} = \frac{\pi^2}{3}$, matching
   $\frac{2^2 \pi^2}{2+1} \cdot \frac{1}{4} = \frac{\pi^2}{3}$.)
2. Clearly $\Delta_{\mathbb{R}^4}(x_a x_b) = 0$ for $a \ne b$, so $f_1, f_2, f_3 \in \mathcal{H}_2$.
   By Lemma 2.1, expanding along the fourth column (whose only nonzero entry is $x_4$ in row 1,
   cofactor sign $(-1)^{1+4} = -1$),
   $$\{x_1 x_2, \, x_2 x_3, \, x_3 x_1\}(x) = \det \begin{pmatrix} x_1 & x_2 & x_3 & x_4 \\ x_2 & x_1 & 0 & 0 \\ 0 & x_3 & x_2 & 0 \\ x_3 & 0 & x_1 & 0 \end{pmatrix} = -x_4 \det \begin{pmatrix} x_2 & x_1 & 0 \\ 0 & x_3 & x_2 \\ x_3 & 0 & x_1 \end{pmatrix} = -x_4 \big(x_2(x_3 x_1) - x_1(-x_2 x_3)\big) = -2 x_1 x_2 x_3 x_4.$$
   Since $\Delta_{\mathbb{R}^4}(x_1 x_2 x_3 x_4) = 0$, the output lies in $\mathcal{H}_4$, and
   Lemma 2.2 with $m = (1, 1, 1, 1)$, $M = 4$ gives
   $$\|-2 x_1 x_2 x_3 x_4\|_{L^2}^2 = 4 \cdot \frac{2\pi^2}{5!} \cdot \frac{1}{2^4} = \frac{8\pi^2}{120 \cdot 16} = \frac{\pi^2}{240} > 0. \qquad \blacksquare$$

---

## 3. Step 2: Large harmonic types are forced into the $A_4$ summand $s_N$

Let $\pi_N : t_N \to s_N$ be the projection onto $s_N = [t_N, t_N, t_N]_N$ along $z_N = z(t_N)$,
which is $SO(4)$-equivariant by Lemma 1.2(2) and Hypothesis 1. Note that for $k \ge 1$, every
function in Proposition 2.3 lies in $C^\infty_0(S^3)_{\mathrm{fin}} \subset C^\infty(S^3)_{\mathrm{fin}}$,
so the lemma below applies simultaneously to $X = C^\infty(S^3)$ and $X = C^\infty_0(S^3)$.

**Lemma 3.1 (Eventual injective projection into $s_N$).** Suppose $(t_N, p_N)$ satisfies Hypotheses
1, 3, and 4 of Definition 0.2 (together with Lemma 1.2(2)). Fix any integer $k \ge 1$. Then there
exists $N_k \in \mathbb{N}$ such that for every $N \ge N_k$, the equivariant map
$\pi_N \circ p_N|_{\mathcal{H}_k} : \mathcal{H}_k \to s_N$ is injective. In particular, for $k = 2$,
there exists $N_2 \in \mathbb{N}$ such that
$$\dim_{\mathbb{R}} s_N \ge \dim_{\mathbb{R}} \mathcal{H}_2 = 9 \qquad \forall N \ge N_2.$$

*Proof.* Set $(f, g, h) := (f_k, x_3, x_4) \in \mathcal{H}_k \times \mathcal{H}_1 \times \mathcal{H}_1$
and $w := \{f, g, h\} = -k u_k$ as in Proposition 2.3(1), so $\|w\|_{L^2(S^3)} = k \pi / \sqrt{k+1} > 0$
*(for $k = 2$, one may equally take the pure $\mathcal{H}_2$ triple
$(f, g, h) = (x_1 x_2, x_2 x_3, x_3 x_1)$ of Proposition 2.3(2) with
$\|w\|_{L^2(S^3)} = \pi / \sqrt{240} > 0$)*. By Hypothesis 3 and Hypothesis 4,
$$\lim_{N \to \infty} \|p_N w - [p_N f, p_N g, p_N h]_N\|_N = 0, \qquad \lim_{N \to \infty} \|p_N w\|_N = \|w\|_{L^2(S^3)} > 0.$$
By the reverse triangle inequality for $\|\cdot\|_N$,
$$\liminf_{N \to \infty} \|[p_N f, p_N g, p_N h]_N\|_N \ge \lim_{N \to \infty} \big(\|p_N w\|_N - \|p_N w - [p_N f, p_N g, p_N h]_N\|_N\big) = \|w\|_{L^2(S^3)} > 0.$$
Hence there exists $N_k$ such that $[p_N f, p_N g, p_N h]_N \ne 0$ for all $N \ge N_k$.

Fix any $N \ge N_k$. Since $[p_N f, p_N g, p_N h]_N \ne 0$, $p_N f$ cannot lie in the center
$z_N = \{v \in t_N : [v, x, y]_N = 0 \;\forall x, y \in t_N\}$. Because $\ker \pi_N = z_N$
(Lemma 1.2(2)), we have $(\pi_N \circ p_N)(f) \ne 0$. By Hypothesis 1 and Lemma 1.2(2),
$\pi_N \circ p_N|_{\mathcal{H}_k} : \mathcal{H}_k \to s_N$ is an $SO(4)$-equivariant linear map, so
its kernel is a proper $SO(4)$-submodule of $\mathcal{H}_k$. Since $\mathcal{H}_k$ is
real-irreducible (Proposition 1.1(1)), $\ker(\pi_N \circ p_N|_{\mathcal{H}_k}) = \{0\}$. Thus
$\pi_N \circ p_N$ embeds $\mathcal{H}_k$ linearly into $s_N$, giving
$\dim_{\mathbb{R}} s_N \ge \dim_{\mathbb{R}} \mathcal{H}_k = (k + 1)^2$. Setting $k = 2$ gives
$\dim_{\mathbb{R}} s_N \ge 9$ for all $N \ge N_2$. $\blacksquare$

---

## 4. Step 3: $SO(4)$-action on sums of $A_4$ copies and the bound $\dim s_N \le 4$

We now examine how $SO(4)$ acts on $s_N = I_{N,1} \oplus \cdots \oplus I_{N, m_N}$ (where each
$I_{N,i} \cong A_4$ by §1.4), addressing explicitly whether $SO(4)$ can permute the $A_4$ copies.

**Lemma 4.1 (Uniqueness of the simple ideals of $s_N$).** Let $s = I_1 \oplus \cdots \oplus I_m$ be
a direct sum of simple 3-Lie ideals $I_i$ with $[I_i, I_j, s] = 0$ for $i \ne j$. Then the simple
3-Lie ideals of $s$ are **precisely** $I_1, \dots, I_m$. Consequently, every 3-Lie automorphism
$\alpha \in \operatorname{Aut}(s)$ permutes the finite set $\{I_1, \dots, I_m\}$.

*Proof.* Each $I_i$ is simple by assumption. Conversely, let $J \subseteq s$ be any simple ideal of
$s$. Since $[J, J, J] \ne 0$ and $J$ is simple, $[J, J, J] = J$, whence
$$0 \ne J = [J, J, J] \subseteq [J, s, s] = \sum_{i=1}^m [J, I_i, s].$$
Thus $[J, I_i, s] \ne 0$ for at least one index $i \in \{1, \dots, m\}$. Because both $J$ and $I_i$
are ideals of $s$, $[J, I_i, s] \subseteq J \cap I_i$, so $J \cap I_i$ is a nonzero ideal of $s$,
hence a nonzero ideal of $J$ and of $I_i$. Simplicity of $J$ and of $I_i$ yields
$J = J \cap I_i = I_i$. Since any $\alpha \in \operatorname{Aut}(s)$ maps simple ideals to simple
ideals, $\alpha$ permutes $\{I_1, \dots, I_m\}$. $\blacksquare$

**Lemma 4.2 ($SO(4)$ cannot permute the $A_4$ copies).** Under Hypotheses 1–2 (and even without
Hypothesis 2, for any abstract group homomorphism $\rho_N : SO(4) \to \operatorname{Aut}(t_N)$),
$$\rho_N(g)(I_{N,i}) = I_{N,i} \qquad \forall g \in SO(4), \quad \forall i \in \{1, \dots, m_N\}.$$
That is, every $A_4$ summand $I_{N,i}$ is individually an $SO(4)$-submodule of $s_N \subseteq t_N$.

*Proof.* Restricting $\rho_N(g)$ to the characteristic ideal $s_N$ (Lemma 1.2(2)) and applying
Lemma 4.1 produces a group homomorphism $\sigma_N : SO(4) \to S_{m_N}$ into the symmetric group on
$\{1, \dots, m_N\}$ characterised by $\rho_N(g)(I_{N,i}) = I_{N, \sigma_N(g)(i)}$. Two independent
arguments show that $\sigma_N$ is trivial:
- **Topological argument:** By Proposition 1.1(2), $\rho_N : SO(4) \to GL(t_N)$ is smooth (hence
  continuous). For each pair $(i, j)$, $\{T \in \operatorname{Aut}(s_N) : T(I_{N,i}) = I_{N,j}\}$ is
  cut out by the linear equations $\operatorname{proj}_{I_{N,\ell}} \circ T|_{I_{N,i}} = 0$ ($\ell \ne j$),
  hence is closed in $\operatorname{Aut}(s_N)$; since these $m_N$ disjoint closed sets cover
  $\operatorname{Aut}(s_N)$ for each $i$, they are clopen, so $\sigma_N : SO(4) \to S_{m_N}$ is
  continuous for the discrete topology on $S_{m_N}$. Because $SO(4)$ is connected and
  $\sigma_N(1) = \mathrm{id}$, $\sigma_N \equiv \mathrm{id}$.
- **Purely algebraic argument (no continuity or surjectivity needed):** Every unit quaternion
  $q \in SU(2)$ lies in a circle subgroup $\{\cos\theta + \sin\theta\,\mathbf{u} : \theta \in \mathbb{R}\} \cong \mathbb{R}/2\pi\mathbb{Z}$,
  which is divisible: for every integer $d \ge 1$, $q = r^d$ with
  $r = \cos(\theta/d) + \sin(\theta/d)\,\mathbf{u} \in SU(2)$. Hence
  $SO(4) = (SU(2) \times SU(2))/\{\pm(1,1)\}$ is a divisible abstract group. Taking $d = |S_{m_N}| = m_N!$,
  every $g \in SO(4)$ writes as $g = \bar{r}^{m_N!}$ for some $\bar{r} \in SO(4)$, so
  $\sigma_N(g) = \sigma_N(\bar{r})^{m_N!} = \mathrm{id}$ by Lagrange's theorem in $S_{m_N}$. $\blacksquare$

**Theorem 4.3 (Uniform bound on the interacting part: $m_N \le 1$ and $\dim_{\mathbb{R}} s_N \le 4$).**
Suppose $(t_N, p_N)$ satisfies Hypotheses 1–2 of Definition 0.2 (for either $X = C^\infty(S^3)$ or
$X = C^\infty_0(S^3)$), where each $t_N$ is a finite-dimensional real Filippov 3-Lie algebra with
positive-definite ad-invariant inner product. Given (I1), for **every** $N$:
$$m_N \le 1 \qquad \text{and} \qquad \dim_{\mathbb{R}} s_N = 4 m_N \le 4.$$
More precisely, either $s_N = 0$ ($m_N = 0$), or $s_N = I_{N,1} \cong A_4$ ($m_N = 1$) carrying the
single $SO(4)$-type $\mathcal{H}_1$.

*Proof.* If $m_N = 0$, then $s_N = 0$ and there is nothing to prove. Suppose $m_N \ge 1$, and fix
any $i \in \{1, \dots, m_N\}$. By §1.4 and Lemma 4.2, $I_{N,i}$ is a 4-dimensional real
$SO(4)$-submodule of $t_N$. By Proposition 1.1(2),
$$I_{N,i} = \bigoplus_{k \in T_i} M_{N,k}, \qquad M_{N,k} \cong \mathcal{H}_k,$$
for a unique subset $T_i \subseteq S_N \subseteq \mathbb{N}$, so
$$4 = \dim_{\mathbb{R}} I_{N,i} = \sum_{k \in T_i} (k + 1)^2.$$
For every $k \ge 2$, $(k + 1)^2 \ge 9 > 4$, so $T_i \subseteq \{0, 1\}$. The unique subset of
$\{0, 1\}$ whose squares $(k + 1)^2 \in \{1, 4\}$ sum to $4$ is $T_i = \{1\}$ (since $\{0\}$ has
sum $1$, $\emptyset$ has sum $0$, and $\{0, 1\}$ has sum $1 + 4 = 5$ — equivalently, because
$\mathcal{H}_0$ occurs at most once in $t_N$, $I_{N,i}$ cannot be $\mathcal{H}_0^{\oplus 4}$). Thus
$T_i = \{1\}$ and $I_{N,i} = M_{N,1}$ for **every** $i \in \{1, \dots, m_N\}$. Since the ideals
$I_{N,1}, \dots, I_{N, m_N}$ form a direct sum inside $s_N$ ($I_{N,i} \cap I_{N,j} = \{0\}$ for
$i \ne j$), we must have $m_N = 1$ and $\dim_{\mathbb{R}} s_N = 4$. $\blacksquare$

*(Remark: Theorem 4.3 also shows without asymptotics that for every $N$ and every $k \ge 2$,
$p_N(\mathcal{H}_k) \subseteq z_N$, since $\pi_N(p_N(\mathcal{H}_k)) \subseteq s_N$ is an
$SO(4)$-submodule isomorphic to $0$ or $\mathcal{H}_k$ and $\dim \mathcal{H}_k = (k+1)^2 \ge 9 > 4 \ge \dim s_N$.)*

---

## 5. Step 4: Conclusion of the proof

*Proof of the Main Theorem.* Suppose for contradiction that a Euclidean ternary closure family
$(t_N, p_N)$ exists on $X = C^\infty(S^3)$ or $X = C^\infty_0(S^3)$.
- By Lemma 3.1 (Steps 1–2, using $k = 2$, $\tau = \mathcal{H}_2$, $\dim_{\mathbb{R}} \mathcal{H}_2 = 9$),
  there exists $N_2 \in \mathbb{N}$ such that $\dim_{\mathbb{R}} s_N \ge 9$ for all $N \ge N_2$.
- By Theorem 4.3 (Step 3, given the named classification input (I1)), $\dim_{\mathbb{R}} s_N \le 4$
  for every $N$.

Evaluating at $N = N_2$ gives $9 \le \dim_{\mathbb{R}} s_{N_2} \le 4$, a contradiction. No Euclidean
ternary closure family exists. $\blacksquare$

*(Equivalently, via the remark after Theorem 4.3: for every $N$, $p_N(x_1 x_2) \in p_N(\mathcal{H}_2) \subseteq z_N$,
so $[p_N(x_1 x_2), p_N x_3, p_N x_4]_N = 0$ identically for all $N$; Hypothesis 3 then forces
$\|p_N(x_1^2 - x_2^2)\|_N \to 0$, contradicting Hypothesis 4 since
$\|x_1^2 - x_2^2\|_{L^2(S^3)} = \pi/\sqrt{3} > 0$.)*

---

## 6. Bridges and contrasts: the $A_4$ classification, DFST, and $S^2$ versus $S^3$

### 6.1 Bridge to the $A_4$ classification (Papadopoulos; Gauntlett–Gutowski)

Motivated by the Bagger–Lambert (arXiv:0711.0955) and Gustavsson (arXiv:0709.1260) 3-algebra worldvolume
models for M2-branes, Papadopoulos (arXiv:0804.2662) and Gauntlett–Gutowski (arXiv:0804.3078) proved
that every finite-dimensional real Filippov 3-Lie algebra with a positive-definite ad-invariant
metric is of the form $A_4 \oplus \cdots \oplus A_4 \oplus z$, where $z$ is central/abelian.

On its own, that structural theorem classifies *individual* algebras and leaves two unbounded
degrees of freedom open for an approximation sequence $t_N$:
1. **Unbounded $A_4$ multiplicity ($m_N \to \infty$):** in principle $t_N$ could stack arbitrarily
   many orthogonal copies of $A_4$, with total semisimple dimension $4 m_N \to \infty$.
2. **Unbounded abelian center ($\dim z_N \to \infty$):** as exhibited by $t_N^{\mathrm{ab\text{-}tail}}$
   in §0.3, high harmonic types $\mathcal{H}_k$ ($k \ge 2$) can sit in $z_N$ while preserving full
   $SO(4)$-equivariance, surjectivity, $L^2$-faithfulness, and positive-definite ad-invariance.

The theorem proved here closes both directions when $t_N$ is asked to approximate the Nambu record
on $S^3$:
- **Equivariance + multiplicity one clamps $m_N \le 1$ (§4):** because $SO(4)$ is connected (and
  divisible), it cannot permute the $A_4$ ideals into higher-dimensional induced representations;
  each 4-dimensional $A_4$ ideal must carry $\mathcal{H}_1$ on its own, and $\mathcal{H}_1$ appears
  once in $C^\infty(S^3)$. Thus the interacting part of $t_N$ has dimension $\le 4$ — even tighter
  than the $\dim \le 248$ Killing–Cartan cap in the binary proof (`S3_NOGO_PROOF.md` §5).
- **Bracket consistency + $L^2$-faithfulness + explicit Nambu triples close the $z_N$ hole (§2–§3):**
  already at $k = 2$ ($\dim \mathcal{H}_2 = 9 > 4$), the continuum Nambu bracket is nonzero both
  against $\mathcal{H}_1 \times \mathcal{H}_1$ and strictly inside $\mathcal{H}_2 \times \mathcal{H}_2 \times \mathcal{H}_2$,
  preventing $\mathcal{H}_2$ from landing in $z_N$ for large $N$.

At the same time, the proof explains cleanly why $A_4$ *does* appear in the fuzzy-$S^3$ literature:
at the single cutoff $k = 1$, $t_1 = \mathcal{H}_1 \cong A_4$ (or $\mathcal{H}_0 \oplus \mathcal{H}_1 \cong \mathbb{R} \oplus A_4$)
satisfies every finite-cutoff requirement (§0.1, Lemma 2.1). What fails is continuation beyond
$k = 1$ into an $L^2$-faithful sequence.

### 6.2 Bridge to Dito–Flato–Sternheimer–Takhtajan (hep-th/9602016)

Dito, Flato, Sternheimer, and Takhtajan (hep-th/9602016; building on Nambu 1973 and Takhtajan,
hep-th/9301111) established a foundational **formal deformation-quantisation** obstruction for the
Nambu 3-bracket: ordinary associative star-product deformations on $C^\infty(\mathbb{R}^3)$ fail the
Fundamental Identity, forcing passage to an infinite-dimensional Zariski factorisation algebra over
polynomials.

DFST and the present theorem address **complementary quantisation axes**, and neither implies the
other:
- **DFST** is infinite-dimensional, formal in $\hbar$, and deformation-theoretic; it does not ask
  or decide whether a sequence of finite-dimensional 3-Lie algebras $(t_N, p_N)$ can converge
  asymptotically in $L^2$ to $(C^\infty(S^3), \{\cdot,\cdot,\cdot\})$.
- **The present theorem** is finite-dimensional, asymptotic in $N$, and metric/symmetry-coupled;
  crucially, the maps $p_N$ are **not** required to be 3-Lie homomorphisms (only asymptotically
  consistent on fixed triples), so simplicity of the continuum algebra modulo constants does not
  produce a cheap finite-quotient contradiction.

Read together, DFST blocks conventional formal deformation of the Nambu 3-bracket, while the theorem
here blocks Hoppe–Zeitlin-style finite-dimensional Euclidean Filippov truncation on $S^3$.

### 6.3 Constructions outside the class, and the $S^2$/$S^3$ record-dimension contrast

Every construction in the membrane and fuzzy-sphere literature that regularises $S^3$ exits at least
one wall of Definition 0.2 (matching `MATRIX_S3.md` §2, §4):
- **Relaxing total antisymmetry or positive-definite ad-invariance:** Lorentzian metric 3-Lie
  algebras (indefinite metrics) and generalised Bagger–Lambert / ABJM 3-algebras (brackets not
  totally antisymmetric) lie outside (I1); Ashwinkumar–Schmidt–Tan (arXiv:2103.06666) use
  anti-symmetrised matrix triple products rather than Euclidean Filippov algebras; Trzetrzelewski
  (arXiv:1206.7060) and Guralnik–Ramgoolam (hep-th/0101001) / Ramgoolam (hep-th/0105006) relax
  associativity/Filippov closure or positive-definite ad-invariance.
- **Breaking $SO(4)$ (in the binary setting):** Modin–Preston (arXiv:2408.11204) truncate
  axisymmetric 3D Euler on $S^3$ using $\mathfrak{su}(N) \ltimes \mathfrak{u}(N)_{\mathrm{ab}}$,
  escaping the binary no-go by restricting equivariance to the axisymmetric subgroup
  (`S3_NONCOMPACT_PROOF.md` §9).

**The 2D-record ($S^2$) versus 3D-record ($S^3$) contrast.** On $S^2$ (a 2D record domain), the
volume-form bracket on $C^\infty_0(S^2)$ is the **binary** Poisson bracket, and Hoppe–Zeitlin
$\mathfrak{su}(N)$ — equipped with its positive-definite ad-invariant trace inner product —
satisfies every binary counterpart of Hypotheses 1–4 (`S3_NOGO_PROOF.md` §8), because compact simple
Lie algebras possess the unbounded rank series $\mathfrak{su}(N)$ whose $SO(3)$-content under
principal $\mathfrak{su}(2)$ is $V_1 \oplus \cdots \oplus V_{N-1}$. On $S^3$ (a 3D record domain),
switching from the binary Lie bracket on $\mathrm{SVect}(S^3)$ (`S3_NOGO_PROOF.md`,
`S3_NONCOMPACT_PROOF.md`) to the ternary Nambu bracket on $C^\infty(S^3)$ does not rescue
finite-dimensional Euclidean closure: the semisimple capacity drops from $248$ in the binary case to
$4$ in the Euclidean ternary case. Within the positive-definite ad-invariant Filippov class, **on
$S^3$ with full $SO(4)$ equivariance, surjectivity, bracket consistency, and $L^2$-faithfulness,
neither binary nor Euclidean ternary finite brackets can carry the 3D record.**

---

## 7. Adversarial audit and what remains open beyond ad-invariance

### 7.1 Step-by-step dependency audit

| Step | Status | What it rests on |
|---|---|---|
| Prop. 0.1: continuum FI, $L^2$ ad-invariance, $SO(4)$-automorphisms, $C^\infty_0(S^3)$ closure | proved here | $\Omega^4(S^3) = 0$, Cartan magic formula, Stokes' theorem |
| Prop. 1.1: $SO(4)$-content $\bigoplus_k \mathcal{H}_k$, $\dim \mathcal{H}_k = (k+1)^2$, mult. $1$, smooth $\rho_N$ | proved here | Peter–Weyl / spherical harmonics on $\mathbb{R}^4$; linear section on $W_N$; Schur |
| Lemma 1.2: $s(t)^\perp = z(t)$, $t = z_N \oplus s_N$, $\pi_N$ equivariant, orthogonal simple ideals | proved here | positive-definite ad-invariance only (no $SO(4)$-invariance of $\langle \cdot,\cdot\rangle_N$ needed) |
| Lemma 1.3: $A_4$ simple, $\operatorname{Aut}(A_4) = SO(4)$ | proved here | determinant identity $T^\top T = (\det T) I_4$ in dimension $4$ |
| Input (I1): simple Euclidean 3-Lie algebra $\cong A_4$ ($\dim = 4$) | **named input** | Papadopoulos (arXiv:0804.2662); Gauntlett–Gutowski (arXiv:0804.3078) |
| Lemmas 2.1–2.2 & Prop. 2.3: ambient $4\times 4$ determinant, exact $S^3$ Nambu triples & $L^2$ norms | proved & cross-checked | exterior calculus on $S^3 \subset \mathbb{R}^4$, explicit $SO(4)$ frame, Gaussian Beta/Gamma integrals |
| Lemma 3.1 (Steps 1–2): $\dim s_N \ge 9$ for $N \ge N_2$ | proved here | reverse triangle inequality, single ternary bracket word, irreducibility of $\mathcal{H}_2$ |
| Lemmas 4.1–4.2 & Thm 4.3 (Step 3): no permutation of $A_4$ copies; $m_N \le 1$, $\dim s_N \le 4$ | proved modulo (I1) | ideal intersection, connectedness and divisibility of $SO(4)$, $(k+1)^2 = 4 \implies k = 1$ |
| §5 (Step 4): contradiction $9 \le \dim s_{N_2} \le 4$ | proved modulo (I1) | Lemma 3.1 + Theorem 4.3 |

### 7.2 Beyond ad-invariance: merely $SO(4)$-invariant norms on Filippov 3-Lie algebras (open here)

In the binary case, `S3_NONCOMPACT_PROOF.md` replaced positive-definite ad-invariance by merely
$SO(4)$-invariant inner products (dropping compactness and allowing arbitrary solvable radicals). It
is worth recording precisely how much of the analogous non-ad-invariant ternary route already closes
from computations proved here, and the single algebraic input that separates it from a complete
proof:

1. **Pure high-type Nambu triple feeding $\mathcal{H}_1$ (proved and verified here).** To trap
   $\mathcal{H}_1$ inside a hypothetical characteristic ideal containing $\mathcal{H}_k$ ($k \ge 2$),
   all three inputs must lie in high types and have nonzero $L^2$-projection onto $\mathcal{H}_1$.
   *(Note parity under $-I_4 \in SO(4)$, which acts by $(-1)^k$ on $\mathcal{H}_k$: for even $k = 2$,
   $\{\mathcal{H}_2, \mathcal{H}_2, \mathcal{H}_2\}$ is $+1$-even and automatically orthogonal to the
   $-1$-odd space $\mathcal{H}_1$, so the lowest pure single-type candidate feeding $\mathcal{H}_1$
   is $k = 3$, $\dim_{\mathbb{R}} \mathcal{H}_3 = 16 > 4$.)* Take
   $$f_1 = x_1 x_2 x_3, \qquad f_2 = x_1(x_2^2 - x_3^2), \qquad f_3 = x_1(x_2^2 - x_4^2) \quad \in \mathcal{H}_3$$
   (each clearly harmonic of degree $3$). By Lemma 2.1,
   $$\{f_1, f_2, x_4\}(x) = \det \begin{pmatrix} x_1 & x_2 & x_3 \\ x_2 x_3 & x_1 x_3 & x_1 x_2 \\ x_2^2 - x_3^2 & 2 x_1 x_2 & -2 x_1 x_3 \end{pmatrix} = x_1(x_2^2 + x_3^2)(x_2^2 + x_3^2 - 2 x_1^2).$$
   By Proposition 0.1(2) (ad-invariance of $\langle \cdot,\cdot\rangle_{L^2}$) and Lemma 2.2,
   $$\langle \{f_1, f_2, f_3\}, x_4 \rangle_{L^2(S^3)} = -\langle \{f_1, f_2, x_4\}, f_3 \rangle_{L^2(S^3)}
   = -\int_{S^3} x_1^2(x_2^2 + x_3^2)(x_2^2 + x_3^2 - 2 x_1^2)(x_2^2 - x_4^2)\, dV = -\frac{\pi^2}{240} \ne 0,$$
   so $\pi_{\mathcal{H}_1}(\{f_1, f_2, f_3\}) \ne 0$.
2. **Rigidity of the $\mathcal{H}_1$-isotypic subalgebra $k_N \subseteq t_N$ (proved here).** Because
   Hodge duality $\star : \Lambda^3(\mathbb{R}^4) \xrightarrow{\sim} \mathbb{R}^4$ commutes with
   $SO(4)$ ($\det g = +1$), we have $\Lambda^3 \mathcal{H}_1 \cong \mathcal{H}_1$ as real
   $SO(4)$-modules, and by Schur's lemma $\dim_{\mathbb{R}} \operatorname{Hom}_{SO(4)}(\Lambda^3 \mathcal{H}_1, \mathcal{H}_1) = 1$,
   spanned by the $A_4$ bracket. Hence in *any* $SO(4)$-equivariant Filippov 3-Lie algebra $t_N$
   with multiplicity-one $S^3$ harmonic content and $SO(4)$-invariant norms, the $\mathcal{H}_1$-isotypic
   part $k_N$ satisfies $[k_N, k_N, k_N]_N \subseteq k_N$, and consistency plus $L^2$-faithfulness on
   $\{x_1, x_2, x_3\} = -x_4$ forces $k_N \cong A_4$ (a simple 3-Lie subalgebra, satisfying
   $[k_N, k_N, k_N]_N = k_N$) for all large $N$.
3. **What is missing without ad-invariance.** To conclude a contradiction for general Filippov
   3-Lie algebras with $SO(4)$-invariant (non-ad-invariant) norms, one must replace Lemma 1.2 + (I1)
   by a characteristic radical $r_N \triangleleft t_N$ (such as Kasymov's solvable radical, defined
   via $I^{\langle m+1\rangle} = [I^{\langle m\rangle}, I^{\langle m\rangle}, t_N]$, which cannot
   contain a subalgebra $k_N \cong A_4$) together with the theorem that $t_N / r_N$ is a direct sum
   of simple 3-Lie ideals of bounded dimension (attributed in the $n$-Lie literature to W. X. Ling's
   1993 University of Siegen thesis classifying simple complex $n$-Lie algebras as $A_4 \otimes \mathbb{C}$
   for $n = 3$). Because we have not verified the Kasymov–Ling structure theorems from primary
   sources here, the non-ad-invariant case is left explicitly open as stated in `MATRIX_S3.md` §4.

---

## 8. Verdict

**PROVED** (modulo the single named classification input (I1) of Papadopoulos, arXiv:0804.2662, and
Gauntlett–Gutowski, arXiv:0804.3078, as specified in the problem statement).

In one sentence: there is no sequence of finite-dimensional real (totally antisymmetric) Filippov
3-Lie algebras $t_N$, each carrying a positive-definite ad-invariant inner product, with linear maps
$p_N$ from $C^\infty(S^3)_{\mathrm{fin}}$ or $C^\infty_0(S^3)_{\mathrm{fin}}$ (equipped with the
Nambu 3-bracket) that are $SO(4)$-equivariant, surjective, asymptotically consistent on the ternary
bracket, and $L^2$-faithful — because $SO(4)$-equivariance and multiplicity one cap the $A_4$ part
at a single 4-dimensional copy ($\dim s_N \le 4$), while explicit Nambu triples on $\mathcal{H}_2$
($\dim = 9 > 4$) prevent high-degree harmonics from hiding in the abelian center.

---

## References

- M. Ashwinkumar, J.-M. Schmidt, and M.-C. Tan, *Matrix regularization of classical Nambu brackets
  and super $p$-branes*, arXiv:2103.06666.
- J. Bagger and N. Lambert, *Gauge symmetry and supersymmetry of multiple M2-branes*, Phys. Rev. D
  **77** (2008) 065008, arXiv:0711.0955.
- G. Dito, M. Flato, D. Sternheimer, and L. Takhtajan, *Deformation quantization and Nambu
  mechanics*, Commun. Math. Phys. **183** (1997) 1–22, arXiv:hep-th/9602016.
- V. T. Filippov, *$n$-Lie algebras*, Sibirsk. Mat. Zh. **26** (1985) 126–140 (Siberian Math. J.
  **26** (1985) 879–891).
- J. P. Gauntlett and J. B. Gutowski, *Constraining maximally supersymmetric membrane actions*, JHEP
  **0806** (2008) 009, arXiv:0804.3078.
- Z. Guralnik and S. Ramgoolam, *On the polarization of unstable D0-branes into non-commutative odd
  spheres*, JHEP **0102** (2001) 032, arXiv:hep-th/0101001.
- A. Gustavsson, *Algebraic structures on parallel M2-branes*, Nucl. Phys. B **811** (2009) 66–76,
  arXiv:0709.1260.
- J. Hoppe, *Quantum Theory of a Massless Relativistic Surface and a Two-Dimensional Bound State
  Problem*, PhD thesis, MIT, 1982.
- K. Modin and S. C. Preston, *Zeitlin's model for axisymmetric 3D Euler equations*, Nonlinearity
  **38** (2025) 025008, arXiv:2408.11204.
- Y. Nambu, *Generalized Hamiltonian dynamics*, Phys. Rev. D **7** (1973) 2405–2412.
- G. Papadopoulos, *M2-branes, 3-Lie algebras and plausible generalizations*, Class. Quant. Grav.
  **25** (2008) 105016, arXiv:0804.2662.
- S. Ramgoolam, *On spherical harmonics for fuzzy spheres in diverse dimensions*, Nucl. Phys. B
  **610** (2001) 461–488, arXiv:hep-th/0105006.
- L. Takhtajan, *On foundation of the generalized Nambu mechanics*, Commun. Math. Phys. **160**
  (1994) 295–315, arXiv:hep-th/9301111.
- M. Trzetrzelewski, *The quantization of $S^3$*, arXiv:1206.7060.
- V. Zeitlin, *Finite-mode analogs of 2D ideal hydrodynamics: coadjoint orbits and local canonical
  structure*, Physica D **49** (1991) 353–362.
- Companion documents in this directory: `MATRIX_S3.md`, `S3_NOGO_PROOF.md`, and
  `S3_NONCOMPACT_PROOF.md`.
