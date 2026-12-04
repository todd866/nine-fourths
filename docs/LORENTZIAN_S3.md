# The S³ Ternary Closure No-Go for Lorentzian Metric 3-Lie Algebras

Status: text proof attempt, not refereed, no Lean.

Revised 4 Dec 2026 after referee review (REVIEW_LORENTZIAN_S3.md).

**Words.** "2D" and "3D" name the **record domain** — the domain in which a field or flow is resolved and registered — never the whole system. Here the record domain is the round unit 3-sphere $S^3$ (dimension 3 belongs to the record, never to the whole). The field on $S^3$ is the record of a high-dimensional whole. The question below is whether that 3D record admits a faithful finite-dimensional model in a metric 3-Lie algebra whose ad-invariant metric has Lorentzian signature $(n,1)$.

**Verdict.** **PROVED-UNDER-HYPOTHESIS (N).** Hypothesis (N), stated in §3, is an auxiliary positive-definite $SO(4)$-invariant inner product on each finite-dimensional algebra, used as the norm in asymptotic consistency and $L^2$-faithfulness. The Lorentzian metric is a second tensor. It does not define that norm. Named inputs: the index-1 classification (I$_L$), Ling's list of simple real 3-Lie algebras (I$_S$), and the Euclidean $A_4$ classification (I$_1$) already used in `TERNARY_S3.md`. No priority claim is made.

The route through a binary closure of compact type does not run. Section 7 records where it stops. The no-go itself is the isotype argument of §6.

---

## 1. Sources

The three model-building papers are the ones named in the question. Their arXiv records match the attributions:

| arXiv | Authors | Title |
|---|---|---|
| 0805.1012 | Jaume Gomis, Giuseppe Milanesi, Jorge G. Russo | *Bagger-Lambert Theory for General Lie Algebras* |
| 0805.1087 | Sergio Benvenuti, Diego Rodríguez-Gómez, Erik Tonni, Herman Verlinde | *N=8 superconformal gauge theories and M2 branes* |
| 0805.1202 | Pei-Ming Ho, Yosuke Imamura, Yutaka Matsuo | *M2 to D2 revisited* |

Each constructs a 3-algebra whose underlying vector space is a Lie algebra direct-summed with a null plane, and uses that 3-algebra as the gauge 3-algebra of a Bagger–Lambert–Gustavsson Lagrangian.

The classification id in the question does not match: arXiv:0804.4116 is an unrelated paper (Langevine and Ducasse, a tracer driver for constraint logic programs). The classification paper is arXiv:0805.4363, checked against the arXiv API on 4 Dec 2026.

The classification of Lorentzian metric 3-Lie algebras is:

- Paul de Medeiros, José Figueroa-O'Farrill, Elena Méndez-Escobar, *Lorentzian Lie 3-algebras and their Bagger-Lambert moduli space*, arXiv:0805.4363. Their Theorem (labelled `th:lorentzian` in the source) classifies the indecomposable objects. The opening of their §3 records the orthogonal decomposition of a general Lorentzian algebra into one indecomposable Lorentzian factor and Euclidean factors.
- The same authors, *Metric Lie 3-algebras in Bagger-Lambert theory*, arXiv:0806.3242. This is the follow-up to arXiv:0805.4363, not a replacement for it: the structure theorem for arbitrary signature, by orthogonal sum and double extension, and the place where the three simple metric algebras are named. It identifies the unique simple Lorentzian 3-Lie algebra as the 4-dimensional algebra $S_{1,3}$, quoting W. X. Ling, *On the structure of $n$-Lie algebras*, PhD thesis, Siegen, 1993.

Two corrections to the parenthetical description in the question follow from those theorems, and are used as stated in (I$_L$) below.

1. In an **indecomposable** factor of Witt type, the Lie algebra is compact **semisimple**. A Euclidean (positive-definite) metric Lie algebra is reductive, so an abelian summand can appear before one splits off nondegenerate ideals. That abelian summand is central and nondegenerate, and the indecomposable decomposition cuts it off as a Euclidean line. The Witt factor that remains has no abelian summand.
2. Index 1 is not only Witt factors plus Euclidean pieces. An indecomposable Lorentzian factor is one of: a negative-definite line; the simple algebra $S_{1,3}$; or a Witt algebra $W(\mathfrak{g})$ on a compact semisimple $\mathfrak{g}$. Euclidean factors (positive lines and copies of $A_4$) may be summed with exactly one of these.

Gomis–Milanesi–Russo start from a Lie algebra with an invariant bilinear form and a null plane, not from a semisimple Lie algebra only. If the invariant form on that Lie algebra is indefinite, the resulting 3-algebra metric has index greater than 1, because the null plane already contributes one negative eigenvalue. Signature $(n,1)$ forces the form on the Lie algebra to be positive definite, which is the content of arXiv:0805.4363. Higher index is outside this note (§8).

The Euclidean ternary no-go is `TERNARY_S3.md`. The binary no-gos are `S3_NOGO_PROOF.md` (compact type) and `S3_NONCOMPACT_PROOF.md` (SO(4)-invariant norms). The matrix-model placement is `MATRIX_S3.md` §4. This note takes the Euclidean ternary theorem as closed and does not reopen it.

---

## 2. Index-1 metric 3-Lie algebras

A **real Filippov 3-Lie algebra** is a real vector space with a trilinear totally antisymmetric bracket satisfying the Fundamental Identity
\[
[a,b,[c,d,e]] = [[a,b,c],d,e] + [c,[a,b,d],e] + [c,d,[a,b,e]].
\]
A symmetric bilinear form $\langle\cdot,\cdot\rangle$ is **ad-invariant** when
\[
\langle[a,b,c],d\rangle + \langle c,[a,b,d]\rangle = 0.
\]
It is **metric** when it is nondegenerate. Its **index** is the number of negative eigenvalues. **Signature $(n,1)$** means index 1: $n$ positive eigenvalues and one negative eigenvalue. **Euclidean** means positive-definite.

The centre and the derived ideal are
\[
z(t) = \{w\in t:[w,x,y]=0\ \forall x,y\}, \qquad s(t)=[t,t,t].
\]
Both are characteristic: every algebra automorphism preserves them. A subspace $I$ is an **ideal** when $[I,t,t]\subseteq I$. It is **simple** when $[I,I,I]\ne 0$ and the only ideals of $I$ are $0$ and $I$.

### 2.1 The Witt algebra of a compact semisimple Lie algebra

Let $(\mathfrak{g},[\cdot,\cdot]_{\mathfrak{g}},\kappa)$ be a compact semisimple real Lie algebra with a positive-definite ad-invariant inner product $\kappa$. Set $W(\mathfrak{g})=\mathfrak{g}\oplus\mathbb{R}u\oplus\mathbb{R}v$ and
\begin{align*}
\langle x,y\rangle &= \kappa(x,y), &
\langle u,v\rangle &= 1, &
\langle u,u\rangle &= \langle v,v\rangle = \langle u,\mathfrak{g}\rangle = \langle v,\mathfrak{g}\rangle = 0,
\end{align*}
for $x,y\in\mathfrak{g}$. Define a trilinear bracket on pure arguments by
\begin{align*}
[u,x,y] &= [x,y]_{\mathfrak{g}}, \\
[x,y,z] &= -\kappa([x,y]_{\mathfrak{g}},z)\,v, \\
[v,\cdot,\cdot] &= 0,
\end{align*}
and extend by linearity and total antisymmetry. In particular $[u,v,\cdot]=0$, and $[x,y,u]=[u,x,y]$.

The plane $\operatorname{span}\{u,v\}$ has matrix $\bigl(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\bigr)$ in that basis, with eigenvalues $+1$ and $-1$ on $(u\pm v)/\sqrt{2}$. Together with positive-definite $\kappa$ on the orthogonal complement $\mathfrak{g}$, the metric on $W(\mathfrak{g})$ has signature $(\dim\mathfrak{g}+1,\,1)$.

**Lemma 2.1 (Centre and derived ideal of $W(\mathfrak{g})$).**
$z\bigl(W(\mathfrak{g})\bigr)=\mathbb{R}v$ and $s\bigl(W(\mathfrak{g})\bigr)=\mathfrak{g}\oplus\mathbb{R}v$. Hence $z\cap s=\mathbb{R}v$ and $W(\mathfrak{g})/(z+s)$ is one-dimensional, spanned by the class of $u$.

*Proof.* Semisimplicity gives $[\mathfrak{g},\mathfrak{g}]_{\mathfrak{g}}=\mathfrak{g}$ and $z(\mathfrak{g})=0$, and $\kappa$ is nondegenerate. Let $w=x+\alpha u+\beta v$. For $y,z\in\mathfrak{g}$,
\[
[w,y,z]=\alpha[y,z]_{\mathfrak{g}}-\kappa(x,[y,z]_{\mathfrak{g}})\,v.
\]
Vanishing for all $y,z$ forces $\alpha=0$, because the $\mathfrak{g}$-component is $\alpha[y,z]_{\mathfrak{g}}$ and $[\mathfrak{g},\mathfrak{g}]_{\mathfrak{g}}=\mathfrak{g}\ne 0$, and then $\kappa(x,\mathfrak{g})=0$, so $x=0$. Thus $w\in\mathbb{R}v$. Conversely $[v,\cdot,\cdot]=0$. This is the centre.

The identity $[u,x,y]=[x,y]_{\mathfrak{g}}$ shows $\mathfrak{g}\subseteq s(W)$. For the null direction: $[\mathfrak{g},\mathfrak{g}]_{\mathfrak{g}}=\mathfrak{g}$ and $\kappa$ is nondegenerate, so $\kappa([\mathfrak{g},\mathfrak{g}]_{\mathfrak{g}},\mathfrak{g})=\kappa(\mathfrak{g},\mathfrak{g})$ is onto $\mathbb{R}$ as the last slot varies, and $[x,y,z]=-\kappa([x,y]_{\mathfrak{g}},z)\,v$ shows $v\in s(W)$. Every bracket in the defining list lands in $\mathfrak{g}\oplus\mathbb{R}v$, so $s(W)=\mathfrak{g}\oplus\mathbb{R}v$. The sum $z+s=\mathfrak{g}\oplus\mathbb{R}v$ has codimension 1. $\blacksquare$

**Lemma 2.2 (Ad-invariance).** The metric of $W(\mathfrak{g})$ is ad-invariant.

*Proof.* Write $\Omega(a,b,c,d)=\langle[a,b,c],d\rangle$. It is enough, by linearity and the vanishing of every bracket with a slot equal to $v$, to test arguments in $\mathfrak{g}\cup\{u\}$. If two or more arguments equal $u$, both the bracket and $\Omega$ vanish. The remaining evaluations use ad-invariance and symmetry of $\kappa$, in the form $\kappa([x,y],z)=\kappa(x,[y,z])$.

- $[u,x,y]$ against $z\in\mathfrak{g}$: $\langle[u,x,y],z\rangle=\kappa([x,y],z)$ and $\langle y,[u,x,z]\rangle=\kappa(y,[x,z])=-\kappa([x,y],z)$.
- $[x,y,z]$ against $u$: $\langle[x,y,z],u\rangle=-\kappa([x,y],z)$ and $\langle z,[x,y,u]\rangle=\langle z,[x,y]_{\mathfrak{g}}\rangle=\kappa([x,y],z)$.
- $[x,y,z]$ against $w\in\mathfrak{g}$: both $[x,y,z]$ and $[x,y,w]$ lie along $v$, which is orthogonal to $\mathfrak{g}$.

The identity $\langle[a,b,c],d\rangle+\langle c,[a,b,d]\rangle=0$ follows in each case. $\blacksquare$

**Lemma 2.3 (Fundamental Identity).** $W(\mathfrak{g})$ is a Filippov 3-Lie algebra.

*Proof.* The bracket is totally antisymmetric by definition. If any of the five arguments in the Fundamental Identity equals $v$, every term contains a bracket with a slot $v$ and vanishes. So each argument may be taken in $\mathfrak{g}\cup\{u\}$. If $a=b=u$, every term contains a bracket with two leading $u$ slots and vanishes. The identity is skew in $(a,b)$, so the remaining cases have $a,b\in\mathfrak{g}$, or $a=u$ and $b\in\mathfrak{g}$. Write $[\cdot,\cdot]$ for $[\cdot,\cdot]_{\mathfrak{g}}$.

*All five in $\mathfrak{g}$.* The inner bracket $[c,d,e]$ lies along $v$, so the left side vanishes. Each right-hand term begins with a bracket of three elements of $\mathfrak{g}$, hence lies along $v$, and then brackets with $v$ to $0$.

*$a=u$ and $b,c,d,e\in\mathfrak{g}$.* The left side brackets $u$ against an element of $\mathbb{R}v$ and vanishes. The right side is
\[
[[b,c],d,e]+[c,[b,d],e]+[c,d,[b,e]]
= -\Bigl(\kappa([b,c],[d,e])+\kappa(c,[[b,d],e])+\kappa(c,[d,[b,e]])\Bigr)v.
\]
Ad-invariance rewrites the first summand as $-\kappa(c,[b,[d,e]])$. The coefficient of $\kappa(c,\cdot)$ is
\[
-[b,[d,e]]+[[b,d],e]+[d,[b,e]],
\]
which is zero by the Jacobi identity in $\mathfrak{g}$.

*$c=u$ and $a,b,d,e\in\mathfrak{g}$.* The left side is $[a,b,[d,e]]=-\kappa(a,[b,[d,e]])v=-\kappa([a,b],[d,e])v$. On the right, $[a,b,u]=[a,b]$, so the first term is $[[a,b],d,e]=-\kappa([a,b],[d,e])v$, while $[a,b,d]$ and $[a,b,e]$ lie along $v$ and the other two terms vanish.

*$d=u$ and $a,b,c,e\in\mathfrak{g}$.* Then $[c,u,e]=-[c,e]$, so the left side is $-[a,b,[c,e]]=\kappa([a,b],[c,e])v$. On the right, $[a,b,c]$ lies along $v$ and $[a,b,e]$ lies along $v$, so the first and third terms vanish, and the second is $[c,[a,b],e]=-\kappa(c,[[a,b],e])v$. Ad-invariance gives $-\kappa(c,[[a,b],e])=\kappa([a,b],[c,e])$.

*$e=u$ and $a,b,c,d\in\mathfrak{g}$.* Then $[c,d,u]=[c,d]$, so the left side is $[a,b,[c,d]]=-\kappa([a,b],[c,d])v$. The first two right-hand terms contain a bracket along $v$. The third is $[c,d,[a,b]]=-\kappa(c,[d,[a,b]])v=-\kappa([c,d],[a,b])v$, and $\kappa$ is symmetric.

*Two of $\{c,d,e\}$ equal $u$, and $a,b\in\mathfrak{g}$.* The inner bracket has two $u$ slots, so the left side vanishes. For $(c,d)=(u,u)$,
\[
[[a,b],u,e]+[u,[a,b],e]=-[[a,b],e]+[[a,b],e]=0,
\]
and the third term has two leading $u$ slots. For $(c,e)=(u,u)$, the middle term vanishes because $[a,b,d]$ lies along $v$, and
\[
[[a,b],d,u]+[u,d,[a,b]]=[[a,b],d]+[d,[a,b]]=0.
\]
For $(d,e)=(u,u)$, the first term has two $u$ slots, and $[c,[a,b],u]+[c,u,[a,b]]=[c,[a,b]]-[c,[a,b]]=0$.

*$a=u$, $b\in\mathfrak{g}$, and one of $\{c,d,e\}$ equal to $u$.* If $c=u$, the left side is $[b,[d,e]]$ and the right side is $[[b,d],e]+[d,[b,e]]$, equal by Jacobi; the term with $[u,b,u]$ vanishes. If $d=u$, the left side is $-[b,[c,e]]$ and the right side is $-[[b,c],e]-[c,[b,e]]$. If $e=u$, the left side is $[b,[c,d]]$ and the right side is $[[b,c],d]+[c,[b,d]]$.

*$a=u$ and at least two of $\{c,d,e\}$ equal to $u$.* The inner bracket has two $u$ slots, so the left side vanishes. Each right-hand term likewise contains a bracket with two $u$ slots.

These cases exhaust the basis. $\blacksquare$

A direct floating-point check of Lemmas 2.2 and 2.3, for $\mathfrak{g}=\mathfrak{su}(2)$ with $\kappa=\delta$ and the cross-product bracket, on 200 random 5-tuples, gave a maximum ad-invariance defect of $7.1\times 10^{-15}$ and a maximum Fundamental Identity defect of $1.2\times 10^{-14}$. The same run recovered $[u,e_1,e_2]=e_3$ and $[e_1,e_2,e_3]=-v$.

### 2.2 The simple Lorentzian algebra

**(I$_S$) (named input; Ling 1993, as stated in arXiv:0806.3242).** Every simple real 3-Lie algebra is isomorphic to a 4-dimensional algebra with basis $(b_i)_{1\le i\le 4}$ and
\[
[b_1,\ldots,\widehat{b_i},\ldots,b_4]=(-1)^i\varepsilon_i\,b_i,
\]
where each $\varepsilon_i$ is a sign. Such an algebra admits an invariant diagonal metric with entries proportional to $(\varepsilon_i)$. Up to homothety there are three metric algebras: $S_{0,4}$ (signs $++++$), $S_{1,3}$ (signs $-+++$), and $S_{2,2}$ (signs $--++$), in the notation of arXiv:0806.3242. In the signature convention of this note, $S_{1,3}$ has signature $(3,1)$.

**Lemma 2.4 ($S_{1,3}$ equals its derived ideal and has zero centre).** For the signs $\varepsilon=(-,+,+,+)$,
\begin{align*}
[b_1,b_2,b_3]&=b_4, &
[b_1,b_2,b_4]&=-b_3, &
[b_1,b_3,b_4]&=b_2, &
[b_2,b_3,b_4]&=b_1.
\end{align*}
Hence $s(S_{1,3})=S_{1,3}$ and $z(S_{1,3})=0$.

*Proof.* The four identities are the general formula of (I$_S$) at each omitted index, so each basis vector lies in the derived ideal and $s(S_{1,3})=S_{1,3}$. For the centre, let $c=\sum_i\alpha_i b_i$. The cyclic permutations of the listed brackets are even, so $[b_4,b_2,b_3]=[b_2,b_3,b_4]=b_1$, $[b_3,b_1,b_2]=[b_1,b_2,b_3]=b_4$ and $[b_4,b_1,b_2]=[b_1,b_2,b_4]=-b_3$. Single transpositions then give $[b_2,b_1,b_4]=-[b_1,b_2,b_4]=b_3$ and $[b_3,b_1,b_4]=-[b_1,b_3,b_4]=-b_2$. Brackets with a repeated slot vanish, and therefore
\begin{align*}
[c,b_2,b_3] &= \alpha_1[b_1,b_2,b_3]+\alpha_4[b_4,b_2,b_3] = \alpha_1 b_4+\alpha_4 b_1, \\
[c,b_1,b_2] &= \alpha_3[b_3,b_1,b_2]+\alpha_4[b_4,b_1,b_2] = \alpha_3 b_4-\alpha_4 b_3, \\
[c,b_1,b_4] &= \alpha_2[b_2,b_1,b_4]+\alpha_3[b_3,b_1,b_4] = \alpha_2 b_3-\alpha_3 b_2.
\end{align*}
The first vanishing forces $\alpha_1=\alpha_4=0$, the second then forces $\alpha_3=0$, and the third forces $\alpha_2=0$. $\blacksquare$

As abstract 3-Lie algebras, $S_{0,4}$ is the Euclidean algebra $A_4$ of `TERNARY_S3.md` §1.3, up to the overall scale fixed there by $\varepsilon_{1234}=+1$. The Lorentzian algebra $S_{1,3}$ is the same dimension with a different invariant metric. The argument below uses dimension, simplicity, and the absence of a centre. It does not identify $S_{1,3}$ with $A_4$ by a metric-free isomorphism.

### 2.3 The decomposition

**(I$_1$) (named input; Papadopoulos, arXiv:0804.2662; Gauntlett–Gutowski, arXiv:0804.3078; proved in the form used here as the input of `TERNARY_S3.md` §1.4).** Every simple finite-dimensional real Filippov 3-Lie algebra with a positive-definite ad-invariant inner product is isomorphic to $A_4$, and in particular has dimension 4.

**(I$_L$) (named input; de Medeiros–Figueroa-O'Farrill–Méndez-Escobar, arXiv:0805.4363, §3 and Theorem `th:lorentzian`, together with (I$_S$) and (I$_1$)).** Let $t$ be a finite-dimensional real 3-Lie algebra with a nondegenerate ad-invariant metric of index 1. Then $t$ is an orthogonal direct sum of ideals
\[
t = L \oplus E, \qquad [L,E,t]=0,
\]
where $E$ carries a positive-definite ad-invariant metric, and $L$ is exactly one of the following:

- **(L1)** a negative-definite line, with zero bracket;
- **(L2)** $S_{1,3}$;
- **(L3)** $W(\mathfrak{g})$ for a compact semisimple Lie algebra $\mathfrak{g}$ with positive-definite ad-invariant metric $\kappa$, with the bracket and metric of §2.1.

Furthermore $E\cong \mathbb{R}^r\oplus A_4^{\oplus m}$ as a Euclidean metric 3-Lie algebra, for some $r,m\ge 0$. In type (L3), $\mathfrak{g}$ is semisimple, so $z(\mathfrak{g})=0$ and $[\mathfrak{g},\mathfrak{g}]_{\mathfrak{g}}=\mathfrak{g}$.

The Euclidean summand may be zero. The negative line in (L1) is the indecomposable Lorentzian factor; its orthogonal complement is Euclidean. Types (L1)–(L3) are mutually exclusive because an index-1 metric has a single negative eigenvalue, and each of (L2) and (L3) already uses it.

**Lemma 2.5 (Characteristic subspaces).** Let $t=L\oplus E$ be as in (I$_L$), and write $I$ for the sum of the simple ideals of $t$. The subspace $I$ is characteristic. Algebraically:

1. In types (L1) and (L2), $s(t)=I$ and $z(t)\cap s(t)=0$. In type (L1), $I$ is the $A_4$-sum of $E$. In type (L2), $I=S_{1,3}\oplus A_4^{\oplus m}$. In type (L3), $I$ is the $A_4$-sum of $E$.
2. In type (L3), $z(t)=z(E)\oplus\mathbb{R}v$, $s(t)=I\oplus\mathfrak{g}\oplus\mathbb{R}v$ with $I=s(E)$, and $z(t)\cap s(t)=\mathbb{R}v$. The subspace
   \[
   m := \{y\in s(t):[y,s(t),s(t)]\subseteq\mathbb{R}v\}
   \]
   equals $\mathfrak{g}\oplus\mathbb{R}v$ and is characteristic. The quotient $t/\bigl(z(t)+s(t)\bigr)$ is spanned by the class of $u$.

*Proof.* Positive-definiteness on $E$ gives $z(E)\cap s(E)=0$. Indeed ad-invariance and nondegeneracy give $s(E)^\perp=z(E)$ inside $E$ by the same cancellation as in `TERNARY_S3.md` Lemma 1.2(2), and a positive-definite form has $s(E)\cap s(E)^\perp=0$.

Cross-brackets between $L$ and $E$ vanish, so centres and derived ideals add. Type (L1): $L$ is central and $s(t)=s(E)=I$. Type (L2): Lemma 2.4 gives $s(S_{1,3})=S_{1,3}$ and $z(S_{1,3})=0$, so $s(t)=S_{1,3}\oplus s(E)$ and the intersection with the centre is zero. Type (L3): Lemma 2.1 gives the stated formulae for $z$ and $s$, and $z(E)\cap s(E)=0$ leaves $\mathbb{R}v$ as the intersection.

For $m$ in type (L3), take $y=e+x+\beta v$ with $e\in s(E)$ and $x\in\mathfrak{g}$. Brackets of $x$ and of $v$ against $s(t)$ land in $\mathbb{R}v$. Brackets of $e$ against $s(E)$ land in $s(E)$. The sum $s(E)$ is centreless, being a sum of copies of $A_4$, so $e\ne 0$ produces some $[e,x',y']\in s(E)\setminus\{0\}$, and $s(E)\cap\mathbb{R}v=0$. Thus $m=\mathfrak{g}\oplus\mathbb{R}v$. The subspace $m$ is characteristic because its definition uses only $s(t)$ and $\mathbb{R}v=z(t)\cap s(t)$. The codimension statement is Lemma 2.1 together with $E=z(E)\oplus s(E)$. $\blacksquare$

---

## 3. Closures, and why the Lorentzian metric is not the norm

Let $S^3\subset\mathbb{R}^4$ be the round unit sphere, with Riemannian volume $dV$ normalised so that $\operatorname{Vol}(S^3)=2\pi^2$, and $\langle f,g\rangle_{L^2}=\int_{S^3}fg\,dV$. The **Nambu bracket** is defined by $df\wedge dg\wedge dh=\{f,g,h\}\,dV$. The $SO(4)$-action is $(k\cdot f)(x)=f(k^{-1}x)$. Write $C^\infty(S^3)_{\mathrm{fin}}$ for the $SO(4)$-finite smooth functions, and $C^\infty_0$ for the mean-zero subspace. Both are $SO(4)$-invariant 3-Lie subalgebras of the Nambu bracket, the $L^2$ metric is positive-definite and ad-invariant, and $SO(4)$ acts by automorphisms. All four statements are `TERNARY_S3.md` Proposition 0.1, proved there from Stokes' theorem and $\Omega^4(S^3)=0$.

The symbol $\|f\|_{L^2}$ always means the positive square root of $\langle f,f\rangle_{L^2}$.

**The Lorentzian quadratic form does not provide an $L^2$-faithfulness hypothesis.** On a space of signature $(n,1)$ the square $\langle\xi,\xi\rangle$ takes negative values, and it vanishes on a cone of nonzero null vectors. The Euclidean limit $\|p_N f\|_N\to\|f\|_{L^2}$ used the positive square root of an ad-invariant inner product. That root is not real on the negative set, and it is zero on nonzero null vectors, so the same sentence is not a norm-convergence statement. Replacing it by $\langle p_N f,p_N f\rangle\to\|f\|_{L^2}^2$ still does not control null errors: a sequence of nonzero null vectors has quadratic form zero.

Hypothesis (N) replaces that sentence. It is the same repair `S3_NONCOMPACT_PROOF.md` §0.1 uses when an algebra no longer carries a positive ad-invariant metric, stated here for 3-Lie algebras whose ad-invariant metric is indefinite.

**Hypothesis (N).** Each algebra $t_N$ carries a positive-definite inner product $(\cdot,\cdot)_N$, the group $SO(4)$ acts on $t_N$ by linear isometries of $(\cdot,\cdot)_N$, and the symbol $\|\cdot\|_N$ in the two limits below is the norm of $(\cdot,\cdot)_N$. No relation between $(\cdot,\cdot)_N$ and the Lorentzian metric is required. In particular $SO(4)$ is not required to preserve the Lorentzian metric.

An equivalent packaging, with the same proof, is a uniform operator bound $\sup_{N,k}\|\rho_N(k)\|_{\mathrm{op}}<\infty$ on whatever positive norms the limits are written in. Averaging over Haar measure then produces invariant norms for which the limits survive, exactly as in `S3_NONCOMPACT_PROOF.md` §0.1. The constant in that comparison is not bounded by equivariance alone. Hypothesis (N) names the invariant norm directly.

**Definition 3.1.** A **Lorentzian ternary closure family** on $X$, where $X$ is $C^\infty(S^3)$ or $C^\infty_0(S^3)$, is a sequence of finite-dimensional real Filippov 3-Lie algebras $(t_N,[\cdot,\cdot,\cdot]_N)$, each carrying an ad-invariant metric of signature $(\dim t_N-1,\,1)$ and a norm $\|\cdot\|_N$ as in (N), together with linear maps $p_N:X_{\mathrm{fin}}\to t_N$, such that:

1. **Equivariance.** $SO(4)$ acts on $t_N$ by 3-Lie automorphisms which are isometries of $(\cdot,\cdot)_N$, and $p_N(k\cdot f)=\rho_N(k)\,p_N(f)$.
2. **Surjectivity.** $p_N(X_{\mathrm{fin}})=t_N$.
3. **Asymptotic ternary consistency.** For every fixed triple $f,g,h\in X_{\mathrm{fin}}$,
   \[
   \|p_N(\{f,g,h\})-[p_N f,p_N g,p_N h]_N\|_N\to 0.
   \]
4. **$L^2$-faithfulness.** For every fixed $f\in X_{\mathrm{fin}}$, $\|p_N f\|_N\to\|f\|_{L^2}$.

**Theorem 3.2.** Under (I$_L$), (I$_S$) and (I$_1$), neither $C^\infty(S^3)$ nor $C^\infty_0(S^3)$ admits a Lorentzian ternary closure family.

The single bracket word in hypothesis 3 is the one that enters the proof. Faithfulness is used as $\liminf_N\|p_N f\|_N>0$ whenever $\|f\|_{L^2}>0$.

---

## 4. Record content

Let $\mathcal{H}_k$ be the space of restrictions to $S^3$ of harmonic homogeneous polynomials on $\mathbb{R}^4$ of degree $k$. The binomial count
\[
\dim\mathcal{H}_k=\binom{k+3}{3}-\binom{k+1}{3}=(k+1)^2
\]
gives $\dim\mathcal{H}_0=1$, $\dim\mathcal{H}_1=4$, $\dim\mathcal{H}_2=9$.

**(I$_R$) (proved in `TERNARY_S3.md` Proposition 1.1).** $C^\infty(S^3)_{\mathrm{fin}}=\bigoplus_{k\ge 0}\mathcal{H}_k$ and $C^\infty_0(S^3)_{\mathrm{fin}}=\bigoplus_{k\ge 1}\mathcal{H}_k$, each $\mathcal{H}_k$ is a real-irreducible $SO(4)$-module, the summands for distinct $k$ are pairwise non-isomorphic, and each occurs with multiplicity one. Complexified, $\mathcal{H}_k\otimes\mathbb{C}\cong V_{k/2,k/2}$.

This is the content of the **record**. It is the spherical-harmonic decomposition of functions on the 3-dimensional record domain. It is not a decomposition of a high-dimensional whole, and it is not the content of $\mathrm{SVect}(S^3)$. The binary no-go uses the types $V_{a,b}$ with $|a-b|=1$ (`S3_NOGO_PROOF.md` Proposition 1). Those types do not appear here.

**Lemma 4.1 (Multiplicity one on $t_N$).** For a family as in Definition 3.1, each $\rho_N:SO(4)\to GL(t_N)$ is smooth, and
\[
t_N=\bigoplus_{k\in S_N}M_{N,k}, \qquad M_{N,k}:=p_N(\mathcal{H}_k)\cong\mathcal{H}_k,
\]
for a finite set $S_N$ of degrees, contained in $\{k\ge 1\}$ when $X=C^\infty_0(S^3)$. Every $\mathcal{H}_k$ occurs at most once. Distinct isotypes are orthogonal for $(\cdot,\cdot)_N$.

*Proof.* Surjectivity and finite dimensionality produce a finite $SO(4)$-invariant polynomial subspace $W_N\subset X_{\mathrm{fin}}$ mapped onto $t_N$. A linear right inverse $\iota_N$ satisfies $\rho_N(k)v=p_N(k\cdot\iota_N v)$. The action on $W_N$ is polynomial, so $\rho_N$ is smooth. The kernel of $p_N$ on $W_N$ is a submodule of a multiplicity-free sum of pairwise non-isomorphic irreducibles, hence is a partial sum of them, and the image is the complementary partial sum. An invariant positive-definite inner product makes the isotypic projector an average of the $\rho_N(k)$, hence self-adjoint, so distinct isotypes are orthogonal. $\blacksquare$

**Lemma 4.2 (Continuous characters of $SO(4)$ are trivial).** A continuous homomorphism $SO(4)\to\mathbb{R}^\times$ is trivial.

*Proof.* $SO(4)$ is compact and connected, so the image is a compact connected subgroup of $\mathbb{R}^\times$, hence a compact subgroup of $\mathbb{R}_{>0}$. If $\lambda>0$ and $\lambda\ne 1$, the powers $\lambda^n$ are unbounded. The only possibility is the identity character. $\blacksquare$

**Lemma 4.3 (A 4-dimensional submodule is $\mathcal{H}_1$).** The only dimension $(k+1)^2$ which equals 4 is $k=1$, and no sum of two or more such dimensions equals 4. An $SO(4)$-invariant 4-dimensional subspace of $t_N$ is a copy of $\mathcal{H}_1$.

---

## 5. How $SO(4)$ acts on $\mathbb{R}u\oplus\mathbb{R}v\oplus\mathfrak{g}$

Throughout this section, $t_N$ is one algebra in a Lorentzian ternary closure family, written $t$ for short, with structural data as in Lemma 2.5. The group acts by 3-Lie automorphisms, continuously.

**Lemma 5.1 (The null line, when it exists).** In type (L3), $n:=z(t)\cap s(t)=\mathbb{R}v$ is pointwise fixed by $SO(4)$. It is the whole trivial isotypic component of $t$. Consequently:

1. If $X=C^\infty_0(S^3)$, no such $t$ exists. Type (L3) is impossible at every $N$, before any limit.
2. If $X=C^\infty(S^3)$, the trivial isotypic component equals $p(\mathcal{H}_0)=\mathbb{R}v$.

*Proof.* Lemma 2.5 gives $n=\mathbb{R}v$, characteristic, so $SO(4)$ acts on it by a continuous character (Lemma 4.1). Lemma 4.2 forces the character to be trivial, and every vector of $n$ is fixed. A nonzero fixed vector is a trivial subrepresentation. Lemma 4.1 says the trivial representation occurs in $t$ at most as often as it occurs in $X_{\mathrm{fin}}$. Mean-zero functions have no $\mathcal{H}_0$, so a surjective equivariant image cannot contain $v$. On all smooth functions the trivial isotypic component has dimension at most 1, hence equals $\mathbb{R}v$, and surjectivity puts it in the image of $\mathcal{H}_0$. $\blacksquare$

**Lemma 5.2 (No equivariant surjection onto type (L3)).** There is no equivariant linear surjection from $C^\infty(S^3)_{\mathrm{fin}}$ or from $C^\infty_0(S^3)_{\mathrm{fin}}$ onto an algebra of type (L3).

*Proof.* Suppose there is such a surjection onto an algebra $t$ of type (L3). Then $\mathbb{R}v = z(t)\cap s(t)$ is characteristic of dimension 1, so $SO(4)$ acts on it by a continuous character. Lemma 4.2 forces the character to be trivial, and $v$ is fixed pointwise. The quotient line $t/(z+s)$ is characteristic of dimension 1, so the same lemma makes the action on it trivial. A continuous finite-dimensional representation of the compact group $SO(4)$ is completely reducible, so the quotient splits off as a pointwise-fixed line $L$ with $L\cap(z+s) = 0$. Then $\operatorname{span}\{L,v\}$ is a 2-dimensional trivial subrepresentation.

Lemma 4.1 allows the trivial isotype of an equivariant image of $C^\infty(S^3)_{\mathrm{fin}}$ at most once, and of $C^\infty_0(S^3)_{\mathrm{fin}}$ not at all. Lemma 5.1 already records the second of those. For the full function space the same two lemmas produce the first trivial line $\mathbb{R}v$. In every splitting the fixed complement of $z+s$ may be called $u$, and that $u$ is fixed, so the splitting produces a second trivial line. That contradicts Lemma 4.1. $\blacksquare$

A type (L3) algebra is therefore not an equivariant image of either function space. The sentence that no choice of representative $u$ is fixed describes an extension class that compactness kills. The quotient $\mathfrak{g}\cong m/\mathbb{R}v$, with $m=\mathfrak{g}\oplus\mathbb{R}v$, remains the characteristic quotient of Lemma 2.5. Section 7 records the induced Lie bracket on that quotient for an algebra the surjection never reaches.

Types (L1) and (L2) have no Witt plane. In type (L1) the negative line is central and the bracket lives on the Euclidean summand. In type (L2) the negative eigenvalue sits inside the simple ideal $S_{1,3}$, which has zero centre.

**Lemma 5.3 (Simple ideals are individually invariant, and at most one exists).** Each simple ideal of $t$ is $SO(4)$-invariant. There is at most one, and if it exists it equals the $\mathcal{H}_1$-isotypic component.

*Proof.* An automorphism permutes the simple ideals of a direct sum of simple ideals with vanishing cross-brackets: the argument is `TERNARY_S3.md` Lemma 4.1, which is purely algebraic and is reproduced in one line. If $J$ is a simple ideal of $s(t)=I_1\oplus\cdots\oplus I_m$ with $[I_i,I_j,s]=0$ for $i\ne j$, then $J=[J,J,J]$ meets some $[J,I_i,s]\subseteq J\cap I_i$ nontrivially, so simplicity forces $J=I_i$. Thus $\rho$ determines a homomorphism $SO(4)\to S_m$. The set of automorphisms carrying $I_i$ onto $I_j$ is closed, being cut out by linear equations, and these sets partition a neighbourhood of the identity in the image, so the homomorphism is continuous for the discrete topology on $S_m$. Connectedness of $SO(4)$ forces it to be trivial. Each simple ideal is invariant. By (I$_1$) and (I$_S$) each has dimension 4, so Lemma 4.3 makes it a copy of $\mathcal{H}_1$. Lemma 4.1 allows only one such copy. $\blacksquare$

**$S_{1,3}$ cannot be the $\mathcal{H}_1$ ideal.** The only $SO(4)$-equivariant totally skew 3-bracket on the 4-dimensional vector representation is a scalar multiple of the volume bracket: the space of $\mathfrak{so}(4)$-invariant brackets has dimension 1, and the Nambu identity $\{x_1,x_2,x_3\}=-x_4$ lies on that line. The invariant metric of that bracket is definite. The invariant metric of the structure constants in Lemma 2.4 is indefinite, and it is the only one up to scale. An action of $SO(4)$ on $S_{1,3}$ equivalent to $\mathcal{H}_1$ would transport the bracket onto the volume line and exhibit a 3-algebra isomorphism with $A_4$. Against the Euclidean Hodge star the four structure constants of Lemma 2.4 scale by $+1,+1,+1,-1$, not by one constant, and a change of basis cannot create a definite invariant metric when the invariant-metric space is the indefinite line. Type (L2) is therefore empty as an equivariant image. Seat S’s degree-2 estimate would also kill type (L2) if the action existed. The case is already empty.

---

## 6. Where the record sits

Two Nambu identities are used. Both are evaluations of the ambient formula proved in `TERNARY_S3.md` Lemma 2.1: for polynomials $F,G,H$ on $\mathbb{R}^4$ with restrictions $f,g,h$,
\[
\{f,g,h\}(x)=\det\begin{pmatrix}x\\\nabla F(x)\\\nabla G(x)\\\nabla H(x)\end{pmatrix}, \qquad x\in S^3.
\]
(The sign is the one obtained by moving the position row from the last place to the first, an odd permutation, against $dV=j^*\iota_R(dx_1\wedge dx_2\wedge dx_3\wedge dx_4)$.)

**Lemma 6.1 (Two triples).**
\[
\{x_1,x_2,x_3\}=-x_4, \qquad \{x_1 x_2,\,x_3,\,x_4\}=x_1^2-x_2^2.
\]
The function $x_1^2-x_2^2$ lies in $\mathcal{H}_2$ and is not identically zero. The coordinate functions lie in $\mathcal{H}_1$. In particular $\|x_4\|_{L^2}>0$ and $\|x_1^2-x_2^2\|_{L^2}>0$.

*Proof.* The gradients of $x_1,x_2,x_3$ are the first three standard basis vectors, and the determinant is the cofactor expansion $\sum_d x_d\varepsilon_{d123}=-x_4$ along $\varepsilon_{1234}=+1$. The gradient of $x_1 x_2$ is $(x_2,x_1,0,0)$. Expanding the resulting determinant on the last two rows, which are $(0,0,1,0)$ and $(0,0,0,1)$, leaves $(x_1\partial_2-x_2\partial_1)(x_1 x_2)=x_1^2-x_2^2$. This polynomial is harmonic and homogeneous of degree 2, and it is not the zero function, so its $L^2$ norm is positive. The same holds for $x_4$. $\blacksquare$

A direct evaluation of the determinant at the point $(0.3,-0.4,0.5,\sqrt{0.5})$ reproduces both identities to machine precision. The Gamma formula of `TERNARY_S3.md` Lemma 2.2 gives the exact squares $\|x_4\|_{L^2}^2=\pi^2/2$ and $\|x_1^2-x_2^2\|_{L^2}^2=\pi^2/3$. Positivity is all the proof uses.

**Lemma 6.2 (Positive-degree modes have no $u$-component).** In type (L3), for every $k\ge 1$, $p(\mathcal{H}_k)$ lies in $z(t)+s(t)=E\oplus\mathfrak{g}\oplus\mathbb{R}v$. The coefficient of $u$ is zero.

*Proof.* The quotient line $t/(z+s)$ is characteristic of dimension 1, so Lemma 4.2 makes the action on it trivial. The quotient map is an equivariant map to that trivial line. For $k\ge 1$, $\operatorname{Hom}_{SO(4)}(\mathcal{H}_k,\mathbb{R})=0$. $\blacksquare$

**Lemma 6.3 (Brackets inside $z+s$).** In type (L3), if $\xi,\eta,\zeta\in z+s$, then
\[
[\xi,\eta,\zeta]\in I\oplus\mathbb{R}v.
\]
If in addition $\xi,\eta,\zeta\in m=\mathfrak{g}\oplus\mathbb{R}v$, then $[\xi,\eta,\zeta]\in\mathbb{R}v$.

*Proof.* An element of $z+s$ has the form $e+x+\beta v$ with $e\in E$ and $x\in\mathfrak{g}$. The vector $v$ is central, cross-brackets between $E$ and $W(\mathfrak{g})$ vanish, and there is no $u$ component, so the bracket is $[e_1,e_2,e_3]_E+[x_1,x_2,x_3]$. The first summand lies in $I=s(E)$. The second is $-\kappa([x_1,x_2]_{\mathfrak{g}},x_3)\,v$. Restricting to $m$ kills the $E$ summand. $\blacksquare$

**Lemma 6.4 ($\mathcal{H}_1$ is not central for large $N$).** For all sufficiently large $N$, $p_N|_{\mathcal{H}_1}$ is injective and $p_N(\mathcal{H}_1)\not\subseteq z(t_N)$.

*Proof.* Faithfulness gives $\|p_N(x_1)\|_N\to\|x_1\|_{L^2}>0$, so $p_N(x_1)\ne 0$ for large $N$. The kernel on $\mathcal{H}_1$ is a proper submodule of an irreducible module, hence zero. If the image lay in the centre, $[p_N x_1,p_N x_2,p_N x_3]_N=0$. Consistency and Lemma 6.1 would force $\|p_N(x_4)\|_N\to 0$, contradicting faithfulness. $\blacksquare$

**Lemma 6.5 (The two seats for $\mathcal{H}_1$).** For all sufficiently large $N$, exactly one of the following holds.

- **(Seat S.)** $t_N$ has a unique simple ideal $I_N$, necessarily the $\mathcal{H}_1$-isotypic component, and $p_N(\mathcal{H}_1)=I_N$.
- **(Seat W.)** $t_N$ has no simple ideal. Then $t_N$ is of type (L3) with $E$ abelian, $p_N(\mathcal{H}_1)\subseteq m_N=\mathfrak{g}_N\oplus\mathbb{R}v$, and the $\mathcal{H}_1$-isotypic component is orthogonal to $\mathbb{R}v$.

Seat W does not occur in a closure family: Lemma 5.2 gives no equivariant surjection onto a type (L3) algebra. The branch below is a computation about an algebra the surjection never reaches.

*Proof.* By Lemma 5.3 there is at most one simple ideal, and if it exists it equals the $\mathcal{H}_1$-isotypic component of $t_N$. Lemma 6.4 gives an injective equivariant map on $\mathcal{H}_1$ for large $N$, so that image is a submodule isomorphic to $\mathcal{H}_1$. It must equal the unique such submodule. This is seat S.

Types (L1) and (L2) have no other seat. In those types $s(t)$ is the sum of the simple ideals (Lemma 2.5). Absence of a simple ideal means $s(t_N)=0$, hence $t_N=z(t_N)$, which Lemma 6.4 forbids for large $N$. Type (L2) always has the simple ideal $S_{1,3}$. That ideal cannot be $\mathcal{H}_1$, so type (L2) does not arise as an equivariant image.

In type (L3) with no simple ideal, $I=0$ and $E=z(E)$ is central, so Lemma 6.2 puts $p_N(\mathcal{H}_1)$ inside $z+s=z(E)\oplus m$. Let $U$ be an $SO(4)$-invariant complement of $\mathbb{R}v$ in the invariant subspace $z+m$. Then $z+m=U\oplus\mathbb{R}v$. The summand $\mathbb{R}v$ is the whole trivial isotypic component (Lemma 5.1), and $\mathcal{H}_1$ has none, so $p_N(\mathcal{H}_1)\subseteq U$. The intersections $z_U:=U\cap z$ and $C_U:=U\cap m$ are invariant, intersect only at $0$, and span $U$, because
\[
\dim U=\dim(z+m)-1=\bigl(\dim z-1\bigr)+\bigl(\dim m-1\bigr).
\]
The two projections of $p_N(\mathcal{H}_1)\cong\mathcal{H}_1$ onto $z_U$ and onto $C_U$ are equivariant, so each is zero or injective. Both injective would yield two submodules isomorphic to $\mathcal{H}_1$, one inside $z$ and one inside $m$, with zero intersection, contradicting multiplicity one. The projection onto $C_U$ cannot be the zero map, for then $p_N(\mathcal{H}_1)\subseteq z$, which Lemma 6.4 forbids. Therefore the projection onto $z_U$ is zero and $p_N(\mathcal{H}_1)\subseteq C_U\subseteq m$. Orthogonality of this $\mathcal{H}_1$ summand to $\mathbb{R}v$ is Lemma 4.1. $\blacksquare$

**Proof of Theorem 3.2.** Suppose a Lorentzian ternary closure family exists.

If the algebra is ever of type (L3) and $X=C^\infty_0(S^3)$, Lemma 5.1 is already a contradiction at that single $N$.

Now take $N$ large enough for Lemmas 6.4 and 6.5, on either domain.

*Seat S.* Let $f=x_1 x_2\in\mathcal{H}_2$ and $w=\{f,x_3,x_4\}=x_1^2-x_2^2\in\mathcal{H}_2$, as in Lemma 6.1. The image $p_N(\mathcal{H}_1)=I_N$ is the unique simple ideal. The projection of $p_N(f)$ onto $I_N$ is an equivariant map $\mathcal{H}_2\to\mathcal{H}_1$, hence zero. In types (L1) and (L2) the complement of $I_N$ in $t_N$ is central, so $[p_N f, p_N x_3, p_N x_4]_N=0$. In type (L3) the same projection statement and Lemma 6.2 put $p_N(f)$ in $z+s$ with zero component along $I_N$, and Lemma 6.3 together with the vanishing of cross-brackets puts the bracket in $I_N$ only through that component, which is zero. In all three types the finite bracket vanishes. Consistency gives $\|p_N(w)\|_N\to 0$. Faithfulness gives $\|p_N(w)\|_N\to\|w\|_{L^2}>0$.

*Seat W.* This seat is empty by Lemma 5.2. The estimate is a computation about an algebra the surjection never reaches; a Witt factor does not send $\{x_1,x_2,x_3\}=-x_4$ onto the null line. Lemma 6.3 gives $[p_N x_1,p_N x_2,p_N x_3]_N\in\mathbb{R}v$. Lemma 6.1 and equivariance put $p_N(-x_4)$ in the $\mathcal{H}_1$-isotypic component, which is orthogonal to $\mathbb{R}v$. Therefore
\begin{align*}
\|p_N(-x_4)-[p_N x_1,p_N x_2,p_N x_3]_N\|_N^2
&= \|p_N(x_4)\|_N^2 + \|\beta_N v\|_N^2 \\
&\ge \|p_N(x_4)\|_N^2.
\end{align*}
The right-hand side tends to $\|x_4\|_{L^2}^2>0$, so the consistency error does not tend to $0$.

Both seats contradict Definition 3.1. $\blacksquare$

The two seats exhaust (I$_L$). Seat S is the mechanism of `TERNARY_S3.md`: a simple factor in an equivariant image is $A_4$ on $\mathcal{H}_1$, and every other record mode lands in a centre where that degree-2 triple brackets to zero. $S_{1,3}$ cannot be the $\mathcal{H}_1$ ideal. Seat W is a computation about a Witt factor the surjection never reaches. A Witt factor does not receive the record, and it does not send $\{x_1,x_2,x_3\}=-x_4$ onto the null line. Were the seat nonempty, $\dim\mathfrak{g}$ would be unbounded by the binary estimate 248, which does not apply to this content (§7).

---

## 7. The induced bracket on $\mathfrak{g}$, and why the binary no-go is not the engine

Let $t$ be of type (L3). Choose any $u_*\in t$ whose class spans $t/(z+s)$, normalised so that the class is the class of the Witt vector $u$. For $x,y\in m=\mathfrak{g}\oplus\mathbb{R}v$ define
\[
B(x,y) := [u_*,x,y] \bmod \mathbb{R}v \in m/\mathbb{R}v\cong\mathfrak{g}.
\]

**Lemma 7.1 ($B$ is the Lie bracket of $\mathfrak{g}$, and $SO(4)$ acts by automorphisms of $B$).** $B$ is independent of the choice of $u_*$ in its coset and of the choice of lifts of its arguments through $\mathbb{R}v$. Under the isomorphism $m/\mathbb{R}v\cong\mathfrak{g}$ one has $B(x,y)=[x,y]_{\mathfrak{g}}$. Every $\rho(k)$ preserves $m$ and $\mathbb{R}v$, and the induced operators on $\mathfrak{g}$ are Lie automorphisms of $B$.

*Proof.* Adding a multiple of $v$ to $x$ or $y$ does nothing because $v$ is central. Adding an element of $z+s=E\oplus\mathfrak{g}\oplus\mathbb{R}v$ to $u_*$ contributes, against two elements of $m$, either a cross-bracket with $E$ (zero), a bracket of three elements of $\mathfrak{g}$ (values in $\mathbb{R}v$), or a bracket with $v$ (zero). Modulo $\mathbb{R}v$ only the Witt component of $u_*$ survives, and $[u,x,y]=[x,y]_{\mathfrak{g}}$.

Characteristic subspaces are invariant, so $\rho(k)$ acts on $m/\mathbb{R}v$. The line $t/(z+s)$ is characteristic of dimension 1 (Lemma 2.5), so $\rho(k)$ acts on it by a continuous character, trivial by Lemma 4.2. Hence $\rho(k)u_*=u_*+\zeta_k$ with $\zeta_k\in z+s$. Therefore
\[
\rho(k)[u_*,x,y]=[\rho(k)u_*,\rho(k)x,\rho(k)y]
\]
reduces modulo $\mathbb{R}v$ to $B(\rho(k)x,\rho(k)y)$, which is the automorphism identity. $\blacksquare$

The bracket $B$ is the Lie bracket of a compact-type Lie algebra: $\kappa$ is a positive-definite ad-invariant inner product on $\mathfrak{g}$.

**Proposition 7.2 (Record modes do not probe $B$).** Let $f,g,h\in\bigoplus_{k\ge 1}\mathcal{H}_k$. Lemma 6.2 puts $p(f),p(g),p(h)$ in $z+s$, and Lemma 6.3 puts their 3-bracket in $I\oplus\mathbb{R}v$. The summand $I$ intersects $m$ at $0$, and $\mathbb{R}v$ is zero in the quotient $m/\mathbb{R}v$. The class of $[p(f),p(g),p(h)]$ in $\mathfrak{g}$ is therefore $0$. Asymptotic consistency of this triple constrains the $I\oplus\mathbb{R}v$ component of the 3-bracket. The value $B(p(f),p(g))=[u_*,p(f),p(g)]\bmod\mathbb{R}v$ is invisible to it.

The constant mode does not repair this. On $C^\infty(S^3)$ one has $p(\mathcal{H}_0)=\mathbb{R}v$ (Lemma 5.1), and $[v,\cdot,\cdot]=0$, so the singlet pairs to zero under the 3-bracket. Every $SO(4)$-finite function is a sum of a constant and positive-degree modes. Positive-degree modes have zero component along the class of $u$, and the constants map to $\mathbb{R}v$, which lies in $z+s$. The image lies in $z+s$ and misses $u$. Definition 3.1(2) says the image is all of $t$. That is the obstruction of Lemma 5.2: there is no equivariant surjection from either function space onto a type (L3) algebra. The element $u_*$ used to define $B$ is not $p(f)$ for any record mode $f$.

A direct citation of `S3_NOGO_PROOF.md` is unavailable for three reasons.

1. The domain here is $C^\infty(S^3)$ with the Nambu bracket. The binary theorem quantifies over $\mathrm{SVect}(S^3)$ with the Lie bracket of vector fields.
2. The $SO(4)$-content here is $\{\mathcal{H}_k\}\cong\{V_{k/2,k/2}\}$. The binary theorem uses $\{U_{a,b}:|a-b|=1\}$.
3. The coefficient along $u$ is what converts a 3-bracket into $B$, and Proposition 7.2 shows that every positive-degree record mode has coefficient zero.

The compact-type bound $\dim s\le 248$ is a bound on admissible subalgebras of $\mathrm{SVect}(S^3)$. It is not a bound on a compact semisimple Lie algebra whose $SO(4)$-types are diagonal harmonics. Seat W, were it nonempty, would be the case where $\dim\mathfrak{g}$ is allowed to grow, and the contradiction there would be the null line rather than that bound. Lemma 5.2 makes the case empty before either statement is needed.

---

## 8. Audit, the norm, and what stays open

| Step | Status | Source |
|---|---|---|
| arXiv 0805.1012, 0805.1087, 0805.1202 match the model papers | checked against arXiv | §1 |
| arXiv 0805.4363 is the index-1 classification; 0806.3242 is the arbitrary-signature follow-up, not a replacement | named input | §1 |
| Witt bracket, centre, derived ideal | proved | Lemma 2.1 |
| Ad-invariance and Fundamental Identity of $W(\mathfrak{g})$ | proved; float check on $\mathfrak{su}(2)$ | Lemmas 2.2, 2.3 |
| $S_{1,3}$ is 4-dimensional, simple, centreless, signature $(3,1)$ | named input (I$_S$), centre and derived ideal checked from the structure constants | Lemma 2.4 |
| Orthogonal decomposition into (L1), (L2) or (L3) plus a Euclidean summand | named input (I$_L$) | §2.3 |
| Euclidean simple algebras are $A_4$ | named input (I$_1$) | `TERNARY_S3.md` |
| Record content, multiplicity one, $\dim\mathcal{H}_k=(k+1)^2$ | dimension computed; irreducibility and multiplicity cited | (I$_R$), Lemma 4.1 |
| Type (L3) admits no equivariant surjection from either function space | proved | Lemmas 5.1, 5.2 |
| At most one simple ideal, necessarily $\mathcal{H}_1$ as a module | proved from connectedness | Lemma 5.3 |
| $S_{1,3}$ cannot be the $\mathcal{H}_1$ ideal | recorded | §5 |
| Nambu triples $\{x_1,x_2,x_3\}=-x_4$ and $\{x_1 x_2,x_3,x_4\}=x_1^2-x_2^2$ | proved; pointwise numerical check | Lemma 6.1 |
| Seat S contradicts consistency by positive-definiteness; invariance is used only in the empty seat W estimate | proved | Theorem 3.2, Lemma 5.2 |
| Ternary consistency does not control the induced Lie bracket $B$ | proved | Proposition 7.2 |

**What (N) is doing, seat by seat.** Seat S uses positive-definiteness of $\|\cdot\|_N$, because the finite bracket is identically zero and the error is $p_N(w)$ itself. That estimate does not use $SO(4)$-invariance of the norm, and it does not use orthogonality of isotypes. The Lorentzian quadratic form already contradicts the same triple without a positive norm: consistency and faithfulness are two limits for the single number $\langle p_N(w),p_N(w)\rangle$, and $0$ does not tend to $\|w\|_{L^2}^2>0$. A null value of that number is still $0$. On the live triple the error is $p_N(w)$ itself.

Invariance is used in the written proof only in seat W, where $\mathcal{H}_1$ is declared orthogonal to $\mathbb{R}v$ so that $\|p_N(x_4)-\beta v\|_N^2\ge\|p_N(x_4)\|_N^2$. Seat W is empty by Lemma 5.2, so the invariance half of (N) is idle. The algebras excluded by equivariance and surjectivity are the Witt algebras and $S_{1,3}$. They are not the algebras (N) excludes. What (N) excludes are families whose error is measured in a positive norm that is not uniformly equivalent to an $SO(4)$-invariant one. In the written seat W estimate, that exclusion stops a null component from cancelling $\mathcal{H}_1$.

What remains open without any norm, positive or Lorentzian, is a comparison that never asks $p_N(x_1^2-x_2^2)$ to stay large. Integrating out the centre and the null plane before the comparison is the usual reduction of Lorentzian BLG to Yang–Mills on $\mathfrak{g}$. This note does not forbid it, and §7 shows the Nambu record never turns on the bracket of $\mathfrak{g}$.

Dropping (N) and writing the limits with the Lorentzian quadratic form is not a theorem of this note. If, in addition, $SO(4)$ is assumed to act by isometries of the Lorentzian metric, then distinct isotypes are orthogonal for that metric as well, $\langle v,v\rangle=0$, and the seat W error $\xi-\beta v$ satisfies $\langle\xi-\beta v,\xi-\beta v\rangle=\langle\xi,\xi\rangle$. A faithfulness hypothesis $\langle p_N f,p_N f\rangle\to\|f\|_{L^2}^2$ then contradicts quadratic-form consistency on $(x_1,x_2,x_3)$. Null vectors still have quadratic form zero, so this variant controls one explicit triple and does not define a norm. That null cancellation is seat W again, which Lemma 5.2 excludes. On the live triple the error is $p_N(w)$ itself. The statement that is proved is Theorem 3.2 under (N).

**Left open.**

- Metric 3-Lie algebras of index greater than 1, including Witt constructions on noncompact semisimple Lie algebras. The decomposition (I$_L$) stops at index 1. arXiv:0806.3242 treats signature $(2,p)$ by a longer double-extension list; that list is not run here.
- Generalised 3-algebras whose brackets are not totally antisymmetric, including the ABJM class. Nothing above applies.
- Positive norms that are not $SO(4)$-invariant and not uniformly equivalent to invariant norms.
- A Lean formalisation. This file is a text argument.

The binary no-go of `S3_NOGO_PROOF.md` and `S3_NONCOMPACT_PROOF.md`, and the Euclidean ternary no-go of `TERNARY_S3.md`, are unchanged. Under (N), signature $(n,1)$ is included in the same conclusion.

---

## 9. Verdict

**PROVED-UNDER-HYPOTHESIS (N):** an auxiliary positive-definite $SO(4)$-invariant inner product on each finite-dimensional algebra, in which asymptotic ternary consistency and $L^2$-faithfulness are measured. The Lorentzian ad-invariant metric of signature $(n,1)$ is part of the class and is not that norm.

Modulo the named inputs (I$_L$), (I$_S$) and (I$_1$). Text only. Not refereed. No Lean.

In one sentence: on the 3-dimensional record domain $S^3$, with full $SO(4)$ and hypothesis (N), no sequence of finite-dimensional real Filippov 3-Lie algebras of signature $(n,1)$ is equivariant, surjective from the finite modes, asymptotically consistent for the Nambu bracket, and $L^2$-faithful — a simple factor in an equivariant image is $A_4$ on $\mathcal{H}_1$, and every other record mode lands in a centre where that degree-2 triple brackets to zero.

---

## References

- S. Benvenuti, D. Rodríguez-Gómez, E. Tonni, and H. Verlinde, *N=8 superconformal gauge theories and M2 branes*, arXiv:0805.1087.
- P. de Medeiros, J. Figueroa-O'Farrill, and E. Méndez-Escobar, *Lorentzian Lie 3-algebras and their Bagger-Lambert moduli space*, arXiv:0805.4363.
- P. de Medeiros, J. Figueroa-O'Farrill, and E. Méndez-Escobar, *Metric Lie 3-algebras in Bagger-Lambert theory*, arXiv:0806.3242.
- V. T. Filippov, *$n$-Lie algebras*, Sibirsk. Mat. Zh. **26** (1985) 126–140.
- J. P. Gauntlett and J. B. Gutowski, *Constraining maximally supersymmetric membrane actions*, arXiv:0804.3078.
- J. Gomis, G. Milanesi, and J. G. Russo, *Bagger-Lambert Theory for General Lie Algebras*, arXiv:0805.1012.
- P.-M. Ho, Y. Imamura, and Y. Matsuo, *M2 to D2 revisited*, arXiv:0805.1202.
- W. X. Ling, *On the structure of $n$-Lie algebras*, PhD thesis, Universität Siegen, 1993.
- G. Papadopoulos, *M2-branes, 3-Lie algebras and Plücker relations*, arXiv:0804.2662.
- Companion documents in this directory: `TERNARY_S3.md`, `MATRIX_S3.md`, `S3_NOGO_PROOF.md`, `S3_NONCOMPACT_PROOF.md`.
