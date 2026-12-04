# Referee report: TERNARY_S3.md

**Verdict: CORRECT-WITH-FIXES**

Reviewed text: `turbulence-ninefourths/docs/TERNARY_S3.md` as contained in `origin/main` (`1129059`), last changed in `b710564`. This worktree (`ternrev` at `e2ee54f`) does not contain the proof; nothing in the proof was edited.

The theorem is the one stated after Definition 0.2. Neither \(C^\infty(S^3)\) nor \(C^\infty_0(S^3)\) admits a Euclidean ternary closure family. The argument is the dimension clash in §5: Lemma 3.1 forces \(\dim s_N \ge 9\) for large \(N\), and Theorem 4.3 forces \(\dim s_N \le 4\) for every \(N\). Both inequalities hold, for the reasons below. One sentence in the notes under Definition 0.2 is false and should be rewritten. It is not used in the estimates.

**Fix.** Delete the claim that an arbitrary nonzero bracket rescaling \(c_N\), or an arbitrary rescaling of the metric on the simple summands, stays inside Definition 0.2. Hypotheses 3 and 4 pin both scales. What is true, and what the proof uses, is that every family whose scales still obey those two limits is in the class, and that the argument never sets \(c_N = 1\).

---

## 1. The \(A_4\) input, and the splitting centre \(\oplus\) (sum of \(A_4\))

**(I1) is the right statement, and it is the right strength.** A finite-dimensional real Filippov 3-Lie algebra with a positive-definite ad-invariant inner product is an orthogonal direct sum of copies of \(A_4\) and an abelian centre. In particular every simple one is isomorphic to \(A_4\), and in an orthonormal basis the bracket is \(\mu\,\varepsilon\) with \(\mu > 0\). That is the theorem proved by Papadopoulos (arXiv:0804.2662) and, in the maximally supersymmetric membrane setting, by Gauntlett–Gutowski (arXiv:0804.3078). Those papers are the standard source for this classification. “Simple \(\Rightarrow A_4\)” is the special case in which the centre vanishes and only one summand appears; a direct sum of two or more copies of \(A_4\) is not simple. The parenthetical form of (I1), including the rescaling \(\tilde u_a = \mu^{-1/2} u_a\), matches that theorem.

The note does not import the global splitting as a black box. Lemma 1.2 rebuilds it from positive-definite ad-invariance, and (I1) is used only to name the simple factors. The counting in Theorem 4.3 uses even less: only \(\dim I = 4\). That division of labour is sound.

Lemma 1.2 checks out line by line.

- Ad-invariance makes \(\Omega(x,y,z,w) = \langle[x,y,z],w\rangle\) a 4-form, so \(\dim t < 4\) forces the bracket to vanish. The adjacent transpositions generate \(S_4\).
- \(s(t)^\perp = z(t)\). The identity \(\langle[x,y,z],w\rangle = -\langle[w,x,y],z\rangle\) uses that \((x,y,w)\mapsto(w,x,y)\) is a 3-cycle. Positive-definiteness then gives the orthogonal splitting \(t = z(t)\oplus s(t)\). Both summands are characteristic, so the projection is \(\mathrm{Aut}(t)\)-equivariant without any assumption that the metric is \(SO(4)\)-invariant.
- For an ideal \(I\), \(I^\perp\) is an ideal, the sum is direct, and \([I,I^\perp,t] = 0\). A minimal nonzero ideal \(I_1\) of \(s(t)\) has \([I_1,J,s(t)] = 0\) for \(J = I_1^\perp\cap s(t)\). Every ideal of \(I_1\) is then an ideal of \(s(t)\), because the cross brackets with \(J\) vanish, so minimality makes \(I_1\) simple. Also \([I_1,I_1,I_1] = [I_1,s,s] \ne 0\) since \(z(s(t)) = 0\). Induction on dimension exhausts \(s(t)\).

Positive-definiteness is necessary for the orthogonal complement to be a complementary ideal, and the note assumes it. Indefinite metrics are outside (I1), as §6.3 says.

The publisher strings in the bibliography (Papadopoulos’s title; Gauntlett–Gutowski’s JHEP article number) were not re-read from the PDFs in this pass. The mathematical attribution was.

## 2. \(SO(4)\) does not permute the \(A_4\) ideals

Lemma 4.1 is right: the simple ideals of \(s = I_1\oplus\cdots\oplus I_m\), with cross brackets zero, are exactly \(I_1,\ldots,I_m\). A simple ideal \(J\) meets some \(I_i\) in a nonzero ideal of both, hence equals \(I_i\). A diagonal graph \(\{(x,\phi(x))\}\) inside \(I_1\oplus I_2\) is not an ideal. Every 3-Lie automorphism therefore permutes the set \(\{I_1,\ldots,I_m\}\), and that set is unique. There is no second decomposition for the action to preserve instead.

Lemma 4.2 is right, and it is load-bearing. Dimension arithmetic alone does not kill every permutation. An orbit of \(t\) copies has dimension \(4t\), and \(4t = (k+1)^2\) has solutions (four copies give dimension 16, which is \(\dim\mathcal{H}_3\); nine copies give dimension 36, which is \(\dim\mathcal{H}_5\)). A nontrivial permutation representation could, on dimensions alone, sit on a single harmonic type. The homomorphism \(\sigma_N\colon SO(4)\to S_{m_N}\) has to be shown to be trivial.

Both arguments in the note do that.

- **Connectedness.** Proposition 1.1 makes \(\rho_N\) smooth, using a linear section over a finite harmonic sum. For fixed \(i\), the sets of automorphisms carrying \(I_i\) to \(I_j\) are closed, disjoint, and cover \(\mathrm{Aut}(s_N)\), so they are clopen. A continuous map from a connected group to a discrete set, sending the identity to the identity, is trivial.
- **Divisibility, with no continuity and no surjectivity.** Every element of a compact connected Lie group lies on a torus, and a torus is divisible, so \(SO(4)\) is divisible. The quaternion argument in the note is the same fact written by hand: every unit quaternion lies on a circle, and a \(d\)-th root in \(SU(2)\times SU(2)\) projects to a \(d\)-th root in \(SO(4) = (SU(2)\times SU(2))/\{\pm(1,1)\}\). In \(S_m\) every element has order dividing \(m!\), so the image of a divisible group is trivial.

Each ideal is therefore an \(SO(4)\)-submodule. Proposition 1.1 writes it as a sum of the harmonic types that actually appear in \(t_N\). The only subset of \(\{(k+1)^2\}\) that sums to 4 is \(\{4\}\), i.e. \(\mathcal{H}_1\). Multiplicity one forbids \(\mathcal{H}_0^{\oplus 4}\). Distinct ideals cannot all equal the single copy of \(M_{N,1}\). Hence \(m_N\le 1\) and \(\dim s_N\le 4\).

## 3. Real coefficients, and \(\mathcal{H}_2\)

The step that Lemma 3.1 uses is real irreducibility, not the dimension of an endomorphism ring. The kernel of an equivariant linear map out of a real-irreducible module is a submodule, so it is \(0\) or the whole module. One nonzero value forces the kernel to vanish. That implication is valid over \(\mathbb{R}\).

The half of Schur that the submodule lattice uses is also valid over \(\mathbb{R}\): a nonzero equivariant map between irreducible modules is an isomorphism, so non-isomorphic irreducibles have \(\mathrm{Hom}=0\). The note shows the \(\mathcal{H}_k\) are pairwise non-isomorphic by dimension, \((k+1)^2\), which does not require \(\mathrm{End}=\mathbb{R}\). The phrase “any module category” is broader than the argument. The category in use is the semisimple category of continuous finite-dimensional \(SO(4)\)-modules, and there the claim holds. Complete reducibility comes from compactness, once Proposition 1.1 has made \(\rho_N\) smooth; the Casimir eigenspaces are the harmonic types, with distinct eigenvalues \(-k(k+2)\).

\(\mathcal{H}_2\) is real-irreducible of dimension 9.

- The binomial count \(\binom{k+3}{3}-\binom{k+1}{3}=(k+1)^2\) gives \(\dim\mathcal{H}_2=9\). The same count is the space of traceless symmetric \(4\times 4\) matrices, via \(P(x)=x^\top S x\) and \(\Delta P=2\,\mathrm{tr}\,S\).
- Complexification is the irreducible \(V_{1,1}\) of dimension \(3\cdot 3=9\). A real module whose complexification is irreducible is real-irreducible.
- Dimension 9 is odd, so the real representation cannot be of complex or quaternionic type. It is absolutely irreducible, and the real Schur lemma gives \(\mathrm{End}_{SO(4)}(\mathcal{H}_2)=\mathbb{R}\).
- Direct check of that last point: the commutant of \(\mathfrak{so}(4)\) on the 9-dimensional space of traceless symmetric matrices has nullity 1 (the \(6\cdot 81\) commutant equations have rank 80). The cyclic submodule generated by a diagonal seed, and by an off-diagonal seed, each has dimension 9.

Lemma 3.1 only needs \(k=2\). The same irreducibility for odd \(k\) is not required for the theorem.

The appeal to Schur in §7.2, \(\dim\mathrm{Hom}_{SO(4)}(\Lambda^3\mathcal{H}_1,\mathcal{H}_1)=1\), is the standard representation. Its complexification \(V_{1/2,1/2}\) is irreducible, so again \(\mathrm{End}=\mathbb{R}\), and Hodge star identifies \(\Lambda^3\mathcal{H}_1\) with \(\mathcal{H}_1\). That paragraph is not an input to §5.

## 4. Consistency and faithfulness force a nonzero bracket

There is no normalisation loophole.

Hypotheses 3 and 4 use one and the same norm, the one coming from the positive-definite ad-invariant inner product. For a fixed triple with \(w=\{f,g,h\}\) and \(\|w\|_{L^2}>0\),

\[
\liminf_{N\to\infty}\big\|[p_N f,\,p_N g,\,p_N h]_N\big\|_N
\ge \|w\|_{L^2}>0,
\]

because \(\|p_N w\|_N\to\|w\|_{L^2}\) and \(\|p_N w-[p_N f,p_N g,p_N h]\|_N\to 0\), and the reverse triangle inequality applies to those two existing limits. The bracket in \(t_N\) is eventually bounded below by a positive constant. It cannot tend to zero, and it cannot be identically zero for all large \(N\).

If the bracket vanished, Hypothesis 3 would force \(\|p_N w\|_N\to 0\), which contradicts Hypothesis 4. Scaling the bracket by \(c_N\to 0\), or scaling the metric on the centre down so that a central image becomes small in norm, breaks one of the two limits. The centre is abelian: \([z,t,t]=0\), so a single leg in the centre kills the bracket. There is no residual way to keep a nonzero continuum triple consistent while landing it in \(z_N\).

The equivalent writeup in §5 is the same fact with the roles made explicit. Theorem 4.3 puts \(p_N(\mathcal{H}_2)\) in \(z_N\), so \([p_N(x_1 x_2),\,p_N x_3,\,p_N x_4]_N=0\) for every \(N\). Hypothesis 3 then forces \(\|p_N(x_1^2-x_2^2)\|_N\to 0\). Hypothesis 4 forbids that, since \(\|x_1^2-x_2^2\|_{L^2}^2=\pi^2/3\).

The note’s remark that only one triple, and only a liminf on its output, is consumed, is accurate. Full faithfulness for every function, and consistency for nested words, are not used.

## 5. The Nambu triples, and what the sympy script actually checks

The identities the contradiction uses are true. They are not the two identities printed by `check/s3_ternary_numbers.py`.

Re-ran that script with Python 3.14 / sympy. It prints:

```
vol 2*pi**2
{x1,x2,x3} = -x4
{f1,f2,x4} restricted vs claim: -x1*(x2**2 + x3**2)*(2*x1**2 - x2**2 - x3**2)
diff on sphere-poly level: 0
<{f1,f2,f3},x4> = -pi**2/240
-<{f1,f2,x4},f3> = -pi**2/240  claim -pi**2/240
```

`{x_1,x_2,x_3}=-x_4` is Lemma 2.1. It identifies \((\mathcal{H}_1,\{\cdot,\cdot,\cdot\})\) with \(A_4\), and it is the witness that the degree-1 cutoff is a real Euclidean 3-Lie algebra. Section 5 does not use this triple. The sign chain in Lemma 2.1 matches the geometric definition \(df\wedge dg\wedge dh=\{f,g,h\}\,dV\) with \(dV=j^*\iota_R(dx_1\wedge dx_2\wedge dx_3\wedge dx_4)\). At \(e_1\), \(\{x_2,x_3,x_4\}=1\), which agrees with the positive orthonormal frame \((E_1,E_2,E_3)\). The isomorphism \(x_1\mapsto -e_1\), \(x_a\mapsto e_a\) for \(a=2,3,4\) preserves the other three coordinate triples as well: `{x1,x2,x4}=x3`, `{x1,x3,x4}=-x2`, `{x2,x3,x4}=x1`.

The value \(-\pi^2/240\) in the script is the §7.2 pairing \(\langle\{f_1,f_2,f_3\},x_4\rangle_{L^2}\) for \(f_1=x_1 x_2 x_3\), \(f_2=x_1(x_2^2-x_3^2)\), \(f_3=x_1(x_2^2-x_4^2)\). That pairing is correct, and it is part of the open non-ad-invariant discussion. It is not an input to Lemma 3.1 or §5.

The triples Lemma 3.1 cites are Proposition 2.3. The same determinant and the same Gamma integral, run separately, give:

| Identity | Result |
|---|---|
| \(\{x_1 x_2,\,x_3,\,x_4\}\) | \(x_1^2-x_2^2\), difference \(0\) |
| \(\|x_1 x_2\|_{L^2}^2\) | \(\pi^2/12\) |
| \(\|x_1^2-x_2^2\|_{L^2}^2\) | \(\pi^2/3\) |
| \(\{x_1 x_2,\,x_2 x_3,\,x_3 x_1\}\) | \(-2 x_1 x_2 x_3 x_4\), difference \(0\) |
| squared \(L^2\) norm of that bracket | \(\pi^2/240\) |
| \(\Delta(x_1 x_2)=\Delta(x_1^2-x_2^2)=\Delta(x_1 x_2 x_3 x_4)\) | \(0\) |
| \(\{\mathrm{Re}(x_1+ix_2)^3,\,x_3,\,x_4\}+3\,\mathrm{Im}(x_1+ix_2)^3\) | \(0\), and \(\|\mathrm{Im}\|_{L^2}^2=\pi^2/4=\pi^2/(3+1)\) |

Family A at \(k=2\) is enough for §5. Family B is the parenthetical alternative in Lemma 3.1: the output lies in \(\mathcal{H}_4\), the inputs lie in \(\mathcal{H}_2\), and one nonzero image in \(s_N\) embeds all of \(\mathcal{H}_2\) by real irreducibility. Either family has strictly positive \(L^2\) norm, which is all Hypothesis 4 needs. The shared constant \(\pi^2/240\) is a coincidence of two different polynomials (a squared norm in Proposition 2.3(2), a signed pairing in §7.2).

The angular integral for \(\|u_k\|_{L^2}^2=\pi^2/(k+1)\) matches Hopf coordinates \(dV=\sin\theta\cos\theta\,d\theta\,d\phi_1\,d\phi_2\), whose total mass is \(2\pi^2\). Lemma 2.2 reproduces that mass, and reproduces \(\int x_1^2\,dV=\pi^2/2\).

On the determinant bracket, 1944 Filippov-identity instances (six generators, the last two slots restricted to the first three) were evaluated at \((1,1,1,1)/2\in S^3\): 0 failures. Separately, three instances, including the family A and family B generators, vanish as polynomial identities. The linear brackets close as \((-x_4,\,x_3,\,-x_2,\,x_1)\). The general identity remains the Lie-derivative argument in Proposition 0.1, which is correctly written.

## 6. The theorem is not vacuous

A finite cutoff model exists. On \(\mathcal{H}_1=\mathrm{span}\{x_1,x_2,x_3,x_4\}\) the Nambu bracket closes, \(\{x_a,x_b,x_c\}=-\varepsilon_{abcd}x_d\), the \(L^2\) metric is positive-definite and ad-invariant, and \(SO(4)\) acts by automorphisms. Lemma 1.3 identifies this algebra with \(A_4\). The inclusion of \(\mathcal{H}_1\) is an \(SO(4)\)-equivariant isomorphism onto its image. Degree \(\le 1\) is a genuine Euclidean metric 3-Lie algebra, not an empty constraint.

The class of sequences is likewise non-empty as soon as any one of the asymptotic hypotheses is dropped. The abelian tail in §0.3,

\[
t_N=\mathcal{H}_1\oplus\Big(\mathcal{H}_0\oplus\bigoplus_{k=2}^N\mathcal{H}_k\Big)_{\mathrm{ab}},
\]

with the exact \(A_4\) bracket on \(\mathcal{H}_1\), zero bracket as soon as one argument leaves \(\mathcal{H}_1\), the \(L^2\) metric, and \(L^2\) projection, is a direct sum of 3-Lie algebras. It satisfies positive-definite ad-invariance, Hypothesis 1, Hypothesis 2, and Hypothesis 4 (a fixed finite harmonic sum is eventually reproduced isometrically). It fails Hypothesis 3 exactly on the triples Proposition 2.3 feeds into the proof: for \(N\ge 2\), \(p_N(x_1^2-x_2^2)=x_1^2-x_2^2\) while the tail bracket is \(0\). Dimension \(\sum_{k=0}^N(k+1)^2\to\infty\). Hypotheses 1, 2, and 4 do not by themselves forbid unbounded growth. The no-go is the clash of Hypothesis 3 with \(\dim s_N\le 4\).

Remark 0.2, that the same question on \(\mathrm{SVect}(S^3)\) dies at once because the irreducible dimensions \(\{3,8,15,\ldots\}\) cannot sum to 4, is a contrast with a different domain. On functions, \(\dim\mathcal{H}_1=4\), so that shortcut is unavailable. The function-algebra theorem has content.

---

## What was checked, and what was not

Checked by hand against the text, and by the computations above: the sign of the ambient determinant, the coordinate brackets, Proposition 2.3 and its norms, the §7.2 pairing, real irreducibility of the 9-dimensional quadratic harmonics, divisibility of \(SO(4)\), the ideal decomposition in Lemmas 1.2 and 4.1, and the reverse-triangle step.

Not re-opened in this pass: the PDFs of arXiv:0804.2662 and arXiv:0804.3078. (I1) is treated as the standard Euclidean classification those papers contain. The non-ad-invariant case in §7.2 remains open in the note, and this report does not close it.
