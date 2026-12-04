# Referee note: entanglement equilibrium

| Question | Verdict |
| --- | --- |
| 1. Hollow inputs, or Einstein already inside them? | The three inputs do not contain \(G_{ab}=8\pi G_N T_{ab}\). `BallVariation` is inhabited with the equilibrium hypothesis false. |
| 2. Timelike lemma for every \(d\ge 2\)? | Proved for every \(d\ge 2\). The \(d=2\) case does not use a second spatial direction. No hidden \(d\ge 3\) cut. |
| 3. Normalisations against Jacobson 2016 and the 1995 coupling? | \(\Omega_{d-2}\ell^d/(d^2-1)\), \(2\pi/\hbar\), and \(G_N=1/(4\hbar\eta)\) agree. The \(d^2-1\) factor is the general-\(d\) factor. The paper specialises to \(d=4\) only in the Feynman comparison in Appendix A. |
| 4. Is "\(X\) absorbed into \(\Lambda\)" the paper's step? | The file sets \(\Lambda=8\pi G_N X\). Equation (26) of arXiv:1505.04753v4 has \(\Lambda\) undetermined and \(\delta X\) cancelled. |

Overall: **CORRECT-WITH-FIXES**. The timelike lemma and the coupling arithmetic stand. The cosmological-constant reading over-reaches.

No second model. This worktree forbids external calls past the arXiv fetch.

Source of the physics: arXiv:1505.04753v4, submitted revision dated 25 Jun 2016 on the abstract page, PDF producer timestamp 28 Jun 2016. Journal line on that abstract page: Phys. Rev. Lett. **116**, 201101 (2016). `https://doi.org/10.1103/PhysRevLett.116.201101` returns 302 to `link.aps.org`. The APS PDF was not opened. Equation numbers below are the arXiv PDF's. How each citation was checked is in [Checks](#checks).

## 1. The three inputs

`BallVariation` (`EntanglementEquilibrium.lean:343–386`) is a record. The four laws are fields:

- `area_entropy`: \(\delta S_{\mathrm{area}}=\eta\,\delta A\) (`371–373`)
- `area_deficit`: \(\delta A=-P\,G_{ab}u^au^b\) with \(P=\)`areaDeficitCoefficient` (`374–378`, `271–272`)
- `modular_hamiltonian`: \(\delta\langle K\rangle=P(T_{ab}u^au^b+X)\) (`379–383`)
- `matter_entropy`: \(\delta S_{\mathrm{matter}}=(2\pi/\hbar)\,\delta\langle K\rangle\) (`384–386`)

Equilibrium is not a field. It is the hypothesis `hEq` of `entanglement_equilibrium_einstein` (`396–397`).

The four equations fix the four functions once `einstein`, `stress`, \(X\), \(\eta\), \(\hbar\), and \(\ell\) are chosen. Any two symmetric matrices work. One inhabitant, written so each law is definitional:

- \(d=4\), \(\ell=1\), \(\eta=1\), \(\hbar=1\), \(X=0\)
- `einstein` \(=0\), `stress` \(=E_{00}\) (1 in the time-time slot, 0 elsewhere)
- \(P=\Omega_2/15=4\pi/15\)
- \(\delta A(e_0)=0\), \(\delta S_{\mathrm{area}}(e_0)=0\)
- \(\delta\langle K\rangle(e_0)=4\pi/15\)
- \(\delta S_{\mathrm{matter}}(e_0)=2\pi\cdot 4\pi/15=8\pi^2/15\)

The sum at \(e_0\) is \(8\pi^2/15\). The file's field equation would require \(0=(2\pi)E_{00}\). Both fail. `IsRestFrame` is inhabited for \(d\ge 2\) by `isRestFrame_time` (`69–79`), so the universal quantifier in `hEq` is not vacuous either. This inhabitant was not elaborated by Lean. `lake` is not on `PATH` here, and mathlib is not built in the worktree. The four right-hand sides are what the fields demand; each proof obligation is `rfl` after that definition.

Two attempts to fill the record without the tensors paying for it:

- Set all four variations to 0. `area_deficit` forces \(G_{ab}u^au^b=0\) on every rest frame, so the lemma gives \(G_{ab}=0\). `modular_hamiltonian` forces \(T_{ab}u^au^b=-X\), so \(T_{ab}=X\,g_{ab}\). That pair satisfies \(G_{ab}+(8\pi G_N X)g_{ab}=8\pi G_N T_{ab}\). The zero filling is a solution.
- Set \(\delta S_{\mathrm{area}}=1\) and \(\delta S_{\mathrm{matter}}=-1\), so the sum vanishes by arithmetic. `area_entropy` and `area_deficit` then force \(G_{ab}u^au^b\) constant on rest frames, and the lemma turns that constant into a multiple of \(g_{ab}\). The modular law does the same to \(T_{ab}\). The entropy slots are not free.

So the inputs are the algebraic shapes of the paper's (7) and (21), plus first-order stationarity. The docstring says the first-order form is the one in use (`19–21`). Stationarity is what produces a relation between the two matrices. The area law contains the Einstein tensor as the name of a symmetric matrix. It does not contain the field equation. The paper's (8) would: that line replaces \(G_{00}\) by \(8\pi G\,T_{00}\) using (1). The file assumes the geometric form (7), with \(G_{ab}\), and puts \(T_{ab}\) only in the modular field.

What the area field does not contain is the reference curvature of Section V. The derivation uses (22),

\[
\delta A\big|_{V,\lambda}=-\frac{\Omega_{d-2}\ell^d}{d^2-1}(G_{00}+\lambda g_{00}),
\]

obtained by replacing \(G_{00}\) in (7) with \(G_{00}-G^{\mathrm{MSS}}_{00}\) and \(G^{\mathrm{MSS}}_{ab}=-\lambda g_{ab}\). The file's `area_deficit` is (7). That is the Minkowski reference, \(\lambda=0\).

## 2. The timelike lemma

`symm_eq_zero_of_restFrame_vanish` (`152–211`) assumes \(d\ge 2\), symmetry, and \(u^\top M u=0\) on every future unit timelike vector, and concludes \(M=0\). The constant form (`215–229`) concludes \(M=-c\,G\) from \(u^\top M u=c\). The two theorems quantified over both sheets (`238–251`) apply the future theorems to a stronger hypothesis. The quadratic form is even, so a constant on the future sheet is the same constant on the past sheet. Probing the future sheet is the whole argument.

The probes are \(e_0\), \((5/4)e_0\pm(3/4)e_i\), and \(3e_0+2e_i+2e_j\). Each has Minkowski norm \(-1\) and positive time component (checked exactly, \(d=2,3,4,5\)). On symmetric matrices the evaluation map of these probes has full rank:

| \(d\) | independent entries | rank with the two-space family | rank without it |
| --- | --- | --- | --- |
| 2 | 3 | 3 | 3 |
| 3 | 6 | 6 | 5 |
| 4 | 10 | 10 | 7 |
| 5 | 15 | 15 | 9 |

At \(d=2\) there is no pair of distinct spatial indices, the two-space family is empty, and \(e_0\) together with the two boosts already span the three entries. The proof's `hspatial_off` (`185–191`) is an implication whose premise \(i\neq j\), both spatial, has no witness. It typechecks without a \(d\ge 3\) hypothesis because `isRestFrame_two_space` (`111–141`) only needs \(2\le d\) and the indices it is given. For \(d\ge 3\) the two-space family is what kills \(M_{ij}\). Dropping it leaves a kernel: at \(d=3\), the matrix with \(M_{12}=M_{21}=1\) and every other entry 0 gives quadratic form 0 on \(e_0\) and on all four single-direction boosts, and gives 8 on \(3e_0+2e_1+2e_2\).

The elimination inside the proof was replayed on a symmetric \(4\times 4\) matrix with an integer in each of the ten independent slots. From \(M_{00}\), the pair of boosts produces the system the proof writes,

\[
\frac{15}{8}M_{0i}+\frac{9}{16}M_{ii}=0,\qquad -\frac{15}{8}M_{0i}+\frac{9}{16}M_{ii}=0,
\]

after \(M_{00}\) is moved to the other side, and both coefficients are nonzero. The two-space identity is \(9M_{00}+4M_{ii}+4M_{jj}+12M_{0i}+12M_{0j}+8M_{ij}\) equal to the quadratic form; the coefficient of \(M_{ij}\) is 8. Every entry came back.

Symmetry is a hypothesis (`153`, `216`). A quadratic form does not see the antisymmetric part. The statements ask for a symmetric matrix, which is the right hypothesis, and `einstein_symm` / `stress_symm` supply it (`348–349`).

`#print axioms` at `517–520` was not run. There is no `sorry`, `admit`, or `native_decide` in the file. The rank check is the linear algebra of the probes. It is not a Lean elaboration.

## 3. Normalisations

Paper (7), fixed-volume area, general \(d\):

\[
\delta A\big|_V=-\frac{\Omega_{d-2}\ell^d}{d^2-1}G_{00}.
\]

Paper (16): \(\delta S=(2\pi/\hbar)\,\delta\langle K\rangle\), from \(T=\hbar/2\pi\) in (14). Paper (19) and (21) use the same prefactor on \(\delta\langle T_{00}\rangle\) and on \(\delta\langle T_{00}\rangle+\delta X\). Paper (27): \(G=1/(4\hbar\eta)\). Paper (26) multiplies \(\delta\langle T_{ab}\rangle\) by \(2\pi/(\hbar\eta)\). Paper (1) is \(G_{ab}=8\pi G\,T_{ab}\), and \(8\pi\cdot(1/(4\hbar\eta))=2\pi/(\hbar\eta)\).

The file matches those factors.

- `areaDeficitCoefficient` (`271–272`) is \(\Omega_{d-2}\ell^d/(d^2-1)\), with \(\Omega_{d-2}=\)`unitSphereArea (d-1)` (`257–258`), the standard \(2\pi^{n/2}/\Gamma(n/2)\) at \(n=d-1\). Values: \(n=1\) gives 2, \(n=2\) gives \(2\pi\), \(n=3\) gives \(4\pi\) (float residual \(3.6\times 10^{-15}\)).
- `matter_entropy` (`385–386`) is \((2\pi/\hbar)\,\delta\langle K\rangle\).
- `newtonG` (`290–291`) is \(1/(4\hbar\eta)\), and `couplingConstant` (`285–286`) is \(2\pi/(\hbar\eta)\). `couplingConstant_eq_eight_pi_newtonG` (`301–303`) is the \(8\pi G_N\) identity, by the same proof as `Jacobson.lean:285–290`. `couplingConstant_eq_jacobson` and `newtonG_eq_jacobson` (`293–299`) are `rfl`.
- `entanglement_matches_jacobson` (`321–334`) says that writing the left-hand side with `einsteinTensor` (`313–315`) is the 1995 display \(R_{ab}-\frac12(\mathrm{tr}_G R)g_{ab}+\Lambda g_{ab}=(2\pi/(\hbar\eta))T_{ab}\). The \(\Lambda\) in that theorem is an arbitrary scalar. It is not set equal to \(8\pi G_N X\).

The shared \(d^2-1\) was recomputed, not only read off.

Area. From (3) and (4), \(\delta A|_V=\delta A-((d-2)/\ell)\delta V\). The coefficient of \(\Omega_{d-2}\ell^d\mathcal{R}\) is

\[
-\frac{1}{6(d-1)}+\frac{d-2}{6(d-1)(d+1)}=-\frac{1}{2(d^2-1)}.
\]

Paper (6) is \(\mathcal{R}=2G_{00}\) in signature \(({-}{+}{+}{+})\), stated on page 2 and used as \(G_{00}=R_{00}-\frac12 R g_{00}\). Multiplying by 2 produces \(-1/(d^2-1)\) in front of \(G_{00}\). Checked as exact rationals at \(d=2,3,4,5\). The fixed-radius coefficient is larger by \((d+1)/3\). At \(d=4\) that factor is \(5/3\), which is the remark under (27).

Modular weight. On \(t=0\), \(\zeta^t=(\ell^2-r^2)/(2\ell)\). For constant \(T_{00}\),

\[
\int_0^\ell\frac{\ell^2-r^2}{2\ell}\,\Omega_{d-2}\,r^{d-2}\,dr=\frac{\Omega_{d-2}\ell^d}{d^2-1}.
\]

The rational factor \(1/(d^2-1)\) was checked at \(d=2,3,4,5\). The same \(P\) on both sides is what the paper uses, so \(P\) cancels in (23) and in the Lean proof (`401`, `421`). Cancelling a shared factor would hide a common mistake. The two integrals were compared separately, and each is the paper's factor.

Where the paper uses \(d=4\): the phrase `for d = 4` occurs in Appendix A, the Feynman radius excess \(\ell-\sqrt{A/4\pi}=GM/(3c^2)\). The figure caption's "four points" is the drawing of \(\zeta\). The body is written for a spacetime of dimension \(d\). The file's range \(d\ge 2\) sits inside that general-\(d\) algebra. At \(d=2\), \(d^2-1=3\) and \(\Omega_0=2\), and the rational checks above include \(d=2\). The 1995 null-cone lemma in `Jacobson.lean` starts at \(d\ge 3\) (`176`, `223`). This lemma does not inherit that cut.

The 1995 PRL itself was not opened. Agreement with "the 1995 coupling" means agreement with the formulas in the task and in `Unification.Jacobson`: \(G_N=1/(4\hbar\eta)\) and \(8\pi G_N=2\pi/(\hbar\eta)\). Those are `rfl` and the rational identity \(8\cdot(1/4)=2\).

## 4. \(X\) and \(\Lambda\)

The docstring (`32–33`) says \(X\) "is absorbed into the cosmological constant." `entanglement_equilibrium_einstein` (`390–395`) concludes

\[
G_{ab}+(8\pi G_N X)\,g_{ab}=8\pi G_N T_{ab},
\]

and the comment names \(\Lambda=8\pi G_N X\). The existential (`452–459`) witnesses that same value. The conformal theorem (`504–511`) specialises at \(X=0\) to \(G_{ab}=8\pi G_N T_{ab}\). `JACOBSON.md:89` and `:99–101` say the same thing. `BRIDGES.md:29` cites the PRL for this theorem.

What the proof actually does, at `404–450`, with \(\alpha=2\pi/(\hbar\eta)\):

\[
u^\top(G-\alpha T)u=\alpha X
\]

on every rest frame, then the constant lemma, then \(G-\alpha T=-(\alpha X)\,g\), then \(G+(\alpha X)\,g=\alpha T\). With \(\lambda=0\), that is the tensor form of stationarity (23).

(23), set to zero, is

\[
G_{00}+\lambda g_{00}=\frac{2\pi}{\hbar\eta}\bigl(\delta\langle T_{00}\rangle+\delta X\bigr).
\]

Signature \(({-}{+}{+}{+})\) gives \(g_{00}=-1\) and \(g_{ab}u^au^b=-1\). A constant \(c\) on the hyperboloid is the quadratic form of \(-c\,g\), because \(u^\top(-c\,g)u=c\). Adding the bare scalar \(X\) to \(T_{00}\), as (21) and `modular_hamiltonian` do, therefore becomes a multiple of \(+g_{ab}\) on the left of the field equation. Sample: \(\alpha=2\), \(T_{00}=5\), \(X=3\), \(\lambda=0\). (23) gives \(G_{00}=16\). The Lean rearrangement gives 16.

Printed (24) is

\[
G_{ab}+\lambda g_{ab}=\frac{2\pi}{\hbar\eta}\bigl(\delta\langle T_{ab}\rangle+\delta X\,g_{ab}\bigr).
\]

Its 00-component is \(\alpha(\delta\langle T_{00}\rangle+\delta X\,g_{00})=\alpha(\delta\langle T_{00}\rangle-\delta X)\). The same sample gives \(G_{00}=4\). The two displays differ by \(2\alpha X\). The Lean sign follows (23) and \(u^\top g u=-1\). It should stay. Matching the printed (24) would break (23).

Absorption in the paper is the next step, and it is not this renaming. (25) sets \(\lambda=(2\pi/(\hbar\eta))\delta X+\Lambda\) by the divergence, the Bianchi identity, and local conservation. Substituting into the printed (24) cancels \(\delta X\) and leaves (26),

\[
G_{ab}+\Lambda g_{ab}=\frac{2\pi}{\hbar\eta}\,\delta\langle T_{ab}\rangle,
\]

with \(\Lambda\) a spacetime constant, independent of \(\ell\). The opposite sign on \(\delta X\,g_{ab}\), the one (23) requires, cancels the same way: \(\lambda=-\alpha\delta X+\Lambda\), and (26) is unchanged. Either sign, \(\delta X\) leaves the final equation. The file keeps \(X\) and calls the coefficient \(\Lambda\).

The paper's own warning sits under (25): without the MSS scale \(\lambda\), that relation would force \(\delta X\) to be constant. The file has no \(\lambda\). One `BallVariation` has one real \(X\), so the restriction is invisible at a single ball. It is visible in the conformal theorem: \(X=0\) yields \(\Lambda=0\). In (25) with \(\delta X=0\), \(\lambda\) itself is the undetermined \(\Lambda\), and (26) still has it. Free \(\Lambda\) for a conformal field is the MSS curvature the area input dropped.

`entanglement_equilibrium_iff_einstein` (`498–502`) is a true equivalence for the relation the file defines. It is the \(\lambda=0\) stationarity equivalence. It is not the paper's equivalence with (26).

The cross-reference "(D2)" on page 4 of the arXiv PDF, twice, in the sentences introducing (21), points at the symplectic integrand in Appendix D. The formula printed as (21) is (19) plus \(\delta X\). The Lean modular field follows that formula.

## Fixes

1. `EntanglementEquilibrium.lean:22–27` and `:374–378`; `JACOBSON.md:84–86`. The area input is (7). Section V derives the field equation from (22), with \(G_{00}+\lambda g_{00}\). Add the reference curvature \(\lambda\), or state in the theorem that the reference is Minkowski, \(\lambda=0\).

2. `EntanglementEquilibrium.lean:32–33`, `:390–395`, `:452–459`, `:494–497`; `JACOBSON.md:89`, `:99–101`. Remove \(\Lambda=8\pi G_N X\) as the name of the absorption step. The identity the proof gives, for \(\lambda=0\), is \(G_{ab}+(2\pi/(\hbar\eta))X\,g_{ab}=(2\pi/(\hbar\eta))T_{ab}\). Equation (26) has \(\Lambda\) undetermined and \(\delta X\) absent. The divergence that produces (25) is not in this file.

3. `EntanglementEquilibrium.lean:504–511`; `JACOBSON.md:101`. At \(X=0\) the file gives \(G_{ab}=8\pi G_N T_{ab}\). State that this is the Minkowski reference. In the paper, \(\delta X=0\) leaves \(\lambda\) as a free \(\Lambda\).

4. `BRIDGES.md:29`. Status (a) matches the project's rule: an implication proved from named inputs, which the cell already lists. The citation is the PRL whose final equation is (26). The cell should say the proved equation is the \(\lambda=0\) stationarity relation, with the same \(G_N\), and that (26) is not the theorem.

5. A comment beside `modular_hamiltonian` (`379–383`) or the rearrangement at `439–450`. The sign \(G+(\alpha X)g=\alpha T\) is the reading of (23) with \(g_{ab}u^au^b=-1\). Printed (24) places \(\delta X\,g_{ab}\) on the other side. Leave the Lean sign.

## Checks

Grep of `EntanglementEquilibrium.lean` for `sorry`, `admit`, `native_decide`: no matches.

Python, exact rationals except the Gamma values, local, no network:

- Probe norms \(-1\) and time component positive for every probe at \(d=2,3,4,5\).
- Ranks in the table in §2. Full rank with the two-space family. At \(d=3\), \(M_{12}=M_{21}=1\) is invisible to \(e_0\) and the single-direction boosts and gives 8 on the two-space probe.
- Proof elimination on one integer symmetric \(4\times 4\): all ten entries recovered.
- Area identity (3)(4) to (5) to (7), and the factor \((d+1)/3\), at \(d=2,3,4,5\). At \(d=4\) the factor is \(5/3\).
- Modular integral equals \(\Omega_{d-2}\ell^d/(d^2-1)\) at \(d=2,3,4,5\).
- \(8\cdot(1/4)=2\), hence \(8\pi G_N=2\pi/(\hbar\eta)\).
- (23) versus printed (24) at \(\alpha=2\), \(T_{00}=5\), \(X=3\), \(\lambda=0\): \(G_{00}=16\) and \(G_{00}=4\).
- Sphere areas \(2\), \(2\pi\), \(4\pi\).

`#print axioms` (`517–531`) was not executed. No `lake` build.

Fetched and read:

- `https://arxiv.org/abs/1505.04753` (abstract page and, separately, the raw HTML for the journal line and the DOI).
- `https://ar5iv.labs.arxiv.org/html/1505.04753` (full text, then discarded as a quotation source once the PDF was in hand; the HTML and the PDF agree on (21)–(27), including the "(D2)" strings).
- `https://arxiv.org/pdf/1505.04753.pdf`, saved outside the worktree, `pdftotext -layout`, and page 4 rendered at 150 dpi and read. Equations (1), (3)–(8), (14), (16), (19), (21)–(27) and the \(d=4\) Feynman sentence were taken from that text. Page 4 was read as an image for (21)–(27) and the "(D2)" lines.
- DOI resolution: HTTP 302 to the APS link, headers only.

The e-print tarball URL returned HTTP 500. The TeX source was not unpacked. Quotations are from the PDF text layer plus the rendered page.

Unverified: the APS typeset pages of PRL 116, 201101; Jacobson, Phys. Rev. Lett. 75, 1260 (1995); the Casini–Huerta–Myers and Speranza papers cited as [31] and [32] in the arXiv PDF. The 1995 comparison is against `Unification.Jacobson`, read in this worktree.

## Assumptions

Lean typechecking of this module is assumed from the absence of `sorry` and from reading the proofs. It was not run. The rational rank check covers the probe argument. It does not replay `linarith` inside Lean.

One `BallVariation` is one ball. An \(\ell\)-dependent \(\delta X\), which the paper allows under (21) and which would make \(\lambda\) depend on \(\ell\), has nowhere to go: \(X\) is one real. Equation (26) requires \(\Lambda\) independent of \(\ell\). That gap stays if \(\lambda\) is added as another real on the same structure. Constancy of \(\Lambda\) needs a divergence on a region, which is the 1995 part of `Jacobson.lean`, not this file.

```yaml claim_fidelity
context: "referee note on Unification.EntanglementEquilibrium against arXiv:1505.04753v4"
claims:
  - human_claim: "The scalar `X` is Jacobson's nonconformal correction; it does not depend on the rest frame. It is absorbed into the cosmological constant."
    refuted: "The renaming Λ = 8π G_N X in entanglement_equilibrium_einstein. Equation (26) keeps Λ as an integration constant after δX cancels against the MSS curvature λ."
    target: formalism
    concept_survives: true
    decoupled_check: "Substitution of (25) into printed (24), and the same substitution with the opposite sign on δX g_ab required by (23) together with g_00 = -1, both produce (26): G_ab + Λ g_ab = (2π/(ℏ η)) δ⟨T_ab⟩, with δX absent. The Lean identity retains X as the coefficient of g_ab. Rational sample α=2, T_00=5, X=3, λ=0: (23) gives G_00=16 and printed (24) gives G_00=4."
    report_phrasing: "The formalization over-reaches in naming 8π G_N X the cosmological constant. Jacobson's equation (26), with Λ undetermined and X cancelled, survives. The timelike lemma and the coupling stand."
```
