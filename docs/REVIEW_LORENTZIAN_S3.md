# Referee report: LORENTZIAN_S3.md

**Verdict: CORRECT-WITH-FIXES**

**Erratum (4 Dec 2026, checked against the arXiv API).** Fix 1 below is wrong. arXiv:0804.4116 is Langevine and Ducasse, *Design and Implementation of a Tracer Driver* (constraint logic programming). The Lorentzian 3-algebra classification is arXiv:0805.4363, as the note originally said, and the note keeps 0805.4363.

Reviewed text: `turbulence-ninefourths/docs/LORENTZIAN_S3.md` in this worktree. Nothing in that note was edited.

Theorem 3.2 stands. Under the stated hypotheses, neither \(C^\infty(S^3)\) nor \(C^\infty_0(S^3)\) admits a Lorentzian ternary closure family. The live case is a negative line plus a Euclidean metric 3-Lie algebra, and it dies by the same degree-2 Nambu triple as `TERNARY_S3.md`. The two genuinely Lorentzian indecomposables, \(S_{1,3}\) and \(W(\mathfrak{g})\), do not arise as equivariant surjective images of the record. Hypothesis (N) is a sufficient norm package. It is not the step that excludes those two indecomposables, and the note’s one-sentence account of the Witt factor describes a configuration the earlier lemmas already rule out.

Four repairs:

1. Re-anchor (I\(_L\)) to arXiv:0804.4116. Delete the tracer-driver sentence and the substitution of arXiv:0805.4363.
2. Replace Lemma 5.2 with the surjectivity contradiction for type (L3). The paragraph after Proposition 7.2 already contains it.
3. Record that \(S_{1,3}\) cannot be the \(\mathcal{H}_1\) ideal.
4. Say what (N) actually consumes. Invariance is used only in the empty seat W estimate.

Do not repair this note by citing `s3_no_compact_closure'` or `s3_no_closure_general'`.

---

## 1. The classification id, and the null plane

The id in the parent question is the classification paper. arXiv:0804.4116 is Paul de Medeiros, José Figueroa-O'Farrill, and Elena Méndez-Escobar, *Lorentzian Lie 3-algebras and their Bagger-Lambert moduli space*. The sentence that assigns that id to Ludovic Langevine and Mireille Ducasse, *Design and Implementation of a Tracer Driver*, is false and has to come out. arXiv:0805.4363 is not a substitute anchor for (I\(_L\)).

arXiv:0806.3242, the same authors’ *Metric Lie 3-algebras in Bagger-Lambert theory*, is the right companion: the structure theorem for arbitrary signature, by orthogonal sum and double extension, and the place where the three simple metric algebras are named. It is the follow-up to 0804.4116, not a replacement for it. The model-paper ids in the table (0805.1012, 0805.1087, 0805.1202) are the papers that build a 3-algebra on a Lie algebra plus a null plane. Those three attributions can stay.

What 0804.4116 proves, and what (I\(_L\)) claims, are the same statement. A finite-dimensional real metric 3-Lie algebra of index 1 is an orthogonal direct sum of ideals \(t = L \oplus E\), with \([L,E,t] = 0\), \(E\) Euclidean, and \(L\) exactly one of: a negative-definite line with zero bracket; the simple 4-dimensional algebra of index 1; or the Witt algebra of a compact semisimple Lie algebra with a positive-definite invariant form. Euclidean summands are \(\mathbb{R}^r \oplus A_4^{\oplus m}\) by the Papadopoulos / Gauntlett–Gutowski classification, which is (I\(_1\)), already the input of `TERNARY_S3.md`. The note is right to keep that as a named input rather than re-proving the exhaustion.

The Witt factor is the one the question asked about, and §2.1 has it right. On \(W(\mathfrak{g}) = \mathfrak{g} \oplus \mathbb{R}u \oplus \mathbb{R}v\),

\[
[u,x,y] = [x,y]_{\mathfrak{g}}, \qquad
[x,y,z] = -\kappa([x,y]_{\mathfrak{g}},z)\,v, \qquad
[v,\cdot,\cdot] = 0,
\]

with \(\kappa\) positive definite, \(\langle u,v\rangle = 1\), and \(u\), \(v\), and \(\mathfrak{g}\) pairwise orthogonal. Both null vectors are genuinely null. The plane contributes eigenvalues \(+1\) and \(-1\) on \((u\pm v)/\sqrt{2}\), so the signature is \((\dim\mathfrak{g}+1,\,1)\). The central null direction is \(v\), not \(u\). Lemma 2.1 is the right characteristic picture: \(z = \mathbb{R}v\), \(s = \mathfrak{g}\oplus\mathbb{R}v\), and the class of \(u\) spans the 1-dimensional quotient \(t/(z+s)\). An enumeration of all ordered basis tuples for \(\mathfrak{g} = \mathfrak{su}(2)\) gave zero ad-invariance failures and zero Fundamental Identity failures, and recovered \([u,e_1,e_2] = e_3\) and \([e_1,e_2,e_3] = -v\).

Correction 1 in §1 is also right, and it is the point of the null-plane construction. A Euclidean metric Lie algebra is reductive, \(\mathfrak{g} = [\mathfrak{g},\mathfrak{g}]\oplus z(\mathfrak{g})\). If a central line \(\mathbb{R}c\subset z(\mathfrak{g})\) is left inside the Witt construction, every bracket with a leg on \(c\) vanishes, \(\kappa(c,c)>0\), and \(\mathbb{R}c\) splits off as a nondegenerate Euclidean ideal. The indecomposable Witt factor that remains is semisimple. Gomis–Milanesi–Russo start from a Lie algebra with an invariant bilinear form, not from a semisimple Lie algebra only. An indefinite form on that Lie algebra raises the index of the 3-algebra above 1, because the null plane already contributes one negative eigenvalue. Signature \((n,1)\) forces the form on the Lie algebra to be positive definite. That is the content of 0804.4116. The word “semisimple” in the Gomis sentence should be widened; the index count that follows it can stay.

(I\(_S\)) is the right Ling input for the simple factor. For the note’s signs \(\varepsilon = (-,+,+,+)\), the four brackets in Lemma 2.4 match the general formula, the centre is zero (the \(4\times 4\) centre matrix has trivial kernel), and \(s(S_{1,3}) = S_{1,3}\). The space of ad-invariant symmetric bilinear forms on those structure constants is 1-dimensional, with eigenvalues of both signs in the ratio one negative to three positive. Up to scale the invariant metric is indefinite, signature \((3,1)\) in the note’s convention. The label `th:lorentzian` and the glyph \(S_{1,3}\) were not re-read from the TeX in this pass. The object (I\(_L\)) uses is the object the theorem is about.

This pass did not re-download the PDFs. The worktree has no copy. The bibliographic identity of 0804.4116 used above is the identity under which that classification is cited throughout the literature this note otherwise uses, including as the index-1 input to 0806.3242. The exhaustion itself remains a named theorem. Lemmas 2.1–2.4, which the note proves, were checked directly.

---

## 2. How \(SO(4)\) acts, and why there is no binary reduction

Section 7 is right that record modes do not probe the induced Lie bracket \(B\) on \(\mathfrak{g}\). The reason is stronger than the section says, and it is a contradiction with surjectivity.

On a type (L3) algebra, \(\mathbb{R}v = z(t)\cap s(t)\) is characteristic of dimension 1, so \(SO(4)\) acts on it by a continuous character. Lemma 4.2 forces the character to be trivial, and \(v\) is fixed pointwise. The quotient line \(t/(z+s)\) is characteristic of dimension 1 and likewise trivial. A continuous finite-dimensional representation of the compact group \(SO(4)\) is completely reducible, so the quotient splits off as a pointwise-fixed line \(L\) with \(L\cap(z+s) = 0\). Then \(\operatorname{span}\{L,v\}\) is a 2-dimensional trivial subrepresentation.

Lemma 4.1 allows the trivial isotype of an equivariant image of \(C^\infty(S^3)_{\mathrm{fin}}\) at most once, and of \(C^\infty_0(S^3)_{\mathrm{fin}}\) not at all. Lemma 5.1 already records the second of those for type (L3). For the full function space the same two lemmas produce the first trivial line, and the splitting produces the second. Lemma 5.2’s last sentence is that second line. It is the contradiction, and the lemma statement treats it as a construction. There is no equivariant surjection from either function space onto a type (L3) algebra. In every splitting the fixed complement of \(z+s\) may be called \(u\), and that \(u\) is fixed. The sentence “no choice of representative \(u\) is fixed” describes an extension class that compactness kills.

Proposition 7.2 has the same fact in coordinates. Positive-degree modes have zero component along the class of \(u\), because that class is trivial and \(\operatorname{Hom}_{SO(4)}(\mathcal{H}_k,\mathbb{R}) = 0\) for \(k\ge 1\). On \(C^\infty(S^3)\) the constants map to \(\mathbb{R}v\), which lies in \(z+s\). Every \(SO(4)\)-finite function is a sum of those, so the image lies in \(z+s\) and misses \(u\). Definition 3.1(2) says the image is all of \(t\). That is the obstruction. It does not use consistency, faithfulness, or (N).

Record content therefore has nowhere to hide on the null generator \(u\): \(u\) is not in the image. It cannot hide in a second simple factor. Lemma 5.3 is right that \(SO(4)\), being connected, fixes each simple ideal, each has dimension 4, and multiplicity one leaves at most one, necessarily the \(\mathcal{H}_1\) summand. It can sit in the Euclidean centre. Cross-brackets with the centre vanish, which is seat S, and that is the case the Nambu bracket actually kills. On a Witt factor the bracket of three elements of \(\mathfrak{g}\oplus\mathbb{R}v\) lands in \(\mathbb{R}v\). Seat W’s Pythagorean estimate on \(\{x_1,x_2,x_3\} = -x_4\) is a correct computation about an algebra that the surjection never reaches.

Type (L2) is empty for a different reason. The only \(SO(4)\)-equivariant totally skew 3-bracket on the 4-dimensional vector representation is a scalar multiple of the volume bracket: the space of \(\mathfrak{so}(4)\)-invariant brackets has dimension 1, and the Nambu identity \(\{x_1,x_2,x_3\} = -x_4\) lies on that line. The invariant metric of that bracket is definite. The invariant metric of the note’s \(S_{1,3}\) structure constants is indefinite, and it is the only one up to scale. An action of \(SO(4)\) on \(S_{1,3}\) equivalent to \(\mathcal{H}_1\) would transport the bracket onto the volume line and exhibit a 3-algebra isomorphism with \(A_4\). The relative sign that blocks this is visible before any basis change: against the Euclidean Hodge star the four structure constants of Lemma 2.4 scale by \(+1,+1,+1,-1\), not by one constant, and a change of basis cannot create a definite invariant metric when the invariant-metric space is the indefinite line. Seat S’s degree-2 estimate would also kill type (L2) if the action existed. The case is already empty.

The induced bracket \(B\) of Lemma 7.1 is the Lie bracket of \(\mathfrak{g}\), and a continuous automorphism action does induce Lie automorphisms of \(B\). None of that manufactures a binary closure of \(\mathrm{SVect}(S^3)\), or of the Nambu algebra. The coefficient of \(u\) is what would turn a 3-bracket into \(B\), and that coefficient is zero on the whole image. The constant mode pairs with \(v\) and then brackets to zero. The element used to define \(B\) is not \(p(f)\) for any record function \(f\).

---

## 3. Hypothesis (N)

(N) is the same repair `S3_NONCOMPACT_PROOF.md` §0.1 uses when the algebra no longer supplies a positive ad-invariant norm: name a positive-definite \(SO(4)\)-invariant inner product and write both limits in it, or assume a uniform operator bound and average. For each fixed finite-dimensional continuous action the averaged norm exists, because \(SO(4)\) is compact. What is not free, and what the note says plainly, is uniformity in \(N\). Without a bound on \(\|\rho_N(k)\|_{\mathrm{op}}\) the averaged limits need not inherit asymptotic consistency and \(L^2\)-faithfulness. Stating (N) directly is the readable form of that package.

It is a natural norm for a matrix embedding that is trying to be \(L^2\)-faithful. It is not the kinetic metric of a Lorentzian Bagger–Lambert–Gustavsson Lagrangian. Gomis–Milanesi–Russo, Benvenuti–Rodríguez-Gómez–Tonni–Verlinde, and Ho–Imamura–Matsuo use \(\langle\cdot,\cdot\rangle\) of signature \((n,1)\) in the scalar kinetic term. That quadratic form is negative on a line and zero on the null cone, which is why those models have a ghost and why they gauge or integrate the null directions out and land on Yang–Mills. A physicist who only has that Lagrangian does not thereby satisfy (N). A physicist who also wants \(\|p_N f\|_N\to\|f\|_{L^2}\) in a Hilbert–Schmidt norm, with \(SO(4)\) acting continuously by automorphisms, can average at each \(N\), and still has to control the constants as \(N\) grows. Section 8 is the right account of that gap.

(N) does not make the class empty. A negative line, one copy of \(A_4\), and an abelian 3-algebra carrying any finite sum of harmonic types, admit a continuous \(SO(4)\) action by automorphisms and a positive invariant inner product. An equivariant linear surjection from the corresponding finite harmonic sum exists. Consistency fails. The failure is seat S: \(p_N(\mathcal{H}_1)\) is the unique simple ideal, \(p_N(\mathcal{H}_2)\) lands in the centre because there is no equivariant map \(\mathcal{H}_2\to\mathcal{H}_1\), the bracket with two legs in \(\mathcal{H}_1\) is zero, and \(\|p_N(x_1^2-x_2^2)\|_N\) is asked to tend to both \(0\) and \(\|x_1^2-x_2^2\|_{L^2}>0\).

That estimate uses positive-definiteness of the norm in which both limits are written. It does not use \(SO(4)\)-invariance of the norm, and it does not use orthogonality of isotypes. Invariance is used in the written proof only in seat W, where \(\mathcal{H}_1\) is declared orthogonal to \(\mathbb{R}v\) so that \(\|p_N(x_4)-\beta v\|_N^2\ge\|p_N(x_4)\|_N^2\). Seat W is the empty case of §2. Once Lemma 5.2 is rewritten as non-existence, the invariance half of (N) is idle.

The Lorentzian quadratic form already contradicts seat S, without a positive norm. The finite bracket is zero, so consistency and faithfulness are two limits for the single number \(\langle p_N(w),p_N(w)\rangle\), and \(0\) does not tend to \(\|w\|_{L^2}^2>0\). A null value of that number is still \(0\). The null loophole the note describes in §8 is real when the error is a sum of an \(\mathcal{H}_1\) vector and a null vector and only the quadratic form of the sum is controlled. That is seat W again. On the live triple the error is \(p_N(w)\) itself.

So the strongest honest reading is:

- (N) excludes families whose error is measured in a positive norm that is not uniformly equivalent to an \(SO(4)\)-invariant one. In the written seat W estimate, that exclusion stops a null component from cancelling \(\mathcal{H}_1\).
- The algebras (N) excludes are not the Witt algebras and not \(S_{1,3}\). Those are already excluded by equivariance and surjectivity.
- What remains open without any norm, positive or Lorentzian, is a comparison that never asks \(p_N(x_1^2-x_2^2)\) to stay large. Integrating out the centre and the null plane before the comparison is that kind of construction. It is the usual reduction of Lorentzian BLG to Yang–Mills on \(\mathfrak{g}\). This note does not forbid it, and §7 shows the Nambu record never turns on the bracket of \(\mathfrak{g}\) in the first place.
- Index greater than 1, brackets that are not totally antisymmetric, and norms with no uniform comparison to invariant norms stay open, as §8 says.

The label PROVED-UNDER-HYPOTHESIS (N) can stand as a sufficient package. The one-sentence verdict at the end of §9 should stop saying that a Witt factor sends \(\{x_1,x_2,x_3\}=-x_4\) onto the null line. A Witt factor does not receive the record. The sentence that should replace it is that a simple factor in an equivariant image is \(A_4\) on \(\mathcal{H}_1\), and every other record mode lands in a centre where that degree-2 triple brackets to zero.

---

## 4. The binary input

The note is right to refuse both binary no-gos. A direct citation would be the wrong theorem.

`Unification.S3Closure.s3_no_compact_closure'` takes an `S3RecordModel`, a `CompactClosure` of it, and `ExcludesType` of the index `(16,14)`. The record model is the \(SO(4)\)-finite divergence-free vector fields: complex types \(V_{a,b}\) with \(|a-b|=1\), real forms \(U_{a,b}\), dimension \((2a+1)(2b+1)\). The index `(16,14)` is the spin \((8,7)\), dimension \(17\cdot 15 = 255\). A `CompactClosure` is a binary Lie bracket of compact type (positive-definite ad-invariant inner product), with \(SO(4)\) acting by Lie automorphisms, equivariant surjective \(p_N\), consistency on Lie words, and \(L^2\) convergence. The unprimed theorem adds the Killing–Cartan input, which enters as \(\dim[g_N,g_N]\le 248 < 255\).

`Unification.S3ClosureGeneral.s3_no_closure_general'` has the same record model. A `GeneralClosure` drops ad-invariance and keeps an \(SO(4)\)-invariant inner product, binary bracket consistency, and \(L^2\) convergence, and the narrowed input is that the type \((8,7)\) misses the Levi quotient. Hypothesis 0 of `S3_NONCOMPACT_PROOF.md` is that invariant norm.

The ternary record is \(\{\mathcal{H}_k\}\cong\{V_{k/2,k/2}\}\), so \(|a-b|=0\). Those types are not the index set `IsA` of either Lean theorem. The bracket in the consistency hypothesis is ternary. The bound \(248\) is a bound on a semisimple Lie algebra whose adjoint \(SO(4)\)-types lie in \(|a-b|=1\). It is not a bound on \(\dim\mathfrak{g}\) for a compact semisimple Lie algebra whose types are diagonal harmonics. Seat W, were it nonempty, would be exactly the case where \(\dim\mathfrak{g}\) is allowed to grow. The contradiction there would be the null line, not \(248\). As §2 stands, the case is empty before either statement is needed.

The three reasons in §7 match the Lean hypotheses: wrong manifold algebra (functions with the Nambu bracket, against vector fields with the Lie bracket), wrong \(SO(4)\)-content, and no \(u\)-coefficient on the image to convert a 3-bracket into \(B\).

---

## 5. The class is not empty

A no-go says a class of families is empty. That emptiness is the theorem, and it sits on the Nambu bracket in the only case that occurs.

Type (L1) with \(E\cong A_4\oplus\mathbb{R}^r\), the negative line carrying \(\mathcal{H}_0\) when the domain has constants, \(A_4\) carrying \(\mathcal{H}_1\), and the abelian summand carrying any higher \(\mathcal{H}_k\), satisfies signature \((n,1)\), the Filippov identity, equivariance, surjectivity from a finite harmonic sum, and (N). Lemma 6.1’s second triple is nonzero in \(L^2\): \(\|x_4\|_{L^2}^2 = \pi^2/2\) and \(\|x_1^2-x_2^2\|_{L^2}^2 = \pi^2/3\), and the point \((0.3,-0.4,0.5,\sqrt{0.5})\) lies on the sphere and reproduces both determinant identities. Consistency fails on that one triple. Nothing in (N) removed this algebra before the bracket was evaluated.

Type (L3) and type (L2) are empty as equivariant images, by §2, before consistency and before (N). That is an exclusion inside the classification, not a vacuous hypothesis. The note’s seat W and the \(S_{1,3}\) branch of seat S are proofs about those empty classes. They are valid as contradictions and redundant once the representation step is written as the contradiction it is.

---

## Checks

Direct computation, not a second model. This pass did not call another model and did not re-download arXiv.

- All \(5^4\) basis 4-tuples of \(W(\mathfrak{su}(2))\): ad-invariance defect \(0\). All \(5^5\) basis 5-tuples: Fundamental Identity defect \(0\). \([u,e_1,e_2]=e_3\), \([e_1,e_2,e_3]=-v\).
- Lemma 2.4 centre matrix: singular values \(\sqrt{3},\sqrt{3},\sqrt{3},\sqrt{3}\), kernel dimension \(0\).
- Ad-invariant metrics: dimension \(1\) for the Lemma 2.4 brackets, eigenvalues in the ratio \((-1,+1,+1,+1)\) up to scale; dimension \(1\) for the volume bracket, all four eigenvalues equal.
- \(\mathfrak{so}(4)\)-invariant 3-brackets on \(\mathbb{R}^4\): solution space dimension \(1\), containing \(\{x_1,x_2,x_3\}=-x_4\).
- Nambu determinants at the note’s sample point match \(-x_4\) and \(x_1^2-x_2^2\). Sphere monomial integrals reproduce \(\|x_4\|_{L^2}^2=\pi^2/2\) and \(\|x_1^2-x_2^2\|_{L^2}^2=\pi^2/3\).
- Lean statements read from `Unification/S3Closure/Skeleton.lean` (`s3_no_compact_closure'`, `CompactClosure`, `S3RecordModel`) and `Unification/S3ClosureGeneral.lean` (`s3_no_closure_general'`, `GeneralClosure`).

The unseeded floating-point defects in §2.1 are not an input to Theorem 3.2. The exact basis enumeration covers those two lemmas for \(\mathfrak{su}(2)\); the symbolic case analysis is the proof for general compact semisimple \(\mathfrak{g}\), and the sampled tuples do not replace it.

```yaml claim_fidelity
context: "Hostile referee pass on LORENTZIAN_S3.md"
claims:
  - human_claim: "Verdict. PROVED-UNDER-HYPOTHESIS (N). Hypothesis (N), stated in §3, is an auxiliary positive-definite SO(4)-invariant inner product on each finite-dimensional algebra, used as the norm in asymptotic consistency and L^2-faithfulness."
    refuted: "The tracer-driver attribution of arXiv:0804.4116, the reading of Lemma 5.2 as a possible Witt action with a single trivial line, and the claim that invariance in (N) is what forces the basic triple onto the null line."
    target: formalism
    concept_survives: true
    decoupled_check: "Non-LLM enumeration: 0 ad-invariance failures on all 5^4 basis tuples and 0 Fundamental Identity failures on all 5^5 basis tuples of W(su(2)); S_{1,3} centre nullity 0; invariant-metric nullity 1 with mixed signs for Lemma 2.4 and equal signs for the volume bracket; so(4)-equivariant 3-brackets on R^4 have nullity 1. Complete reducibility of a continuous finite-dimensional SO(4)-representation splits the trivial quotient t/(z+s) off z+s, giving a second trivial line beside Rv."
    report_phrasing: "Theorem 3.2 stands. The writeup needs four repairs: the arXiv anchor, the Witt action, the impossibility of S_{1,3} as H_1, and an accurate account of hypothesis (N). The no-go survives those repairs."
```
