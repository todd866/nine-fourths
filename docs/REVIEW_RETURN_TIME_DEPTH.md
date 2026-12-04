# Referee report: RETURN_TIME_DEPTH.md

**Verdict: CORRECT-WITH-FIXES**

Reviewed text: `turbulence-ninefourths/docs/RETURN_TIME_DEPTH.md` in this worktree at `e4694d92`. Read against `lean/mathlib/Unification/BathLeak.lean` and `Unification/ShadowLeak.lean`, and against `Hierarchy.common_period_iff_rational_ratios` and `Hierarchy.no_return_of_irrational_ratio` in `Unification/Scale.lean`. The Lean files were read only.

The proofs of Theorems 2.1, 2.4, 2.5, 3.1, 3.2, 3.3 and 3.4 are correct, and the constants in those displays are valid under the hypotheses printed with them. Lemma 2.2, Proposition 2.3, Proposition 3.5, Lemma 3.6, Lemma 3.7 and Theorem 3.8 were checked as well, because the headline sits on them. Nothing in the note puts a return inside a time that stays bounded as the depth grows, apart from the completely resonant bath, which the note already excludes from the depth claim.

The fixes are about the opening quantifier, the cutoff in the shadow statement, the Lean attribution, the tagged-oscillator sentence, and the scope of the Diophantine hypothesis.

---

## Fixes

**1. Qualify the opening sentence.** "On a finite harmonic bath the time grows with the depth of the hidden part" is false for the equal-frequency bath of Proposition 3.5: the joint phase returns at \((2\pi-\varepsilon)/|\omega|\) and the shadow energy returns by \(\pi/\omega\), with no \(N\) in either time. The growth law that is proved is the arithmetic one in §2. The Diophantine law in §3.3 needs \(\|\omega\|_\infty\) bounded and a \(\gamma_0>0\) independent of \(N\), and it needs \(\varepsilon<\gamma_0\pi\) or else Theorem 3.4 contributes only the one-oscillator factor. Put one of those hypotheses in the first paragraph.

**2. Keep the factor \(N\) inside Theorem 2.5.** The proof shows that \(|E-1|\le\eta\) forces \(|\sin(\theta/2)|\le 1/(N\beta)\) with \(\beta=\sqrt{1-\eta}\), and then replaces \(1/(N\beta)\) by \(1/\sqrt{2}\). The replacement is legal, and the displayed disjunction is true:

\[
t\le \frac{\pi N}{2B}
\qquad\text{or}\qquad
t\ge \frac{3\pi}{2B}\,N.
\]

The first branch runs out to a time that itself grows with \(N\). A return sitting in that branch is compatible with the display, so the display alone does not force the first re-entry to grow. The estimate already proved, before the replacement, does. With \(\Delta\omega=B/N\) and \(\|\theta\|\le 2\arcsin(1/(N\beta))\),

\[
t\le \frac{2N}{B}\arcsin\Bigl(\frac{1}{N\beta}\Bigr)
\qquad\text{or}\qquad
t\ge \frac{2N}{B}\Bigl(\pi-\arcsin\Bigl(\frac{1}{N\beta}\Bigr)\Bigr).
\]

On \([0,1]\), \(\arcsin v\le (\pi/2)v\), so the first branch is at most \(\pi/(B\beta)\le \pi\sqrt{2}/B\). Since \(N\beta\ge\sqrt{2}\), one has \(\arcsin(1/(N\beta))\le\pi/4\), and the second branch is at least \((3\pi/(2B))N\). State this dichotomy as the theorem, and use the same cutoff in the shadow bullet of the §4 target. The constant \(c=3\pi/(2B)\) then lower-bounds every shadow \(\eta\)-return after an initial window of length \(O(1/B)\).

**3. Point the Lean name at the file that declares it, and separate the two statements.** `return_time_grows_with_depth` is declared in `BathLeak.lean`. The header of `ShadowLeak.lean` only names it as the target of the time bound. The proved Lean theorem is: if \(|a_0(T)|^2=|a_0(0)|^2\), the bath starts empty, and two eigenmodes of a Hermitian generator that carry weight differ by \(\Delta\omega>0\), then \(T\ge 2\pi/\Delta\omega\). It has no factor \(N\), no \(\varepsilon\)-return, and no arithmetic spectrum. The header of `BathLeak` says that for uniform coupling the eigenvalues of `starBath` are not exactly equally spaced, so equal spacing is a hypothesis on the spectrum. Section 4 is a free-bath target under that hypothesis: identity return, phase \(\varepsilon\)-return, and an \(\eta\)-return of the coherent sum. Call it a target. The sentence "the equally spaced bath named in the header of `ShadowLeak.lean`" over-reads a phrase that only names the scale \(2\pi/\Delta\omega\).

**4. Rewrite the tagged-oscillator sentence.** The second paragraph says that one linear readout is the tagged oscillator and that the other \(N-1\) oscillators are the hidden part. The formulas set \(L=N^{-1/2}\sum_{k=1}^N q_k\) and \(q_k(0)=N^{-1/2}\rho\) for every \(k\). Depth in Theorems 2.1, 2.4 and 2.5 is this \(N\). The vector field is an orthogonal sum of free plane rotations, so the energy in each plane is constant. \(S(t)=L(U(t)x)^2\) is a legitimate `ShadowLeak` readout, a coherent sum of free quadratures. It is a different observable from the coupled shadow \(|a_0|^2\) in `BathLeak`. The shared scale is \(2\pi/\Delta\omega\), once the participating frequencies differ by \(\Delta\omega\).

**5. Say where \((H_\mathrm{disc})\) and \((H_\mathrm{cont})\) hold.** Both are satisfiable, and both fail for Lebesgue-almost every frequency vector.

- Explicit witness, already proved in Lemma 3.6. Let \(\alpha=(\sqrt{5}-1)/2\) and \(\gamma_\star=(3-\sqrt{5})/2\). For \(N=2\) and any \(\omega>0\), the vector \((\omega,\alpha\omega)\) satisfies \((H_\mathrm{cont})\) with \(\gamma=\gamma_\star\) and \(\|\omega\|_\infty=\omega\). For \(N=1\) and any step \(\tau>0\), \(\beta=\alpha\) satisfies \((H_\mathrm{disc})\) with the same \(\gamma_\star\). The constant is sharp at \(|q|=1\), where \(\mathrm{dist}(\alpha,\mathbb{Z})=\gamma_\star\). The chain \(\delta\ge 2/(\sqrt{5q^2+4}+\sqrt{5}\,|q|)\) and \(2/(3+\sqrt{5})=(3-\sqrt{5})/2\) is correct, including the direction of the estimate \(\sqrt{5q^2+4}\le 3|q|\).
- Almost every vector fails. For a positive decreasing \(\psi\), the Khintchine–Groshev theorem says that for almost every \(\alpha\in\mathbb{R}^d\), \(\max_i\mathrm{dist}(q\alpha_i,\mathbb{Z})<\psi(q)\) for infinitely many \(q\) precisely when \(\sum_q\psi(q)^d\) diverges. Take \(d=N\) and \(\psi(q)=\gamma q^{-1/N}\). The sum is a constant times the harmonic series. So for every \(\gamma>0\), almost every \(\beta\) has \(\max_k\mathrm{dist}(q\beta_k,\mathbb{Z})<\gamma q^{-1/N}\) infinitely often, and \((H_\mathrm{disc})\) fails. The same divergence, in dimension \(N-1\), kills \((H_\mathrm{cont})\) almost everywhere. Khintchine is the citation for the measure-zero statement, and it is the wrong citation for "almost every vector obeys the hypothesis."
- Existence in every dimension is Schmidt's theorem on badly approximable systems of linear forms (J. Number Theory 1, 1969): that set has full Hausdorff dimension, hence is nonempty, and the measure statement above says it has Lebesgue measure zero. The note gives no coordinates for \(N>2\). A single \(\gamma_0>0\) that works for every \(N\) at once is a further hypothesis. Schmidt's theorem, applied once per dimension, does not provide it. The exponential display in §3.3 should stay under the "if" that is already there, and the sentence that exhibits growth with \(N\) should remain the arithmetic one.

---

## The headline, and physical time

"The return time grows with depth" is what §2 proves, under \((H_\mathrm{arith})\): \(\omega_k=kB/N\) for \(k=1,\ldots,N\), with \(B>0\) fixed as \(N\) grows.

- Exact return of the identity. The least \(t>0\) with \(U(t)=\mathrm{Id}\) is \(2\pi N/B\), and every later exact return is an integer multiple of that time.
- Phase \(\varepsilon\)-return, \(0<\varepsilon\le\pi/2\). Every \(t>\varepsilon/B\) with \(\|\omega_k t\|\le\varepsilon\) for all \(k\) satisfies \(t\ge(2\pi N-\varepsilon)/B\), and the endpoint is attained.
- Shadow \(\eta\)-return, \(N\ge 2\), \(0<\eta\le 1/2\). After the fix in item 2, every such return with \(t>\pi/(B\beta)\) satisfies \(t\ge(3\pi/(2B))N\). Proposition 2.3 already gives the exact case: \(E(t)=1\) for \(t>0\) forces \(t\ge(2\pi/B)N\).

Under \((H_\mathrm{cont})\) with \(\|\omega\|_\infty\le B\) and \(\gamma\ge\gamma_0>0\) independent of \(N\), Theorem 3.4 gives a lower bound of order \((1/\varepsilon)^{N-1}/B\) once \(\varepsilon<\gamma_0\pi\). That is a conditional exponential lower bound. The note does not construct the family.

The resonant bath is the case where depth does nothing. Proposition 3.5 is correctly placed as the reason the Diophantine hypothesis cannot be omitted.

No sentence says that the shadow gets its energy back in physical time. The exact return sits at \(2\pi N/B\), which leaves every fixed window as \(N\) grows. Theorems 3.1 and 3.3 are existence upper bounds, of order \(\lceil 2\pi/\varepsilon\rceil^N\tau\) and \(n^{N-1}\cdot 2\pi/\|\omega\|_\infty\), and the note says the discrete one "does not say the return is late." That reading matches the Lean comments: `ShadowLeak` says being returnable is a different claim from returning before a given physical time, and `BathLeak.return_time_grows_with_depth` says nothing in that theorem puts the energy back inside a physical time. The Dirichlet bounds diverge with \(N\) or with \(1/\varepsilon\). They should stay upper bounds on an existence time.

---

## 1. Exact return (Theorem 2.1)

Hypotheses are in the definition of the arithmetic bath: \(N\ge 1\), \(B>0\), \(\omega_k=kB/N\), and \(U(t)\) the orthogonal sum of the plane rotations written in §1. The rotation in the \(k\)-th plane is the identity if and only if \(\omega_k t\in 2\pi\mathbb{Z}\).

For \(t>0\) the condition at \(k=1\) is \(\Delta\omega\, t=2\pi m\) for a positive integer \(m\), hence \(t=2\pi m N/B\). For \(k\ge 2\), \(\omega_k t=2\pi k m\) is then an integer multiple of \(2\pi\). The least positive time is \(m=1\), so every positive exact return satisfies \(t\ge(2\pi/B)N\). The constant is sharp: \(U(2\pi N/B)=\mathrm{Id}\).

The frequency convention matches `Hierarchy`. There, frequency is in cycles per unit time (`AddCircle 1`). The note's angular frequencies correspond to the cycles \(\omega_k/(2\pi)\), and the common period of those cycles is again \(2\pi N/B\). The ratios \(k/\ell\) are rational, so `common_period_iff_rational_ratios` applies. `no_return_of_irrational_ratio` is cited only for the incommensurate case, which is what it says.

Proposition 2.3 is right. \(|f|=1\) forces every cosine to equal \(1\), or every cosine to equal \(-1\). The first case is \(\theta\in 2\pi\mathbb{Z}\). The second forces \(\theta\) to an odd multiple of \(\pi\), hence \(\cos(2\theta)=1\), which kills it for \(N\ge 2\). The exclusion of \(N=1\) is necessary: \(E(t)=\cos^2(Bt)\) equals \(1\) at every multiple of \(\pi/B\).

---

## 2. Phase and shadow \(\varepsilon\)-returns (Theorems 2.4 and 2.5)

**Theorem 2.4.** Hypotheses: \(0<\varepsilon\le\pi/2\), \(\theta=\Delta\omega\, t\), \(t\ge 0\), and \(\|k\theta\|\le\varepsilon\) for every \(k=1,\ldots,N\). The representative \(\theta=2\pi m+\delta\) with \(|\delta|\le\varepsilon\) and \(m\ge 0\) exists because \(\varepsilon\le\pi/2<\pi\). The improvement \(|\delta|\le\varepsilon/N\) is the right argument: if \(\delta>\varepsilon/N\), the least integer \(k\) with \(k\delta>\varepsilon\) satisfies \(2\le k\le N\) and \(k\delta\le 2\varepsilon\le\pi\), so \(\|k\delta\|=k\delta>\varepsilon\). Replacing \(\delta\) by \(-\delta\) covers the sign. The two branches \(m=0\) and \(m\ge 1\) are exactly \(t\le\varepsilon/B\) and \(t\ge(2\pi N-\varepsilon)/B\).

The constant \((2\pi N-\varepsilon)/B\) is attained at \(\theta=2\pi-\varepsilon/N\), where \(\|k\theta\|=k\varepsilon/N\le\varepsilon\). The coarser bound \((3\pi/(2B))N\) follows from \(\varepsilon\le\pi/2\), and

\[
2\pi N-\frac{\pi}{2}-\frac{3\pi}{2}N=\frac{\pi}{2}(N-1)\ge 0.
\]

Equality holds at \(N=1\), \(\varepsilon=\pi/2\), where the single phase returns at angle \(3\pi/2\). Both constants are right. The hypothesis \(\varepsilon\le\pi/2\) is load-bearing: the comparison \(k\delta\le\pi\) uses it.

**Lemma 2.2.** The product identity \(2\sin(\theta/2)\cos(k\theta)=\sin((k+\tfrac12)\theta)-\sin((k-\tfrac12)\theta)\) telescopes to the displayed sum. The numerator is at most \(2\) in absolute value, so the sum is at most \(1/|\sin(\theta/2)|\). This is the same bound as \(|\sin(N\theta/2)/\sin(\theta/2)|\).

**Theorem 2.5.** Hypotheses: \(N\ge 2\), \(0<\eta\le 1/2\), \(\beta=\sqrt{1-\eta}\), arithmetic spectrum. From \(N\beta\ge\sqrt{2}\) one gets \(u=1/(N\beta)\le 1/\sqrt{2}\). If \(|\sin(\theta/2)|>u\), Lemma 2.2 forces \(|f|<\beta\). Every \(\eta\)-return therefore has \(|\sin(\theta/2)|\le u\), hence \(\|\theta\|\le\pi/2\), and the displayed disjunction follows. The half-period check is consistent with this: at \(\theta=\pi\) the cosine sum has absolute value \(0\) or \(1\), so \(|f|\le 1/N<\beta\).

The threshold \(\eta\le 1/2\) is doing real work. On \(N=2\), \(\theta=\pi/2\) gives \(f=-1/2\) and \(|E-1|=3/4\), and \(\theta=2\pi/3\) gives the same values inside \((\pi N/(2B),\, 3\pi N/(2B))\). A tolerance \(\eta=3/4\) counts that time, and \(3\pi/(2B)\) fails there. The note says so. For \(\eta\le 1/2\) the open gap stays empty: the sum bound gives \(|f|<\sqrt{2}/N\le 1/\sqrt{2}\) whenever \(\|\theta\|>\pi/2\).

The constant \(3\pi/(2B)\) is a valid lower bound on the second branch. It is the constant obtained by throwing away \(N\) in \(u\). Item 2 is the fix. On the arithmetic bath the side lobes of \(f\) sit well below \(1/\sqrt{2}\) (about \(0.56\) for \(N=2\), and lower for larger \(N\)), so \(\eta\le 1/2\) is not an accident of the quarter-period example.

---

## 3. Dirichlet upper bounds (Theorems 3.1 and 3.3)

**Theorem 3.1.** Hypotheses: \(0<\varepsilon\le\pi\), \(n=\lceil 2\pi/\varepsilon\rceil\), arbitrary \(\beta\in\mathbb{R}^N\). Then \(n\ge 2\). The \(n^N+1\) points \(j=0,\ldots,n^N\) fall into \(n^N\) half-open cubes of side \(1/n\), so some difference \(q\in\{1,\ldots,n^N\}\) has fractional parts differing by less than \(1/n\). Since \(1/n\le 1/2\), that difference is the toroidal distance. Hence \(\max_k\mathrm{dist}(q\beta_k,\mathbb{Z})<1/n\), and

\[
\|\omega_k q\tau\|=2\pi\,\mathrm{dist}(q\beta_k,\mathbb{Z})<2\pi/n\le\varepsilon,
\]

where \(2\pi/n\le\varepsilon\) because \(n\ge 2\pi/\varepsilon\). The inequality is strict because the cubes are half-open, including when \(n=2\pi/\varepsilon\) exactly. The step bound \(q\tau\le\lceil 2\pi/\varepsilon\rceil^N\tau\) is the box count. It is an upper bound on some return step, for every frequency vector. The note's next sentence, that this does not make the return late, is the right quantifier.

**Theorem 3.3.** Hypotheses: \(\|\omega\|_\infty>0\), \(0<\varepsilon\le\pi\), same \(n\). The step \(\sigma=(2\pi/n)/\|\omega\|_\infty\) satisfies \(\sigma\le\pi/\|\omega\|_\infty\), so on \([0,\sigma]\) one has \(\|\omega_k s\|=|s\omega_k|\) with no wrap. The fastest coordinate then has \(\|\omega\sigma\|_\infty=2\pi/n\), which fails the strict inequality of Theorem 3.1. The pigeonhole \(q\) is therefore at least \(2\), and

\[
\sigma<t=q\sigma\le n^N\sigma=n^{N-1}\cdot\frac{2\pi}{\|\omega\|_\infty}.
\]

The power \(N-1\) is the right one: \(n^N\) cells times the crossing time \((2\pi/n)/\|\omega\|_\infty\). For \(N=1\) the upper bound is one full turn, \(2\pi/|\omega|\), in line with the elementary limit stated just above the theorem: the first return after \(\varepsilon/|\omega|\) is \((2\pi-\varepsilon)/|\omega|\), which stays bounded as \(\varepsilon\to 0\). The continuous upper bound holds for every frequency vector, resonant ones included.

---

## 4. Diophantine lower bounds (Theorem 3.2 and Theorem 3.4)

**\((H_\mathrm{disc})\) and Theorem 3.2.** The hypothesis is stated: some \(\gamma>0\) such that for every integer \(q\ge 1\),

\[
\max_{1\le k\le N}\mathrm{dist}(q\beta_k,\mathbb{Z})\ge\gamma\, q^{-1/N}.
\]

The exponent \(-1/N\) is the Dirichlet exponent, so the hypothesis is the badly approximable one, which is the matching lower bound. It can hold only for \(\gamma\le 1/2\): distances to \(\mathbb{Z}\) are at most \(1/2\), and \(q=1\) asks for \(\max_k\mathrm{dist}(\beta_k,\mathbb{Z})\ge\gamma\). The note says this.

If \(\|\omega_k q\tau\|\le\varepsilon\) for every \(k\), then \(\max_k\mathrm{dist}(q\beta_k,\mathbb{Z})\le\varepsilon/(2\pi)\). Combined with the hypothesis, \(q\ge(2\pi\gamma/\varepsilon)^N\) and \(q\tau\ge\tau(2\pi\gamma/\varepsilon)^N\). The algebra is exact. For \(\varepsilon=\pi\) the phase condition is vacuous, \(2\gamma\le 1\), and the bound drops to at most \(1\), which is true and empty. For \(\varepsilon<2\pi\gamma\) it is a real constraint. The hypotheses are on the theorem.

**\((H_\mathrm{cont})\) and Theorem 3.4.** The hypothesis is stated: \(N\ge 2\), \(j\) a fastest index, \(\alpha_k=\omega_k/\omega_j\) for \(k\neq j\), and

\[
\max_{k\neq j}\mathrm{dist}(q\alpha_k,\mathbb{Z})\ge\gamma\,|q|^{-1/(N-1)}
\]

for every integer \(q\neq 0\). The dimension of the ratio vector is \(N-1\), and the exponent matches.

The proof's bookkeeping is right. The representative \(|\omega_k t-2\pi m_k|\le\varepsilon\) exists for \(\varepsilon\le\pi\). The hypothesis \(t>\varepsilon/\|\omega\|_\infty\) forces \(m_j\neq 0\), and \(\varepsilon\le\pi/2<2\pi\) forces \(m_j\) to have the same sign as \(\omega_j\). Then

\[
|m_j\omega_k-m_k\omega_j|=\frac{1}{2\pi}|\omega_j\delta_k-\omega_k\delta_j|\le\frac{\varepsilon}{2\pi}(|\omega_j|+|\omega_k|),
\]

so \(\mathrm{dist}(m_j\alpha_k,\mathbb{Z})\le(\varepsilon/(2\pi))(1+|\alpha_k|)\le\varepsilon/\pi\). The hypothesis upgrades this to \(|m_j|\ge(\gamma\pi/\varepsilon)^{N-1}\). With \(|m_j|\ge 1\) and \(2\pi|m_j|-\varepsilon\ge|m_j|(2\pi-\varepsilon)\),

\[
t\ge\frac{2\pi-\varepsilon}{\|\omega\|_\infty}\max\Bigl(1,\Bigl(\frac{\gamma\pi}{\varepsilon}\Bigr)^{N-1}\Bigr).
\]

The factor \(\varepsilon/\pi\) is the right one. Using \(|\alpha_k|\le 1\) makes it larger than \((\varepsilon/(2\pi))(1+|\alpha_k|)\) when every ratio is strictly inside the unit interval, so the constant is valid and can be pessimistic. The restriction \(\varepsilon\le\pi/2\) is stronger than the proof uses; \(\varepsilon\le\pi\) would cover the choice of \(m_k\). It is stated, and it does no harm.

**Theorem 3.8**, the shadow form of the same bound, was checked because a half-turn alignment can precede a full turn. Branch 1 inherits Theorem 3.4, and \((2\pi-\varepsilon)(\gamma\pi/\varepsilon)^{N-1}\) dominates \((\pi-\varepsilon)(\gamma\pi/(2\varepsilon))^{N-1}\). On branch 2 the same expansion with steps of \(\pi\) produces \(\mathrm{dist}(q_j\alpha_k,\mathbb{Z})\le 2\varepsilon/\pi\), hence \(|q_j|\ge(\gamma\pi/(2\varepsilon))^{N-1}\), and \(t\ge(|q_j|\pi-\varepsilon)/\|\omega\|_\infty\ge|q_j|(\pi-\varepsilon)/\|\omega\|_\infty\). The factor \(2\) in the denominator is the sum of the two phase errors. Lemma 3.7's passage from a small average to every phase is the right quantifier: \(1-\cos\) and \(1+\cos\) are nonnegative, so an average at most \(\delta\) bounds each term by \(N\delta\). The hypothesis \(1-\sqrt{1-\eta}\le(1-\cos\varepsilon)/N\) is necessary for that upgrade, and a tolerance \(\eta\) held fixed while \(N\) grows leaves it. The note says so. A fixed energy tolerance does not, by itself, push the shadow return to the joint-phase time once \(N\) is large.

---

## 5. Consistency with the two Lean files

`finite_whole_shadow_recurrence` is described accurately: a linear isometry of a finite-dimensional space, every continuous linear readout, the squared norm of the readout within \(\varepsilon\) of its initial value at arbitrarily late discrete times, by compactness, with no time estimate. (The Lean inequality is strict. For every \(\varepsilon>0\) that is the same qualitative statement.) `finite_whole_no_permanent_leak` is the companion cited in §5, and it is in that file.

The scale in the `ShadowLeak` header, \(2\pi/\Delta\omega\) for an equally spaced bath, is the scale of Theorem 2.1 once \(\Delta\omega=B/N\). The header of `BathLeak` is the one that says equal spacing is a spectral hypothesis and that the coupled matrix `starBath` has not been shown to have it. The note treats the arithmetic progression as a hypothesis, which agrees with that header, and then cites the phrase from `ShadowLeak`. Fix 3 is the correction.

`return_time_grows_with_depth` lower-bounds exact return times of \(|a_0|^2\). It does not assert that a return occurs. Theorem 2.1 does assert that the free arithmetic flow returns, at a time that grows with \(N\). Those are compatible: a return time that runs off with the depth is the opposite of a uniform physical time. The \(\varepsilon\)- and \(\eta\)-bounds are new; they are not claims that the existing Lean theorem already contains them.

The library strings for Lamb (Proc. London Math. Soc. 32, 208, 1900, doi 10.1112/plms/s1-32.1.208) and Ford, Kac and Mazur (J. Math. Phys. 6, 504, 1965, doi 10.1063/1.1704304) match `ShadowLeak.lean`, `BathLeak.lean` and `turbulence-ninefourths/docs/BRIDGES.md`. The note uses them as pointers to the infinite-bath references, which is how those files use them.

---

## 6. Checks

Hand check of each proof above. A direct recomputation, since removed, corroborated the identities. It is not a substitute for the proofs.

- Lemma 2.2, 24 values of \(N\) and 400 random angles each: the closed form agreed to \(8\times 10^{-11}\), and \(|\sum\cos(k\theta)|\,|\sin(\theta/2)|-1\) stayed negative (maximum about \(-8\times 10^{-6}\)).
- Theorem 2.4: for each \(N=2,\ldots,14\), 800 draws with \(\varepsilon\in(0,\pi/2]\) and \(\delta\in(\varepsilon/N,\varepsilon]\) produced some \(k\le N\) with \(\|k\delta\|>\varepsilon\). The case \(N=1\) is the hypothesis \(\|\delta\|\le\varepsilon\) itself.
- Theorem 2.5, grid of \(2\times 10^4\) points on \((\pi/2,3\pi/2)\), and \(2\times 10^4\) random angles with \(\|\theta\|>\pi/2\): max \(|f|\) was \(0.5625\) at \(N=2\), \(1/3\) at \(N=3\), and \(0.0365\) at \(N=32\), all below \(1/\sqrt{2}\). The \(N=2\) values \(f(\pi/2)=f(2\pi/3)=-1/2\) and \(f(\pi)=0\) match the note. The last \(\theta\in[0,\pi]\) with \(|f|\ge 1/\sqrt{2}\) was about \(0.502\) at \(N=2\) and about \(0.067\) at \(N=20\); the corresponding times \((N/B)\theta\) stay \(O(1/B)\), which is the content of fix 2.
- Lemma 3.6: \(\min_{1\le q\le 20000}|q|\,\mathrm{dist}(q\alpha,\mathbb{Z})=\gamma_\star\), difference \(0\) in floating point, attained at \(q=1\).
- Theorems 3.4 and 3.8 on \((\omega,\alpha\omega)=(1,\alpha)\): for each listed \(\varepsilon\), every integer winding up to the displayed bound was tested for a joint \(\varepsilon\)-hit (full turn and odd half-turn). Counts of early hits: \(0\). The tolerances were \(\varepsilon\in\{0.5,0.3,0.2,0.1,0.05\}\) for the full turn and \(\varepsilon\in\{0.5,0.3,0.2,0.1\}\) for the half turn.
- Theorem 3.1: 300 random vectors, dimension \(1\) to \(3\), \(n\) from \(2\) to \(5\). Every pigeonhole \(q\) lay in \(\{1,\ldots,n^N\}\) and satisfied \(\max_k\mathrm{dist}(q\beta_k,\mathbb{Z})<1/n\).
