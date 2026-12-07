# Moonshine and the Nine-Fourths Question

In monstrous moonshine, an unexpected correspondence connects the coefficients of a modular Laurent series with the dimensions (degrees of freedom) of the homogeneous pieces of one graded algebraic object. In the whole-and-cuts setting ([`Whole/CutsVsWhole.lean`](../lean/mathlib/Whole/CutsVsWhole.lean)), each cut exposes a finite-dimensional slice of a larger whole; this note and its four Lean modules test what moonshine actually establishes and what would be required for any genuine structural parallel with the two appearances of $9/4$.

**CONJECTURE (ontological reading).** A coefficient can record how many independent degrees of freedom a cut of a larger whole exposes. Moonshine supplies an exact mathematical instance of graded dimension counting. Applying that reading to other physical or computational systems is a separate claim about which cuts and degrees of freedom they possess.

---

## 1. The Classical Correspondence

Frenkel, Lepowsky, and Meurman (1988) constructed the moonshine module $V^{\natural}$ from the rank-24 even unimodular Leech lattice. Its homogeneous pieces $V^{\natural}_m$ carry linear actions of the Monster group, and Borcherds (1992) proved the Conway–Norton (1979) predictions for their graded traces. At the identity element, the trace on each piece equals its dimension:

$$\sum_{m \ge 0} \dim V^{\natural}_m \, q^{m - 1} = j(q) - 744 = q^{-1} + 196884 q + 21493760 q^2 + 864299970 q^3 + \cdots.$$

In the weight grading, the pole records the one-dimensional vacuum $V^{\natural}_0$, and $V^{\natural}_1 = 0$; the coefficients at $q, q^2, q^3$ are dimensions at weights $2, 3, 4$. Crucially, the nonidentity McKay–Thompson graded traces supply constraints across every conjugacy class of the Monster that an arithmetic match at the identity alone could never supply.

For 24 free oscillator colours, the monomial count is $\prod_{w \ge 1}(1 - q^w)^{-24} = q / \Delta(q)$ with $\Delta = \eta^{24}$; the full moonshine module combines lattice states and the orbifold twist to give $j - 744$, whose positive-index coefficients satisfy the Petersson–Rademacher asymptotic $c(n) \sim e^{4\pi\sqrt{n}} / (\sqrt{2}\, n^{3/4})$ (Petersson 1932; Rademacher 1938; Murty & Sampath 2016).

---

## 2. Lean Results (`Unification/Moonshine/`)

All four modules live under [`lean/mathlib/Unification/Moonshine/`](../lean/mathlib/Unification/Moonshine/), are registered in `Unification.lean`, and compile under Lean 4 `v4.36.0` with zero `sorry`, zero `native_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`GradedCount.lean`](../lean/mathlib/Unification/Moonshine/GradedCount.lean): forms integer formal power series of dimensions from finite-dimensional graded pieces over a field. Degreewise direct sums add series; graded tensor products give the Cauchy product. For $k$ oscillator colours, the cut at degree $n$ has one basis vector per $k$-tuple of partitions summing to $n$, with dimension equal to $[q^n]\prod_{w \ge 1}(1 - q^w)^{-k}$; at $k = 24$, multiplying by the unshifted discriminant product gives $1$.
- [`JCoefficients.lean`](../lean/mathlib/Unification/Moonshine/JCoefficients.lean): constructs $E_4 = 1 + 240\sum_{n \ge 1} \sigma_3(n) q^n$ and $\Delta = q\prod_{w \ge 1}(1 - q^w)^{24}$ in truncated integer arithmetic, removes the leading $q$ before inversion, and checks the coefficient list $1, 744, 196884, 21493760, 864299970$ of $q j$ through degree 4, linking to Mathlib's analytic $E_4$ and $\Delta$ $q$-expansions via $1728\Delta = E_4^3 - E_6^2$.
- [`McKay.lean`](../lean/mathlib/Unification/Moonshine/McKay.lean): checks the first three McKay identities over $\mathbb{N}$ using the four Monster class-$1A$ character degrees $1, 196883, 21296876, 842609326$ as data, records the identity-trace part of Borcherds' theorem and the Rademacher–Petersson asymptotic as explicit cited hypotheses, and proves an elementary super-polynomial lower bound on partition counts ($p(n) \ge 2^{\lfloor\sqrt{n}\rfloor - 1}$ for large $n$, beating every $C n^d$), which carries over to every positive number of oscillator colours.
- [`NineFourthsGraded.lean`](../lean/mathlib/Unification/Moonshine/NineFourthsGraded.lean): assigns one coordinate per cascade cell in the grade-$n$ cut. If the count is asymptotic to $c n^a$ with $c > 0$, then $\log([q^n] C(q)) / \log n \to a$, instantiated by $\lceil n^{9/4} \rceil$. In the ledger formulation, when a finite count tracks the mesh volume $\mathrm{Re}^{9/4}$ up to an asymptotically positive constant and $\mathrm{Re}$ has logarithmic exponent $a$ in $n$, the count has exponent $9a/4$ (giving $9/4$ at $a = 1$).

For the real radial singularity, $[q^n] C(q) \sim c n^{9/4}$ implies $C(q) \sim c\,\Gamma(13/4)(1 - q)^{-13/4}$ as $q \uparrow 1$ via the polylogarithm expansion (DLMF 25.12.12).

---

## 3. What Would Make the Nine-Fourths Parallel Hold?

**CONJECTURE.** Do algebraic matrix multiplication (tensor-rank exponent $\omega = 9/4$) and the cascade cell count arise from two gradings of one shared mathematical object, analogous to how moonshine relates dimension counts and modular coefficients? `NineFourthsCommonWhole` states the proposed graded linear data as an explicit structure taking the algebraic exponent as a premise (see [`RootNineFourths.lean`](../lean/mathlib/Unification/RootNineFourths.lean)).

A genuine correspondence would require an independent construction of the shared object whose structure generates both gradings and predicts testable cut-level identities beyond a single matching asymptotic exponent. By contrast, matching a logarithmic exponent is one asymptotic statistic; moonshine provides coefficient-by-coefficient identities and a full family of equivariant traces. Moreover, the elementary growth theorem in `McKay.lean` already separates the super-polynomial oscillator series from any polynomially growing cascade count.

---

## 4. References

- J. H. Conway & S. P. Norton (1979), *Monstrous Moonshine*, *Bull. London Math. Soc.* **11**, 308–339, DOI `10.1112/blms/11.3.308`.
- I. Frenkel, J. Lepowsky & A. Meurman (1988), *Vertex Operator Algebras and the Monster*, Academic Press, Pure and Applied Mathematics 134.
- R. E. Borcherds (1992), *Monstrous moonshine and monstrous Lie superalgebras*, *Invent. Math.* **109**, 405–444, DOI `10.1007/BF01232032`.
- T. Gannon (2006), *Moonshine beyond the Monster*, Cambridge University Press, DOI `10.1017/CBO9780511535116`.
- J. F. R. Duncan, M. J. Griffin & K. Ono (2015), *Moonshine*, *Res. Math. Sci.* **2**, 11, DOI `10.1186/s40687-015-0029-6`.
- J. F. R. Duncan, M. J. Griffin & K. Ono (2015), *Proof of the umbral moonshine conjecture*, *Res. Math. Sci.* **2**, 26, DOI `10.1186/s40687-015-0044-7`.
- H. Petersson (1932), *Acta Math.* **58**, 169–215, DOI `10.1007/BF02547776`.
- H. Rademacher (1938), *Am. J. Math.* **60**, 501–512, DOI `10.2307/2371313`.
- M. Ram Murty & K. Sampath (2016), *Kyushu J. Math.* **70**, 83–91, DOI `10.2206/kyushujm.70.83`.
- J. H. Conway, R. T. Curtis, S. P. Norton, R. A. Parker & R. A. Wilson (1985), *ATLAS of Finite Groups*, Clarendon Press.
