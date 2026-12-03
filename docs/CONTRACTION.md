# Tensor contraction, the ETH preprints, and this library

Written 3 December 2026, after the announcements of 30 November. It records what the new counting results do and do not say about the results proved here. Nothing on this page is a new theorem of the library. The one mathematical addition is the proposed remark in section 6, which is a three-line check and is not formalised.

Every quotation and number below was read in the source file named beside it. Sources that were only seen as search summaries are listed as not read in section 9.

## 1. Two results that are easy to confuse

**Matrix multiplication.** OpenAI, *The matrix-multiplication exponent is nine-fourths* (24 November 2026): $\omega = 9/4$ over every field. This is a statement about a bilinear map on symbolic inputs: the fewest products of linear forms that return the entries of $AB$, or the rank of a three-tensor. The note's Theorem A is a statement of the same kind: one evaluation of the Euler–Zeitlin field $W \mapsto [\Delta^{-1}W, W]$ needs $N^{\omega-o(1)}$ products and no fewer.

**Tensor contraction.** OpenAI, *The Exponential Time Hypothesis is False* (17 October 2026, revised 25 October 2026), Appendix D. The source defines a Boolean tensor network as a bipartite multigraph whose edges carry one bit each, with a ring element $T_v$ for every vertex and every assignment of its ports, and its contraction as

> $Z=\sum_{x\in\{0,1\}^{E(G)}}\prod_{v\in V(G)} T_v(x|_{\delta(v)})$.

The theorem (label `thm:tensor-contraction`, `build/quantitative-reduction.tex` at commit `3344da5`): if the network has at most $Cs$ edges, maximum degree at most $\lceil s^{9/10}\rceil$, polynomially many vertices, entries in $(\mathbb Z/2^{P_0}\mathbb Z)[V]/(V^\ell)$ each computable in time $(s+\mathcal L)^b2^{As^{9/10}}$, then $Z$ can be computed exactly, deterministically, in $(s+\mathcal L)^{O(1)}\,2^{O(s/\sqrt{\log s})}$ bit operations and polynomial space.

That is a different object. $Z$ is a sum over $2^{E}$ assignments of one fixed network. The summands are arbitrary functions of the bits at a vertex. Nothing in it is a product of two matrices, and nothing in it is symbolic.

## 2. Why neither result bounds the other

| | Matrix multiplication, Theorem A | Boolean contraction |
| --- | --- | --- |
| What is computed | a bilinear map, on indeterminates | one integer, for one fixed network |
| What is counted | products of two non-constant quantities | bit operations |
| Allowed steps | addition and multiplication in a field | any Boolean function of a vertex's ports |
| Naive cost | $N^3$ (schoolbook) | $2^{s}$ (sum every assignment) |
| Proved cost | $N^{\omega}$, and no circuit does better in this model | $2^{O(s/\sqrt{\log s})}$ |
| Size of the gain | a power: $N^{3}/N^{9/4}=N^{3/4}$ | a factor in the exponent only: $2^{s}$ against $2^{s(1-o(1))}$ |

The last row is worth keeping in view. The counting result removes an $o(1)$ fraction of the exponent. The matrix result removes a fixed power. Both are cases where a whole costs less than summing its parts, and they are not the same size of effect.

The two results cannot contradict each other, and this library's lower bound does not extend to the contraction model:

- Theorem A prices products in a field. A vertex tensor that is an arbitrary Boolean function is not a product, so a contraction algorithm is not a circuit of the kind Theorem A bounds.
- The contraction theorem returns one number. One evaluation of the field returns $N^2$ numbers. There is no reading of the theorem under which it evaluates the field.

## 3. What a problem must look like to use the contraction step

The conditional Ring-LWE derivation (ChatGPT with Nigel Smart, *Conditional Subexponential Attacks on Structured Learning with Errors*, 21 November 2026, read in full) is the worked example, and its own list of what it needs is the clearest statement of the conditions:

1. **A small unknown.** The question is search: recover a secret $s\in\{0,1\}^n$ from public samples. Everything else in the network is determined by the secret and the public data.
2. **A near-linear verifier.** The constraints must be checked with $O(\text{size of instance})$ edges and low degree. This is the step that carries the whole argument. For the ring $\mathbb Z[X]/(X^n+1)$ it costs a triadic transform in an auxiliary ring and gives $O(mnr)$ edges. The authors state that for dense LWE "the public map lacks the proved convolution encoding" and that "the direct verifier is too large". A generic circuit-to-SAT reduction does not preserve subexponentiality.
3. **A unique answer.** Each candidate has exactly one extension, so counting finds it with $n+1$ counting calls.
4. **Hidden constants.** The bound is $2^{O(s/\sqrt{\log s})}$ with constants that the theorem does not give. The authors write: "Merely setting $KA=1$ is not a security estimate."
5. **A start-up size.** From the ETH appendix (`build/quantitative-contraction.tex`): $\varepsilon = 1/(128\cdot1024) = 2^{-17}$ and the root valuation parameter is $u_0=\lfloor\varepsilon\lambda\rfloor$ with $\lambda=\lceil\log_2 s\rceil$. It is zero until $\lambda \approx 2^{17} = 131072$. One sufficient inequality of the proof, $\lambda^{4/5}\le u$, needs $\lambda\ge 2^{85}$. These are scales of $\log_2 s$, not of $s$.

Their conclusion is conditional and asymptotic: no concrete crossover, and no revision of the security of any deployed parameter.

## 4. Does the Euler–Zeitlin bracket host the contraction step?

No route is known to us, and the conditions say why. This is an assessment, not a theorem.

- **Condition 1 fails as stated.** Evaluation has no unknown. $W$ is given, $\Delta^{-1}W$ is computed from it, the output is determined. There is nothing to search for and nothing to count.
- **Condition 2 is the open part.** The bracket multiplies two dense $N\times N$ matrices and returns $N^2$ numbers. Whether a claimed evaluation can be checked by a network of $o(N^3)$ edges, with exact arithmetic and no randomness, is not settled here. The one cheap check we know is randomised (section 6).
- **Condition 5 fails for every simulated flow.** The saving starts near $\log_2 s \approx 131072$. A flow resolved into $N$ modes has $N^2$ entries, and no matrix that exists is near that scale.

The natural objection is that the gain would appear in a sum over histories rather than in one evaluation. We have not found such a formulation of the matrix fluid and do not assert that none exists.

**Consequence for the claims of this library.** "The dynamics cannot be more efficient than matrix multiplication" is exact as a count of products in a field. In Boolean gates it is proved for no case here. The following is a derivation of the author of this page, not checked against the literature and not formalised: over the two-element field every binary Boolean gate $g(x,y)$ equals $a+bx+cy+dxy$, so a Boolean circuit with two-input gates is an arithmetic circuit with at most one multiplication per gate, and by the homogeneous-component argument the note already uses (the "rank at most $2L$" step of the time-step remark) a bilinear map that needs $R$ products needs at least $R/2$ gates. That covers the two-element field only where Theorem A is available there, which the note does not state. For real arithmetic at fixed precision no Boolean lower bound is claimed. The first step (every gate is one multiplication) is proved in `Whole/BoolGates.lean` as `Whole.zmod_two_gate`; the step from a circuit to products of linear forms is not formalised, so no gate lower bound is claimed.

## 5. Where the equality can break, and where it cannot

Theorem A is an equality: one evaluation costs exactly what matrix multiplication costs, for all three Laplacians. The search for a bracket that is strictly harder is therefore a search outside that statement. Four exits, in order of how near they are:

1. **Another question on the same bracket.** Given $Y$, find $W$ with $[\Delta^{-1}W,W]=Y$. This is quadratic in $W$, and we know nothing about its cost, its number of solutions, or the literature on it. It is the only problem near the field with the shape of a one-way function (cheap to check, section 6; cost to solve unknown). Nothing here is a claim that it is hard.
2. **Another model.** Section 4: Boolean gates at fixed precision.
3. **Another bilinear map.** A map on spaces of side $m$ whose product count is proved to exceed $m^{\omega/2}$, the matrix product's count in terms of its own side. Whether such a map is known is a literature question we have not searched. We do not assert that it is open.
4. **Not this one.** Inside the rank of the Zeitlin bracket the equality holds, by Theorem A and by Lim and Ye for the bracket with free arguments.

## 6. Proposed remark: checking an evaluation costs what a cut costs

It is in the note as Remark~(checking an evaluation), on the same branch as this page, and is not formalised. It is the smallest statement that separates producing the whole from reading it.

> **Remark.** Producing $Q_N(W)$ needs $N^{\omega-o(1)}$ products. Checking a claimed value costs $O(N^2)$ per probe. Let $M=\Delta^{-1}W$ and let $Y$ be any $N\times N$ matrix over the same field. Draw $r$ uniformly from the field's $N$-dimensional space and compare $M(Wr)-W(Mr)$ with $Yr$. This is five products of a matrix with a vector, $5N^2$ multiplications, besides the $O(N^2\log N)$ for $M$. If $Y\ne[M,W]$ then $Y-[M,W]$ has a nonzero row, its product with $r$ is a nonzero linear form, and it vanishes with probability at most $1/q$ in a field of $q$ elements. Independent probes multiply the bound.
>
> The check returns one vector. It does not return the field, and Theorem A is not weakened. The asymmetry is between writing $N^2$ numbers and testing $N$ of their linear combinations; it is a factor $N^{\omega-2}$, a fixed power, and it is randomised. It is not a one-way function: the forward direction is polynomial either way.

## 7. The primes module: what it claims

`Unification/Primes.lean` proves three things and labels the rest as context.

- **(R1)** $n\mapsto n.\mathrm{factorization}$ is a monoid isomorphism from $(\mathbb N^+,\times)$ to finitely supported functions on the primes (`primeFactorization_bijective`).
- **(R2)** The partition function of the Riemann gas factorises over finite subsystems (`finiteSubsystemPartition_eq_prod`).
- **(R3)** Every closed walk factors uniquely into a primitive closed walk and a repetition count (`existsUnique_primitive_factorization`).
- `RiemannHypothesisContext` and `WeilExplicitFormulaContext` are propositions stated without proof.

The module contains no theorem about the cost of factoring an integer, about primality testing, or about any cryptographic scheme. Unique factorisation says that a factorisation exists and is unique. It says nothing about the work of finding it. The announcements of November 2026 concern lattice problems and do not touch anything proved here, and nothing proved here bears on them. The module's bridge to the spine is by way of codes and records (`Primes.primes_bridge`), not arithmetic difficulty.

## 8. Addendum (same day): what stands next to Theorem A in the literature

A referee's first objection to Theorem A is a paper that already reports a cost below cubic for this model. We found one and the note now has a remark for it (Remark "(Low-rank approximations)").

- C. Pagliantini, *Geometric low-rank approximation of the Zeitlin model of incompressible fluids on the sphere*, arXiv:2412.08182 (11 Dec 2024, v3 22 Aug 2025). **Read: the abstract only; the paper was not read.** The abstract says the method uses "a time-dependent low-rank factorization of the vorticity matrix", that "the approximate flow remains isospectral and Lie--Poisson", and that the cost "scale[s] quadratically with the order of the vorticity matrix and linearly if a further approximation of the stream function is introduced".
- Why it is not a counterexample: Theorem A says an exact evaluation of $Q_N$ for every $W$ in $O(N^2)$ products would force $\omega=2$. Her method is presented as an approximation, so it returns another field. The two results agree.
- What the full paper would settle, and we have not checked: whether her field agrees with $Q_N$ on any class of $W$; what the error is as a function of the rank; and how she phrases the relation to the open problem of Cifani, Viviani and Modin. Before any submission these three must be read in the paper, not the abstract.

Other searches this session, seen as search summaries only and not relied on for any claim: no paper surfaced that gives a lower bound for a Lie--Poisson or isospectral vector field in terms of $\omega$. That is the absence of a hit in two searches, not a proof of novelty.

## 9. Sources

Read in full from the source: `openai/math` at commit `3344da599` (`build/quantitative-reduction.tex`, `build/quantitative-contraction.tex`); the Ring-LWE derivation at `nigelsmart.github.io/Sub-Exp-LWE/main.pdf`; Anthropic's post of 30 November 2026 and the CIRG and Cloudflare statements of the same day.

Not read, and not relied on above: the Anthropic lattice preprints (not public at the time of writing); the ECDLP preprint; the factoring preprint circulated as `2610.00711`; the two ePrint reports 2026/2420 and 2026/3020. Aaronson's, Schneier's and the Hacker News commentaries were seen as search summaries only.
