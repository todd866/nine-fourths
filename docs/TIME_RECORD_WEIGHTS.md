# Which weights does a record of time see?

The [planar oscillator construction](OSCILLATOR_WEIL.md) derives the completed zeta function from a ground-referenced gap measurement. A randomized-rate control preserves theta reciprocity while adding off-line zeros. The same study gives a finite-detector realization of the real-place response.

Two gases evolve with exactly the same set of frequencies, log n. A single preparation can give identical return signals in both. A measurement that samples all thermally occupied states distinguishes them. The ordinary and 27-state thermal traces then give opposite signs for the same Weil probe. The comparison identifies a physical choice that matters before invoking any hypothesis about zeros.

## From an infinite orbit to a weight

Use units with ℏ = 1 and let H have energy log n with finite multiplicity d(n). Write Pₙ for the orthogonal projection onto that energy and U(t) = exp(−itH). A normalized vector v records a complex return amplitude

$$
C_v(t)=\langle v,U(t)v\rangle=\sum_{n\ge1} w_n e^{-it\log n},\qquad w_n=\|P_n v\|^2.
$$

The measured signal determines every weight, given the energy labels and a calibrated phase reference. Multiply by exp(it log m) and average over 0 ≤ t ≤ T. The multiplier on the mth coefficient is one. Every other multiplier tends to zero by integrating its exponential. Each multiplier has absolute value at most one and the weights sum to one, so a summable tail bound gives the infinite-time limit wₘ. This is a statement about an ideal complex amplitude and unlimited observation time. Finite, noiseless samples suffice for finitely many known levels when their sampled phases are distinct, as proved by Lagrange interpolation in Lean. [Finite sampling and return kernels](../lean/mathlib/Unification/CyclicTimeRecord.lean)

This also gives a precise meaning to “one distinguishable clock per frequency.” The same averages applied to U(t)v converge in norm to Pₘv, by orthogonality and the same tail bound. The closed span of all time translates of v is therefore the direct sum of the lines through its nonzero projections. Even an eleven-dimensional eigenspace contributes just one line to this span. With nonzero projection at every energy, the trace of exp(−sH) restricted to this span is ζ(s) for either gas when Re s > 1. The scalar return amplitude still carries preparation-dependent weights. Selecting the trace over this span is an additional rule for forming a record.

For several preparations vᵢ there is a measurable intermediate choice. Apply the same frequency average to each cross-return ⟨vᵢ,U(t)vⱼ⟩. At label n this recovers the Gram matrix Gₙ with entries ⟨Pₙvᵢ,Pₙvⱼ⟩. Its rank is the number of independent directions those preparations resolve at that energy. One preparation gives rank one at each visible line. Preparations spanning an entire energy space give rank d(n). An internal clock model could specify which preparations the system can generate and thereby predict these ranks.

A different readout prepares a purification of the Gibbs state at calibrated β > 1. Evolving one copy and comparing it to the preparation gives Cβ(t) = Z(β+it)/Z(β). Each microscopic state at energy log n contributes equally, giving wₙ = d(n)n⁻ᵝ/Z(β). When d(1) = 1, the observable ratio nᵝwₙ/w₁ recovers d(n). This uses a phase-sensitive comparison across times. A single expectation of a static observable in a stationary thermal state would be constant. The logarithmic Hamiltonian and the time parameter are inputs to this calculation. Deriving either from condensation would require a dynamical model. [Physical model and β = 1 boundary](PHYSICAL_PRIME_CLOCKS.md)

## From counts to prime weights

For the ordinary gas, independent occupation numbers at the primes give exactly one state per integer by unique factorization. The control adds 27 distinct states, with scale labels 1 (one state), 16 (ten), and 256 (sixteen). A label r contributes at total scale n exactly when r divides n. The result is

$$
d_{27}(n)=1+10\mathbf{1}_{16\mid n}+16\mathbf{1}_{256\mid n},\qquad
Z_{27}(s)=\zeta(s)(1+2\,16^{-s})(1+8\,16^{-s}).
$$

To obtain the coefficients b(n) of −Z′/Z from either measured multiplicity, use the identity Z(−Z′/Z) = −Z′. Matching Dirichlet coefficients gives

$$
d(n)\log n=\sum_{m\mid n} b(m)d(n/m).
$$

The equation determines b(n) recursively since d(1) = 1. With one copy of every frequency it gives b(pᵏ) = log p for k ≥ 1 and zero away from prime powers. The log of the Euler factor first counts the kth repetition with weight 1/k. Differentiating its exponential contributes k log p, leaving the primitive frequency log p. For the full control trace the extra coefficient at n = 16ᵏ is L(−1)ᵏ⁻¹(2ᵏ+8ᵏ), where L = log 16. Every other coefficient stays unchanged. The coefficients in the explicit formula are then b(n)/√n, from evaluating the log-scale translates at the center of reflection. Choosing that centering is part of the completed explicit formula. The thermal observation takes place at β > 1. [Connected weights and exact Lean checks](../lean/mathlib/Unification/TimeRecordWeights.lean)

| Label n | Ordinary count | Control count | Ordinary b(n) | Control b(n) |
|---|---:|---:|---:|---:|
| 2 | 1 | 1 | log 2 | log 2 |
| 16 | 1 | 11 | log 2 | 41 log 2 |
| 256 | 1 | 27 | log 2 | −271 log 2 |

## A direct test of the complete Weil form

Write u for log scale. Take a triangular pulse h(u) = max(1−|u|/w,0) of half-width w = 1/5 and compare it to a copy delayed by 2L. Set f(u) = h(u)−h(u−2L). Write g for its autocorrelation and H(z) for the Fourier transform of g with exponential exp(izu). The autocorrelation is real and even, with g(0) = 4w/3, g(2L) = −2w/3 and g(kL) = 0 at every other positive integer k. Its transform is entire with O((1+|Re z|)⁻⁴) decay in each fixed horizontal strip, sufficient for the explicit formula. The physical time t in the gas and the explicit-formula coordinate u have different definitions. [Guinand–Weil explicit formula, Lemma 2.2](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2023/files_CTF-2023/05-Carneiro-Milinovich.pdf#page=7)

With the convention Q = Σρ H((ρ−1/2)/i), the ordinary answer includes both pole evaluations H(±i/2), the real-place term, and the sum −2Σ b(n)g(log n)/√n. The checker obtains every b(n) directly from the sector counts above. Only n < exp(6) can contribute. It evaluates the real-place term in log coordinates as

$$
[\psi(1/4)-\log\pi]g(0)+2\int_0^\infty
\frac{e^{-u/2}[g(0)-g(u)]}{1-e^{-2u}}\,du ,
$$

using the digamma integral and ψ(1/4) = −γ−π/2−3 log 2. Interval bounds cover the first cell, the spline on each remaining cell through u = 6, and the infinite tail. The exponential factor in the symmetric completion exp((s−1/2)L)A(s) adds 2L g(0) to the control answer, in addition to its changed prime weights. This term also follows directly by Poisson summation over the two evenly spaced rows of added zeros. [Digamma integral](https://dlmf.nist.gov/5.9#ii)

| Same pulse comparison | Interval enclosing the full result |
|---|---:|
| Ordinary trace, or trace on the full-support cyclic subspace | 0.080 < Q < 0.092 |
| Full 27-state control trace | −1.584 < Q < −1.571 |

The change is exactly −3wL. The completed factor adds 2L g(0) at zero lag, while only the change at n = 256 survives at positive lag. All pole and gamma contributions are included. No zero tables or RH assumption enter this calculation. A second test uses a smooth compactly supported probe whose transform annihilates both poles. It bounds the sums over the zeros, including all tails, and again obtains opposite signs. These are two different probes. Both physical return kernels, on the other hand, are positive semidefinite because their entries are inner products of time-translated preparations. [Interval calculation from the primes](../check/verify_weil_record_primes.py) · [Independent smooth probe on the zeros](../check/verify_weil_record.py) · [Weil positivity and the archimedean term](https://arxiv.org/abs/2006.13771)

## What a dephasing experiment would detect

The phases exp(it log p) match for every prime and every t in both gases. Every statistic formed only from those phases, including the recurrence of any first k clocks, is identical. The 27-state gas even retains an Euler product, with one changed local factor, and the reflection symmetry of its completion. Its added zeros have real parts 1/4 and 3/4. The local factor was deliberately modified, so this comparison tests the broad Euler-product assumption and does not contradict any RH statement for a specified class of arithmetic L-functions. Reflection pairs these two rows within the spectrum of one system. [Exact control and zeros](../lean/mathlib/Unification/PrimeGasControl.lean)

There is a weighted version of the proposed test that separates the two examples at arbitrarily large scales. Let c(n) denote the Dirichlet coefficients of 1/Z(s) and M(N) their partial sums. The ordinary gas gives the Möbius function, so c(16ᵏ) = 0 for k ≥ 1. For the control, the reciprocal local factor at 2 is (1−z)/[(1+2z⁴)(1+8z⁴)] with z = 2⁻ˢ. Only its constant numerator term contributes at degree 4k. Consequently

$$
c_{27}(16^k)=(-1)^k\sum_{j=0}^k 2^j8^{k-j}
=(-1)^k\frac{8^{k+1}-2^{k+1}}6 .
$$

The jump in M at n = 16ᵏ has magnitude at least 8ᵏ = n³ᐟ⁴. At least one of |M(n)| and |M(n−1)| therefore exceeds or equals n³ᐟ⁴/2. For every ε < 1/4 this rules out an O(n¹ᐟ²⁺ᵋ) bound for the control. The ordinary RH-equivalent estimate is M(x) = Oε(x¹ᐟ²⁺ᵋ) for every ε > 0. Vanishing at this particular prime-power sequence supplies no upper bound for the ordinary sum over *all* integers. The control demonstrates how a single local multiplicity defeats a dephasing argument that uses only frequency independence. [Reciprocal-coefficient proof](../lean/mathlib/Unification/TimeRecordMobius.lean) · [Soundararajan on partial sums of Möbius](https://arxiv.org/abs/0705.0723)

## Self-duality on two coordinates

There is a short way to see what the finite-field analogy would require. Write the added factor as det(I−16⁻ˢD) with D = diag(−2,−8). Divide D by √16 to get V = diag(−1/2,−2). Its eigenvalues form a reciprocal pair. In fact V*JV = J for the matrix J with ones off the diagonal and zeros on it. This pairing has one positive and one negative eigenvalue. A positive definite invariant pairing would force the eigenvector with multiplier −2 to have squared length both four times its original value and equal to it. Thus this *same* two-dimensional operator has the duality and fails the positivity test.

A comparison within the same family makes the distinction measurable in the local factor. For A(s)=(1+a16⁻ˢ)(1+b16⁻ˢ) with a,b positive and ab=16, reflection exchanges the two rows of zeros. Both rows lie on Re s=1/2 exactly when a=b=4. The 27-state choice is a=2, b=8. This determinant represents a factor of the partition function. Physical time evolution on the states of the gas is unitary in both choices. A physical derivation has to explain which operator acts on the zero modes and why its normalized action preserves a positive metric.

## The physical question this leaves

For a curve over a finite field, the zeta function identifies the reciprocal numerator roots with Frobenius eigenvalues on its first cohomology, and the purity theorem gives those eigenvalues absolute value √q. A physics analogue needs both ingredients on the same record space. One precise target is a map f ↦ X_f, derived from the preparation, the evolution and a specified observable algebra, such that Qζ(f) = ω(X_f* X_f) for all admissible probes. The trace on the orbit of one full-support preparation already explains how unresolvable ancillary copies disappear. It still needs an independently derived observable for the poles, the real-place term, and the signed connected prime terms together. A negative Weil value for a passive equilibrium gas has no work interpretation until such an operational identification is made. [Deligne on Frobenius eigenvalues](https://www.numdam.org/item/PMIHES_1974__43__273_0/) · [Pusz and Woronowicz on cyclic work and passivity](https://doi.org/10.1007/BF01614224)

## What the equilibrium transition selects

Take the Bost–Connes dynamical system and tensor it with the **uncoupled** 27-state matrix system at the three energies 0, L and 2L, where L = log 16. This specifies the dynamics whose equilibrium states are being compared. For every finite β > 0, each equilibrium (KMS) state of the product has the form φ ⊗ gβ. Here φ is an equilibrium state of Bost–Connes and gβ is the unique finite Gibbs state of the added system. To see this, use matrix units in the energy basis of the finite factor. Invariance under diagonal unitaries that commute with its Hamiltonian forces all off-diagonal matrix coefficients of an equilibrium state to vanish. The KMS identity applied to a pair of opposite matrix units fixes the ratio of their diagonal functionals to exp(−β(Eᵢ−Eⱼ)). Summing the diagonal functionals gives φ. Conversely every such product satisfies KMS. Thus even choosing an extremal broken-symmetry phase of Bost–Connes at β > 1 leaves the same finite Gibbs state. At β = 1 the infinite partition trace diverges, while the algebraic equilibrium state still exists and is unique. [Bost and Connes, §1 and Theorem 5](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1994-1998/M_95_38/M_95_38_web.pdf)

At β = 1 the three ancillary energy probabilities are **16/27, 10/27 and 1/27**, respectively. Each microscopic state in the middle sector has probability 1/27 and each in the upper sector has probability 1/432. The density is scalar within each sector. Any rule for selecting a projector using only the block Hamiltonian and its Gibbs density must respect unitary changes of basis in that block. Commuting with all these changes forces the projector to be zero or the identity. In particular neither the tenfold nor the sixteenfold block has a preferred ray. This is a derivation of equilibrium weights and a restriction on any proposed selection of a basis. [Block symmetry proof](../lean/mathlib/Unification/EquilibriumClockSymmetry.lean)

An energy-only clock resolves the energy label. More can be resolved if the apparatus can access the whole observable algebra. In the bare Bost–Connes C*-algebra the observables fixed by time evolution commute (Proposition 20). In the product, all matrices acting inside the tenfold level are fixed observables, including noncommuting pairs. For example, take Pauli X and Z on any two of the ten states, extended by zero elsewhere. The squared commutator is four times the projection onto those two states. Its mean at β = 1 is 8/27. The existence of such a pair is intrinsic. Selecting a pair specifies a measurement without imposing a pure-state preparation. It detects internal degrees of freedom that have no effect on the clock frequency. [Bost–Connes, Proposition 20](https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/CONNES/1994-1998/M_95_38/M_95_38_web.pdf#page=28)

There is also a direct equilibrium count in the infinite system. Let V count the total power of two in the scale label. The Bost–Connes isometry μ₂ has time phase 2ⁱᵗ. KMS and μ₂*μ₂ = I give probability 2⁻ᵏᵝ for the range of μ₂ᵏ. With q = 2⁻ᵝ the probability of exact base valuation k is (1−q)qᵏ. An ancillary state of dyadic shift j = 0,4,8 has probability qʲ/A(β), so at fixed V = v each eligible microscopic alternative j ≤ v contributes the same probability (1−q)qᵛ/A(β). At β = 1 the event V = 4 has probability 1/32 in the ordinary system and 11/54 in the product. Conditional on that event, each of the eleven allowed ancillary alternatives has probability 1/11. These projections make sense at criticality without dividing by the infinite partition trace or conditioning on one exact integer of vanishing weight. [Dyadic KMS calculation](../lean/mathlib/Unification/CriticalClockSectors.lean)

### A squared norm obtained without choosing a pure state

The invariant vector Ω representing equilibrium in its GNS Hilbert space is fixed by equilibrium time evolution. Smearing that vector alone against the pulse difference f gives zero since ∫f = 0. Correlations of an observable X instead evolve the vector XΩ and depend on X. A different canonical readout comes from the one-sided thermal return Cβ(t) = Z(β+it)/Z(β), measurable by evolving one copy of a purification in the trace-class regime. The two readouts describe different experiments. [State-defined time](https://arxiv.org/abs/gr-qc/9406019)

In the one-sided readout there is a canonical answer to *which combination* of the copies acts as one clock. In the Hilbert space of Hilbert–Schmidt operators, the equilibrium vector is Ωβ = exp(−βH/2)/√Z. Let Pₙ project onto the energy log n of multiplicity d(n). The component of Ωβ in that block is proportional to its identity Pₙ. Its normalized direction is **Pₙ/√d(n)**. For example, at n = 16 it is I₁₁/√11. In a doubled-space description the same direction is the normalized sum of the eleven matching pairs. It is invariant under a simultaneous basis change and its conjugate. This canonical collective vector lives in the space of operators, and the invariant-projector theorem above applies to microscopic vectors in the original energy space.

Left time translation only gives these block identities distinct phases. The long-time frequency averages proved earlier isolate each one. Their closed span is therefore exactly one line per n, independent of β > 1. The unweighted partition trace on this span is ζ(s) in both models for Re s > 1. The squared overlap of the actual thermal vector with its nth line is d(n)n⁻ᵝ/Z, so a return-amplitude measurement still carries the multiplicity. The span has a constant limit from β > 1 within this representation. At β = 1 the infinite Gibbs state has no normalized Hilbert–Schmidt representative of this form. This construction uses the one-sided thermal readout and can already be performed away from the phase transition.

Put ε = β−1 and approach criticality from ε > 0. At a fixed nonzero t the one-sided return tends to zero in either gas. On the shrinking time scale t = ετ both gases have exactly the same normalized limit

$$
K(\tau)=\lim_{\varepsilon\downarrow0} C_{1+\varepsilon}(\varepsilon\tau)
=\frac1{1+i\tau}=\int_0^\infty e^{-y}e^{-i\tau y}\,dy.
$$

Indeed a simple pole with residue R gives εZ(1+εz) → R/z. Dividing the result at z = 1+iτ by its value at z = 1 cancels R. This is the characteristic function of the limiting rescaled energy εH. It captures a property of the equilibrium transition common to both gases. Information about the finite factor survives in other observables, including V above. [Lean proof of both critical limits](../lean/mathlib/Unification/CriticalClockLimit.lean)

The kernel gives a genuine squared norm N(f) = ∫₀^∞ exp(−y)|F(y)|²dy, with F the Fourier transform of f. Use the same calibrated pulse as the Weil test, now evaluated in the rescaled time variable. For width w = 1/5 and separation D = 2L, the squared Fourier amplitude is 2w² sinc⁴(wy/2)(1−cos(Dy)), where sinc(x) = sin(x)/x with continuous value one at zero. Hence N(f) ≤ 2w²D²/(1+D²) < 0.080 by the elementary Laplace transform of cosine. Integration of the compact pulse autocorrelation against Re K gives a tighter interval:

| Quantity on the same pulse | Enclosure |
|---|---:|
| Squared norm of the rescaled equilibrium return, both gases | 0.0762 < N < 0.0767 |
| Full ordinary Weil form | 0.080 < Q < 0.092 |
| Full 27-state Weil form | −1.584 < Q < −1.571 |

The negative value rules out any positive-Hilbert-space squared-norm representation for the full modified form on all probes. The quantitative mismatch with ordinary ζ tests this particular normalized equilibrium kernel and identification of probes. One can obtain an abstract squared norm for ordinary ζ from a theorem placing its zeros on the critical line, by summing squared Fourier values at those zeros. That construction takes the zero spectrum as input. A physical derivation would need a specified coupling and a map from probes to observables that reproduces the complete ordinary explicit formula. [Same-probe interval check](../check/verify_critical_record.py) · [Weil form](https://arxiv.org/abs/2006.13771)

### A bound for every fixed clock vector

For any strongly continuous unitary time evolution U(t) and any fixed finite-norm vector v, the squared response to f satisfies ‖∫f(t)U(t)v dt‖² ≤ ‖v‖²‖f‖₁². The ordinary Weil form violates this bound on a family of short probes, even with both poles removed. This obstruction also applies to v = XΩ for a fixed bounded observable X.

Let h_w be a nonnegative triangular pulse on [−w,w] scaled to integral one. Put a = log(3/2), B = a/2, c = 1/[2 cosh(a/2)] and f_w(u) = h_w(u)−c[h_w(u−a)+h_w(u+a)]. Its Fourier multiplier 1−2c cos(az) vanishes at z = ±i/2, and ‖f_w‖₁ ≤ 1+2c < 2 uniformly in w. The autocorrelation g_w is supported within 2w of 0, ±a and ±2a. For small w these intervals miss every log n with n ≥ 2 since exp(a) = 3/2 and exp(2a) = 9/4. On [2w,B] the autocorrelation vanishes. Everywhere g_w(0)−g_w(u) ≥ 0 by Cauchy–Schwarz. The real-place integral above therefore gives the unconditional lower bound

$$
Q_\zeta(f_w)\;\ge\;g_w(0)\left[\psi(1/4)-\log\pi+e^{-B/2}\log\frac{B}{2w}\right].
$$

Here the positive kernel on that interval is at least exp(−B/2)/u, and g_w(0) = (1+2c²)2/(3w) when the three pulses are disjoint. Thus Q grows without bound while every fixed-vector response remains bounded. At w = 2⁻¹⁶ the interval calculation gives **Q > 160,000** and the squared response of any unit vector is **less than 4**. For a nonnegative unit-integral smooth pulse supported on [−w/2,w/2], Cauchy–Schwarz gives squared norm at least 1/w. Its narrower support preserves all the bounds and increases the displayed Weil lower bound by a factor of at least 3/2. The same benchmark for smooth probes therefore exceeds 240,000. This uses the archimedean term directly and assumes no zero location. It leaves open realizations using a trace, an unbounded field or a different observable determined by each probe. [Narrow-probe certificate](../check/verify_critical_record.py)

The follow-up derives a real-scale mode trace, couples it to integer clock labels and compares both complete forms with independently summed zeros. [Scale-mode trace and control test](SCALE_MODE_TRACE.md)

## Reproduction

From the authoring repository, run the three checks below. The prime-side check uses mpmath interval arithmetic. The zero-side rational bound uses only the Python standard library. From ontology/formal-mathlib the Unification entry point imports all six Lean modules for the prepared and equilibrium records.

```sh
python3 checks/verify_weil_record_primes.py
python3 checks/verify_weil_record.py
python3 checks/verify_critical_record.py
```
