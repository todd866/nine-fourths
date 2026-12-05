# Can a clock that forms in the bulk explain the zeta record?

A bulk phase can supply a clock before a spacetime metric is specified. In the model here, two populations of complex amplitudes lock internally. If their relative phase remains free, it gives a circle. A measurable ambiguity arises when an instrument compares amplitudes at *different* windings of that circle. Every comparison using prime writes alone can agree, and every prime can carry the same calibrated phase, while the inferred cancellation across windings changes by order $x$.

## What the derivation uses

| Step | What follows and what the instrument needs |
| --- | --- |
| Locking to prime beats | The continuous characters of the surviving circle have integer winding. Choose an orientation and allow every positive-degree cover. With one count per harmonic and equal weights on the residue branches, a degree-$n$ write has range weight $1/n$. Its modular phase then has angular frequency of magnitude $\log n$ in modular-time units. The irreducible covers give $\log p$. A relative-phase pinning interaction can remove the circle. The model assumes the order parameter and its couplings. A spacetime metric and a cosmological time scale remain to be derived. [Bulk phase model](BULK_PHASE_COVER_LOCK.md) |
| From rank to scale | Count each distinguishable winding once, and appending degree $n$ carries occupied rank $m$ to $nm$. Ratios of integer rank intervals give a common dense scale on which the action extends to $x↦nx$. Counting copies as separate states changes the trace. [Rank and scale](CLOCK_RECORD_ACTION.md) |
| Probe resolution | Dilation of an even smooth probe on a real scale coordinate resolves successive even derivatives with rates $2j+1/2$. Their trace supplies the frequency dependence of the real gamma factor. Even parity, Fourier normalization and the treatment of the poles enter the completed formula. The thermal rotor tests which weights the detector actually counts. [Scale trace](SCALE_MODE_TRACE.md) · [Oscillator](OSCILLATOR_WEIL.md) · [Thermal rotor](THERMAL_CLOCK.md) |
| The first record and its zeros | Counting upward from rank one gives zero prehistory. Comparing two resolutions produces a forward signal whose Laplace transform is a known nonvanishing filter times the counting Dirichlet series in the open strip. Winding around each isolated zero reads its multiplicity. A scan on the central line measures only the zeros there. [Forward count](FORWARD_RECORD_WEIGHTS.md) |
| The ordinary Weil form | For an admissible probe, the sum of its squared Fourier amplitudes sampled at the central zeros, with their measured multiplicities, is a squared norm in the corresponding weighted sequence space. The imported ordinary RH theorem identifies this with the **full** Weil form. A derivation from the bulk would have to establish that identification for every probe from the dynamics. [Lean bridge and pins](PRIME_CLOCKS.md) · [Weil positivity](https://arxiv.org/abs/2006.13771) |

The 27-state control adds ancillary sectors at ranks 1, 16 and 256 with multiplicities 1, 10 and 16. Its full counting series is
`ζ(s)(1+2·16⁻ˢ)(1+8·16⁻ˢ)`. The extra zeros lie on the two lines with real parts 1/4 and 3/4. The centered factor has the reflection symmetry. A detector selecting one coherent channel per winding recovers the ordinary count, including in this control. A detector counting every microscopic state retains the extra factors. Its central-line measurement misses both rows.

| Delay between the pulses | Ordinary full form | Full 27-state form |
| --- | ---: | ---: |
| log 3 | 0.08536 | 1.56408 |
| log 4 | 0.02045 | 1.49916 |
| log 256 | 0.08593 | −1.57762 |

These are rounded finite-contour estimates for the triangular pulse of half-width 1/5. The independent explicit-formula calculation encloses the signs. Each delayed difference has the same scale-space squared norm, 4/15. The third delay excludes a positive-norm realization of the full control on this family. The two shorter delays distinguish the ordinary form from a constant multiple of the scale-space norm. [Pulse definitions and error bounds](FORWARD_RECORD_WEIGHTS.md) · [Full-state comparison](TIME_RECORD_WEIGHTS.md)

## Recombine the two histories at winding six

Let a norm-preserving prime write act on winding states by $U_p|m⟩=c_p(m)|pm⟩$, with $|c_p(m)|=1$. The two histories from 1 to 6 have amplitudes $a=c_3(2)c_2(1)$ and $d=c_2(3)c_3(1)$. Prepare an equal superposition of histories and recombine them in a balanced interferometer. For marker overlap $g=⟨D|A⟩$ and a controllable phase $φ$ multiplying the first history, the two output probabilities are

$$
P_\pm=\tfrac12\bigl(1\pm\operatorname{Re}(e^{iφ}a\bar d\,g)\bigr).
$$

With equal phases and identical markers the outputs are (1, 0). Orthogonal path markers give (1/2, 1/2). A π shift on one indistinguishable arm gives (0, 1). In both the ordinary gas and the ancillary control the only active sector at winding 6 is the first one. A closed comparison measures a relative phase of histories reaching the *same* state. Its result leaves open what phase that state has against a different winding.

## An exact ambiguity, even after calibrating every prime

Suppose every two-prime square commutes. Any two prime factorizations in different orders are related by adjacent swaps. Consequently transport from 1 to $n$ defines a path-independent unit amplitude $b(n)$, with $b(1)=1$ and $c_p(m)=b(pm)\overline{b(m)}$. Conversely every such choice of $b$ has trivial phase around every square. The resulting writes are diagonal unitary conjugates of the bare writes. Their frequencies, norms and same-endpoint interference agree.

The ordinary one-channel count has Dirichlet inverse $μ(n)$, obtained by divisor subtraction. The energy test reads its prefix sums against a common phase reference. A diagonal conjugation of the writes, with the output reference held fixed, measures $b(n)μ(n)$. On ranks through $N$, write $S_n|m⟩=|nm⟩$ when $nm≤N$, and zero otherwise. Then $(\sum S_n)^{-1}=\sum μ(n)S_n$ by divisor convolution. Conjugate both sides by $D|n⟩=b(n)|n⟩$ and apply the inverse to $|1⟩$ to obtain the measured amplitudes. If the readout is conjugated along with the writes, it gives the ordinary signal again. Thus the ambiguity concerns the *coupling of the clock to its readout*. It leaves the scalar counting series and its zeros intact. [Inverse and energy definitions](INVERSE_CLOCK_RESPONSE.md)

Fix any calibration cutoff $N_0$. Take $b(n)=1$ throughout that prefix and at **every prime**. At all remaining ranks take $b(n)=(-1)^{Ω(n)}$, counting prime factors with multiplicity. For $x≥N_0$ the measured sum is exactly

$$
\sum_{n\le x} b(n)μ(n)=Q(x)-2π(x)+C_{N_0},
$$

where $Q(x)$ counts squarefree integers and the constant corrects the finite calibration prefix. Each uncalibrated squarefree composite contributes +1, each prime contributes −1, and repeated factors contribute zero. The squarefree density gives $Q(x)\sim6x/π^2$ and the primes have zero density. Consequently the prefix sum grows linearly. Its squared coherent energy integrated against $x^{-2σ}dx/x$ diverges for $1/2<σ≤1$, although the per-winding squared amplitudes agree term for term with the ordinary ones. These conclusions follow for all cutoffs from the identity. The finite run below checks its implementation.

| Cutoff, with the first 32 ranks calibrated | Ordinary prefix | Fixed-reference prefix | Squared coherent energy, ordinary / fixed reference at σ=5/8 |
| --- | ---: | ---: | ---: |
| 256 | −1 | 47 | 0.95774 / 1.84401 |
| 4,096 | −19 | 1,361 | 0.97562 / 53.02732 |
| 65,536 | 14 | 26,758 | 0.98276 / 767.37032 |

The same test checks the inverse 27-state impulses at ranks 16 and 256 (−10 and +84). Those arise from actual extra multiplicities in the count. Changing the output phase reference in the ordinary model changes a different measurement. Replay with `python3 checks/verify_clock_write_histories.py` from the authoring root.

## A physical coupling that would select the phases

The rank record already defines what it means to advance one step. Suppose the apparatus can perform that step *coherently* as an operator $S$, with a pulse reference shared by the prime writes. Choose phases of the winding states by transporting along $S$, so $S|m⟩=|m+1⟩$. Two recipes then reach the same rank. For example, start at 20, take one tick to 21 and double to 42. Or double to 40 and take two ticks. A balanced interferometer compares these paths directly. At zero added phase the ordinary model gives (1, 0) and the calibrated alternative above gives (0, 1). Their prime-only paths to 42 still agree. The ancilla cutoff introduces no extra multiplicities at ranks 20, 21, 40, 41 or 42.

The operator identity tested here is $U_p S=S^p U_p$. Acting on $|m⟩$ gives $c_p(m+1)=c_p(m)$ in the tick reference. Consequently a measured calibration $c_p(1)=1$ fixes every $c_p(m)=1$ by induction. More generally a uniform per-step error $ε$ bounds the deviation at rank $m$ by $(m-1)ε$. At large ranks the accumulated error matters.

In the scalar circle model the identity follows from two particular physical actions. If the tick multiplies a phase wave by $z$ and a degree-$p$ write reads it at $z^p$, then pulling back $z f(z)$ gives $z^p f(z^p)$ for every input wave. This explains why one implementation selects coherent ordinary phases. A count of ranks supplies the endpoint identity $p(m+1)=pm+p$ but does not measure whether the two operations preserve its phase. If the write and tick are rephased together, the two-path experiment is unchanged. The readout reference must therefore be supplied by the apparatus and shared with its detector for this to be a physical selection rule. [Phase-cover model](BULK_PHASE_COVER_LOCK.md)

The same tick gives a separate constraint on *which states can be counted*. Let $W_n$ be the subspace at rank $n$ whose full quantum amplitude the clock can retain indefinitely. Assume the tick maps each $W_n$ isometrically into $W_{n+1}$ and does not keep an extra memory outside the recorded rank. Then the dimensions of these subspaces cannot decrease. The raw 27-state system has just one state at every odd rank. Every rank reaches another odd rank, so $\dim W_n≤1$ everywhere. If the first tick carries a nonzero amplitude, every $W_n$ has dimension exactly one. This derives the number of persistent channels under a physical requirement on the tick. The choice of ray inside a degenerate rank still depends on the couplings.

At $16↦17$ the raw dimension drops from 11 to one. At $256↦257$ it drops from 27 to one. A readout can transport the unit common amplitude selected by pairwise phase locking, but at least 10 and 26 orthogonal directions respectively cannot survive these ticks in the recorded fiber. The checker constructs the rank-one map and verifies its norm on the common ray. Storing the distinguishing labels elsewhere would change the apparatus described by this calculation. [Condensation within a rank](BULK_PHASE_COVER_LOCK.md)

Selecting a common reference would fix the Möbius **signs** of the one-channel inverse readout under the stated calibrations. The 27-state instrument can still count additional states and give a negative full Weil value at delay $\log 256$. The outstanding physics has two distinct tasks. It must explain how condensation implements the coherent tick, writes and detector on the same selected channel, and it must bound their summed inverse response at every scale. The winding-42 comparison tests the first task. The full Weil form and its negative control test the second.
