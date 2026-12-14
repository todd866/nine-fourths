# Is log p a period or a frequency?

The distinction matters when interpreting a prime-clock signal. In
[Deninger's dynamical analogy, p. 7](https://arxiv.org/pdf/2301.11643#page=7)
a prime $p$ corresponds to an orbit of length $L_p=\log p$.
A traversal repeated $m$ times contributes at length $mL_p$.
In [Berry and Keating, equations 2.6–2.7](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/06/berry307.pdf#page=5)
the same length appears in the phase of an oscillation as a *spectral
parameter* varies. For a single traversal the fundamental period in that parameter is
$2\pi/L_p$. These are dual roles for one number.

## What the check proves

[PrimePhaseCycles](../lean/mathlib/Unification/PrimePhaseCycles.lean)
identifies the Euler phase at a prime. The companion
[PrimeOrbitReadout](../lean/mathlib/Unification/PrimeOrbitReadout.lean) carries this through
to a test function in the [explicit-formula predicate](../lean/mathlib/Unification/Primes.lean).

For a window $g$, put $h_t(x)=g(x)e^{-itx}$. Then

$$
h_t(mL_p)+h_t(-mL_p)=
g(mL_p)(p^{-it})^m+g(-mL_p)(p^{it})^m.
$$

This is a termwise identity. The prime-power contribution in the
predicate multiplies this expression by $L_p p^{-m/2}$. The sign,
the repeated orbit and its weight all matter. For an even window
the pair reduces to $2g(mL_p)\cos(tmL_p)$ before that weighting.

| Declaration | Scope |
|---|---|
| `repeated_phase`, `window_pair` | Identities at each prime and repetition. |
| `trace_of_explicit_formula` | Given the repository's explicit-formula equality for this modulated window, rewrite its prime side in phase coordinates. The zero sum, pole terms and archimedean term are retained. |
| `no_common_rescaling` | If $p<q$, no single real multiplier takes both $L_p,L_q$ to their respective fundamental periods $2\pi/L_p,2\pi/L_q$. |

The last statement is easy to see numerically. The orbit for 3 is
longer than that for 2, while the spectral oscillation for 3 has the
shorter period. A conversion of units preserves the order. Taking reciprocal periods reverses it.

## Can one fixed pair of states supply the weights?

[PrimeOrbitStates](../lean/mathlib/Unification/PrimeOrbitStates.lean)
works on complex ℓ² over the natural numbers. For $n>0$ write

$$
(U_t x)_n=e^{-it\log n}x_n,\qquad
w_\sigma(n)=\Lambda(n)n^{-\sigma}.
$$

The von Mangoldt function $\Lambda$ assigns $\log p$ to $p^m$ for
$m\ge 1$ and zero to other integers. The coordinate at zero is inert
and has zero weight. This is a chosen preparation on the prime modes.
The choice of the weights is explicit. The evolution preserves the
norm, composes by addition and has inverse $U_{-t}$.

Ask for two fixed states $x,y$ satisfying

$$
\sum_{n\in S}\overline{x_n}y_n=\sum_{n\in S}w_\sigma(n)
$$

for **every finite selection** $S$, before inserting any additional
window factors. The answer is exactly $\sigma>1$ (`represented_iff`).

- Necessity already follows on the first repetitions. The products of
  two square-summable sequences are absolutely summable. The required
  prime magnitudes dominate $(\log 2)p^{-\sigma}$, whose sum diverges
  for $\sigma\le 1$. Extra frequencies cannot fix those coordinates.
- For $\sigma>1$ take $x_n=y_n=\sqrt{w_\sigma(n)}$. With the same
  state for all $t$, `autocorrelation` and Mathlib's von Mangoldt
  series theorem give

$$
\langle x,U_t x\rangle=-\frac{\zeta'(\sigma+it)}{\zeta(\sigma+it)}.
$$

This is an unnormalized correlation in the half-plane of absolute
convergence. At the explicit formula's $\sigma=1/2$, multiplying the
weights by $e^{-\tau\log n}$ restores this construction precisely
when $\tau>1/2$. Equality at the threshold fails.

## What the detector recovers at a fixed cutoff

For a cutoff $N$ use the same square roots at $n<N$ and zero
elsewhere. For a fixed $N$, one preparation works for every $t$
and every window vanishing at $\pm\log n$ for $n\ge N$.
For example, vanishing outside $|x|<\log N$ suffices when $N>0$.
The readout has access to individual mode contributions and weights
the two orientations at $t$ and $-t$. The theorem `detector_response`
recovers both signs and every prime-power weight, including the zeros
beyond the cutoff. The theorem `trace_of_finite_detector` substitutes
those values into the explicit formula **assuming that equality**.
The zero sum, poles and archimedean term remain inputs.

What if the preparation and detector states both change with $N$?
Put $M_N=\sum_{n<N}w_\sigma(n)$. At $t=0$ all phases align. Matching
even this one unwindowed value to absolute error $\varepsilon$ forces

$$
\|x_N\|\,\|y_N\|\ge M_N-\varepsilon.
$$

The truncated square roots attain equality for zero error. For
$\sigma\le1$ the lower bound diverges at any fixed error. After
normalization the share $M_K/M_N$ in each fixed band $n<K$
tends to zero. These are limits as **the cutoff grows**. Each
individual trajectory keeps every coordinate magnitude constant.

At $\sigma=1/2$ no fixed pair of Hilbert states can reproduce
the raw weights coordinate by coordinate. This leaves room for smoother
windows, non-coordinate observables, distributional traces and
constructions that use cancellations with the other terms. The result
does not identify the spectral parameter with physical time or derive
the arithmetic weights from an interaction law.

## Where tensor geometry enters

[Eto's AI-assisted exposition](https://hexagonmath.org/2612.01637v1) describes a
different use of prime data in the [OpenAI ERH argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex).
A hypothetical off-line zero leads to an excess of primes in suitable
windows. Arithmetic constraints then impose an upper bound on an
information gain. An independent tensor construction forces a conflicting
lower bound. This does not identify that information gain with the
phase, the number of recorded bits or the loss of a physical detector.

## Does the signal drive energy transfer?

[The Fourier construction](ORBIT_SECTOR.md) places this signal on a
real divergence-free field. Every quadratic advection term between
fields of this form vanishes, even when their phase rates differ.

## Reproduce

From the repository root, with the pinned Mathlib project available,

```sh
(cd lean/mathlib && lake build Unification.PrimeOrbitReadout && lake env lean ../../checks/PrimeOrbitReadout.lean)
```

The library reports the axioms used by all 35 theorems. The
[standalone check](../checks/PrimeOrbitReadout.lean) repeats nine of them.
