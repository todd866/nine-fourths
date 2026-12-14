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
[PrimeOrbitReadout](../checks/PrimeOrbitReadout.lean) carries this through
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

The explicit formula is **an input**. This check proves no convergence
of a formal prime series, constructs no Hamiltonian, and supplies no
identification of the spectral parameter with measured time. A stronger
model should specify an evolution and a readout which recover the weights,
both signs and the non-prime contributions on a defined class of windows.
The [detector comparison](RESOLVED_SIDE.md) explains why matching a
growth exponent or a phase in isolation leaves that question open.

## Where tensor geometry enters

[Eto's AI-assisted exposition](https://hexagonmath.org/2612.01637v1) describes a
different use of prime data in the [OpenAI ERH argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex).
A hypothetical off-line zero leads to an excess of primes in suitable
windows. Arithmetic constraints then impose an upper bound on an
information gain. An independent tensor construction forces a conflicting
lower bound. This does not identify that information gain with the
phase, the number of recorded bits or the loss of a physical detector.

## Reproduce

From the repository root, with the pinned Mathlib project available,

```sh
(cd lean/mathlib && lake build Unification.PrimePhaseCycles && lake env lean ../../checks/PrimeOrbitReadout.lean)
```

The companion prints the axiom dependencies of all four declarations.
