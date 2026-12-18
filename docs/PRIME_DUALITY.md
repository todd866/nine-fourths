# Prime duality: arithmetic as the character group of the whole

`lean/mathlib/Unification/PrimeDuality.lean` joins the quantum modules to the number-theory modules. Premises are in [ONTOLOGY.md](ONTOLOGY.md).

The author's statement (18 December 2026): "quantum mechanics is the study of dimensional changes, whereas number theory is the theory, kind of like lower dimensional logic. It's a category theory to expect that they'll line up." The precise form proved here is a duality. The whole is the torus of prime phases, `TimeInfiniteD.PrimeTorus = Nat.Primes → Phase`, with history `primeFlow t = (t · log p)_p`. Here `t` is a label along the history, not a time. The lower-dimensional logic is the group of its continuous characters, and that group is the multiplicative group of positive rationals, free on the primes.

## What is proved

All results build without `sorry`, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Statement |
| --- | --- |
| `ratExponentEquiv` | `q ↦ (p ↦ v_p(q))` is a group isomorphism `{q : ℚ // 0 < q} ≃* Multiplicative (Nat.Primes →₀ ℤ)`. |
| `ratChar_flow` | For `q > 0`, along the flow `ratChar q` reads `exp(i t log q) = q^{it}`. |
| `ratChar_mul`, `ratCharHom` | `ratChar (q r) = ratChar q · ratChar r`, so `ratChar` is a group homomorphism from `ℚ>0` into the observables. |
| `primeChar_injective`, `ratChar_injOn`, `ratCharHom_injective` | Distinct exponent vectors, or distinct positive rationals, give distinct observables. |
| `isCharacter_iff`, `isCharacter_iff_rat` | **Surjectivity.** Every continuous character `χ : PrimeTorus → Circle` (continuous, with `χ(x+y) = χ x · χ y`) is `ratChar q` for exactly one positive rational `q`. |
| `primeChar_factors_iff`, `ratChar_factors_iff` | **Contravariance.** `ratChar q` factors through the projection `cutProj s` onto a finite set `s` of primes exactly when every prime dividing the numerator or denominator of `q` lies in `s`. |
| `primeChar_factor_character` | The factor is then a continuous character of the cut, and along the flow it reads the cut's own `Folds.cutReading s t`. |
| `cutProj_not_injective` | Every finite cut identifies distinct states of the whole: it is a dimensional collapse. |
| `flow_orthogonal`, `flow_orthogonal_rat` | **Orthogonality.** The long-label mean `(1/T) ∫₀ᵀ χ_m(primeFlow t) · conj χ_n(primeFlow t) dt` tends to `1` if `m = n` and to `0` otherwise. |
| `haar_orthonormal` | The same in Haar measure: `∫ χ_k · conj χ_l = δ_kl`. Both limits of one orbit average are compared using `TimeInfiniteD.primeFlow_uniform_haar`. |
| `zetaObs_flow` | The observable `Σ_{n ≤ N} n^{-β} · ratChar (1/n)` reads `Σ_{n ≤ N} n^{-(β+it)}` along the flow. |
| `zetaObs_tendsto` | For `β > 1` those readings converge to `ζ(β + it)`. |
| `rotation_eq_ratChar`, `evolve_eq_ratChar` | **Join to the Hilbert side.** In `PrimeOrbitStates`, the unitary evolution of the prime-power state turns mode `n ≥ 1` by `ratChar (1/n)` read along the flow. |
| `truncated_signal_reading` | The autocorrelation `⟪ψ_N, U_t ψ_N⟫` of the truncated Hilbert state is the reading along the flow of the observable `signalObs σ N = Σ_{n<N} Λ(n) n^{-σ} · ratChar (1/n)`. |
| `signal_mode_mean` | Taking the long-label mean of that autocorrelation against `conj ratChar (1/m)` gives the weight `Λ(m)/m^σ` of mode `m` when `m < N`, and `0` otherwise. The characters diagonalise the Hilbert evolution, and orthogonality reads its spectrum. |
| `prime_duality` | Four results in one statement: the isomorphism, surjectivity, the flow formula and contravariance. |

Injectivity is unique factorisation. The proof of `primeChar_injective` reads both characters along the flow, so two characters that agree have the same tone `Σ k_p log p`. It then uses only `frequency_injective`, which is `CombinationTones.integerCombinationTone_injective`: the rational independence of the `log p`. `ratExponentEquiv` gets both of its inverse laws from the same fact.

The surjectivity proof uses Haar measure and Stone–Weierstrass. A nontrivial continuous character has Haar mean zero, because the integral is translation invariant. If `χ` were none of the `primeChar k`, then for every `k`, `χ · conj χ_k` would be such a character. So `χ` would be Haar-orthogonal to every character and therefore to their uniformly dense span (Stone–Weierstrass). That span includes functions arbitrarily close to `χ` itself, but `∫ |χ|² = 1`, a contradiction.

## What is a reading

- Quantum mechanics as the study of the dimensional changes of the whole, and number theory as its lower-dimensional logic. The theorems give the precise form in which the two line up. A collapse onto a cut (`cutProj`, not injective) is dual to restricting the arithmetic to the rationals built from the cut's primes. The arithmetic objects are an orthonormal family of observables of the oscillator whole, and that family diagonalises the Hilbert evolution of `PrimeOrbitStates`.
- `n^{-it}` is the reading of `ratChar (1/n)`, not `ratChar n`. This sign is the contravariance of the pairing: the Dirichlet series sees the inverse of each integer.
- `β` as inverse temperature, with the weights `n^{-β}` as Boltzmann factors, follows the first fold in ONTOLOGY.md. The module proves only the finite identity and, on the cold side `β > 1`, the convergence.

## What is not claimed

- Nothing about `β ≤ 1`, analytic continuation or the zeros of ζ. The Riemann hypothesis is not stated.
- Topology on the dual. Surjectivity and injectivity give a bijection of groups between `ℚ>0` and the continuous characters. That the dual's compact-open topology is discrete is standard and is not formalised here.
- Along the history alone, the contravariance degenerates. A cut with at least two primes reads distinct labels distinctly (a standard fact that is not formalised here), so any function of the label factors through `cutReading s`. Factoring is therefore stated on the state space, through `cutProj s`, which is where a cut identifies states.

## Named hypotheses

None. Every statement is proved.

## Next

- Connect `cutProj_not_injective` to `RegistrationCore.tick_iff_collapse`. This needs a finite-memory `FiniteCut` of a discretised prime flow whose update is the projection.
- Extend `PrimeOrbitStates` with the full `ℓ²(ℚ>0)` regular representation. In that setting the characters become the joint eigenbasis of the translations of the whole.
