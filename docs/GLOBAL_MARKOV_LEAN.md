# Global Markov property of quantum Gibbs states: Lean companion

The registration reading of the theorem (thermal time, the Markov tick, Landauer) is in [GLOBAL_MARKOV.md](GLOBAL_MARKOV.md).

Source: Isaac H. Kim, *Global Markov property of quantum Gibbs states*, hexagon:2612.03328v1
(CC BY 4.0). The paper says its main proofs were found by ChatGPT Astra 6.3 and verified by
the author. The Lean files here are a separate formalisation of its Sections 2 and 3.

Lean: [`lean/mathlib/Unification/GlobalMarkov.lean`](../lean/mathlib/Unification/GlobalMarkov.lean)
and the eight modules under [`lean/mathlib/Unification/GlobalMarkov/`](../lean/mathlib/Unification/GlobalMarkov/).
All declarations are in the namespace `Unification.GlobalMarkov`. There is no `sorry`,
`axiom` or `native_decide`. Every audited theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`.

## What the paper shows

Consider a lattice Gibbs state `σ = e^{-βH}/Z` and three regions `A`, `B`, `C`, with `B`
separating `A` from `C` by a distance `r`. The paper proves that the conditional mutual
information `I(A:C|B)_σ` decays exponentially in `r` at every temperature, with a prefactor
linear in the boundary size `|∂A|` (Theorem 1). This is the *global Markov property*. The
proof goes through a convex relaxation of free-energy minimisation, the *Markov entropy
decomposition* (MED). It keeps only a state `ω_AB` on `AB` and a state `ω_BC` on `BC`
with the same marginal on `B`, and uses the free energy

`F_{A:C|B}(ω_AB, ω_BC) = β Tr(ω_AB H_L) + β Tr(ω_BC H_R) − (S(ω_AB) + S(ω_BC) − S(ω_B))`.

Theorem 3 bounds the relaxation gap `F⋆ − F⋆_{A:C|B}`, and Theorems 1 and 2 follow from it.
That bound has two ingredients:

* **Proposition 1** (complex analysis): the gap is at most
  `∫ π / sinh²(πt) · log ‖e^{-iβtH}‖_{A:C|B} dt`. Here `‖X‖_{A:C|B}` is the *ordered norm*:
  the smallest total cost `Σ ‖L_i‖‖R_i‖` over all ways to write `X = Σ L_i R_i`, with `L_i`
  acting on `AB` and `R_i` on `BC`.
* **Proposition 2** (a Lieb–Robinson bound in the ordered norm): real-time evolution
  stays close to ordered for times up to about `r / v`.

## What is formalised

All results are for finite-dimensional `A`, `B`, `C`, with `H = H_L ⊗ 1_C + 1_A ⊗ H_R`.

### Proved

| Paper | Lean | Content |
|---|---|---|
| §2, eq. (8) | `orderedNorm`, `orderedOps_core` | `‖·‖_{A:C|B}` is a norm on operators on `ABC` (normed space on the synonym `OrderedOps`) |
| §2 | `opNorm_le_orderedNorm` | `‖X‖ ≤ ‖X‖_{A:C|B}` |
| §2 | `orderedNorm_mul_le`, `orderedNorm_mul_mul_le` | `‖L R‖_{A:C|B} ≤ ‖L‖‖R‖`; multiplying by `U_AB` on the left and `U_BC` on the right is a contraction |
| §3 (invariance) | `orderedNorm_unitary_mul_mul_unitary`, `orderedNorm_unitary_product` | `‖U_AB X U_BC‖_{A:C|B} = ‖X‖_{A:C|B}` for unitaries; `‖U_AB U_BC‖_{A:C|B} = 1` |
| eq. (10) | `dual_bound_iff`, `exists_dual_functional` | `‖X‖_{A:C|B} ≤ c` exactly when every linear `ℓ` with `|ℓ(LR)| ≤ ‖L‖‖R‖` has `|ℓ(X)| ≤ c`; a norming functional exists (Hahn–Banach) |
| eq. (13) | `ConsistentPair.norm_ell_I_mul_le`, `norm_ell_I_mul_le_orderedNorm` | `ℓ_{it}(X) = Tr(ω_B^{it-1} ω_AB^{1-it} X ω_BC^{1-it})` satisfies `|ℓ_{it}(LR)| ≤ ‖L‖‖R‖`, hence `|ℓ_{it}(X)| ≤ ‖X‖_{A:C|B}` |
| strip function | `ConsistentPair.stripFun`, `stripFun_zero` | `f(z) = Tr(ω_B^{z-1} ω_AB^{1-z} σ^z ω_BC^{1-z})`, `f(0) = 1` |
| analyticity | `differentiable_stripFun`, `hasDerivAt_stripFun`, `stripFun_bounded` | `f` is entire and bounded on `0 ≤ Re z ≤ 1/2` |
| eq. (14) | `norm_stripFun_half_le_one` | `|f(1/2 + it)| ≤ 1` |
| eq. (12) | `norm_stripFun_I_mul_le` | `|f(it)| ≤ ‖e^{-iβtH}‖_{A:C|B}` |
| eq. (12) | `hasDerivAt_stripFun_zero` | `f'(0) = −log Z − F_{A:C|B}(ω_AB, ω_BC)` |
| eq. (15) → Prop. 1 | `poissonStrip_le`, `deriv_le_of_norm_le_exp` | `P(x,t) ≤ x · π/sinh²(πt)`; taking `x → 0⁺` with `f(0) = 1` turns the strip bound into a bound on `f'(0)` |
| Prop. 1 | `ConsistentPair.prop1_pair` | for each full-rank consistent pair, `−log Z − F_{A:C|B}(ω) ≤ ∫⁻ π/sinh²(πt) · log ‖e^{-iβtH}‖_{A:C|B}` |
| Prop. 1 | `prop1`, `medStar`, `maximallyMixed` | the same with `F⋆_{A:C|B}` as an infimum over full-rank consistent pairs (nonempty: the maximally mixed pair), when the integral is finite |

The supporting algebra is also proved: a complex spectral calculus for Hermitian matrices
(`Spectral.lean`, with `hfun`, `epow`, `mpow` and derivatives in the exponent), the
tripartite lifts and partial traces (`Tripartite.lean`, whose key identity
`trace_liftAB_mul_liftBC` lets `Tr_A` and `Tr_C` be taken in either order), and
Hilbert–Schmidt Cauchy–Schwarz together with the operator-norm facts
(`OpNorm.lean`).

### Assumed

`StripPoissonJensen` (in `Relaxation.lean`) is the strip Poisson–Jensen (Hirschman)
inequality, eq. (15). Let `F` be entire and bounded on `0 ≤ Re z ≤ 1/2`, and let `u` be
bounded and continuous with `|F(it)| ≤ e^{u(t)}` and `|F(1/2+it)| ≤ 1`. Then for
`0 < x < 1/2`, `|F(x)| ≤ exp ∫ P(x,t) u(t) dt`, where
`P(x,t) = sin 2πx / (cosh 2πt − cos 2πx)`. This is classical (Hirschman 1952; Reed–Simon
II, appendix to IX.4). It enters as a `Prop`-valued hypothesis, never as an axiom.
Mathlib v4.36 has the three-line theorem, Phragmén–Lindelöf on strips, and the Poisson
and Poisson–Jensen formulas on discs, but not this statement on the strip.

### Weaker than the paper

* `F⋆` is the number `−log Z`. The Gibbs variational principle `−log Z = min_ρ F(ρ)` is
  standard but is not used or proved here.
* `medStar` takes the infimum over **full-rank** consistent pairs only. The paper's infimum
  also allows singular pairs, so it can be smaller, which makes the paper's bound stronger.
  Closing this gap needs continuity of `F_{A:C|B}` under approach to the boundary of the
  state space; this is not formalised.
* `prop1` assumes the relaxation integral is finite. Finiteness holds because
  `log ‖e^{-iβtH}‖_{A:C|B} = O(t²)` near `t = 0`, which is Proposition 2's quadratic
  regime. `prop1_pair` uses the lower Lebesgue integral and holds without this assumption.
* `entropy` (`StripDerivative.lean`) is `Σ negMulLog` of the eigenvalues. This matches
  `MeasurementAsErasure.vonNeumannEntropy` in definition, but no lemma yet identifies the
  two.

## What remains

1. **Discharge `StripPoissonJensen`.** The most direct route uses Mathlib's
   `circleAverage_re_herglotzRieszKernel_mul_log` (Poisson–Jensen on discs,
   `Analysis/Complex/JensenFormula.lean`). Map the disc onto the strip with
   `φ(w) = (1/(2πi)) log((1+w)/(1−w)) + 1/4`, shifted so that the image of `0` is `x`.
   Apply Jensen on radius `ρ < 1` and let `ρ → 1` by reverse Fatou, which works because
   `log |F|` is bounded above on the strip. Then change variables to turn the circle
   average into `∫ P(x,t) u(t) dt`. A second route builds `G(z) = ∫ u(t) K(z,t) dt`, whose
   real part is the Poisson integral, and applies `PhragmenLindelof.vertical_strip` to
   `F e^{-G}` on the substrips `ε ≤ Re z ≤ 1/2 − ε`. This needs `u` Lipschitz, which holds
   for `logOrdered`.
2. **Proposition 2** (§4, eqs. 16–30). This needs lattice geometry first: sites, a metric,
   finite-range interactions with strength `J`, and `|∂A|`. Then it needs
   (a) time-dependent evolutions `U_Y(s)` and the factorisation `U ≈ U_AB Q`, eq. (18), with
   the error integral of eq. (21);
   (b) Lemma 1, the iterated expansion eqs. (23)–(26), with at most one factor of `G_{A:C|B}`
   per term;
   (c) the Gronwall step from eq. (29) to eq. (30), which is integral-form Gronwall, not yet in
   Mathlib in that shape;
   (d) the interaction-picture bound `log G ≲ βJ|∂A|t`.
   Of these, (a) and (c) are tractable now. (b) is the bulk of the work.
3. **Theorems 1–3.** Theorem 3 follows from Propositions 1 and 2 by splitting the integral
   at `T = ηr/(2v)` (eqs. 31–33), plus eq. (34) for `T < 1`, which needs subadditivity of
   von Neumann entropy. Theorem 2 then follows from eq. (6) and an area law for `r ≤ r_H`,
   and needs strong subadditivity (not in 9/4 or Mathlib). Theorem 1 is Theorem 2 at `ρ = σ`.

## Bearing on the 9/4 spine

* **Records clause** (`RecordsClause`, [`RecordRequiresErasure.lean`](../lean/mathlib/Unification/RecordRequiresErasure.lean)).
  The spine says that discarding cross-cut correlations forces entropy growth. MED is
  exactly such a discard: it keeps the `AB` and `BC` marginals and throws away the
  correlations between `A` and `C` given `B`. Proposition 1 bounds the free-energy cost of
  that discard for Gibbs states by a real-time quantity, the ordered norm of `e^{-iβtH}`.
  This is a reading of the two statements side by side. No Lean theorem yet connects the
  `GlobalMarkov` modules to the spine's records clause.
* **Area from the cut** ([`AreaFromCut.lean`](../lean/mathlib/Unification/AreaFromCut.lean)).
  `entropy_le_cut` bounds the entropy a cut carries by the number of crossing bonds. The
  ordered norm is an operator-level version of the same cut: it measures how much of an
  operator has to pass through `B`. Proposition 2 and Theorem 1 would make this
  quantitative: cross-cut correlation decays as `|∂A| e^{-c r}`, an area-law prefactor
  with exponential decay in the width of the separating region. That is a reading, and
  those theorems are not formalised.

## Five-point statement check (CONTRIBUTING)

This check was done by the author of the modules. CONTRIBUTING asks for a reader other than
the author, so a second reader should repeat it before merge.

1. *Statements match names and docstrings.* `prop1` and `prop1_pair` both take
   `StripPoissonJensen` as an explicit argument, and the docstrings say so.
   `hasDerivAt_stripFun_zero` states `f'(0) = −log Z − F_{A:C|B}`, and the text calls this
   `F⋆ − F_{A:C|B}` only under the definition `F⋆ := −log Z` given above.
2. *No special case called general.* Proposition 1 is stated for `H = H_L + H_R` (the
   paper's setting) and for full-rank pairs. The infimum is over full-rank pairs, and that
   restriction is named in the `medStar` docstring and above.
3. *Quantifiers and edge cases.* `A`, `B` and `C` must be nonempty where traces of
   identities appear (`[Nonempty _]` instances). The ordered norm is defined by an `sInf`
   over a nonempty set that is bounded below (`costs_nonempty`, `costs_bddBelow`).
   `StripPoissonJensen` requires `u` bounded, so the Bochner integral in it is the honest
   one, because `P(x,·) u` is integrable. Its use in `prop1_pair` checks boundedness
   through `logOrdered_bounded`.
4. *Physical readings are labelled.* The records-clause and area-law connections are
   marked READING/BRIDGE in the module header and here.
5. *Catalogue lines.* These are regenerated by `tools/catalogue.py --update` from the
   module header.
