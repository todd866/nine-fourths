# Lower bound for the real matrix multiplication exponent

[Unification.OmegaNetworks.Closed](../lean/mathlib/Unification/OmegaNetworks/Closed.lean) proves, with no hypothesis:

- [`primeFieldLower`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean): `PrimeFieldLower`;
- [`separatedOmega_real`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean): `separatedOmega ℝ = 9 / 4`;
- [`omegaNineFourths`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean): `RootNineFourths.ExternalOmegaNineFourths`;
- [`nonempty_spinePremises`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean): `Nonempty Spine.SpinePremises`;
- [`emergent_spacetime_closed`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean): the seven clauses of `Spine.emergent_spacetime` at the constructed premises.

The closing statements depend only on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`). The upper bound `separatedOmega ℝ ≤ 9 / 4` remains in [OmegaUpper](../lean/mathlib/Unification/OmegaUpper.lean). The theorem itself is a recent external result, and the argument here follows the published proof: see [Status of ω](../README.md#status-of-ω).

## Companion package

[The companion lower bound](../lean/omega-bridge/OmegaBridge/Lower.lean) formalises the same exponent bound in a separate Lean environment and compares declarations with the main definitions via [check_sync.py](../lean/omega-bridge/check_sync.py); it does not transfer proofs between packages.

## Argument (proved in the main library)

Write ω(p) for `separatedOmega (ZMod p)`. The target `PrimeFieldLower` says that for every real τ < 9/4 and every N, some prime p > N satisfies τ ≤ ω(p); no single prime need attain 9/4. [primeFieldLower_of_finite_fields](../lean/mathlib/Unification/OmegaLowerInternal.lean) shows a 9/4 lower bound over every finite field suffices; passage from large primes to the reals uses the reduction in [OmegaLowerInternal](../lean/mathlib/Unification/OmegaLowerInternal.lean).

The assembly predicate `P p` is [Realizes (ZMod p)](../lean/mathlib/Unification/OmegaNetworks/Network.lean) at primes and false elsewhere ([Assembly](../lean/mathlib/Unification/OmegaNetworks/Assembly.lean)). Each of t lists holds 2ʷ words of 2w bits; one network realizes the product of their distinctness indicators.

| Step | Meaning | Proof |
| --- | --- | --- |
| Seed | Sorting bound on list networks | [`prime_seed`](../lean/mathlib/Unification/OmegaNetworks/Assembly.lean) from [`seed`](../lean/mathlib/Unification/OmegaNetworks/Seed.lean) |
| Hardness | For some σ > 0, large feasible sizes force t B w^σ < 3m | [`hard_closed`](../lean/mathlib/Unification/OmegaNetworks/HardClosed.lean) via diagonal resistance and [`BatchDescent.compilation`](../lean/mathlib/Unification/OmegaNetworks/HardClosed.lean) |
| Compression | Under ω(p) < 9/4, strict list compression at large width | [`compress_closed`](../lean/mathlib/Unification/OmegaNetworks/PriceClosed.lean) from a strict saving |
| Contradiction | The three estimates cannot all hold at one prime | [`primeFieldLower`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean) via [`primeFieldLower_of_list_estimates`](../lean/mathlib/Unification/OmegaLowerInternal.lean) |
| Real exponent | ω over ℝ equals 9/4 | [`separatedOmega_real`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean) via [`separatedOmega_eq_nine_fourths`](../lean/mathlib/Unification/OmegaLowerInternal.lean) |
| Spine witness | Rank premise, satisfiable premises, seven-clause conclusion | [`omegaNineFourths`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean), [`nonempty_spinePremises`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean), [`emergent_spacetime_closed`](../lean/mathlib/Unification/OmegaNetworks/Closed.lean) using [SpineWitness](../lean/mathlib/Unification/SpineWitness.lean) |

## What this does and does not say

The constructed model is the flat, empty one of `SpineWitness`. The premises about measured quantities hold there by construction. Joint satisfiability shows the premises are consistent; it is not a claim that they describe the world.

An independent formalization of the same lower bound remains under [lean/omega-bridge](../lean/omega-bridge/README.md); [check_sync.py](../lean/omega-bridge/check_sync.py) still checks declaration alignment with the main package.