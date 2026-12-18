import Unification.GlobalMarkov.Spectral
import Unification.GlobalMarkov.Tripartite
import Unification.GlobalMarkov.OpNorm
import Unification.GlobalMarkov.OrderedNorm
import Unification.GlobalMarkov.StripFunction
import Unification.GlobalMarkov.StripDerivative
import Unification.GlobalMarkov.StripBounds
import Unification.GlobalMarkov.Relaxation

/-!
# Global Markov property of quantum Gibbs states: the analytic core

Companion to Isaac H. Kim, *Global Markov property of quantum Gibbs states*,
hexagon:2612.03328v1 (CC BY 4.0). The paper says its main proofs were found by
ChatGPT Astra 6.3 and checked by the author. This formalisation was written separately and
covers Section 2 (the ordered norm and the strip function) and Section 3 (Proposition 1).

Setting: finite systems `A`, `B`, `C`, Hamiltonian `H = H_L ⊗ 1_C + 1_A ⊗ H_R` on
`A × B × C`, Gibbs state `σ = e^{-βH}/Z`, and full-rank states `ω_AB`, `ω_BC` with equal
marginal `ω_B`.

THEOREM (proved, no extra axioms):
* `orderedNorm` `‖X‖_{A:C|B}` (the infimum of `Σ ‖L_i‖‖R_i‖` over `X = Σ L_i R_i`, with `L_i`
  acting on `AB` and `R_i` on `BC`) is a norm (`orderedOps_core`). It dominates the operator
  norm (`opNorm_le_orderedNorm`) and is invariant under `U_AB · X · U_BC`
  (`orderedNorm_unitary_mul_mul_unitary`). Its dual characterisation is eq. (10)
  (`dual_bound_iff`, `exists_dual_functional`).
* `ConsistentPair.stripFun` `f(z) = Tr(ω_B^{z-1} ω_AB^{1-z} σ^z ω_BC^{1-z})` has `f(0) = 1`
  (`stripFun_zero`). It is entire (`differentiable_stripFun`) and bounded on
  `0 ≤ Re z ≤ 1/2` (`stripFun_bounded`). It satisfies `|f(1/2+it)| ≤ 1`
  (`norm_stripFun_half_le_one`, eq. 14) and `|f(it)| ≤ ‖e^{-iβtH}‖_{A:C|B}`
  (`norm_stripFun_I_mul_le`, eqs. 12–13), and
  `f'(0) = F⋆ − F_{A:C|B}(ω_AB, ω_BC)` (`hasDerivAt_stripFun_zero`, eq. 12).
* Proposition 1 (`prop1_pair`, `prop1`):
  `F⋆ − F⋆_{A:C|B} ≤ ∫ π/sinh²(πt) · log ‖e^{-iβtH}‖_{A:C|B} dt`, **given** `StripPoissonJensen`.

ASSUMED: `StripPoissonJensen`, the strip Poisson–Jensen (Hirschman) inequality (eq. 15).
It enters as a hypothesis structure (a `Prop` argument); Mathlib v4.36 does not have it. Three other
departures from the paper:
* `F⋆` is defined as `−log Z`. The Gibbs variational principle `F⋆ = min_ρ F(ρ)` is not used
  and not proved.
* `medStar` (`F⋆_{A:C|B}`) is the infimum over *full-rank* consistent pairs. The paper also
  allows singular pairs, so its infimum can be smaller and its bound stronger; the
  continuity argument that closes this gap is not formalised.
* `prop1` assumes the relaxation integral is finite. `prop1_pair` states it with the lower
  Lebesgue integral and holds either way.

READING: `F_{A:C|B}` is the free energy of the best state that keeps only `AB` and `BC`
correlations, glued at `B`. `F⋆ − F⋆_{A:C|B}` is therefore the free energy that a Gibbs
state loses when the cross-cut correlations between `A` and `C` given `B` are discarded.

BRIDGE (`RecordsClause`, `Unification.RecordRequiresErasure`): the spine's records clause
says that discarding cross-cut correlations forces entropy growth. Proposition 1 bounds the
cost of that discard from above for Gibbs states, using the real-time spread
`log ‖e^{-iβtH}‖_{A:C|B}` across the cut. This is a reading of the two statements side by
side; no Lean theorem links them yet.

BRIDGE (`Unification.AreaFromCut`): `AreaFromCut` counts the entropy a cut carries through
its crossing bonds (`entropy_le_cut`). The ordered norm is the operator-level version of the
same cut, with `L_i` on one side, `R_i` on the other and the sum running over the operators
that cross `B`. The paper's Theorems 1–3 (not yet formalised) turn the bound into decay with
the width of `B`.
-/

#print axioms Unification.GlobalMarkov.orderedOps_core
#print axioms Unification.GlobalMarkov.opNorm_le_orderedNorm
#print axioms Unification.GlobalMarkov.orderedNorm_unitary_mul_mul_unitary
#print axioms Unification.GlobalMarkov.orderedNorm_unitary_product
#print axioms Unification.GlobalMarkov.dual_bound_iff
#print axioms Unification.GlobalMarkov.exists_dual_functional
#print axioms Unification.GlobalMarkov.ConsistentPair.norm_ell_I_mul_le
#print axioms Unification.GlobalMarkov.ConsistentPair.norm_ell_I_mul_le_orderedNorm
#print axioms Unification.GlobalMarkov.ConsistentPair.stripFun_zero
#print axioms Unification.GlobalMarkov.ConsistentPair.norm_stripFun_I_mul_le
#print axioms Unification.GlobalMarkov.ConsistentPair.norm_stripFun_half_le_one
#print axioms Unification.GlobalMarkov.ConsistentPair.differentiable_stripFun
#print axioms Unification.GlobalMarkov.ConsistentPair.hasDerivAt_stripFun
#print axioms Unification.GlobalMarkov.ConsistentPair.hasDerivAt_stripFun_zero
#print axioms Unification.GlobalMarkov.ConsistentPair.stripFun_bounded
#print axioms Unification.GlobalMarkov.poissonStrip_le
#print axioms Unification.GlobalMarkov.deriv_le_of_norm_le_exp
#print axioms Unification.GlobalMarkov.logOrdered_bounded
#print axioms Unification.GlobalMarkov.ConsistentPair.prop1_pair
#print axioms Unification.GlobalMarkov.maximallyMixed
#print axioms Unification.GlobalMarkov.prop1
