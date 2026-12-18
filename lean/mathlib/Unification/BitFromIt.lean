import Unification.BitFromIt.InformationVsIdea
import Unification.BitFromIt.ProofIrrelevance
import Unification.BitFromIt.CertificationVsDigestion
import Unification.BitFromIt.MeasurabilityHorizon
import Unification.BitFromIt.GrokkingResonance
import Unification.BitFromIt.IncompletenessExtender
import Unification.BitFromIt.TimeRoot
import Unification.BitFromIt.FiniteLifts
import Unification.BitFromIt.DimensionLadder
import Unification.BitFromIt.CouplingSpace
import Unification.BitFromIt.FieldOscillators
import Unification.BitFromIt.EmbeddedFieldLoop

/-!
# Formal Companion to *Bit from It*

This file imports twelve companion modules and bundles seven results in
`bit_from_it_core_bundle`. The module summaries also describe separate theorems.

1. `Unification.BitFromIt.InformationVsIdea` — for `n ≥ 2`, the bundle rules out
   computing real matrix multiplication by two linear encoders into `n²` channels,
   pointwise multiplication and a linear decoder. Separately,
   `InformationVsIdea.distinct_wholes_same_cuts` gives equal flattening ranks
   `(n², n², n²)` over any field. For `n ≥ 1`, the factored product expression
   for `∏ (1 + xᵢ)` uses exactly `2n - 1` binary operations.
2. `Unification.BitFromIt.ProofIrrelevance` — definitional proof irrelevance
   and invariance under padding or stripping idle gears in a gear train.
3. `Unification.BitFromIt.CertificationVsDigestion` — when readers differ in
   grade or understanding on the same trace, the trace alone cannot determine
   the differing outcome. A two-reader example exhibits both differences.
4. `Unification.BitFromIt.MeasurabilityHorizon` — `ε^d → 0` for `0 ≤ ε < 1`.
   For `ε > 0`, finite covers of `[0, 1]^d` by sets of diameter at most `ε`
   or `[-1, 1]^d` by sets of diameter at most `2ε` require at least `(1 / ε)^d`
   cells in the sup metric. For `0 < ε < 1` and `N ≥ (1 / ε)^d`,
   `d ≤ log N / log (1 / ε)`. Resource corollaries require cell or sample counts
   within the respective operations or storage budget. Slope bounds also require
   at least two samples, a positive correlation sum at `r₁ > 0` and `r₂ ≥ 10 r₁`.
5. `Unification.BitFromIt.GrokkingResonance` — for `n ≠ 0`, `phaseChar_add`
   sends addition in `ZMod n` to multiplication for each character. The fundamental
   character `phaseChar n 1` differs from `1` at every `x ≠ 0`
   (`phaseChar_one_ne_one_of_ne_zero`), and every character sends `0` to `1`
   (`phaseChar_zero`). Orthogonality yields a unique resonance maximum.
6. `Unification.BitFromIt.IncompletenessExtender` — strict extension chains
   exclude their strict upper bounds. In the uniform-history thermal model with
   `1 < |B| < |K|^T`, `thermal_overflow_record_unpredictable` exhibits an instance
   of `RecordUnpredictability`. Incompleteness and the lift restriction enter as
   named premises.
7. `Unification.BitFromIt.TimeRoot` — clock comparisons, named timing premises
   and infinite-dimensional continuous delay histories for `τ > 0`.
8. `Unification.BitFromIt.FiniteLifts` — in `ℓ²` the finite stages have dense,
   meagre union and can approximate any target to any positive tolerance on
   any finite family of continuous linear readouts. Infinite-dimensional real
   Banach spaces have no countable algebraic basis.
9. `Unification.BitFromIt.DimensionLadder` — countable trace images in exact
   real coordinates, finite-precision reversals and meagre continuous
   finite-parameter images in infinite-dimensional spaces. For `k ≥ 2`, `N ≥ 1`
   and a region of `ℝᴺ` between closed balls of positive radii, its packing
   count eventually exceeds that of bounded-length traces and falls below
   those of the specified compact cubes (`metric_entropy_ladder`).
10. `Unification.BitFromIt.CouplingSpace` — a stack of `L` samples on `N`
    channels has dimension `N * L`. Assuming the full domain `C(K, ℝ)` for
    infinite compact Hausdorff `K`, finite point samples cannot determine a
    strictly positive linear functional and finite-dimensional linear encoders
    cannot determine an injective drive. The module also counts independent
    pairwise coordinates and bounds the span of states visited under arbitrary
    additive noise.
11. `Unification.BitFromIt.FieldOscillators` — examples show sensitivity to
    embedding, back-action and delay. For `n ≥ 3` and `τ > 0`, a constructed
    quadratic system has nonzero third mixed difference, ruling out an
    all-pairs drive for that example. The instantaneous field has rank at most
    `n + n²`. The field-history range is infinite-dimensional for `τ > 0`
    when some source has nonzero kernel response. Specific families varying
    an active edge delay or a field lag witness linear independence over a
    continuum of delays.
12. `Unification.BitFromIt.EmbeddedFieldLoop` — `SameShape.preserves_mixedThirdDiff`
    transports the difference up to a nonzero scale. Independent matrix-unit
    spans for the three hops yield the matrix multiplication tensor. Diagonal,
    jointly triangular and simultaneously diagonalizable cases reduce to a
    diagonal contraction, with tensor separation for `n ≥ 2`. Under a strictly
    positive kernel, nonnegative graph weights and a real eigenbasis of nonnegative
    columns with distinct eigenvalues, `point_readout_observability` reconstructs
    the field in the finite mode span from `n` samples at one point.

`docs/BIT_FROM_IT.md` maps selected claims, including theses with no declaration,
and records `#print axioms` results for a subset of the companion.
-/

namespace Unification.BitFromIt

open InformationVsIdea ProofIrrelevance CertificationVsDigestion
  MeasurabilityHorizon GrokkingResonance IncompletenessExtender TimeRoot

/-- Top-level synthesis bundling seven core mathematical statements across the
seven targets of the *Bit from It* formal companion (uses only Lean's standard
axioms; no physical, empirical, or external metamathematical named premises). -/
theorem bit_from_it_core_bundle {n m : ℕ} (hn : 2 ≤ n) [NeZero m]
    {P : Prop} (p q : P) {τ : ℝ} (hτ : 0 < τ) :
    -- (1) For n ≥ 2, real matrix multiplication has no such linear factorisation
    -- through pointwise multiplication. For equal flattening ranks see
    -- InformationVsIdea.distinct_wholes_same_cuts.
    (¬ ∃ (P_map Q_map : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (R_map : (Fin (n * n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        ∀ A B, A * B = R_map (P_map A * Q_map B)) ∧
    -- (2) Kernel definitional proof irrelevance
    (p = q) ∧
    -- (3) Trace alone does not determine differing reader digestion grades
    (∀ {Trace Reader : Type} (M : DigestionModel Trace Reader) (t : Trace) {r₁ r₂ : Reader},
      M.digestionGrade (M.digest r₁ t) ≠ M.digestionGrade (M.digest r₂ t) →
      ¬ ∃ f : Trace → ℕ, ∀ r : Reader, f t = M.digestionGrade (M.digest r t)) ∧
    -- (4) Covering lower bound diverges at fixed precision 1/2
    Filter.Tendsto (fun d : ℕ => (1 / (1 / 2 : ℝ)) ^ d) Filter.atTop Filter.atTop ∧
    -- (5) Modular addition becomes phase multiplication on ZMod m
    (∀ k a b : ZMod m, phaseChar m k (a + b) = phaseChar m k a * phaseChar m k b) ∧
    -- (6) No member of a strict chain strictly extends every stage of the chain
    (∀ {Theory Sentence : Type*} (S : FormalSystem Theory Sentence)
      (c : ℕ → Theory) (U : Theory), (∀ k, S.StrictExtends (c k) U) → U ∉ Set.range c) ∧
    -- (7) No free global central clock and infinite-dimensional delay history space
    (IsEmpty Unification.Simultaneity.GlobalCentralClock ∧
      ¬ Module.Finite ℝ C(DelayWindow τ, ℝ)) :=
  ⟨Whole.cuts_do_not_fix_whole hn,
   kernel_proof_irrelevance p q,
   fun M t _ _ hdiff => digestion_not_function_of_trace M t hdiff,
   covering_diverges_with_dim (by norm_num) (by norm_num),
   fun k a b => phaseChar_add m k a b,
   fun S c U hU => no_member_extends_nat_chain S c U hU,
   ⟨no_free_central_clock_1d, continuousDelayHistory_not_finite_dim hτ⟩⟩

end Unification.BitFromIt

#print axioms Unification.BitFromIt.bit_from_it_core_bundle
