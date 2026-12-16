# Compression under a strict exponent saving

[PriceClosed](../lean/mathlib/Unification/OmegaNetworks/PriceClosed.lean)
proves `compress_closed`. For every prime `p`, a separated exponent below
nine fourths over `ZMod p` implies list compression for `P p`. All three
inputs to the price reduction are proved below.

## Companion proof audit

The companion proves the lower bound for every field without an extra
mathematical hypothesis. It proves contact directly. It constructs the
routing and round witnesses inside larger proofs. The exact local
`Menus` and `BoundedRounds` statements are not separate companion theorems.
Their local proofs use the changes of quantifiers described below.

| Statement | Companion declaration | Proved outright in the companion? | Source lines |
| --- | --- | --- | --- |
| `Prices.ContactBound` | `Valued.contact_of_not_shared` via `Problem.gap_eq_zero` and `Leaves.contact` | Yes. Take the square component and use `sharedPrice_iff_finiteTests`. | `Valued/Shared` 268–306, 486–503, 525–579 and `Prices/Motion/Tripod` 549–552, with their dependencies. |
| Shared price → `Routing.Menus` | `Routing.routes_of_shared_price`, `Parameters.rig`, `Rig.compatible`, `Routing.local_of_routes` | Yes for the construction. Keep the fixed palette and the engine built at each large height. | `Routing/Dual` 142–195, 308–317, `Routing/Packets` 551–563 and `Routing/Control/Install` 156–193, 376–391, 430–448, with their dependencies. |
| Shared price and wide verifier → `Rounds.BoundedRounds` | `Rounds.polyInstallable_of_controller` with `SphereScale.controlled` | Yes for the construction. The local interface also generalizes the choice of levels and span bound. | `Rounds/Installation` 10–14, `Rounds/Construct` 209–364, `Sphere/Price/Run` 646–681 and `Assembly/Serial` 630–651, with their dependencies. |

Line ranges identify extraction sites. The transitive
imports of the three source groups cover 55,207, 126,645 and 222,882 lines
respectively, counting entire modules, including overlap and unused results.
The groups are `Valued/Shared`, `Routing/Dual`, and the union of
`Rounds/Construct` with `Sphere/Price/Run`.

* `formalOmega_lower_bound_via_lists` uses `compression_of_square_saving`.
  Its price comes from `shared_of_saving`, which rules out failure of
  sharing over the countable algebraic closure by exponent invariance.
  The contact proof constructs an uncountable extension. A nonzero gap
  yields moving leaves, whose tripod gives `StarTripod.square_of_limit`.
  The separate lemma `compressed_list_is_squeeze` takes a price as input.
* `models_of_shared_price` constructs the comparison models.
  `Coloring.factors` supplies the factorization used by `make_routes`.
  For a requested ratio denominator `m > 0`, take routes at `m + 1`.
  Then `b = h / (m + 1) + T.overhead` is eventually at most `h`, even
  when `m = 1`. This is needed by `Routes.portGroup`. Its fiber bound
  is `2 ^ (b + s.p)`, so use `K = T.overhead + s.p` in `Menus`.
  The palette and dispatch exponent precede the height. `Engine.correct`
  works for every payload exponent with transport bound 4812.
* The controller comes from `SphereScale.controlled`. The proof uses the
  supplied wide verifier in `restart_plan` and `Contraction.Prices.eventual`.
  It fixes the design, field and label exponent before the levels are
  supplied. The cost estimates use the supplied nonnegative span
  coefficient directly.

## Main library

Both implications hold for every finite field `F`. The first follows from
`Routing.menus_of_saving` and `Routing.Menus.protocol`. The second follows
from `Rounds.boundedRounds_of_saving` and `Rounds.BoundedRounds.uniformStage`.
All names below are in `Unification.OmegaNetworks`, with
`OmegaLowerInternal` and `OmegaUpper` open.

```lean
Circuit.omega F < 9 / 4 → Radix.Protocol F
Circuit.omega F < 9 / 4 → Shaving.UniformStage F
```

[PriceClosed](../lean/mathlib/Unification/OmegaNetworks/PriceClosed.lean)
proves `compress_closed` by applying `prime_compress_of_price_bounds`.
There are no remaining compression hypotheses beyond primality and the
strict saving in the statement.

```lean
∀ p : ℕ, p.Prime → separatedOmega (ZMod p) < 9 / 4 → Lists.Compress (P p)
```

## Proved reductions

[CompressClosed](../lean/mathlib/Unification/OmegaNetworks/CompressClosed.lean)
proves `prime_compress_of_constructions` with exactly this conclusion under
the following two hypotheses, needed only for prime fields with a saving.

```lean
∀ p : ℕ, ∀ [Fact p.Prime], Circuit.omega (ZMod p) < 9 / 4 → Routing.Menus (ZMod p)
∀ p : ℕ, ∀ [Fact p.Prime], Circuit.omega (ZMod p) < 9 / 4 →
  Radix.WideTag (ZMod p) → Rounds.BoundedRounds (ZMod p)
```

* `Routing.Menus.localProtocol` converts finite tables of fast local operators
  and correct controllers into a local transport protocol.
  `Transport.LocalProtocol.protocol` groups the transports, packs them into
  batches and closes a layer of shorter permutation calls. Together they give
  `Routing.Menus.protocol : Routing.Menus F → Radix.Protocol F`.
* `Rounds.BoundedRounds.installable` chooses the scales, bounds the input
  dictionary and assembles the transitions into a single network. It handles
  zero exterior width by a separate scalar construction.
  `Rounds.Installable.uniformStage` applies the cost bounds throughout the
  field-size window. Their composite is
  `Rounds.BoundedRounds.uniformStage : Rounds.BoundedRounds F → Shaving.UniformStage F`.
* `compress_of_menus_and_rounds` supplies the wide verifier from routing and
  applies `compress_of_protocol_and_stage`. The prime specialization uses
  `P_prime` and `Circuit.omega_eq_separatedOmega`.

## From failed tests to a nonconstant disk motion

[PriceSeparation](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean)
proves `Valued.separated_of_not_finiteTests` over every countable infinite
field. Failure of the finite tests gives a finite tuple of shifts on an
open valuation disk. At every maximizing translation, each joint
assignment separates some pair by a positive wire distance. This step
uses no squared-distance comparison.

Under `Routing.SpectralComparison F`, the minimum-radius assignments are
unique. [PriceGap](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean)
constructs a translation-invariant pseudometric of diameter at most one.
Separation gives positive displacement, and shifts of sufficiently high
valuation have arbitrarily small displacement.
[PriceSubmean](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean)
proves the weighted mean inequality simultaneously for all marked tensors
outside a countable exceptional set. The weights are proportional to the
reciprocals of the positive arm radii.

[PriceAtlas](../lean/mathlib/Unification/OmegaNetworks/PriceAtlas.lean)
packages these prices into `Valued.Problem.atlas`. A placement on which all
logarithmic prices vanish uses a character from a separated pair at scale
zero. The last theorem, `Prices.contactBound_of_motion`, reduces
`Prices.ContactBound` to exactly the two arguments below, in namespace
`Prices` with `Motion` and `K0` open. Both arguments are now proved.

```lean
    (comparison : ∀ (F : Type) [Field F] [IsAlgClosed F] [Infinite F] [Countable F],
      Routing.SpectralComparison F)
    (bound : ∀ (F E : Type) [Field F] [IsAlgClosed F] [Infinite F] [Countable F]
      [Field E] [Uncountable E] [PseudoMetricSpace (G E)] (A : Atlas F (G E)),
      A.Invariant → MovingAt E A 1 → (∀ x y : G E, dist x y ≤ 1) →
      (∀ ε : ℝ, 0 < ε → ∃ N : ℚ, 0 < N ∧ ∀ g : G E, ↑N ≤ val E (idx g) → dist g 1 ≤ ε) →
      (∃ g : G E, 0 < dist g 1) → 9 / 4 ≤ Circuit.omega F) :
    ContactBound
```

[PriceSpectral](../lean/mathlib/Unification/OmegaNetworks/PriceSpectral.lean)
proves `Routing.spectralComparison` for every field. It extends midpoint
comparison on wire models to all ratios.
[PriceMotion](../lean/mathlib/Unification/OmegaNetworks/PriceMotion.lean)
proves `Prices.leaves_of_motion` by taking the action hull and using positive
displacement to exclude a constant motion.
[PriceTripod](../lean/mathlib/Unification/OmegaNetworks/PriceTripod.lean)
constructs a homogeneous tripod whose defect tends to zero at the reciprocal
face. [PriceUniform](../lean/mathlib/Unification/OmegaNetworks/PriceUniform.lean)
proves uniform comparison for the tripod. The minimum principle in
[PriceFace](../lean/mathlib/Unification/OmegaNetworks/PriceFace.lean)
then propagates the zero and gives the square lower bound.

[PriceContact](../lean/mathlib/Unification/OmegaNetworks/PriceContact.lean)
proves `Prices.motion_bound` and applies `Prices.contactBound_of_motion`
to obtain `Prices.contactBound`. Its corollary `Prices.sharedPrice_of_saving`
gives a shared price over the algebraic closure of every finite field
with a strict saving.

## Sufficient inputs through a shared price

`prime_compress_of_price_bounds` proves the same prime conclusion assuming
the three statements below. All three are proved.

1. The proved contact bound is `Prices.ContactBound`, defined in
   [CompressSaving](../lean/mathlib/Unification/OmegaNetworks/CompressSaving.lean).

   ```lean
   ∀ (K : Type) [Field K] [IsAlgClosed K] [Infinite K] [Countable K],
     ¬ Prices.FiniteTests K → 9 / 4 ≤ Circuit.omega K
   ```

   `Prices.sharedPrice_iff_finiteTests` proves the equivalence between a
   shared price and the finite tests with arbitrarily small positive slack.
   Each test still quantifies over every parameter outside the exceptional
   set. `Circuit.omega_le_of_algebra` proves that extending scalars preserves
   a strict saving. With the displayed bound, `Prices.ContactBound.sharedPrice`
   gives a shared price over the algebraic closure of a finite field with a saving.

2. [PriceMenus](../lean/mathlib/Unification/OmegaNetworks/PriceMenus.lean)
   constructs the routing controllers of
   [CompressProfiles](../lean/mathlib/Unification/OmegaNetworks/CompressProfiles.lean).

   ```lean
   ∀ (K : Type) [Field K] [Finite K],
     Prices.SharedPrice (AlgebraicClosure K) → Routing.Menus K
   ```

   `Routing.menus_of_shared_price` uses the transport bound 4812.
   For ratio denominator `m`, the proof takes routes at `m + 1` and fixes
   the palette and dispatch exponent before choosing a height. The port
   groups have size at most `2 ^ (h / m + T.overhead + s.p)`. One controller
   handles every dyadic payload width. `Routing.menus_of_saving` supplies
   its hypothesis using `Prices.sharedPrice_of_saving`.

3. [PriceBounded](../lean/mathlib/Unification/OmegaNetworks/PriceBounded.lean)
   constructs the bounded rounds of
   [CompressRounds](../lean/mathlib/Unification/OmegaNetworks/CompressRounds.lean).

   ```lean
   ∀ (K : Type) [Field K] [Finite K],
     Prices.SharedPrice (AlgebraicClosure K) → Radix.WideTag K → Rounds.BoundedRounds K
   ```

   `Rounds.boundedRounds_of_shared_price` constructs
   [`Rounds.Levels.Trace`](../lean/mathlib/Unification/OmegaNetworks/CompressTrace.lean)
   for every eligible choice of levels. An encoding is good at step `j`
   if it is the encoding of a layer satisfying `Levels.Current` at `j`.
   `Layer.encoded` uses `Assembly.Encoding.projected` to show that each
   encoded bit depends on at most one input bit.

   * [PricePhase](../lean/mathlib/Unification/OmegaNetworks/PricePhase.lean)
     starts the trace with `Levels.starting_layer_of_box`, using the
     supplied label bound directly. `Levels.Current.init_budget` pays
     for this encoding.
   * [PriceController](../lean/mathlib/Unification/OmegaNetworks/PriceController.lean)
     proves `Rounds.SphereScale.controlled` for the local concentration
     step. The same bounds work across the permitted field extensions.
   * [PriceMajorants](../lean/mathlib/Unification/OmegaNetworks/PriceMajorants.lean)
     proves `Levels.Current.paid_round`, `Levels.Current.finish` and
     `Levels.paid_finish`. A common cost factor, arity factor and label
     bound cover all transitions and the final evaluator. They are
     independent of the levels, working extension and input diagram.

## Theorem index for the reductions through PriceAtlas

The links point to individual declarations, including local lemmas. The
sections follow dependency order. Each summary assumes the hypotheses of
the linked declaration. Here comparison means `Routing.SpectralComparison`.

<details>
<summary>PriceIntegral (58)</summary>

| Theorem | Statement |
| --- | --- |
| [`top_restricts`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L28) | Every field restriction uses entries in the full subring. |
| [`restricts_iff`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L32) | An integral restriction is equivalent to a coefficient identity with integral matrices. |
| [`Restricts.forget`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L38) | Forgetting integrality gives an ordinary restriction. |
| [`Restricts.pullback`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L42) | Coordinate pullback is an integral restriction. |
| [`Restricts.refl`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L51) | Integral restriction is reflexive. |
| [`Restricts.trans`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L54) | Integral restrictions compose. |
| [`forget_equiv`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L75) | Integral equivalence implies ordinary equivalence. |
| [`equiv_coeff`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L77) | Reindexing legs without changing coefficients preserves integral equivalence. |
| [`relabel`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L83) | Relabeling terms and legs preserves integral equivalence. |
| [`Restricts.mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L89) | Integral restrictions respect products. |
| [`Restricts.add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L105) | Integral restrictions respect sums. |
| [`applyLocal_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L153) | Local evaluation splits across a direct sum. |
| [`comm_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L179) | Raw addition commutes up to integral equivalence. |
| [`assoc_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L183) | Raw addition associates up to integral equivalence. |
| [`nil_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L187) | Zero is a left additive identity up to integral equivalence. |
| [`comm_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L195) | Raw multiplication commutes up to integral equivalence. |
| [`assoc_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L200) | Raw multiplication associates up to integral equivalence. |
| [`unit_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L205) | One is a left multiplicative identity up to integral equivalence. |
| [`nil_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L210) | Zero annihilates a raw tensor up to integral equivalence. |
| [`distrib_left`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L215) | Raw multiplication distributes over addition up to integral equivalence. |
| [`ofRaw_eq`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L235) | Integrally equivalent representatives have the same class. |
| [`ofRaw_le`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L242) | The quotient order reverses the direction of restriction. |
| [`ofRaw_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L259) | Passing to classes preserves addition. |
| [`ofRaw_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L260) | Passing to classes preserves multiplication. |
| [`comm_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L262) | Addition of integral tensor classes commutes. |
| [`comm_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L265) | Multiplication of integral tensor classes commutes. |
| [`distrib_left`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L268) | Multiplication of classes distributes over addition. |
| [`add_le_add_right`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L290) | Adding a common summand preserves order. |
| [`mul_le_mul_left`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L293) | Multiplying by a common factor preserves order. |
| [`restricts_pad`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L311) | Restriction to a padded tensor factors through integral covectors. |
| [`pad_restricts`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L333) | Padding preserves and reflects integral restriction. |
| [`close_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L357) | Closing a direct sum closes each summand separately. |
| [`close_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L381) | A padded factor passes through closure. |
| [`pad_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L406) | Padding preserves zero up to integral equivalence. |
| [`pad_one`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L410) | Padding preserves one up to integral equivalence. |
| [`pad_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L418) | Padding preserves products up to integral equivalence. |
| [`pad_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L428) | The sum of padded tensors restricts to the padded sum. |
| [`pad_ofRaw`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L462) | Padding a class agrees with padding its representative. |
| [`pad_le_ofRaw_iff`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L464) | A padded lower bound is witnessed by integral closure. |
| [`pad_close_le`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L468) | Padding an integral closure gives a lower bound for the original tensor. |
| [`padding`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L472) | Integral padding satisfies the price extension conditions for padding. |
| [`zero_le`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L502) | Zero is the least integral tensor. |
| [`ofRaw_eq_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L506) | A representative has zero class exactly when all its coefficients vanish. |
| [`scalar_one`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L519) | The unit scalar represents one. |
| [`scalar_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L526) | Scalar tensors preserve multiplication. |
| [`pad_scalar`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L531) | Padding preserves scalar tensors. |
| [`scalar_coeff`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L540) | Each coefficient gives a scalar lower bound. |
| [`positive_scalar`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L544) | Every nonzero scalar has positive price. |
| [`lower_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L553) | A nonzero tensor dominates a padded tensor of positive price. |
| [`table_coeff`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L575) | The coefficient table recovers the tensor class. |
| [`table_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L578) | The zero table represents zero. |
| [`table_add`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L581) | The table of a sum is bounded by the sum of the tables. |
| [`table_single`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L608) | A single-entry table is bounded by its scalar. |
| [`table_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L633) | A common scalar bound controls a table up to a natural factor. |
| [`upper_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L658) | A padded tensor times a natural factor bounds any tensor on the enlarged set. |
| [`extensionData`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L693) | Integral padding provides the data for extending a monotone character. |
| [`extension_iff`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L697) | Finite product inequalities characterize simultaneous extension. |
| [`assisted_minimum`](../lean/mathlib/Unification/OmegaNetworks/PriceIntegral.lean#L704) | The assisted price is the minimum among extension prices. |

</details>

<details>
<summary>PriceInterpolation (17)</summary>

| Theorem | Statement |
| --- | --- |
| [`le_of_pow_le_polynomial_mul_pow`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L26) | Polynomial losses disappear when comparing exponential bases. |
| [`forget_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L86) | Forgetting integrality preserves order. |
| [`table_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L91) | The table of coordinate products represents the tensor product. |
| [`scalar_table`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L99) | Scaling a table multiplies it by a scalar tensor. |
| [`scalar_le_one`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L106) | An integral scalar tensor is bounded by one. |
| [`Family.mul`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L138) | Multiplying polynomial families adds their degree bounds. |
| [`Family.pow`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L146) | Taking a power multiplies the degree bound by the exponent. |
| [`table_sum_le`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L155) | The table of a finite sum is bounded by the sum of its tables. |
| [`Family.weighted`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L167) | Interpolation bounds a family by a weighted sum of node tensors. |
| [`Family.interpolate`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L185) | Integral interpolation weights bound a price by the sum of node prices. |
| [`Family.bound_scalar`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L204) | A uniform price bound on an infinite set of suitable nodes extends across the subring. |
| [`Family.bound`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L227) | An infinite set of integral nodes with integral inverse differences transfers a uniform price bound. |
| [`aided_nonneg`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L252) | Assisted prices are nonnegative. |
| [`test_iff`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L257) | Tensor power tests characterize an assisted price bound. |
| [`test_with_loss`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L269) | Linear losses in power tests preserve the assisted bound. |
| [`Family.test_nodes`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L303) | Weighted node prices control a padded lower bound of a tensor power. |
| [`Family.assisted_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceInterpolation.lean#L332) | A common assisted bound on an infinite set of suitable nodes extends across the subring. |

</details>

<details>
<summary>PriceMeasurements (27)</summary>

| Theorem | Statement |
| --- | --- |
| [`sample_coeff`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L28) | Sampling applies a linear functional to each coefficient. |
| [`Restricts.sample`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L31) | Sampling carries restrictions over constants to ordinary restrictions. |
| [`side`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L48) | Sampling preserves a factor expansion extended by zero on one side. |
| [`sample_add`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L67) | Sampling respects addition up to equivalence. |
| [`sample_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L91) | Sampling preserves order. |
| [`sample_table`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L94) | Sampling a table applies the functional entrywise. |
| [`coeff_map`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L115) | A field map acts coefficientwise on raw tensors. |
| [`Restricts.map`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L133) | A map preserving the specified subrings carries integral restrictions to integral restrictions. |
| [`map_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L160) | Mapping tensors along such a map preserves order. |
| [`top_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L170) | Viewing ordinary tensors over the full subring preserves order. |
| [`fromBase_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L178) | Extension from the base field preserves order. |
| [`sample_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L183) | Base-field factors pass through sampling. |
| [`sample_scalar`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L192) | A scalar factor can be absorbed into the sampling functional. |
| [`generic_line`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L221) | A strict lower price bound at one point of a line holds off a finite set. |
| [`sample_bounded`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L248) | All sample prices of a fixed tensor have a common upper bound. |
| [`best_le`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L259) | A uniform sample bound controls the supremum. |
| [`le_best`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L266) | Each eligible sample price is bounded by the supremum. |
| [`best_nonneg`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L272) | The supremum of sample prices is nonnegative. |
| [`best_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L277) | The supremum respects tensor order. |
| [`best_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L280) | The sample supremum vanishes at zero. |
| [`best_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L283) | Base-field factors scale the sample supremum by their price. |
| [`best_add`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L298) | Over an infinite base field the sample supremum is additive. |
| [`separates`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L344) | A functional with cutoff zero detects the unit. |
| [`best_unit`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L366) | The unit has positive sample supremum at cutoff zero. |
| [`best_shift`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L379) | A scalar valuation bound shifts the cutoff in a supremum estimate. |
| [`exists_floor`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L395) | Every valuation has a negative integer lower bound. |
| [`best_floor`](../lean/mathlib/Unification/OmegaNetworks/PriceMeasurements.lean#L402) | For each tensor sufficiently low cutoffs give zero supremum. |

</details>

<details>
<summary>PriceLift (11)</summary>

| Theorem | Statement |
| --- | --- |
| [`weighted_state`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L20) | Geometric weighting gives a monotone additive state with exponential scalar bounds. |
| [`stable_sum`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L89) | Stable upper bounds add over finite sums. |
| [`stable_nat`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L96) | Natural multiples scale a stable upper bound. |
| [`weighted_character`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L102) | A monotone character extends the base price with integer valuation bounds. |
| [`of_polynomial`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L182) | A finite polynomial table has a common degree bound. |
| [`Family.bound_constants`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L189) | A price bound on constants extends to integral parameters. |
| [`bound_grid`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L200) | Coordinatewise interpolation extends a constant grid bound to the integral grid. |
| [`integral_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L224) | Controlling integral scalars makes a price monotone for integral restrictions. |
| [`ITensor.scalar_pow`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L272) | Scalar tensors preserve powers. |
| [`scalar_values`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L278) | Integer valuation estimates determine exact prices at rational valuations. |
| [`exists_lift`](../lean/mathlib/Unification/OmegaNetworks/PriceLift.lean#L308) | A base price lifts to integral tensors with the prescribed exponential scalar values. |

</details>

<details>
<summary>PriceTests (7)</summary>

| Theorem | Statement |
| --- | --- |
| [`fromBase_table`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L20) | Extension of a base table maps every entry into the larger field. |
| [`lift_test`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L31) | An old-site restriction bound survives lifting the price. |
| [`lift_assisted`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L83) | Lifting does not increase the assisted price of a base tensor. |
| [`fromBase_pad`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L106) | Base extension commutes with padding. |
| [`Family.list_prod`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L115) | Finite products of polynomial families are polynomial families. |
| [`liftFamily_constant`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L131) | A lifted family evaluated at a constant agrees with base extension. |
| [`lift_shared`](../lean/mathlib/Unification/OmegaNetworks/PriceTests.lean#L140) | Product tests off a finite exceptional set give a shared extension at each integral parameter. |

</details>

<details>
<summary>PriceDisk (14)</summary>

| Theorem | Statement |
| --- | --- |
| [`single_mem`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L31) | Single monomials belong to the generated field. |
| [`t_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L40) | The parameter to exponent zero is one. |
| [`t_ne_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L42) | Rational powers of the parameter are nonzero. |
| [`t_add`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L45) | Adding exponents multiplies monomials. |
| [`t_pow`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L50) | Natural powers multiply monomial exponents. |
| [`val_def`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L58) | The valuation is the order of the series. |
| [`val_t`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L60) | A monomial has valuation equal to its exponent. |
| [`val_C`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L63) | Nonzero constants have valuation zero. |
| [`scale_basis`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L108) | A common power of the scale makes the interpolation coefficients integral. |
| [`small_nodes`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L128) | There are sufficiently many distinct open-disk nodes with controlled interpolation coefficients. |
| [`Family.bound_disk`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L158) | A price bound on the open disk extends to the closed disk. |
| [`finiteTests_of_disk`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L211) | Synchronization of lifted prices implies the finite tests. |
| [`uncountable_extension`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L234) | An uncountable coefficient field exists with integral base constants. |
| [`obstruction_of_not_finiteTests`](../lean/mathlib/Unification/OmegaNetworks/PriceDisk.lean#L248) | Failure of the finite tests gives a lifted price that fails disk synchronization. |

</details>

<details>
<summary>PriceWires (21)</summary>

| Theorem | Statement |
| --- | --- |
| [`shared_all`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L39) | A diagonal shared by all sites represents its width. |
| [`shared_one`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L47) | A shared diagonal of width one is the unit. |
| [`shared_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L55) | Multiplying shared diagonals multiplies their widths. |
| [`shared_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L72) | On a nonempty support the shared diagonal increases with width. |
| [`wire_comm`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L93) | Exchanging wire endpoints preserves the wire. |
| [`wire_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L97) | A wire increases with width. |
| [`one_le_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L100) | A positive-width wire dominates one. |
| [`shared_subset`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L113) | Enlarging the support increases the shared diagonal. |
| [`shared_join`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L129) | Overlapping supports give a product bound for their union. |
| [`wire_triangle`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L153) | Two consecutive wires dominate a direct wire of the same width. |
| [`wire_self`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L158) | A positive-width loop represents one. |
| [`positiveNat_map_pow`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L189) | Multiplicativity on positive integers preserves natural powers. |
| [`monotone_multiplicative_log_cross_le`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L201) | Comparing powers gives a cross inequality between logarithmic growth rates. |
| [`exists_power_of_monotone_multiplicative`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L250) | A monotone multiplicative function between one and the input is a power with exponent in the unit interval. |
| [`dist_self`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L302) | A site has zero wire distance from itself. |
| [`dist_comm`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L305) | Wire distance is symmetric. |
| [`price_bounds`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L312) | The price of a positive-width wire lies between one and its width. |
| [`dist_nonneg`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L320) | Wire distance is nonnegative. |
| [`dist_le_one`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L324) | Wire distance is at most one. |
| [`price_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L329) | Wire price equals width raised to wire distance. |
| [`dist_triangle`](../lean/mathlib/Unification/OmegaNetworks/PriceWires.lean#L343) | Wire distance satisfies the triangle inequality. |

</details>

<details>
<summary>PriceSites (62)</summary>

| Theorem | Statement |
| --- | --- |
| [`fiber_prod`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L26) | A product over all fibers equals the product over the original domain. |
| [`coeff_group`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L33) | Grouping reads coefficients by unpacking fiber coordinates. |
| [`Valued.Restricts.group`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L38) | Grouping preserves integral restrictions. |
| [`Restricts.group`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L56) | Grouping preserves ordinary restrictions. |
| [`Valued.Restricts.rows`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L62) | Copying or zeroing rows after relabeling gives an integral restriction. |
| [`Restricts.rows`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L78) | Copying or zeroing rows after relabeling gives an ordinary restriction. |
| [`integral_group_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L83) | Grouping preserves zero up to integral equivalence. |
| [`group_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L88) | Grouping preserves zero up to ordinary equivalence. |
| [`integral_group_one`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L91) | Grouping preserves one up to integral equivalence. |
| [`group_one`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L96) | Grouping preserves one up to ordinary equivalence. |
| [`integral_group_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L99) | Grouping preserves products up to integral equivalence. |
| [`group_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L108) | Grouping preserves products up to ordinary equivalence. |
| [`integral_group_add`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L113) | Surjective grouping preserves sums up to integral equivalence. |
| [`group_add`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L155) | Surjective grouping preserves sums up to ordinary equivalence. |
| [`group_ofRaw`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L172) | Grouping a tensor class groups its representative. |
| [`group_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L175) | Surjective grouping preserves tensor order. |
| [`group_pad`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L193) | Grouping back to the original sites undoes raw padding up to equivalence. |
| [`label_rows`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L217) | Matching label equalities give a restriction between indicator tensors. |
| [`group_shared`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L229) | Grouping a raw diagonal maps its support to the image. |
| [`group_pad`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L265) | Grouping back to the original sites undoes tensor padding. |
| [`group_shared`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L270) | Grouping a shared diagonal maps its support to the image. |
| [`group_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L274) | Grouping a wire maps both endpoints. |
| [`integral_group_id`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L297) | Identity grouping preserves integral equivalence to the original tensor. |
| [`group_id`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L305) | Identity grouping preserves ordinary equivalence to the original tensor. |
| [`integral_group_comp`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L308) | Grouping composes up to integral equivalence. |
| [`group_comp`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L319) | Grouping composes up to ordinary equivalence. |
| [`integral_group_inl`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L323) | Grouping by the left inclusion agrees with padding up to integral equivalence. |
| [`group_inl`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L339) | Grouping by the left inclusion agrees with padding up to ordinary equivalence. |
| [`place_ofRaw`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L349) | Ordinary placement groups the raw representative. |
| [`place_eq_group`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L352) | Surjective placement equals ordinary grouping. |
| [`place_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L355) | Ordinary placement preserves order. |
| [`place_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L358) | Ordinary placement preserves zero. |
| [`place_one`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L359) | Ordinary placement preserves one. |
| [`place_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L361) | Ordinary placement preserves products. |
| [`place_id`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L365) | Identity placement fixes ordinary tensors. |
| [`place_comp`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L368) | Successive ordinary placements compose. |
| [`place_inl`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L372) | Placement by left inclusion pads ordinary tensors. |
| [`place_add_le`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L376) | Ordinary placement is subadditive. |
| [`place_shared`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L386) | Ordinary placement maps the support of a shared diagonal to its image. |
| [`place_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L390) | Ordinary placement maps wire endpoints. |
| [`place_ofRaw`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L415) | Integral placement groups the raw representative. |
| [`place_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L418) | Integral placement preserves order. |
| [`place_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L421) | Integral placement preserves zero. |
| [`place_one`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L424) | Integral placement preserves one. |
| [`place_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L427) | Integral placement preserves products. |
| [`place_id`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L431) | Identity placement fixes integral tensors. |
| [`place_comp`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L434) | Successive integral placements compose. |
| [`place_inl`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L438) | Placement by left inclusion pads integral tensors. |
| [`place_eq_group`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L449) | Surjective placement equals integral grouping. |
| [`group_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L452) | Surjective grouping preserves integral tensor order. |
| [`group_pad`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L455) | Grouping back to the original sites undoes integral padding. |
| [`place_add_le`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L460) | Integral placement is subadditive. |
| [`place_scalar`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L470) | Integral placement preserves scalar tensors. |
| [`place_fromBase`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L478) | Placement commutes with extension from the base field. |
| [`place_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L486) | Integral placement maps wire endpoints. |
| [`wire_ofRaw`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L490) | An integral wire is represented by the ambient raw wire. |
| [`coeff_extra`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L525) | Adding unused old sites leaves coefficients independent of those coordinates. |
| [`group_extra`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L533) | Inserting unused old sites agrees with raw grouping up to integral equivalence. |
| [`coeff_close`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L556) | Closing contracts the extra factors in the coefficient formula. |
| [`close_extra`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L563) | Closing after adding unused sites agrees with padding after closure. |
| [`close_extra`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L577) | An ordinary padded bound with unused sites factors through the original sites. |
| [`close_extra`](../lean/mathlib/Unification/OmegaNetworks/PriceSites.lean#L600) | An integral padded bound with unused sites factors through the original sites. |

</details>

<details>
<summary>PriceTransport (9)</summary>

| Theorem | Statement |
| --- | --- |
| [`shared_on`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L18) | A label on a nonempty diagonal support gives coefficient one. |
| [`shared_support`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L27) | Each nonzero diagonal coefficient comes from a common label. |
| [`integral_move`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L35) | A wire of the leg width transports one raw leg by an integral restriction. |
| [`move_all`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L102) | Single-coordinate cost bounds multiply to a bound for moving all coordinates. |
| [`log_transport`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L126) | Logarithmic transport cost is bounded by the sum of distances times log widths. |
| [`transport`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L159) | The product of leg wires suffices to change an integral placement. |
| [`price_place_pos`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L170) | Every placement of a nonzero integral tensor has positive price. |
| [`price_transport`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L179) | The change in log price is bounded by the sum of leg transport costs. |
| [`price_place_eq`](../lean/mathlib/Unification/OmegaNetworks/PriceTransport.lean#L192) | Moving each leg through zero distance preserves the price. |

</details>

<details>
<summary>PriceAssignments (28)</summary>

| Theorem | Statement |
| --- | --- |
| [`linear_loss`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L16) | A linear loss in all power inequalities leaves the base inequality unchanged. |
| [`normalize_hom`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L21) | Renormalizing by the positive growth exponent gives an additive monotone character. |
| [`exists_iff`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L102) | An assignment meeting all caps exists exactly when all assisted product tests pass. |
| [`nonneg`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L108) | Assignment prices are nonnegative. |
| [`place_nat`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L113) | Placement of a natural diagonal is bounded by its width. |
| [`place_pad`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L123) | Remapping new sites preserves padded old tensors. |
| [`pull_add`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L126) | Evaluating after remapping new sites preserves addition. |
| [`pull_apply`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L158) | Pullback evaluates the correspondingly placed tensor. |
| [`pull_comp`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L161) | Successive pullbacks evaluate as a single composite pullback. |
| [`pull_id`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L166) | Identity pullback preserves values. |
| [`chain_left`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L180) | Chaining assignments recovers the first assignment on the left. |
| [`chain_right`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L186) | Chaining assignments evaluates the second assignment on the corresponding right placement. |
| [`place_prod`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L192) | Placement commutes with list products. |
| [`combine`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L200) | Two assignments combine while preserving the first and bounding the second from above. |
| [`ext`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L228) | Equality of all tensor prices determines an assignment. |
| [`pull_pull`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L234) | Pullbacks compose as assignments. |
| [`pull_atSite`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L239) | Selecting a site after pullback selects its image. |
| [`atUnit`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L242) | Selecting the sole site fixes a one-site assignment. |
| [`point_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L249) | Restriction to the base field defines a monotone point. |
| [`dist_pull`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L255) | Pullback computes distances on the image sites. |
| [`radius_atSite`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L262) | A selected site's radius equals its distance to the fixed old site. |
| [`dist_nonneg`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L266) | Assignment distances are nonnegative. |
| [`dist_self`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L269) | Assignment self-distance vanishes. |
| [`price_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L271) | A binary wire costs two raised to the assignment distance. |
| [`pull_eq`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L275) | Pointwise zero distance gives identical pullback assignments. |
| [`separate`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L286) | Separately feasible site bounds hold in a single joint assignment. |
| [`pinned_iff`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L321) | The extra pinned test is equivalent to a radius bound. |
| [`pin_exists`](../lean/mathlib/Unification/OmegaNetworks/PriceAssignments.lean#L331) | There is a least common feasible radius in the unit interval. |

</details>

<details>
<summary>PricePeaks (20)</summary>

| Theorem | Statement |
| --- | --- |
| [`cocountable_neBot`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L12) | The cocountable filter on an uncountable field is nontrivial. |
| [`cocountable_countable`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L18) | Cocountable sets are closed under countable intersections. |
| [`Family.assisted_generic`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L38) | A strict assisted lower bound at an integral point holds at all but finitely many constants. |
| [`Family.assisted_max`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L55) | Outside a countable set of constants the assisted price is maximal on the disk. |
| [`countable_tensor`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L94) | Finite-site tensor classes over a countable field form a countable set. |
| [`Family.constant`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L111) | Constant tensor families are polynomial. |
| [`Family.affine`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L117) | Affine substitution preserves polynomial families. |
| [`Family.place`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L124) | Placement preserves polynomial families. |
| [`C_mem`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L140) | Constant series are integral. |
| [`poly_pin`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L185) | Each pinned test is polynomial. |
| [`joint_exists`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L198) | Every finite tuple of integral parameters has a joint assignment. |
| [`joint_pull`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L201) | Pulling back a joint assignment preserves its constraints. |
| [`generic_minimal`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L207) | Outside a countable set of constant translations the least radius is required. |
| [`supports_iff`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L261) | Finite word tests characterize joint assignments subject to extra price bounds. |
| [`test_family`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L273) | Products of tests along affine parameters form polynomial families. |
| [`controls`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L288) | A joint assignment at a peak bounds one at any integral translation. |
| [`generic_peak`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L296) | Outside a countable set of constants the translated tuple is at a peak. |
| [`model_exists`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L310) | A joint assignment exists at a maximizing translation. |
| [`model_peak`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L323) | The chosen model realizes a maximizing translation. |
| [`price_controls`](../lean/mathlib/Unification/OmegaNetworks/PricePeaks.lean#L329) | The chosen price dominates a joint assignment at every integral translation. |

</details>

<details>
<summary>PriceSeparation (10)</summary>

| Theorem | Statement |
| --- | --- |
| [`idx_pos`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L35) | The coordinate of each shift has positive valuation. |
| [`idx_one`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L37) | The identity shift has coordinate zero. |
| [`idx_mul`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L38) | Composition of shifts adds coordinates. |
| [`idx_inv`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L39) | Inverting a shift negates its coordinate. |
| [`idx_injective`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L41) | A shift is determined by its coordinate. |
| [`idx_shift`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L45) | Taking the shift of an open-disk element recovers that coordinate. |
| [`joint_collapse`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L70) | Without separation one assignment works on any finite tuple of shifts. |
| [`collapse`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L90) | Without separation one assignment works on the whole open disk. |
| [`diskSync_of_collapse`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L115) | Failure of separation for all finite problems implies disk synchronization. |
| [`separated_of_not_finiteTests`](../lean/mathlib/Unification/OmegaNetworks/PriceSeparation.lean#L144) | Failed finite tests force a separated finite problem over an uncountable extension. |

</details>

<details>
<summary>PriceComparison (10)</summary>

| Theorem | Statement |
| --- | --- |
| [`between_of_le`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L21) | Two complementary upper distance bounds along a segment must both be sharp. |
| [`fold_apply`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L60) | Folding a new site onto a marked site recovers its evaluation. |
| [`segment`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L69) | Spectral comparison gives an interpolated assignment with a convex squared-radius bound. |
| [`mix_le`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L133) | A geometric mean of two nonnegative values respects their common upper bound. |
| [`pin_unique`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L143) | Under comparison two sites attaining the least feasible radius have zero distance. |
| [`pins_equal`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L161) | Under comparison minimum-radius constraints at every site determine the joint assignment. |
| [`joint_unique`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L195) | Under comparison joint assignments at minimal parameters are unique. |
| [`price_eq`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L201) | Under comparison any joint assignment at a peak gives the chosen price. |
| [`price_pull`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L211) | Under comparison the chosen price commutes with reindexing sites. |
| [`price_shift`](../lean/mathlib/Unification/OmegaNetworks/PriceComparison.lean#L222) | Under comparison integral translations preserve the chosen price. |

</details>

<details>
<summary>PriceContinuity (8)</summary>

| Theorem | Statement |
| --- | --- |
| [`scalar_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L13) | A lower bound on valuation gives an exponential upper bound on scalar price. |
| [`table_sum`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L28) | The price of a sum table is bounded by the sum of its table prices. |
| [`poly`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L40) | A polynomial has uniform valuation bounds for values and differences on the disk. |
| [`coordinate_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L79) | The price of a table is bounded by the sum of its scalar prices. |
| [`Family.uniform_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L94) | Polynomial family prices have uniform bounds for values and differences. |
| [`Family.uniform_continuous`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L126) | Polynomial family prices are uniformly continuous across compatible characters. |
| [`absorb`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L160) | Under comparison a controlled relaxation of the caps loses at most its parameter in squared radius. |
| [`continuity`](../lean/mathlib/Unification/OmegaNetworks/PriceContinuity.lean#L196) | Under comparison sufficiently close minimal parameters have arbitrarily small site distance. |

</details>

<details>
<summary>PriceGap (9)</summary>

| Theorem | Statement |
| --- | --- |
| [`spectral_mono`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L27) | The spectral character of a tuple of shifts is monotone. |
| [`spectral_pull`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L33) | Under comparison reindexing shifts pulls back the spectral character. |
| [`spectral_shift`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L37) | Under comparison common translation fixes the spectral character. |
| [`gap_eq`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L47) | Under comparison the two-shift gap equals the corresponding distance in every tuple. |
| [`gap_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L69) | Every gap is at most one. |
| [`gap_shift`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L71) | Under comparison common translation preserves the gap. |
| [`positive_gap`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L76) | Under comparison separation gives a shift at positive distance from the identity. |
| [`gap_small`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L85) | Under comparison high valuation forces arbitrarily small displacement. |
| [`contactBound_of_positive_gap`](../lean/mathlib/Unification/OmegaNetworks/PriceGap.lean#L104) | Spectral comparison and a lower bound for positive-gap problems imply the contact bound. |

</details>

<details>
<summary>PriceStar (14)</summary>

| Theorem | Statement |
| --- | --- |
| [`scaled`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L60) | A monomial times a nonzero constant has the monomial's valuation. |
| [`positive`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L63) | Each inner perturbation has positive valuation. |
| [`integral`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L67) | Each inner node is integral. |
| [`outer`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L71) | The difference of an outer node and an integral point has the outer valuation. |
| [`distance`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L78) | The arms determine the valuation of every difference of distinct nodes. |
| [`injective`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L105) | The interpolation nodes are distinct. |
| [`node_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L111) | Each arm supplies a valuation bound for differences from integral points. |
| [`lagrange_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L118) | Summed separation bounds control the valuation of each interpolation coefficient. |
| [`credit_none`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L158) | An outer node receives credit equal to the inner node count times the outer radius. |
| [`credit_some`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L164) | An inner node receives credit equal to one minus its arm count, times its radius. |
| [`sufficient`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L179) | The node count exceeds the degree bound of the tensor power. |
| [`linear_size`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L184) | The number of nodes grows at most linearly in the power. |
| [`credit_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L200) | The chosen node counts cover each arm's required valuation gain. |
| [`Family.assisted_star`](../lean/mathlib/Unification/OmegaNetworks/PriceStar.lean#L239) | Arm bounds with nonnegative total weighted slack control the assisted price on the disk. |

</details>

<details>
<summary>PriceSubmean (14)</summary>

| Theorem | Statement |
| --- | --- |
| [`value_one_le`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L31) | The price of every nonzero ordinary tensor is at least one. |
| [`denominator_pos`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L46) | The sum of inverse positive radii is positive. |
| [`weight_pos`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L49) | Each normalized inverse-radius weight is positive. |
| [`weight_sum`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L52) | The inverse-radius weights sum to one. |
| [`generic_bounds`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L69) | A generic constant detects all uniform bounds for countably many families of tests. |
| [`affine_family`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L114) | Translated test products along affine maps are polynomial. |
| [`cap_pos`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L122) | Each pinned price cap is positive. |
| [`word_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L135) | A test word at any integral translation costs at most the exponential of its total charge. |
| [`generic_affine`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L156) | Generic affine evaluations bound translated word prices throughout the disk. |
| [`profile_bound`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L170) | Under comparison weighted word bounds imply a logarithmic price inequality. |
| [`star`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L195) | Under comparison affine logarithmic prices satisfy the weighted mean inequality on a valuation star. |
| [`value_wire`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L254) | Under comparison the normalized logarithmic price of a binary wire equals the gap. |
| [`value_shift`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L258) | Under comparison common translation preserves normalized logarithmic prices. |
| [`value_star`](../lean/mathlib/Unification/OmegaNetworks/PriceSubmean.lean#L262) | Under comparison the star inequality holds simultaneously for all tensors on the marked sites. |

</details>

<details>
<summary>PriceAtlas (3)</summary>

| Theorem | Statement |
| --- | --- |
| [`ordinary_or_zero`](../lean/mathlib/Unification/OmegaNetworks/PriceAtlas.lean#L18) | Placement of a logarithmic character gives either zero or a rescaled ordinary price. |
| [`ordinary`](../lean/mathlib/Unification/OmegaNetworks/PriceAtlas.lean#L142) | Under comparison positive displacement supplies an ordinary price on every placement of at least two marks. |
| [`contactBound_of_motion`](../lean/mathlib/Unification/OmegaNetworks/PriceAtlas.lean#L180) | Spectral comparison and a lower bound for nonconstant invariant disk motions imply the contact bound. |

</details>
