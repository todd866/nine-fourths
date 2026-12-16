-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceTripod
import Unification.OmegaNetworks.PriceUniform

/-! # A nonconstant invariant disk motion forces the square lower bound -/

namespace Unification.OmegaNetworks.Compression.Prices
open Motion K0

/-- The limiting tripod of moving leaves attains the square contact price. -/
theorem Motion.K0.Leaves.contact {F E X : Type} [Field F] [Infinite F]
    [Field E] [Infinite E] [PseudoMetricSpace X] (M : Leaves F E X) :
    9 / 4 ≤ Circuit.omega F := by
  obtain ⟨A, h, hz⟩ := M.tripod
  exact h.star.square_lower h.uniform hz

/-- Positive displacement in a bounded invariant motion that is small at high
valuation forces a square exponent of at least nine fourths. -/
theorem motion_bound (F E : Type) [Field F] [Infinite F]
    [Field E] [Uncountable E] [PseudoMetricSpace (G E)] (A : Atlas F (G E))
    (inv : A.Invariant) (move : MovingAt E A 1) (bound : ∀ x y : G E, dist x y ≤ 1)
    (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℚ, 0 < N ∧ ∀ g : G E,
      ↑N ≤ val E (idx g) → dist g 1 ≤ ε)
    (pos : ∃ g : G E, 0 < dist g 1) : 9 / 4 ≤ Circuit.omega F := by
  obtain ⟨Y, _, ⟨M⟩⟩ := leaves_of_motion A inv move bound small pos
  exact M.contact

/-- Failure of finite price tests forces the square lower bound. -/
theorem contactBound : ContactBound :=
  contactBound_of_motion (fun K _ _ _ _ => Routing.spectralComparison K)
    (fun F E _ _ _ _ _ _ _ => motion_bound F E)

/-- A strict saving over a finite field supplies a shared price over its algebraic closure. -/
theorem sharedPrice_of_saving {F : Type} [Field F] [Finite F]
    (saving : Circuit.omega F < 9 / 4) : SharedPrice (AlgebraicClosure F) :=
  contactBound.sharedPrice saving

end Unification.OmegaNetworks.Compression.Prices
