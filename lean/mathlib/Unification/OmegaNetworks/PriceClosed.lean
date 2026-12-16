-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceBounded

/-! # A strict separated exponent saving gives list compression over every prime field -/

namespace Unification.OmegaNetworks

open OmegaLowerInternal OmegaUpper

namespace Compression

/-- A strict saving supplies both the shared price and the wide verifier. -/
theorem Rounds.boundedRounds_of_saving {F : Type} [Field F] [Finite F]
    (saving : Circuit.omega F < 9 / 4) : Rounds.BoundedRounds F :=
  Rounds.boundedRounds_of_shared_price (Prices.sharedPrice_of_saving saving)
    (Radix.wide_of_protocol (Routing.menus_of_saving saving).protocol)

end Compression

open Compression

/-- A strict separated saving gives list compression over every prime field. -/
theorem compress_closed : ∀ p : ℕ, p.Prime → separatedOmega (ZMod p) < 9 / 4 → Lists.Compress (P p) :=
  prime_compress_of_price_bounds Prices.contactBound
    (fun _ _ _ => Routing.menus_of_shared_price)
    (fun _ _ _ => Rounds.boundedRounds_of_shared_price)

end Unification.OmegaNetworks
