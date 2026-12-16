import Unification.OmegaNetworks.Assembly
import Unification.OmegaNetworks.CompressProfiles
import Unification.OmegaNetworks.CompressRounds
import Unification.OmegaNetworks.CompressSaving
import Unification.OmegaNetworks.CompressScale

/-!
# Conditional list compression from local routing and bounded rounds

Finite menus of local operators give the routing protocol. Its wide tagged
verifier is available to the round construction. Deriving the menus and
bounded rounds from a strict circuit saving remains a hypothesis.
-/

namespace Unification.OmegaNetworks.Compression

open OmegaLowerInternal OmegaUpper

variable {F : Type} [Field F]

/-- A local transport protocol suffices for the radix recursion. -/
theorem Transport.LocalProtocol.protocol (routes : Transport.LocalProtocol F) :
    Radix.Protocol F :=
  Install.protocol_of_open (Install.open_of_groups (Transport.groups_of_local routes))

/-- Controllers using finite menus supply the required routing protocol. -/
theorem Routing.Menus.protocol (menus : Routing.Menus F) : Radix.Protocol F :=
  menus.localProtocol.protocol

/-- The round construction may use the wide verifier obtained from routing. -/
theorem compress_of_menus_and_rounds (menus : Routing.Menus F)
    (rounds : Radix.WideTag F → Rounds.BoundedRounds F) : Lists.Compress (Realizes F) := by
  have route := menus.protocol
  exact compress_of_protocol_and_stage route (rounds (Radix.wide_of_protocol route)).uniformStage

/-- Conditional prime-field compression. Both constructions are required
only at primes where the circuit exponent is strictly below nine fourths. -/
theorem prime_compress_of_constructions
    (menus : ∀ p : ℕ, ∀ [Fact p.Prime], Circuit.omega (ZMod p) < 9 / 4 → Routing.Menus (ZMod p))
    (rounds : ∀ p : ℕ, ∀ [Fact p.Prime], Circuit.omega (ZMod p) < 9 / 4 →
      Radix.WideTag (ZMod p) → Rounds.BoundedRounds (ZMod p)) :
    ∀ p : ℕ, p.Prime → separatedOmega (ZMod p) < 9 / 4 → Lists.Compress (P p) := by
  intro p hp saving
  let : Fact p.Prime := ⟨hp⟩
  rw [P_prime]
  rw [← Circuit.omega_eq_separatedOmega] at saving
  exact compress_of_menus_and_rounds (menus p saving) (rounds p saving)

/-- A contact bound and two constructions from a shared price suffice for
prime-field compression. The round construction can use the wide verifier
over the ground field. -/
theorem prime_compress_of_price_bounds (contact : Prices.ContactBound)
    (menus : ∀ (K : Type) [Field K] [Finite K],
      Prices.SharedPrice (AlgebraicClosure K) → Routing.Menus K)
    (rounds : ∀ (K : Type) [Field K] [Finite K],
      Prices.SharedPrice (AlgebraicClosure K) → Radix.WideTag K → Rounds.BoundedRounds K) :
    ∀ p : ℕ, p.Prime → separatedOmega (ZMod p) < 9 / 4 → Lists.Compress (P p) := by
  apply prime_compress_of_constructions
  · intro p _ saving
    exact menus (ZMod p) (contact.sharedPrice saving)
  · intro p _ saving
    exact rounds (ZMod p) (contact.sharedPrice saving)

end Unification.OmegaNetworks.Compression
