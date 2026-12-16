-- SPDX-License-Identifier: Apache-2.0
import Unification.OmegaNetworks.HardClosed
import Unification.OmegaNetworks.PriceClosed
import Unification.SpineWitness

/-! # The rank exponent equals nine fourths, and the spine premises are satisfiable

The three network estimates hold at every prime: the seed (`prime_seed`), joint list hardness
(`hard_closed`) and, under a strict exponent saving, list compression (`compress_closed`). Since the
three are incompatible, no prime field has a strict saving beyond every smaller exponent, which is the
prime-field lower bound. With the upper bound already in the library this gives

* `primeFieldLower` : the prime-field lower bound, with no hypothesis;
* `separatedOmega_real` : the separated rank exponent over the reals equals `9 / 4`;
* `omegaNineFourths` : the rank premise of the entry theorem, constructed;
* `nonempty_spinePremises` : the premises of the entry theorem are jointly satisfiable;
* `emergent_spacetime_closed` : the seven-clause conclusion at the constructed premises, with no input.

What this does and does not say. The premises are consistent and the conclusion holds in the constructed
model. That model is the flat, empty one of `SpineWitness`; nothing here asserts that it is the physical
world, and the premises about measured quantities are satisfied there by construction. -/

namespace Unification.OmegaNetworks

open OmegaLowerInternal OmegaUpper

/-- The prime-field lower bound: below `9 / 4`, every exponent is exceeded at arbitrarily large primes. -/
theorem primeFieldLower : PrimeFieldLower := by
  apply primeFieldLower_of_list_estimates P
  intro N
  obtain ⟨p, hn, hp⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, hp, hn, prime_seed p hp, hard_closed p hp, compress_closed p hp⟩

/-- The separated rank exponent over the reals equals `9 / 4`. -/
theorem separatedOmega_real : separatedOmega ℝ = (9 : ℝ) / 4 :=
  separatedOmega_eq_nine_fourths primeFieldLower

/-- The rank premise of the entry theorem, constructed with constant one. -/
noncomputable def omegaNineFourths : RootNineFourths.ExternalOmegaNineFourths :=
  externalOmegaNineFourths primeFieldLower

/-- The premises of the entry theorem are jointly satisfiable. -/
theorem nonempty_spinePremises : Nonempty Spine.SpinePremises :=
  ⟨SpineWitness.spineWitness omegaNineFourths⟩

/-- The seven-clause conclusion of the entry theorem at the constructed premises, with no input. -/
theorem emergent_spacetime_closed :
    Spine.BulkClause (SpineWitness.spineWitness omegaNineFourths) ∧
    Spine.FixedSectorClause ∧
    Spine.MobileSectorClause ∧
    Spine.RecordsClause ∧
    Spine.EmergentSpacetimeClause (SpineWitness.spineWitness omegaNineFourths) ∧
    Spine.ObservationMatchClause (SpineWitness.spineWitness omegaNineFourths) ∧
    Spine.PerPulseLawsClause :=
  SpineWitness.emergent_spacetime_witness omegaNineFourths

end Unification.OmegaNetworks
