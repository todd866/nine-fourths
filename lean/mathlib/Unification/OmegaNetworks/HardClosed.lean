import Unification.OmegaNetworks.Assembly
import Unification.OmegaNetworks.HardCompilation
import Unification.OmegaNetworks.HardHandle

/-!
# Joint list hardness over prime fields

Over a finite field, failure of tagged permutation hardness supplies an
encoding of the batch transfer. Compiling this encoding gives the descent
that contradicts diagonal resistance. The list reduction allows connections
between copies and covers every batch size up to the bit count of one list.
-/

namespace Unification.OmegaNetworks

open OmegaLowerInternal

/-- Over a finite field, failure of tagged hardness gives a compiler using
the allowed sorting tables and short tables at every sufficiently large width. -/
theorem BatchDescent.compilation (F : Type) [Field F] [Finite F] :
    ¬Tagged.Hard F → BatchDescent.Compilation F :=
  fun bad => BatchDescent.compilation_of_encoded (BatchDescent.encoded bad)

/-- For each prime, some positive power of the width multiplies the linear
size lower bound for joint list distinctness, up to a factor of three. -/
theorem hard_closed : ∀ p : ℕ, p.Prime → Lists.Hard (P p) := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [P_prime]
  exact hard_of_resistance_and_compilation (Processor.resists (ZMod p) 50000 2)
    (BatchDescent.compilation (ZMod p))

end Unification.OmegaNetworks
