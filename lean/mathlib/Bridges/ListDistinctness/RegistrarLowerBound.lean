import Unification.RegistrarCycle
import CircuitLowerBound

/-!
# Circuit size of exact registrar cycle validation

The circuit receives only the address bits. Its one output says whether the registrar
can write those addresses in input order and erase them in reverse, starting and ending
empty. Operation tags and the reset order are fixed by this interface.

The shared operational module also belongs to the main spine. This companion imports
Weis's circuit theorem in the toolchain used by the OpenAI list-distinctness proof.
-/

namespace Unification.SteadyRegistrar

open Filter Cslib.Circuits
open Cslib.Circuits.Boolean (elementDistinctness)

/-- The two decisions take the same input bits in the same order. -/
theorem cycleAccepts_eq_elementDistinctness (m k : ℕ) :
    cycleAccepts m k = elementDistinctness m k := by
  funext x
  rw [cycleAccepts_eq_decide_injective]
  rfl

/-- For a batch of `2^w` addresses of width `2w`, even a circuit tailored to the batch
size needs a growing number of gates per input bit. This is the quantitative bound. -/
theorem cycle_check_gate_lower_bound :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop,
      ∀ {S : Signature} (I : Interpretation S Bool)
        (C : Circuit S (2 ^ w * (2 * w)) 1),
        C.FanInAtMost 2 → C.Computes I (single (cycleAccepts (2 ^ w) (2 * w))) →
          ((2 ^ w * (2 * w) : ℕ) : ℝ) * (w : ℝ) ^ σ <
            18 * C.size + 6 * ((2 ^ w * (2 * w) : ℕ) : ℝ) + 12 := by
  simpa only [cycleAccepts_eq_elementDistinctness] using CircuitLowerBound.cslib_lower_bound

/-- The minimum over circuits on the complete binary basis eventually exceeds every
constant multiple of the address input length. -/
theorem cycle_check_superlinear (c : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      c * (2 ^ w * (2 * w)) <
        complexity (fullInterpretation : Interpretation (fullSignature 2 Bool) Bool)
          (single (cycleAccepts (2 ^ w) (2 * w))) := by
  simpa only [cycleAccepts_eq_elementDistinctness] using CircuitLowerBound.full_basis_complexity c

#print axioms cycleAccepts_eq_elementDistinctness
#print axioms cycle_check_gate_lower_bound
#print axioms cycle_check_superlinear

end Unification.SteadyRegistrar
