import Unification.Spine
import Unification.RegistrationCoreSchwarzschild

/-!
# The spine with an emergent-time clause

`Unification.Spine.emergent_spacetime` states seven clauses over `SpinePremises`. This module adds
an eighth, `RegistrationCore.Schwarzschild.EmergentTimeClause`, without changing
`SpinePremises`: time is a `RegistrationCore.TickCount` kept by each system, moving and
accelerated clocks fall into classes of `sharedClock_equivalence`, a lightlike worldline's count
ends so no clock is shared by a family containing it, and the horizon's record cut-off follows
from Schwarzschild null rays.

**THEOREM.** `emergent_spacetime_with_time`: the seven clauses of `emergent_spacetime` and the
eighth. The eighth uses no field of `SpinePremises`; its one named hypothesis,
`OutsideSignalsGlobal`, appears inside its horizon item as an antecedent.
-/

namespace Unification.Spine

open Unification.RegistrationCore.Schwarzschild

/-- **THEOREM** (the spine, eight clauses). -/
theorem emergent_spacetime_with_time (P : SpinePremises) :
    (BulkClause P ∧ FixedSectorClause ∧ MobileSectorClause ∧ RecordsClause ∧
      EmergentSpacetimeClause P ∧ ObservationMatchClause P ∧ PerPulseLawsClause) ∧
    EmergentTimeClause :=
  ⟨emergent_spacetime P, emergentTimeClause_holds⟩

#print axioms emergent_spacetime_with_time

end Unification.Spine
