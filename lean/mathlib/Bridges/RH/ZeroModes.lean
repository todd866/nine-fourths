import Main
import Unification.PrimeZeroModes

namespace Unification.PrimeZeroModes

/-- Discharge the spine's spectral criterion with the community proof of Mathlib's RH. -/
theorem squareRootModes : SquareRootModes :=
  rh_iff_squareRootModes.mp _root_.riemannHypothesis

end Unification.PrimeZeroModes

/-- info: 'Unification.PrimeZeroModes.squareRootModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Unification.PrimeZeroModes.squareRootModes
