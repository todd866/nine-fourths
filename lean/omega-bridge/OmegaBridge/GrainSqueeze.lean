import Mathlib.Basic.Real.Basic

namespace OmegaBridge

/-- The order comparison used in the RH bridge. -/
structure GrainSqueeze (quantity floor cap : ℝ) : Prop where
  floor_le : floor ≤ quantity
  le_cap : quantity ≤ cap

theorem GrainSqueeze.floor_le_cap {quantity floor cap : ℝ}
    (s : GrainSqueeze quantity floor cap) : floor ≤ cap :=
  s.floor_le.trans s.le_cap

theorem GrainSqueeze.contradiction {quantity floor cap : ℝ}
    (s : GrainSqueeze quantity floor cap) (h : cap < floor) : False :=
  (not_lt_of_ge s.floor_le_cap) h

end OmegaBridge
