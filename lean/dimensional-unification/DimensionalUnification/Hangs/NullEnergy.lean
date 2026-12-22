import DimensionalUnification.Core.Chain

/-!
# Hangs off the chain: the arrow of the horizon

Follows from `Chain.Registers`, with no new input. A record never has negative entropy, so where area counts records the area
never shrinks, light is never defocused, and the energy that crosses is never negative. None of this needs Einstein's
equation.

**A limit on the input.** Quantum fields have states whose energy flux is negative at a point. For those states
`Registers` fails, so its two inputs describe crossings that write a record, not every state of a field.
-/

namespace DimensionalUnification.Chain

open DimensionalUnification.S0 DimensionalUnification.S6
open Matrix

/-- What a crossing registers is never negative. -/
theorem Crossing.registered_nonneg {bath : S3.ThermalBath} (X : Crossing bath) : 0 ≤ X.registered := by
  unfold Crossing.registered shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun i _ => ?_
  have h0 := (bornDist X.ψ X.unit).nonneg i
  have h1 : (bornDist X.ψ X.unit).prob i ≤ 1 := by
    rw [← (bornDist X.ψ X.unit).sum_eq_one]
    exact Finset.single_le_sum (fun j _ => (bornDist X.ψ X.unit).nonneg j) (Finset.mem_univ i)
  exact mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)

namespace Registers

variable {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d} (R : Registers F)
include R

/-- **Area never shrinks** where it counts records. -/
theorem area_nonneg (x : M) (k : Fin d → ℝ) (hk : IsNull k) : 0 ≤ (F.horizon x).deltaA k :=
  nonneg_of_mul_nonneg_right ((R.area_counts x k hk).symm ▸ (R.crossing x k hk).registered_nonneg) F.η_pos

/-- **Light is focused**: the curvature along every null direction is nonnegative. -/
theorem focusing (x : M) (k : Fin d → ℝ) (hk : IsNull k) : 0 ≤ k ⬝ᵥ (F.R x *ᵥ k) := by
  have h := R.area_nonneg x k hk
  rw [(F.horizon x).raychaudhuri_area k hk, F.horizon_R] at h
  exact nonneg_of_mul_nonneg_right h (F.horizon x).c_pos

/-- **The energy that crosses is nonnegative** along every null direction. -/
theorem null_energy (x : M) (k : Fin d → ℝ) (hk : IsNull k) : 0 ≤ k ⬝ᵥ (F.T x *ᵥ k) := by
  have hw := (R.crossing x k hk).waste_nonneg
  have hr := (R.crossing x k hk).registered_nonneg
  have hT := (horizonBath (F.horizon x)).hkT
  have h : 0 ≤ (F.horizon x).deltaQ k := by
    rw [R.heat_eq x k hk]
    have := mul_nonneg hT.le hr
    unfold Crossing.waste at hw
    linarith
  rw [(F.horizon x).heat_flux k hk, F.horizon_T] at h
  exact nonneg_of_mul_nonneg_right h (mul_pos (F.horizon x).κ_pos (F.horizon x).c_pos)

end Registers

end DimensionalUnification.Chain

#print axioms DimensionalUnification.Chain.Registers.area_nonneg
#print axioms DimensionalUnification.Chain.Registers.focusing
#print axioms DimensionalUnification.Chain.Registers.null_energy
