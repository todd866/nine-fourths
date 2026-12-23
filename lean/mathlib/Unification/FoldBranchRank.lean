import Unification.FoldBranchCost
import Unification.OmegaUpper

/-!
# Reset heat for a controller with one independent branch per product

The same index set labels the products in an exact real matrix algorithm
and the sites whose choices the controller must support independently.
The assumption connecting these tasks is specific to this architecture.
-/

namespace FoldBranchRank
open Unification Unification.SteadyRegistrar FoldBranchCost

/-- This specialisation takes a multiplication scheme and the real rank exponent `hω`. The value
`9/4` is an input here. It is proved in the workshop repository at `OmegaNetworks/Closed.lean`
(`separatedOmega_real`). -/
theorem product_cycle (hω : OmegaUpper.separatedOmega ℝ = (9 : ℝ) / 4) {m n : ℕ} (hn : 1 ≤ n)
    (scheme : Whole.Separated ℝ (Whole.matMul n ℝ) (Fin m))
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell] (R : SteadyRegistrar Cell)
    {κ : ℝ} {encode : (Fin m → ℝ) → (Fin (writes R.ops) → Bool)}
    {act : (Fin (writes R.ops) → Bool) → Fin m → Bool}
    (track : Tracks κ encode act) (cycle : R.final = R.start) :
    (n : ℝ) ^ ((9:ℝ)/4) * (R.bath.kT * Real.log 2) ≤ R.heat := by
  have count : Whole.separatedRank ℝ n ≤ m := by
    unfold Whole.separatedRank
    exact Nat.sInf_le ⟨Fin m, inferInstance, Fintype.card_fin m, scheme⟩
  have rank : (n : ℝ)^((9:ℝ)/4) ≤ (Whole.separatedRank ℝ n : ℝ) := by
    rw [← hω]; exact OmegaUpper.rpow_separatedOmega_le_separatedRank ℝ hn
  have h : (n : ℝ)^((9:ℝ)/4) ≤ (m:ℝ) := rank.trans (Nat.cast_le.mpr count)
  exact (mul_le_mul_of_nonneg_right h
    (mul_pos R.bath.kT_pos (Real.log_pos one_lt_two)).le).trans (cycle_heat R track cycle)

end FoldBranchRank
