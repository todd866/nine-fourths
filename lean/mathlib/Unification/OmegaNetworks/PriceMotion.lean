-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceBranches

/-! # From a nonconstant invariant disk motion to a family of leaves -/

namespace Unification.OmegaNetworks.Compression.Prices
open Motion K0 Filter

/-- In a bounded invariant atlas with a moving identity, small displacements
at high valuation and a positive displacement produce a leaf realization. -/
theorem leaves_of_motion {F E : Type} [Field F] [Field E] [Uncountable E]
    [PseudoMetricSpace (G E)] (A : Atlas F (G E))
    (inv : A.Invariant) (move : MovingAt E A 1) (bound : ∀ x y : G E, dist x y ≤ 1)
    (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℚ, 0 < N ∧ ∀ g : G E,
      ↑N ≤ val E (idx g) → dist g 1 ≤ ε)
    (pos : ∃ g : G E, 0 < dist g 1) :
    ∃ (Y : Type) (_ : PseudoMetricSpace Y), Nonempty (Leaves F E Y) := by
  obtain ⟨Y, _, _, _, _, C, B, o, hd, hp, hm⟩ := A.action_hull bound inv
  have he (p q : G E) : dist (p • o) (q • o) = dist p q := by
    have h := congrFun (hp _ ![p, q]) (Spectral.Tensor.wire F 0 1 2)
    rw [B.wire, A.wire] at h
    exact h
  have mov : MovingAt E B o := by
    intro S _ _ _ a b v hv n c r hc hv' hr ha hb ho
    filter_upwards [move S a b v hv c r hc hv' hr ha hb ho] with u hu T
    simp only [hp]
    simpa only [smul_eq_mul, mul_one] using hu T
  have hs (ε : ℝ) (hε : 0 < ε) : ∃ b, 0 < b ∧ profile E o b < ε := by
    obtain ⟨N, hN, h⟩ := small _ (half_pos hε)
    refine ⟨N, Rat.cast_pos.mpr hN, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply displacement_le
    intro g hg
    rw [dist_comm]
    simpa using (he g 1).le.trans (h g ((mem_level _ _).mp hg))
  by_contra fail
  have hf := (Moving.of_dense mov C hd).constant C hm o hs
    (fun Z _ M => fail ⟨Z, inferInstance, ⟨M⟩⟩)
  obtain ⟨g, hg⟩ := pos
  rw [← he, hf, hf, dist_self] at hg
  exact lt_irrefl _ hg

end Unification.OmegaNetworks.Compression.Prices
