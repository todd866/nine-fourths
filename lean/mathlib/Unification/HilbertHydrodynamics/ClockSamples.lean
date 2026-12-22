import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extracting ordinary sample times

Every time selected below rules out at least one independent direction
in the current common kernel. The result concerns exact determination.
It gives no lower bound on separation in the presence of noise.
-/

namespace HilbertSpine.ShearSector

/-- A separating family of scalar readings contains a separating sample
whose size is at most the dimension of the state space. -/
theorem finite_probes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : ℝ → E →L[ℝ] ℝ) (J : Set ℝ)
    (h : ∀ u : E, (∀ t ∈ J, A t u = 0) → u = 0) :
    ∃ S : Finset ℝ, S.card ≤ Module.finrank ℝ E ∧ (∀ t ∈ S, t ∈ J) ∧
      ∀ u : E, (∀ t ∈ S, A t u = 0) → u = 0 := by
  classical
  suffices aux : ∀ W : Submodule ℝ E, ∃ S : Finset ℝ,
      S.card ≤ Module.finrank ℝ W ∧ (∀ t ∈ S, t ∈ J) ∧
      ∀ u ∈ W, (∀ t ∈ S, A t u = 0) → u = 0 by
    obtain ⟨S, hcard, hj, hz⟩ := aux ⊤
    exact ⟨S, by simpa using hcard, hj, fun u => hz u (Submodule.mem_top)⟩
  intro W
  induction W using (measure (fun U : Submodule ℝ E => Module.finrank ℝ U)).wf.induction with
  | h W ih =>
    by_cases hW : ∃ u ∈ W, u ≠ 0
    · obtain ⟨u, hu, hne⟩ := hW
      have witness : ∃ t ∈ J, A t u ≠ 0 := by
        by_contra hn
        exact hne (h u fun t ht => by_contra fun he => hn ⟨t, ht, he⟩)
      obtain ⟨t, ht, htu⟩ := witness
      let V := W ⊓ LinearMap.ker (A t).toLinearMap
      have hlt : V < W := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro hle
        have hv : u ∈ V := hle hu
        exact htu (LinearMap.mem_ker.mp hv.2)
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨S, hcard, hj, hz⟩ := ih V hdim
      refine ⟨insert t S, (Finset.card_insert_le _ _).trans
        ((Nat.succ_le_succ hcard).trans hdim), ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact ht
        · exact hj r hr
      · intro v hv hvz
        exact hz v ⟨hv, LinearMap.mem_ker.mpr (hvz t (Finset.mem_insert_self _ _))⟩
          (fun r hr => hvz r (Finset.mem_insert_of_mem hr))
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro u hu _
      by_contra hne
      exact hW ⟨u, hu, hne⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.finite_probes
