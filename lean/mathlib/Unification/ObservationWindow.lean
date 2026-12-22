import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# What a bound on the fibres of a complete history gives at finite resolution

Each trajectory provides a reading at every integer tick. A task Q may be
the state itself or just a feature of it. On a compact space a uniform
bound on distinct task values per exact history is equivalent to a finite
window guarantee at every fixed positive task resolution. The horizon
and the error tolerance can both depend on that resolution.
-/

namespace Unification.ObservationWindow

open Filter Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]

/-- No M+1 states with a common history give pairwise different answers. -/
def AtMost (M : ℕ) (R : ℤ → X → Y) (Q : X → Z) : Prop :=
  ∀ u : Fin (M+1) → X, (∀ i j, R j (u i) = R j (u 0)) →
    ∃ i k, i ≠ k ∧ Q (u i) = Q (u k)

/-- No M+1 states fitting one measured window give answers separated
pairwise by at least δ. The same window and tolerance work for all data. -/
def Resolved (M : ℕ) (R : ℤ → X → Y) (Q : X → Z) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (u : Fin (M+1) → X) (y : ℤ → Y),
      (∀ i j, j.natAbs ≤ N → dist (R j (u i)) (y j) ≤ ε) →
      ∃ i k, i ≠ k ∧ dist (Q (u i)) (Q (u k)) < δ

omit [TopologicalSpace X] in
theorem atMost_of_resolved {M : ℕ} {R : ℤ → X → Y} {Q : X → Z}
    (h : Resolved M R Q) : AtMost M R Q := by
  intro u hu
  by_contra! hn
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i k, i ≠ k → δ < dist (Q (u i)) (Q (u k)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    by_cases hne : i = k
    · exact Eventually.of_forall fun _ h => (h hne).elim
    filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr (hn i k hne))] with δ hd
    exact fun _ => hd.2
  obtain ⟨δ,hδ,sep⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and he).exists
  obtain ⟨N,ε,hε,hfit⟩ := h δ hδ
  obtain ⟨i,k,hik,near⟩ := hfit u (fun j => R j (u 0)) (by
    intro i j _
    rw [hu i j, dist_self]
    exact hε.le)
  exact (sep i k hik).not_ge near.le

theorem resolved_of_atMost [CompactSpace X] {M : ℕ} {R : ℤ → X → Y} {Q : X → Z}
    (hR : ∀ j, Continuous (R j)) (hQ : Continuous Q) (h : AtMost M R Q) :
    Resolved M R Q := by
  intro δ hδ
  let I := Fin (M+1)
  let C : Set (I → X) := ⋂ i, ⋂ k, ⋂ (_ : i ≠ k),
    {u | δ ≤ dist (Q (u i)) (Q (u k))}
  have hc : IsCompact C := by
    apply IsClosed.isCompact
    refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const
      ((hQ.comp (continuous_apply i)).dist (hQ.comp (continuous_apply k)))
  let U (N : ℕ) : Set (I → X) := {u | ∃ j : ℤ, j.natAbs ≤ N ∧ ∃ i : I,
    2 < ((N : ℝ)+1) * dist (R j (u i)) (R j (u 0))}
  have ho (N : ℕ) : IsOpen (U N) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro u ⟨j,hj,i,hi⟩
    have hopen : IsOpen {v : I → X |
        2 < ((N : ℝ)+1) * dist (R j (v i)) (R j (v 0))} :=
      isOpen_lt continuous_const (continuous_const.mul
        (((hR j).comp (continuous_apply i)).dist ((hR j).comp (continuous_apply 0))))
    exact mem_of_superset (hopen.mem_nhds hi) fun _ hv => ⟨j,hj,i,hv⟩
  have hm : Monotone U := by
    rintro n m hnm u ⟨j,hj,i,hi⟩
    refine ⟨j,hj.trans hnm,i,hi.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (by gcongr) dist_nonneg
  have cover : C ⊆ ⋃ N, U N := by
    intro u hu
    have hd : ∃ i j, R j (u i) ≠ R j (u 0) := by
      by_contra! he
      obtain ⟨i,k,hik,hq⟩ := h u he
      have hs : δ ≤ dist (Q (u i)) (Q (u k)) :=
        mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hu i) k) hik
      rw [hq,dist_self] at hs
      exact hδ.not_ge hs
    obtain ⟨i,j,hij⟩ := hd
    have hp := dist_pos.mpr hij
    obtain ⟨n,hn⟩ := exists_nat_gt (2 / dist (R j (u i)) (R j (u 0)))
    refine mem_iUnion.mpr ⟨max n j.natAbs, j, le_max_right _ _, i, (div_lt_iff₀ hp).mp ?_⟩
    exact hn.trans_le ((Nat.cast_le.mpr (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨N,hN⟩ := hc.elim_directed_cover U ho cover hm.directed_le
  have hp : 0 < (N : ℝ) + 1 := by positivity
  refine ⟨N,1/((N : ℝ)+1),one_div_pos.mpr hp,?_⟩
  intro u y fit
  by_contra! sep
  have hu : u ∈ C := mem_iInter.mpr fun i => mem_iInter.mpr fun k =>
    mem_iInter.mpr fun hik => sep i k hik
  obtain ⟨j,hj,i,hi⟩ := hN hu
  have a := (le_div_iff₀ hp).mp (fit i j hj)
  have b := (le_div_iff₀ hp).mp (fit 0 j hj)
  have ht := mul_le_mul_of_nonneg_left
    (dist_triangle_right (R j (u i)) (R j (u 0)) (y j)) hp.le
  linarith

theorem atMost_iff_resolved [CompactSpace X] (M : ℕ) {R : ℤ → X → Y} {Q : X → Z}
    (hR : ∀ j, Continuous (R j)) (hQ : Continuous Q) :
    AtMost M R Q ↔ Resolved M R Q :=
  ⟨resolved_of_atMost hR hQ, atMost_of_resolved⟩

end Unification.ObservationWindow

#print axioms Unification.ObservationWindow.atMost_of_resolved
#print axioms Unification.ObservationWindow.resolved_of_atMost
#print axioms Unification.ObservationWindow.atMost_iff_resolved
