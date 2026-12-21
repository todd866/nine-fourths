import Mathlib.Topology.MetricSpace.Bounded

/-!
# One resolution for a family of open fibre neighbourhoods

The complement of the image of each closed exceptional set is open.
These open sets cover the target, even at points with empty fibre.
-/

namespace Unification.ChannelBound

/-- Every sufficiently small target set has its entire preimage inside
one of the prescribed neighbourhoods of exact fibres. -/
theorem factor_window {X Y : Type} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {f : X → Y}
    (hf : Continuous f) (O : Y → Set X) (ho : ∀ y, IsOpen (O y))
    (h : ∀ y x, f x = y → x ∈ O y) :
    ∃ η : ℝ, 0 < η ∧ ∀ S : Set Y, Metric.diam S < η →
      ∃ z : Y, ∀ x, f x ∈ S → x ∈ O z := by
  let U : Y → Set Y := fun y => (f '' (O y)ᶜ)ᶜ
  have hu : ∀ y, IsOpen (U y) :=
    fun y => ((ho y).isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  have hc : ⋃ y, U y = Set.univ := by
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨y, ?_⟩
    rintro ⟨x, hx, he⟩
    exact hx (h y x he)
  obtain ⟨η, hη, hcover⟩ := CompactSpace.lebesgue_number_lemma U hu hc
  refine ⟨η, hη, ?_⟩
  intro S hs
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary Y, fun _ hx => False.elim hx⟩
  obtain ⟨z, hz⟩ := hcover S hne hs.le
  refine ⟨z, fun x hx => ?_⟩
  by_contra hnot
  exact hz hx ⟨x, hnot, rfl⟩

end Unification.ChannelBound

#print axioms Unification.ChannelBound.factor_window
