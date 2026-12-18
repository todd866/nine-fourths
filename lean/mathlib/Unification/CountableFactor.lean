import Unification.MeanDimension
import Unification.ChannelBlocks
import Unification.FactorWindow
import Unification.OrderRefinement

/-!
# A dimension comparison for maps with countable fibres

For every source resolution, one target resolution works for every
time horizon. The proof only needs a cover of each fibre by finitely
many disjoint ambient open sets of small diameter. A compact countable
fibre has this property. No surjectivity assumption is required.
-/

namespace Unification.ChannelBound

open Set MeanDimension

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  {T : X → X} {S : Y → Y} {f : X → Y}

/-- A convenient sufficient condition for the order comparison. -/
def SplitFibres (f : X → Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ y : Y, SplitAt δ {x | f x = y}

omit [CompactSpace Y] in
theorem countable_split (hf : Continuous f) (hc : ∀ y, {x | f x = y}.Countable) :
    SplitFibres f := by
  intro δ hd y
  exact fibre_split ((isClosed_eq hf continuous_const).isCompact) (hc y) hd

theorem factor_order [Nonempty Y] (hT : Continuous T) (hS : Continuous S)
    (hf : Continuous f) (he : Function.Semiconj f T S) (hs : SplitFibres f)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, dynOrd T n δ ≤ dynOrd S n η := by
  classical
  have h := hs δ hd
  unfold SplitAt at h
  choose U hu hfib hj using h
  let O (y : Y) := ⋃ V ∈ U y, V
  have ho (y : Y) : IsOpen (O y) :=
    isOpen_iUnion fun V => isOpen_iUnion fun hv => (hu y V hv).1
  obtain ⟨η,hη,hw⟩ := factor_window hf O ho (by
    intro y x hx
    obtain ⟨V,hV,hxV⟩ := hfib y x hx
    exact mem_iUnion₂.mpr ⟨V,hV,hxV⟩)
  refine ⟨η,hη,fun n => ?_⟩
  obtain ⟨V,hcov,hadm,heq⟩ := exists_dynOrd_eq hS n hη
  let B (v : ↥V) := f ⁻¹' v.val
  have hbo (v) : IsOpen (B v) := (hcov.1 _ v.property).preimage hf
  have hbc (x : X) : ∃ v, x ∈ B v := by
    obtain ⟨W,hW,hx⟩ := hcov.exists_mem (f x)
    exact ⟨⟨W,hW⟩,hx⟩
  have hbm (x : X) : Set.ncard {v | x ∈ B v} ≤ coverOrd V + 1 := by
    let A := {v | x ∈ B v}
    have hinj : InjOn (fun v : ↥V => v.val) A := Subtype.val_injective.injOn
    have hsub : (fun v : ↥V => v.val) '' A ⊆ {W : Set Y | W ∈ V ∧ f x ∈ W} := by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    exact hinj.ncard_image.symm.le.trans
      ((Set.ncard_le_ncard hsub ((V.finite_toSet).subset fun _ hw => hw.1)).trans
        (pointMult_le_coverOrd_add_one V (f x)))
  obtain ⟨W,hW,hcover,hm⟩ := refine_order (n := n) T hT δ B hbo hbc hbm (by
    intro v j
    obtain ⟨z,hz⟩ := hw _ (hadm _ v.property j.val j.isLt)
    refine ⟨U z,hu z,?_,hj z⟩
    intro x hx
    have hmem : f (T^[j.val] x) ∈ S^[j.val] '' v.val :=
      ⟨f x,hx,(he.iterate_right j.val x).symm⟩
    obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp (hz _ hmem)
    exact ⟨V,hV,hxV⟩)
  have hopen : IsFiniteOpenCover W := by
    refine ⟨fun w hw => (hW w hw).1, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨w,hw,hx⟩ := hcover x
    exact mem_iUnion₂.mpr ⟨w,hw,hx⟩
  have had : IsDynAdmissible T n δ W := fun w hw => (hW w hw).2
  rw [← heq]
  exact (dynOrd_le_coverOrd hopen had).trans ((coverOrd_le_iff W _).mpr hm)

theorem split_factor_bound (hT : Continuous T) (hS : Continuous S)
    (hf : Continuous f) (he : Function.Semiconj f T S) (hs : SplitFibres f) :
    mdim T ≤ mdim S := by
  rcases isEmpty_or_nonempty Y with hy | hy
  · have : IsEmpty X := ⟨fun x => hy.false (f x)⟩
    rw [mdim_eq_zero_of_finite]
    exact bot_le
  refine iSup₂_le fun δ hd => ?_
  obtain ⟨η,hη,hh⟩ := factor_order hT hS hf he hs hd
  refine le_trans ?_ (mdimAt_le_mdim S hη)
  refine iInf₂_mono fun n _ => ?_
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hh n)) _

theorem countable_factor_bound (hT : Continuous T) (hS : Continuous S)
    (hf : Continuous f) (he : Function.Semiconj f T S)
    (hc : ∀ y, {x | f x = y}.Countable) : mdim T ≤ mdim S :=
  split_factor_bound hT hS hf he (countable_split hf hc)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.countable_split
#print axioms Unification.ChannelBound.factor_order
#print axioms Unification.ChannelBound.split_factor_bound
#print axioms Unification.ChannelBound.countable_factor_bound
