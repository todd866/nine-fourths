import Unification.ChannelBlocks
import Unification.ColourRefinement
import Unification.RateBound

/-!
# Countable ambiguity bounds the dimension rate by the channel count

On a compact metric space with continuous dynamics, each integer tick
gives d continuous real readings that shift equivariantly.
If every complete record identifies at most countably many initial states,
the cover definition gives mean dimension at most d. In particular, below
that rate there is a record with uncountably many compatible states.

The proof uses disjoint open neighbourhoods of each countable fibre and
overlapping time windows. It requires neither a lower bound on dimension
of cubes nor a generic choice of sensor. No claim is made here about
which rates permit constructing a sensor with finite fibres.
-/

namespace Unification.ChannelBound

open Set MeanDimension
open scoped ENNReal

variable {X : Type} [MetricSpace X] [CompactSpace X]
  {T : X → X} {d : ℕ} {R : ℤ → X → Fin d → ℝ}

/-- The buffer length depends on the spatial resolution. It is independent
of the length of history to be covered. -/
theorem order_bound (hT : Continuous T) (hR : ∀ j, Continuous (R j))
    (he : ∀ j x, R j (T x) = R (j+1) x)
    (hc : ∀ x, {y | ∀ j, R j x = R j y}.Countable) {δ : ℝ} (hd : 0 < δ) :
    ∃ L : ℕ, ∀ n : ℕ, dynOrd T n δ ≤ (n+2*L)*d := by
  obtain ⟨L,hL⟩ := uniform_split hR hc hd
  refine ⟨L,fun n => ?_⟩
  obtain ⟨A,B,c,ho,hcov,hs,hb⟩ := coloured_blocks hR he L n
  have split (a : A) (r : Fin n) : SplitAt δ (T^[r.val] '' B a) := by
    apply hL
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hb a r x hx y hy
  obtain ⟨V,hV,hcover,hm⟩ := refine_cover (n := n) T hT δ B c ho hcov hs (by
    intro a r
    obtain ⟨U,hu,hf,hj⟩ := split a r
    exact ⟨U,hu,fun x hx => hf _ ⟨x,hx,rfl⟩,hj⟩)
  have hopen : IsFiniteOpenCover V := by
    refine ⟨fun W hw => (hV W hw).1, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨W,hw,hx⟩ := hcover x
    exact mem_iUnion₂.mpr ⟨W,hw,hx⟩
  have hadm : IsDynAdmissible T n δ V := fun W hw => (hV W hw).2
  exact (dynOrd_le_coverOrd hopen hadm).trans ((coverOrd_le_iff V _).mpr hm)

theorem countable_record_bound (hT : Continuous T) (hR : ∀ j, Continuous (R j))
    (he : ∀ j x, R j (T x) = R (j+1) x)
    (hc : ∀ x, {y | ∀ j, R j x = R j y}.Countable) :
    mdim T ≤ (d : ℝ≥0∞) := by
  apply rate_le
  intro δ hd
  obtain ⟨L,hL⟩ := order_bound hT hR he hc hd
  exact ⟨2*L*d,fun n => by simpa only [Nat.add_mul] using hL n⟩

theorem uncountable_below_rate (hT : Continuous T) (hR : ∀ j, Continuous (R j))
    (he : ∀ j x, R j (T x) = R (j+1) x) (h : (d : ℝ≥0∞) < mdim T) :
    ∃ x, ¬ {y | ∀ j, R j x = R j y}.Countable := by
  by_contra! hc
  exact h.not_ge (countable_record_bound hT hR he hc)

end Unification.ChannelBound

#print axioms Unification.ChannelBound.order_bound
#print axioms Unification.ChannelBound.countable_record_bound
#print axioms Unification.ChannelBound.uncountable_below_rate
