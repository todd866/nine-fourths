import Unification.RegistrationCore
import Unification.TimeFromReversibleWhole

/-!
# Cuts of one whole as a family of clocks

`TimeFromReversibleWhole.updateCutTime` is the time a finite cut of a reversible whole keeps: the
bits its record update has merged. Here it is a `RegistrationCore.TickCount` (`cutCount`), with
the step index of the whole as the label of the history. Every cut of the same whole has its own
count.

**THEOREMS.**
* `cutCount_unending`: a cut that keeps merging realised memory states has an unending count.
* `cutCount_ends_of_sliceInjective`: a cut whose update is injective in the memory (a passive
  cut, a reversible XOR cut) has a count that ends; it is zero throughout.
* `cuts_no_shared_clock`: on one whole, a merging cut and a reversible cut share no clock. The
  two cuts may have different observation and memory types.
* `cuts_no_global_clock`: in a family of cuts of one whole that contains a merging cut and a
  reversible cut, no count shares a clock with every cut.

**RESTRICTION.** The whole here is the discrete `ForwardWhole` of `TimeFromReversibleWhole`, and
the step index is only a label: the statements are unchanged by any monotone surjective
relabelling (`RegistrationCore.TickCount.unending_reparam_iff`, `ends_reparam_iff`,
`Shares.reparam`).
-/

namespace Unification.RegistrationCore

open TimeFromReversibleWhole

variable {Omega O M O' M' : Type*} [Fintype M] [Fintype M']

/-- The count a finite cut keeps: merged bits up to step `t` of the whole. -/
noncomputable def cutCount (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) :
    TickCount ℕ :=
  ⟨updateCutTime W C m₀, updateCutTime_mono W C m₀⟩

/-- **THEOREM**. A cut that keeps merging realised memory states has an unending count. -/
theorem cutCount_unending (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (hPers : PersistentMemoryMerges W C m₀) : (cutCount W C m₀).Unending :=
  updateCutTime_unbounded W C m₀ hPers

/-- **THEOREM**. A cut whose update is injective in the memory registers nothing: its count is
zero throughout, so it ends. -/
theorem cutCount_ends_of_sliceInjective (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o)) (m₀ : M) :
    (cutCount W C m₀).Ends := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (sliceInjective_updateCutTime_eq_zero W C hSlice m₀ t).le

/-- **THEOREM** (two cuts of one whole). A merging cut and a reversible cut of the same whole
share no clock. -/
theorem cuts_no_shared_clock (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (hPers : PersistentMemoryMerges W C m₀) (C' : FiniteCut Omega O' M')
    (hSlice : ∀ o : O', Function.Injective (fun m => C'.u m o)) (m₀' : M') :
    ¬ (cutCount W C m₀).SharedClock (cutCount W C' m₀') :=
  no_shared_clock (cutCount_unending W C m₀ hPers)
    (cutCount_ends_of_sliceInjective W C' hSlice m₀')

/-- **THEOREM** (many cuts, no global clock). Take any family of cuts of one whole. If one of
them keeps merging and another is reversible, no count shares a clock with every cut. -/
theorem cuts_no_global_clock {ι : Type*} (W : ForwardWhole Omega) (C : ι → FiniteCut Omega O M)
    (m₀ : ι → M) {i j : ι} (hPers : PersistentMemoryMerges W (C i) (m₀ i))
    (hSlice : ∀ o : O, Function.Injective (fun m => (C j).u m o)) :
    ¬ ∃ G : TickCount ℕ, ∀ k, G.SharedClock (cutCount W (C k) (m₀ k)) :=
  no_global_clock (fun k => cutCount W (C k) (m₀ k)) (cutCount_unending W (C i) (m₀ i) hPers)
    (cutCount_ends_of_sliceInjective W (C j) hSlice (m₀ j))

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.cutCount_unending
#print axioms Unification.RegistrationCore.cutCount_ends_of_sliceInjective
#print axioms Unification.RegistrationCore.cuts_no_shared_clock
#print axioms Unification.RegistrationCore.cuts_no_global_clock
