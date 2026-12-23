import Unification.CellBio.Folding.FoldAxiom
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A fold held on something that is never measured

Premise 27 (docs/ONTOLOGY.md): a complex fold spends time on a high-dimensional
attractor and is then collapsed onto it. What it syncs to is never measured, but it
changes how the folding event happens.

**Where the whole is.** The whole is one mode `g` of the chain together with
everything else, `r : R`. `R` may be any probability space, so infinitely many modes
are allowed. The chain and the rest are joined by one relation, `g + F r`, for any
measurable `F`. The fold's side is read from the relation and from neither part.

* `held c` is the whole while the relation stays at `c`. `free` is the whole with no
  relation held.
* `held_side`: held at `c`, the fold comes out on side `s c` every time.
* `free_side`: with nothing held, the side is a throw with the odds of `s`.
* `held_chain`, `held_rest`: the chain alone and the rest alone look the same held
  or free, and the same for every `c`. Neither carries a trace of the hold, or of
  the side the fold will take.
* `chain_alone_blind`: so no rule that reads only the chain does better for one
  target than for another.
* `heldFold`: folding the relation folds the whole, in the sense of `FoldAxiom`:
  nothing is lost, and the side `s` above can be that fold's side.

**What it says of a cell.** A chain held on its attractor looks disordered when
measured alone. The rest must take part in the collapse itself: a chain let go
before the collapse takes nothing with it.

**Assumed.** The rest reaches every phase evenly (`hF`), and the hold is exact. How
a cell holds the relation, and what that costs, is not here.
-/

open MeasureTheory

namespace Unification.CellBio.Folding.HeldFold

variable {G R : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableNeg G] [MeasurableSpace R]
  (haar : Measure G) [IsProbabilityMeasure haar] [haar.IsAddLeftInvariant]
  (μ : Measure R) [IsProbabilityMeasure μ] {F : R → G}

/-- The relation between the chain's mode and the rest. -/
def relation (F : R → G) (w : G × R) : G := w.1 + F w.2

/-- The whole with no relation held. -/
noncomputable def free : Measure (G × R) := haar.prod μ

/-- The whole with the relation held at `c`. -/
noncomputable def held (F : R → G) (c : G) : Measure (G × R) :=
  μ.map fun r => (c - F r, r)

omit [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace G] [MeasurableSpace R] in
/-- Nothing is lost: the rest and the relation give back the whole. -/
theorem relation_sep (F : R → G) :
    Function.Injective fun w : G × R => (w.2, relation F w) := by
  rintro ⟨g, r⟩ ⟨g', r'⟩ h
  simp only [relation, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simpa using h

/-- A fold of the relation is a fold of the whole: the collapse keeps the rest. -/
def heldFold {Y : Type*} (F : R → G) (f : FoldAxiom.Fold G Y) :
    FoldAxiom.Fold (G × R) (R × Y) where
  base w := (w.2, f.base (relation F w))
  side w := f.side (relation F w)
  sep a b h := by
    simp only [Prod.mk.injEq] at h
    exact relation_sep F (Prod.ext h.1.1 (f.sep (Prod.ext h.1.2 h.2)))

section
variable (hFm : Measurable F)
include hFm

theorem measurable_hold (c : G) : Measurable fun r => (c - F r, r) := by
  simp only [sub_eq_add_neg]
  exact (measurable_const.add hFm.neg).prodMk measurable_id

/-- **Held, the fold comes out the same way every time.** -/
theorem held_side (c : G) {s : G → Bool} (hs : Measurable s) :
    held μ F c {w | s (relation F w) = s c} = 1 := by
  have hm : MeasurableSet {w : G × R | s (relation F w) = s c} :=
    (hs.comp (measurable_fst.add (hFm.comp measurable_snd))) (measurableSet_singleton _)
  rw [held, Measure.map_apply (measurable_hold hFm c) hm]
  simp [relation]

/-- **Free, the side is a throw**, whatever the rest is. -/
theorem free_side {s : G → Bool} (hs : Measurable s) (b : Bool) :
    free haar μ {w | s (relation F w) = b} = haar {g | s g = b} := by
  have hb : MeasurableSet {g | s g = b} := hs (measurableSet_singleton b)
  have hm : MeasurableSet {w : G × R | s (relation F w) = b} :=
    (hs.comp (measurable_fst.add (hFm.comp measurable_snd))) (measurableSet_singleton _)
  rw [free, Measure.prod_apply_symm hm]
  have key : ∀ r, haar {g | s (relation F (g, r)) = b}
      = haar {g | s g = b} := fun r => by
    have := measure_preimage_add_right haar (F r) {g | s g = b}
    simpa [relation, Set.preimage] using this
  simp only [Set.preimage_ofPred_eq, key]
  simp

omit [haar.IsAddLeftInvariant] in
/-- The rest alone looks the same held or free. -/
theorem held_rest (c : G) : (held μ F c).map Prod.snd = (free haar μ).map Prod.snd := by
  rw [held, Measure.map_map measurable_snd (measurable_hold hFm c), free,
    Measure.map_snd_prod]
  simp [Function.comp_def]

/-- **The chain alone looks the same held or free**, whatever it is held to. -/
theorem held_chain [haar.IsNegInvariant] (hF : μ.map F = haar) (c : G) :
    (held μ F c).map Prod.fst = (free haar μ).map Prod.fst := by
  have hsub : Measurable fun g : G => c - g := by
    simp only [sub_eq_add_neg]; exact measurable_const.add measurable_neg
  rw [held, Measure.map_map measurable_fst (measurable_hold hFm c), free,
    Measure.map_fst_prod]
  change μ.map ((fun g => c - g) ∘ F) = _
  rw [← Measure.map_map hsub hFm, hF]
  simpa using (Measure.measurePreserving_sub_left haar c).map_eq

/-- **A rule that reads only the chain cannot tell one target from another.** -/
theorem chain_alone_blind [haar.IsNegInvariant] (hF : μ.map F = haar) (c c' : G) {A : Set G}
    (hA : MeasurableSet A) :
    held μ F c {w | w.1 ∈ A} = held μ F c' {w | w.1 ∈ A} := by
  have h := (held_chain haar μ hFm hF c).trans (held_chain haar μ hFm hF c').symm
  have := congrArg (fun ν => ν A) h
  simp only [Measure.map_apply measurable_fst hA] at this
  exact this

end

#print axioms held_side
#print axioms free_side
#print axioms held_chain
#print axioms chain_alone_blind

end Unification.CellBio.Folding.HeldFold
