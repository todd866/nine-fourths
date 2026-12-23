import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# One thing, folded: what its three-dimensional part shows

There is one thing, the whole `W`. A part of it is three-dimensional and a part of it
is higher-dimensional. They are not two systems, and neither acts on the other. Both
are ways the same `W` is: `flat : W →+ V` is its three-dimensional part, and
`fold : W →+ K` is the part in which it folds. `W` may have infinitely many modes.

`Leaf fold c ν` says that `ν` is a state of the whole folded at `c`: its fold is `c`,
and it is otherwise free, so any motion that leaves the fold alone leaves `ν` alone.

The one hypothesis, `Upstream`, says the fold is not in the three-dimensional part:
every motion of that part can be made by the whole without changing the fold.

* `Leaf.side`: the whole folded at `c` is on side `s c`, always.
* `flat_same`: its three-dimensional part is the same whatever it is folded at.
* `flat_free`: and the same as when the whole is not folded at all.
* `not_upstream_of_factors`: if the fold could be read off the three-dimensional
  part, `Upstream` would fail (unless there is no fold). So this is not a claim that
  every fold is hidden.

**Reading (premise 27).** What a measurement of the protein calls disorder can be the
three-dimensional part of a whole that is already folded one definite way.

**Not here.** How a fold passes into the three-dimensional part, and what that costs.
-/

open MeasureTheory

namespace Unification.CellBio.Folding.WholeFold

variable {W V K : Type*} [AddCommGroup W] [AddCommGroup V] [AddCommGroup K]

/-- The fold is not in the three-dimensional part: the whole can make every motion of
that part without changing its fold. -/
def Upstream (flat : W →+ V) (fold : W →+ K) : Prop :=
  ∀ v, ∃ w, fold w = 0 ∧ flat w = v

/-- A fold that can be read off the three-dimensional part is not upstream of it. -/
theorem not_upstream_of_factors {flat : W →+ V} {fold : W →+ K} (g : V → K)
    (hg : ∀ w, fold w = g (flat w)) (hne : ∃ w, fold w ≠ 0) : ¬ Upstream flat fold := by
  rintro h
  obtain ⟨w, hw⟩ := hne
  obtain ⟨u, hu, huw⟩ := h (flat w)
  exact hw (by rw [hg, ← huw, ← hg, hu])

variable [MeasurableSpace W] [MeasurableAdd₂ W] [MeasurableSpace V] [MeasurableAdd₂ V]

/-- A state of the whole folded at `c`, and otherwise free. -/
structure Leaf (fold : W →+ K) (c : K) (ν : Measure W) : Prop where
  prob : IsProbabilityMeasure ν
  folded : ∀ᵐ w ∂ν, fold w = c
  free : ∀ u, fold u = 0 → ν.map (u + ·) = ν

omit [MeasurableAdd₂ W] in
/-- **Folded, the whole is on one side, always.** -/
theorem Leaf.side {fold : W →+ K} {c : K} {ν : Measure W} (h : Leaf fold c ν)
    (s : K → Bool) : ∀ᵐ w ∂ν, s (fold w) = s c :=
  h.folded.mono fun _ hw => by rw [hw]

/-- Two evenly spread states are the same state. -/
theorem even_unique (μ ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ v, μ.map (v + ·) = μ) (hν : ∀ v, ν.map (v + ·) = ν) : μ = ν := by
  ext A hA
  have hm : MeasurableSet {p : V × V | p.1 + p.2 ∈ A} := measurable_add hA
  have h1 : (μ.prod ν) {p | p.1 + p.2 ∈ A} = ν A := by
    rw [Measure.prod_apply hm]
    have : ∀ x, ν (Prod.mk x ⁻¹' {p : V × V | p.1 + p.2 ∈ A}) = ν A := fun x => by
      conv_rhs => rw [← hν x, Measure.map_apply (measurable_const_add x) hA]
      rfl
    simp only [this]; simp
  have h2 : (μ.prod ν) {p | p.1 + p.2 ∈ A} = μ A := by
    rw [Measure.prod_apply_symm hm]
    have : ∀ y, μ ((fun x => (x, y)) ⁻¹' {p : V × V | p.1 + p.2 ∈ A}) = μ A := fun y => by
      conv_rhs => rw [← hμ y, Measure.map_apply (measurable_const_add y) hA]
      congr 1; ext x; simp [add_comm]
    simp only [this]; simp
  rw [← h2, h1]

/-- The three-dimensional part of a folded whole is evenly spread. -/
theorem flat_even {flat : W →+ V} (hf : Measurable flat) {fold : W →+ K}
    (hup : Upstream flat fold) {ν : Measure W}
    (hν : ∀ u, fold u = 0 → ν.map (u + ·) = ν) (v : V) :
    (ν.map flat).map (v + ·) = ν.map flat := by
  obtain ⟨u, hu, rfl⟩ := hup v
  conv_rhs => rw [← hν u hu]
  rw [Measure.map_map (measurable_const_add _) hf,
    Measure.map_map hf (measurable_const_add _)]
  congr 1; ext w; simp

/-- **The three-dimensional part is the same whatever the whole is folded at.** -/
theorem flat_same {flat : W →+ V} (hf : Measurable flat) {fold : W →+ K}
    (hup : Upstream flat fold) {c c' : K} {ν ν' : Measure W}
    (h : Leaf fold c ν) (h' : Leaf fold c' ν') : ν.map flat = ν'.map flat := by
  have := h.prob; have := h'.prob
  have : IsProbabilityMeasure (ν.map flat) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν'.map flat) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  exact even_unique _ _ (flat_even hf hup h.free) (flat_even hf hup h'.free)

/-- **And the same as when the whole is not folded at all.** -/
theorem flat_free {flat : W →+ V} (hf : Measurable flat) {fold : W →+ K}
    (hup : Upstream flat fold) {c : K} {ν : Measure W} (h : Leaf fold c ν)
    (μ : Measure W) [IsProbabilityMeasure μ] (hμ : ∀ u, μ.map (u + ·) = μ) :
    ν.map flat = μ.map flat := by
  have := h.prob
  have : IsProbabilityMeasure (ν.map flat) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map flat) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  exact even_unique _ _ (flat_even hf hup h.free) (flat_even hf hup fun u _ => hμ u)

#print axioms Leaf.side
#print axioms flat_same
#print axioms flat_free
#print axioms not_upstream_of_factors

end Unification.CellBio.Folding.WholeFold
