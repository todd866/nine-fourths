import Mathlib.GroupTheory.Subgroup.Simple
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

## How the fold comes to be in the three-dimensional part

Nothing is sent there. The whole turns (`T : W ≃+ W`, reversible), and what was its
three-dimensional part, `flat`, is now `flat ∘ T`. `Carried` says the fold can be read
off the three-dimensional part.

* `all_or_nothing`: a fold whose values form a simple group (one side, yes or no, is
  the first case) is wholly upstream or wholly carried. There is no state in between,
  so it enters by a jump and not along a path. `W` may be infinite.
* `whole_mass`: being folded at `c` is `1 / |K|` of the whole, before and after.
* `carried_mass`, `carried_side`: once carried, the three-dimensional part always lies
  in a piece that is `1 / |K|` of it. Before, by `flat_free`, it was spread over all of it.
  So the `log |K|` was in the whole throughout. It was all outside the
  three-dimensional part and is now all inside it: moved, not made.
* `room`: the three-dimensional part can carry at most as many values as it has.
* `exchange`: such a turn exists, and it is its own inverse.

**Not here.** Heat: the turn alone is reversible, so nothing above charges for it. What
makes the entry last is also not here. The charge comes with the next fold: by
`whole_mass` an unfolded whole has every fold value equally likely, and
`FoldHeat.cycle_heat_ge_price` charges `k_B T log |K|` for each time a register in that
state is written and cleared. Only exact folds and exact turns are treated.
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

/-- The fold can be read off the three-dimensional part. -/
def Carried (flat : W →+ V) (fold : W →+ K) : Prop := ∃ g : V →+ K, ∀ w, fold w = g (flat w)

/-- **All or nothing.** One simple fold is wholly outside the three-dimensional part
or wholly in it. -/
theorem all_or_nothing [IsSimpleAddGroup K] {flat : W →+ V} (hs : Function.Surjective flat)
    (fold : W →+ K) : Upstream flat fold ∨ Carried flat fold := by
  rcases (inferInstance : (flat.ker.map fold).Normal).eq_bot_or_eq_top with h | h
  · right
    have hk : flat.ker ≤ fold.ker := (AddSubgroup.map_eq_bot_iff _).1 h
    refine ⟨flat.liftOfSurjective hs ⟨fold, hk⟩, fun w => ?_⟩
    exact (AddMonoidHom.liftOfRightInverse_comp_apply flat _
      (Function.rightInverse_surjInv hs) ⟨fold, hk⟩ w).symm
  · left
    intro v
    obtain ⟨w, rfl⟩ := hs v
    obtain ⟨u, hu, huw⟩ : fold w ∈ flat.ker.map fold := h ▸ AddSubgroup.mem_top _
    have hu' : flat u = 0 := hu
    exact ⟨w - u, by simp [huw], by simp [hu']⟩

/-- **Room.** What the three-dimensional part carries, it has room for. -/
theorem room [Finite V] {flat : W →+ V} {fold : W →+ K} (hc : Carried flat fold)
    (hs : Function.Surjective fold) : Nat.card K ≤ Nat.card V := by
  obtain ⟨g, hg⟩ := hc
  refine Nat.card_le_card_of_surjective g fun k => ?_
  obtain ⟨w, rfl⟩ := hs k
  exact ⟨flat w, (hg w).symm⟩

/-- A turn of the whole that puts the fold in the three-dimensional part. Here `K × V`
is three-dimensional and the last `K` is the fold. -/
def exchange (K V : Type*) [AddCommGroup K] [AddCommGroup V] :
    ((K × V) × K) ≃+ ((K × V) × K) where
  toFun w := ((w.2, w.1.2), w.1.1)
  invFun w := ((w.2, w.1.2), w.1.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Before the turn the fold is upstream; after it, carried. -/
theorem exchange_carries :
    Upstream (AddMonoidHom.fst (K × V) K) (AddMonoidHom.snd (K × V) K) ∧
    Carried ((AddMonoidHom.fst (K × V) K).comp (exchange K V).toAddMonoidHom)
      (AddMonoidHom.snd (K × V) K) :=
  ⟨fun v => ⟨(v, 0), rfl, rfl⟩, AddMonoidHom.fst K V, fun _ => rfl⟩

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

/-- **Folded at `c` is `1 / |K|` of the whole**, for every `c`. -/
theorem whole_mass [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {fold : W →+ K} (hf : Measurable fold) (hs : Function.Surjective fold)
    (μ : Measure W) [IsProbabilityMeasure μ] (hμ : ∀ u, μ.map (u + ·) = μ) (c : K) :
    μ (fold ⁻¹' {c}) = (Fintype.card K : ENNReal)⁻¹ := by
  have hm : ∀ k, MeasurableSet (fold ⁻¹' {k}) := fun k => hf (measurableSet_singleton k)
  have heq : ∀ k, μ (fold ⁻¹' {k}) = μ (fold ⁻¹' {c}) := fun k => by
    obtain ⟨u, hu⟩ := hs (c - k)
    conv_rhs => rw [← hμ u, Measure.map_apply (measurable_const_add u) (hm c)]
    congr 1; ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, hu]
    constructor
    · rintro rfl; abel
    · intro h; rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
  have hsum : ∑ k, μ (fold ⁻¹' {k}) = 1 := by
    have := sum_measure_preimage_singleton (μ := μ) (f := fold) Finset.univ fun k _ => hm k
    simpa using this
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

omit [MeasurableAdd₂ W] [MeasurableSpace V] [MeasurableAdd₂ V] in
/-- Once carried, the three-dimensional part always lies where the fold is `c`. -/
theorem carried_side {flat : W →+ V} {fold : W →+ K} {c : K} {ν : Measure W}
    (h : Leaf fold c ν) {g : V →+ K} (hg : ∀ w, fold w = g (flat w)) :
    ∀ᵐ w ∂ν, g (flat w) = c :=
  h.folded.mono fun w hw => by rw [← hg, hw]

omit [MeasurableSpace W] [MeasurableAdd₂ W] in
/-- **And that is `1 / |K|` of the three-dimensional part**: the same share the fold
had of the whole. -/
theorem carried_mass [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    {flat : W →+ V} {fold : W →+ K} {g : V →+ K} (hg : ∀ w, fold w = g (flat w))
    (hgm : Measurable g) (hs : Function.Surjective fold)
    (η : Measure V) [IsProbabilityMeasure η] (hη : ∀ v, η.map (v + ·) = η) (c : K) :
    η (g ⁻¹' {c}) = (Fintype.card K : ENNReal)⁻¹ :=
  whole_mass hgm (fun k => by obtain ⟨w, rfl⟩ := hs k; exact ⟨flat w, (hg w).symm⟩) η hη c

#print axioms all_or_nothing
#print axioms exchange_carries
#print axioms room
#print axioms whole_mass
#print axioms carried_mass
#print axioms Leaf.side
#print axioms flat_same
#print axioms flat_free
#print axioms not_upstream_of_factors

end Unification.CellBio.Folding.WholeFold
