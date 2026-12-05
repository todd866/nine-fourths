import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Unification.DeffPhase
import Unification.Scale

/-!
# Dimensional pulse

A pulse lifts a state, evolves it in the lifted space, and reads its collapse.
The code is the quotient of states by equality of records.

READING: Expansion, evolution, and collapse model a single primitive for reality
and intelligence. The collapse forms a code by identifying states that have the
same record.
-/

namespace Unification.DimensionalPulse

/-- A pulse lifts states injectively into a space where they evolve before readout. -/
structure Pulse (X Y R : Type*) where
  lift : X → Y
  lift_injective : Function.Injective lift
  evolve : Y → Y
  collapse : Y → R

namespace Pulse

variable {X Y R : Type*}

/-- The state after lift and evolution. -/
def evolved (p : Pulse X Y R) (x : X) : Y := p.evolve (p.lift x)

/-- The record after all three stages. -/
def record (p : Pulse X Y R) (x : X) : R := p.collapse (p.evolved x)

/-- Regard a direct readout as a pulse with identity lift and evolution. -/
def ofCollapse (write : X → R) : Pulse X X R where
  lift := id
  lift_injective := Function.injective_id
  evolve := id
  collapse := write

/-- States are in the same fibre exactly when their records agree. -/
def code (p : Pulse X Y R) : Setoid X := Setoid.ker p.record

theorem code_iff (p : Pulse X Y R) {x y : X} : p.code x y ↔ p.record x = p.record y :=
  Iff.rfl

/-- Every map into a smaller finite record space merges two distinct inputs. -/
theorem direct_collapse_merges [Finite R] (write : X → R) (h : Nat.card R < Nat.card X) :
    ∃ x y, x ≠ y ∧ write x = write y := by
  have hni : ¬ Function.Injective write := fun hinj =>
    h.not_ge (Nat.card_le_card_of_injective write hinj)
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hni
  exact ⟨x, y, hne, heq⟩

/-- If the record space is smaller than the evolved image, even distinct evolved
states must share a record. -/
theorem collapse_forces_collision [Finite R] (p : Pulse X Y R)
    (h : Nat.card R < Nat.card (Set.range p.evolved)) :
    ∃ x y, x ≠ y ∧ p.evolved x ≠ p.evolved y ∧ p.record x = p.record y := by
  obtain ⟨a, b, hne, heq⟩ :=
    direct_collapse_merges (fun z : Set.range p.evolved => p.collapse z.val) h
  obtain ⟨x, hx⟩ := a.property
  obtain ⟨y, hy⟩ := b.property
  have hxy : p.evolved x ≠ p.evolved y := fun h' =>
    hne (Subtype.ext (hx.symm.trans (h'.trans hy)))
  exact ⟨x, y, fun h' => hxy (congrArg p.evolved h'), hxy,
    (congrArg p.collapse hx).trans (heq.trans (congrArg p.collapse hy).symm)⟩

/-- The collision classes are in bijection with the records that occur. -/
noncomputable def code_of_collapse (p : Pulse X Y R) :
    Quotient p.code ≃ Set.range p.record :=
  Setoid.quotientKerEquivRange p.record

/-- A surjective record map identifies the code with the entire record space. -/
noncomputable def code_of_surjective_collapse (p : Pulse X Y R)
    (h : Function.Surjective p.record) : Quotient p.code ≃ R :=
  Setoid.quotientKerEquivOfSurjective p.record h

/-- A finite record space bounds the number of collision classes. -/
theorem code_card_le [Finite R] (p : Pulse X Y R) : Nat.card (Quotient p.code) ≤ Nat.card R :=
  Nat.card_le_card_of_injective (Setoid.kerLift p.record) (Setoid.kerLift_injective p.record)

/-- A finite family indexed by `X` fits in a nonempty finite record space `R` of
at least its size. The collapse is constant on the first copy of `R`, where the
lift lands. Evolution swaps the copies, and the collapse reads the second copy
without identifying any of its labels. -/
theorem expansion_separates [Finite X] [Finite R] [Nonempty R]
    (h : Nat.card X ≤ Nat.card R) :
    ∃ p : Pulse X (R ⊕ R) R, Nat.card X < Nat.card (R ⊕ R) ∧
      Nat.card R < Nat.card (R ⊕ R) ∧ Function.Surjective p.collapse ∧
      Function.Injective p.record ∧ ∃ r : R, ∀ x, p.collapse (p.lift x) = r := by
  obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
  let label : X ↪ R := (Finite.equivFin X).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Finite.equivFin R).symm.toEmbedding)
  let p : Pulse X (R ⊕ R) R :=
    { lift := Sum.inl ∘ label
      lift_injective := Sum.inl_injective.comp label.injective
      evolve := Sum.swap
      collapse := Sum.elim (fun _ => r₀) id }
  have hlarge : Nat.card R < Nat.card (R ⊕ R) := by
    rw [Nat.card_sum]
    exact Nat.lt_add_of_pos_right Nat.card_pos
  exact ⟨p, h.trans_lt hlarge, hlarge, fun r => ⟨Sum.inr r, rfl⟩, label.injective,
    r₀, fun _ => rfl⟩

variable {Z S : Type*}

/-- Compose pulses using the sum of their ambient spaces. The evolution runs
the first pulse through its readout and then runs the second lift and evolution. -/
def pulse_comp (p : Pulse X Y R) (q : Pulse R Z S) : Pulse X (Y ⊕ Z) S where
  lift := Sum.inl ∘ p.lift
  lift_injective := Sum.inl_injective.comp p.lift_injective
  evolve := Sum.elim (fun y => Sum.inr (q.evolved (p.collapse (p.evolve y)))) Sum.inr
  collapse := Sum.elim (q.record ∘ p.collapse) q.collapse

@[simp]
theorem pulse_comp_record (p : Pulse X Y R) (q : Pulse R Z S) (x : X) :
    (p.pulse_comp q).record x = q.record (p.record x) :=
  rfl

/-- Composite collisions are exactly the collisions of the second pulse pulled
back along the first record map. -/
theorem pulse_comp_code (p : Pulse X Y R) (q : Pulse R Z S) :
    (p.pulse_comp q).code = Setoid.comap p.record q.code := by
  ext x y
  rfl

/-- A second readout preserves every equality of first records. -/
theorem pulse_comp_coarsens (p : Pulse X Y R) (q : Pulse R Z S) :
    p.code ≤ (p.pulse_comp q).code :=
  fun _ _ h => congrArg q.record h

end Pulse

#print axioms Pulse.code_iff
#print axioms Pulse.direct_collapse_merges
#print axioms Pulse.collapse_forces_collision
#print axioms Pulse.code_of_collapse
#print axioms Pulse.code_of_surjective_collapse
#print axioms Pulse.code_card_le
#print axioms Pulse.expansion_separates
#print axioms Pulse.pulse_comp
#print axioms Pulse.pulse_comp_record
#print axioms Pulse.pulse_comp_code
#print axioms Pulse.pulse_comp_coarsens

/-- A linear pulse has linear maps at each of the three stages. -/
structure LinearPulse (K X Y R : Type*) [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup R] [Module K R] where
  lift : X →ₗ[K] Y
  lift_injective : Function.Injective lift
  evolve : Y →ₗ[K] Y
  collapse : Y →ₗ[K] R

namespace LinearPulse

open Module

variable {K X Y R : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup R] [Module K R]

/-- View a linear pulse as a pulse of sets. -/
def toPulse (p : LinearPulse K X Y R) : Pulse X Y R where
  lift := p.lift
  lift_injective := p.lift_injective
  evolve := p.evolve
  collapse := p.collapse

/-- The range of this map is the evolved subspace. -/
def evolved (p : LinearPulse K X Y R) : X →ₗ[K] Y := p.evolve.comp p.lift

/-- The linear readout of the evolved states. -/
def record (p : LinearPulse K X Y R) : X →ₗ[K] R := p.collapse.comp p.evolved

/-- A linear map into a lower-dimensional record space merges a nonzero state with zero. -/
theorem direct_collapse_merges [Module.Finite K X] [Module.Finite K R]
    (write : X →ₗ[K] R) (h : finrank K R < finrank K X) :
    ∃ x, x ≠ 0 ∧ write x = 0 := by
  have hker : LinearMap.ker write ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨x, hne, LinearMap.mem_ker.mp hx⟩

/-- Rank–nullity on the evolved subspace gives a nonzero evolved state with zero record. -/
theorem collapse_has_nontrivial_kernel [Module.Finite K X] [Module.Finite K R]
    (p : LinearPulse K X Y R)
    (h : finrank K R < finrank K (LinearMap.range p.evolved)) :
    ∃ x, p.evolved x ≠ 0 ∧ p.record x = 0 := by
  let cut := p.collapse.domRestrict (LinearMap.range p.evolved)
  obtain ⟨z, hzne, hz⟩ := direct_collapse_merges cut h
  obtain ⟨x, hx⟩ := z.property
  refine ⟨x, fun hzero => hzne (Subtype.ext (hx.symm.trans hzero)), ?_⟩
  exact (congrArg p.collapse hx).trans hz

/-- The nonzero evolved state with zero record collides with the evolved zero state. -/
theorem collapse_forces_collision [Module.Finite K X] [Module.Finite K R]
    (p : LinearPulse K X Y R)
    (h : finrank K R < finrank K (LinearMap.range p.evolved)) :
    ∃ x y, x ≠ y ∧ p.evolved x ≠ p.evolved y ∧ p.record x = p.record y := by
  obtain ⟨x, hx, hr⟩ := p.collapse_has_nontrivial_kernel h
  refine ⟨x, 0, ?_, by simpa using hx, by simpa using hr⟩
  rintro rfl
  exact hx (map_zero _)

/-- Two states give the same linear record exactly when their difference is in the kernel. -/
theorem code_iff_sub_mem_ker (p : LinearPulse K X Y R) {x y : X} :
    p.toPulse.code x y ↔ x - y ∈ LinearMap.ker p.record := by
  change p.record x = p.record y ↔ x - y ∈ LinearMap.ker p.record
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- The linear quotient by the record kernel is the subspace of attained records. -/
noncomputable def code_of_collapse (p : LinearPulse K X Y R) :
    (X ⧸ LinearMap.ker p.record) ≃ₗ[K] LinearMap.range p.record :=
  p.record.quotKerEquivRange

/-- The dimension of the linear code is bounded by that of the record space. -/
theorem code_finrank_le [Module.Finite K R] (p : LinearPulse K X Y R) :
    finrank K (X ⧸ LinearMap.ker p.record) ≤ finrank K R := by
  rw [p.code_of_collapse.finrank_eq]
  exact (LinearMap.range p.record).finrank_le

/-- Swapping the two copies of a nontrivial record space before projection preserves
an injective linear labelling of a source of at most the record dimension. Before
the swap, the projection reads zero on every lifted state. -/
theorem expansion_separates [Module.Finite K X] [Module.Finite K R] [Nontrivial R]
    (h : finrank K X ≤ finrank K R) :
    ∃ p : LinearPulse K X (R × R) R, finrank K X < finrank K (R × R) ∧
      finrank K R < finrank K (R × R) ∧ Function.Surjective p.collapse ∧
      Function.Injective p.record ∧ ∀ x, p.collapse (p.lift x) = 0 := by
  obtain ⟨label, hlabel⟩ := finrank_le_iff_exists_linearMap.mp h
  let p : LinearPulse K X (R × R) R :=
    { lift := label.prod 0
      lift_injective := fun _ _ heq => hlabel (congrArg Prod.fst heq)
      evolve := (LinearMap.snd K R R).prod (LinearMap.fst K R R)
      collapse := LinearMap.snd K R R }
  have hlarge : finrank K R < finrank K (R × R) := by
    rw [Module.finrank_prod]
    exact Nat.lt_add_of_pos_right Module.finrank_pos
  exact ⟨p, h.trans_lt hlarge, hlarge, fun r => ⟨(0, r), rfl⟩, hlabel, fun _ => rfl⟩

variable {Z S : Type*} [AddCommGroup Z] [Module K Z] [AddCommGroup S] [Module K S]

/-- Compose linear pulses in the product of their ambient spaces. -/
def pulse_comp (p : LinearPulse K X Y R) (q : LinearPulse K R Z S) :
    LinearPulse K X (Y × Z) S where
  lift := p.lift.prod 0
  lift_injective := fun _ _ h => p.lift_injective (congrArg Prod.fst h)
  evolve := (p.evolve.prod (q.evolved.comp (p.collapse.comp p.evolve))).comp
    (LinearMap.fst K Y Z)
  collapse := q.collapse.comp (LinearMap.snd K Y Z)

@[simp]
theorem pulse_comp_record (p : LinearPulse K X Y R) (q : LinearPulse K R Z S) (x : X) :
    (p.pulse_comp q).record x = q.record (p.record x) :=
  rfl

/-- The linear composite induces the same pulled-back collision classes as set composition. -/
theorem pulse_comp_code (p : LinearPulse K X Y R) (q : LinearPulse K R Z S) :
    (p.pulse_comp q).toPulse.code = Setoid.comap p.toPulse.record q.toPulse.code :=
  Pulse.pulse_comp_code p.toPulse q.toPulse

end LinearPulse

/-- Integer frequencies sampled modulo `N`. -/
noncomputable def sampling (N : ℕ) : Pulse ℤ ℤ (ZMod N) :=
  Pulse.ofCollapse fun n => DeffPhase.gridMode (N := N) (fun (_ : Unit) => n) ()

/-- The sampling code identifies exactly the congruence classes modulo `N`. -/
theorem sampling_aliasing (N : ℕ) (a b : ℤ) : (sampling N).code a b ↔ a ≡ b [ZMOD N] :=
  (sampling N).code_iff.trans (ZMod.intCast_eq_intCast_iff a b N)

/-- Each residue occurs, so the sampling code is equivalent to `ZMod N`. -/
noncomputable def sampling_code (N : ℕ) : Quotient (sampling N).code ≃ ZMod N :=
  (sampling N).code_of_surjective_collapse ZMod.intCast_surjective

/-- Among the integer frequencies from zero through `N`, two alias when `N > 0`. -/
theorem sampling_window_merges (N : ℕ) [NeZero N] :
    ∃ a b : Fin (N + 1), a ≠ b ∧ (sampling N).code (a.val : ℤ) (b.val : ℤ) := by
  change ∃ a b : Fin (N + 1), a ≠ b ∧
    (sampling N).record (a.val : ℤ) = (sampling N).record (b.val : ℤ)
  apply Pulse.direct_collapse_merges
  simpa only [Nat.card_zmod, Nat.card_fin] using Nat.lt_succ_self N

/-- Read out the difference between the phases of two clocks in turns modulo one. -/
noncomputable def beats : Pulse (Scale.Turn × Scale.Turn) (Scale.Turn × Scale.Turn) Scale.Turn :=
  Pulse.ofCollapse fun phases => phases.1 - phases.2

/-- Two phase pairs belong to the same beat class exactly when their differences agree. -/
theorem beats_collision (a b : Scale.Turn × Scale.Turn) :
    beats.code a b ↔ a.1 - a.2 = b.1 - b.2 :=
  beats.code_iff

/-- Every phase difference is realised by a pair whose second phase is zero. -/
noncomputable def beats_code : Quotient beats.code ≃ Scale.Turn :=
  beats.code_of_surjective_collapse fun d => ⟨(d, 0), sub_zero d⟩

variable {X Y : Type*}

/-- A nonzero integral record has magnitude at least one grain.

READING: In the proposed shorter RH argument, the `m` theta lifts are the
expansion and the integral record with a product-formula grain floor is the
collapse. The proposed contradiction would require an off-line zero to force
a nonzero collapse record strictly below one grain.
-/
theorem integer_record_grain (p : Pulse X Y ℤ) (x : X) (h : p.record x ≠ 0) :
    1 ≤ |p.record x| :=
  Int.one_le_abs h

/-- Distinct code classes for an integer-valued pulse are separated by at least one grain. -/
theorem integer_code_grain (p : Pulse X Y ℤ) {x y : X} (h : ¬ p.code x y) :
    1 ≤ |p.record x - p.record y| :=
  Int.one_le_abs (sub_ne_zero.mpr fun heq => h (p.code_iff.mpr heq))

open scoped Matrix

/-- A nonzero Gram determinant of a finite family of integer columns is at least one. -/
theorem integer_gram_determinant_grain {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (h : (Aᵀ * A).det ≠ 0) : 1 ≤ (Aᵀ * A).det := by
  let cast : ℤ →+* ℝ := Int.castRingHom ℝ
  let B : Matrix m n ℝ := A.map cast
  have hcast : cast ((Aᵀ * A).det) = (Bᵀ * B).det := by
    rw [cast.map_det]
    change ((Aᵀ * A).map cast).det = _
    simp only [Matrix.map_mul, Matrix.transpose_map, B]
  have hreal : 0 ≤ (Bᵀ * B).det := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self B).det_nonneg
  have hnonneg : 0 ≤ (Aᵀ * A).det :=
    Int.cast_nonneg_iff.mp (hcast.symm ▸ hreal)
  simpa only [abs_of_nonneg hnonneg] using Int.one_le_abs h

#print axioms LinearPulse.direct_collapse_merges
#print axioms LinearPulse.collapse_has_nontrivial_kernel
#print axioms LinearPulse.collapse_forces_collision
#print axioms LinearPulse.code_iff_sub_mem_ker
#print axioms LinearPulse.code_of_collapse
#print axioms LinearPulse.code_finrank_le
#print axioms LinearPulse.expansion_separates
#print axioms LinearPulse.pulse_comp
#print axioms LinearPulse.pulse_comp_record
#print axioms LinearPulse.pulse_comp_code
#print axioms sampling_aliasing
#print axioms sampling_code
#print axioms sampling_window_merges
#print axioms beats_collision
#print axioms beats_code
#print axioms integer_record_grain
#print axioms integer_code_grain
#print axioms integer_gram_determinant_grain

end Unification.DimensionalPulse
