import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# Winding numbers, circle oscillator maps, and integer arithmetic

Closed continuous phase paths on `ℝ` lifted from the circle `AddCircle (1 : ℝ)` have net phase
displacements in the kernel of the quotient map `ℝ →+ AddCircle (1 : ℝ)`, which equals the range of
`Int.cast : ℤ → ℝ`. Concatenation adds turn counts, continuous deformation over any connected
parameter space preserves them, and uniform rotations realise every integer, yielding an additive
group isomorphism `windingEquiv : RunClass ≃+ ℤ` agreeing with Mathlib's
`AddCircle.windingNumber`. Continuous circle oscillator maps have a constant integer degree that
multiplies under composition, uniform rotations realise every integer product, prime degrees are
characterised by irreducibility in the degree monoid of compositions, and any deformation-invariant
additive real functional on closed runs is a unique real multiple of the winding number.

**Reading (interpretation, not part of the formal proof):** number words name turn counts of cyclic
phase motion. Succession of closed runs is addition, driving one oscillator through another is
multiplication, and prime degrees are the drives that cannot be factored into slower non-unit
drives. While `forced_count` shows that deformation-invariant additive readings on closed runs are
forced to be multiples of the winding count, `Unification.PrimeRateForced` (in `lean/pulse`) shows
that monotone readings converting multiplication of positive counts into addition are forced to be
multiples of the logarithm.
-/

namespace Unification.WindingNumbers

open unitInterval

noncomputable section

/-! ### Projection to the unit circle and its kernel -/

/-- The canonical projection from unwrapped real phase `ℝ` to the unit circle `AddCircle (1 : ℝ)`. -/
def proj : ℝ →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

/-- The projection agrees with the coercion `ℝ → AddCircle (1 : ℝ)`. -/
@[simp]
theorem proj_apply (x : ℝ) : proj x = (x : AddCircle (1 : ℝ)) :=
  rfl

/-- The projection `ℝ → AddCircle (1 : ℝ)` is continuous. -/
theorem continuous_proj : Continuous proj :=
  AddCircle.continuous_mk' (1 : ℝ)

/-- The kernel of `proj` is the subgroup of integer multiples of `1` in `ℝ`. -/
theorem proj_ker_eq_zmultiples : proj.ker = AddSubgroup.zmultiples (1 : ℝ) :=
  QuotientAddGroup.ker_mk' (AddSubgroup.zmultiples (1 : ℝ))

/-- The kernel of the circle projection `ℝ →+ AddCircle (1 : ℝ)` equals the range of
`Int.cast : ℤ → ℝ`. -/
theorem ker_proj_eq_range_intCast : (proj.ker : Set ℝ) = Set.range (Int.cast : ℤ → ℝ) := by
  ext x
  simp [proj_ker_eq_zmultiples, AddSubgroup.mem_zmultiples_iff]

/-- Every integer cast lies in the kernel of `proj`. -/
theorem intCast_mem_ker_proj (n : ℤ) : (n : ℝ) ∈ proj.ker := by
  rw [proj_ker_eq_zmultiples]
  exact AddSubgroup.intCast_mem_zmultiples_one n

/-- The kernel of `proj` is a discrete subspace of `ℝ`. -/
instance discreteTopology_ker_proj : DiscreteTopology proj.ker := by
  have h : proj.ker = AddSubgroup.zmultiples (1 : ℝ) := proj_ker_eq_zmultiples
  rw [h]
  infer_instance

/-- The additive group isomorphism identifying `proj.ker` with `ℤ`. -/
def kerProjEquivInt : proj.ker ≃+ ℤ :=
  (AddEquiv.addSubgroupCongr proj_ker_eq_zmultiples).trans
    (AddSubgroup.zmultiplesEquivInt (one_ne_zero : (1 : ℝ) ≠ 0))

/-- Applying the inverse of `kerProjEquivInt` to `n : ℤ` yields `(n : ℝ)` in `proj.ker`. -/
@[simp]
theorem coe_kerProjEquivInt_symm (n : ℤ) :
    ((kerProjEquivInt.symm n : proj.ker) : ℝ) = (n : ℝ) := by
  simp [kerProjEquivInt]

/-- Casting `kerProjEquivInt x` back to `ℝ` recovers the real value of `x : proj.ker`. -/
@[simp]
theorem coe_kerProjEquivInt (x : proj.ker) : ((kerProjEquivInt x : ℤ) : ℝ) = (x : ℝ) := by
  have hx := congrArg (fun y : proj.ker => (y : ℝ)) (kerProjEquivInt.symm_apply_apply x)
  simpa only [coe_kerProjEquivInt_symm] using hx

/-- `kerProjEquivInt` sends an integer cast `(n : ℝ) ∈ proj.ker` back to `n`. -/
@[simp]
theorem kerProjEquivInt_intCast (n : ℤ) :
    kerProjEquivInt ⟨(n : ℝ), intCast_mem_ker_proj n⟩ = n := by
  apply Int.cast_injective (α := ℝ)
  exact coe_kerProjEquivInt ⟨(n : ℝ), intCast_mem_ker_proj n⟩

/-! ### Closed phase runs and winding numbers -/

/-- A closed run is a continuous phase path `γ : ℝ → ℝ` whose endpoints `γ 0` and `γ 1` project
to the same point on `AddCircle (1 : ℝ)`. -/
structure ClosedRun where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  closed : proj (toFun 1) = proj (toFun 0)

instance : CoeFun ClosedRun (fun _ => ℝ → ℝ) := ⟨ClosedRun.toFun⟩

@[ext]
theorem ClosedRun.ext {γ₁ γ₂ : ClosedRun} (h : ∀ t, γ₁ t = γ₂ t) : γ₁ = γ₂ := by
  cases γ₁
  cases γ₂
  congr
  exact funext h

/-- The net phase displacement `γ 1 - γ 0` of a closed run, viewed as an element of `proj.ker`. -/
def ClosedRun.netTurn (γ : ClosedRun) : proj.ker :=
  ⟨γ 1 - γ 0, by
    rw [AddMonoidHom.mem_ker, map_sub, γ.closed, sub_self]⟩

/-- The integer winding number (turn count) of a closed run, obtained by identifying `proj.ker`
with `ℤ`. -/
def ClosedRun.winding (γ : ClosedRun) : ℤ :=
  kerProjEquivInt γ.netTurn

/-- Casting the winding number of a closed run to `ℝ` recovers the endpoint displacement
`γ 1 - γ 0`. -/
theorem ClosedRun.winding_cast (γ : ClosedRun) : (γ.winding : ℝ) = γ 1 - γ 0 := by
  simp [ClosedRun.winding, ClosedRun.netTurn]

/-- The projected loop on `AddCircle (1 : ℝ)` traced by `γ` on `[0, 1]`. -/
def ClosedRun.toLoop (γ : ClosedRun) : Path (proj (γ 0)) (proj (γ 0)) where
  toFun t := proj (γ t)
  source' := by simp
  target' := by simpa using γ.closed
  continuous_toFun := continuous_proj.comp (γ.continuous_toFun.comp continuous_subtype_val)

/-- The winding number of a closed run agrees with Mathlib's `AddCircle.windingNumber` on its
projected loop in `AddCircle (1 : ℝ)`. -/
theorem ClosedRun.winding_eq_addCircle_windingNumber (γ : ClosedRun) :
    γ.winding = AddCircle.windingNumber (.of (.mk γ.toLoop)) := by
  have hdiv := AddCircle.windingNumber_eq_div (p := (1 : ℝ)) γ.toLoop
    ⟨fun t : unitInterval => γ t, γ.continuous_toFun.comp continuous_subtype_val⟩ rfl
  apply Int.cast_injective (α := ℝ)
  rw [γ.winding_cast, hdiv]
  simp

/-- The net phase displacement `γ 1 - γ 0` of any closed run is an integer, because `proj.ker`
equals `Set.range (Int.cast : ℤ → ℝ)`. -/
theorem winding_mem_int (γ : ClosedRun) : γ 1 - γ 0 ∈ Set.range (Int.cast : ℤ → ℝ) := by
  rw [← ker_proj_eq_range_intCast]
  exact γ.netTurn.2

/-- Running `γ₁` on `[0, 1/2]` and then a phase-aligned copy of `γ₂` on `[1/2, 1]`. -/
def ClosedRun.concat (γ₁ γ₂ : ClosedRun) : ClosedRun where
  toFun t := if t ≤ (1 : ℝ) / 2 then γ₁ (2 * t) else γ₁ 1 + (γ₂ (2 * t - 1) - γ₂ 0)
  continuous_toFun := by
    refine Continuous.if_le
      (γ₁.continuous_toFun.comp (continuous_const.mul continuous_id))
      (continuous_const.add ((γ₂.continuous_toFun.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).sub continuous_const))
      continuous_id continuous_const ?_
    intro t ht
    have h2t : 2 * t = 1 := by linarith
    rw [h2t, sub_self, sub_self, add_zero]
  closed := by
    have h0 : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
    have h1 : ¬ ((1 : ℝ) ≤ (1 : ℝ) / 2) := by norm_num
    simp only [h0, h1, ↓reduceIte, mul_zero, mul_one]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h21, map_add, map_sub, γ₂.closed, sub_self, add_zero, γ₁.closed]

/-- Running `γ₁.concat γ₂` starts at `γ₁ 0`. -/
@[simp]
theorem ClosedRun.concat_zero (γ₁ γ₂ : ClosedRun) : (γ₁.concat γ₂) 0 = γ₁ 0 := by
  change (if (0 : ℝ) ≤ (1 : ℝ) / 2 then γ₁ (2 * 0) else _) = γ₁ 0
  split_ifs with h
  · simp
  · norm_num at h

/-- Running `γ₁.concat γ₂` ends at `γ₁ 1 + (γ₂ 1 - γ₂ 0)`. -/
@[simp]
theorem ClosedRun.concat_one (γ₁ γ₂ : ClosedRun) :
    (γ₁.concat γ₂) 1 = γ₁ 1 + (γ₂ 1 - γ₂ 0) := by
  change (if (1 : ℝ) ≤ (1 : ℝ) / 2 then _ else γ₁ 1 + (γ₂ (2 * 1 - 1) - γ₂ 0)) = _
  split_ifs with h
  · norm_num at h
  · norm_num

/-- Running two closed runs one after another adds their turn counts. -/
theorem winding_concat (γ₁ γ₂ : ClosedRun) :
    (γ₁.concat γ₂).winding = γ₁.winding + γ₂.winding := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [(γ₁.concat γ₂).winding_cast, γ₁.winding_cast, γ₂.winding_cast,
    ClosedRun.concat_one, ClosedRun.concat_zero]
  ring

/-- Reversing a closed run traverses its phase path backwards over `[0, 1]`. -/
def ClosedRun.reverse (γ : ClosedRun) : ClosedRun where
  toFun t := γ (1 - t)
  continuous_toFun := γ.continuous_toFun.comp (continuous_const.sub continuous_id)
  closed := by simpa using γ.closed.symm

/-- Reversing a closed run negates its winding number. -/
theorem winding_reverse (γ : ClosedRun) : γ.reverse.winding = -γ.winding := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [γ.reverse.winding_cast, γ.winding_cast]
  simp [ClosedRun.reverse]

/-- Any jointly continuous family of closed runs indexed by a connected parameter space has
constant winding number (in particular, any fixed-basepoint homotopy preserves turn count). -/
theorem winding_homotopy_invariant {P : Type*} [TopologicalSpace P] [ConnectedSpace P]
    (H : P → ClosedRun) (hH : Continuous (fun q : P × ℝ => H q.1 q.2)) (p₁ p₂ : P) :
    (H p₁).winding = (H p₂).winding := by
  have h1 : Continuous (fun p : P => (H p) 1) :=
    hH.comp (continuous_id.prodMk continuous_const)
  have h0 : Continuous (fun p : P => (H p) 0) :=
    hH.comp (continuous_id.prodMk continuous_const)
  have hnet : Continuous (fun p : P => (H p).netTurn) :=
    Continuous.subtype_mk (h1.sub h0) _
  have hw : Continuous (fun p : P => (H p).winding) :=
    continuous_of_discreteTopology.comp hnet
  exact hw.isConst_of_preconnectedSpace p₁ p₂

/-- Uniform rotation at integer rate `n : ℤ`, lifting `t ↦ n * t` from `[0, 1]` to `ℝ`. -/
def uniformRun (n : ℤ) : ClosedRun where
  toFun t := (n : ℝ) * t
  continuous_toFun := continuous_const.mul continuous_id
  closed := by
    have hker : (n : ℝ) ∈ proj.ker := intCast_mem_ker_proj n
    rw [AddMonoidHom.mem_ker] at hker
    simp [hker]

/-- The uniform rotation at rate `n` has winding number `n`. -/
@[simp]
theorem winding_uniformRun (n : ℤ) : (uniformRun n).winding = n := by
  apply Int.cast_injective (α := ℝ)
  rw [(uniformRun n).winding_cast]
  simp [uniformRun]

/-- The uniform rotation at rate `n` starts at `0`. -/
@[simp]
theorem uniformRun_zero (n : ℤ) : uniformRun n 0 = 0 := by
  simp [uniformRun]

/-- Every integer is realised as the winding number of some closed run (the uniform rotation at
that rate). -/
theorem winding_surjective : Function.Surjective ClosedRun.winding :=
  fun n => ⟨uniformRun n, winding_uniformRun n⟩

/-! ### Deformation classes and the isomorphism with `(ℤ, +)` -/

/-- Two closed runs are deformable into each other if they are the endpoints of a jointly
continuous family of closed runs over the unit interval. -/
def Deformable (γ₁ γ₂ : ClosedRun) : Prop :=
  ∃ H : unitInterval → ClosedRun,
    Continuous (fun q : unitInterval × ℝ => H q.1 q.2) ∧ H 0 = γ₁ ∧ H 1 = γ₂

/-- Two closed runs are fixed-basepoint deformable if they are connected by a jointly continuous
family of closed runs over the unit interval keeping the initial value `H s 0` fixed. -/
def DeformableRel (γ₁ γ₂ : ClosedRun) : Prop :=
  ∃ H : unitInterval → ClosedRun,
    Continuous (fun q : unitInterval × ℝ => H q.1 q.2) ∧
      (∀ s, H s 0 = γ₁ 0) ∧ H 0 = γ₁ ∧ H 1 = γ₂

/-- A fixed-basepoint deformation is in particular a deformation. -/
theorem DeformableRel.toDeformable {γ₁ γ₂ : ClosedRun} (h : DeformableRel γ₁ γ₂) :
    Deformable γ₁ γ₂ := by
  rcases h with ⟨H, hH, _, h0, h1⟩
  exact ⟨H, hH, h0, h1⟩

/-- The straight-line interpolation between two closed runs with the same winding number stays
within closed runs for all `s ∈ [0, 1]`. -/
private def linearFamily (γ₁ γ₂ : ClosedRun) (hw : γ₁.winding = γ₂.winding)
    (s : unitInterval) : ClosedRun where
  toFun t := (1 - (s : ℝ)) * γ₁ t + (s : ℝ) * γ₂ t
  continuous_toFun :=
    (continuous_const.mul γ₁.continuous_toFun).add (continuous_const.mul γ₂.continuous_toFun)
  closed := by
    have hdisp : γ₁ 1 - γ₁ 0 = γ₂ 1 - γ₂ 0 := by
      rw [← γ₁.winding_cast, ← γ₂.winding_cast, hw]
    have hdiff :
        ((1 - (s : ℝ)) * γ₁ 1 + (s : ℝ) * γ₂ 1) - ((1 - (s : ℝ)) * γ₁ 0 + (s : ℝ) * γ₂ 0) =
          γ₁ 1 - γ₁ 0 := by
      linear_combination (s : ℝ) * (-hdisp)
    rw [← sub_eq_zero, ← map_sub, hdiff, map_sub, γ₁.closed, sub_self]

private theorem continuous_linearFamily (γ₁ γ₂ : ClosedRun) (hw : γ₁.winding = γ₂.winding) :
    Continuous (fun q : unitInterval × ℝ => linearFamily γ₁ γ₂ hw q.1 q.2) := by
  have hs : Continuous (fun q : unitInterval × ℝ => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun q : unitInterval × ℝ => q.2) := continuous_snd
  exact ((continuous_const.sub hs).mul (γ₁.continuous_toFun.comp ht)).add
    (hs.mul (γ₂.continuous_toFun.comp ht))

/-- Two closed runs are deformable into each other if and only if they have the same winding
number. -/
theorem deformable_iff_winding_eq (γ₁ γ₂ : ClosedRun) :
    Deformable γ₁ γ₂ ↔ γ₁.winding = γ₂.winding := by
  constructor
  · rintro ⟨H, hH, h0, h1⟩
    rw [← h0, ← h1]
    exact winding_homotopy_invariant H hH 0 1
  · intro hw
    refine ⟨linearFamily γ₁ γ₂ hw, continuous_linearFamily γ₁ γ₂ hw, ?_, ?_⟩
    · ext t
      simp [linearFamily]
    · ext t
      simp [linearFamily]

/-- Two closed runs are fixed-basepoint deformable if and only if they share their initial phase
and have the same winding number. -/
theorem deformableRel_iff_base_and_winding_eq (γ₁ γ₂ : ClosedRun) :
    DeformableRel γ₁ γ₂ ↔ γ₁ 0 = γ₂ 0 ∧ γ₁.winding = γ₂.winding := by
  constructor
  · rintro ⟨H, hH, hbase, h0, h1⟩
    refine ⟨?_, ?_⟩
    · have := hbase 1
      rw [h1] at this
      exact this.symm
    · rw [← h0, ← h1]
      exact winding_homotopy_invariant H hH 0 1
  · rintro ⟨hb, hw⟩
    refine ⟨linearFamily γ₁ γ₂ hw, continuous_linearFamily γ₁ γ₂ hw, ?_, ?_, ?_⟩
    · intro s
      change (1 - (s : ℝ)) * γ₁ 0 + (s : ℝ) * γ₂ 0 = γ₁ 0
      rw [← hb]
      ring
    · ext t
      simp [linearFamily]
    · ext t
      simp [linearFamily]

/-- Equivalence relation on closed runs given by continuous deformation. -/
def ClosedRun.deformableSetoid : Setoid ClosedRun where
  r := Deformable
  iseqv :=
    { refl := fun γ => (deformable_iff_winding_eq γ γ).mpr rfl
      symm := fun h => (deformable_iff_winding_eq _ _).mpr ((deformable_iff_winding_eq _ _).mp h).symm
      trans := fun h₁ h₂ =>
        (deformable_iff_winding_eq _ _).mpr
          (((deformable_iff_winding_eq _ _).mp h₁).trans ((deformable_iff_winding_eq _ _).mp h₂)) }

/-- Closed runs modulo continuous deformation. -/
abbrev RunClass : Type := Quotient ClosedRun.deformableSetoid

/-- The winding number lifted to deformation classes of closed runs. -/
def RunClass.winding : RunClass → ℤ :=
  Quotient.lift ClosedRun.winding fun _ _ h => (deformable_iff_winding_eq _ _).mp h

@[simp]
theorem RunClass.winding_mk (γ : ClosedRun) :
    RunClass.winding (Quotient.mk ClosedRun.deformableSetoid γ) = γ.winding :=
  rfl

/-- Addition of deformation classes induced by succession (`ClosedRun.concat`). -/
instance : Add RunClass where
  add := Quotient.lift₂ (fun γ₁ γ₂ => Quotient.mk ClosedRun.deformableSetoid (γ₁.concat γ₂))
    fun γ₁ γ₂ γ₁' γ₂' h₁ h₂ => by
      apply Quotient.sound
      change Deformable (γ₁.concat γ₂) (γ₁'.concat γ₂')
      rw [deformable_iff_winding_eq, winding_concat, winding_concat,
        (deformable_iff_winding_eq _ _).mp h₁, (deformable_iff_winding_eq _ _).mp h₂]

/-- The zero deformation class is the class of the constant run `uniformRun 0`. -/
instance : Zero RunClass where
  zero := Quotient.mk ClosedRun.deformableSetoid (uniformRun 0)

/-- Negation of deformation classes induced by reversing a closed run. -/
instance : Neg RunClass where
  neg := Quotient.lift (fun γ => Quotient.mk ClosedRun.deformableSetoid γ.reverse)
    fun γ₁ γ₂ h => by
      apply Quotient.sound
      change Deformable γ₁.reverse γ₂.reverse
      rw [deformable_iff_winding_eq, winding_reverse, winding_reverse,
        (deformable_iff_winding_eq _ _).mp h]

private theorem RunClass.winding_injective : Function.Injective RunClass.winding := by
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun γ₁ γ₂ h => ?_) hab
  apply Quotient.sound
  exact (deformable_iff_winding_eq γ₁ γ₂).mpr h

private theorem RunClass.winding_add (a b : RunClass) :
    RunClass.winding (a + b) = RunClass.winding a + RunClass.winding b :=
  Quotient.inductionOn₂ a b fun γ₁ γ₂ => winding_concat γ₁ γ₂

private theorem RunClass.winding_zero : RunClass.winding 0 = 0 :=
  winding_uniformRun 0

private theorem RunClass.winding_neg (a : RunClass) :
    RunClass.winding (-a) = -RunClass.winding a :=
  Quotient.inductionOn a fun γ => winding_reverse γ

/-- Deformation classes of closed runs form an additive commutative group under succession. -/
instance : AddCommGroup RunClass :=
  { (inferInstance : Add RunClass), (inferInstance : Zero RunClass),
      (inferInstance : Neg RunClass) with
    add_assoc := fun a b c => RunClass.winding_injective (by
      simp only [RunClass.winding_add, add_assoc])
    zero_add := fun a => RunClass.winding_injective (by
      simp only [RunClass.winding_add, RunClass.winding_zero, zero_add])
    add_zero := fun a => RunClass.winding_injective (by
      simp only [RunClass.winding_add, RunClass.winding_zero, add_zero])
    add_comm := fun a b => RunClass.winding_injective (by
      simp only [RunClass.winding_add, add_comm])
    neg_add_cancel := fun a => RunClass.winding_injective (by
      simp only [RunClass.winding_add, RunClass.winding_neg, RunClass.winding_zero,
        neg_add_cancel])
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Closed runs modulo deformation, with succession as addition, form a group isomorphic to
`(ℤ, +)`. -/
def windingEquiv : RunClass ≃+ ℤ where
  toFun := RunClass.winding
  invFun n := Quotient.mk ClosedRun.deformableSetoid (uniformRun n)
  left_inv a := RunClass.winding_injective (by simp)
  right_inv n := winding_uniformRun n
  map_add' := RunClass.winding_add

@[simp]
theorem windingEquiv_mk (γ : ClosedRun) :
    windingEquiv (Quotient.mk ClosedRun.deformableSetoid γ) = γ.winding :=
  rfl

/-! ### Circle oscillator maps, degree, multiplication, and prime irreducibility -/

/-- A circle oscillator map is a continuous lift `F : ℝ → ℝ` that descends to `AddCircle (1 : ℝ)`,
meaning `proj (F (x + 1)) = proj (F x)` for every `x : ℝ`. -/
structure CircleMap where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  descends : ∀ x : ℝ, proj (toFun (x + 1)) = proj (toFun x)

instance : CoeFun CircleMap (fun _ => ℝ → ℝ) := ⟨CircleMap.toFun⟩

@[ext]
theorem CircleMap.ext {F G : CircleMap} (h : ∀ x, F x = G x) : F = G := by
  cases F
  cases G
  congr
  exact funext h

/-- The one-turn displacement `F (x + 1) - F x` of a circle oscillator map lies in `proj.ker`. -/
theorem CircleMap.step_mem_ker (F : CircleMap) (x : ℝ) : F (x + 1) - F x ∈ proj.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, F.descends x, sub_self]

/-- Because `ℝ` is connected and `proj.ker` is discrete, the one-turn displacement
`F (x + 1) - F x` of a continuous circle oscillator map is constant in `x`. -/
theorem CircleMap.step_const (F : CircleMap) (x : ℝ) : F (x + 1) - F x = F 1 - F 0 := by
  let s : ℝ → proj.ker := fun t => ⟨F (t + 1) - F t, F.step_mem_ker t⟩
  have hs : Continuous s :=
    Continuous.subtype_mk
      ((F.continuous_toFun.comp (continuous_id.add continuous_const)).sub F.continuous_toFun) _
  have hconst := congrArg Subtype.val (hs.isConst_of_preconnectedSpace x 0)
  simpa [s] using hconst

/-- The degree of a circle oscillator map as an element of `proj.ker`. -/
def CircleMap.degreeKer (F : CircleMap) : proj.ker :=
  ⟨F 1 - F 0, by simpa using F.step_mem_ker 0⟩

/-- The integer degree of a circle oscillator map, obtained by identifying `proj.ker` with `ℤ`. -/
def CircleMap.degree (F : CircleMap) : ℤ :=
  kerProjEquivInt F.degreeKer

/-- Casting `F.degree` to `ℝ` gives the constant one-turn displacement `F 1 - F 0`. -/
theorem CircleMap.degree_cast (F : CircleMap) : (F.degree : ℝ) = F 1 - F 0 := by
  simp [CircleMap.degree, CircleMap.degreeKer]

/-- Shifting the input of `F` by `1` advances the output by `F.degree`. -/
theorem CircleMap.map_add_one (F : CircleMap) (x : ℝ) : F (x + 1) = F x + (F.degree : ℝ) := by
  have h := F.step_const x
  rw [← F.degree_cast] at h
  linarith

/-- Shifting the input of `F` by an integer `k : ℤ` advances the output by `k * F.degree`. -/
theorem CircleMap.map_add_int (F : CircleMap) (x : ℝ) (k : ℤ) :
    F (x + (k : ℝ)) = F x + (k : ℝ) * (F.degree : ℝ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have h1 : x + ((n : ℝ) + 1) = (x + (n : ℝ)) + 1 := by ring
    rw [h1, F.map_add_one, ih]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h1 : x + (-(n : ℝ) - 1) + 1 = x + (-(n : ℝ)) := by ring
    have hstep := F.map_add_one (x + (-(n : ℝ) - 1))
    rw [h1, ih] at hstep
    linarith

/-- Every `CircleMap` descends to a well-defined continuous self-map of `AddCircle (1 : ℝ)`. -/
def CircleMap.toAddCircleFun (F : CircleMap) : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
  Quotient.lift (fun x : ℝ => proj (F x)) fun a b hab => by
    have hsub : -a + b ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.leftRel_apply).mp hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    have hb : b = a + (k : ℝ) := by
      have hk' : (k : ℝ) = -a + b := by simpa using hk
      linarith
    have hF : F b = F a + ((k * F.degree : ℤ) : ℝ) := by
      rw [hb, F.map_add_int a k]
      push_cast
      ring
    have hker : ((k * F.degree : ℤ) : ℝ) ∈ proj.ker := intCast_mem_ker_proj (k * F.degree)
    rw [AddMonoidHom.mem_ker] at hker
    rw [hF, map_add, hker, add_zero]

/-- `F.toAddCircleFun` satisfies `F.toAddCircleFun (proj x) = proj (F x)`. -/
@[simp]
theorem CircleMap.toAddCircleFun_proj (F : CircleMap) (x : ℝ) :
    F.toAddCircleFun (proj x) = proj (F x) :=
  rfl

/-- The descended circle map `F.toAddCircleFun : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)` is
continuous. -/
theorem CircleMap.continuous_toAddCircleFun (F : CircleMap) : Continuous F.toAddCircleFun :=
  continuous_quot_lift _ (continuous_proj.comp F.continuous_toFun)

/-- Driving one circle oscillator through another: composition of circle oscillator maps. -/
def CircleMap.comp (F G : CircleMap) : CircleMap where
  toFun x := F (G x)
  continuous_toFun := F.continuous_toFun.comp G.continuous_toFun
  descends x := by
    rw [G.map_add_one x, F.map_add_int (G x) G.degree]
    have hmul : (G.degree : ℝ) * (F.degree : ℝ) = ((G.degree * F.degree : ℤ) : ℝ) := by
      push_cast
      rfl
    have hker : ((G.degree * F.degree : ℤ) : ℝ) ∈ proj.ker :=
      intCast_mem_ker_proj (G.degree * F.degree)
    rw [AddMonoidHom.mem_ker] at hker
    rw [hmul, map_add, hker, add_zero]

@[simp]
theorem CircleMap.comp_apply (F G : CircleMap) (x : ℝ) : (F.comp G) x = F (G x) :=
  rfl

/-- The degree of a composition of circle oscillator maps is the product of their degrees. -/
theorem degree_comp (F G : CircleMap) : (F.comp G).degree = F.degree * G.degree := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [(F.comp G).degree_cast, CircleMap.comp_apply, CircleMap.comp_apply]
  have hG1 : G 1 = G 0 + (G.degree : ℝ) := by simpa using G.map_add_one 0
  rw [hG1, F.map_add_int (G 0) G.degree]
  ring

/-- Pushing a closed run forward through a circle oscillator map yields a closed run. -/
def CircleMap.mapRun (F : CircleMap) (γ : ClosedRun) : ClosedRun where
  toFun t := F (γ t)
  continuous_toFun := F.continuous_toFun.comp γ.continuous_toFun
  closed := by
    have h1 : γ 1 = γ 0 + (γ.winding : ℝ) := by linarith [γ.winding_cast]
    rw [h1, F.map_add_int (γ 0) γ.winding]
    have hker : ((γ.winding * F.degree : ℤ) : ℝ) ∈ proj.ker :=
      intCast_mem_ker_proj (γ.winding * F.degree)
    rw [AddMonoidHom.mem_ker] at hker
    have hmul : (γ.winding : ℝ) * (F.degree : ℝ) = ((γ.winding * F.degree : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hmul, map_add, hker, add_zero]

/-- Pushing a closed run through a circle oscillator map multiplies its turn count by the map's
degree. -/
theorem winding_mapRun (F : CircleMap) (γ : ClosedRun) :
    (F.mapRun γ).winding = F.degree * γ.winding := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [(F.mapRun γ).winding_cast]
  have h1 : γ 1 = γ 0 + (γ.winding : ℝ) := by linarith [γ.winding_cast]
  change F (γ 1) - F (γ 0) = (F.degree : ℝ) * (γ.winding : ℝ)
  rw [h1, F.map_add_int (γ 0) γ.winding]
  ring

/-- The uniform rotation of degree `n : ℤ`, lifting `x ↦ n * x` on the circle. -/
def uniformMap (n : ℤ) : CircleMap where
  toFun x := (n : ℝ) * x
  continuous_toFun := continuous_const.mul continuous_id
  descends x := by
    have h : (n : ℝ) * (x + 1) - (n : ℝ) * x = (n : ℝ) := by ring
    have hker : (n : ℝ) ∈ proj.ker := intCast_mem_ker_proj n
    rw [AddMonoidHom.mem_ker] at hker
    rw [← sub_eq_zero, ← map_sub, h, hker]

@[simp]
theorem uniformMap_apply (n : ℤ) (x : ℝ) : uniformMap n x = (n : ℝ) * x :=
  rfl

/-- The uniform rotation `x ↦ n * x` has degree `n`. -/
@[simp]
theorem degree_uniformMap (n : ℤ) : (uniformMap n).degree = n := by
  apply Int.cast_injective (α := ℝ)
  rw [(uniformMap n).degree_cast]
  simp [uniformMap]

/-- Composing uniform rotations multiplies their rates. -/
theorem uniformMap_comp (m n : ℤ) : (uniformMap m).comp (uniformMap n) = uniformMap (m * n) := by
  ext x
  simp [uniformMap, mul_assoc]

/-- Every integer product `m * n` is realised as the degree of composing the uniform rotations
`x ↦ m * x` and `x ↦ n * x`. -/
theorem degree_mul_realised (m n : ℤ) : ((uniformMap m).comp (uniformMap n)).degree = m * n := by
  rw [degree_comp, degree_uniformMap, degree_uniformMap]

/-- An integer has prime `natAbs` if and only if it is `+p` or `-p` for a natural prime `p`. -/
theorem natAbs_prime_iff_eq_pos_or_neg_prime (d : ℤ) :
    d.natAbs.Prime ↔ ∃ p : ℕ, p.Prime ∧ (d = (p : ℤ) ∨ d = -(p : ℤ)) := by
  constructor
  · intro hp
    refine ⟨d.natAbs, hp, ?_⟩
    rcases Int.natAbs_eq d with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · rintro ⟨p, hp, rfl | rfl⟩ <;> simpa using hp

/-- For any integer degree `d` with `1 < |d|`, `|d|` is prime if and only if no composition of two
circle oscillator maps has degree `d` unless one of the factors has degree `±1`. -/
theorem prime_degree_irreducible (d : ℤ) (hd : 1 < |d|) :
    d.natAbs.Prime ↔
      ∀ G H : CircleMap, (G.comp H).degree = d → |G.degree| = 1 ∨ |H.degree| = 1 := by
  rw [Int.abs_eq_natAbs] at hd
  have hd_gt : 2 ≤ d.natAbs := by omega
  constructor
  · intro hp G H hGH
    rw [degree_comp] at hGH
    have hmul : G.degree.natAbs * H.degree.natAbs = d.natAbs := by
      rw [← Int.natAbs_mul, hGH]
    rcases hp.eq_one_or_self_of_dvd G.degree.natAbs ⟨H.degree.natAbs, hmul.symm⟩ with hG | hG
    · left
      rw [Int.abs_eq_natAbs, hG]
      rfl
    · right
      have hH : H.degree.natAbs = 1 := by
        have hpos : 0 < d.natAbs := hp.pos
        rw [hG] at hmul
        nlinarith
      rw [Int.abs_eq_natAbs, hH]
      rfl
  · intro hirr
    rw [Nat.prime_def]
    refine ⟨hd_gt, fun a ha => ?_⟩
    obtain ⟨b, hb⟩ := ha
    let sgn : ℤ := if 0 ≤ d then 1 else -1
    have hsgn_abs : |sgn| = 1 := by
      dsimp [sgn]
      split_ifs <;> norm_num
    have hd_eq : (sgn * (a : ℤ)) * (b : ℤ) = d := by
      have hab : ((a : ℤ) * (b : ℤ)) = (d.natAbs : ℤ) := by exact_mod_cast hb.symm
      dsimp [sgn]
      split_ifs with hnonneg
      · have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hnonneg
        linarith
      · have hneg : d ≤ 0 := le_of_not_ge hnonneg
        have : (d.natAbs : ℤ) = -d := by omega
        linarith
    have hstep := hirr (uniformMap (sgn * (a : ℤ))) (uniformMap (b : ℤ)) (by
      rw [degree_mul_realised, hd_eq])
    rw [degree_uniformMap, degree_uniformMap] at hstep
    rcases hstep with ha1 | hb1
    · left
      have ha1' : |(a : ℤ)| = 1 := by
        rw [abs_mul, hsgn_abs, one_mul] at ha1
        exact ha1
      rw [Int.abs_eq_natAbs, Int.natAbs_natCast] at ha1'
      omega
    · right
      rw [Int.abs_eq_natAbs, Int.natAbs_natCast] at hb1
      have hb1' : b = 1 := by omega
      rw [hb1', mul_one] at hb
      exact hb.symm

/-- A circle oscillator map whose degree is `±` a prime cannot be written as a composition of two
circle oscillator maps unless one factor has degree `±1`. -/
theorem CircleMap.no_nontrivial_comp_of_prime_degree (F : CircleMap) (hF : F.degree.natAbs.Prime)
    (G H : CircleMap) (hcomp : F = G.comp H) : |G.degree| = 1 ∨ |H.degree| = 1 := by
  have hd : 1 < |F.degree| := by
    rw [Int.abs_eq_natAbs]
    have := hF.one_lt
    omega
  exact (prime_degree_irreducible F.degree hd).mp hF G H (by rw [← hcomp])

/-- Among uniform rotations `x ↦ d * x`, those with `1 < |d|` that cannot be factored into two
circle maps without a degree-`±1` factor are precisely those whose degree is `±` a prime. -/
theorem uniformMap_irreducible_iff_prime (d : ℤ) :
    (1 < |d| ∧ ∀ G H : CircleMap, uniformMap d = G.comp H → |G.degree| = 1 ∨ |H.degree| = 1) ↔
      d.natAbs.Prime := by
  constructor
  · rintro ⟨hd, hirr⟩
    refine (prime_degree_irreducible d hd).mpr ?_
    intro G H hGH
    rw [degree_comp] at hGH
    have hcomp : uniformMap d = (uniformMap G.degree).comp (uniformMap H.degree) := by
      rw [uniformMap_comp, hGH]
    simpa [degree_uniformMap] using hirr (uniformMap G.degree) (uniformMap H.degree) hcomp
  · intro hp
    have hd : 1 < |d| := by
      rw [Int.abs_eq_natAbs]
      have := hp.one_lt
      omega
    refine ⟨hd, fun G H hcomp => ?_⟩
    exact (prime_degree_irreducible d hd).mp hp G H (by
      rw [← hcomp, degree_uniformMap])

/-! ### Uniqueness of counting -/

/-- Any real-valued functional on closed runs that is invariant under fixed-basepoint deformation
and additive under succession is a unique real multiple of the winding number. -/
theorem forced_count (c : ClosedRun → ℝ)
    (hdef : ∀ γ₁ γ₂ : ClosedRun, DeformableRel γ₁ γ₂ → c γ₁ = c γ₂)
    (hadd : ∀ γ₁ γ₂ : ClosedRun, c (γ₁.concat γ₂) = c γ₁ + c γ₂) :
    ∃! lam : ℝ, ∀ γ : ClosedRun, c γ = lam * (γ.winding : ℝ) := by
  have hshift : ∀ γ : ClosedRun, c (uniformRun 0) + c γ = c (uniformRun γ.winding) := by
    intro γ
    rw [← hadd (uniformRun 0) γ]
    refine hdef ((uniformRun 0).concat γ) (uniformRun γ.winding) ?_
    rw [deformableRel_iff_base_and_winding_eq]
    simp [winding_concat]
  have hc0 : c (uniformRun 0) = 0 := by
    have h := hshift (uniformRun 0)
    rw [winding_uniformRun] at h
    linarith
  have hval : ∀ γ : ClosedRun, c γ = c (uniformRun γ.winding) := by
    intro γ
    have h := hshift γ
    rw [hc0, zero_add] at h
    exact h
  let g : ℤ →+ ℝ :=
    { toFun := fun n => c (uniformRun n)
      map_zero' := hc0
      map_add' := fun m n => by
        have hrel : DeformableRel ((uniformRun m).concat (uniformRun n)) (uniformRun (m + n)) := by
          rw [deformableRel_iff_base_and_winding_eq]
          simp [winding_concat]
        rw [← hdef _ _ hrel, hadd] }
  refine ⟨g 1, ?_, ?_⟩
  · intro γ
    rw [hval γ]
    have hmul : g γ.winding = (γ.winding : ℝ) * g 1 := by
      have h1 : g (γ.winding • (1 : ℤ)) = γ.winding • g 1 := map_zsmul g γ.winding (1 : ℤ)
      simpa [zsmul_eq_mul] using h1
    change g γ.winding = g 1 * (γ.winding : ℝ)
    rw [hmul, mul_comm]
  · intro lam hlam
    have h1 := hlam (uniformRun 1)
    rw [winding_uniformRun] at h1
    change c (uniformRun 1) = lam * ((1 : ℤ) : ℝ) at h1
    simpa [g] using h1.symm

/-- Corollary of `forced_count`: any functional invariant under free deformation and additive under
succession is a unique real multiple of the winding number. -/
theorem forced_count_of_deformable (c : ClosedRun → ℝ)
    (hdef : ∀ γ₁ γ₂ : ClosedRun, Deformable γ₁ γ₂ → c γ₁ = c γ₂)
    (hadd : ∀ γ₁ γ₂ : ClosedRun, c (γ₁.concat γ₂) = c γ₁ + c γ₂) :
    ∃! lam : ℝ, ∀ γ : ClosedRun, c γ = lam * (γ.winding : ℝ) :=
  forced_count c (fun _ _ h => hdef _ _ h.toDeformable) hadd

/-! ### Audit of all theorem dependencies -/

#print axioms proj_apply
#print axioms continuous_proj
#print axioms proj_ker_eq_zmultiples
#print axioms ker_proj_eq_range_intCast
#print axioms intCast_mem_ker_proj
#print axioms coe_kerProjEquivInt_symm
#print axioms coe_kerProjEquivInt
#print axioms kerProjEquivInt_intCast
#print axioms ClosedRun.ext
#print axioms ClosedRun.winding_cast
#print axioms ClosedRun.winding_eq_addCircle_windingNumber
#print axioms winding_mem_int
#print axioms ClosedRun.concat_zero
#print axioms ClosedRun.concat_one
#print axioms winding_concat
#print axioms winding_reverse
#print axioms winding_homotopy_invariant
#print axioms winding_uniformRun
#print axioms uniformRun_zero
#print axioms winding_surjective
#print axioms DeformableRel.toDeformable
#print axioms continuous_linearFamily
#print axioms deformable_iff_winding_eq
#print axioms deformableRel_iff_base_and_winding_eq
#print axioms RunClass.winding_mk
#print axioms RunClass.winding_injective
#print axioms RunClass.winding_add
#print axioms RunClass.winding_zero
#print axioms RunClass.winding_neg
#print axioms windingEquiv_mk
#print axioms CircleMap.ext
#print axioms CircleMap.step_mem_ker
#print axioms CircleMap.step_const
#print axioms CircleMap.degree_cast
#print axioms CircleMap.map_add_one
#print axioms CircleMap.map_add_int
#print axioms CircleMap.toAddCircleFun_proj
#print axioms CircleMap.continuous_toAddCircleFun
#print axioms CircleMap.comp_apply
#print axioms degree_comp
#print axioms winding_mapRun
#print axioms uniformMap_apply
#print axioms degree_uniformMap
#print axioms uniformMap_comp
#print axioms degree_mul_realised
#print axioms natAbs_prime_iff_eq_pos_or_neg_prime
#print axioms prime_degree_irreducible
#print axioms CircleMap.no_nontrivial_comp_of_prime_degree
#print axioms uniformMap_irreducible_iff_prime
#print axioms forced_count
#print axioms forced_count_of_deformable

end

end Unification.WindingNumbers
