import Unification.RegistrationSpine.SmallSignal
import Unification.RegistrationSpine.HorizonTests

/-!
# A parity criterion for the measured interval

Nodes can be an arbitrary type. A link certifies a minimum unsigned
overlap. Its length counts comparisons, with no duration or distance
assigned. We ask which choices of four channels recover the interval
already obtained from additive pulse records.
-/
namespace Unification.RegistrationSpine.PhaseBalance
open RecordCone RecordTests Orientation SmallSignal Real Jacobson
noncomputable section

variable {I : Type*}

/-- A finite chain of measured minima in a phase assignment. -/
def Chain (p : I → ℝ) : ℕ → I → I → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, Chain p n i k ∧ RelationOnly.pair (p k) (p j) = 1/2

theorem flip {a b : ℝ} (h : RelationOnly.pair a b = 1/2) :
    sin b = -sin a := by
  have e : cos (b-a) = -1 ∧ sin (b-a) = 0 := opposite ⟨a,b,h⟩
  calc
    sin b = sin ((b-a)+a) := by rw [sub_add_cancel]
    _ = -sin a := by rw [sin_add,e.1,e.2]; ring

theorem transport {p : I → ℝ} {n : ℕ} {i j : I} (h : Chain p n i j) :
    sin (p j) = (-1:ℝ)^n * sin (p i) := by
  induction n generalizing j with
  | zero =>
    change i = j at h
    simp [h]
  | succ n ih =>
    obtain ⟨k,hk,e⟩ := h
    rw [flip e,ih hk,pow_succ]
    ring

/-- Three opposite gains suffice, whatever their common magnitude. -/
def Calibrated (q : V) := ∀ i : Fin 4, i ≠ 0 → sin (q i) = -sin (q 0)

theorem signature {q : V} (h : Calibrated q) (x y : V) :
    tangent q x y = -sin (q 0) * mix x y := by
  simp only [tangent,Fin.sum_univ_four,mix,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  ring

theorem diagonal_gap {q : V} (h : Calibrated q) (x : V) :
    diagonal q x = -sin (q 0) * gap x := by
  rw [diagonal,signature h]
  simp only [mix,gap,sq]

theorem test (q : V) (i : Fin 4) (hi : i ≠ 0) :
    diagonal q (axis i 1) = -sin (q 0) - sin (q i) := by
  fin_cases i <;> norm_num [diagonal,tangent,Fin.sum_univ_four,axis,basisVec,Pi.single_apply] at * <;> ring

theorem three_iff (q : V) :
    (∀ i : Fin 4, i ≠ 0 → diagonal q (axis i 1) = 0) ↔
    ∀ x, diagonal q x = -sin (q 0) * gap x := by
  constructor
  · intro h
    apply diagonal_gap
    intro i hi
    have e := h i hi
    rw [test q i hi] at e
    linarith
  intro h i hi
  rw [h,(((nine_boundary 0).1 i hi).1).2,mul_zero]

/-- The read channels need not be distinct nodes. The hypothesis says
which paths have been certified. An even path is a falsifier whenever
the local gain of the reference is nonzero. -/
theorem parity_iff {p : I → ℝ} {j : Fin 4 → I} {n : Fin 4 → ℕ}
    (paths : ∀ i, i ≠ 0 → Chain p (n i) (j 0) (j i))
    (live : sin (p (j 0)) ≠ 0) :
    (∀ x, diagonal (p ∘ j) x = -sin (p (j 0)) * gap x) ↔
    ∀ i, i ≠ 0 → Odd (n i) := by
  change (∀ x, diagonal (p ∘ j) x = -sin ((p ∘ j) 0) * gap x) ↔ _
  rw [← three_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [test _ _ hi,Function.comp_apply,Function.comp_apply,transport (paths i hi)]
  rw [← neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℝ) ≠ 1)]
  constructor
  · intro e
    apply mul_right_cancel₀ live
    linarith
  · intro e
    rw [e]
    ring

/-- Three minimum overlaps are sufficient. They are not needed for the
test equivalence, which only depends on the sensitivities. -/
theorem star {q : V}
    (h : ∀ i : Fin 4, i ≠ 0 → RelationOnly.pair (q 0) (q i) = 1/2) : Calibrated q :=
  fun i hi => flip (h i hi)

theorem brackets {q k : V} {lo hi : ℝ} (h : Calibrated q) (b : Brackets k lo hi) :
    diagonal q k = diagonal q (balanced 1) * (lo*hi) := by
  rw [diagonal_gap h,gain,(bracket_interval b).2]

theorem order {q : V} (h : Calibrated q) (live : 0 < -sin (q 0)) (x y : V) :
    Before x y ↔ x 0 ≤ y 0 ∧ 0 ≤ diagonal q (y-x) := by
  rw [Before,generated_iff,Pi.sub_apply,sub_nonneg,diagonal_gap h,
    mul_nonneg_iff_of_pos_left live]

/-- Geometry and identification of a signed response with the horizon
defect are additional inputs. This implication does not supply them. -/
theorem conditional_field {M : Type*} (F : SpacetimeHorizonField M 4)
    (u v : M → Axis) (rank : ∀ x, 0 < det (crossRead (u x) (v x)))
    (q : M → V) (h : ∀ x, Calibrated (q x))
    (link : ∀ x, HorizonTests.Matches (u x) (v x) (F.horizon x) (diagonal (q x))) :
    ∃ Λ : ℝ, ∀ x, F.R x - ((1/2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix 4 +
      Λ • minkowskiMatrix 4 = (8 * π * newtonG F.ħ F.η) • F.T x := by
  apply (HorizonTests.einstein_iff_record_law F u v rank (fun x => diagonal (q x))
    (fun x => SmallSignal.continuous _) (fun x => pairwise _) link).mpr
  exact fun x _ _ _ b => brackets (h x) b

end
end Unification.RegistrationSpine.PhaseBalance
#print axioms Unification.RegistrationSpine.PhaseBalance.flip
#print axioms Unification.RegistrationSpine.PhaseBalance.transport
#print axioms Unification.RegistrationSpine.PhaseBalance.signature
#print axioms Unification.RegistrationSpine.PhaseBalance.diagonal_gap
#print axioms Unification.RegistrationSpine.PhaseBalance.test
#print axioms Unification.RegistrationSpine.PhaseBalance.three_iff
#print axioms Unification.RegistrationSpine.PhaseBalance.parity_iff
#print axioms Unification.RegistrationSpine.PhaseBalance.star
#print axioms Unification.RegistrationSpine.PhaseBalance.brackets
#print axioms Unification.RegistrationSpine.PhaseBalance.order
#print axioms Unification.RegistrationSpine.PhaseBalance.conditional_field
