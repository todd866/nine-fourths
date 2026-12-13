import Unification.RegistrationSpine.ProbeQuotient

/-!
# One four-number reading versus an overlapping family

One common nonzero reference lets a countable family of two-mode
intensity experiments recover a coherent amplitude assignment up to
global phase. Every finite subfamily has exact ambiguities.
-/
namespace Unification.RegistrationSpine.ProbeFamily
open DetectorCone RecordCone ProbeQuotient Complex
open scoped ComplexConjugate
noncomputable section

def view (x : Whole) (n : ℕ) := fields (x 0) (x (n+1))

def SamePhase (x y : Whole) : Prop :=
  ∃ c : ℂ, normSq c = 1 ∧ ∀ i, y i = c * x i

theorem measured (x z : Whole) (n : ℕ) :
    DetectorCone.read (view x n) (window n z).1 (window n z).2 =
      normSq (x 0*z 0 + x (n+1)*z (n+1)) :=
  evaluation _ _ _ _

theorem single (x : Whole) (n : ℕ) : gap (view x n) = 0 := by
  obtain ⟨a,b,d,e⟩ := is_single (x 0) (x (n+1))
  rw [view,e,pulse_gap]

theorem data_iff (a b c d : ℂ) : fields a b = fields c d ↔
    normSq a = normSq c ∧ normSq b = normSq d ∧ conj a * b = conj c * d := by
  constructor
  · intro eq
    have h (i : Fin 4) := congrFun eq i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [fields] at h0 h1 h2 h3
    refine ⟨by linarith,by linarith,Complex.ext ?_ ?_⟩
    · simp
      linarith
    · simp
      linarith
  rintro ⟨ha,hb,h⟩
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp at r i
  funext j
  fin_cases j <;> simp [fields,ha,hb] <;> linarith

theorem rotate (x y : Whole) (h : SamePhase x y) : view x = view y := by
  obtain ⟨c,hc,r⟩ := h
  funext n
  rw [view,view,data_iff,r 0,r (n+1)]
  have unit : c * conj c = 1 := by rw [mul_conj,hc]; simp
  refine ⟨by rw [normSq_mul,hc,one_mul],by rw [normSq_mul,hc,one_mul],?_⟩
  rw [map_mul]
  calc
    _ = c * conj c * (conj (x 0) * x (n+1)) := by rw [unit,one_mul]
    _ = _ := by ring

theorem all_iff {x y : Whole} (hx : x 0 ≠ 0) :
    view x = view y ↔ SamePhase x y := by
  refine ⟨fun eq => ?_,rotate x y⟩
  have h (n : ℕ) := (data_iff _ _ _ _).mp (congrFun eq n)
  have a := (h 0).1
  have nz : normSq (x 0) ≠ 0 := mt normSq_eq_zero.mp hx
  refine ⟨y 0 / x 0,by rw [normSq_div,← a,div_self nz],?_⟩
  intro i
  cases i with
  | zero => exact (div_mul_cancel₀ _ hx).symm
  | succ i =>
    have hy : y 0 ≠ 0 := fun e => nz (a.trans (normSq_eq_zero.mpr e))
    apply mul_left_cancel₀ (show conj (y 0) ≠ 0 by simpa)
    rw [← (h i).2.2]
    field_simp
    have u : x 0 * conj (x 0) = y 0 * conj (y 0) := by rw [mul_conj,mul_conj,a]
    linear_combination (x (i+1)) * u

/-- A finite set of readouts cannot even distinguish all preparations
with a fixed reference, even in exact arithmetic. -/
theorem finite_misses (s : Finset ℕ) (x : Whole) (hx : x 0 ≠ 0) :
    ∃ y, y 0 = x 0 ∧ (∀ i ∈ s, view x i = view y i) ∧ ¬ SamePhase x y := by
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset s
  let y := Function.update x (n+1) (x (n+1)+1)
  have e : y 0 = x 0 := by simp [y]
  refine ⟨y,e,?_,?_⟩
  · intro i hi
    have ne : i ≠ n := by rintro rfl; exact hn hi
    simp [view,y,ne]
  rintro ⟨c,_,hc⟩
  have unit : c = 1 := mul_right_cancel₀ hx (by rw [← hc 0,e,one_mul])
  have bad := hc (n+1)
  simp [unit,y] at bad

theorem dark_reference : ∃ x y : Whole, x 0 = 0 ∧ view x = view y ∧ ¬ SamePhase x y := by
  let x : Whole := fun i => if i = 0 then 0 else 1
  let y : Whole := fun i => if i = 2 then -1 else x i
  refine ⟨x,y,rfl,?_,?_⟩
  · funext n
    rw [view,view,data_iff]
    by_cases hn : n+1 = 2 <;> simp [x,y,hn]
  rintro ⟨c,_,h⟩
  have a := h 1
  have b := h 2
  norm_num [x,y] at a b
  rw [← a] at b
  norm_num at b

end
end Unification.RegistrationSpine.ProbeFamily
#print axioms Unification.RegistrationSpine.ProbeFamily.measured
#print axioms Unification.RegistrationSpine.ProbeFamily.single
#print axioms Unification.RegistrationSpine.ProbeFamily.data_iff
#print axioms Unification.RegistrationSpine.ProbeFamily.rotate
#print axioms Unification.RegistrationSpine.ProbeFamily.all_iff
#print axioms Unification.RegistrationSpine.ProbeFamily.finite_misses
#print axioms Unification.RegistrationSpine.ProbeFamily.dark_reference
