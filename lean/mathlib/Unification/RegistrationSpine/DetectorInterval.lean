import Unification.RegistrationSpine.DetectorWidth
import Unification.RegistrationSpine.Composition

/-!
# A blindness criterion for the local interval

The existence criterion uses no continuity. Uniqueness up to scale
uses continuity of the response on tables of signed differences.
-/
namespace Unification.RegistrationSpine.DetectorInterval
open DetectorSelection DetectorCone DetectorWidth RecordCone RecordTests
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

include e in
theorem one_blind (p : Pulse E) : Blind (intensity p) := by
  let a := p (e.symm (1,0))
  let b := p (e.symm (0,1))
  by_cases h : a = 0
  · refine ⟨e.symm (1,0),?_,Complex.normSq_eq_zero.mpr h⟩
    simp
  refine ⟨e.symm (b,-a),?_,Complex.normSq_eq_zero.mpr ?_⟩
  · simp [h]
  · rw [expand e p,e.apply_symm_apply]
    change a*b+b*(-a) = 0
    ring

theorem blind_zero {x : V} (hx : Generated x) (h : Blind (table e x)) : gap x = 0 := by
  obtain ⟨z,nz,hz⟩ := h
  obtain ⟨a,b,d,r,eq,_⟩ := factor x (forward hx).1 (forward hx).2
  rw [eq,map_add,pulse_table,pulse_table,Pi.add_apply] at hz
  have kill {p q : Pulse E} (zero : intensity p z + intensity q z = 0) :
      p z = 0 ∧ q z = 0 := by
    have a' := Complex.normSq_nonneg (p z)
    have b' := Complex.normSq_nonneg (q z)
    unfold intensity at zero
    exact ⟨Complex.normSq_eq_zero.mp (by linarith),Complex.normSq_eq_zero.mp (by linarith)⟩
  obtain ⟨u,v⟩ := kill hz
  have degeneracy : a = 0 ∨ r = 0 := by
    by_cases hr : r = 0
    · exact Or.inr hr
    have w : (e z).2 = 0 := by
      have rne : (⟨r,0⟩ : ℂ) ≠ 0 := fun c => hr (congrArg Complex.re c)
      simpa [amplitude,rne] using v
    have ne : (e z).1 ≠ 0 := by
      intro eq0
      apply nz
      apply e.injective
      rw [map_zero]
      exact Prod.ext eq0 w
    exact Or.inl (by simpa [amplitude,w,ne] using u)
  rw [eq]
  rcases degeneracy with h|h <;> simp [pulse,gap,h] <;> ring

theorem blind_iff {x : V} (hx : Generated x) : Blind (table e x) ↔ gap x = 0 := by
  refine ⟨blind_zero e hx,fun h => ?_⟩
  obtain ⟨a,b,d,rfl⟩ := (single_iff x).mpr ⟨(forward hx).1,h⟩
  rw [pulse_table]
  exact one_blind e _

def response (r : E → ℝ) := gap (extract e r)

theorem response_admissible : Admissible (response e) := by
  refine ⟨one_blind e,?_,?_,?_⟩
  · intro r hr h
    obtain ⟨x,hx,rfl⟩ := represents e hr
    rw [response,recover]
    exact blind_zero e hx h
  · intro x y z
    simp only [response,map_add,gap,Pi.add_apply]
    ring
  · have h : Generated (balanced 1) := by
      rw [balanced_realized (by norm_num : (0:ℝ) ≤ 1)]
      exact .add (.one _ _ _) (.one _ _ _)
    refine ⟨_,builds e h,?_⟩
    rw [response,recover]
    norm_num [gap,balanced]

theorem response_continuous : Continuous (response e) := by
  have h := continuous_extract e
  unfold response gap
  fun_prop

/-- The criterion is two-sided and allows an arbitrary initial probe space. -/
theorem selection_iff :
    (∃ F : (E → ℝ) → ℝ, Admissible F) ↔ Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) := by
  constructor
  · rintro ⟨_,h⟩
    exact two_modes h
  rintro ⟨c⟩
  exact ⟨_,response_admissible c⟩

variable {F : (E → ℝ) → ℝ}

/-- The interval form is forced on all signed tables, including
differences of physical records. -/
theorem unique (h : Admissible F) (c : Continuous F) (x : V) :
    F (table e x) = F (table e (balanced 1)) * gap x := by
  let g := F ∘ table e
  have cg : Continuous g := c.comp (continuous_table e)
  have law : Composition.Pairwise g := by
    intro a b d
    simp only [g,Function.comp_apply,map_add]
    exact h.law _ _ _
  have single : ∀ v : V, 0 < v 0 ∧ gap v = 0 → g v = 0 := by
    intro v hv
    have built := (generated_iff v).mpr ⟨hv.1.le,hv.2.ge⟩
    exact h.silent _ (builds e built) ((blind_iff e built).mpr hv.2)
  have repeatZero (v : V) (hv : 0 < v 0 ∧ gap v = 0) : g (v+v) = 0 := by
    refine single _ ⟨add_pos hv.1 hv.1,?_⟩
    have a : gap (v+v) = 4*gap v := by simp only [gap,Pi.add_apply]; ring
    rw [a,hv.2,mul_zero]
  have base := nine_boundary 2
  have nine : Nine 2 (fun v => g v = 0) := transfer base single
  have repeats : Composition.Repeats g :=
    ⟨fun i hi => repeatZero _ (base.1 i hi).1,repeatZero _ (base.1 1 (by decide)).2⟩
  have b := bracket_values x
  have a := Composition.from_composition cg law (by norm_num [Resolves] : Resolves 2)
    nine repeats b
  rw [(bracket_interval b).2] at a
  exact a

theorem nonzero_scale (h : Admissible F) (c : Continuous F) :
    F (table e (balanced 1)) ≠ 0 := by
  obtain ⟨r,hr,ne⟩ := h.live
  obtain ⟨x,_,rfl⟩ := represents e hr
  intro eq
  apply ne
  rw [unique e h c,eq,zero_mul]

/-- No initial coordinates are needed to express the storage cost. -/
theorem width (h : Admissible F) {n : ℕ} :
    (∃ f : (E → ℝ) → Fin n → ℝ, ContinuousOn f {r | Built r} ∧
      (∀ x y, Built x → Built y → f (x+y) = f x + f y) ∧
      Set.InjOn f {r | Built r}) → 4 ≤ n := by
  obtain ⟨b⟩ := two_modes h
  rintro ⟨f,c,a,i⟩
  exact minimal b f c a i

end
end Unification.RegistrationSpine.DetectorInterval
#print axioms Unification.RegistrationSpine.DetectorInterval.one_blind
#print axioms Unification.RegistrationSpine.DetectorInterval.blind_zero
#print axioms Unification.RegistrationSpine.DetectorInterval.blind_iff
#print axioms Unification.RegistrationSpine.DetectorInterval.response_admissible
#print axioms Unification.RegistrationSpine.DetectorInterval.response_continuous
#print axioms Unification.RegistrationSpine.DetectorInterval.selection_iff
#print axioms Unification.RegistrationSpine.DetectorInterval.unique
#print axioms Unification.RegistrationSpine.DetectorInterval.nonzero_scale
#print axioms Unification.RegistrationSpine.DetectorInterval.width
