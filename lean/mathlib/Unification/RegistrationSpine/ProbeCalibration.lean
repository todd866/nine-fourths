import Unification.RegistrationSpine.DetectorInterval
import Unification.RegistrationSpine.FiniteProbe

/-!
# Testing the selection principle with reversible phase loops

The local diagonal from SmallSignal acts on the four recovered
coordinates. The detector criterion on every record is equivalent
to the finite calibration experiment in this sensor family.
-/
namespace Unification.RegistrationSpine.ProbeCalibration
open DetectorSelection DetectorCone DetectorInterval DetectorWidth
open RecordCone RecordTests SmallSignal FiniteProbe Orientation
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Stores (E : Type*) [AddCommGroup E] [Module ℂ E] (n : ℕ) :=
  ∃ f : (E → ℝ) → Fin n → ℝ, ContinuousOn f {r | Built r} ∧
    (∀ x y, Built x → Built y → f (x+y) = f x + f y) ∧
    Set.InjOn f {r | Built r}

theorem exact_width {F : (E → ℝ) → ℝ} (h : Admissible F) :
    IsLeast {n | Stores E n} 4 := by
  obtain ⟨e⟩ := two_modes h
  exact ⟨⟨extract e,(continuous_extract e).continuousOn,
    fun _ _ _ _ => map_add _ _ _,four_suffice e⟩,fun _ hn => width h hn⟩

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

def localRead (q : V) (r : E → ℝ) : ℝ := diagonal q (extract e r)

theorem tested_iff (u : Axis) (q : V) :
    Admissible (localRead e q) ↔
      probe u q (balanced 1) ≠ 0 ∧
      ∀ i : Fin 4, i ≠ 0 → probe u q (axis i 1) = 0 := by
  rw [exact_iff,reference]
  have c : Continuous (localRead e q) :=
    (SmallSignal.continuous q).comp (continuous_extract e)
  constructor
  · intro h
    constructor
    · have nz := nonzero_scale e h c
      rwa [localRead,recover,gain] at nz
    intro x
    have eq := DetectorInterval.unique e h c x
    simpa only [localRead,recover,gain] using eq
  rintro ⟨nz,law⟩
  have eq : ∀ r, localRead e q r = -Real.sin (q 0) * response e r :=
    fun r => law (extract e r)
  have h := response_admissible e
  refine ⟨h.single,?_,?_,?_⟩
  · intro r hr blind
    rw [eq,h.silent r hr blind,mul_zero]
  · intro x y z
    simp only [localRead,map_add]
    exact SmallSignal.pairwise _ _ _ _
  · obtain ⟨r,hr,ne⟩ := h.live
    exact ⟨r,hr,by rw [eq]; exact mul_ne_zero nz ne⟩

/-- A concrete calibration witnesses non-vacuity. -/
theorem prepared_works : Admissible (localRead e prepared) := by
  rw [tested_iff e (ideal 0),exact_iff,reference]
  exact ⟨by norm_num [prepared],PhaseBalance.diagonal_gap prepared_star⟩

end
end Unification.RegistrationSpine.ProbeCalibration
#print axioms Unification.RegistrationSpine.ProbeCalibration.exact_width
#print axioms Unification.RegistrationSpine.ProbeCalibration.tested_iff
#print axioms Unification.RegistrationSpine.ProbeCalibration.prepared_works
