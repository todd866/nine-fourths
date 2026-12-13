import Unification.RegistrationSpine.ProbeCalibration

/-!
# Predicting one scalar under further additions needs the whole record

If two records induce the same response to every possible additional
single pulse, the records coincide. Four continuous additive counters
are necessary even if only the scalar response is ever reported.
-/
namespace Unification.RegistrationSpine.PredictiveWidth
open DetectorSelection DetectorCone DetectorInterval DetectorWidth RecordCone
noncomputable section

/-- Four specified pulses and the zero pulse already separate the tables.
The zero pulse supplies the original value. -/
theorem distinguish {x y : V}
    (h : ∀ a b d, gap (x+pulse a b d) = gap (y+pulse a b d)) : x = y := by
  have h0 := h 0 0 0
  have h1 := h 1 0 0
  have h2 := h 0 1 0
  have h3 := h 1 1 0
  have h4 := h 1 0 1
  norm_num [gap,pulse] at h0 h1 h2 h3 h4
  funext i
  fin_cases i <;> norm_num <;> linarith

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {F : (E → ℝ) → ℝ}

theorem predictions_iff (h : Admissible F) (c : Continuous F)
    {r s : E → ℝ} (hr : Built r) (hs : Built s) :
    (∀ p : Pulse E, F (r+intensity p) = F (s+intensity p)) ↔ r = s := by
  refine ⟨fun same => ?_,by rintro rfl _; rfl⟩
  obtain ⟨e⟩ := two_modes h
  obtain ⟨x,_,rfl⟩ := represents e hr
  obtain ⟨y,_,rfl⟩ := represents e hs
  apply congrArg (table e)
  apply distinguish
  intro a b d
  have eq := same (amplitude e a ⟨b,d⟩)
  rw [← pulse_table e a b d,← map_add,← map_add,
    DetectorInterval.unique e h c (x+pulse a b d),DetectorInterval.unique e h c (y+pulse a b d)] at eq
  exact mul_left_cancel₀ (nonzero_scale e h c) eq

/-- Equal states must permit equal predictions after an addition.
This step imposes no regularity or algebra on the state type. -/
theorem predictive_injective (h : Admissible F) (c : Continuous F)
    {S : Type*} (f : (E → ℝ) → S) (predict : S → Pulse E → ℝ)
    (ok : ∀ r, Built r → ∀ p, predict (f r) p = F (r+intensity p)) :
    Set.InjOn f {r | Built r} := by
  intro r hr s hs eq
  apply (predictions_iff h c hr hs).mp
  intro p
  rw [← ok r hr,← ok s hs,eq]

/-- One scalar output, an unrestricted decoder, and a continuous
additive encoder defined only by its behavior on feasible records. -/
theorem scalar_bound (h : Admissible F) (c : Continuous F) {n : ℕ}
    (f : (E → ℝ) → Fin n → ℝ) (out : (Fin n → ℝ) → ℝ)
    (cont : ContinuousOn f {r | Built r})
    (add : ∀ r s, Built r → Built s → f (r+s) = f r + f s)
    (ok : ∀ r, Built r → out (f r) = F r) : 4 ≤ n := by
  apply width h
  refine ⟨f,cont,add,predictive_injective h c f
    (fun state p => out (state + f (intensity p))) ?_⟩
  intro r hr p
  rw [← add _ _ hr (.one p),ok _ (.add hr (.one p))]

end
end Unification.RegistrationSpine.PredictiveWidth
#print axioms Unification.RegistrationSpine.PredictiveWidth.distinguish
#print axioms Unification.RegistrationSpine.PredictiveWidth.predictions_iff
#print axioms Unification.RegistrationSpine.PredictiveWidth.predictive_injective
#print axioms Unification.RegistrationSpine.PredictiveWidth.scalar_bound
