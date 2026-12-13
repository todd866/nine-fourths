import Unification.RegistrationSpine.ShearThermal

/-!
# From oscillator preparations to confinement

The phase response supplies the two algebraic laws. No channel count
or phase orientation is fixed in the necessity direction.
-/
namespace Unification.RegistrationSpine.ShearArray
open DetectorSelection ReversibleShear ShearThermal PhaseArray ProbeCalibration
open DetectorCone DetectorWidth ThermalInterval MeasureTheory Real
noncomputable section
variable {E ι : Type*}
variable (f : (E → ℝ) →ₗ[ℝ] (ι → ℝ)) (q : ι → ℝ)

theorem twice (r : E → ℝ) : signal f q (r+r) = 4 * signal f q r := by
  simp only [signal,output,← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [term,map_add,Pi.add_apply]
  ring

theorem continuous_signal [Fintype ι] (c : Continuous f) : Continuous (signal f q) := by
  change Continuous (fun r => output q (f r))
  simp only [output,tsum_fintype,term]
  fun_prop

variable [AddCommGroup E] [Module ℂ E]

theorem thermal_test (mixing : HasShear E) (s : ∀ r, Summable (term q (f r)))
    (live : ∃ r, Built r ∧ signal f q r ≠ 0) (c : Continuous (signal f q)) :
    Bounded (signal f q) ↔ Matches (signal f q) :=
  ShearThermal.selection mixing (composition f q s) (twice f q) live c

theorem finite_array {n : ℕ} (g : (E → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a : Fin n → ℝ)
    (mixing : HasShear E) (c : Continuous g) (st : Bounded (signal g a))
    (live : ∃ r, Built r ∧ signal g a r ≠ 0) :
    4 ≤ n ∧ IsLeast {k | Stores E k} 4 ∧
      ∃ e : E ≃ₗ[ℂ] Plane, gain e (signal g a) ≠ 0 ∧
        ∀ β : ℝ, 0 < β → ∀ r, Built r →
        (signal g a r ≠ 0 ↔ Integrable (weight β (extract e r))) ∧
        (signal g a r ≠ 0 → signal g a r * Z β (extract e r) =
          gain e (signal g a) * (4*π^2/β^2)) := by
  have h := ShearSelection.admissible mixing
    (composition g a (fun _ => (hasSum_fintype _).summable)) (twice g a) st live
  have cont := continuous_signal g a c
  obtain ⟨e⟩ := two_modes h
  exact ⟨finite_minimum g a c ⟨h.single,h.silent,h.live⟩,exact_width h,e,
    DetectorInterval.nonzero_scale e h cont,fun _ hb _ hr => confinement e h cont hb hr⟩

theorem attainable_test (e : E ≃ₗ[ℂ] Plane) :
    Bounded (signal (extract e) FiniteProbe.prepared) ∧
    (∃ r, Built r ∧ signal (extract e) FiniteProbe.prepared r ≠ 0) := by
  have h := PhaseArray.attainable e
  have d := criterion _ _ (fun _ => (hasSum_fintype _).summable) h
  exact ⟨invariant_bounded (matches_invariant (admissible_matches d
    (continuous_signal _ _ (continuous_extract e)))),h.live⟩

end
end Unification.RegistrationSpine.ShearArray
#print axioms Unification.RegistrationSpine.ShearArray.twice
#print axioms Unification.RegistrationSpine.ShearArray.continuous_signal
#print axioms Unification.RegistrationSpine.ShearArray.thermal_test
#print axioms Unification.RegistrationSpine.ShearArray.finite_array
#print axioms Unification.RegistrationSpine.ShearArray.attainable_test
