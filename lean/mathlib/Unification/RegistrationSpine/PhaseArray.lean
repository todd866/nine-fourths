import Unification.RegistrationSpine.PredictiveWidth

/-!
# Arbitrary sensor arrays and the pairwise law

The array need not have four entries. For infinitely many sensors we
sum the local coefficients subject to summability. Interchange of an
infinite sensor sum with a small-control limit is not assumed or used.
-/
namespace Unification.RegistrationSpine.PhaseArray
open DetectorSelection ProbeCalibration PredictiveWidth SmallSignal Real Filter
open scoped Topology
noncomputable section
variable {E ι : Type*}

def term (q x : ι → ℝ) (i : ι) : ℝ := x i * (-sin (q i) * x i)
def output (q x : ι → ℝ) : ℝ := ∑' i, term q x i

theorem finite_limit [Fintype ι] (q x : ι → ℝ) :
    Tendsto (fun h : ℝ => ∑ i, h*x i*(cos (q i+h*x i)-cos (q i))/h^2)
      (𝓝[≠] 0) (𝓝 (output q x)) := by
  rw [output,tsum_fintype]
  exact tendsto_finsetSum _ fun i _ => one_limit _ _ _

variable (f : (E → ℝ) →ₗ[ℝ] (ι → ℝ)) (q : ι → ℝ)
def signal (r : E → ℝ) := output q (f r)

theorem composition (s : ∀ r, Summable (term q (f r))) : PairLaw (signal f q) := by
  intro a b c
  have l := (((s (a+b+c)).hasSum.add (s a).hasSum).add (s b).hasSum).add (s c).hasSum
  have r := ((s (a+b)).hasSum.add (s (a+c)).hasSum).add (s (b+c)).hasSum
  simp only [signal,output]
  apply l.unique
  convert r using 1
  funext i
  simp only [term,map_add,Pi.add_apply]
  ring

variable [AddCommGroup E] [Module ℂ E]

/-- Only detection hypotheses remain. The triple rule is calculated. -/
structure Detects : Prop where
  single : ∀ p : Pulse E, Blind (intensity p)
  silent : ∀ r, Built r → Blind r → signal f q r = 0
  live : ∃ r, Built r ∧ signal f q r ≠ 0

theorem criterion (s : ∀ r, Summable (term q (f r))) (h : Detects f q) :
    Admissible (signal f q) :=
  ⟨h.single,h.silent,composition f q s,h.live⟩

theorem selection (s : ∀ r, Summable (term q (f r))) (h : Detects f q) :
    Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) ∧ IsLeast {n | Stores E n} 4 :=
  ⟨two_modes (criterion f q s h),exact_width (criterion f q s h)⟩

/-- Even an array intended to compute only one scalar must retain at
least four real coefficients when its inputs are continuous and additive. -/
theorem finite_minimum {n : ℕ} (g : (E → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a : Fin n → ℝ)
    (c : Continuous g) (h : Detects g a) : 4 ≤ n := by
  have adm := criterion g a (fun _ => (hasSum_fintype _).summable) h
  have cont : Continuous (signal g a) := by
    change Continuous (fun r => output a (g r))
    simp only [output,tsum_fintype,term]
    fun_prop
  exact scalar_bound adm cont g (output a) c.continuousOn
    (fun _ _ _ _ => map_add _ _ _) (fun _ _ => rfl)

theorem attainable (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    Detects (DetectorCone.extract e) FiniteProbe.prepared := by
  have eq : signal (DetectorCone.extract e) FiniteProbe.prepared =
      localRead e FiniteProbe.prepared := by
    funext r
    simp only [signal,output,tsum_fintype,term,localRead,diagonal,tangent]
  have h := prepared_works e
  constructor
  · exact h.single
  · rw [eq]; exact h.silent
  · rw [eq]; exact h.live

end
end Unification.RegistrationSpine.PhaseArray
#print axioms Unification.RegistrationSpine.PhaseArray.finite_limit
#print axioms Unification.RegistrationSpine.PhaseArray.composition
#print axioms Unification.RegistrationSpine.PhaseArray.criterion
#print axioms Unification.RegistrationSpine.PhaseArray.selection
#print axioms Unification.RegistrationSpine.PhaseArray.finite_minimum
#print axioms Unification.RegistrationSpine.PhaseArray.attainable
