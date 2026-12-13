import Unification.RegistrationSpine.ShearRecall

/-!
# A reversible phase sensor that passes every balanced repeat test

A single sensor of total intensity loses information under the same
reversible substitutions. Two complete records with identical sensor
output have different calibrated thermal readings.
-/
namespace Unification.RegistrationSpine.ShearTests
open DetectorSelection DetectorCone RecordCone PhaseArray ReversibleShear
open ShearThermal ShearRecall ThermalInterval ThermalBackground Real
noncomputable section

def tap : (Plane → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun r _ := r (1,0) + r (0,1)
  map_add' r s := by funext i; simp; ring
  map_smul' a r := by funext i; simp [mul_add]

def total := signal tap (fun _ => -(π/2))

theorem total_formula (r : Plane → ℝ) : total r = (r (1,0) + r (0,1))^2 := by
  simp [total,signal,output,tsum_fintype,term,tap,pow_two]

theorem balanced_agreement (s : ℝ) :
    total (energy (balanced s)) = ThermalLink.phase (energy (balanced s)) := by
  rw [total_formula,ThermalLink.phase_value]
  simp [energy,table,DetectorCone.read,frame,balanced,gap]

def skew : V := ![1,1/2,0,0]

theorem complete_disagreement {β : ℝ} (hb : 0 < β) {b : V} (t : Trap b) :
    Trap skew ∧ total (energy skew) = 1 ∧ calibrated β b skew = 3/4 := by
  have h : Trap skew := by
    constructor
    · rw [generated_iff]; norm_num [gap,skew]
    · norm_num [gap,skew]
  rw [total_formula,calibrated_gap hb t h.feasible]
  refine ⟨h,?_,?_⟩ <;> norm_num [energy,table,DetectorCone.read,frame,skew,gap]

def first : Pulse Plane := LinearMap.fst ℂ ℂ ℂ
def second : Pulse Plane := LinearMap.snd ℂ ℂ ℂ
def axis : Plane := (0,1)
def input (t : ℝ) := pull axis first t second

theorem input_score (t : ℝ) : score total (input t) first = 2*(1 + t^2) := by
  simp only [score,cross,total_formula,Pi.add_apply]
  simp [input,axis,pull,first,second,intensity,Complex.normSq_apply]
  ring

theorem fails_ties : ¬ Ties total := by
  intro ties
  have pv : first axis = 0 := rfl
  have e (t : ℝ) : pull axis first 1 (input t) = input (1+t) := by
    simp only [input,combine pv,Complex.ofReal_add,Complex.ofReal_one]
  have bad := ties axis first pv first pv (input (-2)) (input 0) (by
    rw [e,e,input_score,input_score]; norm_num)
  rw [input_score,input_score] at bad
  norm_num at bad

theorem failure : ¬ Matches total ∧ ¬ Approximate total := by
  have m : ¬ Matches total := fun h => fails_ties (recall_ties
    (invariant_recall (matches_invariant h)))
  have mix : HasShear Plane :=
    ⟨axis,(1,0),first,by simp [axis],rfl,by simp [first]⟩
  have live : ∃ r, Built r ∧ total r ≠ 0 :=
    ⟨intensity first,.one first,by rw [total_formula]; simp [intensity,first]⟩
  have cont : Continuous tap := by
    change Continuous (fun r : Plane → ℝ => fun _ : Fin 1 => r (1,0) + r (0,1))
    fun_prop
  have law : PairLaw total := composition tap _ (fun _ => (hasSum_fintype _).summable)
  exact ⟨m,fun r => m ((robust_iff mix law (ShearArray.continuous_signal tap _ cont)
    (ShearArray.twice tap _) live).mp r)⟩

end
end Unification.RegistrationSpine.ShearTests
#print axioms Unification.RegistrationSpine.ShearTests.total_formula
#print axioms Unification.RegistrationSpine.ShearTests.balanced_agreement
#print axioms Unification.RegistrationSpine.ShearTests.complete_disagreement
#print axioms Unification.RegistrationSpine.ShearTests.input_score
#print axioms Unification.RegistrationSpine.ShearTests.fails_ties
#print axioms Unification.RegistrationSpine.ShearTests.failure
