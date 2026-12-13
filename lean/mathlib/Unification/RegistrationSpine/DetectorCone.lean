import Unification.RegistrationSpine.DetectorSelection
import Unification.RegistrationSpine.RecordCone

/-!
# Full intensity tables and four observable coordinates

After the selection theorem supplies two complex probe coordinates,
four evaluations recover every entry of every finite intensity table.
The image is exactly the additive cone of RecordCone.
-/
namespace Unification.RegistrationSpine.DetectorCone
open RecordCone DetectorSelection
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

def read (v : V) (z w : ℂ) : ℝ :=
  (v 0 + v 1)/2 * Complex.normSq z + (v 0 - v 1)/2 * Complex.normSq w +
  v 2 * (z.re*w.re + z.im*w.im) + v 3 * (z.im*w.re - z.re*w.im)

def table : V →ₗ[ℝ] (E → ℝ) where
  toFun v z := read v (e z).1 (e z).2
  map_add' := by
    intro u v
    funext z
    simp only [read,Pi.add_apply]
    ring
  map_smul' := by
    intro a v
    funext z
    simp only [read,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def extract : (E → ℝ) →ₗ[ℝ] V where
  toFun r :=
    let a := r (e.symm (1,0))
    let b := r (e.symm (0,1))
    ![a+b,a-b,r (e.symm (1,1)) - (a+b),r (e.symm (Complex.I,1)) - (a+b)]
  map_add' := by
    intro r s
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro c r
    funext i
    fin_cases i <;> simp <;> ring

theorem recover (x : V) : extract e (table e x) = x := by
  funext i
  fin_cases i <;> simp [extract,table,read] <;> ring

theorem faithful : Function.Injective (table e) :=
  Function.LeftInverse.injective (recover e)

def fields (a b : ℂ) : V :=
  ![Complex.normSq a + Complex.normSq b, Complex.normSq a - Complex.normSq b,
    2*(a.re*b.re + a.im*b.im), 2*(a.re*b.im - a.im*b.re)]

theorem evaluation (a b z w : ℂ) :
    read (fields a b) z w = Complex.normSq (a*z + b*w) := by
  simp [read,fields,Complex.normSq_apply]
  ring

theorem is_single (a b : ℂ) : ∃ x y d, fields a b = pulse x y d := by
  apply (single_iff _).mpr
  constructor
  · exact add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)
  · simp [gap,fields,Complex.normSq_apply]
    ring

def amplitude (a b : ℂ) : Pulse E where
  toFun z := a * (e z).1 + b * (e z).2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

theorem expand (p : Pulse E) (z : E) :
    p z = p (e.symm (1,0)) * (e z).1 + p (e.symm (0,1)) * (e z).2 := by
  have h : z = (e z).1 • e.symm (1,0) + (e z).2 • e.symm (0,1) := by
    apply e.injective
    simp
  calc
    p z = p ((e z).1 • e.symm (1,0) + (e z).2 • e.symm (0,1)) := congrArg p h
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

theorem table_atom (p : Pulse E) :
    table e (fields (p (e.symm (1,0))) (p (e.symm (0,1)))) = intensity p := by
  funext z
  change read _ (e z).1 (e z).2 = Complex.normSq (p z)
  rw [evaluation,← expand e p z]

theorem pulse_table (a b d : ℝ) :
    table e (pulse a b d) = intensity (amplitude e a ⟨b,d⟩) := by
  have h : pulse a b d = fields a ⟨b,d⟩ := by
    funext i
    fin_cases i <;> simp [fields,pulse,Complex.normSq_apply] <;> ring
  rw [h]
  funext z
  exact evaluation _ _ _ _

theorem represents {r : E → ℝ} (h : Built r) :
    ∃ x, Generated x ∧ table e x = r := by
  induction h with
  | one p =>
    refine ⟨_,?_,table_atom e p⟩
    obtain ⟨a,b,d,h⟩ := is_single (p (e.symm (1,0))) (p (e.symm (0,1)))
    rw [h]
    exact .one a b d
  | add _ _ h k =>
    obtain ⟨x,hx,rfl⟩ := h
    obtain ⟨y,hy,rfl⟩ := k
    exact ⟨x+y,.add hx hy,map_add _ _ _⟩

theorem builds {v : V} (h : Generated v) : Built (table e v) := by
  induction h with
  | one a b d => rw [pulse_table]; exact .one _
  | add _ _ u v => rw [map_add]; exact .add u v

theorem image_iff (v : V) : Built (table e v) ↔ Generated v := by
  refine ⟨fun h => ?_,builds e⟩
  obtain ⟨x,hx,eq⟩ := represents e h
  exact faithful e eq ▸ hx

theorem reconstruction {r : E → ℝ} (h : Built r) : table e (extract e r) = r := by
  obtain ⟨x,_,rfl⟩ := represents e h
  rw [recover]

end
end Unification.RegistrationSpine.DetectorCone
#print axioms Unification.RegistrationSpine.DetectorCone.recover
#print axioms Unification.RegistrationSpine.DetectorCone.faithful
#print axioms Unification.RegistrationSpine.DetectorCone.evaluation
#print axioms Unification.RegistrationSpine.DetectorCone.is_single
#print axioms Unification.RegistrationSpine.DetectorCone.expand
#print axioms Unification.RegistrationSpine.DetectorCone.table_atom
#print axioms Unification.RegistrationSpine.DetectorCone.pulse_table
#print axioms Unification.RegistrationSpine.DetectorCone.represents
#print axioms Unification.RegistrationSpine.DetectorCone.builds
#print axioms Unification.RegistrationSpine.DetectorCone.image_iff
#print axioms Unification.RegistrationSpine.DetectorCone.reconstruction
