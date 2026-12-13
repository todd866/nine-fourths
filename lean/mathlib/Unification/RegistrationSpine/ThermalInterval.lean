import Unification.RegistrationSpine.ThermalSelection
import Unification.RegistrationSpine.ThermalGaussian

/-!
# The Gibbs density of a complete intensity record

Integrate on the two accessible complex probe coordinates with ordinary
Lebesgue volume. An attainable table is normalizable exactly in the
interior of the record cone. There the density at zero is proportional
to the interval. No density is assigned to an unconfined table here.
-/
namespace Unification.RegistrationSpine.ThermalInterval
open DetectorSelection DetectorCone DetectorInterval RecordCone
open ThermalStability ThermalGaussian MeasureTheory Real
noncomputable section

abbrev Plane := ℂ × ℂ
abbrev frame : Plane ≃ₗ[ℂ] Plane := LinearEquiv.refl ℂ Plane
def energy (v : V) := table frame v
def weight (β : ℝ) (v : V) (x : Plane) := exp (-β * energy v x)
def Z (β : ℝ) (v : V) := ∫ x, weight β v x
def scale (β : ℝ) := β^2/(4*π^2)

theorem origin (β : ℝ) (v : V) : weight β v 0 = 1 := by
  simp [weight,energy,table,DetectorCone.read,frame]

theorem triangle_gap (a b d r : ℝ) :
    gap (pulse a b d + pulse 0 r 0) = 4*a^2*r^2 := by
  simp [gap,pulse]
  ring

theorem triangle_energy (a b d r : ℝ) (x : Plane) :
    energy (pulse a b d + pulse 0 r 0) x =
      Complex.normSq ((a:ℂ)*x.1 + (⟨b,d⟩ : ℂ)*x.2) + r^2 * Complex.normSq x.2 := by
  simp [energy,map_add,pulse_table,intensity,amplitude,frame,Complex.normSq_apply]
  ring

theorem triangle_weight (β a b d r : ℝ) (ha : a ≠ 0) :
    weight β (pulse a b d + pulse 0 r 0) =
      coupled (β*a^2) (β*r^2) ((⟨b,d⟩ : ℂ) / a) := by
  funext x
  have eq : (a:ℂ)*x.1 + (⟨b,d⟩ : ℂ)*x.2 =
      (a:ℂ)*(x.1 + (⟨b,d⟩ : ℂ) / a * x.2) := by
    rw [mul_add,← mul_assoc (a:ℂ) _ x.2,mul_div_cancel₀ _ (by exact_mod_cast ha)]
  simp only [weight,triangle_energy,eq,Complex.normSq_mul,Complex.normSq_ofReal,
    coupled,bell,← exp_add]
  congr 1
  ring

theorem partition {v : V} (hv : Generated v) (g : 0 < gap v) {β : ℝ} (hb : 0 < β) :
    Integrable (weight β v) ∧ Z β v = (4*π^2)/(β^2 * gap v) := by
  obtain ⟨a,b,d,r,rfl,_⟩ := factor v (forward hv).1 g.le
  rw [triangle_gap] at g
  have ha : a ≠ 0 := by intro e; simp [e] at g
  have hr : r ≠ 0 := by intro e; simp [e] at g
  have ca : 0 < β*a^2 := by positivity
  have cr : 0 < β*r^2 := by positivity
  unfold Z
  rw [triangle_weight β a b d r ha,triangle_gap]
  refine ⟨integrable_coupled ca cr _,?_⟩
  rw [integral_coupled ca cr]
  field_simp

theorem normalizable_iff {v : V} (hv : Generated v) {β : ℝ} (hb : 0 < β) :
    Integrable (weight β v) ↔ 0 < gap v := by
  refine ⟨fun h => ?_,fun g => (partition hv g hb).1⟩
  by_contra! zero
  have blind := (blind_iff frame hv).mpr (le_antisymm zero (forward hv).2)
  exact blind_diverges ((volume : Measure ℂ).prod volume) (builds frame hv) blind
    (w := fun t => exp (-β*t)) (by fun_prop) (fun _ => exp_pos _) h

theorem peak {v : V} (hv : Generated v) (g : 0 < gap v) {β : ℝ} (hb : 0 < β) :
    weight β v 0 / Z β v = scale β * gap v := by
  rw [origin,(partition hv g hb).2,scale]
  field_simp

end
end Unification.RegistrationSpine.ThermalInterval
#print axioms Unification.RegistrationSpine.ThermalInterval.origin
#print axioms Unification.RegistrationSpine.ThermalInterval.triangle_gap
#print axioms Unification.RegistrationSpine.ThermalInterval.triangle_energy
#print axioms Unification.RegistrationSpine.ThermalInterval.triangle_weight
#print axioms Unification.RegistrationSpine.ThermalInterval.partition
#print axioms Unification.RegistrationSpine.ThermalInterval.normalizable_iff
#print axioms Unification.RegistrationSpine.ThermalInterval.peak
