import Unification.RegistrationSpine.ShearRecall
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Profile independence of the registered confinement law

One invertible linear substitution maps each complete intensity table
to a balanced table. Its volume factor is independent of the profile.
A Gaussian computes that factor once. Every strictly positive continuous
profile of the total intensity with finite nonzero reference mass then
gives exactly the same relative registration.
-/
namespace Unification.RegistrationSpine.ThermalShape
open DetectorSelection DetectorCone RecordCone ThermalInterval ThermalBackground
open ShearThermal ShearRecall ThermalStability MeasureTheory Real
noncomputable section

def normalizer (w : ℝ → ℝ) (v : V) := ∫ x : Plane, w (energy v x)

def triangle (a b d r : ℝ) : Plane →ₗ[ℂ] Plane where
  toFun x := ((a:ℂ)*x.1 + (⟨b,d⟩ : ℂ)*x.2, (r:ℂ)*x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' s x := by ext <;> simp <;> ring

theorem substitution {v : V} (t : Trap v) :
    ∃ L : Plane →ₗ[ℝ] Plane, LinearMap.det L ≠ 0 ∧
      ∀ x, energy v x = energy (balanced 2) (L x) := by
  obtain ⟨a,b,d,r,hv,_⟩ := factor v (forward t.feasible).1 t.interior.le
  let L := (triangle a b d r).restrictScalars ℝ
  have change (x : Plane) : energy v x = energy (balanced 2) (L x) := by
    rw [hv,triangle_energy]
    change _ = energy (balanced 2) ((a:ℂ)*x.1 + (⟨b,d⟩ : ℂ)*x.2, (r:ℂ)*x.2)
    simp [energy,table,DetectorCone.read,frame,balanced,Complex.normSq_mul,Complex.normSq_ofReal,pow_two]
  refine ⟨L,?_,change⟩
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x z
    by_contra nx
    apply t.interior.ne'
    apply (DetectorInterval.blind_iff frame t.feasible).mp
    refine ⟨x,nx,?_⟩
    change energy v x = 0
    rw [change,z]
    simp [energy,table,frame,DetectorCone.read]
  intro bad
  exact (LinearMap.range_lt_top_of_det_eq_zero bad).ne
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective inj))

theorem volume_factor {v : V} (t : Trap v) :
    ∃ k : ℝ, ∀ w : ℝ → ℝ, Continuous w →
      normalizer w v = k * normalizer w (balanced 2) := by
  obtain ⟨L,nz,eq⟩ := substitution t
  refine ⟨|(LinearMap.det L)⁻¹|,fun w c => ?_⟩
  have cont : Continuous (fun x => w (energy (balanced 2) x)) :=
    c.comp (regular (builds frame (balanced_trap (by norm_num : (0:ℝ) < 2)).feasible))
  have m := integral_map (μ := ThermalLink.cells)
    L.continuous_of_finiteDimensional.aemeasurable cont.aestronglyMeasurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ nz,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at m
  simp only [normalizer,eq]
  exact m.symm

theorem shape {v : V} (t : Trap v) {w : ℝ → ℝ} (c : Continuous w) :
    gap v * normalizer w v = 4 * normalizer w (balanced 2) := by
  obtain ⟨k,h⟩ := volume_factor t
  have one : (0:ℝ) < 1 := by norm_num
  have s := balanced_trap (by norm_num : (0:ℝ) < 2)
  have test := h (fun a => exp (-(1:ℝ)*a)) (by fun_prop)
  change Z 1 v = k * Z 1 (balanced 2) at test
  rw [(ThermalInterval.partition t.feasible t.interior one).2,
      (ThermalInterval.partition s.feasible s.interior one).2,
      show gap (balanced 2) = 4 by norm_num [gap,balanced]] at test
  have g := t.interior
  have pi := Real.pi_pos
  have a : gap v * k = 4 := by
    field_simp at test
    linarith
  rw [h w c,← mul_assoc,a]

/-- Measured relative to the same balanced reference as the phase array. -/
theorem calibrated_mass {v : V} (t : Trap v) {w : ℝ → ℝ} (c : Continuous w) :
    gap v * normalizer w v = normalizer w (balanced 1) := by
  have b := shape (balanced_trap (by norm_num : (0:ℝ) < 1)) c
  rw [show gap (balanced 1) = 1 by norm_num [gap,balanced],one_mul] at b
  exact (shape t c).trans b.symm

structure Profile (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  pos : ∀ t, 0 < w t
  reference : 0 < normalizer w (balanced 1)

theorem finite_iff {v : V} (hv : Generated v) {w : ℝ → ℝ} (p : Profile w) :
    Integrable (fun x => w (energy v x)) ↔ 0 < gap v := by
  constructor
  · intro finite
    by_contra! bad
    have blind := (DetectorInterval.blind_iff frame hv).mpr
      (le_antisymm bad (forward hv).2)
    exact blind_diverges ThermalLink.cells (builds frame hv) blind p.cont p.pos finite
  intro g
  by_contra bad
  have z : normalizer w v = 0 := integral_undef bad
  have a := calibrated_mass ⟨hv,g⟩ p.cont
  rw [z,mul_zero] at a
  exact p.reference.ne a

/-- A single recovery criterion gives all profiles in the same chart. -/
theorem universal {E : Type*} [AddCommGroup E] [Module ℂ E] {F : (E → ℝ) → ℝ}
    (mixing : ReversibleShear.HasShear E) (h : PairLaw F) (c : Continuous F)
    (dbl : ∀ r, F (r+r) = 4 * F r) (live : ∃ r, Built r ∧ F r ≠ 0)
    (decoder : Approximate F) :
    ∃ e : E ≃ₗ[ℂ] Plane, gain e F ≠ 0 ∧ ∀ w, Profile w → ∀ r, Built r →
      (F r ≠ 0 ↔ Integrable (fun x => w (energy (extract e r) x))) ∧
      (F r ≠ 0 → F r * normalizer w (extract e r) = gain e F * normalizer w (balanced 1)) := by
  have adm := ShearSelection.of_quiet mixing h dbl (approximate_quiet h c decoder) live
  obtain ⟨e⟩ := two_modes adm
  have g := DetectorInterval.nonzero_scale e adm c
  refine ⟨e,g,fun w p r hr => ?_⟩
  obtain ⟨v,hv,rfl⟩ := represents e hr
  rw [recover,finite_iff hv p,DetectorInterval.unique e adm c]
  have pos : F (table e (balanced 1)) * gap v ≠ 0 ↔ 0 < gap v :=
    ⟨fun a => lt_of_le_of_ne (forward hv).2 (Ne.symm (right_ne_zero_of_mul a)),
     fun a => mul_ne_zero g a.ne'⟩
  exact ⟨pos,fun a => by rw [mul_assoc,calibrated_mass ⟨hv,pos.mp a⟩ p.cont,gain]⟩

end
end Unification.RegistrationSpine.ThermalShape
#print axioms Unification.RegistrationSpine.ThermalShape.substitution
#print axioms Unification.RegistrationSpine.ThermalShape.volume_factor
#print axioms Unification.RegistrationSpine.ThermalShape.shape
#print axioms Unification.RegistrationSpine.ThermalShape.calibrated_mass
#print axioms Unification.RegistrationSpine.ThermalShape.finite_iff
#print axioms Unification.RegistrationSpine.ThermalShape.universal
