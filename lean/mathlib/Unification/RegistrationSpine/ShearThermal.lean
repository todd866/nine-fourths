import Unification.RegistrationSpine.ShearSelection
import Unification.RegistrationSpine.ThermalLink

/-!
# Thermal confinement and registration from bounded reversible mixing

First derive the two accessible modes. In any resulting chart, the
unchanged response law determines the whole calibrated Gibbs reading.
Conversely the thermal response preserves the interaction under every
complex shear. The test for boundedness makes no reference to a chart,
a trap, a temperature or an integration measure.
-/
namespace Unification.RegistrationSpine.ShearThermal
open DetectorSelection DetectorCone RecordCone ReversibleShear
open ThermalInterval ThermalBackground MeasureTheory Real
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable (e : E ≃ₗ[ℂ] Plane) {F : (E → ℝ) → ℝ}

def gain (F : (E → ℝ) → ℝ) := F (table e (balanced 1))

/-- One reference fixes the units for all records and all positive traps. -/
def Matches (F : (E → ℝ) → ℝ) : Prop :=
  ∃ a : E ≃ₗ[ℂ] Plane, gain a F ≠ 0 ∧
    ∀ β : ℝ, 0 < β → ∀ b, Trap b → ∀ r, Built r →
      F r = gain a F * calibrated β b (extract a r)

theorem calibrated_reading (h : Admissible F) (c : Continuous F)
    {β : ℝ} (hb : 0 < β) {b : V} (t : Trap b) {r : E → ℝ} (hr : Built r) :
    F r = gain e F * calibrated β b (extract e r) := by
  obtain ⟨v,hv,rfl⟩ := represents e hr
  rw [recover,calibrated_gap hb t hv]
  exact DetectorInterval.unique e h c v

theorem admissible_matches (h : Admissible F) (c : Continuous F) : Matches F := by
  obtain ⟨a⟩ := two_modes h
  exact ⟨a,DetectorInterval.nonzero_scale a h c,
    fun _ hb _ t _ hr => calibrated_reading a h c hb t hr⟩

/-- Without a trap, a nonzero registration is equivalent to a finite
normalization integral. The product formula applies only in this case. -/
theorem confinement (h : Admissible F) (c : Continuous F)
    {β : ℝ} (hb : 0 < β) {r : E → ℝ} (hr : Built r) :
    (F r ≠ 0 ↔ Integrable (weight β (extract e r))) ∧
    (F r ≠ 0 → F r * Z β (extract e r) = gain e F * (4*π^2/β^2)) := by
  obtain ⟨v,hv,rfl⟩ := represents e hr
  have live := DetectorInterval.nonzero_scale e h c
  rw [recover,normalizable_iff hv hb,DetectorInterval.unique e h c]
  have pos : F (table e (balanced 1)) * gap v ≠ 0 ↔ 0 < gap v :=
    ⟨fun a => lt_of_le_of_ne (forward hv).2 (Ne.symm (right_ne_zero_of_mul a)),
     fun g => mul_ne_zero live g.ne'⟩
  refine ⟨pos,fun a => ?_⟩
  have g := pos.mp a
  rw [(ThermalInterval.partition hv g hb).2,gain]
  field_simp

def wedge (p q : Pulse E) : ℂ :=
  p (e.symm (1,0)) * q (e.symm (0,1)) - p (e.symm (0,1)) * q (e.symm (1,0))

theorem wedge_pull {v : E} {p : Pulse E} (pv : p v = 0)
    (u q : Pulse E) (t : ℂ) :
    wedge e (pull v p t u) (pull v p t q) = wedge e u q := by
  have z := (DetectorCone.expand e p v).symm.trans pv
  calc
    _ = wedge e u q * (1+t*(p (e.symm (1,0))*(e v).1 + p (e.symm (0,1))*(e v).2)) := by
      simp only [wedge,pull,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      rw [DetectorCone.expand e u v,DetectorCone.expand e q v]
      ring
    _ = _ := by rw [z]; ring

theorem gap_pair (a b c d : ℂ) :
    gap (fields a b + fields c d) = 4*Complex.normSq (a*d-b*c) := by
  simp [gap,fields,Complex.normSq_apply]
  ring

theorem score_wedge (law : ∀ x, Generated x → F (table e x) = gain e F * gap x)
    (p q : Pulse E) : score F p q = gain e F * (4 * Complex.normSq (wedge e p q)) := by
  let x := fields (p (e.symm (1,0))) (p (e.symm (0,1)))
  let y := fields (q (e.symm (1,0))) (q (e.symm (0,1)))
  have ep : table e x = intensity p := table_atom e p
  have eq : table e y = intensity q := table_atom e q
  have a : Generated x := (image_iff e x).mp (by rw [ep]; exact .one p)
  have b : Generated y := (image_iff e y).mp (by rw [eq]; exact .one q)
  have z (s t : ℂ) : gap (fields s t) = 0 := by
    obtain ⟨i,j,k,h⟩ := is_single s t
    rw [h,pulse_gap]
  rw [score,cross,← ep,← eq,← map_add,law _ (.add a b),law _ a,law _ b]
  simp only [x,y,z,gap_pair,wedge,mul_zero,sub_zero]

theorem matches_invariant (m : Matches F) : Invariant F := by
  obtain ⟨a,_,law⟩ := m
  have one : (0:ℝ) < 1 := by norm_num
  have t := balanced_trap one
  have l (x : V) (hx : Generated x) : F (table a x) = gain a F * gap x := by
    rw [law 1 one _ t _ (builds a hx),recover,calibrated_gap one t hx]
  intro v p pv u q s
  rw [score_wedge a l,score_wedge a l u q,wedge_pull a pv]

theorem selection (mixing : HasShear E) (h : PairLaw F)
    (dbl : ∀ r, F (r+r) = 4 * F r) (live : ∃ r, Built r ∧ F r ≠ 0)
    (c : Continuous F) : Bounded F ↔ Matches F := by
  exact ⟨fun st => admissible_matches (ShearSelection.admissible mixing h dbl st live) c,
    fun m => invariant_bounded (matches_invariant m)⟩

end
end Unification.RegistrationSpine.ShearThermal
#print axioms Unification.RegistrationSpine.ShearThermal.calibrated_reading
#print axioms Unification.RegistrationSpine.ShearThermal.admissible_matches
#print axioms Unification.RegistrationSpine.ShearThermal.confinement
#print axioms Unification.RegistrationSpine.ShearThermal.wedge_pull
#print axioms Unification.RegistrationSpine.ShearThermal.gap_pair
#print axioms Unification.RegistrationSpine.ShearThermal.score_wedge
#print axioms Unification.RegistrationSpine.ShearThermal.matches_invariant
#print axioms Unification.RegistrationSpine.ShearThermal.selection
