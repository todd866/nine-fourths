import Unification.RegistrationSpine.ThermalInterval

/-!
# A confining background breaks the naive detector rule

A fixed positive quadratic background normalizes even a blind pulse.
Use equilibrium densities at zero, one and two copies of a signal to
eliminate the background exactly in the two-mode model. All three
ensembles are normalizable, including when the signal alone is blind.
-/
namespace Unification.RegistrationSpine.ThermalBackground
open ThermalInterval DetectorSelection DetectorInterval DetectorCone
open RecordCone MeasureTheory Real
noncomputable section

/-- The apparatus term may contain arbitrary interference terms. -/
structure Trap (b : V) : Prop where
  feasible : Generated b
  interior : 0 < gap b

variable {β : ℝ} {b v : V}

theorem add_gap (x y : V) : gap (x+y) = gap x + 2*mix x y + gap y := by
  simp only [gap,mix,Pi.add_apply]
  ring

theorem extend (h : Trap b) (hv : Generated v) : Trap (b+v) := by
  refine ⟨.add h.feasible hv,?_⟩
  rw [add_gap]
  linarith [h.interior,mix_nonneg h.feasible hv,(forward hv).2]

theorem normalized (h : Trap b) (hv : Generated v) (hb : 0 < β) :
    Integrable (weight β b) ∧ Integrable (weight β (b+v)) ∧
    Integrable (weight β (b+(v+v))) := by
  have ok (x : V) (t : Trap x) := (partition t.feasible t.interior hb).1
  exact ⟨ok _ h,ok _ (extend h hv),ok _ (extend h (.add hv hv))⟩

def density (β : ℝ) (x : V) := weight β x 0 / Z β x

theorem formula (hb : 0 < β) (h : Trap b) : density β b = scale β * gap b :=
  peak h.feasible h.interior hb

theorem positive (hb : 0 < β) (h : Trap b) : 0 < density β b := by
  rw [formula hb h]
  exact mul_pos (by unfold scale; positivity) h.interior

theorem balanced_trap {a : ℝ} (ha : 0 < a) : Trap (balanced a) := by
  refine ⟨(generated_iff _).mpr ?_,?_⟩
  · simp [gap,balanced,ha.le]
  · simpa [gap,balanced] using (sq_pos_of_pos ha)

/-- Even a baseline-subtracted reading can respond to an incomplete
record. A unit pulse added to a unit trap triples the raw density. -/
theorem blind_example (hb : 0 < β) :
    Blind (energy (pulse 1 0 0)) ∧
    Integrable (weight β (balanced 1 + pulse 1 0 0)) ∧
    0 < density β (balanced 1) ∧
    density β (balanced 1 + pulse 1 0 0) = 3 * density β (balanced 1) := by
  have h := balanced_trap (by norm_num : (0:ℝ) < 1)
  have p := Generated.one 1 0 0
  refine ⟨(blind_iff frame p).mpr (pulse_gap _ _ _),(normalized h p hb).2.1,
    positive hb h,?_⟩
  rw [formula hb (extend h p),formula hb h]
  norm_num [gap,balanced,pulse]
  ring

/-- Input order is zero copies, one copy and two copies. -/
def curvature (a c d : ℝ) := (d - 2*c + a)/2

def measured (β : ℝ) (b v : V) :=
  curvature (density β b) (density β (b+v)) (density β (b+(v+v)))

theorem cancellation (hb : 0 < β) (h : Trap b) (hv : Generated v) :
    measured β b v = scale β * gap v := by
  rw [measured,curvature,formula hb h,formula hb (extend h hv),
    formula hb (extend h (.add hv hv))]
  simp only [gap,Pi.add_apply]
  ring

theorem detects_blind (hb : 0 < β) (h : Trap b) (hv : Generated v) :
    measured β b v = 0 ↔ Blind (energy v) := by
  have c : scale β ≠ 0 := by unfold scale; positivity
  rw [cancellation hb h hv,mul_eq_zero,or_iff_right c,energy,blind_iff frame hv]

/-- The same reference at the same temperature removes the gain. -/
def calibrated (β : ℝ) (b v : V) :=
  measured β b v / measured β b (balanced 1)

theorem calibrated_gap (hb : 0 < β) (h : Trap b) (hv : Generated v) :
    calibrated β b v = gap v := by
  have c : scale β ≠ 0 := by unfold scale; positivity
  rw [calibrated,cancellation hb h hv,
    cancellation hb h (balanced_trap (by norm_num : (0:ℝ) < 1)).feasible]
  rw [show gap (balanced 1) = 1 by norm_num [balanced,gap],mul_one,
    mul_div_cancel_left₀ _ c]

theorem agrees_with_order (hb : 0 < β) (h : Trap b) (hv : Generated v)
    {lo hi : ℝ} (k : Brackets v lo hi) : calibrated β b v = lo * hi := by
  rw [calibrated_gap hb h hv,(bracket_interval k).2]

theorem agrees_with_loop (hb : 0 < β) (h : Trap b) (hv : Generated v) :
    calibrated β b v = SmallSignal.diagonal FiniteProbe.prepared v := by
  rw [calibrated_gap hb h hv,PhaseBalance.diagonal_gap FiniteProbe.prepared_star]
  simp [FiniteProbe.prepared]

/-- If the three densities each have absolute error at most ε, the
second difference divided by two has error at most 2ε. -/
theorem robust (hb : 0 < β) (h : Trap b) (hv : Generated v)
    {a c d ε : ℝ} (h0 : |a-density β b| ≤ ε) (h1 : |c-density β (b+v)| ≤ ε)
    (h2 : |d-density β (b+(v+v))| ≤ ε) :
    |curvature a c d - scale β * gap v| ≤ 2*ε := by
  rw [← cancellation hb h hv,measured,curvature,curvature]
  rw [abs_le] at h0 h1 h2 ⊢
  constructor <;> linarith

end
end Unification.RegistrationSpine.ThermalBackground
#print axioms Unification.RegistrationSpine.ThermalBackground.add_gap
#print axioms Unification.RegistrationSpine.ThermalBackground.extend
#print axioms Unification.RegistrationSpine.ThermalBackground.normalized
#print axioms Unification.RegistrationSpine.ThermalBackground.formula
#print axioms Unification.RegistrationSpine.ThermalBackground.positive
#print axioms Unification.RegistrationSpine.ThermalBackground.balanced_trap
#print axioms Unification.RegistrationSpine.ThermalBackground.blind_example
#print axioms Unification.RegistrationSpine.ThermalBackground.cancellation
#print axioms Unification.RegistrationSpine.ThermalBackground.detects_blind
#print axioms Unification.RegistrationSpine.ThermalBackground.calibrated_gap
#print axioms Unification.RegistrationSpine.ThermalBackground.agrees_with_order
#print axioms Unification.RegistrationSpine.ThermalBackground.agrees_with_loop
#print axioms Unification.RegistrationSpine.ThermalBackground.robust
