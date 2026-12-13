import Unification.RegistrationSpine.RecordCone
import Unification.Jacobson

/-!
# Nine single-pulse tests for a quadratic balance law

The sample family uses the four output labels of RecordCone. We identify the
form which vanishes on the samples. We reuse matrix algebra from Jacobson
without assuming a region, a metric field, a horizon or a heat law.
-/
namespace Unification.RegistrationSpine.RecordTests
open RecordCone Orientation Jacobson Matrix Real
noncomputable section

abbrev Form := Matrix (Fin 4) (Fin 4) ℝ
def quad (A : Form) (k : V) := k ⬝ᵥ (A *ᵥ k)

def axis (i : Fin 4) (s : ℝ) : V :=
  (1 : ℝ) • basisVec 0 + s • basisVec i

def blend (t : ℝ) (i j : Fin 4) : V :=
  (1+t^2) • basisVec 0 + (1-t^2) • basisVec i + (2*t) • basisVec j

/-- Six axis settings and one mixture for each of the three channel pairs. -/
def Nine (t : ℝ) (P : V → Prop) : Prop :=
  (∀ i : Fin 4, i ≠ 0 → P (axis i 1) ∧ P (axis i (-1))) ∧
  (∀ i j : Fin 4, i ≠ 0 → i < j → P (blend t i j))

theorem transfer {P Q : V → Prop} {t : ℝ} (p : Nine t P) (f : ∀ k, P k → Q k) :
    Nine t Q :=
  ⟨fun i hi => ⟨f _ (p.1 i hi).1,f _ (p.1 i hi).2⟩,
    fun i j hi ij => f _ (p.2 i j hi ij)⟩

theorem combine {P Q R : V → Prop} {t : ℝ} (p : Nine t P) (q : Nine t Q)
    (f : ∀ k, P k → Q k → R k) : Nine t R :=
  ⟨fun i hi => ⟨f _ (p.1 i hi).1 (q.1 i hi).1,f _ (p.1 i hi).2 (q.1 i hi).2⟩,
    fun i j hi ij => f _ (p.2 i j hi ij) (q.2 i j hi ij)⟩

/-- The sign converts the record convention to the repository convention. -/
theorem form_gap (k : V) : minkowskiForm k k = -gap k := by
  unfold minkowskiForm minkowskiMatrix gap
  simp [dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_four]
  ring

theorem nine_boundary (t : ℝ) : Nine t (fun k => 0 < k 0 ∧ gap k = 0) := by
  constructor
  · intro i hi
    fin_cases i <;> norm_num [axis,basisVec,Pi.single_apply,gap] at *
  · intro i j hi hij
    have jp : j ≠ 0 := by omega
    have pos : 0 < (1:ℝ)+t^2 := by positivity
    constructor
    · simpa [blend,basisVec,Pi.single_apply,Ne.symm hi,Ne.symm jp,hi,jp] using pos
    · have opts : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
      rcases opts with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        norm_num [blend,basisVec,Pi.single_apply,gap] <;> ring

theorem nine_null (t : ℝ) : Nine t IsNull := by
  apply transfer (nine_boundary t)
  rintro k ⟨h,e⟩
  refine ⟨by rw [form_gap,e,neg_zero],?_⟩
  intro z
  rw [z] at h
  exact (lt_irrefl _ h)

theorem nine_captured (u v : Axis) (rank : 0 < det (crossRead u v)) (t : ℝ) :
    Nine t (Captured u v) :=
  transfer (nine_boundary t) (fun k h => (captured_iff u v rank k).mpr ⟨h.1.le,h.2⟩)

/-- Half the unsigned transverse separation gives one possible tilt.
Every tilt with nonzero mixing works in the tensor argument. -/
def tilt (u v : Axis) := sqrt (det (crossRead u v)) / 2

def Resolves (t : ℝ) : Prop := 2*(1-t^2)*(2*t) ≠ 0

theorem tilt_resolves (u v : Axis) (rank : 0 < det (crossRead u v)) :
    Resolves (tilt u v) := by
  have hp : 0 < tilt u v := half_pos (sqrt_pos.mpr rank)
  have hu : tilt u v ≤ 1/2 := by
    unfold tilt
    rw [measured_rank,sqrt_sq_eq_abs]
    linarith [abs_sin_le_one (v.pole-u.pole)]
  have h : 0 < 1 - tilt u v ^ 2 := by nlinarith
  unfold Resolves
  positivity

/-- The six straight tests determine all diagonal sums and all three
intensity cross terms. -/
theorem straight {A : Form} (sym : A.IsSymm) {t : ℝ}
    (h : Nine t (fun k => quad A k = 0)) (i : Fin 4) (hi : i ≠ 0) :
    A i i = -A 0 0 ∧ A 0 i = 0 := by
  obtain ⟨a,b⟩ := h.1 i hi
  unfold quad axis at a b
  rw [symm_quad_two sym] at a b
  constructor <;> linarith

/-- Each additional test isolates one independent off-diagonal entry. -/
theorem isolate_mix {A : Form} (sym : A.IsSymm) (t : ℝ) (i j : Fin 4)
    (di : A i i = -A 0 0 ∧ A 0 i = 0) (dj : A j j = -A 0 0 ∧ A 0 j = 0) :
    quad A (blend t i j) = 2*(1-t^2)*(2*t)*A i j := by
  unfold quad blend
  rw [symm_quad_three sym,di.1,di.2,dj.1,dj.2]
  ring

theorem metric_line {A : Form} (sym : A.IsSymm) {t : ℝ} (ht : Resolves t)
    (h : Nine t (fun k => quad A k = 0)) :
    A = (-A 0 0) • minkowskiMatrix 4 := by
  have off : ∀ i j : Fin 4, i ≠ 0 → i < j → A i j = 0 := by
    intro i j hi hij
    have e : quad A (blend t i j) = 0 := h.2 i j hi hij
    rw [isolate_mix sym t i j (straight sym h i hi) (straight sym h j (by omega))] at e
    exact (mul_eq_zero.mp e).resolve_left ht
  have swap : ∀ i j, A i j = A j i := fun i j => congrFun (congrFun sym.eq j) i
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,minkowskiMatrix]
  by_cases eq : i = j
  · subst j
    rw [Matrix.diagonal_apply]
    by_cases hi : i = 0
    · subst i; simp
    · have hv : i.val ≠ 0 := by omega
      simp [hv,(straight sym h i hi).1]
  rw [Matrix.diagonal_apply_ne _ eq,mul_zero]
  by_cases hi : i = 0
  · subst i; exact (straight sym h j (Ne.symm eq)).2
  by_cases hj : j = 0
  · subst j; rw [swap]; exact (straight sym h i hi).2
  rcases lt_or_gt_of_ne eq with e|e
  · exact off i j hi e
  · exact (swap i j).trans (off j i hj e)

/-- Any symmetric quadratic response zero on the nine samples has one
free coefficient. A balanced calibration reads it directly. -/
theorem interval_response {A : Form} (sym : A.IsSymm) {t : ℝ} (ht : Resolves t)
    (h : Nine t (fun k => quad A k = 0)) {k : V} {lo hi : ℝ} (b : Brackets k lo hi) :
    quad A k = quad A (balanced 1) * (lo * hi) := by
  have e : balanced 1 = basisVec (0 : Fin 4) := by
    funext i
    fin_cases i <;> norm_num [balanced,basisVec,Pi.single_apply]
  have hb : quad A (balanced 1) = A 0 0 := by
    rw [e]; exact basisVec_dotProduct_mulVec A 0 0
  rw [hb,(bracket_interval b).2]
  conv_lhs => rw [metric_line sym ht h]
  unfold quad
  rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  change -A 0 0 * minkowskiForm k k = _
  rw [form_gap]
  ring

/-- Without a prior spacetime interpretation, take Q and S to be joint
quadratic responses on the measured tuple. The nine tests fix their
imbalance on every record difference, up to one joint response. -/
theorem thermal_response (Q S : Form) (hq : Q.IsSymm) (hs : S.IsSymm) (temp : ℝ)
    {t : ℝ} (ht : Resolves t) (tests : Nine t (fun k => quad Q k = temp * quad S k))
    {k : V} {lo hi : ℝ} (b : Brackets k lo hi) :
    quad Q k - temp * quad S k =
      (quad Q (balanced 1) - temp * quad S (balanced 1)) * (lo * hi) := by
  have sym : (Q - temp • S).IsSymm := by
    rw [Matrix.IsSymm,transpose_sub,transpose_smul,hq.eq,hs.eq]
  have eq : ∀ p, quad (Q - temp • S) p = quad Q p - temp * quad S p := by
    intro p
    unfold quad
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  have z : Nine t (fun p => quad (Q - temp • S) p = 0) :=
    transfer tests (fun p e => (eq p).trans (sub_eq_zero.mpr e))
  simpa only [eq] using interval_response sym ht z b

/-- On a pair of pulses the invisible term is controlled by their
interference mismatch. No physical heat law away from the cone is assumed. -/
theorem two_pulse_response {A : Form} (sym : A.IsSymm) {t : ℝ} (ht : Resolves t)
    (h : Nine t (fun k => quad A k = 0)) (a b d e f g : ℝ) :
    quad A (pulse a b d + pulse e f g) =
      4 * quad A (balanced 1) * ((a*f-b*e)^2 + (a*g-d*e)^2) := by
  have add : ∀ x y, gap (x+y) = gap x + gap y + 2*mix x y := by
    intro x y
    simp only [gap,mix,Pi.add_apply]
    ring
  rw [interval_response sym ht h (bracket_values _), (bracket_interval (bracket_values _)).2,
      add,pulse_gap,pulse_gap,pulse_mix]
  ring

end
end Unification.RegistrationSpine.RecordTests
#print axioms Unification.RegistrationSpine.RecordTests.transfer
#print axioms Unification.RegistrationSpine.RecordTests.combine
#print axioms Unification.RegistrationSpine.RecordTests.form_gap
#print axioms Unification.RegistrationSpine.RecordTests.nine_boundary
#print axioms Unification.RegistrationSpine.RecordTests.nine_null
#print axioms Unification.RegistrationSpine.RecordTests.nine_captured
#print axioms Unification.RegistrationSpine.RecordTests.tilt_resolves
#print axioms Unification.RegistrationSpine.RecordTests.straight
#print axioms Unification.RegistrationSpine.RecordTests.isolate_mix
#print axioms Unification.RegistrationSpine.RecordTests.metric_line
#print axioms Unification.RegistrationSpine.RecordTests.interval_response
#print axioms Unification.RegistrationSpine.RecordTests.thermal_response
#print axioms Unification.RegistrationSpine.RecordTests.two_pulse_response
