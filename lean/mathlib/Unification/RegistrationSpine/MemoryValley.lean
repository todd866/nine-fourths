import Unification.RegistrationSpine.MemoryThreshold

/-!
# Optimizing the second phase and following the resulting valley

At fixed first phase, the second phasor points along the residual.
The construction uses only relative phases. The real part of the first
phasor labels a curve, including the common point (1,1).
-/
namespace Unification.RegistrationSpine.MemoryValley
open PhaseMemory MemorySelection MemoryBoundary Real Set
noncomputable section

def radius (q z : ℝ) := sqrt (1+(1+q)^2-2*(1+q)*z)
def vertical (σ z : ℝ) := σ * sqrt (1-z^2)
def curve (q σ z : ℝ) : State :=
  (⟨z,vertical σ z⟩,⟨(1+q-z)/radius q z,-vertical σ z/radius q z⟩)

variable {q z σ : ℝ} {x : State}

theorem radial (l : 0 < q) (h : z ≤ 1) :
    q ≤ radius q z ∧ (radius q z)^2 = 1+(1+q)^2-2*(1+q)*z := by
  have u : q^2 ≤ 1+(1+q)^2-2*(1+q)*z := by nlinarith
  exact ⟨(sqrt_sq l.le).symm.trans_le (sqrt_le_sqrt u),sq_sqrt ((sq_nonneg _).trans u)⟩

theorem vertical_sq (s : σ^2 = 1) (h : z ∈ Icc (-1:ℝ) 1) :
    (vertical σ z)^2 = 1-z^2 := by
  rw [vertical,mul_pow,s,sq_sqrt (by nlinarith [h.1,h.2]),one_mul]

theorem valid_curve (l : 0 < q) (s : σ^2 = 1) (h : z ∈ Icc (-1:ℝ) 1) :
    Valid (curve q σ z) := by
  have u := vertical_sq s h
  obtain ⟨p,r⟩ := radial l h.2
  have v := l.trans_le p
  constructor
  · simp [curve,Complex.normSq_apply,← sq,u]
  simp [curve,Complex.normSq_apply,← sq]
  field_simp
  nlinarith

theorem residual (l : 0 < q) (valid : Valid x) (h : x.1.re ≤ 1) :
    let r := radius q x.1.re
    r * (excess q x - (r-1)^2) =
      (x.1.re+r*x.2.re-(1+q))^2 + (x.1.im+r*x.2.im)^2 := by
  intro r
  have eq : r^2 = 1+(1+q)^2-2*(1+q)*x.1.re := (radial l h).2
  obtain ⟨a,b⟩ := valid
  simp [excess,Complex.normSq_apply] at a b ⊢
  linear_combination (r-1)*a - r*(r-1)*b - (r-1)*eq

theorem curve_cost (l : 0 < q) (s : σ^2 = 1) (h : z ∈ Icc (-1:ℝ) 1) :
    excess q (curve q σ z) = (radius q z-1)^2 := by
  have v := l.trans_le (radial l h.2).1
  have eq := residual l (valid_curve l s h) h.2
  have e : radius q z * (excess q (curve q σ z) - (radius q z-1)^2) = 0 := by
    refine eq.trans ?_
    simp [curve,mul_div_cancel₀ _ v.ne']
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left v.ne')

theorem continuous_curve (l : 0 < q) (σ : ℝ) :
    ContinuousOn (curve q σ) (Icc (-1:ℝ) 1) := by
  have good (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : radius q z ≠ 0 :=
    (l.trans_le (radial l hz.2).1).ne'
  have rc : Continuous (radius q) := by unfold radius; fun_prop
  have vc : Continuous (vertical σ) := by unfold vertical; fun_prop
  have e : curve q σ = fun z : ℝ =>
      ((z:ℂ) + vertical σ z * Complex.I,
       (((1+q-z)/radius q z : ℝ):ℂ) + ((-vertical σ z/radius q z : ℝ):ℂ)*Complex.I) := by
    funext z
    apply Prod.ext <;> apply Complex.ext <;> simp [curve]
  rw [e]
  fun_prop (disch := first | assumption | exact good _ ‹_› | exact good)

theorem end_curve (l : 0 < q) (σ : ℝ) : curve q σ 1 = (1,1) := by
  have r : radius q 1 = q := by
    rw [radius,show 1+(1+q)^2-2*(1+q)*1 = q^2 by ring,sqrt_sq l.le]
  apply Prod.ext <;> apply Complex.ext <;> simp [curve,vertical,r,l.ne']

/-- A driven minimum must minimize the second phase at its first phase.
Only the first phase participates in the bias. -/
theorem on_curve {b : Bool} {η : ℝ} (l : 0 < q) (best : Best b q η x) :
    x.1.re ∈ Icc (-1:ℝ) 1 ∧ ∃ σ, σ^2 = 1 ∧ x = curve q σ x.1.re := by
  have a := best.1.1
  rw [Complex.normSq_apply] at a
  have h : x.1.re ∈ Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg x.1.im]
  let z := x.1.re
  let σ : ℝ := if 0 ≤ x.1.im then 1 else -1
  have s : σ^2 = 1 := by unfold σ; split <;> norm_num
  have w : vertical σ z = x.1.im := by
    rw [vertical,show 1-z^2 = x.1.im^2 by unfold z; nlinarith,sqrt_sq_eq_abs]
    unfold σ
    split
    · rename_i p
      rw [abs_of_nonneg p,one_mul]
    · rename_i p
      rw [abs_of_neg (not_le.mp p),neg_one_mul,neg_neg]
  have v := valid_curve l s h
  have comp := best.2 _ v
  have same : orient b (curve q σ x.1.re) = orient b x := by
    change orient b (curve q σ z) = orient b x
    simp [orient,side,curve,w]
  rw [square best.1,square v,curve_cost l s h,same] at comp
  have p := l.trans_le (radial l h.2).1
  let r := radius q z
  have zero : (x.1.re+r*x.2.re-(1+q))^2 + (x.1.im+r*x.2.im)^2 ≤ 0 := by
    rw [← show r*(excess q x-(r-1)^2) = _ from residual l best.1 h.2]
    exact mul_nonpos_of_nonneg_of_nonpos p.le (by unfold r z; linarith)
  have t : x.1.re+r*x.2.re-(1+q) = 0 := by nlinarith [sq_nonneg (x.1.im+r*x.2.im)]
  have u : x.1.im+r*x.2.im = 0 := by nlinarith [sq_nonneg (x.1.re+r*x.2.re-(1+q))]
  refine ⟨h,σ,s,Prod.ext (Complex.ext rfl w.symm) (Complex.ext ?_ ?_)⟩
  · change x.2.re = (1+q-z)/r
    apply (eq_div_iff (show r ≠ 0 from p.ne')).mpr
    unfold z
    linarith
  change x.2.im = -vertical σ z/r
  rw [w]
  exact (eq_div_iff (show r ≠ 0 from p.ne')).mpr (by linarith)

end
end Unification.RegistrationSpine.MemoryValley
#print axioms Unification.RegistrationSpine.MemoryValley.radial
#print axioms Unification.RegistrationSpine.MemoryValley.vertical_sq
#print axioms Unification.RegistrationSpine.MemoryValley.valid_curve
#print axioms Unification.RegistrationSpine.MemoryValley.residual
#print axioms Unification.RegistrationSpine.MemoryValley.curve_cost
#print axioms Unification.RegistrationSpine.MemoryValley.continuous_curve
#print axioms Unification.RegistrationSpine.MemoryValley.end_curve
#print axioms Unification.RegistrationSpine.MemoryValley.on_curve
