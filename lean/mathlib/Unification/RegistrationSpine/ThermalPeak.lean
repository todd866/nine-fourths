import Unification.RegistrationSpine.ThermalBackground
import Mathlib.MeasureTheory.Integral.Average

/-!
# Finite detector windows

For the equilibrium distribution, count the probability in a small
ball and divide by its volume. A trace bound gives an explicit finite
window error and the limit recovers the background-subtracted signal.
-/
namespace Unification.RegistrationSpine.ThermalPeak
open ThermalStability ThermalInterval ThermalBackground DetectorCone
open RecordCone MeasureTheory Metric Real Filter
open scoped Topology
noncomputable section

def mirror (v : V) : V := ![v 0,-v 1,-v 2,-v 3]

theorem trace_bound {v : V} (h : Generated v) (x : Plane) :
    energy v x ≤ v 0 * (Complex.normSq x.1 + Complex.normSq x.2) := by
  have m : Generated (mirror v) := by
    rw [generated_iff]
    simpa [mirror,gap] using (forward h)
  have eq : energy v x + energy (mirror v) x =
      v 0 * (Complex.normSq x.1 + Complex.normSq x.2) := by
    simp [energy,table,frame,DetectorCone.read,mirror]
    ring
  rw [← eq]
  exact le_add_of_nonneg_right (nonneg (builds frame m) x)

theorem local_energy {v : V} (h : Generated v) {r : ℝ} {x : Plane}
    (hx : x ∈ ball 0 r) : energy v x ≤ 2 * v 0 * r^2 := by
  have hy : ‖x‖ < r := by simpa [mem_ball] using hx
  have a : ‖x.1‖ < r := (norm_fst_le x).trans_lt hy
  have b : ‖x.2‖ < r := (norm_snd_le x).trans_lt hy
  apply (trace_bound h x).trans
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    show 2*v 0*r^2 = v 0*(r^2+r^2) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (norm_nonneg _) a.le _)
    (pow_le_pow_left₀ (norm_nonneg _) b.le _)) (forward h).1

variable {β : ℝ} {b v : V}

def pdf (β : ℝ) (v : V) (x : Plane) := weight β v x / Z β v

theorem normalized_pdf (hb : 0 < β) (t : Trap v) :
    Integrable (pdf β v) ∧ (∫ x, pdf β v x) = 1 := by
  obtain ⟨i,e⟩ := partition t.feasible t.interior hb
  have z : Z β v ≠ 0 := by rw [e]; have := t.interior; positivity
  refine ⟨i.div_const _,?_⟩
  unfold pdf
  rw [integral_div]
  exact div_self z

def window (β : ℝ) (v : V) (r : ℝ) := ⨍ x in ball (0:Plane) r, pdf β v x

theorem probability_per_volume (β : ℝ) (v : V) (r : ℝ) :
    window β v r = (∫ x in ball (0:Plane) r, pdf β v x) / volume.real (ball (0:Plane) r) := by
  rw [window,setAverage_eq,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem window_bounds (hb : 0 < β) (t : Trap v) {r : ℝ} (hr : 0 < r) :
    exp (-(2*β*v 0*r^2)) * density β v ≤ window β v r ∧
      window β v r ≤ density β v := by
  have pos : volume (ball (0:Plane) r) ≠ 0 := (measure_ball_pos volume 0 hr).ne'
  have hi : IntegrableOn (pdf β v) (ball 0 r) := (normalized_pdf hb t).1.integrableOn
  obtain ⟨x,hx,lo⟩ := exists_le_setAverage pos measure_ball_ne_top hi
  obtain ⟨y,_,up⟩ := exists_setAverage_le pos measure_ball_ne_top hi
  have z : 0 < Z β v := by
    rw [(partition t.feasible t.interior hb).2]
    have := t.interior
    positivity
  constructor
  · apply le_trans _ lo
    rw [density,origin,pdf,weight,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ z.le
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (local_energy t.feasible hx) hb.le]
  · apply up.trans
    rw [density,origin,pdf,weight]
    exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
        (nonneg (builds frame t.feasible) y))) z.le

theorem shrink (hb : 0 < β) (t : Trap v) :
    Tendsto (window β v) (𝓝[>] 0) (𝓝 (density β v)) := by
  have c : Continuous (fun r : ℝ => exp (-(2*β*v 0*r^2)) * density β v) := by fun_prop
  have l := c.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  unfold ContinuousWithinAt at l
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,neg_zero,
    exp_zero,one_mul] at l
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    (pos.mono fun _ hr => (window_bounds hb t hr).1)
    (pos.mono fun _ hr => (window_bounds hb t hr).2)

theorem measured_limit (hb : 0 < β) (t : Trap b) (hv : Generated v) :
    Tendsto (fun r => curvature (window β b r) (window β (b+v) r)
      (window β (b+(v+v)) r)) (𝓝[>] 0) (𝓝 (scale β * gap v)) := by
  rw [← cancellation hb t hv]
  have a := shrink hb t
  have c := shrink hb (extend t hv)
  have d := shrink hb (extend t (.add hv hv))
  exact ((d.sub (c.const_mul 2)).add a).div_const 2

end
end Unification.RegistrationSpine.ThermalPeak
#print axioms Unification.RegistrationSpine.ThermalPeak.trace_bound
#print axioms Unification.RegistrationSpine.ThermalPeak.local_energy
#print axioms Unification.RegistrationSpine.ThermalPeak.normalized_pdf
#print axioms Unification.RegistrationSpine.ThermalPeak.probability_per_volume
#print axioms Unification.RegistrationSpine.ThermalPeak.window_bounds
#print axioms Unification.RegistrationSpine.ThermalPeak.shrink
#print axioms Unification.RegistrationSpine.ThermalPeak.measured_limit
