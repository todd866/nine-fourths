import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency dependence in paired founders

Each founder encounters an independent partner from the current population.
An A founder produces a or b units with an A or B partner. A B founder
produces c or d respectively. All outputs enter one pool. Frequencies
describe expected contributions in a deterministic model. The observation
motivating the model is the sign change in relative success in Fig. 1 of
doi:10.1038/s41467-021-21050-5. The pairing law is a modelling assumption.
-/

noncomputable section
open Filter Topology
namespace CellBio.Fungi.PairOutput

variable (a b c d : ℝ)

/-- Total output per founder at B fraction x. -/
def total (x : ℝ) := a * (1-x)^2 + (b+c)*x*(1-x) + d*x^2

/-- Ratio of pooled B to pooled A output, expressed in initial B:A odds. -/
def update (r : ℝ) := r * (c + d*r) / (a + b*r)

theorem pooled_odds (x : ℝ) (hx : x < 1) :
    x * (c*(1-x)+d*x) / ((1-x)*(a*(1-x)+b*x)) =
      update a b c d (x/(1-x)) := by
  have h := (sub_pos.mpr hx).ne'
  unfold update
  rw [show c+d*(x/(1-x)) = (c*(1-x)+d*x)/(1-x) by field_simp,
      show a+b*(x/(1-x)) = (a*(1-x)+b*x)/(1-x) by field_simp]
  rw [← mul_div_assoc, div_div_div_cancel_right₀ h, div_mul_eq_mul_div, div_div]

theorem falling_total (h : b+c ≤ 2*a) (hd : 2*d < b+c) :
    StrictAntiOn (total a b c d) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_pos.mp
  have e : total a b c d x - total a b c d y =
      (y-x)*((2*a-(b+c))*(2-x-y)+(b+c-2*d)*(x+y))/2 := by unfold total; ring
  rw [e]
  have h₁ : 0 ≤ 2-x-y := by linarith [hx.2, hy.2]
  have h₂ : 0 < x+y := by linarith [hx.1]
  exact div_pos (mul_pos (sub_pos.mpr hxy) (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr h) h₁) (mul_pos (sub_pos.mpr hd) h₂))) (by norm_num)

variable {a b c d : ℝ}

/-- Exact multiplier for the residual from the interior equilibrium.
The convergence proof below bounds it along each positive orbit. -/
theorem residual (ha : 0 < a) (hd : 0 < d) (hb : d < b) {r : ℝ} (hr : 0 < r) :
    update a b c d r - (c-a)/(b-d) =
      (a+d*r)/(a+b*r) * (r-(c-a)/(b-d)) := by
  have h := sub_pos.mpr hb
  have h' : 0 < a+b*r := add_pos ha (mul_pos (hd.trans hb) hr)
  unfold update
  rw [div_sub' h'.ne', div_mul_eq_mul_div]
  apply congrArg (fun t : ℝ => t / (a+b*r))
  have hz := div_mul_cancel₀ (c-a) h.ne'
  linarith only [congrArg (fun t : ℝ => r*t) hz]

/-- When each type does better when rare, all positive finite starting odds
converge to the same equilibrium. The proof uses a start-dependent bound. -/
theorem coexistence (ha : 0 < a) (hd : 0 < d) (hc : a < c) (hb : d < b)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (update a b c d)^[n] r) atTop (𝓝 ((c-a)/(b-d))) := by
  let z := (c-a)/(b-d)
  let m := min r z
  let q := fun t : ℝ => (a+d*t)/(a+b*t)
  let u := fun n : ℕ => (update a b c d)^[n] r
  have hm : 0 < m := lt_min hr (div_pos (sub_pos.mpr hc) (sub_pos.mpr hb))
  have den (t : ℝ) (ht : 0 < t) := add_pos ha (mul_pos (hd.trans hb) ht)
  have qp (t : ℝ) (ht : 0 < t) : 0 < q t := div_pos (add_pos ha (mul_pos hd ht)) (den t ht)
  have ql (t : ℝ) (ht : 0 < t) : q t < 1 :=
    (div_lt_one (den t ht)).mpr (add_lt_add_right (mul_lt_mul_of_pos_right hb ht) _)
  have step (n : ℕ) (hn : 0 < u n) : u (n+1) - z = q (u n) * (u n - z) := by
    unfold u
    rw [Function.iterate_succ_apply']
    exact residual ha hd hb hn
  have lower (n : ℕ) : m ≤ u n := by
    induction n with
    | zero => exact min_le_left _ _
    | succ n ih =>
      have hn := hm.trans_le ih
      have hz : m ≤ z := min_le_right _ _
      nlinarith only [step n hn, mul_nonneg (qp _ hn).le (sub_nonneg.mpr ih),
        mul_nonneg (sub_nonneg.mpr (ql _ hn).le) (sub_nonneg.mpr hz)]
  have bound (n : ℕ) : |u n - z| ≤ q m ^ n * |r - z| := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hn := hm.trans_le (lower n)
      have hq : q (u n) ≤ q m := by
        apply (div_le_div_iff₀ (den _ hn) (den _ hm)).mpr
        linarith only [mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb.le))
          (sub_nonneg.mpr (lower n))]
      rw [step n hn, abs_mul, abs_of_pos (qp _ hn), pow_succ', mul_assoc]
      exact mul_le_mul hq ih (abs_nonneg _) (qp _ hm).le
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (qp _ hm).le (ql _ hm)).mul_const |r-z|
  rw [zero_mul] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact bound n) lim

#print axioms pooled_odds
#print axioms falling_total
#print axioms residual
#print axioms coexistence
end CellBio.Fungi.PairOutput
