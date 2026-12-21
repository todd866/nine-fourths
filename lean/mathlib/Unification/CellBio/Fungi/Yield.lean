import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frequency dependence, mixtures and the yield curve

Paired founders with frequency-dependent output, the yield of a mixture against the
chord of its pure endpoints, what changing partners can and cannot explain, and a
lower bound for the error of every triple yield curve.

Was 4 modules (PairOutput, YieldCurve, GroupYield, YieldContrast); each keeps its namespace, so no theorem name changed.
-/

/-! ## Frequency dependence in paired founders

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

/-! ## What a yield curve can rule out

A comparison of a balanced mixture with the two pure populations
constrains the sum of the two rare-type advantages in the paired-founder
model. Redistributing a mixed pair's output leaves the entire yield curve
unchanged. The curve alone cannot determine both advantages.
-/

namespace CellBio.Fungi.PairOutput
variable (a b c d : ℝ)

/-- The height above the chord is exactly the sum of invasion margins
times the frequency product. -/
theorem chord_gap (x : ℝ) :
    total a b c d x - ((1-x)*total a b c d 0 + x*total a b c d 1) =
      x*(1-x)*((c-a)+(b-d)) := by
  unfold total
  ring

theorem midpoint_excess_iff :
    (total a b c d 0 + total a b c d 1)/2 < total a b c d (1/2) ↔
      0 < (c-a)+(b-d) := by
  constructor <;> intro h <;> linarith only [chord_gap a b c d (1/2), h]

/-- A linear yield model cannot supply the two strict inequalities used
by the coexistence theorem. A single midpoint equality suffices. -/
theorem linear_excludes_mutual_invasion
    (h : total a b c d (1/2) = (total a b c d 0 + total a b c d 1)/2) :
    ¬ (a < c ∧ d < b) := by
  rintro ⟨hc, hb⟩
  exact h.not_gt ((midpoint_excess_iff a b c d).mpr (add_pos (sub_pos.mpr hc) (sub_pos.mpr hb)))

theorem allocation_invisible (u x : ℝ) :
    total a (b+u) (c-u) d x = total a b c d x := by
  unfold total
  ring

/-- The two allocations give the same declining yield curve and move
initial odds of one third in opposite directions. -/
theorem same_curve_distinct_drift :
    StrictAntiOn (total 4 2 5 1) (Set.Icc 0 1) ∧
    (∀ x, total 4 2 5 1 x = total 4 4 3 1 x) ∧
    update 4 2 5 1 (1/3) > 1/3 ∧ update 4 4 3 1 (1/3) < 1/3 := by
  refine ⟨falling_total 4 2 5 1 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · intro x
    unfold total
    ring
  · norm_num [update]
  · norm_num [update]

/-- Interior mixtures cannot lie on opposite sides of the endpoint chord
for a single fixed allocation. The hypotheses can use any two frequencies. -/
theorem no_opposite_gaps {x y : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (below : total a b c d x < (1-x)*total a b c d 0 + x*total a b c d 1)
    (above : (1-y)*total a b c d 0 + y*total a b c d 1 < total a b c d y) :
    False := by
  have hn := sub_neg.mpr below
  have hp := sub_pos.mpr above
  rw [chord_gap] at hn hp
  rcases le_total 0 ((c-a)+(b-d)) with h | h
  · exact hn.not_ge (mul_nonneg (mul_pos hx.1 (sub_pos.mpr hx.2)).le h)
  · exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos hy.1 (sub_pos.mpr hy.2)).le h)

#print axioms no_opposite_gaps
#print axioms chord_gap
#print axioms midpoint_excess_iff
#print axioms linear_excludes_mutual_invasion
#print axioms allocation_invisible
#print axioms same_curve_distinct_drift
end CellBio.Fungi.PairOutput

/-! ## What changing partners can explain

All founders enter pairs with equal weight. A mixed pair contributes
the average of its two members' outputs. Pairing may depend on the
population composition. Only the three composition-specific outputs
are held fixed across populations.
-/

noncomputable section
namespace CellBio.Fungi.GroupYield

/-- The fraction v in mixed pairs can be arbitrary. The remaining
weights are determined by conservation of founders. -/
def paired (a h d x v : ℝ) := (1-x-v/2)*a + v*h + (x-v/2)*d

theorem conserved (a h d u v w : ℝ) (hw : u+v+w = 1) :
    u*a + v*h + w*d = paired a h d (w+v/2) v := by
  unfold paired
  rw [show u = 1-v-w by linarith]
  ring

theorem independent (a b c d x : ℝ) :
    paired a ((b+c)/2) d x (2*x*(1-x)) = PairOutput.total a b c d x := by
  unfold paired PairOutput.total
  ring

theorem gap (a h d x v : ℝ) :
    paired a h d x v - ((1-x)*a+x*d) = v*(h-(a+d)/2) := by
  unfold paired
  ring

/-- Even arbitrary changes of partner frequencies cannot put the two
mixtures strictly on opposite sides of the pure-population chord. -/
theorem same_side (a h d x y : ℝ) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ (paired a h d x v - ((1-x)*a+x*d)) *
        (paired a h d y w - ((1-y)*a+y*d)) := by
  rw [gap, gap, mul_mul_mul_comm]
  exact mul_nonneg (mul_nonneg hv hw) (mul_self_nonneg _)

/-- Output per founder under three independent draws. The four entries
are means conditional on seeing zero, one, two or three focal founders. -/
def triple (a b c d x : ℝ) :=
  (1-x)^3*a + 3*x*(1-x)^2*b + 3*x^2*(1-x)*c + x^3*d

theorem triple_gap (a b c d x : ℝ) :
    triple a b c d x - ((1-x)*a+x*d) =
      x*(1-x)*((1-x)*(3*b-2*a-d)+x*(3*c-a-2*d)) := by
  unfold triple
  ring

/-- The same curve also arises from independent pairs with a mixed
output that depends linearly on the surrounding composition. Biological
use requires checking that this output stays nonnegative. -/
theorem contextual_pair (a b c d x : ℝ) :
    triple a b c d x =
      paired a ((1-x)*((3*b-a)/2)+x*((3*c-d)/2)) d x (2*x*(1-x)) := by
  unfold triple paired
  ring

#print axioms conserved
#print axioms independent
#print axioms gap
#print axioms same_side
#print axioms triple_gap
#print axioms contextual_pair
end CellBio.Fungi.GroupYield

/-! ## A lower bound for the error of every triple yield curve

A contrast is a weighted sum of reported means. Choose weights for
which each of the four composition probabilities sums to zero after
weighting. The contrast then measures only residuals. Divide its
absolute value by the sum of |weight| times error bar; when that sum is
positive, the quotient is a lower bound on the common multiplier of the
error bars needed for a fit. The contrast alone bounds nothing, since
rescaling the weights rescales it. The workbook check supplies a finite
certificate separately.
-/

namespace CellBio.Fungi.GroupYield
variable {ι : Type*} (s : Finset ι) (x w : ι → ℝ)

theorem triple_contrast
    (h₀ : ∑ i ∈ s, w i * (1-x i)^3 = 0)
    (h₁ : ∑ i ∈ s, w i * (3*x i*(1-x i)^2) = 0)
    (h₂ : ∑ i ∈ s, w i * (3*(x i)^2*(1-x i)) = 0)
    (h₃ : ∑ i ∈ s, w i * (x i)^3 = 0)
    (a b c d : ℝ) :
    ∑ i ∈ s, w i * triple a b c d (x i) = 0 := by
  calc
    _ = (∑ i ∈ s, w i * (1-x i)^3)*a +
        (∑ i ∈ s, w i * (3*x i*(1-x i)^2))*b +
        (∑ i ∈ s, w i * (3*(x i)^2*(1-x i)))*c +
        (∑ i ∈ s, w i * (x i)^3)*d := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold triple
      ring
    _ = 0 := by rw [h₀, h₁, h₂, h₃]; ring

/-- The fit error at each point is bounded by t times its reported bar.
The prediction may be any function with vanishing contrast. -/
theorem error_bound (observed predicted bar : ι → ℝ) (t : ℝ)
    (hzero : ∑ i ∈ s, w i * predicted i = 0)
    (hfit : ∀ i ∈ s, |observed i - predicted i| ≤ t * bar i) :
    |∑ i ∈ s, w i * observed i| ≤ t * ∑ i ∈ s, |w i| * bar i := by
  calc
    _ = |∑ i ∈ s, w i * (observed i - predicted i)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    _ ≤ ∑ i ∈ s, |w i * (observed i - predicted i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (hfit i hi) (abs_nonneg _)

#print axioms triple_contrast
#print axioms error_bound
end CellBio.Fungi.GroupYield
