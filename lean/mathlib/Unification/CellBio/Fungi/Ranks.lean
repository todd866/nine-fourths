import Unification.Anthro.Price
import Unification.CellBio.Fungi.Yield

/-!
# Rank order under selection, switching and drift

When a shared law keeps two lines in the same order, what a reported reversal excludes,
and how large a rank change neutral resampling can produce.

Was 3 modules (NeutralDrift, RankReversal, SharedSchedule); each keeps its namespace, so no theorem name changed.
-/

/-! ## Large rank changes under drift

For two observed fractions, a gap threshold strictly between zero and one
distinguishes the two opposite fixation outcomes. Bound the discrepancy before fixation by the
remaining within-line variation. The bound itself allows dependence.
-/

noncomputable section
namespace CellBio.Fungi.NeutralDrift

open Unification.Anthro.Price
variable {ι : Type*}

def gap (d x y : ℝ) : ℝ := if d ≤ x-y then 1 else 0

theorem gap_error {d x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    min d (1-d) * |gap d x y - x*(1-y)| ≤ x*(1-x) + y*(1-y) := by
  have bx := sub_nonneg.mpr hx.2
  have by' := sub_nonneg.mpr hy.2
  have hp := mul_nonneg hx.1 by'
  have hm := le_min hd.1 (sub_nonneg.mpr hd.2)
  unfold gap
  split
  next h =>
    have h₁ : x*(1-y) ≤ 1 := by nlinarith [mul_nonneg hx.1 hy.1, hx.2]
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    have h₂ := (min_le_left d (1-d)).trans h
    have h₃ : min d (1-d) ≤ x := by linarith [hy.1]
    have h₄ : min d (1-d) ≤ 1-y := by linarith [hx.2]
    nlinarith only [mul_le_mul_of_nonneg_right h₃ bx, mul_le_mul_of_nonneg_right h₄ hy.1,
      mul_nonneg hm (mul_nonneg bx hy.1)]
  next h =>
    rw [zero_sub, abs_neg, abs_of_nonneg hp]
    have h₁ : min d (1-d) ≤ 1-x+y := by linarith [min_le_right d (1-d)]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hp,
      mul_nonneg (mul_nonneg hx.1 hy.1) bx, mul_nonneg (mul_nonneg hy.1 by') bx]

theorem mean_gap_error (s : Finset ι) (w x y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc (0 : ℝ) 1) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    min d (1-d) * |wMean s w (fun i => gap d (x i) (y i)) -
      wMean s w (fun i => x i*(1-y i))| ≤
      wMean s w (fun i => x i*(1-x i)) + wMean s w (fun i => y i*(1-y i)) := by
  rw [← wMean_sub, ← wMean_add]
  unfold wMean
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (le_min hd.1 (sub_nonneg.mpr hd.2))) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_of_nonneg (hw i hi), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gap_error (hx i hi) (hy i hi) hd) (hw i hi)

/-- Conditional first and second moments suffice for one neutral step. -/
theorem variation_decay (s : Finset ι) (w z : ι → ℝ) (p c : ℝ)
    (h₁ : wMean s w z = p)
    (h₂ : wMean s w (fun i => z i * z i) = p*p + c*p*(1-p)) :
    wMean s w (fun i => z i*(1-z i)) = (1-c)*p*(1-p) := by
  simp_rw [mul_sub, mul_one]
  rw [wMean_sub, h₁, h₂]
  ring

#print axioms gap_error
#print axioms mean_gap_error
#print axioms variation_decay
end CellBio.Fungi.NeutralDrift

/-! ## What a reversal of lineage ranks rules out

The same paired-founder update applied for the same number of steps
preserves the order of nonnegative starting odds. The second result gives
the exact uniform error criterion for the larger class of all monotone
frequency predictors, with starting frequencies taken as given.
-/

namespace CellBio.Fungi.RankReversal

open PairOutput

variable {a b c d r s : ℝ}

theorem update_order (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hrs : r ≤ s) :
    0 ≤ update a b c d r ∧ update a b c d r ≤ update a b c d s := by
  have hs := hr.trans hrs
  unfold update
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_nonneg (sub_nonneg.mpr hrs)
      (show 0 ≤ a*c + a*d*(r+s) + b*d*r*s by positivity)
    linarith only [h]

theorem iterate_order (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) :
    0 ≤ (update a b c d)^[n] r ∧
      (update a b c d)^[n] r ≤ (update a b c d)^[n] s := by
  induction n with
  | zero => exact ⟨hr, hrs⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact update_order ha hb hc hd ih.1 ih.2

/-- A monotone predictor with values in the unit interval exists exactly
when no ordered pair has a downward gap greater than twice the error. -/
theorem fit_iff {ι : Type*} (x y : ι → ℝ) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    {e : ℝ} (he : 0 ≤ e) :
    (∃ f : ℝ → ℝ, Monotone f ∧ (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, |f (x i) - y i| ≤ e) ↔
    ∀ i j, x i ≤ x j → y i ≤ y j + 2 * e := by
  constructor
  · rintro ⟨f, hf, _, herr⟩ i j hij
    linarith only [(abs_le.mp (herr i)).1, (abs_le.mp (herr j)).2, hf hij]
  · intro h
    let S := fun t : ℝ => {z : ℝ | z = 0 ∨ ∃ i, x i ≤ t ∧ z = y i - e}
    have ne (t : ℝ) : (S t).Nonempty := ⟨0, Or.inl rfl⟩
    have ub (t : ℝ) : ∀ z ∈ S t, z ≤ 1 := by
      rintro z (rfl | ⟨i, _, rfl⟩)
      · exact zero_le_one
      · exact (sub_le_self _ he).trans (hy i).2
    have bd (t : ℝ) : BddAbove (S t) := ⟨1, fun {z} hz => ub t z hz⟩
    refine ⟨fun t => sSup (S t), ?_, ?_, ?_⟩
    · intro u v huv
      apply csSup_le_csSup (bd v) (ne u)
      rintro z (rfl | ⟨i, hi, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi.trans huv, rfl⟩
    · intro t
      exact ⟨le_csSup (bd t) (Or.inl rfl), csSup_le (ne t) (ub t)⟩
    · intro j
      apply abs_le.mpr
      constructor
      · have hl : y j - e ≤ sSup (S (x j)) :=
          le_csSup (bd _) (Or.inr ⟨j, le_rfl, rfl⟩)
        linarith only [hl]
      · apply sub_le_iff_le_add.mpr
        apply csSup_le (ne _)
        rintro z (rfl | ⟨i, hi, rfl⟩)
        · exact add_nonneg he (hy j).1
        · linarith only [h i j hi]

/-- Even if both observations can move, a large enough reversal survives.
Only order preservation on the two latent points is required. -/
theorem two_time_bound {x₁ x₂ y₁ y₂ u v p q e : ℝ}
    (hx₁ : |u - x₁| ≤ e) (hx₂ : |v - x₂| ≤ e)
    (hy₁ : |p - y₁| ≤ e) (hy₂ : |q - y₂| ≤ e)
    (h : u ≤ v → p ≤ q) :
    min (x₂ - x₁) (y₁ - y₂) ≤ 2 * e := by
  rcases le_total u v with huv | hvu
  · exact (min_le_right _ _).trans (by
      linarith only [h huv, (abs_le.mp hy₁).1, (abs_le.mp hy₂).2])
  · exact (min_le_left _ _).trans (by
      linarith only [hvu, (abs_le.mp hx₁).2, (abs_le.mp hx₂).1])

/-- Express the iterated odds in frequency units for two mixed starts. -/
theorem forecast_order {x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) (n : ℕ) :
    let u := (update a b c d)^[n] (x / (1-x))
    let v := (update a b c d)^[n] (y / (1-y))
    u / (1+u) ≤ v / (1+v) := by
  have hp := sub_pos.mpr (hxy.trans_lt hy)
  have ho : x / (1-x) ≤ y / (1-y) := by
    apply (div_le_div_iff₀ hp (sub_pos.mpr hy)).mpr
    linarith only [hxy]
  obtain ⟨hu, huv⟩ := iterate_order ha hb hc hd (div_nonneg hx hp.le) ho n
  have hv := hu.trans huv
  dsimp only
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [huv]

#print axioms two_time_bound
#print axioms forecast_order
#print axioms update_order
#print axioms iterate_order
#print axioms fit_iff

end CellBio.Fungi.RankReversal

/-! ## Can a changing common environment explain mixed rank changes?

Each round has its own paired-founder outputs and two switching probabilities.
The schedule is shared by all lines. Work with finite B:A odds, excluding
certain A-to-B conversion so that no denominator vanishes. Positive a and c
guarantee a strictly increasing selection step. The switching step may
preserve, erase or reverse that order.
-/

noncomputable section

namespace CellBio.Fungi.SharedSchedule

open PairOutput

structure Round where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  u : ℝ
  v : ℝ
  ha : 0 < a
  hb : 0 ≤ b
  hc : 0 < c
  hd : 0 ≤ d
  hu : 0 ≤ u
  hu' : u < 1
  hv : 0 ≤ v
  hv' : v ≤ 1

def step (t : Round) (r : ℝ) : ℝ :=
  let z := update t.a t.b t.c t.d r
  (t.u + (1-t.v)*z) / (1-t.u + t.v*z)

def run (ts : List Round) (r : ℝ) : ℝ :=
  ts.foldl (fun x t => step t x) r

def orientation (ts : List Round) : ℝ :=
  (ts.map (fun t => 1-t.u-t.v)).prod

variable {r s : ℝ}

private lemma selected (t : Round) (hr : 0 ≤ r) :
    0 ≤ update t.a t.b t.c t.d r :=
  (RankReversal.update_order t.ha t.hb t.hc.le t.hd hr le_rfl).1

theorem step_nonneg (t : Round) (hr : 0 ≤ r) : 0 ≤ step t r :=
  div_nonneg (add_nonneg t.hu (mul_nonneg (sub_nonneg.mpr t.hv') (selected t hr)))
    (add_nonneg (sub_nonneg.mpr t.hu'.le) (mul_nonneg t.hv (selected t hr)))

theorem selection_gap (t : Round) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ w : ℝ, 0 < w ∧
      update t.a t.b t.c t.d s - update t.a t.b t.c t.d r = w * (s-r) := by
  have dr := add_pos_of_pos_of_nonneg t.ha (mul_nonneg t.hb hr)
  have ds := add_pos_of_pos_of_nonneg t.ha (mul_nonneg t.hb hs)
  refine ⟨(t.a*t.c + t.a*t.d*(r+s) + t.b*t.d*r*s) /
    ((t.a+t.b*s)*(t.a+t.b*r)), ?_, ?_⟩
  · exact div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos t.ha t.hc) (mul_nonneg (mul_nonneg t.ha.le t.hd) (add_nonneg hr hs)))
      (mul_nonneg (mul_nonneg (mul_nonneg t.hb t.hd) hr) hs)) (mul_pos ds dr)
  · unfold update
    rw [div_mul_eq_mul_div, eq_div_iff (mul_pos ds dr).ne', sub_mul,
      ← mul_assoc, div_mul_cancel₀ _ ds.ne',
      mul_comm (t.a + t.b*s) (t.a + t.b*r), ← mul_assoc, div_mul_cancel₀ _ dr.ne']
    ring

theorem step_gap (t : Round) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ w : ℝ, 0 < w ∧ step t s - step t r = w * (1-t.u-t.v) * (s-r) := by
  obtain ⟨w, hw, he⟩ := selection_gap t hr hs
  let z := update t.a t.b t.c t.d
  have den (x : ℝ) (hx : 0 ≤ x) : 0 < 1-t.u + t.v*z x :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr t.hu') (mul_nonneg t.hv (selected t hx))
  have dr := den r hr
  have ds := den s hs
  let D := (1-t.u+t.v*z s)*(1-t.u+t.v*z r)
  refine ⟨w / D, div_pos hw (mul_pos ds dr), ?_⟩
  calc
    _ = (1-t.u-t.v) * (z s - z r) / D := by
      change (t.u+(1-t.v)*z s)/(1-t.u+t.v*z s) -
        (t.u+(1-t.v)*z r)/(1-t.u+t.v*z r) = _
      unfold D
      field_simp
      ring
    _ = _ := by
      change z s - z r = _ at he
      rw [he]
      ring

/-- One product, independent of the starting pair, determines every rank change. -/
theorem run_gap (ts : List Round) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ w : ℝ, 0 < w ∧ run ts s - run ts r = w * orientation ts * (s-r) := by
  induction ts generalizing r s with
  | nil => exact ⟨1, one_pos, by simp [run, orientation]⟩
  | cons t ts ih =>
    obtain ⟨a, ha, h⟩ := step_gap t hr hs
    obtain ⟨b, hb, g⟩ := ih (step_nonneg t hr) (step_nonneg t hs)
    refine ⟨a*b, mul_pos ha hb, ?_⟩
    change run ts (step t s) - run ts (step t r) = _
    rw [g, h]
    simp only [orientation, List.map_cons, List.prod_cons]
    ring

#print axioms step_nonneg
#print axioms selection_gap
#print axioms step_gap
#print axioms run_gap

end CellBio.Fungi.SharedSchedule
