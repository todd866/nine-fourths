import Unification.CellBio.Fungi.RankReversal

/-!
# Can a changing common environment explain mixed rank changes?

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
