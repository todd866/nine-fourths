import Unification.ClockHiddenCurrent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflection of first-exit paths for an oriented clock

A positive step has probability p, a negative step q. At a fixed time n we
pair each first arrival at +d with a first arrival at −d. Earlier exits are
excluded in both directions. The first-exit comparison does not require
summing over unbounded times. -/

namespace Unification.ClockTickDirection

/-- A path is ordered from the earliest step to the latest. -/
def rise : List Bool → ℕ
  | [] => 0
  | true :: l => rise l + 1
  | false :: l => rise l

def reflect (l : List Bool) : List Bool := l.map Bool.not

/-- The reflected path counts the original path's negative steps. -/
def displacement (l : List Bool) : ℤ := (rise l : ℤ) - (rise (reflect l) : ℤ)

theorem reflect_involutive (l : List Bool) : reflect (reflect l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simpa [reflect] using ih

theorem reflect_displacement (l : List Bool) :
    displacement (reflect l) = -displacement l := by
  simp [displacement, reflect_involutive]

private theorem reflect_take (l : List Bool) (k : ℕ) :
    (reflect l).take k = reflect (l.take k) := by
  simp [reflect, List.map_take]

/-- Each strictly earlier prefix stays inside the two absorbing boundaries. -/
def FirstExit (d : ℕ) (endpoint : ℤ) (l : List Bool) : Prop :=
  displacement l = endpoint ∧ ∀ k < l.length, |displacement (l.take k)| < (d : ℤ)

theorem firstExit_reflect (d : ℕ) (z : ℤ) (l : List Bool) :
    FirstExit d (-z) (reflect l) ↔ FirstExit d z l := by
  have hlen : (reflect l).length = l.length := by simp [reflect]
  simp only [FirstExit, reflect_displacement, neg_inj, hlen, reflect_take, abs_neg]

/-- Mass of the ordered path for constant forward and backward probabilities. -/
noncomputable def weight (p q : ℝ) (l : List Bool) : ℝ :=
  p ^ rise l * q ^ rise (reflect l)

/-- At displacement +d the p/q likelihood ratio depends only on d. -/
theorem weight_reflection {d : ℕ} {l : List Bool} {p q : ℝ} (hq : q ≠ 0)
    (h : displacement l = d) :
    weight p q l = (p / q) ^ d * weight p q (reflect l) := by
  have he : rise l = d + rise (reflect l) := by
    unfold displacement at h
    omega
  unfold weight
  rw [reflect_involutive, he, pow_add, pow_add, div_pow]
  field_simp

/-- Flip every step of a length-n word. -/
def flip {n : ℕ} (a : Fin n → Bool) : Fin n → Bool := fun i => !(a i)

private theorem flip_list {n : ℕ} (a : Fin n → Bool) :
    List.ofFn (flip a) = reflect (List.ofFn a) := by
  rw [reflect, List.map_ofFn]
  rfl

/-- Reflection bijects first exits of either sign at the same time. -/
def exitEquiv (n d : ℕ) :
    {a : Fin n → Bool // FirstExit d (d : ℤ) (List.ofFn a)} ≃
    {a : Fin n → Bool // FirstExit d (-(d : ℤ)) (List.ofFn a)} where
  toFun a := ⟨flip a.val, by rw [flip_list, firstExit_reflect]; exact a.property⟩
  invFun a := ⟨flip a.val, by
    rw [flip_list]
    simpa only [neg_neg] using (firstExit_reflect d (-(d : ℤ)) (List.ofFn a.val)).mpr a.property⟩
  left_inv a := by ext i; simp [flip]
  right_inv a := by ext i; simp [flip]

/-- The total probability mass with a given first-exit time and endpoint. -/
noncomputable def exitMass (p q : ℝ) (n d : ℕ) (z : ℤ) : ℝ := by
  classical
  exact ∑ a : {a : Fin n → Bool // FirstExit d z (List.ofFn a)}, weight p q (List.ofFn a.val)

theorem exitMass_odds {p q : ℝ} (hq : q ≠ 0) (n d : ℕ) :
    exitMass p q n d d = (p / q) ^ d * exitMass p q n d (-(d : ℤ)) := by
  classical
  unfold exitMass
  rw [Finset.mul_sum]
  let f := fun a : {a : Fin n → Bool // FirstExit d (-(d : ℤ)) (List.ofFn a)} =>
    (p / q) ^ d * weight p q (List.ofFn a.val)
  refine (Finset.sum_congr rfl (fun a _ => ?_)).trans ((exitEquiv n d).sum_comp f)
  change weight p q (List.ofFn a.val) = (p / q) ^ d * weight p q (List.ofFn (flip a.val))
  rw [flip_list]
  exact weight_reflection hq a.property.1

/-- Conditional on a first exit at time n of positive total mass, the probability
of a backward tick after fifteen net steps is independent of n. -/
theorem wrong_tick_probability {p q : ℝ} (hq : q ≠ 0) (n : ℕ)
    (hb : 0 < exitMass p q n 15 (-15)) (hr : 0 ≤ p / q) :
    exitMass p q n 15 (-15) /
        (exitMass p q n 15 15 + exitMass p q n 15 (-15)) = 1 / (1 + (p / q)^15) := by
  have odds : exitMass p q n 15 15 = (p / q) ^ 15 * exitMass p q n 15 (-15) := by
    simpa using (exitMass_odds (p := p) hq n 15)
  rw [odds]
  have hden : 0 < 1 + (p / q)^15 := by positivity
  have h : (p / q)^15 * exitMass p q n 15 (-15) + exitMass p q n 15 (-15) =
      (1 + (p / q)^15) * exitMass p q n 15 (-15) := by ring
  rw [h]
  field_simp

/-- The clock's winding channel gives exactly the original readout throughout
every finite path, including all prefixes before a counted tick. -/
theorem tick_prefixes_invisible (z : ClockHiddenCurrent.Preparation) (l : List Bool) :
    (fun k : ℕ => ClockHiddenCurrent.readout
      (z + displacement (l.take k) • ClockHiddenCurrent.step)) =
      fun _ => ClockHiddenCurrent.readout z :=
  ClockHiddenCurrent.path_record_unchanged (fun _ => z) (fun k => displacement (l.take k))

/-- Both signed ticks are closed circuits of the physical hidden-state ring;
their sign requires a separate winding counter. -/
theorem tick_returns_to_start {l : List Bool} (z : ClockHiddenCurrent.Preparation)
    (h : FirstExit 15 15 l ∨ FirstExit 15 (-15) l) :
    z + displacement l • ClockHiddenCurrent.step = z := by
  have hpos : (15 : ℤ) • ClockHiddenCurrent.step = 0 := by
    rw [show (15 : ℤ) = ((15 : ℕ) : ℤ) from rfl, natCast_zsmul,
      ← ClockHiddenCurrent.step_order, addOrderOf_nsmul_eq_zero]
  rcases h with h | h
  · rw [h.1, hpos, add_zero]
  · rw [h.1, neg_zsmul, hpos, neg_zero, add_zero]

/-- The embedded jump chain of a constant-rate ring has the same odds ratio
as the microscopic rates u and v. -/
theorem embedded_odds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u / (u + v)) / (v / (u + v)) = u / v := by
  have hsum : u + v ≠ 0 := (add_pos hu hv).ne'
  field_simp

/-- Under local detailed balance, a positive step exports kT·log(p/q) to the
bath and a negative step exports its negative. This endpoint-weighted average
is conditional on first exit at the fixed time n. -/
theorem mean_tick_heat {p q : ℝ} (hq : q ≠ 0) (n : ℕ) (kT : ℝ)
    (hb : 0 < exitMass p q n 15 (-15)) (hr : 0 ≤ p / q) :
    ((exitMass p q n 15 15 - exitMass p q n 15 (-15)) /
        (exitMass p q n 15 15 + exitMass p q n 15 (-15))) * (15 * kT * Real.log (p/q)) =
      (1 - 2 / (1 + (p/q)^15)) * (15 * kT * Real.log (p/q)) := by
  have odds : exitMass p q n 15 15 = (p / q) ^ 15 * exitMass p q n 15 (-15) := by
    simpa using (exitMass_odds (p := p) hq n 15)
  rw [odds]
  have hrpow : 0 ≤ (p/q)^15 := by positivity
  have hsum : (p/q)^15 * exitMass p q n 15 (-15) + exitMass p q n 15 (-15) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hrpow hb.le) hb).ne'
  have hunit : 1 + (p/q)^15 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos hrpow).ne'
  congr 1
  generalize (p / q) ^ 15 = r at hsum hunit ⊢
  rw [sub_div' hunit, div_eq_div_iff hsum hunit]
  ring

end Unification.ClockTickDirection

#print axioms Unification.ClockTickDirection.exitEquiv
#print axioms Unification.ClockTickDirection.weight_reflection
#print axioms Unification.ClockTickDirection.exitMass_odds
#print axioms Unification.ClockTickDirection.wrong_tick_probability

#print axioms Unification.ClockTickDirection.tick_returns_to_start
#print axioms Unification.ClockTickDirection.mean_tick_heat
