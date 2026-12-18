import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Variation during logarithmic similarity cycles

The scalar interface is designed for X = squared velocity gradient norm
and f = velocity time derivative norm. The enstrophy differential
inequality and type-I upper bound are explicit inputs. No existence or
continuation theorem for a PDE is assumed to follow from the clock.
-/

noncomputable section
namespace HilbertSpine.CycleVariation

open Filter Set MeasureTheory

def edge (T r : ℝ) (n : ℕ) := T - T * (r^n)^4

def width (T r : ℝ) (n : ℕ) := edge T r (n+1) - edge T r n

def travel (T r : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∫ s in edge T r n..edge T r (n+1), f s

/-- A period S of minus log remaining time gives the fourth-root ratio r. -/
theorem period {S : ℝ} (hS : 0 < S) :
    0 < Real.exp (-S/4) ∧ Real.exp (-S/4) < 1 ∧ Real.exp (-S/4)^4 = Real.exp (-S) := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem width_eq (T r : ℝ) (n : ℕ) :
    width T r n = T * (1 - r^4) * (r^4)^n := by
  have hpow : (r^4)^n = (r^n)^4 := by rw [← pow_mul, mul_comm 4 n, pow_mul]
  rw [width, edge, edge, pow_succ r n, hpow]
  ring

theorem total_time {T r : ℝ} (hr : 0 < r) (hlt : r < 1) :
    HasSum (width T r) T := by
  have h4 : r^4 < 1 := pow_lt_one₀ hr.le hlt (by decide)
  have h := (hasSum_geometric_of_lt_one (pow_nonneg hr.le 4) h4).mul_left (T * (1-r^4))
  have he : T * (1-r^4) * (1-r^4)⁻¹ = T := by
    rw [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h4.ne'), mul_one]
  simpa only [he, ← width_eq] using h

/-- From f² + X' ≤ C X³ and X ≤ B/z² on an interval of length at most
T z⁴, bound the *whole path length*, including motion within the interval. -/
theorem local_variation {a b z T B C : ℝ} {X X' f : ℝ → ℝ}
    (hab : a ≤ b) (hz : 0 < z) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hlen : b - a ≤ T*z^4) (hpos : 0 ≤ X b)
    (hf : IntervalIntegrable f volume a b)
    (hx : IntervalIntegrable X' volume a b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt X (X' t) t)
    (hbound : ∀ t ∈ Icc a b, 0 ≤ X t ∧ X t * z^2 ≤ B)
    (hineq : ∀ t ∈ Icc a b, f t ^ 2 + X' t ≤ C * X t ^ 3) :
    (∫ s in a..b, f s) ≤ ((T*(1+C*B^3)+B)/2)*z := by
  have hp (s : ℝ) (hs : s ∈ Icc a b) :
      2*z^3*f s + z^6*X' s ≤ 1+C*B^3 := by
    have hh := mul_le_mul_of_nonneg_left (hineq s hs) (show 0 ≤ z^6 by positivity)
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (hbound s hs).1 (sq_nonneg z)) (hbound s hs).2 3) hC
    linarith only [hh, hu, sq_nonneg (z^3*f s - 1)]
  have h := intervalIntegral.integral_mono_on hab
    ((hf.const_mul (2*z^3)).add (hx.const_mul (z^6)))
    (intervalIntegrable_const (c := 1+C*B^3)) hp
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := X) (f' := X') (by rwa [uIcc_of_le hab]) hx
  rw [intervalIntegral.integral_add (hf.const_mul _) (hx.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ht,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have hl := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 1+C*B^3 by positivity)
  have ha := mul_le_mul_of_nonneg_left (hbound a (left_mem_Icc.mpr hab)).2
    (show 0 ≤ z^4 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*z^3 by positivity)
  linarith only [h, hl, ha, mul_nonneg (show 0 ≤ z^6 by positivity) hpos]

/-- The rate X²(T-t) ≤ B² T r⁴ is the fourth power of a gradient-norm
upper bound. The geometric path bound is a conclusion, not a clock input. -/
theorem rate {T r B C : ℝ} {X X' f : ℝ → ℝ} (hT : 0 < T) (hr : 0 < r)
    (hlt : r < 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (n : ℕ)
    (hf : IntervalIntegrable f volume (edge T r n) (edge T r (n+1)))
    (hx : IntervalIntegrable X' volume (edge T r n) (edge T r (n+1)))
    (h : ∀ t ∈ Icc (edge T r n) (edge T r (n+1)),
      HasDerivAt X (X' t) t ∧ 0 ≤ X t ∧ X t ^ 2 * (T-t) ≤ B^2*T*r^4 ∧
      f t ^ 2 + X' t ≤ C * X t ^ 3) :
    travel T r f n ≤ ((T*(1+C*B^3)+B)/2)*r^n := by
  have h4 : r^4 < 1 := pow_lt_one₀ hr.le hlt (by decide)
  have hab : edge T r n ≤ edge T r (n+1) := by
    apply sub_nonneg.mp
    rw [← width, width_eq]
    exact mul_nonneg (mul_nonneg hT.le (sub_nonneg.mpr h4.le)) (by positivity)
  have hl : edge T r (n+1) - edge T r n ≤ T*(r^n)^4 := by
    unfold edge
    linarith [mul_nonneg hT.le (show 0 ≤ (r^(n+1))^4 by positivity)]
  refine local_variation hab (pow_pos hr n) hB hC hl (h _ (right_mem_Icc.mpr hab)).2.1
    hf hx (fun t ht => (h t ht).1) ?_ (fun t ht => (h t ht).2.2.2)
  intro t ht
  obtain ⟨_, hp, hu, _⟩ := h t ht
  refine ⟨hp, ?_⟩
  have hlower : T * (r^n)^4 * r^4 ≤ T - t := by
    have he := ht.2
    rw [edge, pow_succ r n, mul_pow] at he
    linarith
  have hs := (mul_le_mul_of_nonneg_left hlower (sq_nonneg (X t))).trans hu
  apply le_of_sq_le_sq _ hB
  apply le_of_mul_le_mul_right _ (show 0 < T*r^4 by positivity)
  linarith only [hs]

end HilbertSpine.CycleVariation

#print axioms HilbertSpine.CycleVariation.period
#print axioms HilbertSpine.CycleVariation.width_eq
#print axioms HilbertSpine.CycleVariation.total_time
#print axioms HilbertSpine.CycleVariation.local_variation
#print axioms HilbertSpine.CycleVariation.rate
