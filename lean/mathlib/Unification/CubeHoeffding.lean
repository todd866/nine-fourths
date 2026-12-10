import Unification.CubeConcentration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-
# Hoeffding's inequality on a binary cube

A Rademacher sum `Z = Σ_i b_i x_i` adds the `+1`/`-1` values of the coordinates with weights
`b_i`. Its variance under the uniform average is `σ² = Σ_i b_i²`. Hoeffding's inequality bounds
the tail of such a sum by a Gaussian one: the fraction of cube points where `Z` reaches `t` is
at most `exp(-t² / (2σ²))`. The proof multiplies the indicator by an exponential, averages, and
chooses the exponential.

**THEOREM**. For every real `λ`, the average of `exp(λZ)` is the product of `cosh(λ b_i)` over
the coordinates (`E_exp_radSum`) and is at most `exp(λ²σ² / 2)` (`E_exp_radSum_le`). For `t ≥ 0`
and `σ² > 0`, the fraction of cube points with `t ≤ Z x` is at most `exp(-t² / (2σ²))`
(`hoeffding`), and the fraction with `t ≤ |Z x|` is at most twice that (`hoeffding_abs`). With
unit weights on `n` coordinates, the fraction of points whose sum of `±1` exceeds `t√n` in
absolute value is at most `2 exp(-t²/2)`, for every `n` (`majority_margin`). The fraction is `E`
of the indicator, as in `Unification.CubeConcentration`.

The coordinates are independent under the uniform average, so averaging `exp(λZ)` splits off one
coordinate at a time and turns the sum into a product (`cube_induction`, `E_option`). Since
`cosh x ≤ exp(x²/2)`, the product is at most `exp(λ²σ²/2)`. On the event `t ≤ Z x` the indicator
is at most `exp(λ(Z x - t))` for `λ ≥ 0`, so the fraction is at most
`exp(λ²σ²/2 - λt)`, which is `tail_le_exp`; `λ = t/σ²` gives the minimum, `exp(-t²/(2σ²))`. The
two-sided bound adds the two one-sided bounds along the reflection `Z ↦ -Z`. The last statement is
the two-sided bound with `b_i = 1` on `Fin n`, where `σ² = n`.

**BRIDGE**. Hoeffding (1963) proved the tail bound for sums of independent bounded variables;
Chernoff (1952) is the exponential-moment method it is proved by.

**THESIS**. Repeating one binary coordinate `n` times gives a space where almost every point sits
within `O(√n)` of the balance, which is concentration of measure.
-/

namespace Unification.CubeHoeffding

open Unification.CubeFourier
open Unification.CubeHypercontractive
open Unification.CubeInduction

open Finset

open scoped BigOperators

universe u

noncomputable section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ## The exponential moment of a Rademacher sum -/

/-- **THEOREM**. The exponential moment factors over the coordinates:
`E[exp(λ Z)] = ∏_i cosh(λ b_i)`. -/
theorem E_exp_radSum (b : ι → ℝ) (mu : ℝ) :
    E (fun x => Real.exp (mu * radSum b x)) = ∏ i, Real.cosh (mu * b i) := by
  revert b
  refine cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ b : α → ℝ, E (fun x => Real.exp (mu * radSum b x)) = ∏ i, Real.cosh (mu * b i)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα b
    have h1 := hα (b ∘ e)
    rw [show (fun x => Real.exp (mu * radSum (b ∘ e) x)) =
      fun x => Real.exp (mu * radSum b (x ∘ e.symm)) from
      funext fun x => by rw [HC.radSum_comp_equiv]] at h1
    have hp : (∏ i, Real.cosh (mu * (b ∘ e) i)) = ∏ j, Real.cosh (mu * b j) :=
      Equiv.prod_comp e (fun j => Real.cosh (mu * b j))
    rwa [E_comp_equiv e (fun z => Real.exp (mu * radSum b z)), hp] at h1
  · intro α _ _ _ b
    rw [E_of_isEmpty _ (fun _ => true)]
    simp [radSum]
  · intro α _ _ ih b
    rw [E_option, HC.E_half_add]
    have hfun : (fun x => (Real.exp (mu * radSum b (ocons true x)) +
        Real.exp (mu * radSum b (ocons false x))) / 2) =
        fun x => Real.cosh (mu * b none) * Real.exp (mu * radSum (fun i => b (some i)) x) := by
      funext x
      simp only [HC.radSum_ocons, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
      rw [show mu * (radSum (fun i => b (some i)) x + b none) =
        mu * radSum (fun i => b (some i)) x + mu * b none from by ring,
        show mu * (radSum (fun i => b (some i)) x + -b none) =
        mu * radSum (fun i => b (some i)) x - mu * b none from by ring,
        Real.exp_add, Real.exp_sub, Real.cosh_eq, Real.exp_neg]
      ring
    rw [hfun, E_smul, ih, Fintype.prod_option]

/-- **THEOREM**. For every real `λ`, `E[exp(λ Z)] ≤ exp(λ² σ² / 2)` where `σ² = Σ_i b_i²`. -/
theorem E_exp_radSum_le (b : ι → ℝ) (mu : ℝ) :
    E (fun x => Real.exp (mu * radSum b x)) ≤ Real.exp (mu ^ 2 * pow_sum b 2 / 2) := by
  rw [E_exp_radSum]
  calc (∏ i, Real.cosh (mu * b i)) ≤ ∏ i, Real.exp ((mu * b i) ^ 2 / 2) :=
        Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le)
          (fun i _ => Real.cosh_le_exp_half_sq _)
    _ = Real.exp (∑ i, (mu * b i) ^ 2 / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (mu ^ 2 * pow_sum b 2 / 2) := by
        apply congrArg Real.exp
        rw [pow_sum, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ## The tails -/

/-- **THEOREM**. Markov's step with an exponential: for `λ ≥ 0`, the fraction of cube points
with `t ≤ Z x` is at most `exp(λ² σ² / 2 - λ t)`. -/
theorem tail_le_exp (b : ι → ℝ) {t mu : ℝ} (hmu : 0 ≤ mu) :
    E (fun x => if t ≤ radSum b x then (1 : ℝ) else 0) ≤
      Real.exp (mu ^ 2 * pow_sum b 2 / 2 - mu * t) := by
  have hpoint : ∀ x : ι → Bool,
      (if t ≤ radSum b x then (1 : ℝ) else 0) ≤ Real.exp (mu * (radSum b x - t)) := by
    intro x
    split_ifs with h
    · have h0 : 0 ≤ mu * (radSum b x - t) := mul_nonneg hmu (by linarith)
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (mu * (radSum b x - t)) := Real.exp_le_exp.mpr (by linarith)
    · exact (Real.exp_pos _).le
  calc E (fun x => if t ≤ radSum b x then (1 : ℝ) else 0) ≤
        E (fun x => Real.exp (mu * (radSum b x - t))) := E_mono hpoint
    _ = Real.exp (-(mu * t)) * E (fun x => Real.exp (mu * radSum b x)) := by
        rw [show (fun x => Real.exp (mu * (radSum b x - t))) =
          fun x => Real.exp (-(mu * t)) * Real.exp (mu * radSum b x) from funext fun x => by
            rw [show mu * (radSum b x - t) = mu * radSum b x + -(mu * t) from by ring, Real.exp_add]
            ring]
        rw [E_smul]
    _ ≤ Real.exp (-(mu * t)) * Real.exp (mu ^ 2 * pow_sum b 2 / 2) :=
        mul_le_mul_of_nonneg_left (E_exp_radSum_le b mu) (Real.exp_pos _).le
    _ = Real.exp (mu ^ 2 * pow_sum b 2 / 2 - mu * t) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **THEOREM**. For `t ≥ 0` and `σ² = Σ_i b_i² > 0`, the fraction of cube points with
`t ≤ Z x` is at most `exp(-t² / (2σ²))`. -/
theorem hoeffding (b : ι → ℝ) (hσ : 0 < pow_sum b 2) {t : ℝ} (ht : 0 ≤ t) :
    E (fun x => if t ≤ radSum b x then (1 : ℝ) else 0) ≤
      Real.exp (-(t ^ 2 / (2 * pow_sum b 2))) := by
  have hs : pow_sum b 2 ≠ 0 := hσ.ne'
  have key : (t / pow_sum b 2) ^ 2 * pow_sum b 2 / 2 - t / pow_sum b 2 * t =
      -(t ^ 2 / (2 * pow_sum b 2)) := by
    field_simp
    ring
  refine (tail_le_exp b (mu := t / pow_sum b 2) (div_nonneg ht hσ.le)).trans ?_
  rw [key]

omit [DecidableEq ι] in
/-- **THEOREM**. Negating the weights negates the sum. -/
theorem radSum_neg (b : ι → ℝ) (x : ι → Bool) : radSum (-b) x = -radSum b x := by
  unfold radSum
  calc ∑ i, -b i * sgn (x i) = ∑ i, ((0 : ℝ) - b i * sgn (x i)) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, (0 : ℝ) - ∑ i, b i * sgn (x i) :=
        Finset.sum_sub_distrib (fun i => (0 : ℝ)) (fun i => b i * sgn (x i))
    _ = -∑ i, b i * sgn (x i) := by simp

omit [DecidableEq ι] in
/-- **THEOREM**. Negating the weights leaves `σ²` unchanged. -/
theorem pow_sum_neg (b : ι → ℝ) : pow_sum (-b) 2 = pow_sum b 2 := by
  unfold pow_sum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

/-- **THEOREM**. For `t ≥ 0` and `σ² = Σ_i b_i² > 0`, the fraction of cube points with
`t ≤ |Z x|` is at most `2 exp(-t² / (2σ²))`. -/
theorem hoeffding_abs (b : ι → ℝ) (hσ : 0 < pow_sum b 2) {t : ℝ} (ht : 0 ≤ t) :
    E (fun x => if t ≤ |radSum b x| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(t ^ 2 / (2 * pow_sum b 2))) := by
  have h1 := hoeffding b hσ ht
  have h2 := hoeffding (-b) (by rw [pow_sum_neg]; exact hσ) ht
  simp only [radSum_neg, pow_sum_neg] at h2
  have hu : E (fun x => if t ≤ |radSum b x| then (1 : ℝ) else 0) ≤
      E (fun x => (if t ≤ radSum b x then (1 : ℝ) else 0) +
        (if t ≤ -radSum b x then (1 : ℝ) else 0)) := by
    apply E_mono
    intro x
    by_cases hx : 0 ≤ radSum b x
    · rw [abs_of_nonneg hx]
      split_ifs <;> norm_num
    · rw [abs_of_neg (by linarith : radSum b x < 0)]
      split_ifs <;> norm_num
  rw [E_add] at hu
  linarith

/-- **THEOREM**. With unit weights on `n` coordinates, the fraction of cube points whose sum of
`±1` exceeds `t√n` in absolute value is at most `2 exp(-t²/2)`, for every `n`. -/
theorem majority_margin (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    E (fun x : Fin n → Bool => if t * Real.sqrt n < |∑ i, sgn (x i)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(t ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [E_of_isEmpty _ (fun _ => true)]
    simp
    exact (Real.exp_pos (-(t ^ 2 / 2))).le
  · have hs : pow_sum (fun _ : Fin n => (1 : ℝ)) 2 = n := by
      simp [pow_sum]
    have h := hoeffding_abs (fun _ : Fin n => (1 : ℝ)) (by rw [hs]; exact Nat.cast_pos.mpr hn)
      (mul_nonneg ht (Real.sqrt_nonneg n))
    rw [hs] at h
    calc E (fun x : Fin n → Bool => if t * Real.sqrt n < |∑ i, sgn (x i)| then (1 : ℝ) else 0) ≤
          E (fun x : Fin n → Bool =>
            if t * Real.sqrt n ≤ |radSum (fun _ : Fin n => (1 : ℝ)) x| then (1 : ℝ) else 0) := by
          apply E_mono
          intro x
          simp only [radSum, one_mul]
          split_ifs with h h'
          · norm_num
          · linarith
          · norm_num
          · norm_num
      _ ≤ 2 * Real.exp (-((t * Real.sqrt n) ^ 2 / (2 * (n : ℝ)))) := h
      _ = 2 * Real.exp (-(t ^ 2 / 2)) := by
          have hsq : (t * Real.sqrt n) ^ 2 = t ^ 2 * (n : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          have hdiv : (t ^ 2 * (n : ℝ)) / (2 * (n : ℝ)) = t ^ 2 / 2 := by
            field_simp
          rw [hsq, hdiv]

end

end Unification.CubeHoeffding

#print axioms Unification.CubeHoeffding.E_exp_radSum
#print axioms Unification.CubeHoeffding.E_exp_radSum_le
#print axioms Unification.CubeHoeffding.tail_le_exp
#print axioms Unification.CubeHoeffding.hoeffding
#print axioms Unification.CubeHoeffding.radSum_neg
#print axioms Unification.CubeHoeffding.pow_sum_neg
#print axioms Unification.CubeHoeffding.hoeffding_abs
#print axioms Unification.CubeHoeffding.majority_margin

/-
## REPORT

**THEOREM**. New in this module, on top of `Unification.CubeFourier`, `Unification.CubeInduction`
and `Unification.CubeHypercontractive`: `E_exp_radSum`, `E_exp_radSum_le`, `tail_le_exp`,
`hoeffding`, `radSum_neg`, `pow_sum_neg`, `hoeffding_abs` and `majority_margin`. Nothing is
ported, and nothing from the earlier modules is reproved. `E_exp_radSum` is the product form
named in the brief, by induction over the coordinates with `cube_induction` and `E_option`;
`E_exp_radSum_le` follows from it by `cosh x ≤ exp(x²/2)`. `tail_le_exp` is the Markov step that
`hoeffding` shares with any other choice of `λ`; `radSum_neg` and `pow_sum_neg` are the reflection
`Z ↦ -Z` that `hoeffding_abs` uses. The moment route through `E_radSum_pow_le` is not used.

`majority_margin` is stated with a strict inequality, `t√n < |∑ i, sgn (x i)|`, where the brief
says "exceeds". With `t√n ≤ |∑ i, sgn (x i)|` the statement would be false at `n = 0`: the sum is
`0` at the single point, the event is `0 ≤ 0` and holds, the fraction is `1`, and `2 exp(-t²/2)`
is below `1` for `t > √(2 log 2)`. For `n ≥ 1` the non-strict event contains the strict one, so
the same bound `2 exp(-t²/2)` holds for the non-strict event there too; the proof passes through
that non-strict bound. The statement is written with the sum `∑ i, sgn (x i)`, which is `radSum`
at the constant weights `1`.

`hoeffding` and `hoeffding_abs` carry the hypothesis `σ² > 0` of the brief, since the bound
`exp(-t²/(2σ²))` is not defined by that formula at `σ² = 0`.

Not weakened: nothing beyond the strict inequality in `majority_margin`, explained above. Not
proved: nothing. Every theorem here is proved for every finite index type with decidable
equality, including the empty one.
-/
