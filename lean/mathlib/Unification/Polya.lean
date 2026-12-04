import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option maxHeartbeats 2000000

/-!
# Pólya recurrence on a record domain

George Pólya, Mathematische Annalen 84 (1921), 149–160,
doi 10.1007/BF01458701, proved that simple random walk on `ℤ^d` returns to the
origin with probability 1 if and only if `d ≤ 2`.

Route B, the counting core. `returnProb d t` is the proportion of nearest-neighbour
walks of length `t` that are back at the origin. In dimension 1 the value at time
`2n` is the central binomial coefficient over `4 ^ n`. In dimension 2 it is the
square of that value: `∑ k, (n.choose k) ^ 2 = (2n).choose n` is Vandermonde's
identity, which is the count behind the 45-degree rotation (the planar step set is
two independent linear walks, one for each diagonal). Stirling's formula gives
`oneDimReturn n ~ 1 / sqrt(π n)`, so the series of return probabilities diverges
for `d ≤ 2` and, by a multinomial majorant, converges for `d ≥ 3`. The
zero-dimensional record is the constant series `1`.

The renewal step is the one named input `RenewalRecurrence`. The expected number
of visits equals the sum of the return probabilities, and the walk returns with
probability 1 if and only if that sum diverges. That is the renewal identity in
Feller, *An Introduction to Probability Theory and Its Applications*, Volume I,
Chapter XIII. The pinned Mathlib has no simple random walk, so this identification
is stated and not derived.

Dimension is the dimension of the record domain the mark walks on, never a
dimension of a surrounding whole. `walkingMark_revisits_iff` says the mark
revisits its sites, and therefore overwrites them, for infinitely many times if
and only if that dimension is at most 2.
-/

namespace Unification.Polya

noncomputable section

open Asymptotics Filter Finset
open _root_.Nat hiding sqrt
open Real
open scoped BigOperators

/-- Return probability at step `2n` for simple random walk on `ℤ`. -/
def oneDimReturn (n : ℕ) : ℝ := (centralBinom n : ℝ) / (4 : ℝ) ^ n

lemma oneDimReturn_nonneg (n : ℕ) : 0 ≤ oneDimReturn n := by
  unfold oneDimReturn
  exact div_nonneg (by exact_mod_cast (centralBinom_pos n).le) (by positivity)

lemma oneDimReturn_le_one (n : ℕ) : oneDimReturn n ≤ 1 := by
  unfold oneDimReturn
  rw [div_le_one₀ (by positivity)]
  exact_mod_cast centralBinom_le_four_pow n

lemma centralBinom_eq_div (n : ℕ) :
    (centralBinom n : ℝ) = ((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ)) := by
  have h := add_choose_mul_factorial_mul_factorial n n
  have hcast : (centralBinom n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
    simpa [centralBinom, two_mul] using (by exact_mod_cast h)
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hn hn)]
  simpa [mul_assoc] using hcast

/-- `n! ≤ e √n (n/e)^n` for `n ≠ 0`, from the decreasing Stirling sequence. -/
lemma factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n := by
  have hone : 1 ≤ n := one_le_iff_ne_zero.mpr hn
  have hstep : Stirling.stirlingSeq n ≤ Stirling.stirlingSeq 1 := by
    have hanti := Stirling.stirlingSeq'_antitone (zero_le (n - 1))
    simp only [Function.comp_apply] at hanti
    rw [succ_eq_add_one (n - 1), Nat.sub_add_cancel hone] at hanti
    rw [succ_eq_add_one 0, zero_add] at hanti
    exact hanti
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hstep
  have hden : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n := by positivity
  rw [div_le_iff₀ hden] at hstep
  have hsqrt : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := sqrt_mul (by positivity) _
  calc
    (n ! : ℝ) ≤ exp 1 / √2 * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := hstep
    _ = exp 1 / √2 * √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n := by ring
    _ = exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n := by rw [hsqrt]; field

/-- The ratio of Stirling's main terms at `2n` and `n` is `4^n / √(π n)`. -/
lemma stirling_ratio {n : ℕ} (hn : 0 < n) :
    √(2 * ((2 * n : ℕ) : ℝ) * π) * (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) /
        (√(2 * (n : ℝ) * π) * ((n : ℝ) / exp 1) ^ n) ^ 2 =
      (4 : ℝ) ^ n / √(π * (n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by simp
  rw [h2]
  have hsqrt : √(2 * (2 * (n : ℝ)) * π) = 2 * √((n : ℝ) * π) := by
    have : (2 : ℝ) * (2 * (n : ℝ)) * π = (2 : ℝ) ^ 2 * ((n : ℝ) * π) := by ring
    rw [this, sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 2), sqrt_sq (by norm_num)]
  have hnum : ((2 * (n : ℝ)) / exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (n : ℝ) ^ (2 * n) / (exp 1) ^ (2 * n) := by
    rw [div_pow, mul_pow, pow_mul]
    norm_num
  have hden : (√(2 * (n : ℝ) * π) * ((n : ℝ) / exp 1) ^ n) ^ 2 =
      2 * (n : ℝ) * π * ((n : ℝ) ^ (2 * n) / (exp 1) ^ (2 * n)) := by
    rw [mul_pow, sq_sqrt (by positivity), ← pow_mul, div_pow]
    ring_nf
  rw [hsqrt, hnum, hden, sqrt_mul hn0.le]
  have hcancel :
      2 * (√(n : ℝ) * √π) * ((4 : ℝ) ^ n * (n : ℝ) ^ (2 * n) / exp 1 ^ (2 * n)) /
          (2 * (n : ℝ) * π * ((n : ℝ) ^ (2 * n) / exp 1 ^ (2 * n))) =
        (4 : ℝ) ^ n * (√(n : ℝ) * √π) / ((n : ℝ) * π) := by field
  rw [hcancel]
  have hsq : (√(n : ℝ) * √π) ^ 2 = (n : ℝ) * π := by
    rw [mul_pow, sq_sqrt hn0.le, sq_sqrt (le_of_lt pi_pos)]
  have hdiv : (4 : ℝ) ^ n * (√(n : ℝ) * √π) / ((n : ℝ) * π) =
      (4 : ℝ) ^ n / (√(n : ℝ) * √π) := by
    rw [← hsq]
    field
  have hroot : √(n : ℝ) * √π = √(π * (n : ℝ)) := by
    rw [mul_comm, ← sqrt_mul (le_of_lt pi_pos)]
  rw [hdiv, hroot]

lemma oneDimReturn_isEquivalent :
    (fun n => oneDimReturn n) ~[atTop] fun n => 1 / sqrt (π * (n : ℝ)) := by
  have hmono : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => mul_le_mul_left 2 h) fun b => ⟨b, by omega⟩
  have hS := Stirling.factorial_isEquivalent_stirling
  have hdiv := (hS.comp_tendsto hmono).div (hS.mul hS)
  have hleft : (fun n => ((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ))) =ᶠ[atTop]
      fun n => (centralBinom n : ℝ) := by
    filter_upwards with n
    exact (centralBinom_eq_div n).symm
  have hform : (fun n => √(2 * ((2 * n : ℕ) : ℝ) * π) *
        (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) /
      (√(2 * (n : ℝ) * π) * ((n : ℝ) / exp 1) ^ n *
        (√(2 * (n : ℝ) * π) * ((n : ℝ) / exp 1) ^ n))) =ᶠ[atTop]
      fun n => (4 : ℝ) ^ n / √(π * (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [sq] using stirling_ratio hn
  have hcent := (hdiv.congr_left hleft).congr_right hform
  have hfour : (fun n : ℕ => (4 : ℝ) ^ n) ~[atTop] fun n => (4 : ℝ) ^ n := .refl
  have hquot := hcent.div hfour
  refine (hquot.congr_left ?_).congr_right ?_
  · filter_upwards with n
    rfl
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply]
    field

lemma not_summable_oneDimReturn : ¬ Summable oneDimReturn := by
  have htarget : (fun n : ℕ => 1 / √(π * (n : ℝ))) ~[atTop]
      fun n : ℕ => (√π)⁻¹ * (n : ℝ) ^ ((-1 : ℝ) / 2) := by
    have href : (fun n : ℕ => 1 / √(π * (n : ℝ))) ~[atTop]
        fun n : ℕ => 1 / √(π * (n : ℝ)) := .refl
    refine href.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sqrt_mul (le_of_lt pi_pos), sqrt_eq_rpow, sqrt_eq_rpow, div_eq_mul_inv, mul_inv,
      one_mul, ← rpow_neg hn0.le, show -(1 / 2 : ℝ) = -1 / 2 by ring]
  have hpow : ¬ Summable fun n : ℕ => (n : ℝ) ^ ((-1 : ℝ) / 2) :=
    (summable_nat_rpow (p := (-1 : ℝ) / 2)).not.mpr (by norm_num)
  have hc : (√π)⁻¹ ≠ 0 := by positivity
  exact (oneDimReturn_isEquivalent.trans htarget).summable_iff_nat.not.mpr
    ((summable_mul_left_iff hc).not.mpr hpow)

lemma not_summable_oneDimReturn_sq : ¬ Summable fun n => oneDimReturn n ^ 2 := by
  have hsq := oneDimReturn_isEquivalent.pow 2
  have hright : (fun n : ℕ => (1 / √(π * (n : ℝ))) ^ 2) =ᶠ[atTop]
      fun n : ℕ => (1 / π) * (1 / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_pow, sq_sqrt (by positivity : 0 ≤ π * (n : ℝ))]
    field_simp
  have hharm : ¬ Summable fun n : ℕ => (1 / π) * (1 / (n : ℝ)) := by
    rw [summable_mul_left_iff (by positivity : (1 : ℝ) / π ≠ 0)]
    exact not_summable_one_div_natCast
  exact (hsq.congr_right hright).summable_iff_nat.not.mpr hharm

/-- Walks of length `2n` on `ℤ^d` that are back at the origin, counted by how many
times each axis is traversed in each direction. -/
def returnCount (d n : ℕ) : ℕ :=
  ∑ k ∈ univ.piAntidiag n, (2 * n)! / ∏ i : Fin d, (k i)! ^ 2

lemma returnTerm_eq {d n : ℕ} {k : Fin d → ℕ} (hk : ∑ i, k i = n) :
    (2 * n)! / ∏ i : Fin d, (k i)! ^ 2 =
      centralBinom n * (multinomial univ k) ^ 2 := by
  have hspec := multinomial_spec (univ : Finset (Fin d)) k
  rw [hk] at hspec
  have hsq : (∏ i : Fin d, (k i)!) ^ 2 * (multinomial univ k) ^ 2 = (n !) ^ 2 := by
    rw [← mul_pow, hspec]
  have hcent : centralBinom n * (n !) ^ 2 = (2 * n)! := by
    rw [pow_two, ← mul_assoc]
    simpa [centralBinom, two_mul] using add_choose_mul_factorial_mul_factorial n n
  have hprod : ∏ i : Fin d, (k i)! ^ 2 = (∏ i : Fin d, (k i)!) ^ 2 :=
    prod_pow univ 2 fun i => (k i)!
  have hpos : 0 < ∏ i : Fin d, (k i)! ^ 2 := by
    refine prod_pos fun i _ => pow_pos (factorial_pos _) _
  apply Nat.div_eq_of_eq_mul_right hpos
  calc
    (2 * n)! = centralBinom n * (n !) ^ 2 := hcent.symm
    _ = centralBinom n * ((∏ i : Fin d, (k i)!) ^ 2 * (multinomial univ k) ^ 2) := by rw [hsq]
    _ = (∏ i : Fin d, (k i)! ^ 2) * (centralBinom n * (multinomial univ k) ^ 2) := by
      rw [hprod]
      ring

lemma returnCount_eq (d n : ℕ) :
    returnCount d n =
      centralBinom n *
        ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, (multinomial univ k) ^ 2 := by
  unfold returnCount
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  exact returnTerm_eq (by simpa using (mem_piAntidiag.mp hk).1)

/-- Even-time return probability. In dimension 0 the record is a point, so the mark
is there at every time. Odd times are handled by `returnProb`: `ℤ^d` is bipartite. -/
def returnProbEven (d n : ℕ) : ℝ :=
  if d = 0 then 1 else (returnCount d n : ℝ) / ((2 * d : ℕ) : ℝ) ^ (2 * n)

lemma returnProbEven_nonneg (d n : ℕ) : 0 ≤ returnProbEven d n := by
  unfold returnProbEven
  split_ifs with hd
  · exact zero_le_one
  · exact div_nonneg (cast_nonneg _) (by positivity)

lemma returnProbEven_eq {d n : ℕ} (hd : 0 < d) :
    returnProbEven d n =
      oneDimReturn n *
        (∑ k ∈ univ.piAntidiag n, (multinomial (univ : Finset (Fin d)) k : ℝ) ^ 2) /
          (d : ℝ) ^ (2 * n) := by
  have hpow : ((2 * d : ℕ) : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * (d : ℝ) ^ (2 * n) := by
    have : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by simp [cast_mul]
    rw [this, mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [returnProbEven]
  simp only [hd.ne', ite_false]
  rw [returnCount_eq, cast_mul, hpow]
  have hsum : ((∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, (multinomial univ k) ^ 2 : ℕ) : ℝ) =
      ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, (multinomial univ k : ℝ) ^ 2 := by
    rw [cast_sum]
    simp [cast_pow]
  rw [hsum]
  unfold oneDimReturn
  field

lemma sum_multinomial_eq_pow (d n : ℕ) :
    ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, multinomial univ k = d ^ n := by
  have h := sum_pow_eq_sum_piAntidiag (univ : Finset (Fin d)) (fun _ : Fin d => (1 : ℕ)) n
  simpa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, prod_const_one] using
    h.symm

theorem returnProbEven_one (n : ℕ) : returnProbEven 1 n = oneDimReturn n := by
  rw [returnProbEven_eq one_pos]
  have hsingle : (univ : Finset (Fin 1)).piAntidiag n = {fun _ => n} := by
    ext k
    rw [mem_piAntidiag, mem_singleton]
    simp only [mem_univ, implies_true, and_true]
    constructor
    · intro hk
      ext i
      fin_cases i
      simpa [Fin.sum_univ_one] using hk
    · rintro rfl
      simp
  have hmulti : multinomial (univ : Finset (Fin 1)) (fun _ => n) = 1 := by
    rw [multinomial, Fin.sum_univ_one, Fin.prod_univ_one, Nat.div_self (factorial_pos n)]
  rw [hsingle, sum_singleton, hmulti]
  simp

lemma sum_multinomial_sq_two (n : ℕ) :
    ∑ k ∈ (univ : Finset (Fin 2)).piAntidiag n, (multinomial univ k) ^ 2 = centralBinom n := by
  let s := (univ : Finset (Fin 2)).piAntidiag n
  let t := range (n + 1)
  have hsumk : ∀ k ∈ s, k 0 + k 1 = n := by
    intro k hk
    simpa [Fin.sum_univ_two] using (mem_piAntidiag.mp hk).1
  have hsq : ∑ k ∈ s, (multinomial univ k) ^ 2 =
      ∑ i ∈ range (n + 1), (n.choose i) ^ 2 := by
    refine sum_bij (fun (k : Fin 2 → ℕ) (_ : k ∈ s) => k 0) ?_ ?_ ?_ ?_
    · intro k hk
      have := hsumk k hk
      simp [mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ hk
      have h₁ := hsumk k₁ hk₁
      have h₂ := hsumk k₂ hk₂
      ext i
      fin_cases i
      · exact hk
      · change k₁ 1 = k₂ 1
        have hk₁' : k₁ 1 = n - k₁ 0 := by omega
        have hk₂' : k₂ 1 = n - k₂ 0 := by omega
        rw [hk₁', hk₂', hk]
    · intro a ha
      have ha' : a ≤ n := by
        simp [mem_range] at ha
        omega
      refine ⟨fun i => if i = 0 then a else n - a, ?_, ?_⟩
      · rw [mem_piAntidiag]
        constructor
        · simp [Fin.sum_univ_two, ha']
        · intro i hi
          exact mem_univ i
      · simp
    · intro k hk
      have hksum := hsumk k hk
      have hk1 : k 1 = n - k 0 := by omega
      have hle : k 0 ≤ n := by omega
      have hmulti : multinomial univ k = n.choose (k 0) := by
        rw [multinomial, Fin.sum_univ_two, Fin.prod_univ_two, hksum, hk1,
          choose_eq_factorial_div_factorial hle]
      rw [hmulti]
  rw [hsq, sum_range_choose_sq, centralBinom, two_mul]

theorem returnProbEven_two (n : ℕ) : returnProbEven 2 n = oneDimReturn n ^ 2 := by
  rw [returnProbEven_eq two_pos]
  have hsum : ∑ k ∈ (univ : Finset (Fin 2)).piAntidiag n, (multinomial univ k : ℝ) ^ 2 =
      (centralBinom n : ℝ) := by
    simp only [← cast_pow]
    rw [← cast_sum, sum_multinomial_sq_two]
  rw [hsum]
  have hpow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
    rw [pow_mul]
    norm_num
  rw [Nat.cast_ofNat, hpow]
  unfold oneDimReturn
  field

/-- Return probability at time `t`. Odd times vanish because each step changes the
sum of coordinates by `1`, so the origin is reachable only at even times. Dimension
0 is the point record: the mark never leaves. -/
def returnProb (d t : ℕ) : ℝ :=
  if d = 0 then 1 else if t % 2 = 0 then returnProbEven d (t / 2) else 0

lemma returnProb_nonneg (d t : ℕ) : 0 ≤ returnProb d t := by
  unfold returnProb
  split_ifs with hd he
  · exact zero_le_one
  · exact returnProbEven_nonneg d _
  · exact le_rfl

lemma returnProb_even {d k : ℕ} (hd : d ≠ 0) : returnProb d (2 * k) = returnProbEven d k := by
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [returnProb, hd, hmod, hdiv]

lemma returnProb_odd {d k : ℕ} (hd : d ≠ 0) : returnProb d (2 * k + 1) = 0 := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  rw [returnProb, ite_eq_right hd, ite_eq_right hmod]

/-- Base of the geometric majorant for an unbalanced axis count. -/
def unbalancedBase (d : ℕ) : ℝ :=
  (2 * (d : ℝ) * exp 1) ^ (1 / (2 * (d : ℝ))) *
    ((d : ℝ) - 1) ^ ((2 * (d : ℝ) - 1) / (2 * (d : ℝ)))

/-- Stirling bulk: `e (d/π)^{d/2}`. -/
def balancedFactor (d : ℕ) : ℝ := exp 1 * ((d : ℝ) / π) ^ ((d : ℝ) / 2)

lemma unbalancedBase_pos {d : ℕ} (hd : 2 ≤ d) : 0 < unbalancedBase d := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold unbalancedBase
  positivity

lemma balancedFactor_pos {d : ℕ} (hd : 1 ≤ d) : 0 < balancedFactor d := by
  unfold balancedFactor
  positivity

lemma one_sub_div_pow_lt_exp_neg {d : ℕ} (hd : 1 ≤ d) :
    (1 - (1 : ℝ) / d) ^ d < exp (-1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (lt_of_lt_of_le one_pos (by exact_mod_cast hd))
  have hx : (1 : ℝ) / d ≠ 0 := by positivity
  have hlt : 1 - (1 : ℝ) / d < exp (-((1 : ℝ) / d)) := by
    simpa using one_sub_lt_exp_neg hx
  have hnonneg : 0 ≤ 1 - (1 : ℝ) / d := by
    rw [sub_nonneg, div_le_one₀ hd0]
    exact_mod_cast hd
  have hpow := pow_lt_pow_left₀ hlt hnonneg (by omega : d ≠ 0)
  refine lt_of_lt_of_eq hpow ?_
  rw [← exp_nat_mul]
  congr 1
  field

lemma unbalancedBase_pow {d : ℕ} (hd : 2 ≤ d) :
    unbalancedBase d ^ (2 * d) =
      (2 * (d : ℝ) * exp 1) * ((d : ℝ) - 1) ^ (2 * d - 1) := by
  have ha : 0 ≤ 2 * (d : ℝ) * exp 1 := by positivity
  have hb : 0 ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold unbalancedBase
  rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul ha, ← rpow_mul hb]
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by simp
  have he1 : (1 / (2 * (d : ℝ))) * ((2 * d : ℕ) : ℝ) = 1 := by rw [hcast]; field
  have he2 : ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) * ((2 * d : ℕ) : ℝ) =
      ((2 * d - 1 : ℕ) : ℝ) := by
    rw [hcast]
    have : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [cast_sub (by omega : 1 ≤ 2 * d), cast_mul]
      norm_num
    rw [this]
    field
  rw [he1, he2, rpow_one, rpow_natCast]

lemma unbalancedBase_lt_self {d : ℕ} (hd : 3 ≤ d) : unbalancedBase d < d := by
  have hd2 : 2 ≤ d := le_trans (by omega) hd
  have hpow := unbalancedBase_pow hd2
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hbase : 0 ≤ unbalancedBase d := (unbalancedBase_pos hd2).le
  rw [← pow_lt_pow_iff_left₀ hbase hdpos.le (by omega : 2 * d ≠ 0), hpow]
  by_cases hd3 : d = 3
  · subst hd3
    have he : exp 1 < (243 : ℝ) / 64 := by
      calc
        exp 1 < 2.7182818286 := exp_one_lt_d9
        _ < (243 : ℝ) / 64 := by norm_num
    have h192 : (192 : ℝ) * exp 1 < 729 := by
      have : (192 : ℝ) * ((243 : ℝ) / 64) = 729 := by norm_num
      nlinarith
    simpa [show (2 * (3 : ℝ) * exp 1) * ((3 : ℝ) - 1) ^ (2 * 3 - 1) =
      192 * exp 1 by ring, show ((3 : ℝ) ^ (2 * 3)) = 729 by norm_num] using h192
  · have hd4 : 4 ≤ d := by omega
    have hstrict : (1 - (1 : ℝ) / d) ^ d < exp (-1) :=
      one_sub_div_pow_lt_exp_neg (by omega)
    have hpos1 : 0 < 1 - (1 : ℝ) / d := by
      rw [sub_pos, div_lt_one₀ (by exact_mod_cast (by omega : 0 < d))]
      exact_mod_cast (by omega : 1 < d)
    have hsq : ((1 - (1 : ℝ) / d) ^ d) ^ 2 < exp (-1) ^ 2 :=
      pow_lt_pow_left₀ hstrict (pow_nonneg hpos1.le _) two_ne_zero
    have h2d : (1 - (1 : ℝ) / d) ^ (2 * d) < exp (-2) := by
      have hpow2 : ((1 - (1 : ℝ) / d) ^ d) ^ 2 = (1 - (1 : ℝ) / d) ^ (2 * d) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [← hpow2]
      have hexp : exp (-1) ^ 2 = exp (-2) := by
        rw [← exp_nat_mul]
        congr 1
        norm_num
      exact hsq.trans_eq hexp
    have htail : (1 - (1 : ℝ) / d) ^ (2 * d - 1) < exp (-2) * (d : ℝ) / ((d : ℝ) - 1) := by
      have hsucc : (2 * d - 1) + 1 = 2 * d := by omega
      have := div_lt_div_of_pos_right h2d hpos1
      rw [← hsucc, pow_succ, mul_div_cancel_right₀ _ (ne_of_gt hpos1)] at this
      have hdiv : exp (-2) / (1 - (1 : ℝ) / d) = exp (-2) * (d : ℝ) / ((d : ℝ) - 1) := by
        rw [div_eq_mul_inv]
        have hinv : (1 - (1 : ℝ) / d)⁻¹ = (d : ℝ) / ((d : ℝ) - 1) := by field
        rw [hinv]
        ring
      exact this.trans_eq hdiv
    have hgeom : 2 * exp 1 * (1 - (1 : ℝ) / d) ^ (2 * d - 1) < 1 := by
      have hlt : 2 * exp 1 * (1 - (1 : ℝ) / d) ^ (2 * d - 1) <
          2 * exp 1 * (exp (-2) * (d : ℝ) / ((d : ℝ) - 1)) := by
        gcongr
      have hid : 2 * exp 1 * (exp (-2) * (d : ℝ) / ((d : ℝ) - 1)) =
          (2 / exp 1) * ((d : ℝ) / ((d : ℝ) - 1)) := by
        have hexp : exp 1 * exp (-2) = (exp 1)⁻¹ := by
          rw [← exp_add]
          have : (1 : ℝ) + -2 = -1 := by norm_num
          rw [this, exp_neg]
        calc
          2 * exp 1 * (exp (-2) * (d : ℝ) / ((d : ℝ) - 1))
            = 2 * (exp 1 * exp (-2)) * ((d : ℝ) / ((d : ℝ) - 1)) := by ring
          _ = 2 * (exp 1)⁻¹ * ((d : ℝ) / ((d : ℝ) - 1)) := by rw [hexp]
          _ = (2 / exp 1) * ((d : ℝ) / ((d : ℝ) - 1)) := by field
      have hratio : (d : ℝ) / ((d : ℝ) - 1) ≤ 4 / 3 := by
        have hd1 : 0 < (d : ℝ) - 1 := by
          have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
          linarith
        rw [div_le_div_iff₀ hd1 (by norm_num : (0 : ℝ) < 3)]
        have : (4 : ℝ) ≤ d := by exact_mod_cast hd4
        linarith
      have h43 : (2 / exp 1) * (4 / 3) < 1 := by
        have he : (8 : ℝ) / 3 < exp 1 := by
          calc
            (8 : ℝ) / 3 < 2.7182818283 := by norm_num
            _ < exp 1 := exp_one_gt_d9
        have : (2 / exp 1) * (4 / 3) = 8 / (3 * exp 1) := by field
        rw [this, div_lt_one₀ (by positivity)]
        nlinarith
      calc
        2 * exp 1 * (1 - (1 : ℝ) / d) ^ (2 * d - 1) <
            (2 / exp 1) * ((d : ℝ) / ((d : ℝ) - 1)) := by rwa [hid] at hlt
        _ ≤ (2 / exp 1) * (4 / 3) := by gcongr
        _ < 1 := h43
    have hquot : (2 * (d : ℝ) * exp 1) * ((d : ℝ) - 1) ^ (2 * d - 1) /
        (d : ℝ) ^ (2 * d) = 2 * exp 1 * (1 - (1 : ℝ) / d) ^ (2 * d - 1) := by
      have hsub : ((d : ℝ) - 1) / d = 1 - (1 : ℝ) / d := by field
      have hsucc : (2 * d - 1) + 1 = 2 * d := by omega
      have hpow : (d : ℝ) ^ (2 * d) = (d : ℝ) ^ (2 * d - 1) * d := by
        rw [← hsucc]
        exact pow_succ (d : ℝ) (2 * d - 1)
      have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
      rw [← hsub]
      calc
        (2 * (d : ℝ) * exp 1) * ((d : ℝ) - 1) ^ (2 * d - 1) / (d : ℝ) ^ (2 * d)
          = (2 * (d : ℝ) * exp 1) * ((d : ℝ) - 1) ^ (2 * d - 1) /
              ((d : ℝ) ^ (2 * d - 1) * d) := by rw [hpow]
        _ = 2 * exp 1 * ((d : ℝ) - 1) ^ (2 * d - 1) / (d : ℝ) ^ (2 * d - 1) := by
          have hre : 2 * (d : ℝ) * exp 1 = 2 * exp 1 * d := by ring
          have hassoc : (2 * exp 1 * d) * ((d : ℝ) - 1) ^ (2 * d - 1) =
              (2 * exp 1 * ((d : ℝ) - 1) ^ (2 * d - 1)) * d := by ring
          rw [hre, hassoc, mul_div_mul_right _ _ hdne]
        _ = 2 * exp 1 * (((d : ℝ) - 1) / d) ^ (2 * d - 1) := by
          rw [div_pow]
          ring
    rw [← div_lt_one (by positivity : 0 < (d : ℝ) ^ (2 * d)), hquot]
    exact hgeom

lemma log_ge_one_sub_inv {t : ℝ} (ht : 0 < t) : 1 - t⁻¹ ≤ log t := by
  have h := self_sub_one_le_mul_log ht.le
  rw [mul_comm] at h
  have : (t - 1) / t = 1 - t⁻¹ := by field
  rw [← this]
  exact (div_le_iff₀ ht).mpr h

lemma majorantLog_mono {d : ℕ} {n x y : ℝ} (hd : 3 ≤ d) (hn : 0 < n) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ n / (2 * d)) :
    x * log (exp 1 * n / x) + (n - x) * log ((d : ℝ) - 1) ≤
      y * log (exp 1 * n / y) + (n - y) * log ((d : ℝ) - 1) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rcases hxy.eq_or_lt with rfl | hlt
  · rfl
  · have hy0 : 0 < y := hx.trans hlt
    have ht : 0 < x / y := div_pos hx hy0
    have hlog : log (x / y) ≥ 1 - (x / y)⁻¹ := log_ge_one_sub_inv ht
    have hxlog : x * log (x / y) ≥ -(y - x) := by
      have hmul := mul_le_mul_of_nonneg_left hlog hx.le
      have hinv : x * (1 - (x / y)⁻¹) = -(y - x) := by field
      linarith
    have hybd : y * ((d : ℝ) - 1) < n / 2 := by
      have hα : y * ((d : ℝ) - 1) ≤ (n / (2 * (d : ℝ))) * ((d : ℝ) - 1) := by
        gcongr
      have hhalf : (n / (2 * (d : ℝ))) * ((d : ℝ) - 1) < n / 2 := by
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        field_simp
        nlinarith [hd0, hn, hd1]
      exact hα.trans_lt hhalf
    have hz : 0 < n / (y * ((d : ℝ) - 1)) := by positivity
    have hdiff :
        (y * log (exp 1 * n / y) + (n - y) * log ((d : ℝ) - 1)) -
          (x * log (exp 1 * n / x) + (n - x) * log ((d : ℝ) - 1)) =
        x * log (x / y) + (y - x) * log (exp 1 * n / (y * ((d : ℝ) - 1))) := by
      have hAx : exp 1 * n / x = exp 1 * n / y * (y / x) := by field
      have hAy : exp 1 * n / (y * ((d : ℝ) - 1)) =
          (exp 1 * n / y) / ((d : ℝ) - 1) := by field
      have hlogx : log (exp 1 * n / x) = log (exp 1 * n / y) + log (y / x) := by
        rw [hAx, log_mul (by positivity) (by positivity)]
      have hyx : log (y / x) = -log (x / y) := by rw [← log_inv, inv_div]
      have hlogD : log (exp 1 * n / (y * ((d : ℝ) - 1))) =
          log (exp 1 * n / y) - log ((d : ℝ) - 1) := by
        rw [hAy, log_div (by positivity) hd1.ne']
      rw [hlogx, hyx, hlogD]
      ring
    have hrest : x * log (x / y) + (y - x) * log (exp 1 * n / (y * ((d : ℝ) - 1))) ≥
        (y - x) * log (n / (y * ((d : ℝ) - 1))) := by
      have hlogz : log (exp 1 * n / (y * ((d : ℝ) - 1))) =
          1 + log (n / (y * ((d : ℝ) - 1))) := by
        rw [log_div (by positivity) (by positivity), log_mul (exp_ne_zero _) (by positivity),
          log_exp, log_div hn.ne' (by positivity)]
        ring
      rw [hlogz]
      linarith
    have hnonneg : 0 ≤ (y - x) * log (n / (y * ((d : ℝ) - 1))) := by
      have hlogpos : 0 ≤ log (n / (y * ((d : ℝ) - 1))) := by
        rw [log_nonneg_iff hz]
        have : y * ((d : ℝ) - 1) ≤ n / 2 := hybd.le
        have h2 : n / 2 ≤ n := by linarith
        -- `n / (y(d-1)) ≥ 2`
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact mul_nonneg (sub_nonneg.mpr hlt.le) hlogpos
    linarith

lemma exp_axis_majorant {d c n : ℕ} (hd : 2 ≤ d) (hc : 0 < c) (hcn : c ≤ n) :
    exp ((c : ℝ) * log (exp 1 * (n : ℝ) / c) + ((n : ℝ) - c) * log ((d : ℝ) - 1)) =
      (exp 1 * (n : ℝ) / c) ^ c * ((d : ℝ) - 1) ^ (n - c) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsub : (n : ℝ) - c = (n - c : ℕ) := (cast_sub hcn).symm
  have hbase : 0 < exp 1 * (n : ℝ) / c :=
    div_pos (mul_pos (exp_pos _) (by exact_mod_cast (lt_of_lt_of_le hc hcn))) hc0
  rw [exp_add, mul_comm (c : ℝ), ← rpow_def_of_pos hbase, rpow_natCast, hsub,
    mul_comm ((n - c : ℕ) : ℝ), ← rpow_def_of_pos hd1, rpow_natCast]

lemma exp_unbalancedBase {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) :
    exp (((n : ℝ) / (2 * d)) * log (exp 1 * (n : ℝ) / ((n : ℝ) / (2 * d))) +
        ((n : ℝ) - (n : ℝ) / (2 * d)) * log ((d : ℝ) - 1)) =
      unbalancedBase d ^ n := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have harg : exp 1 * (n : ℝ) / ((n : ℝ) / (2 * d)) = 2 * (d : ℝ) * exp 1 := by field
  have hrest : (n : ℝ) - (n : ℝ) / (2 * d) =
      (n : ℝ) * ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) := by field
  rw [harg, hrest, exp_add, mul_comm (((n : ℝ) / (2 * d))),
    ← rpow_def_of_pos (mul_pos (mul_pos two_pos (by exact_mod_cast (by omega : 0 < d))) (exp_pos 1)),
    mul_comm ((n : ℝ) * ((2 * (d : ℝ) - 1) / (2 * (d : ℝ)))), ← rpow_def_of_pos hd1]
  have he1 : (n : ℝ) / (2 * d) = (1 / (2 * (d : ℝ))) * (n : ℝ) := by field
  have he2 : (n : ℝ) * ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) =
      ((2 * (d : ℝ) - 1) / (2 * (d : ℝ))) * (n : ℝ) := by ring
  rw [he1, he2, rpow_mul (by positivity), rpow_mul (by positivity),
    ← mul_rpow (by positivity) (by positivity), ← rpow_natCast]
  unfold unbalancedBase
  rfl

lemma unbalanced_q_le {d c n : ℕ} (hd : 3 ≤ d) (hc : 0 < c)
    (hcα : (c : ℝ) ≤ (n : ℝ) / (2 * d)) :
    (exp 1 * (n : ℝ) / c) ^ c * ((d : ℝ) - 1) ^ (n - c) ≤ unbalancedBase d ^ n := by
  have hn0 : (0 : ℝ) < n := by
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
    simpa using (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)).mp (hc0.trans_le hcα)
  have hcn : c ≤ n := by
    have : (c : ℝ) ≤ n := hcα.trans <| by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 2 * d := by exact_mod_cast (by omega : 1 ≤ 2 * d)
      nlinarith
    exact_mod_cast this
  have hlog := majorantLog_mono (d := d) (n := (n : ℝ)) (x := (c : ℝ))
    (y := (n : ℝ) / (2 * d)) hd (by exact_mod_cast (lt_of_lt_of_le hc hcn))
    (by exact_mod_cast hc) hcα le_rfl
  have hexp := exp_le_exp.mpr hlog
  rw [exp_axis_majorant (le_trans (by omega) hd) hc hcn,
    exp_unbalancedBase (le_trans (by omega) hd) (by exact_mod_cast (lt_of_lt_of_le hc hcn))] at hexp
  exact hexp

lemma sum_multinomial_on {d : ℕ} (s : Finset (Fin d)) (n : ℕ) :
    ∑ k ∈ s.piAntidiag n, multinomial s k = s.card ^ n := by
  simpa [sum_const, nsmul_eq_mul, prod_const, one_pow, mul_one] using
    (sum_pow_eq_sum_piAntidiag s (fun _ : Fin d => (1 : ℕ)) n).symm

lemma multinomial_le_card_pow {d : ℕ} (s : Finset (Fin d)) {k : Fin d → ℕ} {n : ℕ}
    (hk : ∑ i ∈ s, k i = n) (hsupp : ∀ i, k i ≠ 0 → i ∈ s) :
    multinomial s k ≤ s.card ^ n := by
  have hmem : k ∈ s.piAntidiag n := by
    rw [mem_piAntidiag]
    exact ⟨hk, hsupp⟩
  calc
    multinomial s k ≤ ∑ f ∈ s.piAntidiag n, multinomial s f :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ = s.card ^ n := sum_multinomial_on s n

lemma multinomial_split {d : ℕ} (k : Fin d → ℕ) (j : Fin d) :
    multinomial univ k =
      (∑ i, k i).choose (k j) * multinomial (univ.erase j) k := by
  have hmul := multinomial_insert (notMem_erase j univ) k
  rw [insert_erase (mem_univ j)] at hmul
  have hsum : k j + ∑ i ∈ univ.erase j, k i = ∑ i, k i := by
    simpa [add_comm] using sum_erase_add (univ : Finset (Fin d)) k (mem_univ j)
  rwa [hsum] at hmul

lemma multinomial_le_of_zero {d n : ℕ} (_hd : 0 < d) {k : Fin d → ℕ}
    (hk : ∑ i, k i = n) {j : Fin d} (hj : k j = 0) :
    multinomial univ k ≤ (d - 1) ^ n := by
  have hsplit := multinomial_split k j
  rw [hk, hj, Nat.choose_zero_right, one_mul] at hsplit
  have hsum : ∑ i ∈ univ.erase j, k i = n := by
    have h := sum_erase_add (univ : Finset (Fin d)) k (mem_univ j)
    simpa [hj, hk, add_comm] using h
  have hsupp : ∀ i, k i ≠ 0 → i ∈ univ.erase j := by
    intro i hi
    refine mem_erase.mpr ⟨?_, mem_univ i⟩
    rintro rfl
    exact hi hj
  have hcard : (univ.erase j).card = d - 1 := by
    rw [card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin]
  calc
    multinomial univ k = multinomial (univ.erase j) k := hsplit
    _ ≤ (univ.erase j).card ^ n := multinomial_le_card_pow _ hsum hsupp
    _ = (d - 1) ^ n := by rw [hcard]

lemma choose_le_exp_pow {n c : ℕ} (hc : 0 < c) :
    (n.choose c : ℝ) ≤ (exp 1 * (n : ℝ) / c) ^ c := by
  have hdiv : (n.choose c : ℝ) ≤ (n : ℝ) ^ c / (c ! : ℝ) := choose_le_pow_div c n
  have hst := Stirling.le_factorial_stirling c
  have hsqrt : (1 : ℝ) ≤ √(2 * π * (c : ℝ)) := by
    rw [le_sqrt' (by positivity)]
    have hπ : (3 : ℝ) < π := Real.pi_gt_three
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hfact : ((c : ℝ) / exp 1) ^ c ≤ (c ! : ℝ) := by
    calc
      ((c : ℝ) / exp 1) ^ c = 1 * ((c : ℝ) / exp 1) ^ c := by ring
      _ ≤ √(2 * π * (c : ℝ)) * ((c : ℝ) / exp 1) ^ c := by gcongr
      _ ≤ (c ! : ℝ) := by simpa using hst
  have hpos : 0 < ((c : ℝ) / exp 1) ^ c := by positivity
  calc
    (n.choose c : ℝ) ≤ (n : ℝ) ^ c / (c ! : ℝ) := hdiv
    _ ≤ (n : ℝ) ^ c / ((c : ℝ) / exp 1) ^ c := by
      exact div_le_div_of_nonneg_left (by positivity) hpos hfact
    _ = (exp 1 * (n : ℝ) / c) ^ c := by
      rw [div_eq_iff (by positivity : ((c : ℝ) / exp 1) ^ c ≠ 0), ← mul_pow]
      have : exp 1 * (n : ℝ) / c * ((c : ℝ) / exp 1) = n := by field
      rw [this]

lemma multinomial_le_unbalanced {d n c : ℕ} (hd : 3 ≤ d) {k : Fin d → ℕ}
    (hk : ∑ i, k i = n) {j : Fin d} (hj : k j = c) (hc : 0 < c)
    (hcα : (c : ℝ) ≤ (n : ℝ) / (2 * d)) :
    (multinomial univ k : ℝ) ≤ unbalancedBase d ^ n := by
  have hsplit := multinomial_split k j
  rw [hk, hj] at hsplit
  have hcnat : c ≤ n := by
    have hfrac : (n : ℝ) / (2 * d) ≤ n := by
      calc
        (n : ℝ) / (2 * d) ≤ (n : ℝ) / 1 := by
          refine div_le_div_of_nonneg_left (by positivity) zero_lt_one ?_
          exact_mod_cast (by omega : 1 ≤ 2 * d)
        _ = n := by simp
    exact_mod_cast hcα.trans hfrac
  let k' : Fin d → ℕ := fun i => if i = j then 0 else k i
  have hcongr : multinomial (univ.erase j) k = multinomial (univ.erase j) k' := by
    refine multinomial_congr fun i hi => ?_
    have hij : i ≠ j := (mem_erase.mp hi).1
    simp [k', hij]
  have hsum' : ∑ i ∈ univ.erase j, k' i = n - c := by
    have h := sum_erase_add (univ : Finset (Fin d)) k (mem_univ j)
    rw [hk, hj, add_comm] at h
    have hfun : ∑ i ∈ univ.erase j, k' i = ∑ i ∈ univ.erase j, k i := by
      refine sum_congr rfl fun i hi => ?_
      simp [k', (mem_erase.mp hi).1]
    have hthis : ∑ i ∈ univ.erase j, k i + c = n := by
      simpa [hk, hj] using sum_erase_add (univ : Finset (Fin d)) k (mem_univ j)
    rw [hfun]
    omega
  have hsupp : ∀ i, k' i ≠ 0 → i ∈ univ.erase j := by
    intro i hi
    refine mem_erase.mpr ⟨?_, mem_univ i⟩
    rintro rfl
    simp [k'] at hi
  have hcard : (univ.erase j).card = d - 1 := by
    rw [card_erase_of_mem (mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hrest : multinomial (univ.erase j) k ≤ (d - 1) ^ (n - c) := by
    rw [hcongr]
    calc
      multinomial (univ.erase j) k' ≤ (univ.erase j).card ^ (n - c) :=
        multinomial_le_card_pow _ hsum' hsupp
      _ = (d - 1) ^ (n - c) := by rw [hcard]
  have hcast : (multinomial univ k : ℝ) ≤
      (exp 1 * (n : ℝ) / c) ^ c * ((d : ℝ) - 1) ^ (n - c) := by
    rw [hsplit, cast_mul]
    gcongr
    · exact choose_le_exp_pow hc
    · have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        simp
      rw [← this, ← cast_pow]
      exact_mod_cast hrest
  exact hcast.trans (unbalanced_q_le hd hc hcα)

lemma prod_pow_ge_mean {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {k : Fin d → ℕ}
    (hk : ∑ i, k i = n) (hpos : ∀ i, 0 < k i) :
    ((n : ℝ) / d) ^ n ≤ ∏ i, (k i : ℝ) ^ (k i) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hki : ∀ i, (0 : ℝ) < k i := fun i => by exact_mod_cast hpos i
  have hweight : ∑ i : Fin d, (1 : ℝ) / d = 1 := by
    simp [sum_const, Finset.card_univ, Fintype.card_fin]
    field
  have hjensen := convexOn_mul_log.map_sum_le (t := univ)
    (w := fun _ : Fin d => (1 : ℝ) / d) (p := fun i => (k i : ℝ))
    (fun _ _ => by positivity) hweight
    (fun i _ => by rw [Set.mem_Ici]; exact (hki i).le)
  have hleft : ∑ i, ((1 : ℝ) / d) • (k i : ℝ) = (n : ℝ) / d := by
    simp only [smul_eq_mul]
    rw [← mul_sum, ← cast_sum, hk]
    field
  have hlog : (n : ℝ) / d * log ((n : ℝ) / d) ≤
      ∑ i, ((1 : ℝ) / d) * ((k i : ℝ) * log (k i : ℝ)) := by
    simp only [smul_eq_mul] at hleft hjensen
    rw [hleft] at hjensen
    exact hjensen
  have hsum : (n : ℝ) * log ((n : ℝ) / d) ≤ ∑ i, (k i : ℝ) * log (k i : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog hd0.le
    have hL : (d : ℝ) * ((n : ℝ) / d * log ((n : ℝ) / d)) = (n : ℝ) * log ((n : ℝ) / d) := by
      field
    have hR : (d : ℝ) * ∑ i, ((1 : ℝ) / d) * ((k i : ℝ) * log (k i : ℝ)) =
        ∑ i, (k i : ℝ) * log (k i : ℝ) := by
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      field
    rw [← hL, ← hR]
    exact hmul
  have hexp := exp_le_exp.mpr hsum
  rw [mul_comm (n : ℝ), ← rpow_def_of_pos (div_pos hn0 hd0), rpow_natCast, exp_sum] at hexp
  refine hexp.trans_eq (prod_congr rfl fun i _ => ?_)
  rw [mul_comm, ← rpow_def_of_pos (hki i), rpow_natCast]

lemma multinomial_le_balanced {d n : ℕ} (hd : 3 ≤ d) (hn : 0 < n) {k : Fin d → ℕ}
    (hk : ∑ i, k i = n) (hmin : ∀ i, (n : ℝ) / (2 * d) ≤ k i) :
    (multinomial univ k : ℝ) ≤
      balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  have hpos : ∀ i, 0 < k i := by
    intro i
    have : (0 : ℝ) < k i := lt_of_lt_of_le (by positivity) (hmin i)
    exact_mod_cast this
  have hfact := factorial_le_stirling (Nat.ne_of_gt hn)
  have hlower : ∏ i, √(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i) ≤
      ∏ i, ((k i)! : ℝ) := by
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    simpa using Stirling.le_factorial_stirling (k i)
  have hdiv : (multinomial univ k : ℝ) ≤
      exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
        ∏ i, (√(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i)) := by
    have hspec : (∏ i, (k i)!) * multinomial univ k = n ! := by
      simpa [hk] using multinomial_spec univ k
    have hcast : (∏ i, ((k i)! : ℝ)) * (multinomial univ k : ℝ) = (n ! : ℝ) := by
      exact_mod_cast hspec
    have hposden : 0 < ∏ i, √(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i) := by
      refine prod_pos fun i _ => ?_
      have hk0 : (0 : ℝ) < k i := by exact_mod_cast hpos i
      positivity
    have hle : (multinomial univ k : ℝ) *
        ∏ i, (√(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i)) ≤ (n ! : ℝ) := by
      calc
        (multinomial univ k : ℝ) *
            ∏ i, (√(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i)) ≤
            (multinomial univ k : ℝ) * ∏ i, ((k i)! : ℝ) := by gcongr
        _ = (n ! : ℝ) := by rw [mul_comm, hcast]
    rw [le_div_iff₀ hposden]
    exact hle.trans hfact
  have hprod : ∏ i, √(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i) =
      ((2 * π) ^ ((d : ℝ) / 2) * (∏ i, √(k i : ℝ)) *
        (∏ i, (k i : ℝ) ^ (k i))) / exp 1 ^ n := by
    have hpoint : ∀ i, √(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i) =
        √(2 * π) * √(k i : ℝ) * (k i : ℝ) ^ (k i) / exp 1 ^ (k i) := by
      intro i
      have hk0 : (0 : ℝ) < k i := by exact_mod_cast hpos i
      rw [sqrt_mul (mul_pos two_pos pi_pos).le, div_pow]
      exact (mul_div_assoc (√(2 * π) * √(k i : ℝ)) ((k i : ℝ) ^ (k i)) (exp 1 ^ (k i))).symm
    simp_rw [hpoint, prod_div_distrib]
    have hroot : ∏ i : Fin d, √(2 * π) = (2 * π) ^ ((d : ℝ) / 2) := by
      rw [prod_const, Finset.card_univ, Fintype.card_fin, sqrt_eq_rpow, ← rpow_natCast,
        ← rpow_mul (by positivity)]
      ring
    have hpow : ∏ i : Fin d, exp 1 ^ (k i) = exp 1 ^ n := by
      rw [prod_pow_eq_pow_sum, hk]
    rw [prod_mul_distrib, prod_mul_distrib, hroot, hpow]
  have hsqrt : (2 * π) ^ ((d : ℝ) / 2) * ((n : ℝ) / (2 * d)) ^ ((d : ℝ) / 2) ≤
      (2 * π) ^ ((d : ℝ) / 2) * ∏ i, √(k i : ℝ) := by
    gcongr
    have hconst : ∏ i : Fin d, √((n : ℝ) / (2 * d)) =
        ((n : ℝ) / (2 * d)) ^ ((d : ℝ) / 2) := by
      rw [prod_const, Finset.card_univ, Fintype.card_fin, sqrt_eq_rpow, ← rpow_natCast,
        ← rpow_mul (by positivity)]
      ring
    rw [← hconst]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => sqrt_le_sqrt (hmin i)
  have hent := prod_pow_ge_mean (by omega : 0 < d) hn hk hpos
  have hden : (2 * π) ^ ((d : ℝ) / 2) * ((n : ℝ) / (2 * d)) ^ ((d : ℝ) / 2) *
      ((n : ℝ) / d) ^ n ≤
      (2 * π) ^ ((d : ℝ) / 2) * (∏ i, √(k i : ℝ)) * (∏ i, (k i : ℝ) ^ (k i)) := by
    calc
      _ ≤ (2 * π) ^ ((d : ℝ) / 2) * (∏ i, √(k i : ℝ)) * ((n : ℝ) / d) ^ n := by
        gcongr
      _ ≤ (2 * π) ^ ((d : ℝ) / 2) * (∏ i, √(k i : ℝ)) * ∏ i, (k i : ℝ) ^ (k i) := by
        gcongr
  have hfrac : exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
      (((2 * π) ^ ((d : ℝ) / 2) * (∏ i, √(k i : ℝ)) * ∏ i, (k i : ℝ) ^ (k i)) /
        exp 1 ^ n) ≤
      exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
        (((2 * π) ^ ((d : ℝ) / 2) * ((n : ℝ) / (2 * d)) ^ ((d : ℝ) / 2) *
          ((n : ℝ) / d) ^ n) / exp 1 ^ n) := by
    gcongr
  have hclosed : exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
      (((2 * π) ^ ((d : ℝ) / 2) * ((n : ℝ) / (2 * d)) ^ ((d : ℝ) / 2) *
        ((n : ℝ) / d) ^ n) / exp 1 ^ n) =
      balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    unfold balancedFactor
    rw [sqrt_eq_rpow]
    field
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hE : ((n : ℝ) / exp 1) ^ n * exp 1 ^ n = (n : ℝ) ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (exp_ne_zero 1))]
    rw [mul_assoc ((n : ℝ) ^ (1 / 2)) (((n : ℝ) / exp 1) ^ n) (exp 1 ^ n), hE]
    rw [← rpow_natCast, mul_assoc, ← rpow_add hn0, ← rpow_add hn0]
    have hexp : (1 : ℝ) / 2 + ((n : ℝ) + ((d : ℝ) - 1) / 2) = (n : ℝ) + (d : ℝ) / 2 := by ring
    rw [hexp, div_pow]
    rw [← rpow_natCast (n : ℝ) n, ← rpow_natCast (d : ℝ) n]
    rw [div_rpow hn0.le (mul_nonneg two_pos.le hd0.le),
      div_rpow hd0.le Real.pi_pos.le, mul_rpow two_pos.le Real.pi_pos.le,
      mul_rpow two_pos.le hd0.le]
    field
    rw [← rpow_add hn0]
    ring
  calc
    (multinomial univ k : ℝ) ≤ exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
        ∏ i, (√(2 * π * (k i : ℝ)) * ((k i : ℝ) / exp 1) ^ (k i)) := hdiv
    _ = exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
        (((2 * π) ^ ((d : ℝ) / 2) * (∏ i, √(k i : ℝ)) *
          (∏ i, (k i : ℝ) ^ (k i))) / exp 1 ^ n) := by rw [hprod]
    _ ≤ exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n /
        (((2 * π) ^ ((d : ℝ) / 2) * ((n : ℝ) / (2 * d)) ^ ((d : ℝ) / 2) *
          ((n : ℝ) / d) ^ n) / exp 1 ^ n) := hfrac
    _ = balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := hclosed

/-- Every composition is at most the sum of the empty-axis, unbalanced and balanced majorants. -/
lemma multinomial_le_three {d n : ℕ} (hd : 3 ≤ d) (hn : 0 < n) {k : Fin d → ℕ}
    (hk : ∑ i, k i = n) :
    (multinomial univ k : ℝ) ≤
      ((d : ℝ) - 1) ^ n + unbalancedBase d ^ n +
        balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  have hbase : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hnnA : 0 ≤ ((d : ℝ) - 1) ^ n := pow_nonneg hbase n
  have hnnB : 0 ≤ unbalancedBase d ^ n := pow_nonneg (unbalancedBase_pos (by omega)).le n
  have hnnC : 0 ≤ balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2) :=
    div_nonneg (mul_nonneg (balancedFactor_pos (by omega)).le (pow_nonneg (by positivity) n))
      (Real.rpow_nonneg (by exact_mod_cast hn.le) _)
  by_cases hzero : ∃ j, k j = 0
  · obtain ⟨j, hj⟩ := hzero
    have hle := multinomial_le_of_zero (by omega : 0 < d) hk hj
    have hcast : (multinomial univ k : ℝ) ≤ ((d : ℝ) - 1) ^ n := by
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]
        simp
      rw [← hsub, ← cast_pow]
      exact_mod_cast hle
    linarith
  · by_cases hsmall : ∃ j, (k j : ℝ) ≤ (n : ℝ) / (2 * d)
    · obtain ⟨j, hj⟩ := hsmall
      have hc : 0 < k j := by
        have hk0 : k j ≠ 0 := by
          intro hz
          exact hzero ⟨j, hz⟩
        omega
      have hle := multinomial_le_unbalanced hd hk (j := j) rfl hc hj
      linarith
    · push Not at hsmall
      have hmin : ∀ i, (n : ℝ) / (2 * d) ≤ k i := fun i => (hsmall i).le
      have hle := multinomial_le_balanced hd hn hk hmin
      linarith

lemma sum_multinomial_sq_le {d n : ℕ} (hd : 3 ≤ d) (hn : 0 < n) :
    ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, (multinomial univ k : ℝ) ^ 2 ≤
      (((d : ℝ) - 1) ^ n + unbalancedBase d ^ n +
        balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2)) * (d : ℝ) ^ n := by
  set B : ℝ := ((d : ℝ) - 1) ^ n + unbalancedBase d ^ n +
    balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2)
  have hpoint : ∀ k ∈ (univ : Finset (Fin d)).piAntidiag n,
      (multinomial univ k : ℝ) ^ 2 ≤ B * (multinomial univ k : ℝ) := by
    intro k hk
    have hle := multinomial_le_three hd hn (mem_piAntidiag.mp hk).1
    have hM : 0 ≤ (multinomial univ k : ℝ) := by positivity
    calc
      (multinomial univ k : ℝ) ^ 2 = (multinomial univ k : ℝ) * (multinomial univ k : ℝ) := by ring
      _ ≤ B * (multinomial univ k : ℝ) := mul_le_mul_of_nonneg_right hle hM
  calc
    ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, (multinomial univ k : ℝ) ^ 2 ≤
        ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, B * (multinomial univ k : ℝ) :=
      sum_le_sum hpoint
    _ = B * ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n, (multinomial univ k : ℝ) := by rw [mul_sum]
    _ = B * (d : ℝ) ^ n := by
      rw [← cast_sum, sum_multinomial_eq_pow, cast_pow]

lemma returnProbEven_le {d n : ℕ} (hd : 3 ≤ d) (hn : 0 < n) :
    returnProbEven d n ≤
      oneDimReturn n * (((d : ℝ) - 1) / d) ^ n +
      oneDimReturn n * (unbalancedBase d / d) ^ n +
      oneDimReturn n * balancedFactor d / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  have hd0 : 0 < d := by omega
  rw [returnProbEven_eq hd0]
  set S : ℝ := ∑ k ∈ (univ : Finset (Fin d)).piAntidiag n,
    (multinomial (univ : Finset (Fin d)) k : ℝ) ^ 2
  set B : ℝ := ((d : ℝ) - 1) ^ n + unbalancedBase d ^ n +
    balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2)
  have hSle : S ≤ B * (d : ℝ) ^ n := by
    simpa [S, B] using sum_multinomial_sq_le hd hn
  have hstep : oneDimReturn n * S / (d : ℝ) ^ (2 * n) ≤
      oneDimReturn n * (B * (d : ℝ) ^ n) / (d : ℝ) ^ (2 * n) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSle (oneDimReturn_nonneg n)) (by positivity)
  refine hstep.trans ?_
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpow : (d : ℝ) ^ (2 * n) = (d : ℝ) ^ n * (d : ℝ) ^ n := by rw [two_mul, pow_add]
  have hcancel : (d : ℝ) ^ n / (d : ℝ) ^ (2 * n) = ((d : ℝ) ^ n)⁻¹ := by
    rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hdR.ne'), one_div]
  have hB : B = ((d : ℝ) - 1) ^ n + unbalancedBase d ^ n +
      balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := rfl
  have hsplit : B / (d : ℝ) ^ n =
      (((d : ℝ) - 1) / d) ^ n + (unbalancedBase d / d) ^ n +
        balancedFactor d / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
    rw [hB, add_div, add_div, div_pow, div_pow]
    have htail : (balancedFactor d * (d : ℝ) ^ n / (n : ℝ) ^ (((d : ℝ) - 1) / 2)) /
        (d : ℝ) ^ n = balancedFactor d / (n : ℝ) ^ (((d : ℝ) - 1) / 2) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      field
    rw [htail]
  refine le_of_eq ?_
  have hinside : B * (d : ℝ) ^ n / (d : ℝ) ^ (2 * n) = B / (d : ℝ) ^ n := by
    rw [mul_div_assoc, hcancel, ← div_eq_mul_inv]
  rw [mul_div_assoc, hinside, hsplit, mul_add, mul_add, mul_div_assoc]

/-- `oneDimReturn (n + 1) / (n + 1) ^ ((d - 1) / 2) ~ (√π)⁻¹ (n + 1) ^ (-d / 2)`. -/
lemma oneDim_shift_div_isEquivalent {d : ℕ} (_hd : 3 ≤ d) :
    (fun n : ℕ => oneDimReturn (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2)) ~[atTop]
      fun n : ℕ => (√π)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) := by
  have hshift := oneDimReturn_isEquivalent.comp_tendsto (tendsto_add_atTop_nat 1)
  have hden : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2)) ~[atTop]
      fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2) := .refl
  refine (hshift.div hden).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  rw [Pi.div_apply, Function.comp_apply, sqrt_mul (le_of_lt pi_pos), sqrt_eq_rpow, sqrt_eq_rpow,
    div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_inv, ← rpow_neg hn0.le]
  have hhalf : -(1 / 2 : ℝ) = -1 / 2 := by ring
  rw [hhalf, ← rpow_neg hn0.le, mul_assoc, ← rpow_add hn0]
  congr 1
  ring

theorem summable_returnProbEven_of_ge_three {d : ℕ} (hd : 3 ≤ d) :
    Summable (returnProbEven d) := by
  rw [← summable_nat_add_iff 1]
  let r₁ : ℝ := ((d : ℝ) - 1) / d
  let r₂ : ℝ := unbalancedBase d / d
  have hr1nn : 0 ≤ r₁ := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))) hd0.le
  have hr₁ : |r₁| < 1 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    rw [abs_of_nonneg hr1nn, div_lt_one hd0]
    linarith
  have hr₂ : |r₂| < 1 := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hpos : 0 < r₂ := div_pos (unbalancedBase_pos (by omega)) hd0
    rw [abs_of_pos hpos, div_lt_one hd0]
    exact unbalancedBase_lt_self hd
  have hsucc : Function.Injective (fun n : ℕ => 1 + n) := add_right_injective 1
  have hgeom₁ : Summable fun n : ℕ => r₁ ^ (n + 1) := by
    refine ((summable_geometric_of_abs_lt_one hr₁).comp_injective hsucc).congr fun n => ?_
    rw [Function.comp_apply, Nat.add_comm]
  have hgeom₂ : Summable fun n : ℕ => r₂ ^ (n + 1) := by
    refine ((summable_geometric_of_abs_lt_one hr₂).comp_injective hsucc).congr fun n => ?_
    rw [Function.comp_apply, Nat.add_comm]
  have hp : -(d : ℝ) / 2 < -1 := by
    have hd2 : (2 : ℝ) < d := by exact_mod_cast (by omega : 2 < d)
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpow : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) :=
    (summable_nat_add_iff 1).mpr ((summable_nat_rpow (p := -(d : ℝ) / 2)).mpr hp)
  have hdiv : Summable fun n : ℕ =>
      oneDimReturn (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2) :=
    (oneDim_shift_div_isEquivalent hd).summable_iff_nat.mpr (hpow.mul_left (√π)⁻¹)
  have hmajor : ∀ n, returnProbEven d (n + 1) ≤
      r₁ ^ (n + 1) + r₂ ^ (n + 1) +
        balancedFactor d * (oneDimReturn (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2)) := by
    intro n
    have hle := returnProbEven_le hd (Nat.succ_pos n)
    simp only [Nat.succ_eq_add_one] at hle
    have hr1n : 0 ≤ r₁ ^ (n + 1) := pow_nonneg hr1nn _
    have hr2n : 0 ≤ r₂ ^ (n + 1) := pow_nonneg (div_nonneg (unbalancedBase_pos (by omega)).le
      (by exact_mod_cast (show 0 ≤ d by omega))) _
    have ha : oneDimReturn (n + 1) * r₁ ^ (n + 1) ≤ r₁ ^ (n + 1) :=
      mul_le_of_le_one_left hr1n (oneDimReturn_le_one _)
    have hb : oneDimReturn (n + 1) * r₂ ^ (n + 1) ≤ r₂ ^ (n + 1) :=
      mul_le_of_le_one_left hr2n (oneDimReturn_le_one _)
    have hc : oneDimReturn (n + 1) * balancedFactor d /
        ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2) =
        balancedFactor d * (oneDimReturn (n + 1) /
          ((n + 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) / 2)) := by
      rw [mul_comm (oneDimReturn _) (balancedFactor d), mul_div_assoc]
    linarith
  exact Summable.of_nonneg_of_le (fun n => returnProbEven_nonneg d (n + 1)) hmajor
    ((hgeom₁.add hgeom₂).add (hdiv.mul_left (balancedFactor d)))

theorem summable_returnProb_of_ge_three {d : ℕ} (hd : 3 ≤ d) : Summable (returnProb d) := by
  have hd0 : d ≠ 0 := by omega
  apply Summable.even_add_odd
  · exact (summable_returnProbEven_of_ge_three hd).congr fun k => (returnProb_even hd0).symm
  · exact summable_zero.congr fun k => (returnProb_odd hd0).symm

theorem not_summable_returnProb_iff (d : ℕ) : ¬ Summable (returnProb d) ↔ d ≤ 2 := by
  constructor
  · intro hns
    contrapose! hns
    exact summable_returnProb_of_ge_three hns
  · intro hd hsum
    match d with
    | 0 =>
      have hconst : Summable (fun _ : ℕ => (1 : ℝ)) :=
        hsum.congr fun _ => by simp [returnProb]
      exact Finite.false (Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hconst)
    | 1 =>
      have heven : Summable oneDimReturn :=
        (hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).congr fun k => by
          rw [Function.comp_apply, returnProb_even (by decide : (1 : ℕ) ≠ 0), returnProbEven_one]
      exact not_summable_oneDimReturn heven
    | 2 =>
      have heven : Summable fun n => oneDimReturn n ^ 2 :=
        (hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).congr fun k => by
          rw [Function.comp_apply, returnProb_even (by decide : (2 : ℕ) ≠ 0), returnProbEven_two]
      exact not_summable_oneDimReturn_sq heven
    | n + 3 => omega

lemma tsum_ofReal_eq_top_iff {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑' n, ENNReal.ofReal (f n) = ⊤ ↔ ¬ Summable f := by
  have hEq : (fun n => ENNReal.ofReal (f n)) =
      fun n => (NNReal.mk (f n) (hf n) : ENNReal) := by
    ext n
    exact ENNReal.ofReal_eq_coe_nnreal (hf n)
  rw [hEq, ENNReal.tsum_coe_eq_top_iff_not_summable_coe]
  simp

/-- The renewal identification, stated once. The expected number of visits to the
origin equals the sum of the return probabilities, and the walk returns with
probability 1 if and only if that sum diverges. This is the renewal identity in
Feller, *An Introduction to Probability Theory and Its Applications*, Volume I,
Chapter XIII. The pinned Mathlib has no simple random walk, so the identification
is stated and not derived. -/
structure RenewalRecurrence (d : ℕ) where
  expectedVisits : ENNReal
  expectedVisits_eq : expectedVisits = ∑' n, ENNReal.ofReal (returnProb d n)
  returnsSurely : Prop
  returnsSurely_iff : returnsSurely ↔ expectedVisits = ⊤

/-- On a record domain of dimension `d`, a walking mark revisits its sites, and
therefore overwrites them, for infinitely many times if and only if `d ≤ 2`.
Dimension is the dimension of that record domain. -/
theorem walkingMark_revisits_iff (d : ℕ) (R : RenewalRecurrence d) :
    R.returnsSurely ↔ d ≤ 2 := by
  rw [R.returnsSurely_iff, R.expectedVisits_eq, tsum_ofReal_eq_top_iff (returnProb_nonneg d),
    not_summable_returnProb_iff]

#print axioms oneDimReturn_nonneg
#print axioms oneDimReturn_le_one
#print axioms centralBinom_eq_div
#print axioms factorial_le_stirling
#print axioms stirling_ratio
#print axioms oneDimReturn_isEquivalent
#print axioms not_summable_oneDimReturn
#print axioms not_summable_oneDimReturn_sq
#print axioms returnTerm_eq
#print axioms returnCount_eq
#print axioms returnProbEven_nonneg
#print axioms returnProbEven_eq
#print axioms sum_multinomial_eq_pow
#print axioms returnProbEven_one
#print axioms sum_multinomial_sq_two
#print axioms returnProbEven_two
#print axioms returnProb_nonneg
#print axioms returnProb_even
#print axioms returnProb_odd
#print axioms unbalancedBase_pos
#print axioms balancedFactor_pos
#print axioms one_sub_div_pow_lt_exp_neg
#print axioms unbalancedBase_pow
#print axioms unbalancedBase_lt_self
#print axioms log_ge_one_sub_inv
#print axioms majorantLog_mono
#print axioms exp_axis_majorant
#print axioms exp_unbalancedBase
#print axioms unbalanced_q_le
#print axioms sum_multinomial_on
#print axioms multinomial_le_card_pow
#print axioms multinomial_split
#print axioms multinomial_le_of_zero
#print axioms choose_le_exp_pow
#print axioms multinomial_le_unbalanced
#print axioms prod_pow_ge_mean
#print axioms multinomial_le_balanced
#print axioms multinomial_le_three
#print axioms sum_multinomial_sq_le
#print axioms returnProbEven_le
#print axioms oneDim_shift_div_isEquivalent
#print axioms summable_returnProbEven_of_ge_three
#print axioms summable_returnProb_of_ge_three
#print axioms not_summable_returnProb_iff
#print axioms tsum_ofReal_eq_top_iff
#print axioms walkingMark_revisits_iff

end

end Unification.Polya
