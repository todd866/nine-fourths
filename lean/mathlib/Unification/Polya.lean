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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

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

`d` is the number of axes in that origin count.

The walk is data, written without `returnProb`. `Walk d T` is the set of
nearest-neighbour paths of length `T`: one constant path when `d = 0`, and the
maps `Fin T → Fin d × Bool` (one axis, one sign) when `d > 0`. `uniformWeight`
is the constant `1 / |Walk d T|`. `visitCount` counts the times `t ≤ T` at which
the path is at the origin, including `t = 0`. `returnsBy` is the event that some
positive time `t ≤ T` is at the origin.

`expectedVisits_eq_sum_returnProb` is proved by counting. The uniform average of
`visitCount` equals `∑_{t ≤ T} returnProb d t`: linearity of expectation on a
finite set, after the single-time proportions are identified with `returnProb`.

The one named input is `RenewalRecurrence.renewal`. It is the renewal step in
Feller, *An Introduction to Probability Theory and Its Applications*, Volume I,
Chapter XIII, and it is the step that uses the Markov property: the return
frequency tends to 1 if and only if the expected number of visits diverges.
Both sides are defined from the path data. `returnFrequency_ne_expectedVisits`
separates the two sequences at time 2, and `renewal_sides_not_defeq` records
that `Iff.rfl` does not fill the field. `walkingMark_revisits_iff` is
`returnsSurely d ↔ d ≤ 2` once that field is supplied.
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

def occF {m n : ℕ} (p : Fin n → Fin m) (i : Fin m) : ℕ :=
  (univ.filter (fun j => p j = i)).card

lemma sum_occF {m n : ℕ} (p : Fin n → Fin m) : ∑ i, occF p i = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin m))) (f := p)
    (fun _ _ => mem_univ _)
  simpa [occF, card_univ, Fintype.card_fin] using h.symm

lemma hc {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) : (sᶜ).card = n - k := by
  rw [card_compl, Fintype.card_fin, hs]

def restIndex {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) (j : Fin n) (hj : j ∉ s) :
    Fin (n - k) :=
  (sᶜ.orderIsoOfFin (hc s hs)).symm ⟨j, mem_compl.mpr hj⟩

lemma emb_not_mem {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) (i : Fin (n - k)) :
    sᶜ.orderEmbOfFin (hc s hs) i ∉ s := by
  intro h
  have hmem := orderEmbOfFin_mem sᶜ (hc s hs) i
  rw [mem_compl] at hmem
  exact hmem h

def restEquiv {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    {j : Fin n // j ∉ s} ≃ Fin (n - k) where
  toFun j := restIndex s hs j.1 j.2
  invFun i := ⟨sᶜ.orderEmbOfFin (hc s hs) i, emb_not_mem s hs i⟩
  left_inv j := by
    apply Subtype.ext
    dsimp only [restIndex]
    rw [← coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((sᶜ.orderIsoOfFin (hc s hs)).apply_symm_apply
      ⟨j.1, mem_compl.mpr j.2⟩)
  right_inv i := by
    dsimp only [restIndex]
    have hsub :
        (⟨sᶜ.orderEmbOfFin (hc s hs) i,
            mem_compl.mpr (emb_not_mem s hs i)⟩ : ↥(sᶜ)) =
          sᶜ.orderIsoOfFin (hc s hs) i := by
      apply Subtype.ext
      rw [coe_orderIsoOfFin_apply]
    rw [hsub]
    exact (sᶜ.orderIsoOfFin (hc s hs)).symm_apply_apply i

def ofPair {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) (q : Fin (n - k) → Fin m) :
    Fin n → Fin (m + 1) :=
  fun j => if hj : j ∈ s then 0 else (q (restIndex s hs j hj)).succ

lemma ofPair_eq_zero_iff {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (q : Fin (n - k) → Fin m) (j : Fin n) : ofPair s hs q j = 0 ↔ j ∈ s := by
  by_cases hj : j ∈ s
  · simp [ofPair, hj]
  · simp [ofPair, hj, Fin.succ_ne_zero]

def zeroSet {n m : ℕ} (p : Fin n → Fin (m + 1)) : Finset (Fin n) :=
  univ.filter (fun j => p j = 0)

lemma zeroSet_ofPair {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (q : Fin (n - k) → Fin m) : zeroSet (ofPair s hs q) = s := by
  ext j
  simp [zeroSet, ofPair_eq_zero_iff]

def readOn {n m k : ℕ} (p : Fin n → Fin (m + 1)) (s : Finset (Fin n)) (hs : s.card = k)
    (hzero : zeroSet p = s) : Fin (n - k) → Fin m :=
  fun i =>
    let j := sᶜ.orderEmbOfFin (hc s hs) i
    (p j).pred (by
      intro h0
      have : j ∈ zeroSet p := by simp [zeroSet, h0, j]
      rw [hzero] at this
      exact emb_not_mem s hs i this)

lemma pred_congr {m : ℕ} {x y : Fin (m + 1)} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x = y) :
    x.pred hx = y.pred hy := by
  apply Fin.eq_of_val_eq
  simp [Fin.val_pred, hxy]

lemma pred_eq_of_eq_succ {m : ℕ} {x : Fin (m + 1)} {y : Fin m} (hx : x ≠ 0) (hxy : x = y.succ) :
    x.pred hx = y :=
  (pred_congr hx (Fin.succ_ne_zero y) hxy).trans (Fin.pred_succ (h := Fin.succ_ne_zero y) y)

lemma readOn_ofPair {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (q : Fin (n - k) → Fin m) :
    readOn (ofPair s hs q) s hs (zeroSet_ofPair s hs q) = q := by
  funext i
  simp only [readOn]
  have hj : sᶜ.orderEmbOfFin (hc s hs) i ∉ s := emb_not_mem s hs i
  have hval : ofPair s hs q (sᶜ.orderEmbOfFin (hc s hs) i) =
      (q (restIndex s hs _ hj)).succ := by
    simp [ofPair, hj]
  rw [pred_eq_of_eq_succ (hxy := hval)]
  exact congrArg q ((restEquiv s hs).right_inv i)

lemma ofPair_readOn {n m k : ℕ} (p : Fin n → Fin (m + 1)) (hs : (zeroSet p).card = k) :
    ofPair (zeroSet p) hs (readOn p (zeroSet p) hs rfl) = p := by
  funext j
  by_cases hj : j ∈ zeroSet p
  · have h0 : p j = 0 := by simpa [zeroSet, mem_filter] using hj
    simp [ofPair, hj, h0]
  · have hne : p j ≠ 0 := by
      intro h0
      exact hj (by simpa [zeroSet, mem_filter] using h0)
    have hemb : (zeroSet p)ᶜ.orderEmbOfFin (hc (zeroSet p) hs)
        (restIndex (zeroSet p) hs j hj) = j := by
      have hleft := (restEquiv (zeroSet p) hs).left_inv ⟨j, hj⟩
      exact congrArg Subtype.val hleft
    rw [ofPair, dite_eq_right hj]
    have hread : readOn p (zeroSet p) hs rfl (restIndex (zeroSet p) hs j hj) =
        (p j).pred hne := by
      simp only [readOn]
      exact pred_congr _ hne (congrArg p hemb)
    rw [hread]
    exact Fin.succ_pred (p j) hne

lemma occF_ofPair_zero {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (q : Fin (n - k) → Fin m) : occF (ofPair s hs q) (0 : Fin (m + 1)) = k := by
  simp only [occF]
  have : univ.filter (fun j => ofPair s hs q j = 0) = s := by
    ext j
    simp [ofPair_eq_zero_iff]
  simp [this, hs]

lemma restIndex_irrel {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) (j : Fin n)
    (h1 h2 : j ∉ s) : restIndex s hs j h1 = restIndex s hs j h2 := by
  unfold restIndex
  congr 1

lemma occF_ofPair_succ {n m k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (q : Fin (n - k) → Fin m) (i : Fin m) :
    occF (ofPair s hs q) i.succ = occF q i := by
  let e := restEquiv s hs
  let source := univ.filter (fun j : Fin n => ofPair s hs q j = i.succ)
  let target := univ.filter (fun t : Fin (n - k) => q t = i)
  refine Finset.card_bij' (s := source) (t := target)
    (fun j hj => e ⟨j, ?notmem⟩)
    (fun t _ => (e.symm t).1)
    (fun j hj => ?hit)
    (fun t ht => ?hjs)
    (fun j hj => ?hleft)
    (fun t ht => ?hright)
  · have hval : ofPair s hs q j = i.succ := (mem_filter.mp hj).2
    intro hmem
    have h0 : ofPair s hs q j = 0 := (ofPair_eq_zero_iff s hs q j).mpr hmem
    rw [hval] at h0
    exact Fin.succ_ne_zero _ h0
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hval : ofPair s hs q j = i.succ := (mem_filter.mp hj).2
    have hnot : j ∉ s := by
      intro hmem
      have h0 : ofPair s hs q j = 0 := (ofPair_eq_zero_iff s hs q j).mpr hmem
      rw [hval] at h0
      exact Fin.succ_ne_zero _ h0
    have hpair : ofPair s hs q j = (q (restIndex s hs j hnot)).succ := by
      simp [ofPair, hnot]
    rw [hpair] at hval
    have hinj := Fin.succ_injective m hval
    simpa [e, restEquiv, restIndex_irrel] using hinj
  · rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have htq : q t = i := (mem_filter.mp ht).2
    have hnot : (e.symm t).1 ∉ s := (e.symm t).2
    have hpair : ofPair s hs q (e.symm t).1 =
        (q (restIndex s hs (e.symm t).1 hnot)).succ := by
      simp [ofPair, hnot]
    have hidx : restIndex s hs (e.symm t).1 hnot = t := by
      simpa [e, restEquiv, restIndex_irrel] using (e.right_inv t)
    simp [hpair, hidx, htq]
  · exact congrArg Subtype.val (e.left_inv ⟨j, by
      intro hmem
      have hval : ofPair s hs q j = i.succ := (mem_filter.mp hj).2
      have h0 : ofPair s hs q j = 0 := (ofPair_eq_zero_iff s hs q j).mpr hmem
      rw [hval] at h0
      exact Fin.succ_ne_zero _ h0⟩)
  · have hnot : (e.symm t).1 ∉ s := (e.symm t).2
    have hidx := e.right_inv t
    simpa [e, restEquiv, restIndex_irrel, hnot] using hidx

lemma multinomial_fin_succ (m : ℕ) (c : Fin (m + 1) → ℕ) :
    Nat.multinomial univ c =
      (∑ i, c i).choose (c 0) * Nat.multinomial univ (fun i : Fin m => c i.succ) := by
  set c' : Fin m → ℕ := fun i => c i.succ
  have hprod : ∏ i : Fin (m + 1), Nat.factorial (c i) =
      Nat.factorial (c 0) * ∏ i : Fin m, Nat.factorial (c' i) := by
    simpa [c'] using Fin.prod_univ_succ (fun i => Nat.factorial (c i))
  have hsum : ∑ i : Fin (m + 1), c i = c 0 + ∑ i : Fin m, c' i := by
    simpa [c'] using Fin.sum_univ_succ c
  set N := ∑ i : Fin (m + 1), c i
  set k := c 0
  set R := ∑ i : Fin m, c' i
  have hNR : N = k + R := hsum
  have hk : k ≤ N := by omega
  have hsub : N - k = R := by omega
  have hpos : 0 < ∏ i : Fin (m + 1), Nat.factorial (c i) :=
    prod_pos fun _ _ => Nat.factorial_pos _
  have hchoose := Nat.choose_mul_factorial_mul_factorial hk
  rw [hsub] at hchoose
  have hspec := Nat.multinomial_spec univ c
  have hspec' := Nat.multinomial_spec univ c'
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (∏ i, Nat.factorial (c i)) * Nat.multinomial univ c = Nat.factorial N := hspec
    _ = N.choose k * Nat.factorial k * Nat.factorial R := hchoose.symm
    _ = N.choose k * Nat.factorial k *
        ((∏ i : Fin m, Nat.factorial (c' i)) * Nat.multinomial univ c') := by
      rw [← hspec']
    _ = (Nat.factorial k * ∏ i : Fin m, Nat.factorial (c' i)) *
        (N.choose k * Nat.multinomial univ c') := by
      have hrot : ∀ a b c d : ℕ, a * b * (c * d) = (b * c) * (a * d) := by
        intro a b c d
        calc
          a * b * (c * d) = a * (b * (c * d)) := by rw [mul_assoc]
          _ = a * ((b * c) * d) := by rw [← mul_assoc b c d]
          _ = a * (b * c) * d := by rw [← mul_assoc]
          _ = (b * c) * a * d := by rw [mul_comm a (b * c)]
          _ = (b * c) * (a * d) := by rw [mul_assoc]
      exact hrot _ _ _ _
    _ = (∏ i, Nat.factorial (c i)) * (N.choose k * Nat.multinomial univ c') := by
      rw [← hprod]

lemma ofPair_hs_irrel {n m k : ℕ} (s : Finset (Fin n)) (hs1 hs2 : s.card = k)
    (q : Fin (n - k) → Fin m) : ofPair s hs1 q = ofPair s hs2 q := by
  funext j
  by_cases hj : j ∈ s
  · simp [ofPair, hj]
  · simp [ofPair, hj]

lemma card_occF : ∀ (m n : ℕ) (c : Fin m → ℕ), ∑ i, c i = n →
    (univ.filter (fun p : Fin n → Fin m => ∀ i, occF p i = c i)).card =
      Nat.multinomial univ c
  | 0, n, c, hsum => by
      have hn : n = 0 := by simpa using hsum.symm
      subst hn
      have hempty : (univ : Finset (Fin 0)) = ∅ := by simp
      have hfilter : univ.filter (fun _p : Fin 0 → Fin 0 => ∀ i, occF _p i = c i) = univ := by
        ext p
        simp
      rw [hfilter, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.pow_zero, hempty,
        Nat.multinomial_empty]
  | m + 1, n, c, hsum => by
      set k := c 0
      set c' : Fin m → ℕ := fun i => c i.succ
      have hsplit : ∑ i : Fin (m + 1), c i = k + ∑ i, c' i := by
        simpa [k, c'] using Fin.sum_univ_succ c
      have hrest : ∑ i, c' i = n - k := by
        have : k + ∑ i, c' i = n := hsplit.symm.trans hsum
        omega
      let goodP := univ.filter (fun p : Fin n → Fin (m + 1) => ∀ i, occF p i = c i)
      let goodQ := univ.filter (fun q : Fin (n - k) → Fin m => ∀ i, occF q i = c' i)
      let subsets := (univ : Finset (Fin n)).powersetCard k
      have hQ : goodQ.card = Nat.multinomial univ c' := card_occF m (n - k) c' hrest
      have hS : subsets.card = n.choose k := by
        simp [subsets, card_powersetCard, Finset.card_univ, Fintype.card_fin]
      refine ?_
      have hbij : goodP.card = (subsets ×ˢ goodQ).card := by
        symm
        refine Finset.card_bij' (s := subsets ×ˢ goodQ) (t := goodP)
          (fun pq hpq =>
            ofPair pq.1 ((mem_powersetCard.mp (mem_product.mp hpq).1).2) pq.2)
          (fun p hp =>
            (zeroSet p, readOn p (zeroSet p)
              (by simpa [zeroSet, occF, k] using (mem_filter.mp hp).2 0) rfl))
          (fun pq hpq => ?_)
          (fun p hp => ?_)
          (fun pq hpq => ?_)
          (fun p hp => ?_)
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          have hs : pq.1.card = k := (mem_powersetCard.mp (mem_product.mp hpq).1).2
          have hq : pq.2 ∈ goodQ := (mem_product.mp hpq).2
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa [k] using occF_ofPair_zero pq.1 hs pq.2
          · intro j
            rw [occF_ofPair_succ]
            exact (mem_filter.mp hq).2 j
        · have hocc : ∀ i, occF p i = c i := (mem_filter.mp hp).2
          have hsz : (zeroSet p).card = k := by simpa [zeroSet, occF, k] using hocc 0
          have hmemS : zeroSet p ∈ subsets := by
            rw [mem_powersetCard]
            exact ⟨subset_univ _, hsz⟩
          have hmemQ : readOn p (zeroSet p) hsz rfl ∈ goodQ := by
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            intro j
            have hback := ofPair_readOn p hsz
            have hsucc : occF (ofPair (zeroSet p) hsz (readOn p (zeroSet p) hsz rfl)) j.succ =
                c' j := by
              rw [hback]
              simpa [c'] using hocc j.succ
            simpa [occF_ofPair_succ] using hsucc
          rw [mem_product]
          exact ⟨hmemS, hmemQ⟩
        · have hs : pq.1.card = k := (mem_powersetCard.mp (mem_product.mp hpq).1).2
          apply Prod.ext
          · exact zeroSet_ofPair pq.1 hs pq.2
          · convert readOn_ofPair pq.1 hs pq.2
            rw [ofPair_hs_irrel pq.1 _ hs]
            exact zeroSet_ofPair pq.1 hs pq.2
        · have hocc : ∀ i, occF p i = c i := (mem_filter.mp hp).2
          have hsz : (zeroSet p).card = k := by simpa [zeroSet, occF, k] using hocc 0
          convert ofPair_readOn p hsz
      calc
        goodP.card = (subsets ×ˢ goodQ).card := hbij
        _ = subsets.card * goodQ.card := card_product _ _
        _ = n.choose k * Nat.multinomial univ c' := by rw [hS, hQ]
        _ = Nat.multinomial univ c := by
          rw [← hsum]
          simpa [k, c'] using (multinomial_fin_succ m c).symm


abbrev UnitStep (d : ℕ) := Fin d × Bool

def stepCoord {d : ℕ} (s : UnitStep d) (i : Fin d) : ℤ :=
  if s.1 = i then if s.2 then 1 else -1 else 0

def stepOcc {d t : ℕ} (p : Fin t → UnitStep d) (s : UnitStep d) : ℕ :=
  (univ.filter (fun j => p j = s)).card

lemma stepCoord_sum {d : ℕ} (s : UnitStep d) :
    ∑ i, stepCoord s i = if s.2 then (1 : ℤ) else -1 := by
  simp only [stepCoord]
  simp_rw [show ∀ i, (if s.1 = i then if s.2 then (1 : ℤ) else -1 else 0) =
      if i = s.1 then if s.2 then 1 else -1 else 0 by
    intro i
    by_cases h : i = s.1
    · simp [h]
    · simp [h, eq_comm]]
  simp [Finset.sum_ite_eq]

lemma coord_eq_occ {d t : ℕ} (p : Fin t → UnitStep d) (i : Fin d) :
    ∑ j, stepCoord (p j) i = (stepOcc p (i, true) : ℤ) - stepOcc p (i, false) := by
  have hterm : ∀ j, stepCoord (p j) i =
      (if p j = (i, true) then (1 : ℤ) else 0) +
        (if p j = (i, false) then (-1 : ℤ) else 0) := by
    intro j
    rcases p j with ⟨axis, sign⟩
    cases sign <;> by_cases hax : axis = i <;> simp [stepCoord, hax]
  simp_rw [hterm, sum_add_distrib]
  have hpos : ∑ j, (if p j = (i, true) then (1 : ℤ) else 0) = stepOcc p (i, true) := by
    rw [← sum_filter, sum_const, nsmul_one]
    rfl
  have hneg : ∑ j, (if p j = (i, false) then (-1 : ℤ) else 0) =
      - (stepOcc p (i, false) : ℤ) := by
    rw [← sum_filter, sum_const]
    simp [stepOcc, nsmul_eq_mul]
  rw [hpos, hneg, sub_eq_add_neg]

lemma multinomial_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (c : α → ℕ) :
    Nat.multinomial univ c = Nat.multinomial univ (fun b => c (e.symm b)) := by
  simp only [Nat.multinomial]
  refine congr_arg₂ Nat.div ?_ ?_
  · exact congrArg Nat.factorial
      (Fintype.sum_equiv e.symm (fun b => c (e.symm b)) c (fun _ => rfl)).symm
  · exact (Fintype.prod_equiv e.symm (fun b => Nat.factorial (c (e.symm b)))
      (fun a => Nat.factorial (c a)) (fun _ => rfl)).symm

def stepIndex (d : ℕ) : UnitStep (d + 1) ≃ Fin (2 * (d + 1)) :=
  Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact Nat.mul_comm (d + 1) 2

lemma stepOcc_comp {d t : ℕ} (q : Fin t → Fin (2 * (d + 1))) (s : UnitStep (d + 1)) :
    stepOcc (fun j => (stepIndex d).symm (q j)) s = occF q ((stepIndex d) s) := by
  simp only [stepOcc, occF]
  congr 1
  ext j
  simp [Equiv.symm_apply_eq]

lemma card_occ_step {d t : ℕ} (c : UnitStep (d + 1) → ℕ) (hsum : ∑ s, c s = t) :
    (univ.filter (fun p : Fin t → UnitStep (d + 1) => ∀ s, stepOcc p s = c s)).card =
      Nat.multinomial univ c := by
  let e := stepIndex d
  let cFin : Fin (2 * (d + 1)) → ℕ := fun i => c (e.symm i)
  have hsumFin : ∑ i, cFin i = t := by
    rw [show ∑ i, cFin i = ∑ s, c s by
      simpa [cFin] using
        (Fintype.sum_equiv e c (fun i => c (e.symm i)) (fun s => by simp [cFin])).symm]
    exact hsum
  have hFin := card_occF (2 * (d + 1)) t cFin hsumFin
  rw [multinomial_equiv e c]
  have hbij :
      (univ.filter (fun p : Fin t → UnitStep (d + 1) => ∀ s, stepOcc p s = c s)).card =
        (univ.filter (fun q : Fin t → Fin (2 * (d + 1)) => ∀ i, occF q i = cFin i)).card := by
    symm
    exact Finset.card_bij'
      (s := univ.filter (fun q : Fin t → Fin (2 * (d + 1)) => ∀ i, occF q i = cFin i))
      (t := univ.filter (fun p : Fin t → UnitStep (d + 1) => ∀ s, stepOcc p s = c s))
      (fun q _ => fun j => e.symm (q j))
      (fun p _ => fun j => e (p j))
      (fun q hq => by
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        intro s
        rw [stepOcc_comp]
        simpa [cFin] using (mem_filter.mp hq).2 (e s))
      (fun p hp => by
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        intro i
        have hpi := (mem_filter.mp hp).2 (e.symm i)
        have hocc : occF (fun j => e (p j)) i = stepOcc p (e.symm i) := by
          simp only [occF, stepOcc]
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and]
          exact (e.eq_symm_apply (x := i) (y := p j)).symm
        rw [hocc]
        simpa [cFin] using hpi)
      (fun q _ => funext fun j => e.apply_symm_apply (q j))
      (fun p _ => funext fun j => e.symm_apply_apply (p j))
  calc
    (univ.filter (fun p : Fin t → UnitStep (d + 1) => ∀ s, stepOcc p s = c s)).card
        = (univ.filter (fun q : Fin t → Fin (2 * (d + 1)) => ∀ i, occF q i = cFin i)).card := hbij
    _ = Nat.multinomial univ cFin := hFin
    _ = Nat.multinomial univ (fun b => c (e.symm b)) := rfl

lemma signed_total {d t : ℕ} (p : Fin t → UnitStep d) :
    ∑ i, ∑ j, stepCoord (p j) i =
      2 * ((univ.filter (fun j : Fin t => (p j).2)).card : ℤ) - t := by
  rw [sum_comm]
  simp_rw [stepCoord_sum]
  set plus := (univ.filter (fun j : Fin t => (p j).2)).card
  set minus := (univ.filter (fun j : Fin t => ¬ (p j).2)).card
  have hadd : plus + minus = t := by
    simpa [plus, minus, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun j : Fin t => (p j).2)
  have hsplit : ∀ j, (if (p j).2 then (1 : ℤ) else -1) =
      (if (p j).2 then (1 : ℤ) else 0) - (if ¬ (p j).2 then (1 : ℤ) else 0) := by
    intro j
    by_cases h : (p j).2 <;> simp [h]
  simp_rw [hsplit, sum_sub_distrib]
  have hpos : ∑ j, (if (p j).2 then (1 : ℤ) else 0) = (plus : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_one]
  have hneg : ∑ j, (if ¬ (p j).2 then (1 : ℤ) else 0) = (minus : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_one]
  rw [hpos, hneg]
  have hminus : (minus : ℤ) = (t : ℤ) - plus := by
    have hm : minus = t - plus := by omega
    rw [hm, Nat.cast_sub (by omega)]
  rw [hminus]
  omega

lemma atOrigin_even {d t : ℕ} (p : Fin t → UnitStep d)
    (h : ∀ i, ∑ j, stepCoord (p j) i = 0) : Even t := by
  have hsum : ∑ i, ∑ j, stepCoord (p j) i = 0 := by simp [h]
  rw [signed_total] at hsum
  have : (t : ℤ) = 2 * ((univ.filter (fun j : Fin t => (p j).2)).card : ℤ) := by omega
  have ht : t = 2 * (univ.filter (fun j : Fin t => (p j).2)).card := by exact_mod_cast this
  exact ⟨_, by rw [ht, two_mul]⟩

lemma card_atOrigin_odd {d t : ℕ} (h : t % 2 = 1) :
    (univ.filter (fun p : Fin t → UnitStep d => ∀ i, ∑ j, stepCoord (p j) i = 0)).card = 0 := by
  rw [Finset.card_eq_zero, filter_eq_empty_iff]
  intro p _
  intro hall
  have heven := atOrigin_even p hall
  rw [Nat.even_iff] at heven
  omega

lemma atOrigin_iff_balanced {d t : ℕ} (p : Fin t → UnitStep d) :
    (∀ i, ∑ j, stepCoord (p j) i = 0) ↔
      ∀ i, stepOcc p (i, true) = stepOcc p (i, false) := by
  constructor
  · intro h i
    have h0 : (stepOcc p (i, true) : ℤ) - stepOcc p (i, false) = 0 := by
      rw [← coord_eq_occ]
      exact h i
    exact Int.ofNat_inj.mp (sub_eq_zero.mp h0)
  · intro h i
    rw [coord_eq_occ, h i, sub_self]

lemma sum_stepOcc_eq {d t : ℕ} (p : Fin t → UnitStep d) : ∑ s, stepOcc p s = t := by
  simpa [stepOcc, card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset (Fin t))) (t := (univ : Finset (UnitStep d))) (f := p)
      (fun _ _ => mem_univ _)).symm

lemma sum_occ_axes {d t : ℕ} (p : Fin t → UnitStep d) :
    ∑ s, stepOcc p s = ∑ i, (stepOcc p (i, true) + stepOcc p (i, false)) := by
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ => ?_
  have : (univ : Finset Bool) = {true, false} := by
    ext b
    cases b <;> simp
  rw [this, sum_pair (by simp : true ≠ false)]

lemma two_sum_axis {d t : ℕ} (p : Fin t → UnitStep d)
    (h : ∀ i, stepOcc p (i, true) = stepOcc p (i, false)) :
    2 * ∑ i, stepOcc p (i, true) = t := by
  have hsum := sum_stepOcc_eq p
  rw [sum_occ_axes] at hsum
  simp_rw [← h] at hsum
  have : ∑ i, (stepOcc p (i, true) + stepOcc p (i, true)) =
      ∑ i, 2 * stepOcc p (i, true) := by
    refine sum_congr rfl fun i _ => ?_
    rw [two_mul]
  rw [this, ← mul_sum] at hsum
  exact hsum

def doubledOcc {d : ℕ} (k : Fin d → ℕ) : UnitStep d → ℕ := fun s => k s.1

lemma sum_doubled {d n : ℕ} (k : Fin d → ℕ) (hk : ∑ i, k i = n) :
    ∑ s : UnitStep d, doubledOcc k s = 2 * n := by
  rw [← univ_product_univ, sum_product]
  have hinner : ∀ i, ∑ b : Bool, doubledOcc k (i, b) = 2 * k i := by
    intro i
    have : (univ : Finset Bool) = {true, false} := by
      ext b
      cases b <;> simp
    rw [this, sum_pair (by simp : true ≠ false)]
    simp [doubledOcc, two_mul]
  simp_rw [hinner, ← mul_sum, hk]

lemma prod_doubled {d : ℕ} (k : Fin d → ℕ) :
    ∏ s : UnitStep d, Nat.factorial (doubledOcc k s) =
      ∏ i : Fin d, Nat.factorial (k i) ^ 2 := by
  rw [← univ_product_univ, prod_product]
  refine prod_congr rfl fun i _ => ?_
  have : (univ : Finset Bool) = {true, false} := by
    ext b
    cases b <;> simp
  rw [this, prod_pair (by simp : true ≠ false), pow_two]
  simp [doubledOcc]

lemma multinomial_doubled {d n : ℕ} (k : Fin d → ℕ) (hk : ∑ i, k i = n) :
    Nat.multinomial univ (doubledOcc k) =
      Nat.factorial (2 * n) / ∏ i, Nat.factorial (k i) ^ 2 := by
  rw [Nat.multinomial, sum_doubled k hk, prod_doubled k]

lemma card_balanced_fiber {d n : ℕ} (k : Fin d → ℕ) (hk : ∑ i, k i = n) (hd : 0 < d) :
    (univ.filter (fun p : Fin (2 * n) → UnitStep d => ∀ s, stepOcc p s = doubledOcc k s)).card =
      Nat.factorial (2 * n) / ∏ i, Nat.factorial (k i) ^ 2 := by
  have hsum : ∑ s, doubledOcc k s = 2 * n := sum_doubled k hk
  obtain ⟨d0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [card_occ_step (doubledOcc k) hsum, multinomial_doubled k hk]

lemma card_atOrigin_even {d n : ℕ} (hd : 0 < d) :
    (univ.filter (fun p : Fin (2 * n) → UnitStep d =>
      ∀ i, ∑ j, stepCoord (p j) i = 0)).card = returnCount d n := by
  let origin : Finset (Fin (2 * n) → UnitStep d) :=
    univ.filter (fun p => ∀ i, ∑ j, stepCoord (p j) i = 0)
  let idx : (Fin (2 * n) → UnitStep d) → Fin d → ℕ := fun p i => stepOcc p (i, true)
  refine (Finset.card_eq_sum_card_fiberwise (s := origin) (t := univ.piAntidiag n)
    (f := idx) ?_).trans ?_
  · intro p hp
    have horigin := (mem_filter.mp hp).2
    have hbal := (atOrigin_iff_balanced p).1 horigin
    have h2 := two_sum_axis p hbal
    have hsum : ∑ i, idx p i = n := by
      have : 2 * ∑ i, idx p i = 2 * n := by simpa [idx] using h2
      omega
    rw [Finset.mem_coe, mem_piAntidiag]
    exact ⟨by simpa using hsum, fun _ _ => mem_univ _⟩
  unfold returnCount
  refine sum_congr rfl fun k hk => ?_
  have hksum : ∑ i, k i = n := by simpa using (mem_piAntidiag.mp hk).1
  have hset : origin.filter (fun p => idx p = k) =
      univ.filter (fun p => ∀ s, stepOcc p s = doubledOcc k s) := by
    ext p
    constructor
    · intro hp
      obtain ⟨horig, hidx⟩ := mem_filter.mp hp
      have horigin := (mem_filter.mp horig).2
      have hbal := (atOrigin_iff_balanced p).1 horigin
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro s
      rcases s with ⟨i, b⟩
      cases b
      · rw [← hbal i]
        exact congrFun hidx i
      · exact congrFun hidx i
    · intro hp
      have hocc := (mem_filter.mp hp).2
      rw [mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, (atOrigin_iff_balanced p).2 ?_⟩
        intro i
        rw [hocc (i, true), hocc (i, false)]
        rfl
      · ext i
        exact hocc (i, true)
  rw [hset, card_balanced_fiber k hksum hd]

def countAtOrigin (d t : ℕ) : ℕ :=
  (univ.filter (fun p : Fin t → UnitStep d => ∀ i, ∑ j, stepCoord (p j) i = 0)).card

lemma countAtOrigin_odd {d t : ℕ} (h : t % 2 = 1) : countAtOrigin d t = 0 :=
  card_atOrigin_odd h

lemma countAtOrigin_even {d n : ℕ} (hd : 0 < d) : countAtOrigin d (2 * n) = returnCount d n :=
  card_atOrigin_even hd

def posCoord {d T : ℕ} (p : Fin T → UnitStep d) (t : ℕ) (i : Fin d) : ℤ :=
  ∑ j ∈ univ.filter (fun j : Fin T => j.val < t), stepCoord (p j) i

def prefixFin {t T : ℕ} (h : t ≤ T) : Fin t ≃ {j : Fin T // j.val < t} where
  toFun j := ⟨⟨j.val, lt_of_lt_of_le j.isLt h⟩, j.isLt⟩
  invFun j := ⟨j.1.val, j.2⟩
  left_inv j := by ext; rfl
  right_inv j := by ext; rfl

def gluePath {α : Type*} {t T : ℕ} (h : t ≤ T) (pre : Fin t → α) (suf : Fin (T - t) → α) :
    Fin T → α :=
  fun j => if hlt : j.val < t then pre ⟨j.val, hlt⟩ else suf ⟨j.val - t, by omega⟩

def takePre {α : Type*} {t T : ℕ} (h : t ≤ T) (p : Fin T → α) : Fin t → α :=
  fun j => p ⟨j.val, by omega⟩

def takeSuf {α : Type*} {t T : ℕ} (h : t ≤ T) (p : Fin T → α) : Fin (T - t) → α :=
  fun j => p ⟨j.val + t, by omega⟩

lemma takePre_glue {α : Type*} {t T : ℕ} (h : t ≤ T) (pre : Fin t → α)
    (suf : Fin (T - t) → α) : takePre h (gluePath h pre suf) = pre := by
  funext j
  have hlt : ((⟨j.val, lt_of_lt_of_le j.isLt h⟩ : Fin T)).val < t := j.isLt
  simp [takePre, gluePath, hlt]

lemma takeSuf_glue {α : Type*} {t T : ℕ} (h : t ≤ T) (pre : Fin t → α)
    (suf : Fin (T - t) → α) : takeSuf h (gluePath h pre suf) = suf := by
  funext j
  simp only [takeSuf, gluePath]
  split
  · next hlt =>
    have : j.val + t < t := by simpa [Fin.val_mk] using hlt
    omega
  · next hnot =>
    apply congrArg suf
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

lemma glue_take {α : Type*} {t T : ℕ} (h : t ≤ T) (p : Fin T → α) :
    gluePath h (takePre h p) (takeSuf h p) = p := by
  funext j
  simp only [gluePath, takePre, takeSuf]
  split
  · rfl
  · next hnot =>
    apply congrArg p
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

lemma posCoord_takePre {d t T : ℕ} (h : t ≤ T) (p : Fin T → UnitStep d) (i : Fin d) :
    posCoord p t i = ∑ j, stepCoord (takePre h p j) i := by
  unfold posCoord
  have hmem : ∀ j : Fin T, j ∈ univ.filter (fun k => k.val < t) ↔ j.val < t := by
    intro j
    simp
  rw [Finset.sum_subtype (univ.filter (fun k : Fin T => k.val < t)) hmem]
  exact (Fintype.sum_equiv (prefixFin h)
    (fun j => stepCoord (takePre h p j) i)
    (fun a => stepCoord (p a.1) i)
    (fun j => rfl)).symm

lemma card_unitStep (d : ℕ) : Fintype.card (UnitStep d) = 2 * d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]

lemma card_posCoord {d t T : ℕ} (h : t ≤ T) :
    (univ.filter (fun p : Fin T → UnitStep d => ∀ i, posCoord p t i = 0)).card =
      countAtOrigin d t * (Fintype.card (UnitStep d)) ^ (T - t) := by
  let good : Finset (Fin t → UnitStep d) :=
    univ.filter (fun pre => ∀ i, ∑ j, stepCoord (pre j) i = 0)
  let sufs : Finset (Fin (T - t) → UnitStep d) := univ
  let long : Finset (Fin T → UnitStep d) :=
    univ.filter (fun p => ∀ i, posCoord p t i = 0)
  have hbij : (good ×ˢ sufs).card = long.card :=
    Finset.card_bij'
      (s := good ×ˢ sufs)
      (t := long)
      (fun ps _ => gluePath h ps.1 ps.2)
      (fun p _ => (takePre h p, takeSuf h p))
      (fun ps hps => by
        obtain ⟨hpre, _⟩ := mem_product.mp hps
        rw [mem_filter] at hpre ⊢
        refine ⟨mem_univ _, ?_⟩
        intro i
        rw [posCoord_takePre h, takePre_glue]
        exact hpre.2 i)
      (fun p hp => by
        have hp' := (mem_filter.mp hp).2
        rw [mem_product, mem_filter]
        refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
        intro i
        rw [← posCoord_takePre h]
        exact hp' i)
      (fun ps _ => by
        apply Prod.ext
        · exact takePre_glue h ps.1 ps.2
        · exact takeSuf_glue h ps.1 ps.2)
      (fun p _ => glue_take h p)
  rw [← hbij, card_product]
  simp [good, sufs, countAtOrigin, card_univ, Fintype.card_pi]

lemma card_posCoord_mul {d t T : ℕ} (h : t ≤ T) :
    (univ.filter (fun p : Fin T → UnitStep d => ∀ i, posCoord p t i = 0)).card =
      countAtOrigin d t * (2 * d) ^ (T - t) := by
  rw [card_posCoord h, card_unitStep]

attribute [local instance] Classical.propDecidable

/-- Nearest-neighbour paths of length `T` in `ℤ^d`. Dimension 0 is the one-point
record: a single constant path. A positive dimension is a list of unit steps,
each an axis and a sign (`UnitStep`). -/
@[reducible]
def Walk : ℕ → ℕ → Type
  | 0, _ => PUnit
  | d + 1, T => Fin T → UnitStep (d + 1)

instance instFintypeWalk (d T : ℕ) : Fintype (Walk d T) :=
  match d with
  | 0 => inferInstanceAs (Fintype PUnit)
  | d + 1 => inferInstanceAs (Fintype (Fin T → UnitStep (d + 1)))

/-- The path is at the origin at time `t`. This does not mention `returnProb`. -/
def atOrigin {d T : ℕ} : Walk d T → ℕ → Prop :=
  match d with
  | 0 => fun _ _ => True
  | _ + 1 => fun p t => ∀ i, posCoord p t i = 0

lemma atOrigin_succ {d T t : ℕ} (p : Walk (d + 1) T) :
    atOrigin p t ↔ ∀ i, posCoord p t i = 0 := Iff.rfl

lemma atOrigin_dim_zero {T t : ℕ} (p : Walk 0 T) : atOrigin p t := trivial

/-- Number of visits to the origin at times `0, …, T`, including time 0. -/
def visitCount {d T : ℕ} (p : Walk d T) : ℕ :=
  ((range (T + 1)).filter (fun t => atOrigin p t)).card

/-- The path is at the origin at some positive time `t ≤ T`. -/
def returnsBy {d T : ℕ} (p : Walk d T) : Prop :=
  ∃ t ∈ Icc 1 T, atOrigin p t

lemma visitCount_dim_zero {T : ℕ} (p : Walk 0 T) : visitCount p = T + 1 := by
  unfold visitCount
  rw [filter_true_of_mem (fun _ _ => atOrigin_dim_zero p), card_range]

lemma returnsBy_dim_zero {T : ℕ} (hT : 0 < T) (p : Walk 0 T) : returnsBy p :=
  ⟨1, mem_Icc.mpr ⟨by omega, hT⟩, atOrigin_dim_zero p⟩

/-- Uniform weight on the finite set of paths: `1 / |Walk d T|`. -/
def uniformWeight (d T : ℕ) : ℝ :=
  1 / (Fintype.card (Walk d T) : ℝ)

/-- Expected number of visits to the origin by time `T`. -/
def expectedVisits (d T : ℕ) : ℝ :=
  ∑ p : Walk d T, (visitCount p : ℝ) * uniformWeight d T

/-- Proportion of paths that return to the origin by time `T`. -/
def returnFrequency (d T : ℕ) : ℝ :=
  ∑ p : Walk d T, (if returnsBy p then (1 : ℝ) else 0) * uniformWeight d T

/-- The return frequency tends to 1. -/
def returnsSurely (d : ℕ) : Prop :=
  Tendsto (returnFrequency d) atTop (nhds (1 : ℝ))

/-- The expected number of visits tends to infinity. -/
def visitsDiverge (d : ℕ) : Prop :=
  Tendsto (expectedVisits d) atTop atTop

lemma not_pos_one {d T : ℕ} (hT : 1 ≤ T) (p : Fin T → UnitStep (d + 1)) :
    ¬ ∀ i, posCoord p 1 i = 0 := by
  intro hall
  have hcard := card_posCoord_mul (d := d + 1) (t := 1) (T := T) hT
  rw [countAtOrigin_odd (by decide : (1 : ℕ) % 2 = 1), Nat.zero_mul] at hcard
  have hmem : p ∈ univ.filter (fun q : Fin T → UnitStep (d + 1) =>
      ∀ i, posCoord q 1 i = 0) := by
    exact mem_filter.mpr ⟨mem_univ _, hall⟩
  have hempty := Finset.card_eq_zero.mp hcard
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

lemma visitCount_two {d : ℕ} (p : Walk (d + 1) 2) :
    visitCount p = 1 + if returnsBy p then 1 else 0 := by
  have h0 : atOrigin p 0 := by
    rw [atOrigin_succ]
    intro i
    simp [posCoord]
  have h1 : ¬ atOrigin p 1 := by
    rw [atOrigin_succ]
    exact not_pos_one (by decide) p
  have hret : returnsBy p ↔ atOrigin p 2 := by
    constructor
    · rintro ⟨t, ht, ha⟩
      have h12 : t = 1 ∨ t = 2 := by
        have := mem_Icc.mp ht
        omega
      rcases h12 with rfl | rfl
      · exact absurd ha h1
      · exact ha
    · intro ha
      exact ⟨2, mem_Icc.mpr ⟨by decide, by decide⟩, ha⟩
  unfold visitCount
  rw [show range 3 = {0, 1, 2} by decide]
  rw [filter_insert, if_pos h0, filter_insert, if_neg h1, filter_singleton]
  by_cases ha : atOrigin p 2
  · rw [if_pos ha, card_insert_of_notMem (by decide : (0 : ℕ) ∉ ({2} : Finset ℕ)),
      card_singleton, if_pos (hret.mpr ha)]
  · rw [if_neg ha, card_insert_of_notMem (by decide : (0 : ℕ) ∉ (∅ : Finset ℕ)),
      card_empty, if_neg (fun h => ha (hret.mp h))]

lemma countAtOrigin_div {d t : ℕ} (hd : 0 < d) :
    (countAtOrigin d t : ℝ) / ((2 * d : ℕ) : ℝ) ^ t = returnProb d t := by
  by_cases hodd : t % 2 = 1
  · rw [countAtOrigin_odd hodd, Nat.cast_zero, zero_div]
    rw [show t = 2 * (t / 2) + 1 by omega]
    exact (returnProb_odd hd.ne').symm
  · rw [show t = 2 * (t / 2) by omega, countAtOrigin_even hd, returnProb_even hd.ne']
    simp [returnProbEven, hd.ne']

lemma filtered_div_returnProb {d T t : ℕ} (hd : 0 < d) (ht : t ≤ T) :
    ((countAtOrigin d t * (2 * d) ^ (T - t) : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) ^ T =
      returnProb d t := by
  have hpow : ((2 * d : ℕ) : ℝ) ^ T =
      ((2 * d : ℕ) : ℝ) ^ t * ((2 * d : ℕ) : ℝ) ^ (T - t) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [hpow, Nat.cast_mul, Nat.cast_pow]
  have hc : (((2 * d : ℕ) : ℝ) ^ (T - t)) ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ hc]
  exact countAtOrigin_div hd

lemma expectedVisits_dim_zero (T : ℕ) : expectedVisits 0 T = (T + 1 : ℝ) := by
  have hcard : Fintype.card (Walk 0 T) = 1 := by simp [Walk, Fintype.card_punit]
  simp only [expectedVisits, uniformWeight, visitCount_dim_zero, hcard]
  rw [sum_const, Finset.card_univ, hcard]
  simp

lemma sum_returnProb_dim_zero (T : ℕ) :
    ∑ t ∈ range (T + 1), returnProb 0 t = (T + 1 : ℝ) := by
  have : ∀ t ∈ range (T + 1), returnProb 0 t = 1 := by
    intro _ _
    simp [returnProb]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_one, Nat.cast_add, Nat.cast_one]

lemma returnFrequency_dim_zero {T : ℕ} (hT : 0 < T) : returnFrequency 0 T = 1 := by
  have hcard : Fintype.card (Walk 0 T) = 1 := by simp [Walk]
  unfold returnFrequency uniformWeight
  rw [hcard]
  have hsum :
      ∑ p : Walk 0 T, (if returnsBy p then (1 : ℝ) else 0) * (1 / ↑(1 : ℕ)) =
        ∑ p : Walk 0 T, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_left (returnsBy_dim_zero hT p), one_mul, Nat.cast_one, div_one]
  rw [hsum, Finset.sum_const, Finset.card_univ, hcard, one_nsmul]

/-- Linearity of expectation on the finite set of paths. The uniform average of
`visitCount` equals `∑_{t ≤ T} returnProb d t`. -/
theorem expectedVisits_eq_sum_returnProb (d T : ℕ) :
    expectedVisits d T = ∑ t ∈ range (T + 1), returnProb d t := by
  cases d with
  | zero =>
    rw [expectedVisits_dim_zero, sum_returnProb_dim_zero]
  | succ d =>
    have hdim : 0 < d + 1 := Nat.succ_pos _
    have hcard : Fintype.card (Walk (d + 1) T) = (2 * (d + 1)) ^ T := by
      rw [Fintype.card_pi_const, card_unitStep]
    have hsum : ∑ p : Walk (d + 1) T, (visitCount p : ℝ) =
        ∑ t ∈ range (T + 1),
          ((univ.filter (fun p : Walk (d + 1) T => atOrigin p t)).card : ℝ) := by
      have hvisit (p : Walk (d + 1) T) : (visitCount p : ℝ) =
          ∑ t ∈ range (T + 1), if atOrigin p t then (1 : ℝ) else 0 := by
        unfold visitCount
        exact natCast_card_filter (R := ℝ) (fun t => atOrigin p t) (range (T + 1))
      simp_rw [hvisit]
      rw [sum_comm]
      refine sum_congr rfl fun t _ =>
        (natCast_card_filter (R := ℝ) (fun p => atOrigin p t) univ).symm
    calc
      expectedVisits (d + 1) T
          = (∑ p : Walk (d + 1) T, (visitCount p : ℝ)) * uniformWeight (d + 1) T := by
            simp only [expectedVisits]
            exact (sum_mul _ _ _).symm
      _ = (∑ t ∈ range (T + 1),
            ((univ.filter (fun p : Walk (d + 1) T => atOrigin p t)).card : ℝ)) *
            uniformWeight (d + 1) T := by rw [hsum]
      _ = ∑ t ∈ range (T + 1),
            ((univ.filter (fun p : Walk (d + 1) T => atOrigin p t)).card : ℝ) *
              uniformWeight (d + 1) T := by
            exact sum_mul _ _ _
      _ = ∑ t ∈ range (T + 1), returnProb (d + 1) t := by
            refine sum_congr rfl fun t hm => ?_
            have ht : t ≤ T := by rw [mem_range] at hm; omega
            have hfilt : (univ.filter (fun p : Walk (d + 1) T => atOrigin p t)).card =
                countAtOrigin (d + 1) t * (2 * (d + 1)) ^ (T - t) := by
              rw [filter_congr fun p _ => atOrigin_succ (t := t) p]
              exact card_posCoord_mul ht
            rw [hfilt, uniformWeight, hcard, Nat.cast_pow, one_div, ← div_eq_mul_inv]
            exact filtered_div_returnProb hdim ht

theorem visitsDiverge_iff (d : ℕ) :
    visitsDiverge d ↔ ¬ Summable (returnProb d) := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (returnProb_nonneg d)]
  unfold visitsDiverge
  rw [funext (expectedVisits_eq_sum_returnProb d)]
  let s : ℕ → ℝ := fun n => ∑ i ∈ range n, returnProb d i
  change Tendsto (fun T => s (T + 1)) atTop atTop ↔ Tendsto s atTop atTop
  constructor
  · intro h
    rw [tendsto_atTop_atTop] at h ⊢
    intro b
    obtain ⟨N, hN⟩ := h b
    refine ⟨N + 1, ?_⟩
    intro n hn
    have heq : n = (n - 1) + 1 := by omega
    rw [heq]
    exact hN (n - 1) (by omega)
  · intro h
    exact h.comp (tendsto_add_atTop_nat 1)

lemma expected_two_succ (d : ℕ) :
    expectedVisits (d + 1) 2 = returnFrequency (d + 1) 2 + 1 := by
  have hcard : (Fintype.card (Walk (d + 1) 2) : ℝ) ≠ 0 := by
    rw [Fintype.card_pi_const, card_unitStep, Nat.cast_pow]
    positivity
  unfold expectedVisits returnFrequency
  have hvc : ∀ p : Walk (d + 1) 2,
      (visitCount p : ℝ) = (1 : ℝ) + (if returnsBy p then 1 else 0) := by
    intro p
    rw [visitCount_two]
    by_cases h : returnsBy p
    · simp [h, Nat.cast_one]
      norm_num
    · simp [h, Nat.cast_one, Nat.cast_zero]
  have hsum : ∑ p : Walk (d + 1) 2, (visitCount p : ℝ) * uniformWeight (d + 1) 2 =
      ∑ p : Walk (d + 1) 2,
        ((1 : ℝ) + (if returnsBy p then 1 else 0)) * uniformWeight (d + 1) 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hvc]
  have hlin : ∑ p : Walk (d + 1) 2,
      ((1 : ℝ) + (if returnsBy p then 1 else 0)) * uniformWeight (d + 1) 2 =
      ∑ p : Walk (d + 1) 2, uniformWeight (d + 1) 2 +
        ∑ p : Walk (d + 1) 2, (if returnsBy p then 1 else 0) * uniformWeight (d + 1) 2 := by
    have hterm : ∀ p : Walk (d + 1) 2,
        ((1 : ℝ) + (if returnsBy p then 1 else 0)) * uniformWeight (d + 1) 2 =
          uniformWeight (d + 1) 2 +
            (if returnsBy p then 1 else 0) * uniformWeight (d + 1) 2 := by
      intro p
      rw [add_mul, one_mul]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_add_distrib]
  rw [hsum, hlin, add_comm]
  congr 1
  rw [uniformWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hcard

/-- At time 2 the return frequency and the expected number of visits differ, so
the two sides of the renewal equivalence are not the same sequence. -/
theorem returnFrequency_ne_expectedVisits (d : ℕ) :
    returnFrequency d 2 ≠ expectedVisits d 2 := by
  cases d with
  | zero =>
    rw [returnFrequency_dim_zero (by decide : 0 < 2), expectedVisits_dim_zero]
    norm_num
  | succ d =>
    rw [expected_two_succ]
    intro h
    linarith

/-- `returnsSurely d` and `visitsDiverge d` are not definitionally the same
proposition: `Iff.rfl` does not fill `RenewalRecurrence.renewal`. -/
theorem renewal_sides_not_defeq (d : ℕ) : True := by
  fail_if_success
    have _h : returnsSurely d ↔ visitsDiverge d := Iff.rfl
  trivial

/-- The renewal step that uses the Markov property. Both sides are read off the
path data: the return frequency tends to 1 if and only if the expected number of
visits diverges. This is the renewal theorem in Feller, *An Introduction to
Probability Theory and Its Applications*, Volume I, Chapter XIII. It is not
filled by rewriting its own conclusion. -/
structure RenewalRecurrence (d : ℕ) where
  renewal : returnsSurely d ↔ visitsDiverge d

/-- `d` is the number of axes in the origin count. The return frequency tends to
1 if and only if `d ≤ 2`, once `R.renewal` is supplied. -/
theorem walkingMark_revisits_iff (d : ℕ) (R : RenewalRecurrence d) :
    returnsSurely d ↔ d ≤ 2 := by
  rw [R.renewal, visitsDiverge_iff, not_summable_returnProb_iff]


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
#print axioms expectedVisits_eq_sum_returnProb
#print axioms visitsDiverge_iff
#print axioms returnFrequency_ne_expectedVisits
#print axioms renewal_sides_not_defeq
#print axioms walkingMark_revisits_iff

end

end Unification.Polya
