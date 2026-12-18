import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-!
# The joint period of the clocks up to `n`

A clock of period `m` is `ZMod m`: after `t` ticks it shows `t`. Clocks of periods `1` to `n`
start together at zero. The joint period `L n` is the first positive time at which every one of
them is back at zero, the least common multiple of `1, …, n`. It grows faster than any power of
`n`: `n ^ π n` is an upper bound and `2 ^ n` a lower bound once `n ≥ 7`.

A clock of period `m` is the product of the prime-power clocks that divide `m`, so the joint
period is the product of one prime power per prime, the largest power of `p` not above `n`. The
clocks that carry it are the primes up to `n`, and each contributes at most a factor `n`. The
lower bound runs the other way. For `1 ≤ m ≤ n` the integral
`I m n = ∫₀¹ x ^ (m - 1) (1 - x) ^ (n - m) dx` is `1 / (m * C n m)`, and `m * C n m` divides
the joint period. With `n` and `m` chosen so that the central binomial coefficient appears,
for `n ≥ 1`, `n * C (2 * n) n` divides `L (2 * n + 1)` and `4 ^ n ≤ (2 * n + 1) * C (2 * n) n`, so
`n * 4 ^ n ≤ L (2 * n + 1)`. Adding clocks multiplies the joint return time.

**THEOREM**. `L n = ∏_{p ≤ n prime} p ^ ⌊log_p n⌋`. The joint period is carried by the
prime-power clocks alone.

**THEOREM**. `L n ≤ n ^ π n`, with `π n` the number of primes up to `n`.

**THEOREM** (Nair 1982). `2 ^ n ≤ L n` for `n ≥ 7`. Before it come `I m n = 1 / (m * C n m)` and
`m * C n m ∣ L n` for `1 ≤ m ≤ n`, then `n * C (2 * n) n ∣ L (2 * n + 1)` for `n ≥ 1`,
`4 ^ n ≤ (2 * n + 1) * C (2 * n) n` and `n * 4 ^ n ≤ L (2 * n + 1)`.

**THEOREM**. For every `k`, eventually `n ^ k < L n`: from `n ≥ max 7 ((k + 1) ^ (k + 1))` on.
The joint states of the first `L n` ticks are distinct.

**BRIDGE** (Chebyshev 1852). Chebyshev's bounds put `log L n`, the Chebyshev function `ψ n`,
between two constants times `n`. They are not proved here.

**BRIDGE** (Nair 1982). Nair's refinements of the lower bound, and the form `log L n ~ n` that
the prime number theorem gives for `L n`, are not proved here.

**THESIS**. A system of many independent clocks almost never returns to where it started, so one
line of time already holds exponentially many distinct joint states.

## REPORT

**THEOREM**. `jointPeriod n` is `(Icc 1 n).lcm id`. It is the least positive `t` with every
clock of period `1..n` at zero, and the map `t ↦ (t mod m)` is injective on
`Fin (jointPeriod n)`, so the first `jointPeriod n` ticks hold that many distinct joint states.
It equals `∏_{p ≤ n prime} p ^ p.log n`, the same with the exponent `⌊log n / log p⌋`, and
`log (jointPeriod n) = ψ n`. It is at most `n ^ π n`. For `1 ≤ m ≤ n`, `I m n = 1 / (m * C n m)`
and `m * C n m` divides it. For `n ≥ 1`, `n * C (2 * n) n` and `n * (2 * n + 1) * C (2 * n) n`
divide `jointPeriod (2 * n + 1)`, `4 ^ n ≤ (2 * n + 1) * C (2 * n) n`, and
`n * 4 ^ n ≤ jointPeriod (2 * n + 1)`. For `n ≥ 7`, `2 ^ n ≤ jointPeriod n`. For every `k` and
every `n ≥ max 7 ((k + 1) ^ (k + 1))`, `n ^ k < jointPeriod n`, so `n ^ k < jointPeriod n`
eventually. If `m ≤ n` then `jointPeriod m ∣ jointPeriod n`.

Two steps differ from the classical route. First, the integral is `1 / (m * C n m)`, which is
`(m - 1)! (n - m)! / n!`. It is not `1 / (m * C (n - 1) (m - 1))`: at `m = 1`, `n = 2` the
integral is `1 / 2` and the second expression is `1`. Second, the divisibility is not derived
from the integral. `m * C n m ∣ jointPeriod n` is Mathlib's `Chebyshev.mul_choose_dvd_lcmUpto`,
which compares prime multiplicities (`Nat.factorization_add_factorization_choose_le_log`). That
`I m n` is a sum of fractions with denominators at most `n`, the step from the integral to the
divisibility, is not proved.

The audit block at the end of the file shows that every theorem rests on no more than
`propext`, `Classical.choice` and `Quot.sound`, the three that `verify.sh` allows. All but one
rest on exactly the three, which come in through Mathlib's `Finset.lcm` and `lcmUpto` results.
None is free of them all.

The proofs use `Nat.lcmUpto`, `Nat.lcmUpto_eq_prod_pow_log`, `Nat.lcmUpto_eq_prod_pow_floor`,
`Nat.primesLE_eq_filter_Icc_one`, `Nat.primesLE_card_eq_primeCounting`, `Nat.pow_log_le_self`,
`Chebyshev.mul_choose_dvd_lcmUpto`, `Chebyshev.mul_mul_choose_dvd_lcmUpto`,
`Nat.add_one_mul_choose_eq`, `Nat.choose_symm_half`,
`Nat.four_pow_le_two_mul_add_one_mul_centralBinom`, `Chebyshev.two_pow_le_lcmUpto`,
`Nat.lt_two_pow_self`, `Complex.betaIntegral_eval_nat_add_one_right`,
`intervalIntegral.integral_ofReal`, `ZMod.natCast_eq_zero_iff` and `Nat.eq_zero_of_dvd_of_lt`.
The Chebyshev bounds and Nair's refinements, with the prime number theorem form `log L n ~ n`,
are **BRIDGE**. The reading of the joint states is **THESIS**.
-/

namespace Unification.JointPeriod

open Finset
open scoped BigOperators

noncomputable section

/-- **DEFINITION**. The joint period of the clocks of periods `1` to `n`: the least common
multiple of `1, …, n`, the first positive time at which every clock is back at zero. -/
def jointPeriod (n : ℕ) : ℕ := (Icc 1 n).lcm id

/-- **THEOREM**. The joint period is Mathlib's `Nat.lcmUpto`. -/
theorem jointPeriod_eq_lcmUpto (n : ℕ) : jointPeriod n = Nat.lcmUpto n := rfl

/-- **THEOREM**. The joint period is positive. -/
theorem jointPeriod_pos (n : ℕ) : 0 < jointPeriod n := Nat.lcmUpto_pos n

/-- **THEOREM**. The joint period is the least positive time at which every clock of period
`1..n` is back at zero. -/
theorem jointPeriod_isLeast (n : ℕ) :
    IsLeast {t : ℕ | 0 < t ∧ ∀ m ∈ Icc 1 n, (t : ZMod m) = 0} (jointPeriod n) := by
  refine ⟨⟨jointPeriod_pos n, fun m hm => ?_⟩, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff]
    exact dvd_lcm hm
  · rintro t ⟨ht, hall⟩
    have hd : jointPeriod n ∣ t :=
      lcm_dvd fun m hm => (ZMod.natCast_eq_zero_iff t m).mp (hall m hm)
    exact Nat.le_of_dvd ht hd

/-- **THEOREM**. Adding a clock never shortens the joint period. -/
theorem jointPeriod_dvd_jointPeriod {m n : ℕ} (h : m ≤ n) : jointPeriod m ∣ jointPeriod n :=
  Nat.lcmUpto_dvd_lcmUpto h

/-- **THEOREM**. The joint period is the product over the primes `p ≤ n` of the largest power of
`p` not above `n`, `p ^ p.log n`: the prime-power clocks alone carry it. -/
theorem jointPeriod_eq_prod_primePow (n : ℕ) :
    jointPeriod n = ∏ p ∈ Icc 1 n with p.Prime, p ^ p.log n := by
  rw [jointPeriod_eq_lcmUpto, Nat.lcmUpto_eq_prod_pow_log, Nat.primesLE_eq_filter_Icc_one]

/-- **THEOREM**. The same product with the exponent written `⌊log n / log p⌋`. -/
theorem jointPeriod_eq_prod_primePow_floor (n : ℕ) :
    jointPeriod n =
      ∏ p ∈ Icc 1 n with p.Prime, p ^ (⌊Real.log n / Real.log p⌋₊ : ℕ) := by
  rw [jointPeriod_eq_lcmUpto, Nat.lcmUpto_eq_prod_pow_floor, Nat.primesLE_eq_filter_Icc_one]

/-- **THEOREM**. The joint period is at most `n ^ π n`, where `π n` is the number of primes up
to `n`: one factor of at most `n` per prime. -/
theorem jointPeriod_le (n : ℕ) : jointPeriod n ≤ n ^ Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting, jointPeriod_eq_prod_primePow,
    ← Nat.primesLE_eq_filter_Icc_one]
  calc
    ∏ p ∈ Nat.primesLE n, p ^ p.log n ≤ ∏ p ∈ Nat.primesLE n, n := by
      refine prod_le_prod fun p hp => Nat.pow_log_le_self p ?_
      have hp' := Nat.le_of_mem_primesLE hp
      have hpp := (Nat.prime_of_mem_primesLE hp).pos
      omega
    _ = n ^ (Nat.primesLE n).card := prod_const n

/-- **THEOREM**. The logarithm of the joint period is the Chebyshev function `ψ n`. -/
theorem log_jointPeriod_eq_psi (n : ℕ) : Real.log (jointPeriod n) = Chebyshev.psi n := by
  rw [jointPeriod_eq_lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]

/-- **THEOREM**. `∏_{j ≤ N} (a + j) * (a - 1)! = (a + N)!` for `a ≥ 1`. -/
private theorem prod_add_mul_factorial (a N : ℕ) (ha : 1 ≤ a) :
    (∏ j ∈ range (N + 1), (a + j)) * (a - 1).factorial = (a + N).factorial := by
  have hsucc : (a - 1).succ = a := by omega
  induction N with
  | zero =>
      rw [Finset.prod_range_one]
      calc
        (a + 0) * (a - 1).factorial = (a - 1).succ * (a - 1).factorial := by rw [add_zero, hsucc]
        _ = ((a - 1).succ).factorial := (Nat.factorial_succ _).symm
        _ = (a + 0).factorial := by rw [add_zero, hsucc]
  | succ N ih =>
      calc
        (∏ j ∈ range (N + 1 + 1), (a + j)) * (a - 1).factorial =
            ((∏ j ∈ range (N + 1), (a + j)) * (a + (N + 1))) * (a - 1).factorial := by
              rw [Finset.prod_range_succ]
        _ = (a + N).factorial * (a + (N + 1)) := by
            rw [mul_right_comm]
            exact congrArg (fun x => x * (a + (N + 1))) ih
        _ = (a + (N + 1)).factorial := by
            have h : (a + N).succ = a + (N + 1) := by omega
            conv_rhs => rw [← h]
            rw [Nat.factorial_succ]
            ring

/-- **THEOREM**. Nair's integral: for `1 ≤ m ≤ n`, the integral of `x ^ (m - 1) (1 - x) ^ (n - m)`
over `0..1` is `(m - 1)! (n - m)! / n!`, which is `1 / (m * C n m)`. -/
theorem integral_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ x in (0 : ℝ)..1, x ^ (m - 1 : ℕ) * (1 - x) ^ (n - m : ℕ) = 1 / (m * n.choose m) := by
  have hmp : 0 < m := by omega
  have hbeta := Complex.betaIntegral_eval_nat_add_one_right (u := (m : ℂ))
    (by exact_mod_cast hmp) (n - m)
  rw [Complex.betaIntegral] at hbeta
  have hcast : ∀ x : ℝ, ((x ^ (m - 1 : ℕ) * (1 - x) ^ (n - m : ℕ) : ℝ) : ℂ) =
      (x : ℂ) ^ ((m : ℂ) - 1) * (1 - (x : ℂ)) ^ (((n - m : ℕ) : ℂ) + 1 - 1) := by
    intro x
    rw [show (((n - m : ℕ) : ℂ) + 1 - 1) = ((n - m : ℕ) : ℂ) by ring,
      show ((m : ℂ) - 1) = ((m - 1 : ℕ) : ℂ) by rw [Nat.cast_sub hm]; rfl,
      Complex.cpow_natCast, Complex.cpow_natCast]
    push_cast
    rfl
  have hInt : ∫ x in (0 : ℝ)..1, ((x ^ (m - 1 : ℕ) * (1 - x) ^ (n - m : ℕ) : ℝ) : ℂ) =
      ((n - m).factorial : ℂ) / ∏ j ∈ range (n - m + 1), ((m : ℂ) + j) :=
    (intervalIntegral.integral_congr fun x _ => hcast x).trans hbeta
  rw [← Complex.ofReal_inj, ← intervalIntegral.integral_ofReal, hInt]
  have hP : (∏ j ∈ range (n - m + 1), (m + j)) * (m - 1).factorial = n.factorial := by
    calc
      (∏ j ∈ range (n - m + 1), (m + j)) * (m - 1).factorial = (m + (n - m)).factorial :=
        prod_add_mul_factorial m (n - m) hm
      _ = n.factorial := by rw [show m + (n - m) = n by omega]
  have hC := Nat.choose_mul_factorial_mul_factorial hmn
  have hmf : m.factorial = m * (m - 1).factorial := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simpa using Nat.factorial_succ m'
  have hf0 : ((m - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP0 : (∏ j ∈ range (n - m + 1), ((m : ℂ) + j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have hj : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m + j by omega)
    exact_mod_cast hj.ne'
  have hC0 : ((m : ℂ) * (n.choose m : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hmp.ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne')
  rw [show ((1 / (m * n.choose m) : ℝ) : ℂ) = 1 / ((m : ℂ) * (n.choose m : ℂ)) by
      push_cast; rfl,
    div_eq_div_iff hP0 hC0, one_mul]
  refine mul_right_cancel₀ hf0 ?_
  have hPc : (∏ j ∈ range (n - m + 1), ((m : ℂ) + j)) * ((m - 1).factorial : ℂ) =
      ((n.factorial : ℕ) : ℂ) := by
    have h := congrArg (fun x : ℕ => (x : ℂ)) hP
    push_cast at h
    exact h
  have hCc : (((n.choose m : ℕ) : ℂ) * ((m.factorial : ℕ) : ℂ)) *
      (((n - m).factorial : ℕ) : ℂ) = ((n.factorial : ℕ) : ℂ) := by
    have h := congrArg (fun x : ℕ => (x : ℂ)) hC
    push_cast at h
    exact h
  rw [show ((m.factorial : ℕ) : ℂ) = (m : ℂ) * ((m - 1).factorial : ℂ) by
      exact_mod_cast hmf] at hCc
  linear_combination hCc - hPc

/-- **THEOREM**. `m * C n m` divides the joint period for `1 ≤ m ≤ n`. It is the denominator
of the integral `I m n`. -/
theorem mul_choose_dvd_jointPeriod {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    m * n.choose m ∣ jointPeriod n :=
  Chebyshev.mul_choose_dvd_lcmUpto (by omega) hmn

/-- **THEOREM**. Pascal's rule at the centre:
`(n + 1) * C (2 * n + 1) (n + 1) = (2 * n + 1) * C (2 * n) n`. -/
theorem succ_mul_choose_central (n : ℕ) :
    (n + 1) * (2 * n + 1).choose (n + 1) = (2 * n + 1) * (2 * n).choose n := by
  rw [Nat.add_one_mul_choose_eq]
  ring

/-- **THEOREM**. `n * (2 * n + 1) * C (2 * n) n` divides the joint period of the clocks up to
`2 * n + 1` for `n ≥ 1`. -/
theorem two_mul_add_one_mul_choose_central_dvd_jointPeriod {n : ℕ} (hn : n ≠ 0) :
    n * (2 * n + 1) * (2 * n).choose n ∣ jointPeriod (2 * n + 1) := by
  obtain ⟨k, hk⟩ := Chebyshev.mul_mul_choose_dvd_lcmUpto hn
  have hE : n * (n + 1) * (2 * n + 1).choose n * k =
      n * ((n + 1) * (2 * n + 1).choose (n + 1)) * k := by
    rw [Nat.choose_symm_half n]
    ring
  rw [jointPeriod_eq_lcmUpto, hk, hE, succ_mul_choose_central]
  exact ⟨k, by ring⟩

/-- **THEOREM**. For `n ≥ 1`, `n * C (2 * n) n` divides the joint period of the clocks up to
`2 * n + 1`. -/
theorem mul_choose_central_dvd_jointPeriod {n : ℕ} (hn : n ≠ 0) :
    n * (2 * n).choose n ∣ jointPeriod (2 * n + 1) := by
  have h1 : n * (2 * n).choose n ∣ n * (2 * n + 1) * (2 * n).choose n :=
    ⟨2 * n + 1, by ring⟩
  exact h1.trans (two_mul_add_one_mul_choose_central_dvd_jointPeriod hn)

/-- **THEOREM**. The central binomial coefficient is at least `4 ^ n / (2 * n + 1)`. -/
theorem four_pow_le_two_mul_add_one_mul_choose (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * (2 * n).choose n :=
  Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

/-- **THEOREM** (Nair 1982). The joint period of the clocks up to `2 * n + 1` is at least
`n * 4 ^ n` for `n ≥ 1`. -/
theorem jointPeriod_two_mul_add_one_ge {n : ℕ} (hn : n ≠ 0) :
    n * 4 ^ n ≤ jointPeriod (2 * n + 1) := by
  calc
    n * 4 ^ n ≤ n * ((2 * n + 1) * (2 * n).choose n) :=
      Nat.mul_le_mul_left n (four_pow_le_two_mul_add_one_mul_choose n)
    _ = n * (2 * n + 1) * (2 * n).choose n := by ring
    _ ≤ jointPeriod (2 * n + 1) :=
      Nat.le_of_dvd (jointPeriod_pos _) (two_mul_add_one_mul_choose_central_dvd_jointPeriod hn)

/-- **THEOREM** (Nair 1982). From `n ≥ 7` on, the joint period is at least `2 ^ n`. -/
theorem jointPeriod_ge {n : ℕ} (hn : 7 ≤ n) : 2 ^ n ≤ jointPeriod n :=
  Chebyshev.two_pow_le_lcmUpto hn

/-- **THEOREM**. `n ^ k < 2 ^ n` once `n` reaches `(k + 1) ^ (k + 1)`. Write `a` for
`n / (k + 1)`. Since `m < 2 ^ m`, `2 ^ n` is at least `(2 ^ a) ^ (k + 1)`, which is at least
`(a + 1) ^ (k + 1)`, and `(a + 1) * (k + 1)` is above `n`. So `n ^ (k + 1)` is below
`(a + 1) ^ (k + 1) * (k + 1) ^ (k + 1)`, while `n ^ k * (k + 1) ^ (k + 1)` is at most
`n ^ (k + 1)`. -/
private theorem pow_lt_two_pow {k n : ℕ} (hk : (k + 1) ^ (k + 1) ≤ n) : n ^ k < 2 ^ n := by
  have hk1 : 0 < k + 1 := Nat.succ_pos _
  have hdm : (k + 1) * (n / (k + 1)) + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
  have hmod : n % (k + 1) < k + 1 := Nat.mod_lt n hk1
  have hring : (n / (k + 1) + 1) * (k + 1) = (k + 1) * (n / (k + 1)) + (k + 1) := by ring
  have hlt : n ^ (k + 1) < ((n / (k + 1) + 1) * (k + 1)) ^ (k + 1) :=
    Nat.pow_lt_pow_left (by omega) hk1.ne'
  have hmul : ((n / (k + 1) + 1) * (k + 1)) ^ (k + 1) =
      (n / (k + 1) + 1) ^ (k + 1) * (k + 1) ^ (k + 1) := mul_pow _ _ _
  have h2a : n / (k + 1) + 1 ≤ 2 ^ (n / (k + 1)) :=
    Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hle : (n / (k + 1) + 1) ^ (k + 1) * (k + 1) ^ (k + 1) ≤
      (2 ^ (n / (k + 1))) ^ (k + 1) * (k + 1) ^ (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2a _)
  have hge : (2 ^ (n / (k + 1))) ^ (k + 1) ≤ 2 ^ n := by
    calc
      (2 ^ (n / (k + 1))) ^ (k + 1) =
          2 ^ ((k + 1) * (n / (k + 1))) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((k + 1) * (n / (k + 1)) + n % (k + 1)) :=
        Nat.pow_le_pow_right (by omega)
          (by omega : (k + 1) * (n / (k + 1)) ≤ (k + 1) * (n / (k + 1)) + n % (k + 1))
      _ = 2 ^ n := by rw [hdm]
  have hfinal : n ^ k * (k + 1) ^ (k + 1) < 2 ^ n * (k + 1) ^ (k + 1) := by
    calc
      n ^ k * (k + 1) ^ (k + 1) ≤ n ^ k * n := Nat.mul_le_mul_left _ hk
      _ = n ^ (k + 1) := by rw [pow_succ]
      _ < _ := hlt
      _ = _ := hmul
      _ ≤ _ := hle
      _ ≤ _ := Nat.mul_le_mul_right _ hge
  exact Nat.lt_of_mul_lt_mul_right hfinal

/-- **THEOREM**. The joint period outgrows every power of the number of clocks: for every `k`
and every `n ≥ max 7 ((k + 1) ^ (k + 1))`, `n ^ k < jointPeriod n`. -/
theorem pow_lt_jointPeriod_of_le {k n : ℕ} (hn : max 7 ((k + 1) ^ (k + 1)) ≤ n) :
    n ^ k < jointPeriod n := by
  obtain ⟨h7, h1⟩ := max_le_iff.mp hn
  exact lt_of_lt_of_le (pow_lt_two_pow h1) (jointPeriod_ge h7)

/-- **THEOREM**. For every `k`, eventually `n ^ k < jointPeriod n`. -/
theorem jointPeriod_not_poly (k : ℕ) : ∀ᶠ n in Filter.atTop, n ^ k < jointPeriod n :=
  Filter.eventually_atTop.2 ⟨max 7 ((k + 1) ^ (k + 1)), fun _ hn => pow_lt_jointPeriod_of_le hn⟩

/-- **THEOREM**. No two of the first `jointPeriod n` ticks show the same joint state, so one
line of time holds `jointPeriod n` distinct joint states. -/
theorem jointStates_injective (n : ℕ) :
    Function.Injective
      (fun (t : Fin (jointPeriod n)) (m : ℕ) (_ : m ∈ Icc 1 n) => ((t : ℕ) : ZMod m)) := by
  have key : ∀ t s : ℕ, s < jointPeriod n → t ≤ s →
      (∀ m ∈ Icc 1 n, ((t : ℕ) : ZMod m) = (s : ℕ)) → s - t = 0 := by
    intro t s hs hts hall
    have hd : jointPeriod n ∣ s - t :=
      lcm_dvd fun m hm => (ZMod.natCast_eq_zero_iff _ _).mp (by
        rw [Nat.cast_sub hts]
        exact sub_eq_zero.mpr (hall m hm).symm)
    exact Nat.eq_zero_of_dvd_of_lt hd (by omega)
  rintro ⟨t, ht⟩ ⟨s, hs⟩ h
  have hall : ∀ m ∈ Icc 1 n, ((t : ℕ) : ZMod m) = (s : ℕ) := fun m hm => congrFun (congrFun h m) hm
  rcases le_total t s with hts | hts
  · have hzero := key t s hs hts hall
    apply Fin.ext
    show t = s
    omega
  · have hzero := key s t ht hts fun m hm => (hall m hm).symm
    apply Fin.ext
    show t = s
    omega

end

#print axioms jointPeriod_eq_lcmUpto
#print axioms jointPeriod_pos
#print axioms jointPeriod_isLeast
#print axioms jointPeriod_dvd_jointPeriod
#print axioms jointPeriod_eq_prod_primePow
#print axioms jointPeriod_eq_prod_primePow_floor
#print axioms jointPeriod_le
#print axioms log_jointPeriod_eq_psi
#print axioms integral_eq
#print axioms mul_choose_dvd_jointPeriod
#print axioms succ_mul_choose_central
#print axioms two_mul_add_one_mul_choose_central_dvd_jointPeriod
#print axioms mul_choose_central_dvd_jointPeriod
#print axioms four_pow_le_two_mul_add_one_mul_choose
#print axioms jointPeriod_two_mul_add_one_ge
#print axioms jointPeriod_ge
#print axioms pow_lt_jointPeriod_of_le
#print axioms jointPeriod_not_poly
#print axioms jointStates_injective
#print axioms prod_add_mul_factorial
#print axioms pow_lt_two_pow

end Unification.JointPeriod
