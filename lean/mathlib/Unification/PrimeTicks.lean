import Unification.RegistrationSpine.PrimeTime
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Prime ticks

For positive `n`, each prime power `p^k` dividing `n`, with `k ≥ 1`, contributes `log p` to the
divisor sum `delivered n = log n`. At tick `n`, the phase modulo `p` is the residue of `n`
modulo `p`. For `n ≥ 2`, testing prime divisors with `p² ≤ n` suffices to decide primality.
For positive `n`, the total multiplicity of its prime factors above `√n` is at most one.

For every positive modulus `d`, exactly `⌊N/d⌋` integers in `1..N` are divisible by `d`.
Summing `delivered n` over all integers in `1..N` gives `log (N!)`. Counting the same
contributions by divisor gives `∑_{1 ≤ d ≤ N} Λ(d) ⌊N/d⌋`, where the arithmetic weight `Λ`
is supported on prime powers. For prime `p`, its multiplicity in `N!` is `∑_{k=1}^N ⌊N/p^k⌋`.

Weighting each contribution by its full-period frequency gives `∑_{1 ≤ d ≤ N} Λ(d)/d`,
which differs from `log N` by at most `log 4 + 5`. The sum over just the primes,
`∑_{p ≤ N, p prime} (log p)/p`, differs from `log N` by at most `log 4 + 13`.
The observed average over all ticks in `1..N` is `log (N!)/N` for `N > 0`.

In any window of `p > 0` consecutive ticks each residue occurs once. Under uniform sampling
the zero residue therefore has probability `1/p`. For `p ≥ 2` the binary entropy at that
parameter is at most `(log p + 1)/p` nats.

Related topics outside this formalization include the limiting distribution of the number of
distinct prime factors of a uniformly sampled integer in `1..N`, and explicit formulas for the
summatory function `ψ(x) = ∑_{n ≤ x} Λ(n)`.
-/

namespace Unification.PrimeTicks

open Finset
open scoped ArithmeticFunction

noncomputable section

/-- For positive `n`, sum the arithmetic weight `Λ` over its divisors. Each prime-power divisor
`p^k` with `k ≥ 1` contributes `log p`. At zero the divisor set is empty, so `delivered 0 = 0`. -/
def delivered (n : ℕ) : ℝ := PrimeTime.record n

theorem delivered_eq_sum (n : ℕ) :
    delivered n = ∑ d ∈ n.divisors, Λ d := PrimeTime.record_eq_sum n

/-- **THEOREM**. The record on tick `n` is `log n`. -/
theorem delivered_eq_log (n : ℕ) : delivered n = Real.log n :=
  (delivered_eq_sum n).trans ArithmeticFunction.vonMangoldt_sum

/-- For every positive integer `p`, exactly `⌊N / p⌋` integers in `1..N` are divisible by `p`. -/
theorem fire_count (p N : ℕ) (hp : 0 < p) :
    ((Icc 1 N).filter (fun n => p ∣ n)).card = N / p := by
  classical
  have himg : (Icc 1 (N / p)).image (fun k => p * k) =
      (Icc 1 N).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkN : k ≤ N / p := (mem_Icc.mp hk).2
      have hk0 : 0 < k := Nat.lt_of_succ_le hk1
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right p k⟩
      · exact Nat.succ_le_of_lt (Nat.mul_pos hp hk0)
      · exact Nat.mul_comm k p ▸ (Nat.le_div_iff_mul_le hp).mp hkN
    · intro hn
      have hnI : n ∈ Icc 1 N := (mem_filter.mp hn).1
      obtain ⟨k, rfl⟩ := (mem_filter.mp hn).2
      have hn1 : 1 ≤ p * k := (mem_Icc.mp hnI).1
      have hnN : p * k ≤ N := (mem_Icc.mp hnI).2
      have hk0 : 0 < k := pos_of_mul_pos_right (Nat.lt_of_succ_le hn1) hp.le
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨Nat.succ_le_of_lt hk0,
        (Nat.le_div_iff_mul_le hp).mpr (Nat.mul_comm p k ▸ hnN)⟩, rfl⟩
  rw [← himg, card_image_of_injective _ (mul_right_injective₀ hp.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

/-- **THEOREM**. Summing the record from `1` to `N` totals `log N!`. -/
theorem delivered_sum_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Icc 1 N, delivered n = Real.log (N.factorial : ℝ) := by
  have hI : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc]
    omega
  simp_rw [delivered_eq_log]
  rw [hI]
  exact Real.sum_log_eq_log_factorial N

/-- The total over all ticks in `1..N` is `∑_{1 ≤ d ≤ N} Λ(d) ⌊N / d⌋`. -/
theorem delivered_sum_legendre (N : ℕ) :
    ∑ n ∈ Icc 1 N, delivered n =
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  classical
  simp_rw [delivered_eq_sum]
  have hdiv : ∀ n ∈ Icc 1 N, n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
    intro n hn
    ext d
    constructor
    · intro hd
      have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      have hdpos : 1 ≤ d :=
        Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, hdle.trans (mem_Icc.mp hn).2⟩, hdvd⟩
    · intro hd
      have hdvd : d ∣ n := (mem_filter.mp hd).2
      have hn0 : n ≠ 0 := by
        have := mem_Icc.mp hn
        omega
      exact Nat.mem_divisors.mpr ⟨hdvd, hn0⟩
  have hrew : ∀ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d =
      ∑ d ∈ Icc 1 N, if d ∣ n then Λ d else 0 := by
    intro n hn
    rw [hdiv n hn, sum_filter]
  rw [sum_congr rfl hrew, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hmul : ∀ n, (if d ∣ n then Λ d else 0) =
      Λ d * (if d ∣ n then (1 : ℝ) else 0) := by
    intro n
    split_ifs <;> simp
  simp_rw [hmul, ← mul_sum]
  rw [sum_boole, fire_count d N hd0]

/-- Sums of `Λ` against a weight on `1..N` run over prime powers `p^k ≤ N`, where the weight
is `log p`. The range of exponents is the one in `Chebyshev.sum_PrimePow_eq_sum_sum`. -/
private theorem sum_vonMangoldt_mul_eq_primePow (N : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Icc 1 N, Λ d * f d =
      ∑ k ∈ Icc 1 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
        ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Real.log (p : ℝ) * f (p ^ k) := by
  classical
  have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hset : (Icc 1 N).filter IsPrimePow =
      (Ioc 0 ⌊(N : ℝ)⌋₊).filter IsPrimePow := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc, Nat.floor_natCast]
    constructor <;> intro h <;> exact ⟨by omega, h.2⟩
  have hΛ : ∑ d ∈ Icc 1 N, Λ d * f d =
      ∑ n ∈ (Icc 1 N).filter IsPrimePow, Real.log (n.minFac : ℝ) * f n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.vonMangoldt_apply, ite_mul, zero_mul]
  rw [hΛ, hset]
  rw [Chebyshev.sum_PrimePow_eq_sum_sum (fun n => Real.log (n.minFac : ℝ) * f n) hx]
  refine sum_congr rfl fun k hk => sum_congr rfl fun p hp => ?_
  have hk0 : k ≠ 0 := by
    have := mem_Icc.mp hk
    omega
  have hp' : p.Prime := (mem_filter.mp hp).2
  rw [Nat.pow_minFac hk0, hp'.minFac_eq]

/-- **THEOREM**. The total delivered over `N` ticks is the sum of `log p · ⌊N / p^k⌋` over
prime powers `p^k ≤ N`. -/
theorem total_delivered_eq_legendre (N : ℕ) :
    ∑ n ∈ Icc 1 N, delivered n =
      ∑ k ∈ Icc 1 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
        ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Real.log (p : ℝ) * ((N / p ^ k : ℕ) : ℝ) := by
  rw [delivered_sum_legendre]
  simpa using sum_vonMangoldt_mul_eq_primePow N (fun d => ((N / d : ℕ) : ℝ))

/-- For prime `p`, its multiplicity in `N!` is `∑_{k=1}^N ⌊N / p^k⌋`. -/
theorem factorial_multiplicity_legendre {p N : ℕ} (hp : p.Prime) :
    (N.factorial).factorization p = ∑ k ∈ Ico 1 (N + 1), N / p ^ k := by
  have hb : Nat.log p N < N + 1 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · rw [Nat.log_lt_iff_lt_pow hp.one_lt hN]
      calc
        N < 2 ^ N := N.lt_two_pow_self
        _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        _ ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp.two_le _
  exact Nat.factorization_factorial hp hb

/-- **THEOREM**. A composite `n ≥ 2` has a prime factor at most `√n`. -/
theorem composite_has_small_factor {n : ℕ} (hn : 2 ≤ n) (h : ¬ n.Prime) :
    ∃ p, p.Prime ∧ p * p ≤ n ∧ p ∣ n := by
  refine ⟨n.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd n⟩
  simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) h

/-- **THEOREM**. For `n ≥ 2`, `n` is prime exactly when none of the prime clocks `p`
with `p² ≤ n` is at zero. -/
theorem prime_iff_small_clocks {n : ℕ} (hn : 2 ≤ n) :
    n.Prime ↔ ∀ p, p.Prime → p * p ≤ n → ¬ p ∣ n := by
  constructor
  · intro hp p hpp hsq hdvd
    have heq : p = n := (Nat.prime_dvd_prime_iff_eq hpp hp).mp hdvd
    have hmul : n * n ≤ n := by simpa [heq] using hsq
    have : n + n ≤ n * n := by
      calc
        n + n = 2 * n := (Nat.two_mul n).symm
        _ ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  · intro h
    by_contra hnp
    obtain ⟨p, hpp, hsq, hdvd⟩ := composite_has_small_factor hn hnp
    exact h p hpp hsq hdvd

/-- For positive `n`, the total multiplicity of prime factors `p` satisfying `n < p²` is at most one. -/
theorem large_factor_multiplicity_le_one {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.primeFactors.filter (fun p => n < p * p), n.factorization p ≤ 1 := by
  classical
  let s := n.primeFactors.filter (fun p => n < p * p)
  change ∑ p ∈ s, n.factorization p ≤ 1
  by_contra h
  by_cases hex : ∃ p ∈ s, 2 ≤ n.factorization p
  · obtain ⟨p, hp, he⟩ := hex
    have hp' : p.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
    have hdvd : p ^ 2 ∣ n := (hp'.pow_dvd_iff_le_factorization hn).mpr he
    have hle : p ^ 2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have hgt : n < p * p := (mem_filter.mp hp).2
    rw [pow_two] at hle
    omega
  · by_cases htwo : ∃ p ∈ s, ∃ q ∈ s, p ≠ q
    · obtain ⟨p, hp, q, hq, hne⟩ := htwo
      have hp' : p.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      have hq' : q.Prime := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hne
      have hpd : p ∣ n := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1
      have hqd : q ∣ n := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).2.1
      have hmul : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
      have hle : p * q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmul
      have hpsq : n < p * p := (mem_filter.mp hp).2
      have hqsq : n < q * q := (mem_filter.mp hq).2
      have hgt : n < p * q := by
        rcases le_total p q with hpq | hqp
        · exact hpsq.trans_le (Nat.mul_le_mul_left p hpq)
        · exact hqsq.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left q hqp)
      omega
    · have hexp : ∀ p ∈ s, n.factorization p ≤ 1 := by
        intro p hp
        have : ¬ 2 ≤ n.factorization p := fun hle => hex ⟨p, hp, hle⟩
        omega
      have hcard : s.card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        by_contra hne
        exact htwo ⟨a, ha, b, hb, hne⟩
      have hsum : ∑ p ∈ s, n.factorization p ≤ 1 := by
        calc
          ∑ p ∈ s, n.factorization p ≤ ∑ p ∈ s, 1 := sum_le_sum fun p hp => hexp p hp
          _ = s.card := by simp only [sum_const, Nat.nsmul_eq_mul, mul_one]
          _ ≤ 1 := hcard
      omega

/-- The sum of the weights `Λ(d)` times their full-period frequencies `1/d` for `1 ≤ d ≤ N`. -/
def clockAverage (N : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 N, Λ d / d

/-- The sum of `(log p)/p` over primes `p ≤ N`. -/
def primeClockAverage (N : ℕ) : ℝ :=
  ∑ p ∈ Icc 1 N with p.Prime, Real.log p / p

private lemma geom_tail_le (p M : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Icc 2 M, ((1 : ℝ) / p) ^ k ≤
      ((1 : ℝ) / p) ^ 2 / (1 - (1 : ℝ) / p) := by
  classical
  set r : ℝ := 1 / p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [div_lt_one hp0]
    exact_mod_cast (show 1 < p by omega)
  have hrne : r ≠ 1 := ne_of_lt hr1
  rcases lt_or_ge M 2 with hM | hM
  · rw [Icc_eq_empty_of_lt hM]
    simp
    positivity
  · have hmap : Icc 2 M = (range (M - 1)).image (fun j => j + 2) := by
      ext k
      simp only [mem_image, mem_range, mem_Icc]
      constructor
      · intro ⟨hk2, hkM⟩
        refine ⟨k - 2, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    have hsum : ∑ k ∈ Icc 2 M, r ^ k = r ^ 2 * ∑ j ∈ range (M - 1), r ^ j := by
      rw [hmap, sum_image (fun a _ b _ hab => by omega)]
      simp_rw [pow_add]
      rw [← sum_mul, mul_comm]
    rw [hsum]
    have hgeom : ∑ j ∈ range (M - 1), r ^ j = (r ^ (M - 1) - 1) / (r - 1) :=
      geom_sum_eq hrne _
    have hpos : 0 < 1 - r := by linarith
    have hle : ∑ j ∈ range (M - 1), r ^ j ≤ 1 / (1 - r) := by
      rw [hgeom]
      have hrewrite : (r ^ (M - 1) - 1) / (r - 1) = (1 - r ^ (M - 1)) / (1 - r) := by
        rw [div_eq_div_iff (sub_ne_zero.mpr hrne) (sub_ne_zero.mpr hrne.symm)]
        ring
      rw [hrewrite, div_le_div_iff_of_pos_right hpos]
      have : 0 ≤ r ^ (M - 1) := pow_nonneg hr0 _
      linarith
    calc
      r ^ 2 * ∑ j ∈ range (M - 1), r ^ j ≤ r ^ 2 * (1 / (1 - r)) := by gcongr
      _ = r ^ 2 / (1 - r) := by ring

private lemma inv_sq_geom (p : ℕ) (hp : 2 ≤ p) :
    ((1 : ℝ) / p) ^ 2 / (1 - (1 : ℝ) / p) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  field_simp [hp0.ne', sub_ne_zero.mpr hp1.ne']

private lemma log_over_prime_geom_le (p : ℕ) (hp : 2 ≤ p) :
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have hbound := Real.log_le_rpow_div (p.cast_nonneg) (by norm_num : (0 : ℝ) < 1 / 2)
    calc
      Real.log (p : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) := hbound
      _ = 2 * (p : ℝ) ^ ((1 : ℝ) / 2) := by field_simp
      _ = 2 * Real.sqrt (p : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hpos_den : 0 < (p : ℝ) * (p - 1) := by
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  have hfrac : 1 / ((p : ℝ) * (p - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hpos_den (by positivity)]
    nlinarith [hp2]
  have hmul : Real.log (p : ℝ) / ((p : ℝ) * (p - 1)) ≤
      (2 * Real.sqrt (p : ℝ)) * (2 / (p : ℝ) ^ 2) := by
    calc
      Real.log (p : ℝ) / ((p : ℝ) * (p - 1)) =
          Real.log (p : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by ring
      _ ≤ (2 * Real.sqrt (p : ℝ)) * (1 / ((p : ℝ) * (p - 1))) := by
        gcongr
      _ ≤ (2 * Real.sqrt (p : ℝ)) * (2 / (p : ℝ) ^ 2) := by
        gcongr
  have hend : (2 * Real.sqrt (p : ℝ)) * (2 / (p : ℝ) ^ 2) = 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hnat : (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (p : ℝ) 2).symm
    have hpow : (p : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ (2 : ℝ) =
        (p : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_sub hp0]
      norm_num
    calc
      (2 * (p : ℝ) ^ ((1 : ℝ) / 2)) * (2 / (p : ℝ) ^ 2) =
          4 * ((p : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ 2) := by ring
      _ = 4 * ((p : ℝ) ^ ((1 : ℝ) / 2) / (p : ℝ) ^ (2 : ℝ)) := by rw [hnat]
      _ = 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by rw [hpow]
  linarith

private lemma sum_rpow_neg_three_halves_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Icc 2 N, (n : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 := by
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Set.Icc (1 : ℝ) N) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-3 / 2 : ℝ) ≤ 0)).mono
      fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1
  have hint : ∫ x in (1 : ℝ)..N, x ^ (-3 / 2 : ℝ) =
      ((N : ℝ) ^ ((-3 / 2 : ℝ) + 1) - (1 : ℝ) ^ ((-3 / 2 : ℝ) + 1)) /
        ((-3 / 2 : ℝ) + 1) := by
    refine integral_rpow ?_
    right
    refine ⟨by norm_num, ?_⟩
    rw [Set.uIcc_of_le (by exact_mod_cast (show (1 : ℕ) ≤ N by omega))]
    intro hz
    have := (Set.mem_Icc.mp hz).1
    linarith
  have hsimp : ((N : ℝ) ^ ((-3 / 2 : ℝ) + 1) - (1 : ℝ) ^ ((-3 / 2 : ℝ) + 1)) /
      ((-3 / 2 : ℝ) + 1) = 2 - 2 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
    have hone : (1 : ℝ) ^ ((-3 / 2 : ℝ) + 1) = 1 := by
      rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
      exact Real.one_rpow _
    have hpow : (N : ℝ) ^ ((-3 / 2 : ℝ) + 1) = (N : ℝ) ^ (-1 / 2 : ℝ) := by
      congr 1
      norm_num
    rw [hone, hpow, show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
    ring
  have hsum := hanti.sum_le_integral_Ico (show 1 ≤ N by omega)
  have hident : ∑ i ∈ Ico 1 N, ((i + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) =
      ∑ n ∈ Icc 2 N, (n : ℝ) ^ (-3 / 2 : ℝ) := by
    have hmap : Icc 2 N = (Ico 1 N).image (fun i => i + 1) := by
      ext n
      simp only [mem_image, mem_Ico, mem_Icc]
      constructor
      · intro ⟨hn2, hnN⟩
        refine ⟨n - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [hmap, sum_image (fun a _ b _ hab => by omega)]
  rw [hident] at hsum
  calc
    ∑ n ∈ Icc 2 N, (n : ℝ) ^ (-3 / 2 : ℝ) ≤ ∫ x in (1 : ℝ)..N, x ^ (-3 / 2 : ℝ) := hsum
    _ = 2 - 2 * (N : ℝ) ^ (-1 / 2 : ℝ) := hint.trans hsimp
    _ ≤ 2 := by
      have : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      linarith

/-- The sum `∑_{1 ≤ d ≤ N} Λ(d)/d` differs from `log N` by at most `log 4 + 5`. -/
theorem clockAverage_sub_log (N : ℕ) :
    |clockAverage N - Real.log N| ≤ Real.log 4 + 5 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [clockAverage, Real.log_zero, abs_zero]
    positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLlow : (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
    simpa [Real.sum_log_eq_log_factorial] using Real.le_sum_log_nat (N := N)
  have hLhigh : Real.log (N.factorial : ℝ) ≤
      (N : ℝ) * Real.log N - N + Real.log N + 1 := by
    have hsum := Real.sum_log_le (x := (N : ℝ)) (by exact_mod_cast hN)
    simpa [Nat.floor_natCast, Real.sum_log_eq_log_factorial] using hsum
  have hweighted : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) = Real.log (N.factorial : ℝ) := by
    rw [← delivered_sum_legendre, delivered_sum_eq_log_factorial]
  have hreal : ∑ d ∈ Icc 1 N, Λ d * ((N : ℝ) / d) = N * clockAverage N := by
    unfold clockAverage
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by
      have : 1 ≤ d := (mem_Icc.mp hd).1
      exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ Chebyshev.psi (N : ℝ) := by
    have hsub : Icc 1 N ⊆ Ioc 0 ⌊(N : ℝ)⌋₊ := by
      intro d hd
      simp only [mem_Icc, mem_Ioc, Nat.floor_natCast] at hd ⊢
      omega
    exact sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_le : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self (N.cast_nonneg)
  have hgap : 0 ≤ N * clockAverage N - Real.log (N.factorial : ℝ) ∧
      N * clockAverage N - Real.log (N.factorial : ℝ) ≤ (Real.log 4 + 4) * N := by
    rw [← hreal, ← hweighted, ← sum_sub_distrib]
    refine ⟨sum_nonneg ?_, ?_⟩
    · intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hfloor : ⌊(N : ℝ) / d⌋₊ = N / d := Nat.floor_div_eq_div N d
      have hfrac : 0 ≤ (N : ℝ) / d - ((N / d : ℕ) : ℝ) := by
        rw [← hfloor]
        exact sub_nonneg.mpr (Nat.floor_le (by positivity))
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      rw [← mul_sub]
      exact mul_nonneg hΛ hfrac
    · refine (sum_le_sum fun d hd => ?_).trans (hpsi.trans hpsi_le)
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hfloor : ⌊(N : ℝ) / d⌋₊ = N / d := Nat.floor_div_eq_div N d
      have hfrac : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
        rw [← hfloor]
        have := Nat.lt_floor_add_one ((N : ℝ) / d)
        linarith
      have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      calc
        Λ d * ((N : ℝ) / d) - Λ d * ((N / d : ℕ) : ℝ) =
            Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by ring
        _ ≤ Λ d * 1 := mul_le_mul_of_nonneg_left hfrac hΛ
        _ = Λ d := mul_one _
  have hLdivLow : Real.log N - 1 ≤ Real.log (N.factorial : ℝ) / N := by
    rw [le_div_iff₀ hNpos]
    linarith [hLlow]
  have hLdivHigh : Real.log (N.factorial : ℝ) / N ≤
      Real.log N - 1 + Real.log N / N + 1 / N := by
    rw [div_le_iff₀ hNpos]
    have hEq : (Real.log N - 1 + Real.log N / N + 1 / N) * N =
        (N : ℝ) * Real.log N - N + Real.log N + 1 := by
      field_simp
    linarith [hLhigh, hEq]
  have hAvgLow : Real.log (N.factorial : ℝ) / N ≤ clockAverage N := by
    rw [div_le_iff₀ hNpos]
    linarith [hgap.1]
  have hAvgHigh : clockAverage N ≤ Real.log (N.factorial : ℝ) / N + Real.log 4 + 4 := by
    have hmul : N * clockAverage N ≤
        Real.log (N.factorial : ℝ) + (Real.log 4 + 4) * N := by
      linarith [hgap.2]
    rw [mul_comm] at hmul
    rw [← le_div_iff₀ hNpos] at hmul
    convert hmul using 1
    field_simp
    ring
  have hlogfrac : Real.log N / N ≤ 1 := by
    rw [div_le_one hNpos]
    linarith [Real.log_le_sub_one_of_pos hNpos]
  have hone : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (show 1 ≤ N by omega)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · linarith [hLdivLow, hAvgLow, hlog4]
  · linarith [hLdivHigh, hAvgHigh, hlogfrac, hone]

private lemma higher_power_bounds (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ clockAverage N - primeClockAverage N ∧
      clockAverage N - primeClockAverage N ≤ 8 := by
  classical
  let M := ⌊Real.log (N : ℝ) / Real.log 2⌋₊
  have hM : 1 ≤ M := by
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hratio : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ h2]
      simpa using hlog
    rw [Nat.le_floor_iff (by positivity)]
    exact hratio
  have hdouble : clockAverage N =
      ∑ k ∈ Icc 1 M,
        ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) := by
    have h := sum_vonMangoldt_mul_eq_primePow N (fun d => (1 : ℝ) / (d : ℝ))
    have hleft : ∑ d ∈ Icc 1 N, Λ d * ((1 : ℝ) / d) = clockAverage N := by
      unfold clockAverage
      refine sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by
        have : 1 ≤ d := (mem_Icc.mp hd).1
        exact_mod_cast (show d ≠ 0 by omega)
      field_simp
    rw [hleft] at h
    simpa [M] using h
  have hsplit : Icc 1 M = insert 1 (Icc 2 M) := by
    ext k
    simp only [mem_insert, mem_Icc]
    omega
  have hone : ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / (1 : ℕ))⌋₊ with p.Prime,
      Real.log (p : ℝ) * ((1 : ℝ) / (p ^ (1 : ℕ) : ℝ)) = primeClockAverage N := by
    unfold primeClockAverage
    simp only [Nat.cast_one, div_one, Real.rpow_one, Nat.floor_natCast, pow_one]
    refine sum_congr ?_ fun p _ => ?_
    · ext p
      simp only [mem_filter, mem_Ioc, mem_Icc]
      constructor <;> intro h <;> exact ⟨by omega, h.2⟩
    · ring
  have hdiff : clockAverage N - primeClockAverage N =
      ∑ k ∈ Icc 2 M,
        ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) := by
    rw [hdouble, hsplit, sum_insert (by simp only [mem_Icc]; omega), hone]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdiff]
    refine sum_nonneg fun k _ => sum_nonneg fun p hp => ?_
    have hp' : p.Prime := (mem_filter.mp hp).2
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)) (by positivity)
  · rw [hdiff]
    let primesN := (Icc 1 N).filter Nat.Prime
    have hterm_nonneg : ∀ p ∈ primesN, ∀ k, 0 ≤ Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) := by
      intro p hp k
      have hp' : p.Prime := (mem_filter.mp hp).2
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)) (by positivity)
    calc
      ∑ k ∈ Icc 2 M, ∑ p ∈ Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) ≤
          ∑ k ∈ Icc 2 M, ∑ p ∈ primesN, Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) := by
        refine sum_le_sum fun k hk => sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          have hp' : p.Prime := (mem_filter.mp hp).2
          have hfloor : p ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ := (mem_Ioc.mp (mem_filter.mp hp).1).2
          have hpow : (⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / k) :=
            Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hk0 : 0 < k := by
            have := mem_Icc.mp hk
            omega
          have hbase : (N : ℝ) ^ ((1 : ℝ) / k) ≤ N := by
            have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
            have hexp : (1 : ℝ) / k ≤ 1 := by
              rw [div_le_one (by exact_mod_cast hk0)]
              exact_mod_cast (show 1 ≤ k by omega)
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hexp
          have hle : p ≤ N := by
            have : (p : ℝ) ≤ N := (Nat.cast_le.mpr hfloor).trans (hpow.trans hbase)
            exact_mod_cast this
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hp'.pos, hle⟩, hp'⟩
        · intro p hp _
          exact hterm_nonneg p hp k
      _ = ∑ p ∈ primesN, ∑ k ∈ Icc 2 M,
          Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) := by rw [sum_comm]
      _ ≤ ∑ p ∈ primesN, 4 * (p : ℝ) ^ (-3 / 2 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hp' : p.Prime := (mem_filter.mp hp).2
        have hp2 : 2 ≤ p := hp'.two_le
        have hsumk : ∑ k ∈ Icc 2 M, Real.log (p : ℝ) * ((1 : ℝ) / (p ^ k : ℝ)) =
            Real.log (p : ℝ) * ∑ k ∈ Icc 2 M, ((1 : ℝ) / p) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          rw [div_pow, one_pow]
        rw [hsumk]
        have hgeom := geom_tail_le p M hp2
        have hmul : Real.log (p : ℝ) * ∑ k ∈ Icc 2 M, ((1 : ℝ) / p) ^ k ≤
            Real.log (p : ℝ) * (((1 : ℝ) / p) ^ 2 / (1 - (1 : ℝ) / p)) := by
          gcongr
        rw [inv_sq_geom p hp2] at hmul
        have hclosed : Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
        rw [hclosed] at hmul
        exact hmul.trans (log_over_prime_geom_le p hp2)
      _ ≤ ∑ n ∈ Icc 2 N, 4 * (n : ℝ) ^ (-3 / 2 : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          have hp' : p.Prime := (mem_filter.mp hp).2
          exact mem_Icc.mpr ⟨hp'.two_le, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
        · intro n _ _
          positivity
      _ = 4 * ∑ n ∈ Icc 2 N, (n : ℝ) ^ (-3 / 2 : ℝ) := by rw [mul_sum]
      _ ≤ 4 * 2 := by gcongr; exact sum_rpow_neg_three_halves_le N hN
      _ = 8 := by ring

/-- The sum of `(log p)/p` over primes `p ≤ N` differs from `log N` by at most `log 4 + 13`. -/
theorem primeClockAverage_sub_log (N : ℕ) :
    |primeClockAverage N - Real.log N| ≤ Real.log 4 + 13 := by
  rcases lt_or_ge N 2 with hN | hN
  · interval_cases N
    · simp [primeClockAverage, Real.log_zero, abs_zero]
      positivity
    · simp [primeClockAverage, Real.log_one]
      positivity
  · obtain ⟨hnonneg, htail⟩ := higher_power_bounds N hN
    have hclock := clockAverage_sub_log N
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [show primeClockAverage N - Real.log N =
      (clockAverage N - Real.log N) - (clockAverage N - primeClockAverage N) by ring]
    have habs := abs_sub_le (clockAverage N - Real.log N) 0
      (clockAverage N - primeClockAverage N)
    simp only [sub_zero, zero_sub, abs_neg] at habs
    rw [abs_of_nonneg hnonneg] at habs
    linarith

/-- **DEFINITION**. Phase of clock `p` at tick `t`. -/
def clockPhase (p t : ℕ) : ZMod p := t

/-- For every positive modulus `p`, any `p` consecutive ticks visit each residue exactly once. -/
theorem visits_each_position (p t0 : ℕ) (hp : 0 < p) :
    Function.Bijective (fun k : Fin p => clockPhase p (t0 + k.val)) := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨fun a b h => ?_, fun r => ?_⟩
  · apply Fin.ext
    have hsub : (a.val : ZMod p) = (b.val : ZMod p) := by
      have h' := congrArg (fun x : ZMod p => x - (t0 : ZMod p)) h
      simpa [clockPhase, Nat.cast_add, add_sub_cancel_left] using h'
    rw [← ZMod.val_natCast_of_lt a.isLt, ← ZMod.val_natCast_of_lt b.isLt, hsub]
  · refine ⟨⟨(r - (t0 : ZMod p)).val, ZMod.val_lt _⟩, ?_⟩
    simp only [clockPhase]
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    abel

/-- A window of `p > 0` consecutive ticks has exactly one offset whose tick has residue zero modulo `p`. -/
theorem existsUnique_zero_phase (p t0 : ℕ) (hp : 0 < p) :
    ∃! k : Fin p, clockPhase p (t0 + k.val) = 0 :=
  (visits_each_position p t0 hp).existsUnique 0

/-- For every natural number `p ≥ 2`, `Real.binEntropy (1 / p) ≤ (Real.log p + 1) / p`,
with entropy measured in nats. -/
theorem binEntropy_one_div_le {p : ℕ} (hp : 2 ≤ p) :
    Real.binEntropy ((1 : ℝ) / p) ≤ (Real.log p + 1) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hsub0 : (0 : ℝ) < p - 1 := by linarith
  have hsub : (p : ℝ) - 1 ≠ 0 := hsub0.ne'
  set q : ℝ := (1 : ℝ) / p
  have hq : q⁻¹ = (p : ℝ) := by simp [q]
  have hone : (1 : ℝ) - q = ((p : ℝ) - 1) / p := by
    simp only [q]
    rw [eq_div_iff hp0.ne', sub_mul, one_mul, div_mul_cancel₀ (1 : ℝ) hp0.ne']
  have hinv : ((1 : ℝ) - q)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hone, inv_div]
  rw [Real.binEntropy, hq, hinv]
  have hlog : Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1 / ((p : ℝ) - 1) := by
    have hpos : 0 < (p : ℝ) / (p - 1) := div_pos hp0 hsub0
    rw [Real.log_le_iff_le_exp hpos]
    have hrewrite : (p : ℝ) / (p - 1) = 1 + 1 / (p - 1) := by
      calc
        (p : ℝ) / (p - 1) = ((p - 1) + 1) / (p - 1) := by ring
        _ = (p - 1) / (p - 1) + 1 / (p - 1) := by rw [add_div]
        _ = 1 + 1 / (p - 1) := by rw [div_self hsub]
    rw [hrewrite]
    simpa [add_comm] using Real.add_one_le_exp (1 / ((p : ℝ) - 1))
  have hcoef : (0 : ℝ) ≤ ((p : ℝ) - 1) / p := div_nonneg hsub0.le hp0.le
  have hmul : ((p : ℝ) - 1) / p * Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ((p : ℝ) - 1) / p * (1 / ((p : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hlog hcoef
  have hsimp : ((p : ℝ) - 1) / p * (1 / ((p : ℝ) - 1)) = 1 / p := by
    rw [div_mul_div_comm, mul_one, div_eq_iff (mul_ne_zero hp0.ne' hsub), ← mul_assoc,
      div_mul_cancel₀ (1 : ℝ) hp0.ne', one_mul]
  calc
    q * Real.log (p : ℝ) + (1 - q) * Real.log ((p : ℝ) / ((p : ℝ) - 1)) =
        (1 / p) * Real.log (p : ℝ) +
          ((p : ℝ) - 1) / p * Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [hone]
    _ ≤ (1 / p) * Real.log (p : ℝ) + 1 / p := by linarith [hmul, hsimp]
    _ = (Real.log (p : ℝ) + 1) / p := by ring

@[deprecated binEntropy_one_div_le (since := "2026-12-11")]
alias fire_bit_entropy := binEntropy_one_div_le

end

#print axioms delivered_eq_sum
#print axioms delivered_eq_log
#print axioms fire_count
#print axioms delivered_sum_eq_log_factorial
#print axioms delivered_sum_legendre
#print axioms total_delivered_eq_legendre
#print axioms factorial_multiplicity_legendre
#print axioms composite_has_small_factor
#print axioms prime_iff_small_clocks
#print axioms large_factor_multiplicity_le_one
#print axioms clockAverage_sub_log
#print axioms primeClockAverage_sub_log
#print axioms visits_each_position
#print axioms existsUnique_zero_phase
#print axioms binEntropy_one_div_le

end Unification.PrimeTicks
