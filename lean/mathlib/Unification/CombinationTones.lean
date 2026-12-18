import Mathlib.Algebra.Module.NatInt
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Unification.PrimePhaseCycles
import Unification.Primes

/-!
# Combination tones of the prime clocks

With nonnegative integer occupations, order-`k` tones are the logarithms of
positive integers with exactly `k` prime factors, counted with multiplicity.

**THESIS.** Each prime anchors one temporal dimension: a fundamental clock of frequency
`log p`. Complexity lives in the higher-order effects towering above the anchors: the
combination tones `Σ m_p log p` produced when the clocks interact.

For finitely supported occupations `m_p ∈ ℕ`, the tone `Σ m_p log p` equals `log n`
for the positive integer `n = ∏ p^m_p`. Its order `Σ m_p` counts the prime factors
of `n` with multiplicity, so order `k` corresponds exactly to `Ω(n) = k`
(`PROVED`: `sum_mul_log_eq_log_prod`, `ofPrimeFinsupp_bijective`,
`combinationTone_order_iff`, via `Nat.factorization` and
`ArithmeticFunction.cardFactors`). All orders together index the positive integers,
and the full spectrum `Σ n^(−s)` is `ζ` for `Re s > 1`
(`PROVED`: `fullSpectrum_eq_zeta`; the same sum written on combination tones is
`combinationSpectrum_eq_realZeta` for real `β > 1`).

Counting each positive integer up to `N` once, the proportion of primes tends to zero
(`PROVED`: `primeCounting_div_tendsto_zero`, from `Chebyshev.eventually_primeCounting_le`).
Only the primes and `1` have order below two, so the proportion with `Ω(n) ≥ 2`
tends to one (`PROVED`: `higherOrder_density_tendsto_one`).
The typical order at scale `x` is `log log x` (**BRIDGE**, Erdős–Kac; not proved here).

**THESIS.** Collisions happen only in the record, the integer side, where codes form.
The whole, the `log p` side, never collides. The checked facts are
`integer_frequency_collision` and `integerCombinationTone_injective`. The sentence that
the integer collision is where codes form is not a theorem about a physical system.

**Reading (integers as a tower of lifts).** One axis per prime, every positive integer on
a finite stage: `Primes.primeFactorizationMulEquiv` realises `(ℕ+, ×)` as the finitely
supported exponent vectors `Nat.Primes →₀ ℕ`. `Primes.no_finite_prime_coordinates` says
no finite set of those axes records every integer. Erdős–Kac, the bridge below, is
concentration of measure in the order `Σ m_p` of a combination tone.

On `Re s > 1`, the negative logarithmic derivative `−ζ′/ζ` is the L-series of `Λ`
(`PROVED`: `LSeries_vonMangoldt_eq_neg_logDeriv`). Its nonzero coefficients occur
exactly at prime powers `p^j` (`PROVED`: `vonMangoldt_ne_zero_iff_primePow`).
Tones with two distinct prime anchors have zero coefficient
(`PROVED`: `vonMangoldt_eq_zero_of_mixed`). This does not locate the zeros of `ζ`.

## Bridges (named, not proved)

**BRIDGE (Erdős–Kac).** For `n` sampled uniformly from the positive integers up to `x`,
the mean and variance of `Ω(n)` are both asymptotic to `log log x` as `x → ∞`.
The quantity `(Ω(n) − log log x) / √(log log x)` converges in distribution to the
standard normal law.

**BRIDGE (Landau).** For each fixed integer `k ≥ 1`, the count of positive integers
`n ≤ x` with `Ω(n) = k` is asymptotic to
`(x / log x) · (log log x)^(k−1) / (k−1)!` as `x → ∞`.

## Labels

`PROVED` means the declaration is that claim. `BRIDGE` means a named published statement
left unproved. `THESIS` means a reading that is not a type-theoretic theorem.
-/

namespace Unification.CombinationTones

open Finset
open scoped BigOperators Topology

/-! ### Combination tones are logarithms of positive integers -/

/-- A finitely supported occupation `m` has combination tone `Σ m_p log p`, equal to the
logarithm of the integer it reconstructs. -/
theorem sum_mul_log_eq_log_prod (m : Primes.PrimeSpace) :
    (m.sum fun p e => (e : ℝ) * Real.log (p.val : ℝ)) =
      Real.log ((Primes.ofPrimeFinsupp m : ℕ) : ℝ) := by
  have h := Primes.gasEnergy_factorization (Primes.ofPrimeFinsupp m)
  rw [Primes.primeFactorization_ofPrimeFinsupp] at h
  simpa [Primes.gasEnergy, Primes.modeEnergy] using h

/-- The exponent of `p` in `∏ q ^ (m q)` is the coordinate `m p`, by `Nat.factorization`. -/
theorem exponent_eq_factorization (m : Primes.PrimeSpace) (p : Nat.Primes) :
    m p = (Primes.ofPrimeFinsupp m : ℕ).factorization p.val := by
  rw [← Primes.primeFactorization_apply, Primes.primeFactorization_ofPrimeFinsupp]

/-- Unique factorization: `m ↦ ∏ p ^ (m p)` is a bijection onto the positive naturals.
The inverse reads `Nat.factorization` on each prime. -/
theorem ofPrimeFinsupp_bijective : Function.Bijective Primes.ofPrimeFinsupp :=
  Function.bijective_iff_has_inverse.mpr
    ⟨Primes.primeFactorization, Primes.primeFactorization_ofPrimeFinsupp,
      Primes.ofPrimeFinsupp_primeFactorization⟩

/-- The order `Σ m_p` is `Ω` of the reconstructed integer, counted with multiplicity. -/
theorem combinationOrder_eq_cardFactors (m : Primes.PrimeSpace) :
    (m.sum fun _ e => e) =
      ArithmeticFunction.cardFactors (Primes.ofPrimeFinsupp m : ℕ) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [Primes.ofPrimeFinsupp_zero, ArithmeticFunction.cardFactors_one]
  | add f g hf hg =>
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hf, hg,
      Primes.ofPrimeFinsupp_add, PNat.mul_coe,
      ArithmeticFunction.cardFactors_mul (Primes.ofPrimeFinsupp f).ne_zero
        (Primes.ofPrimeFinsupp g).ne_zero]
  | single p e =>
    rw [Finsupp.sum_single_index rfl, Primes.ofPrimeFinsupp_single,
      ArithmeticFunction.cardFactors_apply_prime_pow p.prop]

/-- Order-`k` combination tones are exactly `{log n : Ω(n) = k}` for positive `n`. -/
theorem combinationTone_order_iff (k : ℕ) (x : ℝ) :
    (∃ m : Primes.PrimeSpace, (m.sum fun _ e => e) = k ∧ Primes.gasEnergy m = x) ↔
      ∃ n : ℕ, 0 < n ∧ ArithmeticFunction.cardFactors n = k ∧ Real.log (n : ℝ) = x := by
  constructor
  · rintro ⟨m, hk, hx⟩
    refine ⟨Primes.ofPrimeFinsupp m, (Primes.ofPrimeFinsupp m).pos, ?_, ?_⟩
    · rwa [← combinationOrder_eq_cardFactors]
    · rw [← sum_mul_log_eq_log_prod]
      simpa [Primes.gasEnergy, Primes.modeEnergy] using hx
  · rintro ⟨n, hn, hk, hx⟩
    refine ⟨Primes.primeFactorization ⟨n, hn⟩, ?_, ?_⟩
    · have hord := combinationOrder_eq_cardFactors (Primes.primeFactorization ⟨n, hn⟩)
      have hfac :
          Primes.ofPrimeFinsupp (Primes.primeFactorization ⟨n, hn⟩) = ⟨n, hn⟩ :=
        Primes.ofPrimeFinsupp_primeFactorization _
      rw [hfac] at hord
      simpa [hk] using hord
    · have hlog := sum_mul_log_eq_log_prod (Primes.primeFactorization ⟨n, hn⟩)
      have hfac :
          Primes.ofPrimeFinsupp (Primes.primeFactorization ⟨n, hn⟩) = ⟨n, hn⟩ :=
        Primes.ofPrimeFinsupp_primeFactorization _
      rw [hfac] at hlog
      simpa [Primes.gasEnergy, Primes.modeEnergy, hx] using hlog

/-- For real `β > 1`, the Boltzmann sum of every combination tone is `ζ(β)`. -/
theorem combinationSpectrum_eq_realZeta {β : ℝ} (hβ : 1 < β) :
    (∑' n : ℕ+, Real.exp (-β * Primes.gasEnergy (Primes.primeFactorization n))) =
      Primes.realZeta β := by
  simpa [Primes.gasPartition, Primes.boltzmannWeight] using Primes.gasPartition_eq_realZeta hβ

/-- For `Re s > 1`, the series `Σ n^(−s)` over all positive integers is `ζ(s)`. -/
theorem fullSpectrum_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s :=
  LSeries_one_eq_riemannZeta hs

/-! ### No collisions on the log side -/

/-- Integer combination `Σ m_p log p` of the prime clocks. -/
noncomputable def integerCombinationTone (m : Nat.Primes →₀ ℤ) : ℝ :=
  m.sum fun p z => (z : ℝ) * Real.log (p.val : ℝ)

theorem integerCombinationTone_eq_linearCombination (m : Nat.Primes →₀ ℤ) :
    integerCombinationTone m = Finsupp.linearCombination ℤ Primes.modeEnergy m := by
  rw [Finsupp.linearCombination_apply, integerCombinationTone]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Primes.modeEnergy, ← Int.cast_smul_eq_zsmul ℝ (m p) (Real.log (p.val : ℝ)), smul_eq_mul]

/-- Distinct integer exponent vectors give distinct combination tones.
This is rational independence of `log p`, from
`PrimePhaseCycles.modeEnergy_linearIndependent`. -/
theorem integerCombinationTone_injective : Function.Injective integerCombinationTone := by
  have hli : LinearIndependent ℤ Primes.modeEnergy :=
    LinearIndependent.restrict_scalars' (R := ℤ)
      PrimePhaseCycles.modeEnergy_linearIndependent
  rw [linearIndependent_iff_injective_finsuppLinearCombination] at hli
  intro a b hab
  apply hli
  rw [← integerCombinationTone_eq_linearCombination,
    ← integerCombinationTone_eq_linearCombination]
  exact hab

theorem gasEnergy_eq_integerCombination (m : Primes.PrimeSpace) :
    Primes.gasEnergy m =
      integerCombinationTone (m.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
  classical
  rw [Primes.gasEnergy, integerCombinationTone, Finsupp.sum, Finsupp.sum,
    Finsupp.support_mapRange_of_injective Nat.cast_zero m Nat.cast_injective]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Finsupp.mapRange_apply, Primes.modeEnergy, Int.cast_natCast]

/-- Nonnegative occupations are already separated: `gasEnergy` is injective. -/
theorem combinationTone_injective : Function.Injective Primes.gasEnergy := by
  intro a b h
  apply Finsupp.mapRange_injective (Nat.cast : ℕ → ℤ) Nat.cast_zero Nat.cast_injective
  apply integerCombinationTone_injective
  simpa [gasEnergy_eq_integerCombination] using h

/-- The prime clock at `2`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The prime clock at `3`. -/
def primeThree : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- Sum of integer frequencies `Σ e_p · p`. -/
def integerFrequency (m : Nat.Primes →₀ ℕ) : ℕ :=
  m.sum fun p e => e * p.val

theorem integerFrequency_single (p : Nat.Primes) (e : ℕ) :
    integerFrequency (Finsupp.single p e) = e * p.val := by
  rw [integerFrequency, Finsupp.sum_single_index (by simp)]

/-- Integer frequencies collide. Three copies of `2` and two copies of `3` are different
occupations with the same total: `2 + 2 + 2 = 3 + 3`. -/
theorem integer_frequency_collision :
    Finsupp.single primeTwo 3 ≠ Finsupp.single primeThree 2 ∧
      integerFrequency (Finsupp.single primeTwo 3) = 2 + 2 + 2 ∧
      integerFrequency (Finsupp.single primeThree 2) = 3 + 3 ∧
      integerFrequency (Finsupp.single primeTwo 3) =
        integerFrequency (Finsupp.single primeThree 2) := by
  have hne : primeTwo ≠ primeThree := by
    intro h
    have := congrArg Subtype.val h
    simp [primeTwo, primeThree] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f : Nat.Primes →₀ ℕ => f primeTwo) h
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
    omega
  · rw [integerFrequency_single]
    simp [primeTwo]
  · rw [integerFrequency_single]
    simp [primeThree]
  · rw [integerFrequency_single, integerFrequency_single]
    simp [primeTwo, primeThree]

/-- The same two occupations stay apart once the frequencies are `log p`. -/
theorem log_frequency_separates_collision :
    Primes.gasEnergy (Finsupp.single primeTwo 3) ≠
      Primes.gasEnergy (Finsupp.single primeThree 2) := by
  intro h
  have hEq := combinationTone_injective h
  have hne : primeTwo ≠ primeThree := by
    intro h'
    have := congrArg Subtype.val h'
    simp [primeTwo, primeThree] at this
  have := congrArg (fun f : Primes.PrimeSpace => f primeTwo) hEq
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at this
  omega

/-! ### Higher orders dominate -/

private theorem primeCounting_le_pred (N : ℕ) : Nat.primeCounting N ≤ N - 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hcard : #(Icc 2 N) = N - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [← hcard]
  refine card_le_card ?_
  intro p hp
  have hp' := Nat.mem_primesLE.mp hp
  exact mem_Icc.mpr ⟨hp'.2.two_le, hp'.1⟩

/-- `π(n) / n → 0`. Cited bound: `Chebyshev.eventually_primeCounting_le`,
Chebyshev's estimate `π(x) = O(x / log x)`. -/
theorem primeCounting_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (g := fun n : ℕ => (Real.log 4 + 1) / Real.log (n : ℝ))
    (Filter.Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ?_
  · rw [Filter.eventually_atTop]
    have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
    rw [Filter.eventually_atTop] at hcheb
    obtain ⟨C, hC⟩ := hcheb
    refine ⟨max (Nat.ceil C) 3, fun n hn => ?_⟩
    have hnC : C ≤ (n : ℝ) := by
      have hceil : (Nat.ceil C : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
      exact (Nat.le_ceil C).trans hceil
    have hbound := hC (n : ℝ) hnC
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 3) (le_trans (le_max_right _ _) hn)
    rw [Nat.floor_natCast] at hbound
    have hdiv :
        (Nat.primeCounting n : ℝ) / n ≤
          ((Real.log 4 + 1) * n / Real.log (n : ℝ)) / n :=
      div_le_div_of_nonneg_right hbound hn0.le
    calc
      (Nat.primeCounting n : ℝ) / n ≤
          ((Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ)) / n := hdiv
      _ = (Real.log 4 + 1) / Real.log (n : ℝ) := by field_simp
  · exact (tendsto_const_nhds (x := Real.log 4 + 1)).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Among `1, …, N`, the integers with `Ω ≥ 2` are everything except `1` and the primes. -/
theorem card_higherOrder {N : ℕ} (hN : 0 < N) :
    #{n ∈ Icc 1 N | 2 ≤ ArithmeticFunction.cardFactors n} =
      N - 1 - Nat.primeCounting N := by
  classical
  let S := Icc 1 N
  let A := S.filter fun n => ArithmeticFunction.cardFactors n = 0
  let B := S.filter fun n => ArithmeticFunction.cardFactors n = 1
  let C := S.filter fun n => 2 ≤ ArithmeticFunction.cardFactors n
  have hsplit : S = A ∪ B ∪ C := by
    ext n
    simp only [mem_union, mem_filter, A, B, C, S]
    constructor
    · intro hn
      rcases lt_or_ge (ArithmeticFunction.cardFactors n) 1 with hlt | hge
      · left; left
        exact ⟨hn, Nat.lt_one_iff.mp hlt⟩
      · rcases eq_or_lt_of_le hge with h1 | h2
        · left; right
          exact ⟨hn, h1.symm⟩
        · right
          exact ⟨hn, Nat.succ_le_of_lt h2⟩
    · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
  have hA : #A = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext n
    simp only [mem_filter, mem_singleton, A, S, mem_Icc,
      ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]
    constructor
    · rintro ⟨⟨h1n, _⟩, h0⟩
      rcases h0 with rfl | rfl
      · omega
      · rfl
    · rintro rfl
      exact ⟨⟨by omega, hN⟩, Or.inr rfl⟩
  have hB : #B = Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    congr 1
    ext n
    simp only [mem_filter, mem_Icc, B, S, Nat.mem_primesLE,
      ArithmeticFunction.cardFactors_eq_one_iff_prime]
    constructor
    · rintro ⟨⟨_, hn⟩, hp⟩
      exact ⟨hn, hp⟩
    · rintro ⟨hn, hp⟩
      exact ⟨⟨le_trans (by decide : (1 : ℕ) ≤ 2) hp.two_le, hn⟩, hp⟩
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro n _ h0 h1
    omega
  have hdC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_union_left]
    constructor <;> rw [Finset.disjoint_filter] <;> intro n _ h _ <;> omega
  have hcard : #S = #A + #B + #C := by
    rw [hsplit, Finset.card_union_of_disjoint hdC, Finset.card_union_of_disjoint hdAB]
  have hS : #S = N := by simp [S]
  have hABC : #A + #B + #C = N := by rw [← hcard, hS]
  have : #C = N - 1 - Nat.primeCounting N := by
    rw [← hA, ← hB]
    omega
  simpa [C, S] using this

/-- The proportion of positive integers up to `N` with `Ω(n) ≥ 2` tends to `1`. -/
theorem higherOrder_density_tendsto_one :
    Filter.Tendsto (fun N : ℕ =>
      (#{n ∈ Icc 1 N | 2 ≤ ArithmeticFunction.cardFactors n} : ℝ) / N)
      Filter.atTop (nhds 1) := by
  have hprime := primeCounting_div_tendsto_zero
  have hone : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hrewrite :
      Filter.Tendsto (fun N : ℕ => (1 : ℝ) - 1 / N - (Nat.primeCounting N : ℝ) / N)
        Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hone).sub hprime
  refine hrewrite.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : 0 < N := by omega
  have hπ : Nat.primeCounting N ≤ N - 1 := primeCounting_le_pred N
  have hcast : ((N - 1 - Nat.primeCounting N : ℕ) : ℝ) =
      (N : ℝ) - 1 - Nat.primeCounting N := by
    rw [Nat.cast_sub hπ, Nat.cast_sub (by omega : (1 : ℕ) ≤ N)]
    simp
  rw [card_higherOrder hN0, hcast]
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  field_simp [hn0]

/-! ### The negative logarithmic derivative sees only prime powers -/

/-- On `Re s > 1`, the L-series of `Λ` is the negative logarithmic derivative of `ζ`. -/
theorem LSeries_vonMangoldt_eq_neg_logDeriv {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s :=
  ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-- `Λ n` is nonzero exactly on prime powers, the single-anchor harmonics `p^j`. -/
theorem vonMangoldt_ne_zero_iff_primePow {n : ℕ} :
    ArithmeticFunction.vonMangoldt n ≠ 0 ↔ IsPrimePow n :=
  ArithmeticFunction.vonMangoldt_ne_zero_iff

/-- A mixed tone, with at least two distinct prime anchors, does not appear in `Λ`. -/
theorem vonMangoldt_eq_zero_of_mixed {n : ℕ}
    (h : 2 ≤ ArithmeticFunction.cardDistinctFactors n) :
    ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hp
  have hω : ArithmeticFunction.cardDistinctFactors n = 1 :=
    ArithmeticFunction.cardDistinctFactors_eq_one_iff.mpr hp
  omega

end Unification.CombinationTones

#print axioms Unification.CombinationTones.sum_mul_log_eq_log_prod
#print axioms Unification.CombinationTones.exponent_eq_factorization
#print axioms Unification.CombinationTones.ofPrimeFinsupp_bijective
#print axioms Unification.CombinationTones.combinationOrder_eq_cardFactors
#print axioms Unification.CombinationTones.combinationTone_order_iff
#print axioms Unification.CombinationTones.combinationSpectrum_eq_realZeta
#print axioms Unification.CombinationTones.fullSpectrum_eq_zeta
#print axioms Unification.CombinationTones.integerCombinationTone_eq_linearCombination
#print axioms Unification.CombinationTones.integerCombinationTone_injective
#print axioms Unification.CombinationTones.gasEnergy_eq_integerCombination
#print axioms Unification.CombinationTones.combinationTone_injective
#print axioms Unification.CombinationTones.integerFrequency_single
#print axioms Unification.CombinationTones.integer_frequency_collision
#print axioms Unification.CombinationTones.log_frequency_separates_collision
#print axioms Unification.CombinationTones.primeCounting_div_tendsto_zero
#print axioms Unification.CombinationTones.card_higherOrder
#print axioms Unification.CombinationTones.higherOrder_density_tendsto_one
#print axioms Unification.CombinationTones.LSeries_vonMangoldt_eq_neg_logDeriv
#print axioms Unification.CombinationTones.vonMangoldt_ne_zero_iff_primePow
#print axioms Unification.CombinationTones.vonMangoldt_eq_zero_of_mixed
