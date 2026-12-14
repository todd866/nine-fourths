import Unification.CascadeRank
import Mathlib.NumberTheory.PrimeCounting

/-!
# Rational rank of integer logarithms

The logarithms of the integers in `[2,N]` span a rational vector space of dimension `π(N)`.
The logarithms of the primes at most `N` form a basis.

For a finite family of integers `n i ≥ 2`, call the logarithms non-colliding when they are
linearly independent over `ℚ`. Equivalently, the only integer exponent vector whose power
product is one is the zero vector (`noncolliding_iff_prod_zpow_eq_one`).
`noncolliding_iff_expVec_independent` and `noncolliding_iff_expVecQ_independent` express the
same condition as independence of the prime exponent vectors over `ℤ` and `ℚ`, respectively.

`log_nat_eq_combination` gives the integer coefficients in the prime-log expansion of a
nonzero natural number. For `2 ≤ n ≤ N`, `log_mem_int_span_prime_logs` places `log n` in
the integer span of the prime logarithms up to `N`, and `log_mem_span_prime_logs` gives
rational span membership. The dimension formula is `finrank_span_integer_logs_eq_primeCounting`.

`noncolliding_card_le` and `prime_clocks_attain` show that the maximum cardinality of a
non-colliding family in `[2,N]` is `π(N)`. Each family attaining that maximum spans the
prime logarithms over `ℚ` (`maximal_noncolliding_spans_primes`). If it is also closed under
taking factors at least two, its range is exactly the set of primes at most `N`
(`primes_unique_closed_family`).

For a finite non-colliding family `n`, `MaximalIn N n` implies that its rational log span
contains every integer log in `[2,N]` and its cardinality is at least `π(N)`. If every member
is also at most `N`, the cardinality is exactly `π(N)` and its span equals the prime-log span.
For example, each of `{2, 3, 5, 49}` and `{2, 3, 5, 7}` admits no independent extension by
an integer in `[2,5]`, although each contains four members.

The formal results concern logarithms, prime exponents, and rational spans. Equidistribution
of a continuous torus flow is an external interpretation.
-/

namespace Unification.PrimeRooted

open scoped BigOperators
open Submodule

noncomputable section

open Unification.CascadeRank
open Unification.NestedTorus

variable {ι : Type*}

/-- **DEFINITION**. A family of integer clocks is non-colliding when the logarithms of the rates
are `ℚ`-linearly independent. -/
def Noncolliding (n : ι → ℕ) : Prop := LinearIndependent ℚ (fun i => Real.log (n i : ℝ))

/-- A non-colliding family has distinct integer values. -/
theorem Noncolliding.injective {n : ι → ℕ} (h : Noncolliding n) : Function.Injective n := by
  have hlog : LinearIndependent ℚ (fun i => Real.log (n i : ℝ)) := h
  intro i j hij
  exact hlog.injective (congrArg (fun m : ℕ => Real.log (m : ℝ)) hij)

/-- **DEFINITION**. A family is closed under taking factors when every factor `m ≥ 2` of a member
is a member. -/
def ClosedUnderFactors (n : ι → ℕ) : Prop := ∀ i m, 2 ≤ m → m ∣ n i → ∃ j, n j = m

/-- **DEFINITION**. The integer clocks up to `N`. -/
def integerClocks (N : ℕ) : Finset ℕ := Finset.Icc 2 N

/-- **DEFINITION**. The prime clocks up to `N`. -/
def primeClocks (N : ℕ) : Finset ℕ := Nat.primesLE N

/-- The integer clocks up to `N` are the integers from `2` to `N`. -/
theorem mem_integerClocks {m N : ℕ} : m ∈ integerClocks N ↔ 2 ≤ m ∧ m ≤ N := Finset.mem_Icc

/-- The prime clocks up to `N` are the primes at most `N`. -/
theorem mem_primeClocks {p N : ℕ} : p ∈ primeClocks N ↔ p.Prime ∧ p ≤ N := by
  simp [primeClocks, Nat.primesLE, Nat.mem_primesBelow, And.comm]

/-- There are `π(N)` prime clocks up to `N`. -/
theorem card_primeClocks (N : ℕ) : (primeClocks N).card = Nat.primeCounting N :=
  Nat.primesLE_card_eq_primeCounting N

/-- **THEOREM**. For a natural number the exponent vector is the prime factorisation. -/
theorem expVec_natCast (n : ℕ) :
    expVec (n : ℚ) = n.factorization.mapRange (Nat.cast : ℕ → ℤ) (by simp) := by
  ext p
  simp [expVec]

/-- **THEOREM**. A nonzero natural number has no exponent at any prime above it. -/
theorem not_mem_support_expVec_of_lt {n p : ℕ} (hn : n ≠ 0) (hpn : n < p) :
    p ∉ (expVec (n : ℚ)).support := by
  rw [expVec_natCast, Finsupp.support_mapRange_of_injective (by simp) _ Nat.cast_injective,
    Nat.support_factorization]
  intro h
  obtain ⟨-, hdvd, -⟩ := Nat.mem_primeFactors.mp h
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.not_le.mpr hpn)

/-- The logarithm of a positive natural number is an integer combination of the logarithms
of its prime factors. -/
theorem log_nat_eq_combination {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      Finsupp.linearCombination ℤ (fun p : ℕ => Real.log (p : ℝ)) (expVec (n : ℚ)) := by
  have hpow : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ _ => Nat.cast_pow _ _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, expVec_natCast,
    Finsupp.support_mapRange_of_injective (by simp) _ Nat.cast_injective, Nat.support_factorization]
  rw [hpow, Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow, Algebra.smul_def]
  rfl

/-- For a finite family of positive natural numbers, taking the logarithm turns an integer
power product into the corresponding integer combination of logarithms. -/
theorem log_prod_zpow [Fintype ι] {n : ι → ℕ} (hn : ∀ i, n i ≠ 0) (k : ι → ℤ) :
    Real.log ((∏ i, (n i : ℚ) ^ k i : ℚ) : ℝ) = ∑ i, k i • Real.log (n i : ℝ) := by
  have hnz : ∀ i, ((n i : ℚ) : ℝ) ≠ 0 := fun i => by exact_mod_cast hn i
  simp only [Rat.cast_prod, Rat.cast_zpow]
  rw [Real.log_prod fun i _ => zpow_ne_zero (k i) (hnz i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_zpow, Algebra.smul_def]
  push_cast
  rfl

/-- For a finite family of positive natural numbers, a vanishing integer combination of the
logarithms makes the corresponding power product `1`. -/
theorem prod_zpow_eq_one_of_sum_log_eq_zero [Fintype ι] {n : ι → ℕ} (hn : ∀ i, n i ≠ 0)
    {k : ι → ℤ} (hk : ∑ i, k i • Real.log (n i : ℝ) = 0) : ∏ i, (n i : ℚ) ^ k i = 1 := by
  have hpos : (0 : ℝ) < ((∏ i, (n i : ℚ) ^ k i : ℚ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ =>
      zpow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn i))) _
  have h1 : ((∏ i, (n i : ℚ) ^ k i : ℚ) : ℝ) = 1 := by
    rw [← Real.exp_log hpos, log_prod_zpow hn k, hk, Real.exp_zero]
  exact_mod_cast h1

/-- A finite family of natural numbers is non-colliding exactly when the only integer
combination of its logarithms equal to zero has all coefficients zero. -/
theorem noncolliding_iff_no_integer_lock [Fintype ι] {n : ι → ℕ} :
    Noncolliding n ↔ ∀ k : ι → ℤ, ∑ i, k i • Real.log (n i : ℝ) = 0 → k = 0 := by
  rw [Noncolliding, ← LinearIndependent.iff_fractionRing ℤ ℚ,
    linearIndependent_iff_injective_fintypeLinearCombination]
  constructor
  · intro h k hk
    exact h (by rw [Fintype.linearCombination_apply, hk, map_zero])
  · intro hfun k₁ k₂ heq
    have h' : ∑ i, (k₁ - k₂) i • Real.log (n i : ℝ) = 0 := by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq
      simpa [sub_smul] using heq
    exact sub_eq_zero.mp (hfun (k₁ - k₂) h')

/-- **THEOREM**. Reading an integer combination of exponent vectors in `ℚ` is the image of the
integer combination under `ℤ → ℚ` on each prime. -/
private theorem sum_smul_expVecQ [Fintype ι] (n : ι → ℕ) (k : ι → ℤ) :
    ∑ i, k i • expVecQ (n i : ℚ) =
      Finsupp.mapRange (Int.cast : ℤ → ℚ) (by simp) (∑ i, k i • expVec (n i : ℚ)) := by
  classical
  have hmap : ∀ s : Finset ι, ∑ i ∈ s, k i • expVecQ (n i : ℚ) =
      Finsupp.mapRange (Int.cast : ℤ → ℚ) (by simp) (∑ i ∈ s, k i • expVec (n i : ℚ)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have hsm : k a • expVecQ (n a : ℚ) =
          Finsupp.mapRange (Int.cast : ℤ → ℚ) (by simp) (k a • expVec (n a : ℚ)) := by
        simp [expVecQ, Finsupp.mapRange_smul]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, hsm, ← Finsupp.mapRange_add]
      intro x y
      simp
  exact hmap Finset.univ

/-- For a finite family of natural numbers, the exponent vectors are independent over `ℤ`
exactly when their rational images `expVecQ` are independent over `ℚ`. -/
theorem expVec_independent_iff_expVecQ_independent [Fintype ι] (n : ι → ℕ) :
    LinearIndependent ℤ (fun i => expVec (n i : ℚ)) ↔
      LinearIndependent ℚ (fun i => expVecQ (n i : ℚ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ,
    linearIndependent_iff_injective_fintypeLinearCombination,
    linearIndependent_iff_injective_fintypeLinearCombination, injective_iff_map_eq_zero',
    injective_iff_map_eq_zero']
  simp only [Fintype.linearCombination_apply, sum_smul_expVecQ]
  have hinj := Finsupp.mapRange_injective (α := ℕ) (Int.cast : ℤ → ℚ) (by simp) Int.cast_injective
  constructor
  · intro h k
    exact ⟨fun hf => (h k).mp (hinj (by rw [hf]; simp)), fun hk => by rw [hk]; simp⟩
  · intro h k
    exact ⟨fun hf => (h k).mp (by rw [hf]; simp), fun hk => by rw [hk]; simp⟩

/-- A finite family of integers at least `2` is non-colliding if and only if no nonzero
integer exponent vector makes the power product equal to `1`. -/
theorem noncolliding_iff_prod_zpow_eq_one [Fintype ι] {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) :
    Noncolliding n ↔ ∀ k : ι → ℤ, ∏ i, (n i : ℚ) ^ k i = 1 → k = 0 := by
  have hnz : ∀ i, n i ≠ 0 := fun i => by have := hn i; omega
  rw [noncolliding_iff_no_integer_lock]
  constructor
  · intro h k hk
    refine h k ?_
    rw [← log_prod_zpow hnz k, hk]
    simp
  · exact fun h k hk => h k (prod_zpow_eq_one_of_sum_log_eq_zero hnz hk)

/-- A finite family of integers at least `2` is non-colliding if and only if its prime
exponent vectors are linearly independent over `ℤ`. -/
theorem noncolliding_iff_multiplicatively_independent [Fintype ι] {n : ι → ℕ} (hn : ∀ i, 2 ≤ n i) :
    Noncolliding n ↔ LinearIndependent ℤ (fun i => expVec (n i : ℚ)) := by
  have hpos : ∀ i, 0 < (n i : ℚ) := fun i => Nat.cast_pos.mpr (by have := hn i; omega)
  rw [noncolliding_iff_prod_zpow_eq_one hn,
    linearIndependent_iff_injective_fintypeLinearCombination, injective_iff_map_eq_zero']
  simp only [Fintype.linearCombination_apply]
  constructor
  · intro h k
    exact ⟨fun hf => h k ((prod_zpow_eq_one_iff hpos k).mpr hf), fun hk => by rw [hk]; simp⟩
  · intro h k hk
    exact (h k).mp ((prod_zpow_eq_one_iff hpos k).mp hk)

/-- A finite family of integers at least `2` is non-colliding if and only if its exponent
vectors are linearly independent over `ℤ`. -/
theorem noncolliding_iff_expVec_independent [Fintype ι] {n : ι → ℕ} (hn : ∀ i, 2 ≤ n i) :
    Noncolliding n ↔ LinearIndependent ℤ (fun i => expVec (n i : ℚ)) :=
  noncolliding_iff_multiplicatively_independent hn

/-- A finite family of integers at least `2` is non-colliding if and only if the rational
images of its exponent vectors are linearly independent over `ℚ`. -/
theorem noncolliding_iff_expVecQ_independent [Fintype ι] {n : ι → ℕ} (hn : ∀ i, 2 ≤ n i) :
    Noncolliding n ↔ LinearIndependent ℚ (fun i => expVecQ (n i : ℚ)) :=
  (noncolliding_iff_multiplicatively_independent hn).trans
    (expVec_independent_iff_expVecQ_independent n)

/-- **THEOREM**. Every member of a non-colliding family is at least `2`. -/
private theorem two_le_of_noncolliding {n : ι → ℕ} (h : Noncolliding n) (i : ι) : 2 ≤ n i := by
  have h0 := h.ne_zero i
  rw [Real.log_ne_zero] at h0
  have h1 : n i ≠ 0 := Nat.cast_ne_zero.mp h0.1
  have h2 : n i ≠ 1 := Nat.cast_ne_one.mp h0.2.1
  omega

/-- **THEOREM**. The prime clocks up to `N` have independent logs. -/
theorem prime_logs_independent (N : ℕ) :
    LinearIndependent ℚ (fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) :=
  primeLog_independent
    (fun p : (primeClocks N : Finset ℕ) => ⟨(p : ℕ), (mem_primeClocks.mp p.2).1⟩)
    (fun _a _b hab => Subtype.ext (congrArg (fun q : Nat.Primes => (q : ℕ)) hab))

/-- For `2 ≤ n ≤ N`, `log n` is in the integer span of the logarithms of primes at most `N`. -/
theorem log_mem_int_span_prime_logs {n N : ℕ} (h2 : 2 ≤ n) (hN : n ≤ N) :
    Real.log (n : ℝ) ∈
      span ℤ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) := by
  rw [log_nat_eq_combination (by omega), Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hpz : expVec (n : ℚ) p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [expVec_natCast, Finsupp.mapRange_apply] at hpz
  have hpf : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact_mod_cast hpz
  obtain ⟨hpP, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpf
  have hmem : p ∈ primeClocks N :=
    mem_primeClocks.mpr ⟨hpP, (Nat.le_of_dvd (by omega) hpdvd).trans hN⟩
  exact smul_mem _ _ (subset_span ⟨(⟨p, hmem⟩ : (primeClocks N : Finset ℕ)), rfl⟩)

/-- For `2 ≤ n ≤ N`, `log n` lies in the rational span of the logarithms of primes at most `N`. -/
theorem log_mem_span_prime_logs {n N : ℕ} (h2 : 2 ≤ n) (hN : n ≤ N) :
    Real.log (n : ℝ) ∈
      span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) :=
  span_le_restrictScalars ℤ ℚ _ (log_mem_int_span_prime_logs h2 hN)

/-- **THEOREM**. The logs of the integer clocks up to `N` and the logs of the prime clocks up to
`N` span the same space. -/
theorem span_logs_eq_span_prime_logs (N : ℕ) :
    span ℚ (Set.range fun n : (integerClocks N : Finset ℕ) => Real.log (n : ℝ)) =
      span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨hm2, hmN⟩ := mem_integerClocks.mp m.2
    exact log_mem_span_prime_logs hm2 hmN
  · rw [span_le]
    rintro _ ⟨p, rfl⟩
    obtain ⟨hpP, hpN⟩ := mem_primeClocks.mp p.2
    exact subset_span
      ⟨⟨p, mem_integerClocks.mpr ⟨(by have := hpP.one_lt; omega), hpN⟩⟩, rfl⟩

/-- **THEOREM**. The prime clocks up to `N` have `π(N)` independent log-directions. -/
theorem finrank_span_prime_logs (N : ℕ) :
    Module.finrank ℚ
        (span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ))) =
      Nat.primeCounting N := by
  have _ : FiniteDimensional ℚ
      (span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  rw [finrank_span_eq_card (prime_logs_independent N), Fintype.card_coe, card_primeClocks]

/-- **THEOREM**. The rational rank of the logs of the integers `2, …, N` is `π(N)`. -/
theorem finrank_span_integer_logs_eq_primeCounting (N : ℕ) :
    Module.finrank ℚ
        (span ℚ (Set.range fun n : (integerClocks N : Finset ℕ) => Real.log (n : ℝ))) =
      Nat.primeCounting N := by
  rw [span_logs_eq_span_prime_logs]
  exact finrank_span_prime_logs N

@[deprecated (since := "2026-12-11")]
alias rank_logs_le := finrank_span_integer_logs_eq_primeCounting

/-- **THEOREM**. The primes up to `N` are non-colliding and attain the bound `π(N)`. -/
theorem prime_clocks_attain (N : ℕ) :
    (∀ p : (primeClocks N : Finset ℕ), 2 ≤ (p : ℕ) ∧ (p : ℕ) ≤ N) ∧
      Noncolliding (fun p : (primeClocks N : Finset ℕ) => (p : ℕ)) ∧
      Fintype.card (primeClocks N : Finset ℕ) = Nat.primeCounting N := by
  refine ⟨fun p => ?_, prime_logs_independent N, ?_⟩
  · obtain ⟨hpP, hpN⟩ := mem_primeClocks.mp p.2
    exact ⟨(by have := hpP.one_lt; omega), hpN⟩
  · rw [Fintype.card_coe, card_primeClocks]

/-- **THEOREM**. The logs of a family drawn from `2, …, N` lie in the span of all integer clock
logs up to `N`. -/
private theorem span_logs_le_integer_logs [Fintype ι] {n : ι → ℕ} (h2 : ∀ i, 2 ≤ n i)
    (hN : ∀ i, n i ≤ N) :
    span ℚ (Set.range fun i => Real.log (n i : ℝ)) ≤
      span ℚ (Set.range fun m : (integerClocks N : Finset ℕ) => Real.log (m : ℝ)) := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  exact subset_span ⟨⟨n i, mem_integerClocks.mpr ⟨h2 i, hN i⟩⟩, rfl⟩

private theorem noncolliding_card_le_aux [Fintype ι] {n : ι → ℕ} (hN : ∀ i, n i ≤ N)
    (h : Noncolliding n) : Fintype.card ι ≤ Nat.primeCounting N := by
  have hle := span_logs_le_integer_logs (two_le_of_noncolliding h) hN (N := N)
  rw [span_logs_eq_span_prime_logs] at hle
  have _ : FiniteDimensional ℚ
      (span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  rw [← finrank_span_eq_card (show LinearIndependent ℚ (fun i => Real.log (n i : ℝ)) from h),
    ← finrank_span_prime_logs]
  exact finrank_mono hle

/-- A finite non-colliding family drawn from the integers `2, …, N` has at most `π(N)`
members. -/
theorem noncolliding_card_le [Fintype ι] {n : ι → ℕ} (h2 : ∀ i, 2 ≤ n i) (hN : ∀ i, n i ≤ N)
    (h : Noncolliding n) : Fintype.card ι ≤ Nat.primeCounting N := by
  have _ := h2
  exact noncolliding_card_le_aux hN h

private theorem maximal_noncolliding_spans_primes_aux [Fintype ι] {n : ι → ℕ}
    (hN : ∀ i, n i ≤ N) (h : Noncolliding n) (hcard : Fintype.card ι = Nat.primeCounting N) :
    span ℚ (Set.range fun i => Real.log (n i : ℝ)) =
      span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) := by
  have hle := span_logs_le_integer_logs (two_le_of_noncolliding h) hN (N := N)
  rw [span_logs_eq_span_prime_logs] at hle
  have _ : FiniteDimensional ℚ
      (span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card
        (show LinearIndependent ℚ (fun i => Real.log (n i : ℝ)) from h), hcard,
      finrank_span_prime_logs])

/-- A finite non-colliding family of `π(N)` integers from `2, …, N` has the same rational
log span as the primes up to `N`. -/
theorem maximal_noncolliding_spans_primes [Fintype ι] {n : ι → ℕ} (h2 : ∀ i, 2 ≤ n i)
    (hN : ∀ i, n i ≤ N) (h : Noncolliding n) (hcard : Fintype.card ι = Nat.primeCounting N) :
    span ℚ (Set.range fun i => Real.log (n i : ℝ)) =
      span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) := by
  have _ := h2
  exact maximal_noncolliding_spans_primes_aux hN h hcard

private theorem prime_log_mem_of_maximal_aux [Fintype ι] {n : ι → ℕ}
    (hN : ∀ i, n i ≤ N) (h : Noncolliding n) (hcard : Fintype.card ι = Nat.primeCounting N)
    {p : ℕ} (hp : p ∈ primeClocks N) :
    Real.log (p : ℝ) ∈ span ℚ (Set.range fun i => Real.log (n i : ℝ)) := by
  rw [maximal_noncolliding_spans_primes_aux hN h hcard]
  exact subset_span ⟨(⟨p, hp⟩ : (primeClocks N : Finset ℕ)), rfl⟩

/-- If a finite non-colliding family in `[2,N]` has `π(N)` members, its rational log span
contains `log p` for every prime `p ≤ N`. -/
theorem prime_log_mem_of_maximal [Fintype ι] {n : ι → ℕ} (h2 : ∀ i, 2 ≤ n i)
    (hN : ∀ i, n i ≤ N) (h : Noncolliding n) (hcard : Fintype.card ι = Nat.primeCounting N)
    {p : ℕ} (hp : p ∈ primeClocks N) :
    Real.log (p : ℝ) ∈ span ℚ (Set.range fun i => Real.log (n i : ℝ)) := by
  have _ := h2
  exact prime_log_mem_of_maximal_aux hN h hcard hp

/-- **DEFINITION**. Every `m ∈ [2,N]`, adjoined at a fresh index, gives a dependent log family.
Theorems about maximal independent families separately assume `Noncolliding n` and, where
required, `∀ i, n i ≤ N`. -/
def MaximalIn (N : ℕ) (n : ι → ℕ) : Prop :=
  ∀ m, 2 ≤ m → m ≤ N →
    ¬ Noncolliding (fun x : Option ι => match x with | none => m | some i => n i)

/-- If adjoining an integer to a finite non-colliding family makes it collide, the log of
that integer lies in the rational span of the family's logarithms. -/
theorem log_mem_span_of_adjoin_collides [Fintype ι] {n : ι → ℕ} (h : Noncolliding n) {m : ℕ}
    (hdep : ¬ Noncolliding (fun x : Option ι => match x with | none => m | some i => n i)) :
    Real.log (m : ℝ) ∈ span ℚ (Set.range fun i => Real.log (n i : ℝ)) := by
  classical
  have hli : LinearIndependent ℚ (fun i => Real.log (n i : ℝ)) := h
  rw [Noncolliding, Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hcs, j, hj⟩ := hdep
  have hcn : c none ≠ 0 := by
    intro h0
    simp only [Fintype.sum_option, h0, zero_smul, zero_add] at hcs
    have hz := (Fintype.linearIndependent_iff.mp hli) _ hcs
    cases j with
    | none => exact hj h0
    | some i => exact hj (hz i)
  simp only [Fintype.sum_option] at hcs
  have hmem : (c none) • Real.log (m : ℝ) ∈ span ℚ (Set.range fun i => Real.log (n i : ℝ)) := by
    rw [eq_neg_of_add_eq_zero_left hcs]
    have hsum : (∑ i, c (some i) • Real.log (n i : ℝ)) ∈
        span ℚ (Set.range fun i => Real.log (n i : ℝ)) :=
      sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
    exact neg_mem hsum
  have hsm : Real.log (m : ℝ) = (c none)⁻¹ • ((c none) • Real.log (m : ℝ)) :=
    (inv_smul_smul₀ hcn (Real.log (m : ℝ))).symm
  rw [hsm]
  exact smul_mem _ _ hmem

/-- For a finite non-colliding family satisfying `MaximalIn N n`, the rational span of its
logarithms contains every `log m` with `2 ≤ m ≤ N`. -/
theorem span_integer_logs_le_maximalIn [Fintype ι] {n : ι → ℕ} (h : Noncolliding n)
    (hmax : MaximalIn N n) :
    span ℚ (Set.range fun m : (integerClocks N : Finset ℕ) => Real.log (m : ℝ)) ≤
      span ℚ (Set.range fun i => Real.log (n i : ℝ)) := by
  rw [span_le]
  rintro _ ⟨m, rfl⟩
  obtain ⟨hm2, hmN⟩ := mem_integerClocks.mp m.2
  by_cases hm : (m : ℕ) ∈ Set.range n
  · obtain ⟨i, hi⟩ := hm
    have hlog : Real.log ((m : ℕ) : ℝ) = Real.log ((n i : ℕ) : ℝ) := by rw [hi]
    show Real.log ((m : ℕ) : ℝ) ∈ span ℚ (Set.range fun i => Real.log (n i : ℝ))
    rw [hlog]
    exact subset_span ⟨i, rfl⟩
  · exact log_mem_span_of_adjoin_collides h (hmax (m : ℕ) hm2 hmN)

/-- A finite non-colliding family satisfying `MaximalIn N n` has at least `π(N)` members. -/
theorem maximalIn_card_ge [Fintype ι] {n : ι → ℕ} (h : Noncolliding n) (hmax : MaximalIn N n) :
    Nat.primeCounting N ≤ Fintype.card ι := by
  have hle := span_integer_logs_le_maximalIn (N := N) h hmax
  have _ : FiniteDimensional ℚ (span ℚ (Set.range fun i => Real.log (n i : ℝ))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  rw [span_logs_eq_span_prime_logs] at hle
  rw [← finrank_span_prime_logs,
    ← finrank_span_eq_card (show LinearIndependent ℚ (fun i => Real.log (n i : ℝ)) from h)]
  exact finrank_mono hle

/-- A finite non-colliding family in `[2,N]` satisfying `MaximalIn N n` has exactly
`π(N)` members. -/
theorem maximalIn_card_eq [Fintype ι] {n : ι → ℕ} (hN : ∀ i, n i ≤ N) (h : Noncolliding n)
    (hmax : MaximalIn N n) : Fintype.card ι = Nat.primeCounting N :=
  le_antisymm (noncolliding_card_le_aux hN h) (maximalIn_card_ge h hmax)

/-- A finite non-colliding family in `[2,N]` satisfying `MaximalIn N n` has the same rational
log span as the primes up to `N`. -/
theorem maximalIn_spans_primes [Fintype ι] {n : ι → ℕ} (hN : ∀ i, n i ≤ N) (h : Noncolliding n)
    (hmax : MaximalIn N n) :
    span ℚ (Set.range fun i => Real.log (n i : ℝ)) =
      span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) := by
  have hle : span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) ≤
      span ℚ (Set.range fun i => Real.log (n i : ℝ)) :=
    calc span ℚ (Set.range fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) =
        span ℚ (Set.range fun m : (integerClocks N : Finset ℕ) => Real.log (m : ℝ)) :=
          (span_logs_eq_span_prime_logs N).symm
      _ ≤ span ℚ (Set.range fun i => Real.log (n i : ℝ)) :=
          span_integer_logs_le_maximalIn (N := N) h hmax
  have _ : FiniteDimensional ℚ (span ℚ (Set.range fun i => Real.log (n i : ℝ))) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_prime_logs,
    finrank_span_eq_card (show LinearIndependent ℚ (fun i => Real.log (n i : ℝ)) from h),
    maximalIn_card_eq hN h hmax]

private theorem prime_of_mem_noncolliding_closed_aux [Fintype ι] {n : ι → ℕ}
    (h : Noncolliding n) (hclosed : ClosedUnderFactors n) (i : ι) :
    (n i).Prime := by
  classical
  have h2 := two_le_of_noncolliding h
  by_contra hnp
  set c : ι → ℤ := fun t => if t = i then -1 else ((n i).factorization (n t) : ℤ) with hc
  have hsub : (n i).primeFactors ⊆ (Finset.univ \ {i}).image n := by
    intro q hq
    obtain ⟨hqP, hqdvd, -⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨k, hk⟩ := hclosed i q (by have := hqP.one_lt; omega) hqdvd
    have hki : k ≠ i := fun h => hnp ((h ▸ hk) ▸ hqP)
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.not.mpr hki⟩, hk⟩
  have hsum : ∑ t ∈ Finset.univ \ {i}, c t • Real.log (n t : ℝ) = Real.log (n i : ℝ) := by
    have hcongr : ∀ t ∈ Finset.univ \ {i}, c t • Real.log (n t : ℝ) =
        ((n i).factorization (n t) : ℤ) • Real.log ((n t : ℕ) : ℝ) := by
      intro t ht
      have hti : t ≠ i := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_singleton.mpr h)
      rw [hc]
      simp only [hti, ↓reduceIte]
    rw [Finset.sum_congr rfl hcongr,
      ← Finset.sum_image (s := Finset.univ \ {i})
        (f := fun q : ℕ => ((n i).factorization q : ℤ) • Real.log (q : ℝ)) (g := n)
        (fun _ _ _ _ hab => h.injective hab)]
    rw [← Finset.sum_subset hsub]
    · rw [log_nat_eq_combination (n := n i) (by have := h2 i; omega),
        Finsupp.linearCombination_apply,
        Finsupp.sum, expVec_natCast,
        Finsupp.support_mapRange_of_injective (by simp) _ Nat.cast_injective,
        Nat.support_factorization]
      simp only [Finsupp.mapRange_apply]
    · intro q hq hq'
      by_cases hqP : q.Prime
      · rw [Nat.factorization_eq_zero_of_not_dvd
          (fun hdvd => hq' (Nat.mem_primeFactors.mpr ⟨hqP, hdvd,
            (show (n i) ≠ 0 by have := h2 i; omega)⟩))]
        simp
      · rw [Nat.factorization_eq_zero_of_not_prime _ hqP]
        simp
  have hrel : ∑ t, c t • Real.log (n t : ℝ) = 0 := by
    rw [← Finset.sum_sdiff (s₁ := {i}) (Finset.subset_univ _), Finset.sum_singleton]
    rw [hsum]
    simp only [hc, ↓reduceIte, neg_smul, one_smul]
    ring
  have hli : c = 0 :=
    (linearIndependent_iff_injective_fintypeLinearCombination.mp
      ((LinearIndependent.iff_fractionRing (R := ℤ) (K := ℚ)).symm.mp h))
      (show (Fintype.linearCombination ℤ fun t => Real.log (n t : ℝ)) c =
        (Fintype.linearCombination ℤ fun t => Real.log (n t : ℝ)) 0 by
        rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, hrel]
        simp)
  have hi0 : c i = 0 := congrFun hli i
  simp only [hc, ↓reduceIte] at hi0
  omega

/-- Let `n` be a finite, injective, non-colliding family with `2 ≤ n i` for every `i`.
If it is closed under taking factors at least two, every member is prime. -/
theorem prime_of_mem_noncolliding_closed [Fintype ι] {n : ι → ℕ} (hinj : Function.Injective n)
    (h2 : ∀ i, 2 ≤ n i) (h : Noncolliding n) (hclosed : ClosedUnderFactors n) (i : ι) :
    (n i).Prime := by
  have _ := hinj
  have _ := h2
  exact prime_of_mem_noncolliding_closed_aux h hclosed i

/-- **THEOREM**. The primes up to `N` are closed under taking factors. -/
theorem prime_clocks_closed (N : ℕ) :
    ClosedUnderFactors (fun p : (primeClocks N : Finset ℕ) => (p : ℕ)) := by
  intro p m hm2 hmdvd
  obtain ⟨hpP, hpN⟩ := mem_primeClocks.mp p.2
  have hm : m = (p : ℕ) := (Nat.dvd_prime_two_le hpP hm2).mp hmdvd
  exact ⟨⟨m, mem_primeClocks.mpr ⟨hm ▸ hpP, hm ▸ hpN⟩⟩, rfl⟩

private theorem primes_unique_closed_family_aux [Fintype ι] {n : ι → ℕ}
    (h : Noncolliding n) (hclosed : ClosedUnderFactors n) (hN : ∀ i, n i ≤ N)
    (hcard : Fintype.card ι = Nat.primeCounting N) :
    Set.range n = ((primeClocks N : Finset ℕ) : Set ℕ) := by
  have hsub : Finset.univ.image n ⊆ primeClocks N := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact mem_primeClocks.mpr ⟨prime_of_mem_noncolliding_closed_aux h hclosed i, hN i⟩
  have hle : (primeClocks N).card ≤ (Finset.univ.image n).card := by
    rw [Finset.card_image_iff.mpr (fun _ _ _ _ hab => h.injective hab), Finset.card_univ, hcard,
      card_primeClocks]
  ext x
  simp only [Set.mem_range, ← Finset.eq_of_subset_of_card_le hsub hle, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_coe]

/-- If a finite, injective, non-colliding family in `[2,N]` is closed under taking factors
at least two and has `π(N)` members, its range is exactly the set of primes at most `N`. -/
theorem primes_unique_closed_family [Fintype ι] {n : ι → ℕ} (hinj : Function.Injective n)
    (h : Noncolliding n) (hclosed : ClosedUnderFactors n) (hN : ∀ i, n i ≤ N)
    (hcard : Fintype.card ι = Nat.primeCounting N) :
    Set.range n = ((primeClocks N : Finset ℕ) : Set ℕ) := by
  have _ := hinj
  exact primes_unique_closed_family_aux h hclosed hN hcard

private theorem maximalIn_eq_primes_aux [Fintype ι] {n : ι → ℕ}
    (h : Noncolliding n) (hclosed : ClosedUnderFactors n) (hN : ∀ i, n i ≤ N)
    (hmax : MaximalIn N n) :
    Set.range n = ((primeClocks N : Finset ℕ) : Set ℕ) :=
  primes_unique_closed_family_aux h hclosed hN (maximalIn_card_eq hN h hmax)

/-- If a finite, injective, non-colliding family in `[2,N]` is closed under taking factors
at least two and admits no independent extension from `[2,N]`, its range is exactly the set
of primes at most `N`. -/
theorem maximalIn_eq_primes [Fintype ι] {n : ι → ℕ} (hinj : Function.Injective n)
    (h : Noncolliding n) (hclosed : ClosedUnderFactors n) (hN : ∀ i, n i ≤ N)
    (hmax : MaximalIn N n) :
    Set.range n = ((primeClocks N : Finset ℕ) : Set ℕ) := by
  have _ := hinj
  exact maximalIn_eq_primes_aux h hclosed hN hmax

#print axioms Noncolliding.injective
#print axioms mem_integerClocks
#print axioms mem_primeClocks
#print axioms card_primeClocks
#print axioms expVec_natCast
#print axioms not_mem_support_expVec_of_lt
#print axioms log_nat_eq_combination
#print axioms log_prod_zpow
#print axioms prod_zpow_eq_one_of_sum_log_eq_zero
#print axioms noncolliding_iff_no_integer_lock
#print axioms expVec_independent_iff_expVecQ_independent
#print axioms noncolliding_iff_prod_zpow_eq_one
#print axioms noncolliding_iff_multiplicatively_independent
#print axioms noncolliding_iff_expVec_independent
#print axioms noncolliding_iff_expVecQ_independent
#print axioms prime_logs_independent
#print axioms log_mem_int_span_prime_logs
#print axioms log_mem_span_prime_logs
#print axioms span_logs_eq_span_prime_logs
#print axioms finrank_span_prime_logs
#print axioms finrank_span_integer_logs_eq_primeCounting
#print axioms prime_clocks_attain
#print axioms noncolliding_card_le_aux
#print axioms noncolliding_card_le
#print axioms maximal_noncolliding_spans_primes_aux
#print axioms maximal_noncolliding_spans_primes
#print axioms prime_log_mem_of_maximal_aux
#print axioms prime_log_mem_of_maximal
#print axioms log_mem_span_of_adjoin_collides
#print axioms span_integer_logs_le_maximalIn
#print axioms maximalIn_card_ge
#print axioms maximalIn_card_eq
#print axioms maximalIn_spans_primes
#print axioms maximalIn_eq_primes_aux
#print axioms maximalIn_eq_primes
#print axioms prime_of_mem_noncolliding_closed_aux
#print axioms prime_of_mem_noncolliding_closed
#print axioms prime_clocks_closed
#print axioms primes_unique_closed_family_aux
#print axioms primes_unique_closed_family

end

end Unification.PrimeRooted
