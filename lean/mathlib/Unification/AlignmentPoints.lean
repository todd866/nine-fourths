module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Primorial
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Alignment points

The integers are the points where the one-dimensional line and every prime circle agree at
once. A nonzero rational meets every prime circle in an integral position exactly when it is an
integer: `padicValRat p q` is nonnegative at every prime `p`. Zero is an integer, and it is
recorded separately because `padicValRat` sends it to `0` by definition. No finite set of primes
is enough. For every finite set `S` of primes there is a prime `r ∉ S`, and `1 / r` is integral
at each `p ∈ S` without being an integer. Alignment uses the whole prime tree.

On one circle, a residue coprime to the modulus visits every position: if `Nat.Coprime a n`,
then `k ↦ a * k` is a bijection of `ZMod n`. Coprime clocks multiply. For coprime `m` and `n`,
`ZMod (m * n) ≃+* ZMod m × ZMod n`. Level `k` of the primorial tree is the product of the first
`k` primes, the `k`-th primorial, and the product clock at that level has that many branches.
The next prime is coprime to the product of the earlier ones, so each new level is the previous
clock times one new prime circle.

`1` generates every circle at once, and so does `-1`. Those are the only integers that do. If
`|a| ≥ 2`, some prime `p` divides `a`, and then `a` is zero in `ZMod p`. The integer `1` is the
empty product: its valuation is `0` on every prime axis, so it is the origin of the prime
lattice. Its clock `ZMod 1` is a single point.

**THEOREM**. A nonzero rational is an integer if and only if `padicValRat p q ≥ 0` for every
prime `p`. Zero is an integer, with `padicValRat p 0 = 0`.

**THEOREM**. For every finite set `S` of primes there is a non-integer rational integral at
every `p ∈ S`.

**THEOREM**. If `Nat.Coprime a n`, then `k ↦ a * k` is a bijection of `ZMod n`.

**THEOREM**. For coprime `m` and `n`, `ZMod (m * n) ≃+* ZMod m × ZMod n`. The number of branches
at level `k` of the primorial tree is the `k`-th primorial.

**THEOREM**. Every nontrivial absolute value on `ℚ` is equivalent to the real absolute value or
to exactly one `p`-adic absolute value. This is Mathlib's `Rat.AbsoluteValue.equiv_real_or_padic`.
The real place is not equivalent to any `p`-adic place.

**THEOREM**. For every `n ≥ 1`, `1` generates `ZMod n` as an additive group, and so does `-1`.
An integer generates `ZMod n` for every `n ≥ 1` if and only if it is `1` or `-1`.

**BRIDGE** (Tate 1950). The compact solenoid `(ℝ × Ẑ)/ℤ`, the Pontryagin dual of `ℚ`, is the
object the alignment points close the line into. No Lean statement is given.
J. Tate, *Fourier analysis in number fields, and Hecke's zeta-functions*, Princeton thesis, 1950.

**BRIDGE**. In the profinite integers, the multiples of `1` are dense. No Lean statement is given.

## REPORT

Proved: a nonzero rational is an integer if and only if it is integral at every prime
(`IsInteger`, `AllPlacesIntegral`, `isInteger_iff_allPlacesIntegral`), with zero handled by
`zero_isInteger` and `padicValRat_zero`. Every finite set of primes misses a non-integer
rational integral on that set (`exists_noninteger_integral_on`). Coprime multiplication permutes
`ZMod n` (`coprime_mul_bijective`). Coprime moduli multiply (`coprimeClockMulEquiv`), the `k`-th
primorial is the product of the first `k` primes (`nthPrimorial`,
`nthPrimorial_succ_eq_primorial`), and level `k` has that many branches (`primorialTree_card`),
with each next prime splitting off one circle (`primorialTree_succ`). The integer `1` has
valuation `0` at every prime (`one_padicValRat`) and `ZMod 1` is a single point
(`zmod_one_single_point`). `1` and `-1` generate every `ZMod n` for `n ≥ 1`, and they are the
only such integers (`one_zmultiples_top`, `neg_one_zmultiples_top`, `generates_every_zmod_iff`).
Ostrowski's theorem for `ℚ` is restated (`absoluteValue_real_or_padic`, `real_not_equiv_padic`).

BRIDGE only: the compact solenoid `(ℝ × Ẑ)/ℤ` (Tate 1950), and density of the multiples of `1`
in the profinite integers.

Mathlib names used: `padicValRat`, `padicValRat.of_int`, `padicValRat.div`, `padicValRat.self`,
`padicValRat.one`, `padicValRat.zero`, `padicValInt`, `multiplicity`,
`one_le_multiplicity_of_dvd`, `multiplicity_eq_zero_of_not_dvd`, `Rat.den_eq_one_iff`,
`Nat.eq_one_iff_not_exists_prime_dvd`, `Nat.exists_infinite_primes`,
`Nat.exists_prime_and_dvd`, `Nat.prime_dvd_prime_iff_eq`, `Nat.coprime_primes`,
`Nat.coprime_prod_left_iff`, `ZMod.unitOfCoprime`, `ZMod.coe_unitOfCoprime`,
`Units.mulLeft_bijective`, `ZMod.chineseRemainder`, `Nat.card_zmod`, `ZMod.intCast_surjective`,
`ZMod.intCast_zmod_eq_zero_iff_dvd`, `primorial`, `primorial_eq_prod_primesLE`,
`Nat.primesLE`, `Nat.nth`, `Nat.nth_count`, `Nat.nth_strictMono`, `Nat.prime_nth_prime`,
`Nat.primeCounting'`, `Nat.primeCounting'_nth_eq`, `Nat.infinite_setOfPred_prime`,
`Int.isUnit_iff`, `Int.isUnit_iff_natAbs_eq`, `Rat.AbsoluteValue.equiv_real_or_padic`,
`Rat.AbsoluteValue.real`, `Rat.AbsoluteValue.padic`, `Rat.AbsoluteValue.not_real_isEquiv_padic`.
-/

public section

namespace Unification.AlignmentPoints

noncomputable section

open Finset

/-- **DEFINITION**. A rational lies on the integer line when it is the cast of an integer. -/
def IsInteger (q : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = q

/-- **DEFINITION**. `q` is integral at every prime: the line and every prime circle agree there. -/
def AllPlacesIntegral (q : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q

/-- **THEOREM**. Zero is an integer. -/
theorem zero_isInteger : IsInteger 0 :=
  ⟨0, rfl⟩

/-- **THEOREM**. `padicValRat` sends zero to `0` at every prime. That is the function's default,
not a valuation read off a denominator. -/
theorem padicValRat_zero (p : ℕ) : padicValRat p (0 : ℚ) = 0 :=
  padicValRat.zero

/-- **THEOREM**. A nonzero rational is an integer if and only if it is integral at every prime. -/
theorem isInteger_iff_allPlacesIntegral {q : ℚ} (hq : q ≠ 0) :
    IsInteger q ↔ AllPlacesIntegral q := by
  constructor
  · intro ⟨z, hz⟩ p _hp
    rw [← hz, padicValRat.of_int]
    exact Int.natCast_nonneg (padicValInt p z)
  · intro hall
    have hden : q.den = 1 := by
      rw [Nat.eq_one_iff_not_exists_prime_dvd]
      intro p hp hdvd
      have : Fact p.Prime := ⟨hp⟩
      have hnot : ¬p ∣ q.num.natAbs := by
        intro hdiv
        exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdiv hdvd q.reduced
      have hnum : padicValInt p q.num = 0 := by
        rw [padicValInt, multiplicity_eq_zero_of_not_dvd hnot]
      have hdenv : 1 ≤ multiplicity p q.den :=
        one_le_multiplicity_of_dvd q.den_ne_zero hdvd
      have hneg : padicValRat p q < 0 := by
        rw [padicValRat_def, hnum, Nat.cast_zero, zero_sub]
        have hm : (1 : ℤ) ≤ multiplicity p q.den := by exact_mod_cast hdenv
        omega
      exact (hall p hp).not_gt hneg
    have _hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    exact ⟨q.num, (Rat.den_eq_one_iff q).mp hden⟩

/-- **THEOREM**. No finite set of primes suffices. For every finite set `S` of primes there is a
non-integer rational integral at every prime in `S`: the reciprocal of a prime outside `S`. -/
theorem exists_noninteger_integral_on (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ q : ℚ, ¬IsInteger q ∧ ∀ p ∈ S, 0 ≤ padicValRat p q := by
  obtain ⟨r, hrle, hr⟩ := Nat.exists_infinite_primes (∑ p ∈ S, p + 2)
  have hrnotin : r ∉ S := by
    intro hrS
    have hrsum : r ≤ ∑ p ∈ S, p :=
      single_le_sum (f := fun p : ℕ => p) (fun _ _ => Nat.zero_le _) hrS
    omega
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  let q : ℚ := 1 / r
  have hq0 : q ≠ 0 := div_ne_zero one_ne_zero hr0
  have hvalr : padicValRat r q = -1 := by
    have : Fact r.Prime := ⟨hr⟩
    rw [padicValRat.div (q := (1 : ℚ)) (r := (r : ℚ)) one_ne_zero hr0, padicValRat.one,
      padicValRat.self hr.one_lt]
    omega
  have hnot : ¬IsInteger q := by
    intro hint
    have hle : 0 ≤ padicValRat r q :=
      (isInteger_iff_allPlacesIntegral hq0).mp hint r hr
    rw [hvalr] at hle
    omega
  refine ⟨q, hnot, ?_⟩
  intro p hpS
  have hp : p.Prime := hS p hpS
  have hne : p ≠ r := by
    intro hpr
    exact hrnotin (hpr ▸ hpS)
  have : Fact p.Prime := ⟨hp⟩
  have hmul : multiplicity p r = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdiv =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hdiv)
  rw [show q = (1 : ℚ) / r from rfl, padicValRat.div one_ne_zero hr0, padicValRat.one,
    padicValRat.of_nat, hmul]
  omega

/-- **THEOREM**. If `a` is coprime to `n`, multiplication by `a` permutes `ZMod n`. A residue
coprime to the modulus, in particular a prime other than the modulus, visits every position. -/
theorem coprime_mul_bijective {a n : ℕ} (h : Nat.Coprime a n) :
    Function.Bijective (fun k : ZMod n => (a : ZMod n) * k) := by
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime a h
  have hfun : (fun k : ZMod n => (u : ZMod n) * k) =
      (fun k : ZMod n => (a : ZMod n) * k) := by
    ext k
    simp [u, ZMod.coe_unitOfCoprime]
  rw [← hfun]
  exact u.mulLeft_bijective

/-- **THEOREM**. Coprime clocks multiply: the product modulus is the product of the factor clocks. -/
def coprimeClockMulEquiv {m n : ℕ} (h : Nat.Coprime m n) :
    ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- **DEFINITION**. The `k`-th primorial: the product of the first `k` primes. Level `0` is the
empty product, hence `1`. -/
def nthPrimorial (k : ℕ) : ℕ :=
  (Finset.range k).prod (Nat.nth Nat.Prime)

theorem nthPrimorial_zero : nthPrimorial 0 = 1 := by
  simp [nthPrimorial]

theorem nthPrimorial_succ (k : ℕ) :
    nthPrimorial (k + 1) = nthPrimorial k * Nat.nth Nat.Prime k := by
  rw [nthPrimorial, nthPrimorial, Finset.prod_range_succ]

/-- **THEOREM**. The next prime is coprime to the product of the earlier primes, so the prime
clocks on the tree are pairwise coprime across levels. -/
theorem nthPrimorial_coprime_next (k : ℕ) :
    Nat.Coprime (nthPrimorial k) (Nat.nth Nat.Prime k) := by
  rw [nthPrimorial, Nat.coprime_prod_left_iff]
  intro i hi
  have hlt : i < k := Finset.mem_range.mp hi
  have hne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime k :=
    ne_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt)
  exact (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime k)).2 hne

theorem nthPrimorial_pos (k : ℕ) : 0 < nthPrimorial k := by
  induction k with
  | zero => simp [nthPrimorial_zero]
  | succ k ih =>
    rw [nthPrimorial_succ]
    exact Nat.mul_pos ih (Nat.Prime.pos (Nat.prime_nth_prime k))

/-- **THEOREM**. The `k`-th primorial, for `k ≥ 1`, is Mathlib's primorial of the `k`-th prime
(zero-indexed): the product of the primes up to that prime. -/
theorem nthPrimorial_succ_eq_primorial (k : ℕ) :
    nthPrimorial (k + 1) = primorial (Nat.nth Nat.Prime k) := by
  rw [primorial_eq_prod_primesLE]
  have himage : Nat.primesLE (Nat.nth Nat.Prime k) =
      (Finset.range (k + 1)).image (Nat.nth Nat.Prime) := by
    ext p
    constructor
    · intro hp
      have hpprime : p.Prime := Nat.prime_of_mem_primesLE hp
      have hple : p ≤ Nat.nth Nat.Prime k := Nat.le_of_mem_primesLE hp
      have hi : Nat.primeCounting' p ≤ k :=
        (Nat.monotone_primeCounting' hple).trans_eq (Nat.primeCounting'_nth_eq k)
      refine Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [Nat.primeCounting'] using hi))
      · exact Nat.nth_count hpprime
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      refine Nat.mem_primesLE.mpr ⟨?_, Nat.prime_nth_prime i⟩
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (Finset.range (k + 1)) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn
  rw [himage, Finset.prod_image hinj, nthPrimorial]

/-- **THEOREM**. Level `k + 1` of the primorial tree is the level-`k` clock times the next prime
circle. -/
def primorialTree_succ (k : ℕ) :
    ZMod (nthPrimorial (k + 1)) ≃+* ZMod (nthPrimorial k) × ZMod (Nat.nth Nat.Prime k) := by
  rw [nthPrimorial_succ]
  exact ZMod.chineseRemainder (nthPrimorial_coprime_next k)

/-- **THEOREM**. The number of branches at level `k` of the primorial tree is the `k`-th primorial. -/
theorem primorialTree_card (k : ℕ) :
    Nat.card (ZMod (nthPrimorial k)) = nthPrimorial k :=
  Nat.card_zmod _

/-- **THEOREM**. `1` is the origin of the prime lattice: its valuation is zero at every prime. -/
theorem one_padicValRat (p : ℕ) : padicValRat p (1 : ℚ) = 0 :=
  padicValRat.one

/-- **THEOREM**. The clock of `1` is a single point. -/
theorem zmod_one_single_point (x : ZMod 1) : x = 0 :=
  Subsingleton.elim x 0

/-- **THEOREM**. For every `n ≥ 1`, `1` generates `ZMod n` as an additive group. -/
theorem one_zmultiples_top {n : ℕ} (hn : 0 < n) :
    AddSubgroup.zmultiples (1 : ZMod n) = ⊤ := by
  cases n with
  | zero => exact absurd rfl (ne_of_lt hn)
  | succ _ =>
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    simp

/-- **THEOREM**. For every `n ≥ 1`, `-1` generates `ZMod n` as an additive group. -/
theorem neg_one_zmultiples_top {n : ℕ} (hn : 0 < n) :
    AddSubgroup.zmultiples (-1 : ZMod n) = ⊤ := by
  have hsame : AddSubgroup.zmultiples (-1 : ZMod n) = AddSubgroup.zmultiples (1 : ZMod n) := by
    ext x
    simp only [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [neg_zsmul, ← zsmul_neg]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      rw [neg_zsmul, zsmul_neg, neg_neg]
      exact hk
  rw [hsame]
  exact one_zmultiples_top hn

/-- **THEOREM**. An integer generates `ZMod n` for every `n ≥ 1` if and only if it is `1` or `-1`. -/
theorem generates_every_zmod_iff (a : ℤ) :
    (∀ n : ℕ, 0 < n → AddSubgroup.zmultiples (a : ZMod n) = ⊤) ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro hgen
    by_cases h1 : a.natAbs = 1
    · exact Int.isUnit_iff.mp (Int.isUnit_iff_natAbs_eq.mpr h1)
    · exfalso
      obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd h1
      have hdivZ : (p : ℤ) ∣ a := by
        have habs : (p : ℤ) ∣ (a.natAbs : ℤ) := Int.natCast_dvd.mpr hdiv
        rcases Int.natAbs_eq a with hpos | hneg
        · rw [hpos]
          exact habs
        · rw [hneg]
          exact dvd_neg.mpr habs
      have hzero : (a : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hdivZ
      have hone : (1 : ZMod p) ∈ AddSubgroup.zmultiples (a : ZMod p) := by
        simp [hgen p hp.pos]
      rw [AddSubgroup.mem_zmultiples_iff] at hone
      obtain ⟨k, hk⟩ := hone
      rw [hzero, smul_zero] at hk
      have hdv : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by
        rw [Nat.cast_one]
        exact hk.symm)
      exact hp.ne_one (Nat.dvd_one.mp hdv)
  · rintro (rfl | rfl) n hn
    · simp [Int.cast_one, one_zmultiples_top hn]
    · simp [Int.cast_neg, Int.cast_one, neg_one_zmultiples_top hn]

/-- **THEOREM**. Every nontrivial absolute value on `ℚ` is equivalent to the real absolute value
or to exactly one `p`-adic absolute value. -/
theorem absoluteValue_real_or_padic (f : AbsoluteValue ℚ ℝ) (hf : f.IsNontrivial) :
    f ≈ Rat.AbsoluteValue.real ∨
      ∃! p : ℕ, ∃ _ : Fact p.Prime, f ≈ Rat.AbsoluteValue.padic p :=
  Rat.AbsoluteValue.equiv_real_or_padic f hf

/-- **THEOREM**. The real place is not a `p`-adic place. -/
theorem real_not_equiv_padic (p : ℕ) [Fact p.Prime] :
    ¬Rat.AbsoluteValue.real ≈ Rat.AbsoluteValue.padic p :=
  Rat.AbsoluteValue.not_real_isEquiv_padic p

end

end Unification.AlignmentPoints
