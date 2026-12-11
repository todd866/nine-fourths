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
# Integrality at every prime and residue classes

Among rational numbers, the integers are exactly those with nonnegative valuation at every prime.
This includes zero under the convention `padicValRat p 0 = 0`. For any finite set of primes,
there exists a prime outside the set whose reciprocal passes all the tests in the set
but has valuation `-1` at that prime.

If `Nat.Coprime a n`, multiplication by `a` is a bijection of `ZMod n`. For coprime moduli
`m` and `n`, the Chinese remainder equivalence gives `ZMod (m * n) ≃+* ZMod m × ZMod n`.
There are `nthPrimorial k` residue classes modulo the product of the first `k` primes.
At the next level the residue ring splits as the product of this ring and the next prime's
residue ring.

The integers `1` and `-1` each generate the additive group of `ZMod n` for every positive `n`.
They are the only integers with this property. The module also restates Mathlib's classification
of nontrivial absolute values on `ℚ` up to equivalence.

**Background.** Two related topics are the compact solenoid `(ℝ × Ẑ)/ℤ` and the density
of the integer multiples of `1` in the profinite integers. Both lie outside this module.
-/

public section

namespace Unification.AlignmentPoints

noncomputable section

open Finset

/-- **DEFINITION**. A rational lies on the integer line when it is the cast of an integer. -/
def IsInteger (q : ℚ) : Prop :=
  ∃ z : ℤ, (z : ℚ) = q

/-- `q` has nonnegative `padicValRat` at every prime. -/
def AllPlacesIntegral (q : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q

/-- Zero is an integer. -/
theorem zero_isInteger : IsInteger 0 :=
  ⟨0, rfl⟩

/-- For every `p : ℕ`, `padicValRat p (0 : ℚ) = 0` by convention. -/
theorem padicValRat_zero (p : ℕ) : padicValRat p (0 : ℚ) = 0 :=
  padicValRat.zero

/-- A rational is an integer exactly when its valuation is nonnegative at every prime,
including the case `q = 0`. -/
theorem isInteger_iff_forall_padicValRat_nonneg {q : ℚ} :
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
    exact ⟨q.num, (Rat.den_eq_one_iff q).mp hden⟩

/-- The integrality criterion for a nonzero rational. -/
@[deprecated isInteger_iff_forall_padicValRat_nonneg +typeChanged (since := "2026-12-11")]
theorem isInteger_iff_allPlacesIntegral {q : ℚ} :
    (hq : q ≠ 0) → (IsInteger q ↔ AllPlacesIntegral q) :=
  fun _ => isInteger_iff_forall_padicValRat_nonneg

/-- For a finite set `S` of primes, there exists a prime `r ∉ S` whose reciprocal has
nonnegative valuation at every member of `S` and valuation `-1` at `r`. -/
theorem exists_prime_reciprocal_integral_on (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∉ S ∧ padicValRat r (1 / (r : ℚ)) = -1 ∧
      ∀ p ∈ S, 0 ≤ padicValRat p (1 / (r : ℚ)) := by
  obtain ⟨r, hrle, hr⟩ := Nat.exists_infinite_primes (∑ p ∈ S, p + 2)
  have hrnotin : r ∉ S := by
    intro hrS
    have hrsum : r ≤ ∑ p ∈ S, p :=
      single_le_sum (f := fun p : ℕ => p) (fun _ _ => Nat.zero_le _) hrS
    omega
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have hvalr : padicValRat r (1 / (r : ℚ)) = -1 := by
    have : Fact r.Prime := ⟨hr⟩
    rw [padicValRat.div (q := (1 : ℚ)) (r := (r : ℚ)) one_ne_zero hr0, padicValRat.one,
      padicValRat.self hr.one_lt]
    omega
  refine ⟨r, hr, hrnotin, hvalr, ?_⟩
  intro p hpS
  have hp : p.Prime := hS p hpS
  have hne : p ≠ r := by
    intro hpr
    exact hrnotin (hpr ▸ hpS)
  have : Fact p.Prime := ⟨hp⟩
  have hmul : multiplicity p r = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdiv =>
      hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp hdiv)
  rw [padicValRat.div one_ne_zero hr0, padicValRat.one,
    padicValRat.of_nat, hmul]
  omega

/-- For a finite set `S` of primes, there exists a noninteger rational with nonnegative
valuation at every member of `S`. -/
theorem exists_noninteger_integral_on (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ q : ℚ, ¬IsInteger q ∧ ∀ p ∈ S, 0 ≤ padicValRat p q := by
  obtain ⟨r, hr, _, hval, hSval⟩ := exists_prime_reciprocal_integral_on S hS
  refine ⟨1 / (r : ℚ), ?_, hSval⟩
  intro hint
  have hle := isInteger_iff_forall_padicValRat_nonneg.mp hint r hr
  omega

/-- If `Nat.Coprime a n`, multiplication by `a` is a bijection of `ZMod n`.
In particular, this holds when `a` is prime and does not divide `n`. -/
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

/-- The prime of index `k` is coprime to the product of the first `k` primes. -/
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

/-- The product of the first `k + 1` primes equals Mathlib’s `primorial`
evaluated at the prime of zero-based index `k`. -/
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

/-- There are `nthPrimorial k` residue classes modulo the product of the first `k` primes. -/
theorem card_zmod_nthPrimorial (k : ℕ) :
    Nat.card (ZMod (nthPrimorial k)) = nthPrimorial k :=
  Nat.card_zmod _

@[deprecated card_zmod_nthPrimorial (since := "2026-12-11")]
alias primorialTree_card := card_zmod_nthPrimorial

/-- For every `p : ℕ`, `padicValRat p (1 : ℚ) = 0`. -/
theorem one_padicValRat (p : ℕ) : padicValRat p (1 : ℚ) = 0 :=
  padicValRat.one

/-- Every element of `ZMod 1` equals zero. -/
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

/-- For every prime `p`, the real absolute value on `ℚ` is inequivalent to the
`p`-adic absolute value. -/
theorem real_not_equiv_padic (p : ℕ) [Fact p.Prime] :
    ¬Rat.AbsoluteValue.real ≈ Rat.AbsoluteValue.padic p :=
  Rat.AbsoluteValue.not_real_isEquiv_padic p

end

end Unification.AlignmentPoints

#print axioms Unification.AlignmentPoints.isInteger_iff_forall_padicValRat_nonneg
#print axioms Unification.AlignmentPoints.exists_prime_reciprocal_integral_on
#print axioms Unification.AlignmentPoints.exists_noninteger_integral_on
#print axioms Unification.AlignmentPoints.card_zmod_nthPrimorial
