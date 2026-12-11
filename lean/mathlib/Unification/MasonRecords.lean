import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Size against record clocks: polynomial abc holds exactly, integer abc needs its epsilon

A size is a degree over a field and a magnitude over the integers. A record clock is one distinct
prime factor: one distinct root of a polynomial, one prime divisor of an integer. Both are counted
by the degree of a radical.

**THEOREM**. Over a field of characteristic zero, for nonzero coprime `a, b, c` with
`a + b + c = 0` that are not all constant, `max (deg a) (deg b) (deg c) + 1 ≤ deg (rad (a b c))`
(`poly_size_le_records`). This restates Mathlib's `Polynomial.abc`, the Mason (1984) and
Stothers (1981) theorem. Over an algebraically closed field the clocks can be read as a count:
the degree of a radical is the number of distinct roots (`natDegree_radical_eq_card_roots`), so
the largest degree is less than the number of distinct roots of `a b c`
(`poly_size_le_distinct_roots`). Three coprime cubes that close a triad are constant
(`poly_cube_triads_are_constant`).

Over the integers, put `c k = 3 ^ 2 ^ k`, `a = 1` and `b k = c k - 1`. For `1 ≤ k`,
`2 ^ (k + 2)` divides `b k` (`two_pow_succ_succ_dvd_abcB`), so
`rad (a * b k * c k) ≤ 3 * b k / 2 ^ (k + 1)` (`int_radical_le`) and
`c k / rad (a * b k * c k) ≥ 2 ^ (k + 1) / 3` (`int_ratio_lower_bound`), which grows without bound
(`int_ratio_tendsto_atTop`). So no constant `K` gives `c ≤ K * rad (a * b * c)` for all coprime
triples (`int_abc_needs_epsilon`). Stated through exponents (`PolyRecordBound`, `IntRecordBound`):
polynomials have a record bound with exponent `1` and none with any exponent below `1`, while
integers have none with any exponent at most `1` (`records_vs_size_contrast`).

**BRIDGE**. Mason (1984) and Stothers (1981) proved the polynomial statement, used here as
Mathlib's `Polynomial.abc` from `Mathlib.NumberTheory.FLT.MasonStothers`. Masser (1985) and
Oesterlé (1985) conjectured the integer statement: for every `ε > 0` there is a `K` with
`c ≤ K * rad (a b c) ^ (1 + ε)` for coprime `a + b = c` with `c > 0`; it is open here and nothing
in this file depends on it. Alpöge announced an explicit effective form on 7 Dec 2026, stated as
`c ≤ tower 3 (12n + 90) · rad (abc) ^ (1 + 1 / (n + 1))`. That is an unverified announcement: this
file has not checked it, neither the statement nor the proof, and no theorem here uses it. What is
proved is only that exponent `1` fails over the integers.

**THESIS**. Size registered in the whole is paid for in distinct prime clocks, exactly when the
clocks are finitely many per unit and only up to an epsilon when they are not.

## REPORT

The three requested statements are proved, with these deviations.

* "Not all constant" in `poly_size_le_records` is a hypothesis, not a conclusion: `1 + 1 + (-2) = 0`
  is a coprime triple of constants. It is stated as "one of `a`, `b`, `c` has nonzero degree".
* The brief's `2 ^ (k + 2) ∣ b k` is false at `k = 0`: `b 0 = 3 ^ 1 - 1 = 2`. It is proved for
  `1 ≤ k` (`two_pow_succ_succ_dvd_abcB`), and the later bounds carry that hypothesis. At `k = 0`
  the triple is `1, 2, 3` with `rad = 6` (`radical_abc_triple_zero`), so the radical bound would
  hold with equality but the ratio bound would fail: `3 / 6 < 2 ^ 1 / 3`. The limit
  `int_ratio_tendsto_atTop` is therefore read through the weaker floor `2 ^ k / 3`, which holds at
  every `k`.
* `rad (a * b k * c k) ≤ 3 * b k / 2 ^ (k + 1)` is stated in `ℝ` (`int_radical_le`). Its
  division-free core is `two_pow_mul_radical_dvd`: `2 ^ (k + 1) * rad (1 * b k * c k)` divides
  `3 * b k` in `ℤ`.
* "Any true bound must pay an exponent `1 + ε`" is proved only as the negative half: no exponent
  at most `1` works over the integers (`int_record_bound_not_le_one`,
  `int_record_bound_needs_positive_epsilon`). That some exponent `1 + ε` works is the abc
  conjecture and is not proved.
* `records_vs_size_contrast` packages the two sides as a conjunction of three statements. The
  polynomial side also shows exponent `1` cannot be lowered (`poly_record_bound_sharp`), over any
  field; a negative exponent is ruled out by the single clock `X` of the triple.
-/

namespace Unification.MasonRecords

open Polynomial UniqueFactorizationMonoid

open scoped BigOperators

noncomputable section

universe u

/-! ## Polynomials: size is bounded by the record clocks -/

/-- **THEOREM** (Mason, Stothers). For nonzero coprime `a, b, c` over a field of characteristic
zero with `a + b + c = 0`, not all of degree zero, the largest degree is less than the number of
distinct prime factors of `a * b * c`. Each distinct prime factor is one record clock. There is no
epsilon and no constant. -/
theorem poly_size_le_records {k : Type u} [Field k] [DecidableEq k] [CharZero k] {a b c : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) (hsum : a + b + c = 0)
    (hnc : a.natDegree ≠ 0 ∨ b.natDegree ≠ 0 ∨ c.natDegree ≠ 0) :
    max (natDegree a) (max (natDegree b) (natDegree c)) + 1 ≤ (radical (a * b * c)).natDegree := by
  rcases Polynomial.abc ha hb hc hab hsum with ⟨h1, h2, h3⟩ | ⟨da, db, dc⟩
  · have h1' : natDegree a + 1 ≤ (radical (a * b * c)).natDegree := h1
    have h2' : natDegree b + 1 ≤ (radical (a * b * c)).natDegree := h2
    have h3' : natDegree c + 1 ≤ (radical (a * b * c)).natDegree := h3
    clear h1 h2 h3
    omega
  · exact hnc.elim (fun h => absurd (derivative_eq_zero.1 da) h) fun h =>
      h.elim (fun h => absurd (derivative_eq_zero.1 db) h) fun h => absurd (derivative_eq_zero.1 dc) h

/-- **THEOREM**. The same bound for the form `a + b = c` of the relation: the clocks do not change
when `c` is negated. -/
theorem poly_size_le_records_of_add_eq {k : Type u} [Field k] [DecidableEq k] [CharZero k]
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hsum : a + b = c) (hnc : a.natDegree ≠ 0 ∨ b.natDegree ≠ 0 ∨ c.natDegree ≠ 0) :
    max (natDegree a) (max (natDegree b) (natDegree c)) + 1 ≤ (radical (a * b * c)).natDegree := by
  have hc' : -c ≠ 0 := neg_ne_zero.mpr hc
  have h := poly_size_le_records ha hb hc' hab
    (by rw [add_eq_zero_iff_eq_neg]; simpa using hsum) (by simpa using hnc)
  have hneg : a * b * -c = -(a * b * c) := by ring
  rw [hneg, UniqueFactorizationDomain.radical_neg] at h
  simpa using h

/-- **THEOREM**. Over an algebraically closed field the record clocks of a nonzero polynomial are
its distinct roots: the degree of the radical is the number of distinct roots. -/
theorem natDegree_radical_eq_card_roots {k : Type u} [Field k] [DecidableEq k] [IsAlgClosed k]
    {p : k[X]} (hp : p ≠ 0) :
    (radical p).natDegree = p.roots.toFinset.card := by
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hfac : C p.leadingCoeff * ∏ r ∈ p.roots.toFinset, (X - C r) ^ rootMultiplicity r p = p := by
    rw [← prod_multiset_root_eq_finset_root]
    exact C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hunit : IsUnit (C p.leadingCoeff) := isUnit_C.mpr (leadingCoeff_ne_zero.mpr hp).isUnit
  have hpair : (p.roots.toFinset : Set k).Pairwise
      (Function.onFun IsRelPrime fun r => (X - C r) ^ rootMultiplicity r p) := by
    intro x hx y hy hxy
    have h : IsCoprime (X - C x) (X - C y) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne hxy).isUnit
    exact h.pow_left.pow_right.isRelPrime
  have hlin : ∀ r ∈ p.roots.toFinset,
      radical ((X - C r) ^ rootMultiplicity r p) = X - C r := by
    intro r hr
    have hroot := (mem_roots hp).mp (Multiset.mem_toFinset.mp hr)
    rw [radical_pow _ ((rootMultiplicity_pos hp).2 hroot).ne', radical_of_prime (prime_X_sub_C r),
      Monic.normalize_eq_self (monic_X_sub_C r)]
  have hprod : radical p = ∏ r ∈ p.roots.toFinset, (X - C r) := by
    rw [← congrArg (fun q : k[X] => radical q) hfac, radical_mul_of_isUnit_left hunit,
      radical_prod _ hpair]
    exact Finset.prod_congr rfl hlin
  rw [hprod, natDegree_prod _ (fun r => X - C r) (fun r _ => X_sub_C_ne_zero r)]
  simp

/-- **THEOREM**. Mason–Stothers counted in record clocks over an algebraically closed field: the
largest degree is less than the number of distinct roots of `a * b * c`. -/
theorem poly_size_le_distinct_roots {k : Type u} [Field k] [DecidableEq k] [CharZero k]
    [IsAlgClosed k] {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (hsum : a + b + c = 0) (hnc : a.natDegree ≠ 0 ∨ b.natDegree ≠ 0 ∨ c.natDegree ≠ 0) :
    max (natDegree a) (max (natDegree b) (natDegree c)) + 1 ≤ (a * b * c).roots.toFinset.card := by
  rw [← natDegree_radical_eq_card_roots (mul_ne_zero (mul_ne_zero ha hb) hc)]
  exact poly_size_le_records ha hb hc hab hsum hnc

/-- **THEOREM**. Three coprime polynomials over a field of characteristic zero with
`a ^ 3 + b ^ 3 = c ^ 3` are all constant. This is Mathlib's `Polynomial.flt` at exponent `3`,
which is proved from Mason–Stothers by descent. -/
theorem poly_cube_triads_are_constant {k : Type u} [Field k] [DecidableEq k] [CharZero k]
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b)
    (h : a ^ 3 + b ^ 3 = c ^ 3) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  have h3 : (3 : k) ≠ 0 := by simp
  exact Polynomial.flt (by norm_num) h3 ha hb hc hab h

/-! ## Integers: `3 ^ (2 ^ k) - 1` has few prime clocks for its size -/

/-- **DEFINITION**. The large member of the triple: `abcC k = 3 ^ 2 ^ k`. -/
def abcC (k : ℕ) : ℤ := (3 : ℤ) ^ (2 ^ k)

/-- **DEFINITION**. The middle member of the triple: `abcB k = abcC k - 1`. -/
def abcB (k : ℕ) : ℤ := abcC k - 1

/-- **THEOREM**. `0 < abcC k`. -/
theorem abcC_pos (k : ℕ) : 0 < abcC k := by
  unfold abcC
  exact pow_pos (by decide) (2 ^ k)

/-- **THEOREM**. `3 ≤ abcC k`. -/
theorem three_le_abcC (k : ℕ) : 3 ≤ abcC k := by
  unfold abcC
  calc
    (3 : ℤ) = (3 : ℤ) ^ 1 := by ring
    _ ≤ (3 : ℤ) ^ (2 ^ k) := pow_le_pow_right₀ (by decide) (Nat.one_le_two_pow)

/-- **THEOREM**. `0 < abcB k`. -/
theorem abcB_pos (k : ℕ) : 0 < abcB k := by
  unfold abcB
  exact sub_pos.mpr (lt_of_lt_of_le (by decide) (three_le_abcC k))

/-- **THEOREM**. The induction step of the `2`-adic valuation: `3 ^ (2 ^ (k + 1)) - 1` splits as
`(3 ^ (2 ^ k) - 1) * (3 ^ (2 ^ k) + 1)`. -/
theorem three_pow_two_pow_succ_sub_one (k : ℕ) :
    3 ^ (2 ^ (k + 1)) - 1 = (3 ^ (2 ^ k) - 1) * (3 ^ (2 ^ k) + 1) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (n := 3 ^ (2 ^ k)) (Nat.one_le_pow _ _ (by decide))
  rw [Nat.pow_succ, Nat.pow_mul, ht]
  calc
    (1 + t) ^ 2 - 1 = 1 + t * 2 + t ^ 2 - 1 := by ring_nf
    _ = t * 2 + t ^ 2 := by
      rw [Nat.sub_eq_iff_eq_add (show 1 ≤ 1 + t * 2 + t ^ 2 by omega)]
      omega
    _ = (1 + t - 1) * (1 + t + 1) := by
      rw [Nat.add_sub_cancel_left]
      ring_nf

/-- **THEOREM**. `3 ^ m + 1` is even for `m ≠ 0`, because `3 ^ m` is odd. -/
theorem two_dvd_three_pow_add_one {m : ℕ} (hm : m ≠ 0) : 2 ∣ 3 ^ m + 1 := by
  obtain ⟨r, hr⟩ := (Nat.odd_pow_iff hm).mpr (by decide : Odd 3)
  exact ⟨r + 1, by rw [hr]; ring_nf⟩

/-- **THEOREM**. `2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1`, by induction on `k`. -/
theorem two_pow_add_three_dvd (k : ℕ) : 2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [three_pow_two_pow_succ_sub_one (k + 1), Nat.pow_succ]
    exact mul_dvd_mul ih (two_dvd_three_pow_add_one (pow_ne_zero (k + 1) two_ne_zero))

/-- **THEOREM**. `2 ^ (k + 2) ∣ b k` for `1 ≤ k`: the middle member carries `k + 2` factors of
`2` for its `k + 1` squarings. -/
theorem two_pow_succ_succ_dvd_abcB {k : ℕ} (hk : 0 < k) : (2 ^ (k + 2) : ℤ) ∣ abcB k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + j = j + 1 by omega]
  unfold abcB abcC
  have hp : ((3 ^ (2 ^ (j + 1)) : ℕ) : ℤ) = (3 : ℤ) ^ (2 ^ (j + 1)) := (Nat.cast_pow _ _).symm
  obtain ⟨q, hq⟩ := two_pow_add_three_dvd j
  have hq' : (((3 ^ (2 ^ (j + 1)) : ℕ) : ℤ) - 1) = ((2 ^ (j + 3) : ℕ) : ℤ) * (q : ℤ) := by
    have h1 : (((3 ^ (2 ^ (j + 1)) : ℕ) : ℤ) - 1) = ((3 ^ (2 ^ (j + 1)) - 1 : ℕ) : ℤ) := by
      have h2 := congrArg ((↑) : ℕ → ℤ) (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)) :
        3 ^ (2 ^ (j + 1)) - 1 + 1 = 3 ^ (2 ^ (j + 1)))
      push_cast at h2
      omega
    rw [h1, ← Nat.cast_mul, hq]
  refine ⟨q, ?_⟩
  rw [← hp, show j + 1 + 2 = j + 3 by omega]
  exact hq'

/-- **THEOREM**. `b k` and `c k` are coprime: `c k = b k + 1`. -/
theorem isCoprime_abcB_abcC (k : ℕ) : IsCoprime (abcB k) (abcC k) := by
  have h : IsCoprime (abcB k) (1 + abcB k * 1) :=
    IsCoprime.add_mul_left_right (x := abcB k) (y := 1) (z := 1) (isCoprime_one_right)
  simpa [abcB, mul_one, sub_add_cancel] using h

/-- **THEOREM**. `radical 2 = 2` in `ℤ`. -/
theorem radical_two_int : radical (2 : ℤ) = 2 := by
  rw [radical_of_prime Int.prime_two, Int.normalize_of_nonneg (by decide)]

/-- **THEOREM**. `radical 3 = 3` in `ℤ`. -/
theorem radical_three_int : radical (3 : ℤ) = 3 := by
  rw [radical_of_prime Int.prime_three, Int.normalize_of_nonneg (by decide)]

/-- **THEOREM**. The radical of the triple is `3` times the radical of `b k`. -/
theorem radical_abc_triple (k : ℕ) :
    radical ((1 : ℤ) * abcB k * abcC k) = 3 * radical (abcB k) := by
  simp only [one_mul, radical_mul (isCoprime_abcB_abcC k).isRelPrime]
  unfold abcC
  rw [radical_pow _ (pow_ne_zero _ (by decide)), radical_three_int, mul_comm]

/-- **THEOREM**. The first triple is `1, 2, 3`, with `6` record clocks. -/
theorem radical_abc_triple_zero : radical ((1 : ℤ) * abcB 0 * abcC 0) = 6 := by
  have hb : abcB 0 = 2 := by
    norm_num [abcB, abcC]
  rw [radical_abc_triple, hb, radical_two_int]
  norm_num

/-- **THEOREM**. The division-free form of the clock bound: `2 ^ (k + 1)` times the radical of the
triple divides `3 * b k` in `ℤ`. -/
theorem two_pow_mul_radical_dvd {k : ℕ} (hk : 0 < k) :
    (2 ^ (k + 1) : ℤ) * radical ((1 : ℤ) * abcB k * abcC k) ∣ 3 * abcB k := by
  obtain ⟨m, hm⟩ := two_pow_succ_succ_dvd_abcB hk
  have hpow : radical ((2 ^ (k + 2) : ℤ)) = 2 := by
    rw [radical_pow _ (by positivity), radical_two_int]
  have hrad : radical (abcB k) ∣ 2 * m := by
    rw [hm]
    refine (radical_mul_dvd).trans ?_
    exact mul_dvd_mul (dvd_of_eq hpow) radical_dvd_self
  have hmul : ((2 ^ (k + 1) : ℤ)) * (2 * m) = abcB k := by
    rw [hm]
    rw [pow_succ]
    ring
  refine dvd_trans (b := (2 ^ (k + 1) : ℤ) * (3 * (2 * m))) ?_ ?_
  · rw [radical_abc_triple]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ hrad)
  · exact dvd_of_eq (by rw [← hmul]; ring)

/-- **THEOREM**. The radical of the triple is at most `3 * b k / 2 ^ (k + 1)`. -/
theorem int_radical_le {k : ℕ} (hk : 0 < k) :
    ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) ≤
      3 * ((abcB k : ℤ) : ℝ) / (2 ^ (k + 1) : ℝ) := by
  have hd := Int.le_of_dvd (mul_pos (by decide) (abcB_pos k)) (two_pow_mul_radical_dvd hk)
  have hcast : (((2 ^ (k + 1) : ℤ) * radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) =
      (2 ^ (k + 1) : ℝ) * ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by push_cast; ring
  rw [le_div_iff₀ (pow_pos (by norm_num) (k + 1))]
  have hcast3 : ((3 * abcB k : ℤ) : ℝ) = 3 * ((abcB k : ℤ) : ℝ) := by push_cast; ring
  calc
    ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) * (2 ^ (k + 1) : ℝ) =
        (2 ^ (k + 1) : ℝ) * ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by ring
    _ = (((2 ^ (k + 1) : ℤ) * radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := hcast.symm
    _ ≤ ((3 * abcB k : ℤ) : ℝ) := by exact_mod_cast hd
    _ = 3 * ((abcB k : ℤ) : ℝ) := hcast3

/-- **THEOREM**. The size outruns the record clocks by `2 ^ (k + 1) / 3`:
`c k / rad (1 * b k * c k) ≥ 2 ^ (k + 1) / 3`. -/
theorem int_ratio_lower_bound {k : ℕ} (hk : 0 < k) :
    (2 ^ (k + 1) : ℝ) / 3 ≤
      ((abcC k : ℤ) : ℝ) / ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by
  have hR : 0 < ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by
    exact_mod_cast (Int.radical_pos _)
  have hB : ((abcB k : ℤ) : ℝ) = ((abcC k : ℤ) : ℝ) - 1 := by
    unfold abcB
    push_cast
    ring
  have hd := Int.le_of_dvd (mul_pos (by decide) (abcB_pos k)) (two_pow_mul_radical_dvd hk)
  have hle : (2 ^ (k + 1) : ℝ) * ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) ≤
      3 * (((abcC k : ℤ) : ℝ) - 1) := by
    have hcast : (((2 ^ (k + 1) : ℤ) * radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) =
        (2 ^ (k + 1) : ℝ) * ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by push_cast; ring
    have hcast3 : ((3 * abcB k : ℤ) : ℝ) = 3 * ((abcB k : ℤ) : ℝ) := by push_cast; ring
    rw [← hB, ← hcast3]
    exact_mod_cast hd
  have hc : (0 : ℝ) < ((abcC k : ℤ) : ℝ) := by exact_mod_cast (abcC_pos k)
  rw [le_div_iff₀ hR]
  nlinarith

/-- **THEOREM**. The ratio `c k / rad (1 * b k * c k)` tends to infinity: it is at least
`2 ^ k / 3` at every `k`. -/
theorem int_ratio_tendsto_atTop :
    Filter.Tendsto (fun k => ((abcC k : ℤ) : ℝ) / ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (f := fun k => (2 ^ k : ℝ) / 3) ?_ ?_
  · intro k
    by_cases hk : 0 < k
    · exact (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      (by norm_num)).trans (int_ratio_lower_bound hk)
    · simp only [not_lt, nonpos_iff_eq_zero] at hk
      subst hk
      rw [radical_abc_triple_zero]
      norm_num [abcC]
  · have hm := Filter.Tendsto.const_mul_atTop (r := (1 / 3 : ℝ)) (by norm_num)
      (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two)
    have heq : (fun k : ℕ => (2 ^ k : ℝ) / 3) = fun k => (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
      funext k
      ring
    rw [heq]
    exact hm

/-- **THEOREM**. No constant gives `c ≤ K * rad (a b c)` for all coprime triples with `a + b = c`
and `a, b, c > 0`. -/
theorem int_abc_needs_epsilon :
    ¬ ∃ K : ℝ, ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → IsCoprime a b → a + b = c →
      (c : ℝ) ≤ K * ((radical (a * b * c) : ℤ) : ℝ) := by
  rintro ⟨K, hK⟩
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop).mp
    ((tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two).eventually_ge_atTop (3 * K + 1))
  obtain ⟨k, hk, hKk⟩ : ∃ k : ℕ, 0 < k ∧ 3 * K < (2 ^ (k + 1) : ℝ) := by
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hN' := hN (N + 1) (Nat.le_add_right N 1)
    push_cast [pow_succ] at hN' ⊢
    have hn : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
    nlinarith
  have hmain := hK 1 (abcB k) (abcC k) (by decide) (abcB_pos k) (abcC_pos k) (isCoprime_one_left)
    (by unfold abcB; linarith [abcC_pos k])
  have hR : 0 < ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by
    exact_mod_cast (Int.radical_pos _)
  have hd := Int.le_of_dvd (mul_pos (by decide) (abcB_pos k)) (two_pow_mul_radical_dvd hk)
  have hle : (2 ^ (k + 1) : ℝ) * ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) ≤
      3 * (((abcC k : ℤ) : ℝ) - 1) := by
    have hcast : (((2 ^ (k + 1) : ℤ) * radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) =
        (2 ^ (k + 1) : ℝ) * ((radical ((1 : ℤ) * abcB k * abcC k) : ℤ) : ℝ) := by push_cast; ring
    have hcast3 : ((3 * abcB k : ℤ) : ℝ) = 3 * ((abcB k : ℤ) : ℝ) := by push_cast; ring
    have hB : ((abcB k : ℤ) : ℝ) = ((abcC k : ℤ) : ℝ) - 1 := by
      unfold abcB
      push_cast
      ring
    rw [← hB, ← hcast3]
    exact_mod_cast hd
  nlinarith

/-! ## The contrast, stated through exponents -/

/-- **DEFINITION**. A record bound with exponent `e` for polynomials over `k`: some positive `K`
bounds the size by `K` times the `e`-th power of the number of record clocks, for every coprime
triple with `a + b + c = 0`. -/
def PolyRecordBound (k : Type u) [Field k] [DecidableEq k] (e : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ a b c : k[X], a ≠ 0 → b ≠ 0 → c ≠ 0 → IsCoprime a b → a + b + c = 0 →
    (max (natDegree a) (max (natDegree b) (natDegree c)) : ℝ) ≤
      K * ((radical (a * b * c)).natDegree : ℝ) ^ e

/-- **DEFINITION**. A record bound with exponent `e` for integers: some positive `K` bounds `c` by
`K` times the `e`-th power of the number of record clocks, for every coprime triple of positive
integers with `a + b = c`. -/
def IntRecordBound (e : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℤ, 0 < a → 0 < b → 0 < c → IsCoprime a b → a + b = c →
    (c : ℝ) ≤ K * ((radical (a * b * c) : ℤ) : ℝ) ^ e

/-- **THEOREM**. Polynomials have a record bound with exponent `1` and constant `1`: the size is
at most the number of record clocks. -/
theorem poly_record_bound_one {k : Type u} [Field k] [DecidableEq k] [CharZero k] :
    PolyRecordBound k 1 := by
  refine ⟨1, one_pos, fun a b c ha hb hc hab hsum => ?_⟩
  have key : max (natDegree a) (max (natDegree b) (natDegree c)) ≤
      (radical (a * b * c)).natDegree := by
    by_cases h : max (natDegree a) (max (natDegree b) (natDegree c)) = 0
    · have h1 : a.natDegree = 0 := by omega
      have h2 : b.natDegree = 0 := by omega
      have h3 : c.natDegree = 0 := by omega
      simp [h1, h2, h3]
    · have hnc : a.natDegree ≠ 0 ∨ b.natDegree ≠ 0 ∨ c.natDegree ≠ 0 := by omega
      exact Nat.le_of_succ_le (poly_size_le_records ha hb hc hab hsum hnc)
  simp only [Real.rpow_one, one_mul]
  exact_mod_cast key

/-- **THEOREM**. Exponent `1` is sharp for polynomials over any field: no exponent below `1` gives
a record bound. The triple `X ^ n`, `-(X ^ n + 1)`, `1` has size `n`, at most `2n` record clocks
and at least one. For `0 ≤ e < 1` a bound would give `n ≤ 2 K n ^ e` for every `n`, while
`n = n ^ e · n ^ (1 - e)` with `n ^ (1 - e)` unbounded. For `e < 0` the one clock would give
`n ≤ K` for every `n`. -/
theorem poly_record_bound_sharp {k : Type u} [Field k] [DecidableEq k] {e : ℝ} (he : e < 1) :
    ¬ PolyRecordBound k e := by
  rintro ⟨K, hK0, hK⟩
  have htend := (tendsto_rpow_atTop (sub_pos.mpr he)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop).mp
    ((htend.eventually_ge_atTop (4 * K + 2)).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (K + 1)))
  have hnpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hB : 4 * K + 2 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - e) := (hN (N + 1) (Nat.le_add_right N 1)).1
  have hK1 : K + 1 ≤ ((N + 1 : ℕ) : ℝ) := (hN (N + 1) (Nat.le_add_right N 1)).2
  have hA : 0 < ((N + 1 : ℕ) : ℝ) ^ e := Real.rpow_pos_of_pos hnpos e
  have hprod : ((N + 1 : ℕ) : ℝ) ^ e * ((N + 1 : ℕ) : ℝ) ^ (1 - e) = ((N + 1 : ℕ) : ℝ) := by
    have h := Real.rpow_add hnpos e (1 - e)
    rw [show e + (1 - e) = 1 by ring, Real.rpow_one] at h
    exact h.symm
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : k[X], a = X ^ (N + 1) ∧ b = -(X ^ (N + 1) + (1 : k[X])) :=
    ⟨_, _, rfl, rfl⟩
  have hzero : b ≠ 0 := by
    rw [hb]
    intro h
    have := congrArg (fun q : k[X] => eval 0 q) h
    simp at this
  have hcop : IsCoprime a b := by
    rw [hb, ha]
    exact ⟨-1, -1, by ring⟩
  have hdeg' : b.natDegree ≤ N + 1 := by
    rw [hb, natDegree_neg]
    have h1 := natDegree_add_le (X ^ (N + 1)) (1 : k[X])
    rw [natDegree_one] at h1
    have h2 := natDegree_X_pow (R := k) (N + 1)
    omega
  have hbound := hK a b 1 (by rw [ha]; exact pow_ne_zero _ X_ne_zero) hzero one_ne_zero hcop
    (by rw [ha, hb]; ring)
  have hsize : ((N + 1 : ℕ) : ℝ) ≤
      K * (((radical (a * b * 1)).natDegree : ℕ) : ℝ) ^ e :=
    le_trans (le_trans (by rw [ha, natDegree_X_pow]) (le_max_left _ _)) hbound
  have hclock : (radical (a * b * 1)).natDegree ≤ 2 * (N + 1) := by
    calc
      _ ≤ (a * b * 1).natDegree := natDegree_radical_le
      _ ≤ (a * b).natDegree := by rw [mul_one]
      _ ≤ a.natDegree + b.natDegree := natDegree_mul_le
      _ ≤ 2 * (N + 1) := by
        rw [ha, natDegree_X_pow]
        omega
  have hclock' : (((radical (a * b * 1)).natDegree : ℕ) : ℝ) ≤
      2 * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hclock
  have hR1' : (1 : ℕ) ≤ (radical (a * b * 1)).natDegree := by
    have h1 : radical (a * b) = radical a * radical b := radical_mul hcop.isRelPrime
    have h2 : radical a = X := by
      rw [ha, radical_pow _ (Nat.succ_ne_zero N), radical_of_prime (M := k[X]) (prime_X)]
      exact (Polynomial.monic_X (R := k)).normalize_eq_self
    have hdeg : (radical (a * b * 1)).natDegree =
        (radical a).natDegree + (radical b).natDegree := by
      rw [mul_one, h1, natDegree_mul radical_ne_zero radical_ne_zero]
    rw [h2] at hdeg
    have h3 := natDegree_X (R := k)
    omega
  have hR1 : (1 : ℝ) ≤ (((radical (a * b * 1)).natDegree : ℕ) : ℝ) := by exact_mod_cast hR1'
  have hn1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  by_cases he0 : 0 ≤ e
  · -- nonnegative exponent: the clocks are at most `2n`, so `n ≤ 2 K n ^ e`
    have hmul : (2 * ((N + 1 : ℕ) : ℝ)) ^ e = (2 ^ e) * ((N + 1 : ℕ) : ℝ) ^ e :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    have hfinal : ((N + 1 : ℕ) : ℝ) ≤ 2 * (K * ((N + 1 : ℕ) : ℝ) ^ e) := by
      calc
        ((N + 1 : ℕ) : ℝ) ≤
            K * (((radical (a * b * 1)).natDegree : ℕ) : ℝ) ^ e := hsize
        _ ≤ K * (2 * ((N + 1 : ℕ) : ℝ)) ^ e :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hclock' he0) hK0.le
        _ = K * ((2 ^ e) * ((N + 1 : ℕ) : ℝ) ^ e) := by rw [hmul]
        _ ≤ K * (2 * ((N + 1 : ℕ) : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (by
                simpa using
                  Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he.le)
              hA.le)
            hK0.le
        _ = 2 * (K * ((N + 1 : ℕ) : ℝ) ^ e) := by ring
    have hAB : ((N + 1 : ℕ) : ℝ) ^ e * (4 * K + 2) ≤ ((N + 1 : ℕ) : ℝ) := by
      calc
        ((N + 1 : ℕ) : ℝ) ^ e * (4 * K + 2) ≤
            ((N + 1 : ℕ) : ℝ) ^ e * ((N + 1 : ℕ) : ℝ) ^ (1 - e) :=
              mul_le_mul_of_nonneg_left hB hA.le
        _ = ((N + 1 : ℕ) : ℝ) := hprod
    nlinarith
  · -- negative exponent: at least one clock, so the bound would give `n ≤ K`
    have he0' : e < 0 := lt_of_not_ge he0
    have hRe : (((radical (a * b * 1)).natDegree : ℕ) : ℝ) ^ e ≤ 1 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hR1 he0'.le) ?_
      rw [Real.rpow_zero]
    have hnK : ((N + 1 : ℕ) : ℝ) ≤ K := by
      have h1 : K * (((radical (a * b * 1)).natDegree : ℕ) : ℝ) ^ e ≤ K * 1 :=
        mul_le_mul_of_nonneg_left hRe hK0.le
      linarith
    linarith

/-- **THEOREM**. No constant gives `c ≤ K * rad (a b c)` for all coprime triples: exponent `1`
has no record bound over the integers. -/
theorem int_record_bound_one : ¬ IntRecordBound 1 := by
  rintro ⟨K, -, hK⟩
  refine int_abc_needs_epsilon ⟨K, fun a b c ha hb hc hab hsum => ?_⟩
  simpa using hK a b c ha hb hc hab hsum

/-- **THEOREM**. No exponent at most `1` gives a record bound over the integers: the radical is at
least `1`, so a lower exponent only weakens the bound. -/
theorem int_record_bound_not_le_one {e : ℝ} (he : e ≤ 1) : ¬ IntRecordBound e := by
  rintro ⟨K, hK0, hK⟩
  apply int_abc_needs_epsilon
  refine ⟨K, fun a b c ha hb hc hab hsum => ?_⟩
  have hc2 : (2 : ℤ) ≤ c := by linarith
  have habc : ((a * b * c).natAbs : ℤ) = a * b * c :=
    Int.natAbs_of_nonneg (mul_pos (mul_pos ha hb) hc).le
  have hc' : (2 : ℤ) ≤ a * b * c :=
    le_trans (by
      calc
        (2 : ℤ) = 2 * 1 * 1 := by ring
        _ ≤ c * a * b := by gcongr <;> linarith) (le_of_eq (by ring))
  have hz : 2 ≤ (a * b * c).natAbs := by omega
  have h2 : (2 : ℤ) ≤ radical (a * b * c) := Int.two_le_radical_iff.mpr hz
  have hR : (1 : ℝ) ≤ ((radical (a * b * c) : ℤ) : ℝ) := by
    have h2' : (2 : ℝ) ≤ ((radical (a * b * c) : ℤ) : ℝ) := by exact_mod_cast h2
    linarith
  calc
    (c : ℝ) ≤ K * ((radical (a * b * c) : ℤ) : ℝ) ^ e := hK a b c ha hb hc hab hsum
    _ ≤ K * ((radical (a * b * c) : ℤ) : ℝ) ^ 1 :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR he) hK0.le
    _ = K * ((radical (a * b * c) : ℤ) : ℝ) := by simp

/-- **THEOREM**. No exponent `1 + ε` with `ε ≤ 0` gives a record bound over the integers: a true
integer bound has to pay a positive epsilon. Whether one with `ε > 0` exists is the abc
conjecture, which is not proved here. -/
theorem int_record_bound_needs_positive_epsilon {ε : ℝ} (hε : ε ≤ 0) :
    ¬ IntRecordBound (1 + ε) :=
  int_record_bound_not_le_one (by linarith)

/-- **THEOREM**. Size against record clocks, both settings together. Polynomials: a record bound
holds with exponent `1` and fails for every exponent below `1`. Integers: a record bound fails
for every exponent at most `1`. -/
theorem records_vs_size_contrast {k : Type u} [Field k] [DecidableEq k] [CharZero k] :
    PolyRecordBound k 1 ∧ (∀ e < 1, ¬ PolyRecordBound k e) ∧ ∀ e ≤ 1, ¬ IntRecordBound e :=
  ⟨poly_record_bound_one, fun _ he => poly_record_bound_sharp he,
    fun _ he => int_record_bound_not_le_one he⟩

#print axioms poly_size_le_records
#print axioms poly_size_le_records_of_add_eq
#print axioms natDegree_radical_eq_card_roots
#print axioms poly_size_le_distinct_roots
#print axioms poly_cube_triads_are_constant
#print axioms two_pow_succ_succ_dvd_abcB
#print axioms two_pow_mul_radical_dvd
#print axioms int_radical_le
#print axioms int_ratio_lower_bound
#print axioms int_ratio_tendsto_atTop
#print axioms int_abc_needs_epsilon
#print axioms poly_record_bound_one
#print axioms poly_record_bound_sharp
#print axioms int_record_bound_one
#print axioms int_record_bound_not_le_one
#print axioms int_record_bound_needs_positive_epsilon
#print axioms records_vs_size_contrast

end

end Unification.MasonRecords
