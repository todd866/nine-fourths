import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Unification.Primes

/-!
# Gaps between prime-clock combination tones

**Reading.** The rational independence used in the prime-clock application of Kronecker's
theorem rules out exact cancellation for a nonzero integer exponent vector. The bound here
quantifies dephasing in terms of the primes and the integer exponent heights.

**Reading (semilocal Weil positivity).** In the Connes–Consani setting, a uniform positivity
margin would have to aggregate estimates over the contributing clocks. This is an estimate
for a fixed finite set of primes. Uniformity in the set of places remains open in this approach.
-/

namespace Unification.PrimeClockGap

open Primes
open scoped BigOperators

private theorem inv_mul_le_abs_log_sub {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    ((u : ℝ) * v)⁻¹ ≤ |Real.log u - Real.log v| := by
  have ordered {x y : ℕ} (hy : 0 < y) (hyx : y < x) :
      ((x : ℝ) * y)⁻¹ ≤ Real.log x - Real.log y := by
    have hx : (0 : ℝ) < x := Nat.cast_pos.mpr (hy.trans hyx)
    have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
    have hy₁ : (1 : ℝ) ≤ y := by exact_mod_cast hy
    have hgap : (y : ℝ) + 1 ≤ x := by exact_mod_cast (Nat.succ_le_of_lt hyx)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy' hx)
    rw [Real.log_div hy'.ne' hx.ne'] at hlog
    calc
      ((x : ℝ) * y)⁻¹ ≤ (x : ℝ)⁻¹ :=
        inv_anti₀ hx (le_mul_of_one_le_right hx.le hy₁)
      _ ≤ 1 - (y : ℝ) / x := by
        rw [← one_div, le_sub_iff_add_le, ← add_div, div_le_one hx, add_comm]
        exact hgap
      _ ≤ Real.log x - Real.log y := by linarith
  rcases lt_or_gt_of_ne hne with huv | hvu
  · rw [mul_comm, abs_sub_comm]
    exact (ordered hu huv).trans (le_abs_self _)
  · exact (ordered hv hvu).trans (le_abs_self _)

/-- Distinct prime powers cannot cancel in a nonzero integer combination of prime
logarithms. The reciprocal product of the absolute prime powers is a lower bound. -/
theorem abs_sum_int_mul_log_prime_ge {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a : Fin k → ℤ) (ha : a ≠ 0) :
    (∏ i, (p i : ℝ) ^ (a i).natAbs)⁻¹ ≤ |∑ i, (a i : ℝ) * Real.log (p i)| := by
  classical
  let prime (i : Fin k) : Nat.Primes := ⟨p i, hp i⟩
  have hprime : Function.Injective prime := fun _ _ h => hinj (congrArg Subtype.val h)
  let exponents (e : Fin k → ℕ) : PrimeSpace := ∑ i, Finsupp.single (prime i) (e i)
  have coord (e : Fin k → ℕ) (i : Fin k) : exponents e (prime i) = e i := by
    simp [exponents, Finset.sum_apply', Finsupp.single_apply, hprime.eq_iff]
  let positive (i : Fin k) := (a i).toNat
  let negative (i : Fin k) := (-a i).toNat
  have split (i : Fin k) : a i = (positive i : ℤ) - (negative i : ℤ) :=
    (Int.toNat_sub_toNat_neg (a i)).symm
  let u := ofPrimeFinsupp (exponents positive)
  let v := ofPrimeFinsupp (exponents negative)
  have huv : (u : ℕ) ≠ (v : ℕ) := by
    intro h
    have heq := ofPrimeFinsupp_injective (PNat.eq h)
    apply ha
    funext i
    have hcoord := congrArg (fun e : PrimeSpace => e (prime i)) heq
    change exponents positive (prime i) = exponents negative (prime i) at hcoord
    have he : positive i = negative i := by simpa only [coord] using hcoord
    change a i = 0
    simpa only [he, sub_self] using split i
  have product (e : Fin k → ℕ) :
      ((ofPrimeFinsupp (exponents e) : ℕ) : ℝ) = ∏ i, (p i : ℝ) ^ e i := by
    let reconstruct : Multiplicative PrimeSpace →* ℝ :=
      (Nat.castRingHom ℝ).toMonoidHom.comp
        (PNat.coeMonoidHom.comp primeFactorizationMulEquiv.symm.toMonoidHom)
    change reconstruct (Multiplicative.ofAdd (∑ i, Finsupp.single (prime i) (e i))) = _
    rw [ofAdd_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ => by
      change ((ofPrimeFinsupp (Finsupp.single (prime i) (e i)) : ℕ) : ℝ) = _
      rw [ofPrimeFinsupp_single, Nat.cast_pow]
  have energy (e : Fin k → ℕ) :
      Real.log (ofPrimeFinsupp (exponents e) : ℕ) = ∑ i, (e i : ℝ) * Real.log (p i) := by
    let energyHom : PrimeSpace →+ ℝ := {
      toFun := gasEnergy
      map_zero' := gasEnergy_zero
      map_add' := gasEnergy_add }
    calc
      Real.log (ofPrimeFinsupp (exponents e) : ℕ) = gasEnergy (exponents e) := by
        rw [← gasEnergy_factorization, primeFactorization_ofPrimeFinsupp]
      _ = _ := by
        change energyHom (∑ i, Finsupp.single (prime i) (e i)) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => gasEnergy_single (prime i) (e i)
  have hproduct : ((u : ℕ) : ℝ) * (v : ℕ) = ∏ i, (p i : ℝ) ^ (a i).natAbs := by
    change ((ofPrimeFinsupp (exponents positive) : ℕ) : ℝ) *
      ((ofPrimeFinsupp (exponents negative) : ℕ) : ℝ) = _
    rw [product, product, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Int.toNat_add_toNat_neg_eq_natAbs]
  have hsum : Real.log (u : ℕ) - Real.log (v : ℕ) =
      ∑ i, (a i : ℝ) * Real.log (p i) := by
    change Real.log (ofPrimeFinsupp (exponents positive) : ℕ) -
      Real.log (ofPrimeFinsupp (exponents negative) : ℕ) = _
    rw [energy, energy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : (a i : ℝ) = (positive i : ℝ) - (negative i : ℝ) := by exact_mod_cast split i
    rw [hcast, sub_mul]
  rw [← hproduct, ← hsum]
  exact inv_mul_le_abs_log_sub u.pos v.pos huv

/-- Angular frequency of an integer combination of the prime clocks. -/
noncomputable def combinationFrequency {k : ℕ} (p : Fin k → ℕ) (a : Fin k → ℤ) : ℝ :=
  ∑ i, (a i : ℝ) * Real.log (p i)

/-- Two distinct combinations of height at most `H` have a frequency gap at least
the reciprocal of the product of the selected primes to power `2 * H`. -/
theorem frequency_gap_of_height {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a b : Fin k → ℤ) (hab : a ≠ b) (H : ℕ)
    (ha : ∀ i, (a i).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H) :
    (∏ i, (p i : ℝ) ^ (2 * H))⁻¹ ≤ |combinationFrequency p a - combinationFrequency p b| := by
  have hbase (i : Fin k) : (1 : ℝ) ≤ p i := by exact_mod_cast (hp i).one_lt.le
  have hprod : (∏ i, (p i : ℝ) ^ (a i - b i).natAbs) ≤ ∏ i, (p i : ℝ) ^ (2 * H) := by
    refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (hbase i)) _) ?_
    intro i _
    apply pow_le_pow_right₀ (hbase i)
    calc
      (a i - b i).natAbs ≤ (a i).natAbs + (b i).natAbs := Int.natAbs_sub_le _ _
      _ ≤ 2 * H := by simpa only [two_mul] using Nat.add_le_add (ha i) (hb i)
  have hpos : 0 < ∏ i, (p i : ℝ) ^ (a i - b i).natAbs :=
    Finset.prod_pos fun i _ => pow_pos (zero_lt_one.trans_le (hbase i)) _
  have hgap := abs_sum_int_mul_log_prime_ge p hp hinj (a - b) (sub_ne_zero.mpr hab)
  apply (inv_anti₀ hpos hprod).trans
  simpa only [combinationFrequency, ← Finset.sum_sub_distrib, Pi.sub_apply, Int.cast_sub,
    sub_mul] using hgap

/-- By time `2π * ∏ i, p i ^ (2 * H)`, the absolute difference of the unwrapped
phases of two combinations of height at most `H` has reached at least one full turn. -/
theorem phase_gap_time {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a b : Fin k → ℤ) (hab : a ≠ b) (H : ℕ)
    (ha : ∀ i, (a i).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H) {t : ℝ}
    (ht : 2 * Real.pi * (∏ i, (p i : ℝ) ^ (2 * H)) ≤ t) :
    2 * Real.pi ≤ |t * combinationFrequency p a - t * combinationFrequency p b| := by
  let D : ℝ := ∏ i, (p i : ℝ) ^ (2 * H)
  have hD : 0 < D := Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hp i).pos) _
  have hturn : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have ht₀ : 0 ≤ t := (mul_pos hturn hD).le.trans ht
  have hgap : D⁻¹ ≤ |combinationFrequency p a - combinationFrequency p b| :=
    frequency_gap_of_height p hp hinj a b hab H ha hb
  rw [← mul_sub, abs_mul, abs_of_nonneg ht₀]
  calc
    2 * Real.pi = (2 * Real.pi * D) * D⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]
    _ ≤ t * D⁻¹ := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr hD.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap ht₀

/-- A simultaneous return within `ε` radians must respect a logarithmic lower bound
on its time, for any selected pair with at least one nonzero winding. At
sufficiently small tolerance, the winding condition excludes times near zero. -/
theorem near_return_lower_bound {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (m : Fin k → ℤ)
    (hreturn : ∀ i, |t * Real.log (p i) - 2 * Real.pi * (m i : ℝ)| ≤ ε)
    {i j : Fin k} (hij : i ≠ j) (hm : m i ≠ 0 ∨ m j ≠ 0) :
    let P := Real.log (p i)
    let Q := Real.log (p j)
    (2 * Real.pi * Real.log (2 * Real.pi / (ε * (P + Q))) - ε * (P + Q)) /
      (2 * P * Q) ≤ t := by
  dsimp only
  set P := Real.log (p i)
  set Q := Real.log (p j)
  have hp₀ : (0 : ℝ) < p i := Nat.cast_pos.mpr (hp i).pos
  have hq₀ : (0 : ℝ) < p j := Nat.cast_pos.mpr (hp j).pos
  have hP : 0 < P := modeEnergy_pos ⟨p i, hp i⟩
  have hQ : 0 < Q := modeEnergy_pos ⟨p j, hp j⟩
  have hturn : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have htol : 0 < ε * (P + Q) := mul_pos hε (add_pos hP hQ)
  let primes : Fin 2 → ℕ := ![p i, p j]
  let coeff : Fin 2 → ℤ := ![m j, -m i]
  have hprimes (n : Fin 2) : (primes n).Prime := by
    fin_cases n <;> simp [primes, hp]
  have hinj' : Function.Injective primes := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [primes, hinj.eq_iff]
  have hcoeff : coeff ≠ 0 := by
    intro h
    have hj₀ : m j = 0 := by simpa [coeff] using congrFun h (0 : Fin 2)
    have hi₀ : m i = 0 := by simpa [coeff] using congrFun h (1 : Fin 2)
    exact hm.elim (fun hn => hn hi₀) (fun hn => hn hj₀)
  let D : ℝ := (p i : ℝ) ^ (m j).natAbs * (p j : ℝ) ^ (m i).natAbs
  have hD : 0 < D := mul_pos (pow_pos hp₀ _) (pow_pos hq₀ _)
  have hgap : D⁻¹ ≤ |(m j : ℝ) * P - (m i : ℝ) * Q| := by
    simpa [D, primes, coeff, Fin.prod_univ_two, Fin.sum_univ_two, sub_eq_add_neg, P, Q] using
      abs_sum_int_mul_log_prime_ge primes hprimes hinj' coeff hcoeff
  let ei := t * P - 2 * Real.pi * (m i : ℝ)
  let ej := t * Q - 2 * Real.pi * (m j : ℝ)
  have hcancel : (2 * Real.pi) * ((m j : ℝ) * P - (m i : ℝ) * Q) = Q * ei - P * ej := by
    dsimp [ei, ej]
    ring
  have hcross : (2 * Real.pi) * |(m j : ℝ) * P - (m i : ℝ) * Q| ≤ ε * (P + Q) := calc
    _ = |Q * ei - P * ej| := by rw [← hcancel, abs_mul, abs_of_pos hturn]
    _ ≤ |Q * ei| + |P * ej| := by simpa using abs_sub_le (Q * ei) 0 (P * ej)
    _ ≤ Q * ε + P * ε := by
      rw [abs_mul, abs_mul, abs_of_pos hQ, abs_of_pos hP]
      exact add_le_add (mul_le_mul_of_nonneg_left (hreturn i) hQ.le)
        (mul_le_mul_of_nonneg_left (hreturn j) hP.le)
    _ = ε * (P + Q) := by ring
  have hlo : 2 * Real.pi / (ε * (P + Q)) ≤ D := by
    apply (div_le_iff₀ htol).mpr
    have hdiv : 2 * Real.pi / D ≤ ε * (P + Q) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hgap hturn.le).trans hcross
    exact (div_le_iff₀' hD).mp hdiv
  have hlogD : Real.log D = ((m j).natAbs : ℝ) * P + ((m i).natAbs : ℝ) * Q := by
    dsimp [D]
    rw [Real.log_mul (pow_ne_zero _ hp₀.ne') (pow_ne_zero _ hq₀.ne'), Real.log_pow, Real.log_pow]
  have hlog := mul_le_mul_of_nonneg_left
    ((Real.log_le_log_iff (div_pos hturn htol) hD).mpr hlo) hturn.le
  rw [hlogD] at hlog
  have height (x : ℝ) (hx : 0 < x) (z : ℤ) (hz : |t * x - 2 * Real.pi * (z : ℝ)| ≤ ε) :
      (2 * Real.pi) * (z.natAbs : ℝ) ≤ t * x + ε := calc
    _ = |(2 * Real.pi) * (z : ℝ)| := by rw [abs_mul, abs_of_pos hturn, Nat.cast_natAbs, Int.cast_abs]
    _ = |t * x - (t * x - 2 * Real.pi * (z : ℝ))| := by rw [sub_sub_cancel]
    _ ≤ |t * x| + |t * x - 2 * Real.pi * (z : ℝ)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (t * x) 0 (t * x - 2 * Real.pi * (z : ℝ))
    _ ≤ _ := by
      rw [abs_of_pos (mul_pos ht hx)]
      exact add_le_add_right hz _
  have hi := mul_le_mul_of_nonneg_left (height P hP (m i) (hreturn i)) hQ.le
  have hj := mul_le_mul_of_nonneg_left (height Q hQ (m j) (hreturn j)) hP.le
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hP) hQ)).mpr
  linear_combination hlog + hi + hj

#print axioms abs_sum_int_mul_log_prime_ge
#print axioms frequency_gap_of_height
#print axioms phase_gap_time
#print axioms near_return_lower_bound

end Unification.PrimeClockGap
