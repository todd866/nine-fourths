import Unification.NestedTorus
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Cascade rank

Consider a cascade model with positive rational scale ratios. For a finite family of ratios,
the rational rank of their logarithms equals the rank of their prime-exponent vectors.

The logarithms are rationally independent exactly when no nonzero integer combination of
them vanishes. The logarithms of distinct primes are rationally independent.

Integer powers of a positive rational `q` have log-rank at most one. The geometric cascade
`q, q², …, qⁿ` has log-rank one for `n > 0` and `q ≠ 1`. The rank is zero if the family is
empty, if `q = 1` or if all the exponents are zero.

**BRIDGE**. Under the eddy scaling law `ω ∝ ℓ^{−2/3}`, a fixed positive shell ratio `s` gives
`log (ωᵢ / ω₀) = −(2i/3) log s` when `ℓᵢ = ℓ₀ sⁱ`. These normalised log-ratios have rational
rank one if `s ≠ 1` and the family includes a positive shell index.

**BRIDGE**. Shell models that choose the shell ratio to be the golden ratio make triads close
exactly, `k_{n+2} = k_{n+1} + k_n` (GOY/Sabra literature).

**BRIDGE**. Multifractal intermittency is the mark of more than one independent scaling direction.

**THESIS**. A high-dimensional cascade needs prime-separated scale ratios.

## REPORT

**THEOREM**. For every rational, `expVec` is the finitely supported prime-exponent vector: its
value at a prime is `padicValRat`, and it vanishes off the primes. On positive rationals it is
multiplicative and injective. For a finite family of positive rationals and each choice of
integer exponents `k`, `∏ r i ^ k i = 1` if and only if the same integers annihilate the
exponent vectors. The rational rank of `fun i => Real.log (r i)` equals the rational rank of
`expVecQ ∘ r`, because the prime logarithms are rationally linearly independent
(`Unification.NestedTorus.primeLog_independent`).

A geometric cascade `ratio ^ (i + 1)` on `Fin n` has log-rank one when `0 < n`, the rational
ratio is positive and `ratio ≠ 1`. Distinct prime ratios have full log-rank. Arbitrary integer
powers of a positive rational ratio have log-rank at most one. Adjoining an integer power of
a ratio already in a finite family of positive rationals preserves the family's log-rank.

The proofs use `Nat.factorization`, `padicValRat`, `Rat.num`, `Rat.den`,
`Unification.NestedTorus.frequencyRank` and `Unification.NestedTorus.primeLog_independent`.
The eddy, shell-model and intermittency readings are **BRIDGE**. The demand for prime-separated
ratios in a high-dimensional cascade is **THESIS**. All rank statements here concern finite
rational spans.
-/

namespace Unification.CascadeRank

open scoped BigOperators
open Submodule

noncomputable section

open Unification.NestedTorus

variable {ι : Type*}

/-- **DEFINITION**. Prime exponents of a rational. At a prime this is `padicValRat`; off the
primes the coordinate is zero, so the vector is finitely supported. -/
def expVec (q : ℚ) : ℕ →₀ ℤ :=
  (q.num.natAbs.factorization).mapRange (Nat.cast : ℕ → ℤ) (by simp) -
    (q.den.factorization).mapRange (Nat.cast : ℕ → ℤ) (by simp)

/-- **DEFINITION**. The same exponent vector, read in `ℚ`, so that its rational span has a rank. -/
def expVecQ (q : ℚ) : ℕ →₀ ℚ :=
  (expVec q).mapRange (Int.cast : ℤ → ℚ) (by simp)

private theorem expVec_apply (q : ℚ) (n : ℕ) :
    expVec q n = (q.num.natAbs.factorization n : ℤ) - (q.den.factorization n : ℤ) := by
  simp [expVec]

/-- **THEOREM**. At each prime the exponent vector is the `p`-adic valuation. -/
theorem expVec_apply_prime (q : ℚ) {p : ℕ} (hp : p.Prime) : expVec q p = padicValRat p q := by
  rw [expVec_apply, Nat.factorization_def _ hp, Nat.factorization_def _ hp, padicValRat_def,
    padicValInt]

private theorem expVec_apply_of_not_prime {n : ℕ} (hn : ¬n.Prime) (q : ℚ) : expVec q n = 0 := by
  rw [expVec_apply, Nat.factorization_eq_zero_of_not_prime _ hn,
    Nat.factorization_eq_zero_of_not_prime _ hn, Nat.cast_zero, sub_zero]

private theorem expVec_one : expVec 1 = 0 := by
  ext n
  simp [expVec_apply, Nat.factorization_one]

private theorem expVec_mul_ne {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expVec (a * b) = expVec a + expVec b := by
  ext n
  by_cases hn : n.Prime
  · have : Fact n.Prime := ⟨hn⟩
    rw [Finsupp.add_apply, expVec_apply_prime _ hn, expVec_apply_prime _ hn,
      expVec_apply_prime _ hn, padicValRat.mul ha hb]
  · rw [Finsupp.add_apply, expVec_apply_of_not_prime hn, expVec_apply_of_not_prime hn,
      expVec_apply_of_not_prime hn, add_zero]

/-- **THEOREM**. Prime exponents add when positive rationals multiply. -/
theorem expVec_mul {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    expVec (a * b) = expVec a + expVec b :=
  expVec_mul_ne ha.ne' hb.ne'

private theorem expVec_zpow {q : ℚ} (_hq : q ≠ 0) (k : ℤ) : expVec (q ^ k) = k • expVec q := by
  ext n
  by_cases hn : n.Prime
  · have : Fact n.Prime := ⟨hn⟩
    rw [expVec_apply_prime _ hn, padicValRat.zpow]
    have hsmul : (k • expVec q) n = k * expVec q n := by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, expVec_apply_prime _ hn]
  · rw [expVec_apply_of_not_prime hn]
    have hsmul : (k • expVec q) n = k * expVec q n := by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, expVec_apply_of_not_prime hn, mul_zero]

private theorem expVec_inv {q : ℚ} (hq : q ≠ 0) : expVec q⁻¹ = -expVec q := by
  rw [← zpow_neg_one, expVec_zpow hq (-1), neg_one_smul]

private theorem expVec_div {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    expVec (a / b) = expVec a - expVec b := by
  rw [div_eq_mul_inv, expVec_mul_ne ha (inv_ne_zero hb), expVec_inv hb, sub_eq_add_neg]

/-- **THEOREM**. A positive rational is `1` exactly when every prime exponent vanishes. -/
theorem expVec_eq_zero {q : ℚ} (hq : 0 < q) : expVec q = 0 ↔ q = 1 := by
  constructor
  · intro h
    have hcoe (n : ℕ) : q.num.natAbs.factorization n = q.den.factorization n := by
      have hn := DFunLike.congr_fun h n
      rw [expVec_apply, Finsupp.zero_apply, sub_eq_zero, Nat.cast_inj] at hn
      exact hn
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hnum : q.num.natAbs = 1 := by
      by_contra hne
      have hnz : q.num.natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq.ne')
      have hp : q.num.natAbs.minFac.Prime := Nat.minFac_prime hne
      set p := q.num.natAbs.minFac
      have hdvd : p ∣ q.num.natAbs := Nat.minFac_dvd _
      have hpos : 0 < q.num.natAbs.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hnz hdvd
      have hden : 0 < q.den.factorization p := by
        have : (0 : ℤ) < q.den.factorization p := by
          rw [← hcoe]
          exact_mod_cast hpos
        exact_mod_cast this
      have hpd : p ∣ q.den := by
        contrapose! hden
        simp [Nat.factorization_eq_zero_of_not_dvd hden]
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdvd hpd hcop
    have hden : q.den = 1 := by
      by_contra hne
      have hp : q.den.minFac.Prime := Nat.minFac_prime hne
      set p := q.den.minFac
      have hdvd : p ∣ q.den := Nat.minFac_dvd _
      have hpos : 0 < q.den.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp q.den_ne_zero hdvd
      have hnumpos : 0 < q.num.natAbs.factorization p := by
        have : (0 : ℤ) < q.num.natAbs.factorization p := by
          rw [hcoe]
          exact_mod_cast hpos
        exact_mod_cast this
      have hpn : p ∣ q.num.natAbs := by
        contrapose! hnumpos
        simp [Nat.factorization_eq_zero_of_not_dvd hnumpos]
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpn hdvd hcop
    have hnumInt : q.num = 1 := by
      rw [← Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le, hnum]
      rfl
    rw [← Rat.num_div_den q, hnumInt, hden]
    norm_num
  · rintro rfl
    exact expVec_one

/-- **THEOREM**. Positive rationals are separated by their prime exponents. -/
theorem expVec_injective {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : expVec a = expVec b ↔ a = b := by
  constructor
  · intro h
    have hdiv : expVec (a / b) = 0 := by rw [expVec_div ha.ne' hb.ne', h, sub_self]
    have h1 : a / b = 1 := (expVec_eq_zero (div_pos ha hb)).mp hdiv
    rwa [div_eq_iff hb.ne', one_mul] at h1
  · rintro rfl
    rfl

private theorem expVec_prod {s : Finset ι} {r : ι → ℚ} (hr : ∀ i ∈ s, 0 < r i) :
    expVec (∏ i ∈ s, r i) = ∑ i ∈ s, expVec (r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [expVec_one]
  | insert a s ha ih =>
    have ha0 : 0 < r a := hr a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 < r i := fun i hi => hr i (Finset.mem_insert_of_mem hi)
    have hprod : 0 < ∏ i ∈ s, r i := Finset.prod_pos hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, expVec_mul_ne ha0.ne' hprod.ne', ih hs]

private theorem expVec_prod_zpow [Fintype ι] {r : ι → ℚ} (hr : ∀ i, 0 < r i) (k : ι → ℤ) :
    expVec (∏ i, r i ^ k i) = ∑ i, k i • expVec (r i) := by
  have hpos : ∀ i, 0 < r i ^ k i := fun i => zpow_pos (hr i) _
  rw [expVec_prod fun i _ => hpos i]
  refine Fintype.sum_congr _ _ fun i => ?_
  exact expVec_zpow (hr i).ne' (k i)

/-- **THEOREM**. For a finite family of positive rationals and any integer exponents `k`,
`∏ i, r i ^ k i = 1` exactly when `∑ i, k i • expVec (r i) = 0`. Multiplicative dependence
requires such a relation with `k ≠ 0`. -/
theorem prod_zpow_eq_one_iff [Fintype ι] {r : ι → ℚ} (hr : ∀ i, 0 < r i) (k : ι → ℤ) :
    ∏ i, r i ^ k i = 1 ↔ ∑ i, k i • expVec (r i) = 0 := by
  have hpos : 0 < ∏ i, r i ^ k i := Finset.prod_pos fun i _ => zpow_pos (hr i) _
  constructor
  · intro h
    rw [← expVec_prod_zpow hr, h, expVec_one]
  · intro h
    exact (expVec_eq_zero hpos).mp (by rw [expVec_prod_zpow hr, h])

private theorem log_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hpow : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun _ _ => Nat.cast_pow _ _
  rw [hpow, Real.log_prod]
  · refine Finset.sum_congr rfl fun _ _ => Real.log_pow _ _
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

private theorem log_nat_eq_combination {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      Finsupp.linearCombination ℚ (fun p : ℕ => Real.log (p : ℝ))
        ((n.factorization).mapRange (Nat.cast : ℕ → ℚ) (by simp)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hsup : ((n.factorization).mapRange (Nat.cast : ℕ → ℚ) (by simp)).support =
      n.primeFactors := by
    rw [Finsupp.support_mapRange_of_injective (by simp) n.factorization Nat.cast_injective,
      Nat.support_factorization]
  rw [hsup]
  simp_rw [Finsupp.mapRange_apply, Algebra.smul_def, map_natCast]
  exact log_eq_sum_factorization hn

private theorem expVecQ_eq (q : ℚ) :
    expVecQ q =
      (q.num.natAbs.factorization).mapRange (Nat.cast : ℕ → ℚ) (by simp) -
        (q.den.factorization).mapRange (Nat.cast : ℕ → ℚ) (by simp) := by
  ext n
  simp [expVecQ, expVec, Int.cast_natCast]

private theorem log_eq_expVecQ {q : ℚ} (hq : 0 < q) :
    Real.log (q : ℝ) =
      Finsupp.linearCombination ℚ (fun n : ℕ => Real.log (n : ℝ)) (expVecQ q) := by
  set L : (ℕ →₀ ℚ) →ₗ[ℚ] ℝ :=
    Finsupp.linearCombination ℚ (fun n : ℕ => Real.log (n : ℝ))
  have hnumpos : 0 < q.num := Rat.num_pos.mpr hq
  have hnz : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq.ne')
  have hcast : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnumpos.le
    have hR : ((q.num.natAbs : ℤ) : ℝ) = (q.num : ℝ) :=
      congrArg (fun z : ℤ => (z : ℝ)) hnat
    rw [Int.cast_natCast] at hR
    exact hR.symm
  rw [Rat.cast_def, Real.log_div (by exact_mod_cast hnumpos.ne')
    (by exact_mod_cast q.den_ne_zero), hcast, log_nat_eq_combination hnz,
    log_nat_eq_combination q.den_ne_zero, ← L.map_sub]
  congr 1
  exact (expVecQ_eq q).symm

private def embedPrime : (Nat.Primes →₀ ℚ) →ₗ[ℚ] ℕ →₀ ℚ :=
  Finsupp.lmapDomain ℚ ℚ (fun p : Nat.Primes => (p : ℕ))

private def primeExp (q : ℚ) : Nat.Primes →₀ ℚ :=
  Finsupp.lcomapDomain (R := ℚ) (M := ℚ) (fun p : Nat.Primes => (p : ℕ))
    Nat.Primes.coe_nat_injective (expVecQ q)

private def primeLogMap : (Nat.Primes →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun p : Nat.Primes => Real.log (p : ℕ)

private theorem expVec_support_primes {q : ℚ} {n : ℕ} (hn : n ∈ (expVec q).support) : n.Prime := by
  by_contra hnp
  exact (Finsupp.mem_support_iff.mp hn) (expVec_apply_of_not_prime hnp q)

private theorem expVecQ_support_subset_range (q : ℚ) :
    ↑(expVecQ q).support ⊆ Set.range (fun p : Nat.Primes => (p : ℕ)) := by
  intro n hn
  have hsup : (expVecQ q).support = (expVec q).support :=
    Finsupp.support_mapRange_of_injective (by simp) (expVec q) Int.cast_injective
  rw [hsup] at hn
  exact ⟨⟨n, expVec_support_primes hn⟩, rfl⟩

private theorem embed_primeExp (q : ℚ) : embedPrime (primeExp q) = expVecQ q := by
  dsimp [embedPrime, primeExp, Finsupp.lmapDomain, Finsupp.lcomapDomain]
  exact Finsupp.mapDomain_comapDomain (fun p : Nat.Primes => (p : ℕ))
    Nat.Primes.coe_nat_injective (expVecQ q) (expVecQ_support_subset_range q)

private theorem primeLogMap_injective : Function.Injective primeLogMap := by
  rw [primeLogMap, ← LinearMap.ker_eq_bot, ← linearIndependent_iff_ker]
  exact primeLog_independent (fun p : Nat.Primes => p) Function.injective_id

private theorem embedPrime_injective : Function.Injective embedPrime := by
  have hinj : Function.Injective
      (Finsupp.mapDomain (fun p : Nat.Primes => (p : ℕ)) : (Nat.Primes →₀ ℚ) → ℕ →₀ ℚ) :=
    Finsupp.mapDomain_injective Nat.Primes.coe_nat_injective
  intro x y h
  apply hinj
  simpa [embedPrime, Finsupp.lmapDomain_apply] using h

private theorem log_eq_primeExp {q : ℚ} (hq : 0 < q) :
    Real.log (q : ℝ) = primeLogMap (primeExp q) := by
  rw [log_eq_expVecQ hq]
  symm
  have hcomp := Finsupp.linearCombination_comp (R := ℚ) (v := fun n : ℕ => Real.log (n : ℝ))
    (fun p : Nat.Primes => (p : ℕ))
  have hfun : (fun p : Nat.Primes => Real.log (p : ℕ)) =
      (fun n : ℕ => Real.log (n : ℝ)) ∘ fun p : Nat.Primes => (p : ℕ) := rfl
  rw [primeLogMap, hfun, hcomp, LinearMap.comp_apply]
  have h := embed_primeExp q
  unfold embedPrime at h
  rw [h]

private theorem finrank_span_comp_injective {M N : Type*} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (f : M →ₗ[ℚ] N) (hf : Function.Injective f) (v : ι → M) :
    Module.finrank ℚ (span ℚ (Set.range fun i => f (v i))) =
      Module.finrank ℚ (span ℚ (Set.range v)) := by
  let S := span ℚ (Set.range v)
  have hmap : S.map f = span ℚ (Set.range fun i => f (v i)) := by
    rw [map_span, ← Set.range_comp]
    rfl
  rw [← hmap]
  exact (S.equivMapOfInjective f hf).finrank_eq.symm

/-- **THEOREM**. For a finite family of positive rationals, the logarithms and prime-exponent
vectors have the same rational rank. -/
theorem logRank_eq_expRank [Fintype ι] {r : ι → ℚ} (hr : ∀ i, 0 < r i) :
    frequencyRank (fun i => Real.log (r i : ℝ)) =
      Module.finrank ℚ (span ℚ (Set.range (expVecQ ∘ r))) := by
  have hlog : (fun i => Real.log (r i : ℝ)) = fun i => primeLogMap (primeExp (r i)) := by
    funext i
    exact log_eq_primeExp (hr i)
  rw [frequencyRank, hlog]
  have h1 := finrank_span_comp_injective primeLogMap primeLogMap_injective
    (fun i => primeExp (r i))
  rw [h1]
  have h2 := finrank_span_comp_injective embedPrime embedPrime_injective
    (fun i => primeExp (r i))
  rw [← h2]
  have hfun : (fun i => embedPrime (primeExp (r i))) = expVecQ ∘ r :=
    funext fun i => embed_primeExp (r i)
  rw [hfun]

/-- **THEOREM**. For `n > 0` and a positive rational `ratio ≠ 1`, the first `n` positive
powers of `ratio` have log-rank one. -/
theorem geometric_cascade_logRank {n : ℕ} (hn : 0 < n) {ratio : ℚ} (hratio : 0 < ratio)
    (hratio1 : ratio ≠ 1) :
    frequencyRank (fun i : Fin n => Real.log ((ratio ^ (i.val + 1) : ℚ) : ℝ)) = 1 := by
  have hform (i : Fin n) :
      Real.log ((ratio ^ (i.val + 1) : ℚ) : ℝ) =
        ((i.val + 1 : ℕ) : ℚ) • Real.log (ratio : ℝ) := by
    rw [Rat.cast_pow, Real.log_pow, Algebra.smul_def]
    push_cast
    rfl
  have hspan : span ℚ (Set.range fun i : Fin n => Real.log ((ratio ^ (i.val + 1) : ℚ) : ℝ)) =
      ℚ ∙ Real.log (ratio : ℝ) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      dsimp
      rw [hform]
      exact smul_mem _ _ (mem_span_singleton_self _)
    · rw [span_singleton_le_iff_mem]
      apply subset_span
      refine ⟨⟨0, hn⟩, ?_⟩
      change Real.log ((ratio ^ ((⟨0, hn⟩ : Fin n).val + 1) : ℚ) : ℝ) = Real.log (ratio : ℝ)
      rw [hform ⟨0, hn⟩]
      simp
  have hne : Real.log (ratio : ℝ) ≠ 0 := by
    rw [Real.log_ne_zero]
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast hratio.ne'
    · exact_mod_cast hratio1
    · intro h
      have hpos : (0 : ℝ) < (ratio : ℝ) := by exact_mod_cast hratio
      rw [h] at hpos
      norm_num at hpos
  rw [frequencyRank, hspan, finrank_span_singleton hne]

/-- **THEOREM**. The logarithms of distinct primes are rationally independent, so the
log-rank is full. -/
theorem prime_ratios_full_rank [Fintype ι] {p : ι → Nat.Primes} (hp : Function.Injective p) :
    frequencyRank (fun i => Real.log (p i : ℕ)) = Fintype.card ι :=
  (independent_layer (primeLog_independent p hp)).2

/-- **THEOREM**. A finite family of integer powers of one positive rational has log-rank
at most one. -/
theorem powers_logRank_le_one [Fintype ι] {q : ℚ} (hq : 0 < q) (k : ι → ℤ) :
    frequencyRank (fun i => Real.log ((q ^ k i : ℚ) : ℝ)) ≤ 1 := by
  have _ : 0 < q := hq
  have hmem (i : ι) : Real.log ((q ^ k i : ℚ) : ℝ) = (k i : ℚ) • Real.log (q : ℝ) := by
    rw [Rat.cast_zpow, Real.log_zpow, Algebra.smul_def]
    rfl
  have hspan : span ℚ (Set.range fun i => Real.log ((q ^ k i : ℚ) : ℝ)) ≤
      ℚ ∙ Real.log (q : ℝ) := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    dsimp
    rw [hmem]
    exact smul_mem _ _ (mem_span_singleton_self _)
  let := FiniteDimensional.span_of_finite ℚ (Set.finite_singleton (Real.log (q : ℝ)))
  rw [frequencyRank]
  exact (finrank_mono hspan).trans ((finrank_span_le_card ({Real.log (q : ℝ)} : Set ℝ)).trans
    (by simp))

/-- **THEOREM**. Adjoining an integer power of a ratio already in a finite family of
positive rationals preserves its log-rank. -/
theorem adjoin_power_logRank [Fintype ι] {r : ι → ℚ} (hr : ∀ i, 0 < r i) (j : ι) (m : ℤ) :
    frequencyRank (Sum.elim (fun i => Real.log (r i : ℝ))
        (fun _ : Unit => Real.log ((r j ^ m : ℚ) : ℝ))) =
      frequencyRank (fun i => Real.log (r i : ℝ)) := by
  have _hpos : 0 < r j := hr j
  have hpow : Real.log ((r j ^ m : ℚ) : ℝ) = (m : ℚ) • Real.log (r j : ℝ) := by
    rw [Rat.cast_zpow, Real.log_zpow, Algebra.smul_def]
    rfl
  have hle : span ℚ (Set.range fun _ : Unit => Real.log ((r j ^ m : ℚ) : ℝ)) ≤
      span ℚ (Set.range fun i => Real.log (r i : ℝ)) := by
    rw [span_le]
    rintro _ ⟨_, rfl⟩
    dsimp
    rw [hpow]
    exact smul_mem _ _ (subset_span ⟨j, rfl⟩)
  rw [frequencyRank, frequencyRank, Set.Sum.elim_range, span_union, sup_eq_left.mpr hle]

end

end Unification.CascadeRank
