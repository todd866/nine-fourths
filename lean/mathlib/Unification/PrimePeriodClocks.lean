import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-!
# Prime-period clocks

**THESIS.** A living system runs many clocks. To have as many of them as possible take part in
one long non-ergodic pattern on a single shared phase, each clock's period should be concentrated
in a distinct prime (or prime power).

That reading is not a theorem. The arithmetic it sits on is proved here.

A single shared phase is one cycle: in the continuous picture its orbit closure has dimension 1,
however many clocks ride on it. The discrete torus it fills is high-dimensional only as a set of
visited states, not as a motion. The nested reading (THESIS) is that clocks coprime within a level
fill that level's torus, while locks between levels choose which subtorus the whole returns to.
Pairwise coprime periods make the joint state a single cycle
(`pairwise_coprime_phase_bijective`): the map `ℤ/(∏ pᵢ) → ∏ ℤ/pᵢ` sending `t` to
`(t mod pᵢ)` is a bijection, by the Chinese remainder theorem. The cycle visits every phase
combination exactly once (`visits_each_phase_once`) and the joint state returns first at
`t = ∏ pᵢ` (`first_return_eq_prod`). One thread fills the discrete torus.

Shared factors lock clocks together and shrink the cycle. For any positive periods the joint
return time is the least common multiple (`first_joint_return`). The number of distinct joint
states visited is that least common multiple, and it is strictly smaller than the product exactly
when some pair shares a factor (`shared_factor_shrinks_cycle`). The fraction of the torus visited
is `lcm / ∏` (`visited_fraction`).

Given a fixed budget of total period length, the longest single cycle is reached by prime-power
periods. For coprime `a, b ≥ 2`, `a + b ≤ a · b` and the product is the least common multiple
(`coprime_two_le_sum_le_mul`). Replacing a part by its prime-power factors does not increase the
sum and keeps the least common multiple (`replace_part_by_prime_powers`). For any multiset of
positive periods with sum at most `n`, some multiset of pairwise coprime prime powers has sum at
most `n` and the same least common multiple (`exists_coprime_prime_powers`). The maximum least
common multiple over partitions of `n`, Landau's function `g(n) = landau n`, is attained by a
partition into pairwise coprime prime powers plus ones (`landau_attained_by_coprime_prime_powers`).

**BRIDGE.** `g(n) = exp ((1 + o(1)) √(n log n))`. This is the classical asymptotic for Landau's
function. It is cited here and not proved.

**ILLUSTRATION.** Periodical cicadas have 13-year and 17-year cycles. One reading is that these
prime periods minimise coincidence with other cycles. `cicada_thirteen_seventeen` checks the
arithmetic of that pair: the periods are coprime and the joint cycle has length `221`. The pair
is an example of the arithmetic, not evidence for the thesis.

This module is the discrete counterpart of `PrimePhaseCycles`, `PrimeClockGap`, and `Primes`.
Those use the frequencies `log p`, which are irrational and never realign. Here the periods are
integers. They realign exactly, at the end of the longest cycle the budget allows.

The two-period residue map is `ZMod.chineseRemainder`. A finite family uses
`Finset.lcm_eq_prod`: once the periods are pairwise coprime the least common multiple is the
product, so the residue map is injective, and the two finite sets have the same cardinality.
-/

namespace Unification.PrimePeriodClocks

open Finset Function

/-- **PROVED.** Coprime integers `a, b ≥ 2` satisfy `a + b ≤ a * b`, and their least common
multiple is the product. Coprimeness is the second conjunct (`Nat.Coprime.lcm_eq_mul`); the
bound uses `a, b ≥ 2`. -/
theorem coprime_two_le_sum_le_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Nat.Coprime a b) :
    a + b ≤ a * b ∧ Nat.lcm a b = a * b := by
  refine ⟨?_, h.lcm_eq_mul⟩
  have ha1 : a = (a - 1) + 1 := by omega
  have hb1 : b = (b - 1) + 1 := by omega
  have hx : 1 ≤ a - 1 := by omega
  have hy : 1 ≤ b - 1 := by omega
  rw [ha1, hb1]
  set x := a - 1
  set y := b - 1
  have hmul : 1 ≤ x * y := Nat.mul_le_mul hx hy
  calc
    x + 1 + (y + 1) = x + y + 2 := by omega
    _ ≤ x * y + x + y + 1 := by omega
    _ = (x + 1) * (y + 1) := by ring

/-- **DEFINITION.** Sum of the maximal prime-power factors of `n`. -/
noncomputable def primePowerSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p ^ n.factorization p

/-- **DEFINITION.** The maximal prime-power factors of `n`, one for each prime. -/
noncomputable def primePowerParts (n : ℕ) : Finset ℕ :=
  n.primeFactors.image fun p => p ^ n.factorization p

private theorem primePower_injOn (n : ℕ) :
    Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
  intro p hp q hq heq
  have hp' := Nat.mem_primeFactors.mp hp
  have hq' := Nat.mem_primeFactors.mp hq
  have hpe : n.factorization p ≠ 0 :=
    (hp'.1.factorization_pos_of_dvd hp'.2.2 hp'.2.1).ne'
  have hqe : n.factorization q ≠ 0 :=
    (hq'.1.factorization_pos_of_dvd hq'.2.2 hq'.2.1).ne'
  have hmin := congrArg Nat.minFac heq
  rwa [hp'.1.pow_minFac hpe, hq'.1.pow_minFac hqe] at hmin

private theorem primePowerSum_eq_sum_parts (n : ℕ) :
    primePowerSum n = ∑ q ∈ primePowerParts n, q := by
  classical
  simp only [primePowerSum, primePowerParts]
  exact (Finset.sum_image (f := id) (primePower_injOn n)).symm

private theorem primePowerParts_isPrimePow {n : ℕ} (hn : n ≠ 0) {q : ℕ}
    (hq : q ∈ primePowerParts n) : IsPrimePow q := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hk : 0 < n.factorization p :=
    hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨p, n.factorization p, (Nat.prime_iff.mp hp'), hk, rfl⟩

private theorem primePowerParts_pairwise (n : ℕ) :
    Set.Pairwise (primePowerParts n : Set ℕ) Nat.Coprime := by
  classical
  intro a ha b hb hab
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  have hpq : p ≠ q := by
    intro h
    exact hab (by simp [h])
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) hpq

private theorem primePowerParts_prod (n : ℕ) (hn : n ≠ 0) :
    ∏ q ∈ primePowerParts n, q = n := by
  classical
  rw [primePowerParts, Finset.prod_image (primePower_injOn n)]
  exact Nat.prod_factorization_pow_eq_self hn

private theorem primePowerParts_lcm (n : ℕ) (hn : n ≠ 0) :
    (primePowerParts n).lcm id = n := by
  rw [Finset.lcm_eq_prod (f := id) ?_]
  · simpa [id] using primePowerParts_prod n hn
  · intro a ha b hb hab
    simpa [Function.onFun] using primePowerParts_pairwise n ha hb hab

/-- **PROVED.** The prime-power factors of a positive integer sum to at most the integer. -/
theorem primePowerSum_le_self : ∀ n, 0 < n → primePowerSum n ≤ n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  classical
  rcases n.primeFactors.eq_empty_or_nonempty with hempty | hne
  · have hn1 : n = 1 := by
      have := Nat.primeFactors_eq_empty.mp hempty
      omega
    simp [primePowerSum, hn1]
  · by_cases hcard : n.primeFactors.card = 1
    · have hpow : IsPrimePow n := isPrimePow_iff_card_primeFactors_eq_one.mpr hcard
      have hp : n.minFac.Prime := by
        apply Nat.minFac_prime
        intro hn1
        simp [hn1] at hcard
      have he : n.factorization n.minFac ≠ 0 :=
        (hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)).ne'
      have hfacs : n.primeFactors = {n.minFac} := by
        have hpowf := Nat.primeFactors_prime_pow he hp
        rwa [hpow.minFac_pow_factorization_eq] at hpowf
      rw [primePowerSum, hfacs, Finset.sum_singleton, hpow.minFac_pow_factorization_eq]
    · have hne1 : n ≠ 1 := by
        intro hn1
        simp [hn1] at hne
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have he : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.ne' (Nat.minFac_dvd n)
      set a := p ^ n.factorization p
      set b := ordCompl[p] n
      have hmul : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have ha2 : 2 ≤ a := by
        calc
          2 ≤ p := hp.two_le
          _ ≤ p ^ n.factorization p :=
            le_self_pow (Nat.le_trans (Nat.le_succ 1) hp.two_le) he.ne'
      have hb_pos : 0 < b := Nat.ordCompl_pos p hn.ne'
      have hb_ne : b ≠ 1 := by
        intro hb1
        apply hcard
        have hn_pow : n = p ^ n.factorization p := by simpa [hb1, a, b, mul_one] using hmul.symm
        rw [hn_pow, Nat.primeFactors_prime_pow he.ne' hp, Finset.card_singleton]
      have hb2 : 2 ≤ b := by omega
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := hb_pos.ne'
      have hcop : Nat.Coprime a b := by
        rw [Nat.coprime_pow_left_iff he]
        exact Nat.coprime_ordCompl hp hn.ne'
      have hsplit : primePowerSum n = a + primePowerSum b := by
        have hfac := Nat.factorization_mul_of_coprime hcop
        unfold primePowerSum
        rw [← hmul, hcop.primeFactors_mul, Finset.sum_union hcop.disjoint_primeFactors]
        have hA : ∑ r ∈ a.primeFactors, r ^ (a * b).factorization r =
            ∑ r ∈ a.primeFactors, r ^ a.factorization r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr0 : b.factorization r = 0 := by
            have hdis := hcop.disjoint_primeFactors
            have hrprime := Nat.prime_of_mem_primeFactors hr
            rw [Nat.factorization_eq_zero_of_not_dvd]
            intro hd
            exact Finset.disjoint_left.mp hdis hr (hrprime.mem_primeFactors hd hb0)
          rw [hfac, Finsupp.add_apply, hr0, add_zero]
        have hB : ∑ r ∈ b.primeFactors, r ^ (a * b).factorization r =
            ∑ r ∈ b.primeFactors, r ^ b.factorization r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr0 : a.factorization r = 0 := by
            have hdis := hcop.disjoint_primeFactors
            have hrprime := Nat.prime_of_mem_primeFactors hr
            rw [Nat.factorization_eq_zero_of_not_dvd]
            intro hd
            exact (Finset.disjoint_right.mp hdis hr) (hrprime.mem_primeFactors hd ha0)
          rw [hfac, Finsupp.add_apply, hr0, zero_add]
        have ha_sum : ∑ r ∈ a.primeFactors, r ^ a.factorization r = a := by
          have hfacs : a.primeFactors = {p} := by
            unfold a
            exact Nat.primeFactors_prime_pow he.ne' hp
          rw [hfacs, Finset.sum_singleton]
          have hexp : a.factorization p = n.factorization p := by
            unfold a
            simp [hp.factorization_pow, Finsupp.single_eq_same]
          rw [hexp]
        rw [hA, hB, ha_sum]
      have hblt : b < n := by
        have ha1 : 1 < a := by omega
        have hmul_lt : b < a * b := by
          have := Nat.mul_lt_mul_of_pos_right ha1 hb_pos
          simpa using this
        simpa [hmul] using hmul_lt
      have hb_sum : primePowerSum b ≤ b := ih b hblt hb_pos
      calc
        primePowerSum n = a + primePowerSum b := hsplit
        _ ≤ a + b := by omega
        _ ≤ a * b := (coprime_two_le_sum_le_mul ha2 hb2 hcop).1
        _ = n := hmul

private theorem pow_max_le {p ea eb : ℕ} (h : 0 < ea ∨ 0 < eb) :
    p ^ max ea eb ≤ (if 0 < ea then p ^ ea else 0) + (if 0 < eb then p ^ eb else 0) := by
  rcases h with hea | heb
  · rcases eq_or_ne eb 0 with heb0 | heb0
    · simp [hea, heb0]
    · have heb : 0 < eb := Nat.pos_of_ne_zero heb0
      rcases le_or_gt ea eb with hle | hlt
      · rw [max_eq_right hle]
        simp [hea, heb]
      · rw [max_eq_left hlt.le]
        simp [hea, heb]
  · rcases eq_or_ne ea 0 with hea0 | hea0
    · simp [hea0, heb]
    · have hea : 0 < ea := Nat.pos_of_ne_zero hea0
      rcases le_or_gt ea eb with hle | hlt
      · rw [max_eq_right hle]
        simp [hea, heb]
      · rw [max_eq_left hlt.le]
        simp [hea, heb]

private theorem primePowerSum_lcm_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primePowerSum (a.lcm b) ≤ primePowerSum a + primePowerSum b := by
  classical
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  let term (n p : ℕ) : ℕ := if p ∈ n.primeFactors then p ^ n.factorization p else 0
  have hmem {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
      p ∈ n.primeFactors ↔ 0 < n.factorization p := by
    rw [Nat.mem_primeFactors, hp.dvd_iff_one_le_factorization hn]
    simp only [hp, true_and]
    constructor <;> intro h <;> omega
  have hfac := Nat.factorization_lcm ha0 hb0
  have hsub_a : a.primeFactors ⊆ (a.lcm b).primeFactors := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (Nat.dvd_lcm_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) b)
      (Nat.lcm_ne_zero ha0 hb0)
  have hsub_b : b.primeFactors ⊆ (a.lcm b).primeFactors := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (Nat.dvd_lcm_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) a)
      (Nat.lcm_ne_zero ha0 hb0)
  have hpoint : ∀ p ∈ (a.lcm b).primeFactors,
      p ^ (a.lcm b).factorization p ≤ term a p + term b p := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hmax : (a.lcm b).factorization p = max (a.factorization p) (b.factorization p) := by
      rw [hfac]
      simp
    rw [hmax]
    have hor : 0 < a.factorization p ∨ 0 < b.factorization p := by
      have hdvd : p ∣ a.lcm b := Nat.dvd_of_mem_primeFactors hp
      have hor' : p ∣ a ∨ p ∣ b := ((Nat.prime_iff.mp hp').dvd_lcm).mp hdvd
      rcases hor' with hpa | hpb
      · exact Or.inl (hp'.factorization_pos_of_dvd ha0 hpa)
      · exact Or.inr (hp'.factorization_pos_of_dvd hb0 hpb)
    have hterm_a : term a p = if 0 < a.factorization p then p ^ a.factorization p else 0 := by
      simp only [term, hmem ha0 hp']
    have hterm_b : term b p = if 0 < b.factorization p then p ^ b.factorization p else 0 := by
      simp only [term, hmem hb0 hp']
    rw [hterm_a, hterm_b]
    exact pow_max_le hor
  calc
    primePowerSum (a.lcm b) = ∑ p ∈ (a.lcm b).primeFactors, p ^ (a.lcm b).factorization p := rfl
    _ ≤ ∑ p ∈ (a.lcm b).primeFactors, (term a p + term b p) := Finset.sum_le_sum hpoint
    _ = (∑ p ∈ (a.lcm b).primeFactors, term a p) + ∑ p ∈ (a.lcm b).primeFactors, term b p :=
      Finset.sum_add_distrib
    _ = primePowerSum a + primePowerSum b := by
      have hA : ∑ p ∈ (a.lcm b).primeFactors, term a p = primePowerSum a := by
        rw [← Finset.sum_subset hsub_a (fun p _ hp => by simp only [term, ite_eq_right hp])]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [term, ite_eq_left hp]
      have hB : ∑ p ∈ (a.lcm b).primeFactors, term b p = primePowerSum b := by
        rw [← Finset.sum_subset hsub_b (fun p _ hp => by simp only [term, ite_eq_right hp])]
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [term, ite_eq_left hp]
      rw [hA, hB]

private theorem primePowerSum_multiset_lcm_le {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) :
    primePowerSum s.lcm ≤ (s.map primePowerSum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [primePowerSum]
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, 0 < b := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hlcm : 0 < s.lcm := by
      rw [Nat.pos_iff_ne_zero]
      intro hzero
      exact (hs' 0 ((Multiset.lcm_eq_zero_iff s).mp hzero)).false
    rw [Multiset.lcm_cons, Multiset.map_cons, Multiset.sum_cons, lcm_eq_nat_lcm]
    exact (primePowerSum_lcm_le ha hlcm).trans
      (Nat.add_le_add_left (ih hs') (primePowerSum a))

private theorem multiset_primePowerSum_le_sum {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) :
    (s.map primePowerSum).sum ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact add_le_add (primePowerSum_le_self a (hs a (Multiset.mem_cons_self a s)))
      (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))

/-- **PROVED.** Replacing a positive integer by its maximal prime-power factors keeps the
least common multiple and does not increase the sum. The factors are pairwise coprime. -/
theorem replace_part_by_prime_powers {n : ℕ} (hn : 0 < n) :
    (primePowerParts n).lcm id = n ∧
      (∑ q ∈ primePowerParts n, q) ≤ n ∧
      (∀ q ∈ primePowerParts n, IsPrimePow q) ∧
      Set.Pairwise (primePowerParts n : Set ℕ) Nat.Coprime := by
  refine ⟨primePowerParts_lcm n hn.ne', ?_,
    fun q hq => primePowerParts_isPrimePow hn.ne' hq, primePowerParts_pairwise n⟩
  rw [← primePowerSum_eq_sum_parts]
  exact primePowerSum_le_self n hn

private lemma list_replicate_one_coprime (k : ℕ) :
    (List.replicate k (1 : ℕ)).Pairwise Nat.Coprime := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun b hb => by simp [List.mem_replicate] at hb; simp [hb], ih⟩

/-- **PROVED.** A multiset of positive periods with sum at most `n` has the same least common
multiple as some multiset of pairwise coprime prime powers whose sum is still at most `n`. -/
theorem exists_coprime_prime_powers (periods : Multiset ℕ) (n : ℕ)
    (hpos : ∀ p ∈ periods, 0 < p) (hsum : periods.sum ≤ n) :
    ∃ factors : Multiset ℕ,
      (∀ q ∈ factors, IsPrimePow q) ∧
      factors.Pairwise Nat.Coprime ∧
      factors.lcm = periods.lcm ∧
      factors.sum ≤ n := by
  classical
  have hL : 0 < periods.lcm := by
    rw [Nat.pos_iff_ne_zero]
    intro hzero
    exact (hpos 0 ((Multiset.lcm_eq_zero_iff periods).mp hzero)).false
  let factors : Multiset ℕ := (primePowerParts periods.lcm).val
  have hpow : ∀ q ∈ factors, IsPrimePow q := fun q hq =>
    primePowerParts_isPrimePow hL.ne' (Finset.mem_def.mpr hq)
  have hpair : factors.Pairwise Nat.Coprime := by
    refine ⟨(primePowerParts periods.lcm).toList, (Finset.coe_toList _).symm, ?_⟩
    exact (primePowerParts periods.lcm).nodup_toList.pairwise_of_forall_ne fun a ha b hb hne =>
      primePowerParts_pairwise periods.lcm (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hne
  have hlcm : factors.lcm = periods.lcm := by
    rw [show factors.lcm = (primePowerParts periods.lcm).lcm id by
      rw [Finset.lcm_def, Multiset.map_id]]
    exact primePowerParts_lcm _ hL.ne'
  have hsumf : factors.sum ≤ n := by
    have hsum_eq : factors.sum = primePowerSum periods.lcm := by
      rw [primePowerSum_eq_sum_parts]
      simp [factors]
    calc
      factors.sum = primePowerSum periods.lcm := hsum_eq
      _ ≤ (periods.map primePowerSum).sum := primePowerSum_multiset_lcm_le hpos
      _ ≤ periods.sum := multiset_primePowerSum_le_sum hpos
      _ ≤ n := hsum
  exact ⟨factors, hpow, hpair, hlcm, hsumf⟩

/-- **DEFINITION.** Joint phase space of the clocks indexed by `s`. -/
abbrev PhaseTorus {ι : Type*} (s : Finset ι) (period : ι → ℕ) :=
  ∀ i : s, ZMod (period i.val)

/-- **DEFINITION.** Phase of every selected clock at integer time `t`. -/
def diagonalClock {ι : Type*} (s : Finset ι) (period : ι → ℕ) (t : ℕ) :
    PhaseTorus s period :=
  fun _ => t

/-- **DEFINITION.** Residues of one class modulo every selected period.
`phaseOfProd t i` is `t` modulo `period i`. -/
def phaseOfProd {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (t : ZMod (∏ i ∈ s, period i)) : PhaseTorus s period :=
  fun i => ZMod.castHom (Finset.dvd_prod_of_mem period i.property) (ZMod (period i.val)) t

private theorem lcm_pos_of_pos {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) : 0 < s.lcm period := by
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  exact fun i hi => (hpos i hi).ne'

private theorem modEq_finset_lcm {ι : Type*} (s : Finset ι) (period : ι → ℕ) {a b : ℕ} :
    a ≡ b [MOD s.lcm period] ↔ ∀ i ∈ s, a ≡ b [MOD period i] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.lcm_empty, Nat.modEq_one]
  | insert x s _ ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm, ← Nat.modEq_and_modEq_iff_modEq_lcm,
      Finset.forall_mem_insert, ih]

private theorem prod_ne_zero_of_pos {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) : (∏ i ∈ s, period i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => (hpos i hi).ne'

private theorem phaseOfProd_eq_val {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) (t : ZMod (∏ i ∈ s, period i)) (i : s) :
    phaseOfProd s period t i = (t.val : ZMod (period i.val)) := by
  have : NeZero (∏ j ∈ s, period j) := ⟨prod_ne_zero_of_pos s period hpos⟩
  simp only [phaseOfProd, ZMod.castHom_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  exact ZMod.cast_natCast (R := ZMod (period i.val))
    (Finset.dvd_prod_of_mem period i.property) t.val

/-- **PROVED.** For two coprime periods the Chinese remainder equivalence is the pair of
residues. -/
theorem coprime_pair_clock_apply {p q : ℕ} (h : Nat.Coprime p q) (t : ZMod (p * q)) :
    ZMod.chineseRemainder h t =
      (ZMod.castHom (Nat.dvd_mul_right p q) (ZMod p) t,
        ZMod.castHom (Nat.dvd_mul_left q p) (ZMod q) t) := by
  have hdiv : p.lcm q ∣ p * q := by simp [Nat.lcm_dvd_iff]
  change ZMod.castHom hdiv (ZMod p × ZMod q) t = _
  apply Prod.ext
  · simp [ZMod.castHom_apply]
  · simp [ZMod.castHom_apply]

private theorem phaseOfProd_injective {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i)
    (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime.onFun period)) :
    Function.Injective (phaseOfProd s period) := by
  intro x y hxy
  have : NeZero (∏ i ∈ s, period i) := ⟨prod_ne_zero_of_pos s period hpos⟩
  apply ZMod.val_injective
  have hmod : ∀ i ∈ s, x.val ≡ y.val [MOD period i] := by
    intro i hi
    have hcast : phaseOfProd s period x ⟨i, hi⟩ = phaseOfProd s period y ⟨i, hi⟩ :=
      congrFun hxy ⟨i, hi⟩
    rw [phaseOfProd_eq_val s period hpos x ⟨i, hi⟩,
      phaseOfProd_eq_val s period hpos y ⟨i, hi⟩] at hcast
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have hprod : x.val ≡ y.val [MOD ∏ i ∈ s, period i] := by
    simpa [Finset.lcm_eq_prod hcop] using (modEq_finset_lcm s period).mpr hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at hprod
  exact hprod

@[instance_reducible]
private noncomputable def phaseTorus_fintype {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) : Fintype (PhaseTorus s period) :=
  letI : DecidableEq s := Classical.decEq s
  letI : ∀ i : s, NeZero (period i.val) := fun i => ⟨(hpos i.val i.property).ne'⟩
  Pi.instFintype

private theorem phaseTorus_card {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    @Fintype.card (PhaseTorus s period) (phaseTorus_fintype s period hpos) = ∏ i ∈ s, period i := by
  classical
  letI : DecidableEq s := Classical.decEq s
  letI : ∀ i : s, NeZero (period i.val) := fun i => ⟨(hpos i.val i.property).ne'⟩
  have helems : (phaseTorus_fintype s period hpos).elems =
      Fintype.piFinset (fun i : s => (Finset.univ : Finset (ZMod (period i.val)))) := by
    unfold phaseTorus_fintype
    rfl
  rw [show @Fintype.card _ (phaseTorus_fintype s period hpos) =
      (phaseTorus_fintype s period hpos).elems.card from rfl, helems, Fintype.card_piFinset]
  simp only [Finset.card_univ, ZMod.card]
  rw [Finset.prod_coe_sort]

/-- **PROVED.** For pairwise coprime positive periods, `t ↦ (t mod period i)` is a bijection
from `ℤ/(∏ period i)` onto the product of the clocks. -/
theorem pairwise_coprime_phase_bijective {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i)
    (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime.onFun period)) :
    Function.Bijective (phaseOfProd s period) := by
  have hinj := phaseOfProd_injective s period hpos hcop
  let : Fintype (PhaseTorus s period) := phaseTorus_fintype s period hpos
  have : NeZero (∏ i ∈ s, period i) := ⟨prod_ne_zero_of_pos s period hpos⟩
  have hcard : Fintype.card (ZMod (∏ i ∈ s, period i)) = Fintype.card (PhaseTorus s period) := by
    rw [ZMod.card, phaseTorus_card s period hpos]
  exact (Fintype.bijective_iff_injective_and_card (phaseOfProd s period)).2 ⟨hinj, hcard⟩

private theorem diagonal_eq_phase_of_lt {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) {t : ℕ} (ht : t < ∏ i ∈ s, period i) :
    diagonalClock s period t = phaseOfProd s period (t : ZMod (∏ i ∈ s, period i)) := by
  have : NeZero (∏ i ∈ s, period i) := ⟨prod_ne_zero_of_pos s period hpos⟩
  funext i
  rw [phaseOfProd_eq_val s period hpos _ i, ZMod.val_natCast_of_lt ht]
  rfl

/-- **PROVED.** Under the bijection, each joint phase occurs at exactly one time in a cycle
of length `∏ period i`. -/
theorem visits_each_phase_once {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i)
    (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime.onFun period))
    (φ : PhaseTorus s period) :
    ∃ t : ℕ, t < ∏ i ∈ s, period i ∧ diagonalClock s period t = φ ∧
      ∀ u : ℕ, u < ∏ i ∈ s, period i → diagonalClock s period u = φ → u = t := by
  let N := ∏ i ∈ s, period i
  have : NeZero N := ⟨prod_ne_zero_of_pos s period hpos⟩
  obtain ⟨z, hz⟩ := (pairwise_coprime_phase_bijective s period hpos hcop).2 φ
  refine ⟨z.val, z.val_lt, ?_, ?_⟩
  · have hzval : (z.val : ZMod N) = z := ZMod.natCast_zmod_val z
    rw [diagonal_eq_phase_of_lt s period hpos z.val_lt, hzval]
    exact hz
  · intro u hu huφ
    have huφ' : phaseOfProd s period (u : ZMod N) = φ := by
      rw [← diagonal_eq_phase_of_lt s period hpos hu, huφ]
    have huz : (u : ZMod N) = z :=
      (pairwise_coprime_phase_bijective s period hpos hcop).1 (huφ'.trans hz.symm)
    have hval : (u : ZMod N).val = u := ZMod.val_natCast_of_lt hu
    exact hval.symm.trans (congrArg ZMod.val huz)

/-- **PROVED.** For positive periods the joint state is back at the start at the least common
multiple, and at no smaller positive time. -/
theorem first_joint_return {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    0 < s.lcm period ∧
      (∀ i : s, diagonalClock s period (s.lcm period) i = 0) ∧
      ∀ t, 0 < t → t < s.lcm period → ∃ i : s, diagonalClock s period t i ≠ 0 := by
  refine ⟨lcm_pos_of_pos s period hpos, ?_, ?_⟩
  · intro i
    have hdvd : period i.val ∣ s.lcm period := Finset.dvd_lcm i.property
    simpa [diagonalClock, ZMod.natCast_eq_zero_iff] using hdvd
  · intro t ht hlt
    by_contra hnone
    push Not at hnone
    have hdiv : s.lcm period ∣ t := by
      rw [Finset.lcm_dvd_iff]
      intro i hi
      exact (ZMod.natCast_eq_zero_iff t (period i)).mp (hnone ⟨i, hi⟩)
    have hle : s.lcm period ≤ t := Nat.le_of_dvd ht hdiv
    omega

/-- **PROVED.** Pairwise coprime positive periods return together first at the product. -/
theorem first_return_eq_prod {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i)
    (hcop : Set.Pairwise (s : Set ι) (Nat.Coprime.onFun period)) :
    let N := ∏ i ∈ s, period i
    0 < N ∧ (∀ i : s, diagonalClock s period N i = 0) ∧
      ∀ t, 0 < t → t < N → ∃ i : s, diagonalClock s period t i ≠ 0 := by
  simpa [Finset.lcm_eq_prod hcop] using first_joint_return s period hpos

private theorem diagonalFin_injective {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (_hL : 0 < s.lcm period) :
    Function.Injective (fun t : Fin (s.lcm period) => diagonalClock s period t.val) := by
  intro t u h
  apply Fin.ext
  have hmod : ∀ i ∈ s, t.val ≡ u.val [MOD period i] := by
    intro i hi
    have := congrFun h ⟨i, hi⟩
    simp only [diagonalClock] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp this
  have hLmod : t.val ≡ u.val [MOD s.lcm period] := (modEq_finset_lcm s period).mpr hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt u.isLt] at hLmod
  exact hLmod

private theorem visited_range_eq_fin {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    Set.range (diagonalClock s period) =
      Set.range (fun t : Fin (s.lcm period) => diagonalClock s period t.val) := by
  have hL : 0 < s.lcm period := lcm_pos_of_pos s period hpos
  ext φ
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t % s.lcm period, Nat.mod_lt t hL⟩, ?_⟩
    funext i
    simp only [diagonalClock]
    rw [ZMod.natCast_eq_natCast_iff]
    have hmod : t ≡ t % s.lcm period [MOD s.lcm period] := by
      rw [Nat.ModEq]
      exact (Nat.mod_mod t (s.lcm period)).symm
    exact Nat.ModEq.of_dvd (Finset.dvd_lcm i.property) hmod.symm
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, rfl⟩

/-- **PROVED.** The diagonal orbit meets exactly `lcm` joint states. -/
theorem visited_ncard {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    Set.ncard (Set.range (diagonalClock s period)) = s.lcm period := by
  rw [visited_range_eq_fin s period hpos, Set.ncard_range_of_injective
    (diagonalFin_injective s period (lcm_pos_of_pos s period hpos))]
  simp [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem prod_factorization_apply {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) (p : ℕ) :
    (∏ i ∈ s, period i).factorization p = ∑ i ∈ s, (period i).factorization p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : period a ≠ 0 := (hpos a (Finset.mem_insert_self a s)).ne'
    have hpos' : ∀ i ∈ s, 0 < period i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hprod0 : (∏ i ∈ s, period i) ≠ 0 := prod_ne_zero_of_pos s period hpos'
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul ha0 hprod0,
      Finsupp.add_apply, ih hpos']

private theorem shared_factor_lcm_ne {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hnot : ¬ Nat.Coprime (period i) (period j)) :
    s.lcm period ≠ ∏ k ∈ s, period k := by
  classical
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  let e : ι → ℕ := fun a => (period a).factorization p
  have hei : 0 < e i := hp.factorization_pos_of_dvd (hpos i hi).ne' hpi
  have hej : 0 < e j := hp.factorization_pos_of_dvd (hpos j hj).ne' hpj
  obtain ⟨k, hk, hksup⟩ := Finset.exists_mem_eq_sup s ⟨i, hi⟩ e
  have hother : ∃ t ∈ s, t ≠ k ∧ 0 < e t := by
    rcases eq_or_ne k i with hki | hki
    · refine ⟨j, hj, ?_, hej⟩
      intro hjk
      exact hij (hki.symm.trans hjk.symm)
    · exact ⟨i, hi, hki.symm, hei⟩
  obtain ⟨t, ht, htk, htpos⟩ := hother
  have hsub : ({k, t} : Finset ι) ⊆ s := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hk
    · exact ht
  have hsum_le : e k + e t ≤ ∑ a ∈ s, e a := by
    have hsdiff := Finset.sum_sdiff (f := e) hsub
    have hpair : e k + e t = ∑ a ∈ ({k, t} : Finset ι), e a := by
      classical
      rw [Finset.sum_pair htk.symm]
    rw [hpair]
    have : ∑ a ∈ ({k, t} : Finset ι), e a ≤
        (∑ a ∈ s \ ({k, t} : Finset ι), e a) + ∑ a ∈ ({k, t} : Finset ι), e a :=
      Nat.le_add_left _ _
    simpa [hsdiff] using this
  have hlt : s.sup e < ∑ a ∈ s, e a := by
    calc
      s.sup e = e k := hksup
      _ < e k + e t := Nat.lt_add_of_pos_right htpos
      _ ≤ ∑ a ∈ s, e a := hsum_le
  have hfac : (s.lcm period).factorization p < (∏ a ∈ s, period a).factorization p := by
    rw [Finset.factorization_lcm (fun a ha => (hpos a ha).ne') p, prod_factorization_apply s period hpos p]
    exact hlt
  intro heq
  exact ne_of_lt hfac (congrArg (fun n : ℕ => n.factorization p) heq)

private theorem lcm_lt_prod_iff_shared_factor {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    s.lcm period < ∏ i ∈ s, period i ↔
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬ Nat.Coprime (period i) (period j) := by
  have hprod : 0 < ∏ i ∈ s, period i := by
    rw [Nat.pos_iff_ne_zero]
    exact prod_ne_zero_of_pos s period hpos
  have hle : s.lcm period ≤ ∏ i ∈ s, period i :=
    Nat.le_of_dvd hprod (Finset.lcm_dvd_prod s period)
  rw [lt_iff_le_and_ne, and_iff_right hle]
  constructor
  · intro hne
    by_contra hpair
    push Not at hpair
    have hcop : Set.Pairwise (s : Set ι) (Nat.Coprime.onFun period) := by
      intro a ha b hb hab
      simpa [Function.onFun] using hpair a ha b hb hab
    exact hne (Finset.lcm_eq_prod hcop)
  · rintro ⟨i, hi, j, hj, hij, hnot⟩ heq
    exact shared_factor_lcm_ne s period hpos i j hi hj hij hnot heq

/-- **PROVED.** The diagonal visits `lcm` joint states, and that count is strictly below the
product of the periods exactly when two periods share a factor. -/
theorem shared_factor_shrinks_cycle {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    Set.ncard (Set.range (diagonalClock s period)) = s.lcm period ∧
      (Set.ncard (Set.range (diagonalClock s period)) < ∏ i ∈ s, period i ↔
        ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬ Nat.Coprime (period i) (period j)) := by
  refine ⟨visited_ncard s period hpos, ?_⟩
  rw [visited_ncard s period hpos]
  exact lcm_lt_prod_iff_shared_factor s period hpos

/-- **PROVED.** The fraction of joint phases the diagonal visits is `lcm / ∏`. -/
theorem visited_fraction {ι : Type*} (s : Finset ι) (period : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < period i) :
    (Nat.cast (Set.ncard (Set.range (diagonalClock s period))) : ℚ) /
        (Nat.cast (@Fintype.card (PhaseTorus s period) (phaseTorus_fintype s period hpos)) : ℚ) =
      (Nat.cast (s.lcm period) : ℚ) / (Nat.cast (∏ i ∈ s, period i) : ℚ) := by
  rw [visited_ncard s period hpos, phaseTorus_card s period hpos]

private theorem multiset_eq_zero_of_sum_eq_zero {s : Multiset ℕ}
    (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = 0) : s = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s _ =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    simp at hsum
    omega

private theorem multiset_prod_pos {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) : 0 < s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (hs a (Multiset.mem_cons_self a s))
      (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))

private theorem multiset_lcm_dvd_prod (s : Multiset ℕ) : s.lcm ∣ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.lcm_cons, Multiset.prod_cons, lcm_eq_nat_lcm]
    exact Nat.dvd_trans (lcm_dvd_mul (m := a) (n := s.lcm)) (Nat.mul_dvd_mul_left a ih)

private theorem multiset_card_le_sum {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    omega

private theorem multiset_prod_le_pow_card {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) :
    s.prod ≤ s.sum ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, Nat.pow_succ]
    have ih' := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hsum : s.sum ≤ a + s.sum := Nat.le_add_left _ _
    calc
      a * s.prod ≤ a * s.sum ^ s.card := Nat.mul_le_mul_left _ ih'
      _ ≤ (a + s.sum) * s.sum ^ s.card := Nat.mul_le_mul_right _ (Nat.le_add_right a _)
      _ ≤ (a + s.sum) * (a + s.sum) ^ s.card :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)
      _ = (a + s.sum) ^ (s.card + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem multiset_lcm_le_pow_sum {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) :
    s.lcm ≤ s.sum ^ s.sum := by
  rcases eq_or_ne s.sum 0 with h0 | hne
  · have hs0 : s = 0 := multiset_eq_zero_of_sum_eq_zero hs h0
    simp [hs0]
  · calc
      s.lcm ≤ s.prod := Nat.le_of_dvd (multiset_prod_pos hs) (multiset_lcm_dvd_prod s)
      _ ≤ s.sum ^ s.card := multiset_prod_le_pow_card hs
      _ ≤ s.sum ^ s.sum := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (multiset_card_le_sum hs)

/-- The predicate "some positive multiset summing to `n` has least common multiple `m`". -/
private def landauPred (n : ℕ) : ℕ → Prop :=
  fun m => ∃ s : Multiset ℕ, (∀ a ∈ s, 0 < a) ∧ s.sum = n ∧ s.lcm = m

/-- **DEFINITION.** Landau's function `g(n)`: the greatest least common multiple of positive
integers summing to `n`. The empty partition of `0` has least common multiple `1`. -/
noncomputable def landau (n : ℕ) : ℕ :=
  @Nat.findGreatest (landauPred n) (Classical.decPred (landauPred n)) (n ^ n)

private theorem landau_spec (n : ℕ) :
    ∃ s : Multiset ℕ, (∀ a ∈ s, 0 < a) ∧ s.sum = n ∧ s.lcm = landau n := by
  letI : DecidablePred (landauPred n) := Classical.decPred (landauPred n)
  by_cases hn : n = 0
  · subst hn
    simpa [landau, landauPred] using
      Nat.findGreatest_spec (P := landauPred 0) (m := 1) (n := 0 ^ 0)
        (by simp : (1 : ℕ) ≤ 0 ^ 0) ⟨0, by simp, by simp, by simp⟩
  · have hle : n ≤ n ^ n := le_self_pow (by omega : 1 ≤ n) hn
    simpa [landau, landauPred] using
      Nat.findGreatest_spec (P := landauPred n) (m := n) (n := n ^ n) hle
        ⟨{n}, by simp [Nat.pos_of_ne_zero hn], by simp, by simp [Multiset.lcm_singleton]⟩

/-- **PROVED.** No partition of `n` has least common multiple above `landau n`. -/
theorem landau_is_greatest (n : ℕ) (s : Multiset ℕ) (hs : ∀ a ∈ s, 0 < a) (hsum : s.sum = n) :
    s.lcm ≤ landau n := by
  letI : DecidablePred (landauPred n) := Classical.decPred (landauPred n)
  have hbound : s.lcm ≤ n ^ n := by simpa [hsum] using multiset_lcm_le_pow_sum hs
  simpa [landau] using Nat.le_findGreatest (P := landauPred n) (m := s.lcm) (n := n ^ n)
    hbound ⟨s, hs, hsum, rfl⟩

private theorem replicate_one_lcm (k : ℕ) : (Multiset.replicate k (1 : ℕ)).lcm = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.lcm_cons, ih, lcm_eq_nat_lcm, Nat.lcm_one_left]

/-- **PROVED.** `g(n)` is attained by a partition of `n` into pairwise coprime prime powers
and ones. Every other partition of `n` has least common multiple at most that value. -/
theorem landau_attained_by_coprime_prime_powers (n : ℕ) :
    ∃ parts : Multiset ℕ,
      (∀ a ∈ parts, 0 < a) ∧
      parts.sum = n ∧
      (∀ a ∈ parts, a = 1 ∨ IsPrimePow a) ∧
      parts.Pairwise Nat.Coprime ∧
      parts.lcm = landau n ∧
      ∀ other : Multiset ℕ, (∀ a ∈ other, 0 < a) → other.sum = n → other.lcm ≤ parts.lcm := by
  classical
  obtain ⟨s, hs, hsum, hlcm⟩ := landau_spec n
  obtain ⟨factors, hpow, hpair, hlcmf, hsumf⟩ :=
    exists_coprime_prime_powers s n hs (le_of_eq hsum)
  let k := n - factors.sum
  let ones : Multiset ℕ := Multiset.replicate k 1
  let parts : Multiset ℕ := factors + ones
  have hk : factors.sum + k = n := Nat.add_sub_of_le hsumf
  have hpos : ∀ a ∈ parts, 0 < a := by
    intro a ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · obtain ⟨p, e, hp, he, rfl⟩ := hpow a ha
      exact pow_pos (Nat.pos_of_ne_zero hp.ne_zero) e
    · simp [ones, Multiset.mem_replicate] at ha
      omega
  have hsum_parts : parts.sum = n := by
    simp [parts, ones, Multiset.sum_add, Multiset.sum_replicate, hk]
  have hlcm_parts : parts.lcm = factors.lcm := by
    simp [parts, ones, Multiset.lcm_add, replicate_one_lcm]
  have hshape : ∀ a ∈ parts, a = 1 ∨ IsPrimePow a := by
    intro a ha
    rw [Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact Or.inr (hpow a ha)
    · exact Or.inl (Multiset.eq_of_mem_replicate ha)
  have hpair_parts : parts.Pairwise Nat.Coprime := by
    obtain ⟨lf, hlf, hlf_pair⟩ := hpair
    refine ⟨lf ++ List.replicate k 1, ?_, ?_⟩
    · simp only [parts, ones, hlf, ← Multiset.coe_replicate]
      exact Multiset.coe_add lf (List.replicate k 1)
    · rw [List.pairwise_append]
      refine ⟨hlf_pair, list_replicate_one_coprime k, ?_⟩
      intro a _ b hb
      rw [(List.mem_replicate.mp hb).2]
      exact Nat.coprime_one_right a
  refine ⟨parts, hpos, hsum_parts, hshape, hpair_parts, ?_, ?_⟩
  · rw [hlcm_parts, hlcmf, hlcm]
  · intro other hother hother_sum
    have hle := landau_is_greatest n other hother hother_sum
    rw [hlcm_parts, hlcmf, hlcm]
    exact hle

/-- **ILLUSTRATION.** Thirteen and seventeen, the familiar cicada periods, are coprime, so the
joint cycle has length `221`. This checks the arithmetic. It is not evidence for the thesis. -/
theorem cicada_thirteen_seventeen :
    Nat.Coprime 13 17 ∧ Nat.lcm 13 17 = 13 * 17 ∧ 13 * 17 = 221 := by
  decide

end Unification.PrimePeriodClocks
