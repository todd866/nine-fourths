import Mathlib.NumberTheory.PrimeCounting
import Unification.DimensionalPulse
import Unification.PrimeClockGap
import Unification.PrimonGas

/-!
# The prime pulse

A positive integer lifts to its finitely supported prime factorization. The collapse
sums the log-prime phases at unit time. Exact records distinguish all occupations,
while bounded readouts can identify different lifted states.
-/

namespace Unification.PrimePulse

open DimensionalPulse Primes
open scoped BigOperators

/-- Sum the prime phases `v p * log p` over the occupied modes. -/
noncomputable abbrev primeRecord : PrimeSpace → ℝ := gasEnergy

/-- Lift by `Nat.factorization` restricted to primes, then read the phase sum. -/
noncomputable def primePulse : Pulse ℕ+ PrimeSpace ℝ where
  lift := primeFactorization
  lift_injective := primeFactorization_bijective.injective
  evolve := id
  collapse := primeRecord

theorem primePulse_record_eq_log (n : ℕ+) : primePulse.record n = Real.log (n : ℝ) :=
  gasEnergy_factorization n

/-- Unique factorization and strict monotonicity of log recover every exponent. -/
theorem primeRecord_injective : Function.Injective primeRecord := by
  intro v w h
  change PrimonGas.energy v = PrimonGas.energy w at h
  rw [PrimonGas.energy_eq_log v, PrimonGas.energy_eq_log w] at h
  have hv : (0 : ℝ) < (ofPrimeFinsupp v : ℝ) := Nat.cast_pos.mpr (ofPrimeFinsupp v).pos
  have hw : (0 : ℝ) < (ofPrimeFinsupp w : ℝ) := Nat.cast_pos.mpr (ofPrimeFinsupp w).pos
  exact ofPrimeFinsupp_injective (PNat.eq (Nat.cast_injective (Real.strictMonoOn_log.injOn hv hw h)))

/-- Every exact record class consists of one positive integer. -/
theorem primePulse_code_trivial (m n : ℕ+) : primePulse.code m n ↔ m = n := by
  refine primePulse.code_iff.trans ⟨?_, congrArg primePulse.record⟩
  exact fun h => primePulse.lift_injective (primeRecord_injective h)

/-- The inverse product of the prime powers at the coordinatewise difference
heights is a positive lower bound for the gap between two distinct records. -/
theorem primeRecord_gap (v w : PrimeSpace) (hvw : v ≠ w) :
    let grain := (∏ p ∈ v.support ∪ w.support, (p.val : ℝ) ^
      ((v p : ℤ) - (w p : ℤ)).natAbs)⁻¹
    0 < grain ∧ grain ≤ |primeRecord v - primeRecord w| := by
  classical
  dsimp only
  let S := v.support ∪ w.support
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let p (i : Fin (Fintype.card S)) : ℕ := (e i).val.val
  let a (q : Nat.Primes) : ℤ := (v q : ℤ) - (w q : ℤ)
  have ha : (fun i => a (e i).val) ≠ 0 := by
    intro h
    apply hvw
    ext q
    by_cases hq : q ∈ S
    · have hzero : a q = 0 := by simpa using congrFun h (e.symm ⟨q, hq⟩)
      exact Int.ofNat_inj.mp (sub_eq_zero.mp hzero)
    · have hn : q ∉ v.support ∧ q ∉ w.support := by simpa [S] using hq
      rw [Finsupp.notMem_support_iff.mp hn.1, Finsupp.notMem_support_iff.mp hn.2]
  have hsum (u : PrimeSpace) (hu : u.support ⊆ S) :
      primeRecord u = ∑ q ∈ S, (u q : ℝ) * Real.log q.val := by
    change (∑ q ∈ u.support, (u q : ℝ) * Real.log q.val) = _
    exact Finset.sum_subset hu fun q _ hq => by
      rw [Finsupp.notMem_support_iff.mp hq, Nat.cast_zero, zero_mul]
  have hdiff : primeRecord v - primeRecord w = ∑ q ∈ S, (a q : ℝ) * Real.log q.val := by
    rw [hsum v Finset.subset_union_left, hsum w Finset.subset_union_right, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp [a, sub_mul]
  have hgap := PrimeClockGap.abs_sum_int_mul_log_prime_ge p (fun i => (e i).val.prop)
    (fun _ _ h => e.injective (Subtype.ext (Subtype.ext h))) (fun i => a (e i).val) ha
  have hprod : (∏ i, (p i : ℝ) ^ (a (e i).val).natAbs) =
      ∏ q ∈ S, (q.val : ℝ) ^ (a q).natAbs :=
    (e.prod_comp (fun q : S => (q.val.val : ℝ) ^ (a q.val).natAbs)).trans
      (Finset.prod_coe_sort S (fun q : Nat.Primes => (q.val : ℝ) ^ (a q).natAbs))
  have hsum' : (∑ i, (a (e i).val : ℝ) * Real.log (p i)) =
      ∑ q ∈ S, (a q : ℝ) * Real.log q.val :=
    (e.sum_comp (fun q : S => (a q.val : ℝ) * Real.log q.val.val)).trans
      (Finset.sum_coe_sort S (fun q : Nat.Primes => (a q : ℝ) * Real.log q.val))
  rw [hprod, hsum', ← hdiff] at hgap
  exact ⟨inv_pos.mpr (Finset.prod_pos fun q _ => pow_pos (Nat.cast_pos.mpr q.prop.pos) _), hgap⟩

/-- Apply the finite-collapse bound to the prime lifts of the first `N` states. -/
private theorem window_collision {N : ℕ} {R : Type*} [Finite R] (read : PrimeSpace → R)
    (h : Nat.card R < N) :
    ∃ m n : ℕ+, (m : ℕ) ≤ N ∧ (n : ℕ) ≤ N ∧ m ≠ n ∧
      read (primePulse.evolved m) = read (primePulse.evolved n) := by
  let state (i : Fin N) : ℕ+ := ⟨i.val + 1, Nat.zero_lt_succ _⟩
  have hstate : Function.Injective state := fun i j hij =>
    Fin.ext (Nat.succ.inj (congrArg PNat.val hij))
  let p : Pulse (Fin N) PrimeSpace R :=
    { lift := primePulse.lift ∘ state
      lift_injective := primePulse.lift_injective.comp hstate
      evolve := id
      collapse := read }
  have hcard : Nat.card (Set.range p.evolved) = N :=
    (Nat.card_congr (Equiv.ofInjective p.evolved p.lift_injective).symm).trans (Nat.card_fin N)
  obtain ⟨i, j, _, hij, heq⟩ := p.collapse_forces_collision (hcard.symm ▸ h)
  exact ⟨state i, state j, i.isLt, j.isLt, fun hn => hij (congrArg primePulse.evolved hn), heq⟩

/-- Rounding down to the grid `δℤ` uses at most `⌊log N / δ⌋ + 1` cells on
the first `N` states. If `N` exceeds `log N / δ + 1`, two states share a cell. -/
theorem prime_finite_readout_collides {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN : Real.log (N : ℝ) / δ + 1 < N) :
    ∃ m n : ℕ+, (m : ℕ) ≤ N ∧ (n : ℕ) ≤ N ∧ m ≠ n ∧
      (⌊primePulse.record m / δ⌋₊ : ℝ) * δ = (⌊primePulse.record n / δ⌋₊ : ℝ) * δ := by
  let B := ⌊Real.log (N : ℝ) / δ⌋₊
  let read (v : PrimeSpace) : Fin (B + 1) :=
    ⟨min ⌊primeRecord v / δ⌋₊ B, Nat.lt_succ_of_le (min_le_right ..)⟩
  have hcount : Nat.card (Fin (B + 1)) < N := by
    rw [Nat.card_fin]
    have hfloor : (B : ℝ) ≤ Real.log (N : ℝ) / δ :=
      Nat.floor_le (div_nonneg (Real.log_natCast_nonneg N) hδ.le)
    have hlt : (B : ℝ) + 1 < (N : ℝ) := (add_le_add hfloor le_rfl).trans_lt hN
    exact_mod_cast hlt
  have hindex (n : ℕ+) (hn : (n : ℕ) ≤ N) :
      (read (primePulse.evolved n)).val = ⌊primePulse.record n / δ⌋₊ := by
    change min ⌊primePulse.record n / δ⌋₊ B = _
    apply min_eq_left
    apply Nat.floor_mono
    rw [primePulse_record_eq_log]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr n.pos) (Nat.cast_le.mpr hn)) hδ.le
  obtain ⟨m, n, hm, hn, hmn, heq⟩ := window_collision read hcount
  have hi := congrArg Fin.val heq
  rw [hindex m hm, hindex n hn] at hi
  exact ⟨m, n, hm, hn, hmn, congrArg (fun k : ℕ => (k : ℝ) * δ) hi⟩

/-- Keeping the primes up to `P` and capping their exponents at `H` gives at
most `(H + 1) ^ (P.primesLE.card)` records. -/
theorem prime_truncation_collides {N : ℕ} (P H : ℕ)
    (hN : (H + 1) ^ (P.primesLE.card) < N) :
    ∃ m n : ℕ+, (m : ℕ) ≤ N ∧ (n : ℕ) ≤ N ∧ m ≠ n ∧
      ∀ p : Nat.Primes, p.val ≤ P → min (primePulse.lift m p) H = min (primePulse.lift n p) H := by
  let read (v : PrimeSpace) (p : P.primesLE) : Fin (H + 1) :=
    ⟨min (v ⟨p.val, Nat.prime_of_mem_primesLE p.prop⟩) H, Nat.lt_succ_of_le (min_le_right ..)⟩
  have hcount : Nat.card (P.primesLE → Fin (H + 1)) < N := by
    simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_finsetCard] using hN
  obtain ⟨m, n, hm, hn, hmn, heq⟩ := window_collision read hcount
  refine ⟨m, n, hm, hn, hmn, fun p hp => ?_⟩
  exact congrArg Fin.val (congrFun heq ⟨p.val, Nat.mem_primesLE.mpr ⟨hp, p.prop⟩⟩)

/-- If all retained exponents on the window are already at most `H`, their
uncapped projection also collides under the same cardinality bound. -/
theorem prime_truncation_collides_of_bounded {N : ℕ} (P H : ℕ)
    (hN : (H + 1) ^ (P.primesLE.card) < N)
    (hH : ∀ n : ℕ+, (n : ℕ) ≤ N → ∀ p : Nat.Primes, p.val ≤ P → primePulse.lift n p ≤ H) :
    ∃ m n : ℕ+, (m : ℕ) ≤ N ∧ (n : ℕ) ≤ N ∧ m ≠ n ∧
      ∀ p : Nat.Primes, p.val ≤ P → primePulse.lift m p = primePulse.lift n p := by
  obtain ⟨m, n, hm, hn, hmn, heq⟩ := prime_truncation_collides P H hN
  exact ⟨m, n, hm, hn, hmn, fun p hp => by
    simpa only [min_eq_left (hH m hm p hp), min_eq_left (hH n hn p hp)] using heq p hp⟩

/-- The occupation partition and the pulse's Boltzmann sum agree by reindexing. -/
theorem primon_partition_is_record_sum (β : ℝ) :
    PrimonGas.partition β = ∑' n : ℕ+, Real.exp (-β * primePulse.record n) :=
  ((Equiv.ofBijective primeFactorization primeFactorization_bijective).tsum_eq
    (fun v : PrimeSpace => Real.exp (-β * primeRecord v))).symm

/-- The Boltzmann sum over records is the Dirichlet series over positive integers. -/
theorem prime_record_sum_eq_dirichlet (β : ℝ) :
    (∑' n : ℕ+, Real.exp (-β * primePulse.record n)) = ∑' n : ℕ+, (n : ℝ) ^ (-β) :=
  gasPartition_eq_tsum_rpow β

/-- The pulse's Boltzmann weights are summable exactly for `β > 1`. -/
theorem prime_record_weights_summable_iff (β : ℝ) :
    Summable (fun n : ℕ+ => Real.exp (-β * primePulse.record n)) ↔ 1 < β :=
  ((Equiv.ofBijective primeFactorization primeFactorization_bijective).summable_iff).trans
    (PrimonGas.summable_occupation_weights_iff β)

/-- At inverse temperature `β > 1` the pulse's Boltzmann sum equals `ζ(β)`. -/
theorem prime_record_sum_eq_zeta {β : ℝ} (hβ : 1 < β) :
    Complex.ofReal (∑' n : ℕ+, Real.exp (-β * primePulse.record n)) = riemannZeta (β : ℂ) := by
  rw [← primon_partition_is_record_sum]
  exact PrimonGas.partition_eq_zeta hβ

end Unification.PrimePulse
