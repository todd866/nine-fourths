import Chapters.S1_FirstFold

/-!
# Chapter 2: The Second Fold, Prime Oscillators, and the Hot/Cold Transition

Repeated independent folds expand storage capacity exponentially (`2^k` states, `k ln 2` nats),
and the second fold separates the whole into independent prime-frequency oscillators:

1. **Dimensional fold ladder (`fold_capacity_strictMono`, `uniformBits_entropy`):** each added
   fold dimension doubles distinguishable states and adds exactly `ln 2` nats (`1` bit) of capacity.
2. **Irrational frequency ratio (`log_three_div_log_two_irrational`):** proved directly from
   prime factorization (`2^a ≠ 3^b` for positive integers).
3. **Prime oscillator whole (`primeFlow` on `PrimeTorus = Nat.Primes → AddCircle (2π)`):**
   - `primeFlow_folds_once_globally`: total alignment of all primes occurs at `t = 0` and never
     again.
   - `primeFlow_injective`: the infinite-dimensional prime flow never repeats a state.
4. **Hot vs. Cold Bost–Connes phase transition (`bost_connes_hot_cold_transition`):**
   the Riemann partition series `∑ n^{-β}` diverges on the **hot side** (`β ≤ 1`, symmetric,
   unbounded thermal room) and converges on the **cold side** (`β > 1`, where separate prime
   oscillators crystallize into normalizable Boltzmann states).

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S2

open DimensionalUnification.S0
open scoped BigOperators

/-! ## Section 1: The Dimensional Fold Ladder -/

/-- `k` independent binary folds yield `2^k` distinguishable configurations. -/
theorem fold_state_count (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by
  simp

/-- Each added fold dimension strictly increases distinguishable state capacity. -/
theorem fold_capacity_strictMono {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    Fintype.card (Fin k₁ → Bool) < Fintype.card (Fin k₂ → Bool) := by
  simp only [fold_state_count]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) h

/-- Homogeneous distribution over `k` independent binary folds. -/
noncomputable def uniformBits (k : ℕ) : ProbDist (Fin k → Bool) :=
  ProbDist.uniform

/-- Each added fold dimension contributes exactly `ln 2` nats (`1` bit) of storage capacity. -/
theorem uniformBits_entropy (k : ℕ) :
    shannonEntropy (uniformBits k) = (k : ℝ) * Real.log 2 := by
  unfold uniformBits
  rw [shannonEntropy_uniform, fold_state_count]
  push_cast
  exact Real.log_pow 2 k

/-! ## Section 2: Irrational Prime Ratios and the Prime-Torus Whole -/

/-- **Irrationality of `log 3 / log 2`:** proved directly from unique divisibility by `2` and `3`. -/
theorem log_three_div_log_two_irrational : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨q, hq⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := hq.symm ▸ div_pos hlog3 hlog2
    exact_mod_cast this
  have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hq_pos))
  have hden_pos : 0 < q.den := q.pos
  have hq_real : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    have hnn : 0 ≤ q.num := (Rat.num_pos.mpr hq_pos).le
    have hi : q.num = (q.num.natAbs : ℤ) := by omega
    have hnum : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) hi
    rw [Rat.cast_def, hnum]
  have hmul : (q.den : ℝ) * Real.log 3 = (q.num.natAbs : ℝ) * Real.log 2 := by
    rw [hq_real] at hq
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have heq := (div_eq_div_iff hden_ne hlog2.ne').mp hq
    linarith
  have hexp : Real.exp ((q.den : ℝ) * Real.log 3) = Real.exp ((q.num.natAbs : ℝ) * Real.log 2) :=
    congrArg Real.exp hmul
  have hpow_real : ((3 : ℕ) ^ q.den : ℝ) = ((2 : ℕ) ^ q.num.natAbs : ℝ) := by
    have h3 : Real.exp ((q.den : ℝ) * Real.log 3) = (3 : ℝ) ^ q.den := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast]
    have h2 : Real.exp ((q.num.natAbs : ℝ) * Real.log 2) = (2 : ℝ) ^ q.num.natAbs := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rw [h3, h2] at hexp
    exact_mod_cast hexp
  have hpow_nat : 3 ^ q.den = 2 ^ q.num.natAbs := by exact_mod_cast hpow_real
  have hdvd : 3 ∣ 2 ^ q.num.natAbs := hpow_nat ▸ dvd_pow_self 3 hden_pos.ne'
  have hdvd2 : 3 ∣ 2 := (Nat.prime_three).dvd_of_dvd_pow hdvd
  norm_num at hdvd2

/-- Phase circle `ℝ / 2πℤ`. -/
abbrev Phase := AddCircle (2 * Real.pi)

/-- Infinite-dimensional prime oscillator torus: one circle per prime frequency `log p`. -/
abbrev PrimeTorus := Nat.Primes → Phase

/-- Flow along the prime oscillators at real label `t`: `p ↦ t · log p (mod 2π)`. -/
noncomputable def primeFlow (t : ℝ) (p : Nat.Primes) : Phase :=
  ↑(t * Real.log (p.val : ℝ))

private def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩
private def primeThree : Nat.Primes := ⟨3, Nat.prime_three⟩

theorem primeFlow_zero : primeFlow 0 = 0 := by
  ext p
  simp [primeFlow]

theorem primeFlow_sub (a b : ℝ) : primeFlow (a - b) = primeFlow a - primeFlow b := by
  ext p
  simp [primeFlow, sub_mul]

/-- **The whole folds once:** all prime oscillators align simultaneously iff `t = 0`. -/
theorem primeFlow_folds_once_globally (t : ℝ) : primeFlow t = 0 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ primeFlow_zero⟩
  by_contra ht
  have h2 : (↑(t * Real.log 2) : Phase) = 0 := by
    have := congrFun h primeTwo
    simpa [primeFlow, primeTwo] using this
  have h3 : (↑(t * Real.log 3) : Phase) = 0 := by
    have := congrFun h primeThree
    simpa [primeFlow, primeThree] using this
  obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h2
  obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp h3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have ha0 : (a : ℝ) ≠ 0 := by
    intro h0
    have : t * Real.log 2 = 0 := by rw [← ha, zsmul_eq_mul, h0, zero_mul]
    exact ht ((mul_eq_zero.mp this).resolve_right hlog2.ne')
  have hratio : Real.log 3 / Real.log 2 = (b : ℝ) / (a : ℝ) := by
    rw [zsmul_eq_mul] at ha hb
    rw [div_eq_div_iff hlog2.ne' ha0]
    have e1 : Real.log 3 * (a * (2 * Real.pi)) = Real.log 3 * (t * Real.log 2) := by rw [ha]
    have e2 : (b * (2 * Real.pi)) * Real.log 2 = (t * Real.log 3) * Real.log 2 := by rw [hb]
    have hmul : Real.log 3 * a * (2 * Real.pi) = b * Real.log 2 * (2 * Real.pi) := by linarith
    exact mul_right_cancel₀ hpi.ne' hmul
  exact log_three_div_log_two_irrational ⟨(b : ℚ) / (a : ℚ), by rw [hratio]; push_cast; rfl⟩

/-- **Non-repeating infinite-dimensional history:** distinct labels map to distinct states on the
prime torus. -/
theorem primeFlow_injective : Function.Injective primeFlow := by
  intro a b h
  have : primeFlow (a - b) = 0 := by rw [primeFlow_sub, h, sub_self]
  linarith [(primeFlow_folds_once_globally _).mp this]

/-! ## Section 3: Hot Side vs. Cold Side (Bost–Connes Phase Transition) -/

/-- **Bost–Connes hot/cold transition of the prime partition function `Z(β) = ∑ n^{-β}`:**
- **Hot side (`β ≤ 1`):** diverges (no normalizable equilibrium; collective hot phase).
- **Cold side (`1 < β`):** converges (normalizable Boltzmann state over prime-factorized
  integers; individual prime degrees of freedom separate). -/
theorem bost_connes_hot_cold_transition (β : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) ^ β)⁻¹) ↔ 1 < β :=
  Real.summable_nat_rpow_inv

/-- On the hot side (`β ≤ 1`), the partition series diverges. -/
theorem hot_side_diverges {β : ℝ} (hβ : β ≤ 1) :
    ¬ Summable (fun n : ℕ => ((n : ℝ) ^ β)⁻¹) :=
  fun h => (bost_connes_hot_cold_transition β).mp h |>.not_ge hβ

/-- On the cold side (`1 < β`), the partition series converges. -/
theorem cold_side_converges {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ => ((n : ℝ) ^ β)⁻¹) :=
  (bost_connes_hot_cold_transition β).mpr hβ

end DimensionalUnification.S2
