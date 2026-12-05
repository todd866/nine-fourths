import Unification.CyclicTimeRecord

/-!
# A dyadic sector measurement at the Bost–Connes critical point

Write `Pₖ = μ_(2^k) μ_(2^k)^*` for the projection onto multiples of `2^k`.
The operator-algebraic inputs are the KMS tail law for these projections and
an independent 27-state Gibbs spectator. The tail law is explicit in
`KMSTail`, and the product of probabilities is explicit in `joint`. The
measurement of total dyadic valuation uses both systems. Copies inside a
spectator level are distinguished by their microscopic labels.
-/

namespace Unification.CriticalClockSectors

open CyclicTimeRecord
open scoped BigOperators

noncomputable def ratio (β : ℝ) := Real.exp (-β * Real.log 2)

theorem ratio_bounds {β : ℝ} (hβ : 0 < β) : 0 < ratio β ∧ ratio β < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact mul_neg_of_neg_of_pos (by simpa using hβ) (Real.log_pos (by norm_num))

@[simp] theorem critical_ratio : ratio 1 = 1/2 := by
  norm_num [ratio, Real.exp_neg, Real.exp_log]

/-- These are the two identities needed from a BC equilibrium state:
`φ(P₀)=1` and `φ(Pₖ₊₁)=2⁻ᵝ φ(Pₖ)`. -/
structure KMSTail (β : ℝ) where
  tail : ℕ → ℝ
  normalized : tail 0 = 1
  step : ∀ k, tail (k+1) = ratio β * tail k

variable {β : ℝ}

theorem tail_eq (T : KMSTail β) (k : ℕ) : T.tail k = ratio β ^ k := by
  induction k with
  | zero => simpa using T.normalized
  | succ k ih => rw [T.step, ih, pow_succ, mul_comm]

/-- The bare measurement is the difference of two nested tail projections. -/
noncomputable def baseExact (T : KMSTail β) (k : ℕ) : ℝ := T.tail k - T.tail (k+1)

theorem baseExact_eq (T : KMSTail β) (k : ℕ) :
    baseExact T k = (1-ratio β) * ratio β ^ k := by
  rw [baseExact, T.step, tail_eq]
  ring

def shift : Ancilla → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 4
  | .inr (.inr _) => 8

theorem scale_eq (a : Ancilla) : scale a = 2 ^ shift a := by
  rcases a with a | a | a <;> rfl

/-- Real Gibbs normalization for the finite spectator. -/
noncomputable def normalization (β : ℝ) : ℝ := 1 + 10 * ratio β^4 + 16 * ratio β^8

theorem normalization_pos (β : ℝ) : 0 < normalization β := by
  unfold normalization ratio
  positivity

theorem gibbs_factor (β : ℝ) :
    (normalization β : ℂ) = PrimeGasControl.factor (β : ℂ) := by
  rw [← ancilla_partition]
  have ha (a : Ancilla) : Complex.exp (-(β : ℂ) * (Real.log (scale a) : ℂ)) =
      ((ratio β ^ shift a : ℝ) : ℂ) := by
    rw [scale_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ratio, ← Real.exp_nat_mul]
    rw [Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  simp_rw [ha]
  simp [Fintype.sum_sum_type, shift, normalization, nsmul_eq_mul]
  ring

noncomputable def spectator (β : ℝ) (a : Ancilla) : ℝ := ratio β ^ shift a / normalization β

/-- The three spectator sectors have respective thermal masses `16/27, 10/27, 1/27`
at the critical point. -/
theorem critical_spectator :
    spectator 1 (.inl ()) = 16/27 ∧
    (∑ j : Fin 10, spectator 1 (.inr (.inl j))) = 10/27 ∧
    (∑ j : Fin 16, spectator 1 (.inr (.inr j))) = 1/27 := by
  norm_num [spectator, normalization, shift]

theorem spectator_normalized (β : ℝ) : ∑ a : Ancilla, spectator β a = 1 := by
  simp only [spectator, ← Finset.sum_div, Fintype.sum_sum_type, shift, pow_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_unique, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
    Nat.cast_ofNat, one_mul]
  apply (div_eq_one_iff_eq (normalization_pos β).ne').mpr
  unfold normalization
  ring

/-- A spectator microstate of shift `r` is compatible with total valuation `v`
if `r ≤ v`. Independence lets us multiply its Gibbs weight by the base probability. -/
noncomputable def joint (T : KMSTail β) (v : ℕ) (a : Ancilla) : ℝ :=
  if shift a ≤ v then baseExact T (v-shift a) * spectator β a else 0

noncomputable def dressedExact (T : KMSTail β) (v : ℕ) : ℝ := ∑ a : Ancilla, joint T v a

def eligible (v : ℕ) : ℕ := ∑ a : Ancilla, if shift a ≤ v then 1 else 0

theorem eligible_eq (v : ℕ) :
    eligible v = 1 + (if 4 ≤ v then 10 else 0) + (if 8 ≤ v then 16 else 0) := by
  by_cases h₄ : 4 ≤ v <;> by_cases h₈ : 8 ≤ v <;>
    simp [eligible, Fintype.sum_sum_type, shift, h₄, h₈]

theorem joint_eq (T : KMSTail β) (v : ℕ) (a : Ancilla) :
    joint T v a = if shift a ≤ v then baseExact T v / normalization β else 0 := by
  unfold joint
  split_ifs with h
  · rw [baseExact_eq, baseExact_eq, spectator]
    rw [show (1 - ratio β) * ratio β^(v-shift a) * (ratio β^(shift a) / normalization β) =
      (1 - ratio β) * (ratio β^(v-shift a) * ratio β^(shift a)) / normalization β by ring]
    rw [← pow_add, Nat.sub_add_cancel h]
  · rfl

theorem dressedExact_eq (T : KMSTail β) (v : ℕ) :
    dressedExact T v = eligible v * (baseExact T v / normalization β) := by
  unfold dressedExact eligible
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [joint_eq]
  split_ifs <;> simp

/-- Conditioning on a measured valuation gives equal weights to every allowed
microscopic spectator state at all positive temperatures. -/
theorem conditioned_microstate {β : ℝ} (hβ : 0 < β) (T : KMSTail β) (v : ℕ)
    (a : Ancilla) (ha : shift a ≤ v) :
    joint T v a / dressedExact T v = 1 / (eligible v : ℝ) := by
  have hbase : 0 < baseExact T v := by
    rw [baseExact_eq]
    exact mul_pos (sub_pos.mpr (ratio_bounds hβ).2) (pow_pos (ratio_bounds hβ).1 _)
  have hunit := div_pos hbase (normalization_pos β)
  have hel : 0 < eligible v := by rw [eligible_eq]; omega
  have hel' : (eligible v : ℝ) ≠ 0 := by exact_mod_cast hel.ne'
  rw [joint_eq, ite_eq_left ha, dressedExact_eq]
  field_simp [hunit.ne', hel', (normalization_pos β).ne', hbase.ne']

theorem critical_total_four (T : KMSTail 1) :
    baseExact T 4 = 1/32 ∧ dressedExact T 4 = 11/54 := by
  norm_num [dressedExact_eq, baseExact_eq, normalization, eligible_eq]

theorem conditioned_first_excited {β : ℝ} (hβ : 0 < β) (T : KMSTail β) :
    (∑ j : Fin 10, joint T 4 (.inr (.inl j)) / dressedExact T 4) = 10/11 := by
  calc
    _ = ∑ _ : Fin 10, 1 / (eligible 4 : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ conditioned_microstate hβ T 4 (.inr (.inl j)) (Nat.le_refl 4)
    _ = _ := by norm_num [eligible_eq]

end Unification.CriticalClockSectors

#print axioms Unification.CriticalClockSectors.gibbs_factor
#print axioms Unification.CriticalClockSectors.critical_spectator
#print axioms Unification.CriticalClockSectors.critical_total_four
#print axioms Unification.CriticalClockSectors.conditioned_microstate
#print axioms Unification.CriticalClockSectors.conditioned_first_excited
