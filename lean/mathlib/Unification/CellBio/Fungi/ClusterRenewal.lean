import Unification.Spine.LeslieMatrix

/-!
# Recruitment timing in a cluster life cycle

Compare successful recruits by age of the parent cluster. A uniform
one-step delay and a common multiplier on viable recruitment are model
assumptions. Neither a benefit of cell loss nor a delay follows from
fragmentation alone. Rates are roots of the discrete renewal equation.
-/

namespace CellBio.Fungi.ClusterRenewal

open Real Unification.Spine.LeslieMatrix

variable {n : ℕ} {m : Fin n → ℝ} {q : Fin (n + 1) → ℝ} {k r s : ℝ}

theorem delayed_sum (hz : q 0 = 0) (hd : ∀ i : Fin n, q i.succ = k * m i) :
    charSum q r = k * exp (-r) * charSum m r := by
  unfold charSum
  rw [Fin.sum_univ_succ, hz, zero_mul, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    show -(r * ((i.val : ℝ) + 1 + 1)) = -r + -(r * ((i.val : ℝ) + 1)) by ring,
    Real.exp_add]
  ring

theorem delayed_admissible (hm : AdmissibleWeights m) (hk : 0 < k)
    (hz : q 0 = 0) (hd : ∀ i : Fin n, q i.succ = k * m i) :
    AdmissibleWeights q := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_of_eq hz.symm
    · rw [hd]
      exact mul_nonneg hk.le (hm.nonneg j)
  · rw [← charSum_zero, delayed_sum hz hd, charSum_zero]
    exact mul_pos (mul_pos hk (exp_pos _)) hm.total_pos

theorem delay_threshold (hm : AdmissibleWeights m) (hk : 0 < k)
    (hz : q 0 = 0) (hd : ∀ i : Fin n, q i.succ = k * m i)
    (hr : charSum m r = 1) (hs : charSum q s = 1) :
    r < s ↔ exp r < k := by
  have hq := delayed_admissible hm hk hz hd
  rw [← (charSum_strictAnti hq).lt_iff_gt, hs, delayed_sum hz hd, hr,
    mul_one, exp_neg, ← div_eq_mul_inv]
  exact (lt_div_iff₀ (exp_pos r)).trans (by rw [one_mul])

/-- At fixed offspring budget, each new fragment costs a fraction c of
the old amount and survives at a fraction p of the old probability. -/
theorem budget_threshold (hm : AdmissibleWeights m) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hz : q 0 = 0)
    (hd : ∀ i : Fin n, q i.succ = p / c * m i)
    (hr : charSum m r = 1) (hs : charSum q s = 1) :
    r < s ↔ exp r * c < p :=
  (delay_threshold hm (div_pos hp hc) hz hd hr hs).trans (lt_div_iff₀ hc)

#print axioms delayed_sum
#print axioms delayed_admissible
#print axioms delay_threshold
#print axioms budget_threshold

end CellBio.Fungi.ClusterRenewal
