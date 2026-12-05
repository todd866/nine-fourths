import Unification.ClockRecordScale

/-! # The first occupied rank as the origin of a count record

The instrument counts levels up to cutoff y, with the first level calibrated
to y=1. It compares this count at two resolutions. We use u=log y oriented
toward increasing cutoffs. A translation h reads the earlier coordinate u−h.
These are operations on the record as a function of cutoff. They impose no
assumption about the reversibility of the Hamiltonian time evolution.
-/

namespace Unification.ClockRecordOrigin

open ClockTraceCounting ClockRecordScale Set

/-- Cumulative counts evaluated at the two experimental resolutions. -/
noncomputable def comparison (C : ℕ → ℕ) (k : ℕ) (y : ℝ) : ℝ :=
  (C ⌊y⌋₊ : ℝ)/k - C ⌊y/k⌋₊

/-- In rank units the number of distinct frequencies at angular frequency log y is floor(y). -/
theorem rank_at_cutoff {y : ℝ} (hy : 0 < y) : rank (Real.log y) = ⌊y⌋₊ := by
  rw [rank, distinct_count, cutoff, Real.exp_log hy]

/-- Subtraction from any linear reference followed by resolution comparison cancels that reference. -/
noncomputable def residual (C : ℕ → ℕ) (R x : ℝ) : ℝ := R/x - C ⌊1/x⌋₊

theorem comparison_from_residual (C : ℕ → ℕ) (R : ℝ) {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : 0 < x) :
    residual C R (k*x) - residual C R x / k = comparison C k (1/x) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold residual comparison
  rw [show 1/((k : ℝ)*x) = (1/x)/k by field_simp]
  field_simp [hk'.ne', hx.ne']
  ring

/-- Only the empty count and the first occupied rank are needed for the boundary. -/
structure FirstRank (C : ℕ → ℕ) : Prop where
  empty : C 0 = 0
  first : C 1 = 1

theorem both_first_rank :
    FirstRank (fun n => (distinctModes n).card) ∧ FirstRank fullCount := by
  constructor
  · exact ⟨distinct_count 0, distinct_count 1⟩
  · constructor <;> norm_num [full_count_exact]

theorem comparison_before {C : ℕ → ℕ} (hC : FirstRank C) {k : ℕ} (hk : 1 ≤ k)
    {y : ℝ} (hy : 0 ≤ y) (hy₁ : y < 1) : comparison C k y = 0 := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : y/(k : ℝ) < 1 := (div_le_self hy hkr).trans_lt hy₁
  simp [comparison, Nat.floor_eq_zero.mpr hy₁, Nat.floor_eq_zero.mpr hlo, hC.empty]

/-- The first bin is an interval of positive width with nonzero signal at every point. -/
theorem comparison_first_bin {C : ℕ → ℕ} (hC : FirstRank C) {k : ℕ} (hk : 2 ≤ k)
    {y : ℝ} (hy : 1 ≤ y) (hy₂ : y < 2) : comparison C k y = 1/(k : ℝ) := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : 0 < (k : ℝ) := by linarith
  have h₁ : ⌊y⌋₊ = 1 := (Nat.floor_eq_iff' one_ne_zero).mpr (by norm_num; exact ⟨hy,hy₂⟩)
  have h₀ : ⌊y/(k : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hk').mpr (hy₂.trans_le hkr))
  simp [comparison, h₁, h₀, hC.empty, hC.first]

noncomputable def logRecord (C : ℕ → ℕ) (k : ℕ) (u : ℝ) : ℝ := comparison C k (Real.exp u)

/-- Multiplying the cutoff by 1/n is precisely a delay by log n. -/
theorem resolution_delay (C : ℕ → ℕ) (k : ℕ) (n : ℕ+) (u : ℝ) :
    logRecord C k (u - Real.log (n : ℝ)) = comparison C k (Real.exp u / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  simp [logRecord, Real.exp_sub, Real.exp_log hn]

/-- An advance by a negative h leaks into an open interval of pre-origin cutoffs. -/
theorem advance_leaks {C : ℕ → ℕ} (hC : FirstRank C) {k : ℕ} (hk : 2 ≤ k)
    {h : ℝ} (hh : h < 0) :
    h < min 0 (h + Real.log 2) ∧ ∀ u ∈ Ioo h (min 0 (h + Real.log 2)),
      u < 0 ∧ logRecord C k (u-h) = 1/(k : ℝ) := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨lt_min hh (by linarith), ?_⟩
  intro u hu
  refine ⟨hu.2.trans_le (min_le_left _ _), comparison_first_bin hC hk ?_ ?_⟩
  · exact Real.one_le_exp (sub_nonneg.mpr hu.1.le)
  · rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_exp.mpr (by linarith [hu.2.trans_le (min_le_right _ _)])

theorem zero_before_iff_delay {C : ℕ → ℕ} (hC : FirstRank C) {k : ℕ} (hk : 2 ≤ k) (h : ℝ) :
    (∀ u < 0, logRecord C k (u-h) = 0) ↔ 0 ≤ h := by
  constructor
  · intro hzero
    by_contra! hh
    obtain ⟨hlt, hleak⟩ := advance_leaks hC hk hh
    obtain ⟨u, hu, hu'⟩ := exists_between hlt
    obtain ⟨hneg, he⟩ := hleak u ⟨hu,hu'⟩
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (one_div_pos.mpr hk').ne' (he.symm.trans (hzero u hneg))
  · intro hh u hu
    exact comparison_before hC (by omega) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))

/-- A spectator with multiplicities 1, b+b³, b⁴ at scales 1, b⁴, (b⁴)². -/
def familyCount (b n : ℕ) : ℕ :=
  n + (b + b^3) * (n/b^4) + b^4 * (n/(b^4)^2)

theorem family_two (n : ℕ) : familyCount 2 n = fullCount n := by
  rw [full_count_exact]
  norm_num [familyCount]

private theorem large_scale {b : ℕ} (hb : 2 ≤ b) : b^4 < (b^4)^2 := by
  have h : 1 < b^4 := one_lt_pow' (by omega : 1 < b) (by decide)
  simpa using Nat.pow_lt_pow_right h (by decide : 1 < 2)

theorem family_before {b n : ℕ} (hb : 2 ≤ b) (hn : n < b^4) : familyCount b n = n := by
  simp [familyCount, Nat.div_eq_of_lt hn, Nat.div_eq_of_lt (hn.trans (large_scale hb))]

theorem family_first {b : ℕ} (hb : 2 ≤ b) :
    familyCount b (b^4) = b^4 + (b+b^3) := by
  have hp : 0 < b^4 := pow_pos (by omega) _
  simp [familyCount, Nat.div_self hp, Nat.div_eq_of_lt (large_scale hb)]

/-- The first discrepancy persists at every higher rank. -/
theorem family_eq_iff {b n : ℕ} (hb : 2 ≤ b) : familyCount b n = n ↔ n < b^4 := by
  refine ⟨?_, family_before hb⟩
  intro he
  by_contra! hle
  have hp : 0 < b^4 := pow_pos (by omega) _
  have hdiv : 1 ≤ n/b^4 := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hle)
  have hterm : 0 < (b+b^3) * (n/b^4) := Nat.mul_pos (by omega) hdiv
  unfold familyCount at he
  omega

/-- The count comparison also agrees at every real cutoff below the first extra state. -/
theorem family_comparison_before {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    {y : ℝ} (hy : 0 ≤ y) (hbound : y < (b^4 : ℕ)) :
    comparison (familyCount b) k y = comparison id k y := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : ⌊y⌋₊ < b^4 := (Nat.floor_lt hy).mpr hbound
  have hdiv : ⌊y/(k : ℝ)⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (div_le_self hy hkr)
  simp only [comparison, family_before hb hsmall, family_before hb (hdiv.trans_lt hsmall), id_eq]

/-- No finite initial count record distinguishes all members of this family from the bare gas. -/
theorem finite_prefix (N : ℕ) :
    ∃ b : ℕ, 2 ≤ b ∧ N < b^4 ∧ (∀ n ≤ N, familyCount b n = n) ∧
      familyCount b (b^4) = b^4 + (b+b^3) := by
  let b := N+2
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hpow : b ≤ b^4 := by
    simpa using pow_le_pow_right' (by omega : 1 ≤ b) (by decide : 1 ≤ 4)
  have hN : N < b^4 := lt_of_lt_of_le (by dsimp [b]; omega : N < b) hpow
  exact ⟨b,hb,hN,fun n hn => family_before hb (hn.trans_lt hN), family_first hb⟩

end Unification.ClockRecordOrigin

#print axioms Unification.ClockRecordOrigin.rank_at_cutoff
#print axioms Unification.ClockRecordOrigin.comparison_from_residual
#print axioms Unification.ClockRecordOrigin.both_first_rank
#print axioms Unification.ClockRecordOrigin.comparison_before
#print axioms Unification.ClockRecordOrigin.comparison_first_bin
#print axioms Unification.ClockRecordOrigin.resolution_delay
#print axioms Unification.ClockRecordOrigin.advance_leaks
#print axioms Unification.ClockRecordOrigin.zero_before_iff_delay
#print axioms Unification.ClockRecordOrigin.family_two
#print axioms Unification.ClockRecordOrigin.family_before
#print axioms Unification.ClockRecordOrigin.family_first
#print axioms Unification.ClockRecordOrigin.family_eq_iff
#print axioms Unification.ClockRecordOrigin.family_comparison_before
#print axioms Unification.ClockRecordOrigin.finite_prefix
