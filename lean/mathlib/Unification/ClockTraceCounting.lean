import Unification.CyclicTimeRecord

/-!
# Counting logarithmic clock modes

The positive labels are `1,…,N`, including the stationary mode at label one.
A record with a nonzero component at each distinct energy can see all these
frequencies. A full trace of the 27-state control counts their microscopic
multiplicities. Two-level coherences instead have differences of energies.
-/

namespace Unification.ClockTraceCounting

open Finset Filter
open scoped BigOperators Topology ComplexConjugate

/-- Zero-based index for the frequency of positive integer label `k+1`. -/
noncomputable def mode (k : ℕ) : ℝ := Real.log ((k : ℝ) + 1)

theorem mode_strictMono : StrictMono mode := by
  intro j k h
  exact Real.log_lt_log (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

private def positiveLabel (k : ℕ) : ℕ+ := ⟨k+1, Nat.zero_lt_succ k⟩

noncomputable def distinctModes (N : ℕ) : Finset ℝ := (range N).image mode

/-- The ground spectator state leaves a channel at every original energy. The other
spectator states only change its multiplicity. -/
theorem all_labels_visible (n : ℕ+) :
    0 < CyclicTimeRecord.dressedMultiplicity n := by
  rw [CyclicTimeRecord.dressedMultiplicity_eq]
  omega

theorem distinct_count (N : ℕ) : (distinctModes N).card = N := by
  simp [distinctModes, Finset.card_image_of_injective _ mode_strictMono.injective]

/-- Dimension of the full dressed space up to and including integer label `N`. -/
def fullCount (N : ℕ) : ℕ :=
  ∑ k ∈ range N, CyclicTimeRecord.dressedMultiplicity (positiveLabel k)

theorem full_count_exact (N : ℕ) :
    fullCount N = N + 10 * (N/16) + 16 * (N/256) := by
  induction N with
  | zero => simp [fullCount]
  | succ N ih =>
    rw [fullCount, Finset.sum_range_succ, ← fullCount, ih,
      CyclicTimeRecord.dressedMultiplicity_eq]
    simp only [positiveLabel, PNat.mk_coe]
    by_cases h₁ : 16 ∣ N+1 <;> by_cases h₂ : 256 ∣ N+1 <;>
      simp [Nat.succ_div, h₁, h₂] <;> omega

/-- Integer bounds on the rounding error in the linear count. -/
theorem full_count_bounds (N : ℕ) :
    16 * fullCount N ≤ 27*N ∧ 27*N ≤ 16 * fullCount N + 405 := by
  rw [full_count_exact]
  omega

/-- Integer label corresponding to an actual angular-frequency cutoff. -/
noncomputable def cutoff (T : ℝ) : ℕ := ⌊Real.exp T⌋₊

theorem below_cutoff_iff (n : ℕ+) (T : ℝ) :
    Real.log (n : ℝ) ≤ T ↔ (n : ℕ) ≤ cutoff T := by
  rw [cutoff, Nat.le_floor_iff (Real.exp_pos T).le,
      Real.log_le_iff_le_exp (by exact_mod_cast n.pos)]

/-- Full frequency count has leading term `(27/16) exp T` and uniformly bounded error. -/
theorem full_count_at_frequency (T : ℝ) :
    0 ≤ 27/16 * Real.exp T - fullCount (cutoff T) ∧
    27/16 * Real.exp T - fullCount (cutoff T) < 27 := by
  have hlo : (16 : ℝ) * fullCount (cutoff T) ≤ 27*(cutoff T : ℝ) := by
    exact_mod_cast (full_count_bounds (cutoff T)).1
  have hhi : (27 : ℝ)*(cutoff T : ℝ) ≤ 16 * fullCount (cutoff T) + 405 := by
    exact_mod_cast (full_count_bounds (cutoff T)).2
  have hf : (cutoff T : ℝ) ≤ Real.exp T := Nat.floor_le (Real.exp_pos T).le
  have hg : Real.exp T < (cutoff T : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor <;> linarith

/-- Even the distinct direct-mode count eventually exceeds every constant times
`T log T`, the order of the Riemann–von Mangoldt zero-counting law. -/
theorem direct_count_dominates (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, C * (T * Real.log T) < ((distinctModes (cutoff T)).card : ℝ) := by
  have hExp := (Real.tendsto_exp_div_pow_atTop 2).eventually_gt_atTop (C + 1)
  filter_upwards [hExp, eventually_ge_atTop (1 : ℝ)] with T hexp hT
  have hpos : 0 < T := by linarith
  have hx : (C+1) * T^2 < Real.exp T :=
    (lt_div_iff₀ (sq_pos_of_pos hpos)).mp hexp
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hcomp : C * (T * Real.log T) ≤ C * (T*T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hpos.le) hC
  have hf : Real.exp T < (cutoff T : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [distinct_count]
  nlinarith [sq_nonneg (T - 1)]

/-- Every pair of accessible levels gives a possible matrix-unit coherence frequency. -/
noncomputable def gaps (N : ℕ) : Finset ℝ :=
  ((range N) ×ˢ (range N)).image (fun (p : ℕ × ℕ) ↦ mode p.1 - mode p.2)

theorem coherence_phase (j k : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (ShearClockGenerator.phase (mode k) t) *
        ShearClockGenerator.phase (mode j) t =
      ShearClockGenerator.phase (mode j - mode k) t := by
  unfold ShearClockGenerator.phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

theorem adjacent_gap_mem (k : ℕ) : mode (k+1) - mode k ∈ gaps (k+2) := by
  exact mem_image.mpr ⟨(k+1,k), mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (by omega)⟩, rfl⟩

theorem adjacent_gap_tends_to_zero :
    Tendsto (fun k ↦ mode (k+1) - mode k) atTop (𝓝 0) := by
  simpa [mode, Nat.cast_add] using
    (tendsto_add_atTop_iff_nat 1).2 Real.tendsto_log_nat_add_one_sub_log

/-- There are positive accessible coherence frequencies below every fixed resolution. -/
theorem unresolved_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∃ g ∈ gaps N, 0 < g ∧ g < ε := by
  obtain ⟨k, hk⟩ := (adjacent_gap_tends_to_zero.eventually_lt_const hε).exists
  exact ⟨k+2, _, adjacent_gap_mem k, sub_pos.mpr (mode_strictMono k.lt_succ_self), hk⟩

end Unification.ClockTraceCounting

#print axioms Unification.ClockTraceCounting.distinct_count
#print axioms Unification.ClockTraceCounting.full_count_exact
#print axioms Unification.ClockTraceCounting.full_count_at_frequency
#print axioms Unification.ClockTraceCounting.direct_count_dominates
#print axioms Unification.ClockTraceCounting.coherence_phase
#print axioms Unification.ClockTraceCounting.unresolved_gap
