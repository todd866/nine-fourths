import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Timing jitter and bits per slow cycle

The timing model places ordered marks in `[0, T)`. Each mark can be read
anywhere in its closed radius-`σ` window. The windows must be disjoint for
the reading to identify the mark.

Reading: At a fixed cycle duration the bit bound grows without limit only
as the jitter radius tends to zero. Unlimited precision in the whole can
coexist with finite precision in every record with positive jitter.
-/

namespace Unification.JitterCapacity

open Set

/-- The possible readings of a mark at time `t` under bounded timing jitter. -/
def window (σ t : ℝ) : Set ℝ := Icc (t - σ) (t + σ)

/-- An ordered one-mark code in a single slow cycle, with disjoint reading windows. -/
structure IsJitterCode {m : ℕ} (T σ : ℝ) (marks : Fin m → ℝ) : Prop where
  ordered : StrictMono marks
  inCycle : ∀ i, marks i ∈ Ico 0 T
  disjointWindows : Pairwise fun i j => Disjoint (window σ (marks i)) (window σ (marks j))

private theorem separation {σ s t : ℝ} (hσ : 0 < σ) (hst : s < t)
    (hdisjoint : Disjoint (window σ s) (window σ t)) : 2 * σ < t - s := by
  by_contra! h
  have hs : s + σ ∈ window σ s := ⟨by linarith, le_rfl⟩
  have ht : s + σ ∈ window σ t := ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp hdisjoint hs ht

/-- The gaps between successive marks fit strictly inside the cycle, giving a floor bound. -/
theorem max_marks {T σ : ℝ} {m : ℕ} {marks : Fin m → ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (code : IsJitterCode T σ marks) :
    ((m - 1 : ℕ) : ℝ) * (2 * σ) < T ∧ m ≤ ⌊T / (2 * σ)⌋₊ + 1 := by
  cases m with
  | zero => omega
  | succ n =>
    have hmono : Monotone (fun i : Fin (n + 1) => marks i - (i : ℝ) * (2 * σ)) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hij : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have hgap := separation hσ (code.ordered hij) (code.disjointWindows hij.ne)
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
      linarith
    have hspan := hmono (Fin.zero_le (Fin.last n))
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, Fin.val_last] at hspan
    have hfit : (n : ℝ) * (2 * σ) < T := by
      linarith [(code.inCycle 0).1, (code.inCycle (Fin.last n)).2]
    have hfloor : n ≤ ⌊T / (2 * σ)⌋₊ :=
      Nat.le_floor ((lt_div_iff₀ (by positivity)).mpr hfit).le
    exact ⟨by simpa using hfit, Nat.succ_le_succ hfloor⟩

/-- Spacing marks by `2 * σ + ε` realizes the stated count, starting at time zero. -/
theorem achievable {T σ ε : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hε : 0 < ε) :
    IsJitterCode T σ (fun i : Fin ⌊T / (2 * σ + ε)⌋₊ => (i : ℝ) * (2 * σ + ε)) := by
  let step := 2 * σ + ε
  let m := ⌊T / step⌋₊
  let marks (i : Fin m) := (i : ℝ) * step
  change IsJitterCode T σ marks
  have hstep : 0 < step := by
    dsimp [step]
    positivity
  have hfloor : (m : ℝ) ≤ T / step := Nat.floor_le (div_nonneg hT.le hstep.le)
  have hdisjoint (i j : Fin m) (hij : i < j) :
      Disjoint (window σ (marks i)) (window σ (marks j)) := by
    have hindex : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show (i : ℕ) + 1 ≤ (j : ℕ) from hij)
    have hgap := mul_le_mul_of_nonneg_right hindex hstep.le
    have hend : marks i + σ < marks j - σ := by
      dsimp [marks]
      linarith [show step = 2 * σ + ε from rfl]
    exact (Iic_disjoint_Ici.mpr (not_le_of_gt hend)).mono Icc_subset_Iic_self Icc_subset_Ici_self
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (show (i : ℕ) < (j : ℕ) from hij)) hstep
  · intro i
    have hi : (i : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hstep.le, (lt_div_iff₀ hstep).mp (hi.trans_le hfloor)⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisjoint i j h
    · exact (hdisjoint j i h).symm

/-- An upper bound on the bits in one slow cycle for the one-mark code. -/
noncomputable def bitsUpperBound (T σ : ℝ) : ℝ :=
  Real.logb 2 ((⌊T / (2 * σ)⌋₊ : ℝ) + 1)

/-- A single choice among the available marks carries at most the stated number of bits. -/
theorem bits_bound {T σ : ℝ} {m : ℕ} {marks : Fin m → ℝ}
    (hσ : 0 < σ) (hm : 0 < m) (code : IsJitterCode T σ marks) :
    Real.logb 2 (m : ℝ) ≤ bitsUpperBound T σ := by
  apply Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hm)
  exact_mod_cast (max_marks hσ hm code).2

private theorem log_floor_mono {x y : ℝ} (h : x ≤ y) :
    Real.logb 2 ((⌊x⌋₊ : ℝ) + 1) ≤ Real.logb 2 ((⌊y⌋₊ : ℝ) + 1) := by
  apply Real.logb_le_logb_of_le one_lt_two (by positivity)
  have hfloor : (⌊x⌋₊ : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_mono h
  exact add_le_add hfloor le_rfl

/-- For a nonnegative cycle duration, the upper bound is antitone in positive jitter. -/
theorem bits_antitone {T : ℝ} (hT : 0 ≤ T) :
    AntitoneOn (bitsUpperBound T) (Ioi 0) := by
  intro σ₁ hσ₁ σ₂ _ hle
  change 0 < σ₁ at hσ₁
  exact log_floor_mono (div_le_div_of_nonneg_left hT (by positivity)
    (mul_le_mul_of_nonneg_left hle (by norm_num)))

/-- For fixed positive jitter, the bound is monotone in the cycle duration. -/
theorem bits_monotone {σ : ℝ} (hσ : 0 < σ) :
    Monotone (fun T => bitsUpperBound T σ) := by
  intro T₁ T₂ hle
  exact log_floor_mono (div_le_div_of_nonneg_right hle (by positivity))

/-- Every real bit threshold is exceeded by the bound at some positive jitter radius. -/
theorem jitter_zero_unbounded {T : ℝ} (hT : 0 < T) (B : ℝ) :
    ∃ σ > 0, B < bitsUpperBound T σ := by
  have hpow : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) _
  let σ := T / (2 * (2 : ℝ) ^ B)
  have hσ : 0 < σ := by
    dsimp [σ]
    positivity
  refine ⟨σ, hσ, ?_⟩
  have hratio : T / (2 * σ) = (2 : ℝ) ^ B := by
    dsimp [σ]
    field_simp [hT.ne', hpow.ne']
  unfold bitsUpperBound
  rw [hratio]
  exact (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr (Nat.lt_floor_add_one _)

#print axioms max_marks
#print axioms achievable
#print axioms bits_bound
#print axioms bits_antitone
#print axioms bits_monotone
#print axioms jitter_zero_unbounded

end Unification.JitterCapacity
