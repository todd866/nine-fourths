import Unification.Scale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weak entrainment without locking

Below the locking threshold, weakly coupled parts keep drifting in relative phase but spend
unequal times at different angles. Their dwell-weight ratios form a matrix of the pair data
used to build wholes in this library. An irrational frequency ratio also rules out a joint
periodic clock in `Scale.Hierarchy`. Ephaptic coupling through extracellular fields is one
biological medium that motivates this model of weak entrainment.

The phase equation `φ' = Δ − K sin φ` is from R. Adler, “A Study of Locking Phenomena in
Oscillators,” Proc. IRE 34 (1946), 351–357, doi:10.1109/JRPROC.1946.229930.
We use unnormalised dwell weights on the circle. Time per unit angle is the reciprocal of
the absolute phase speed, so the weight is positive for either direction of drift. A common
positive normalising factor cancels in the ratio.
-/

namespace Unification.WeakEntrainment

open scoped BigOperators

/-- The Adler phase velocity at a real representative of the relative angle. -/
noncomputable def adlerRate (Δ K φ : ℝ) : ℝ := Δ - K * Real.sin φ

/-- Subthreshold coupling gives no fixed relative phase. -/
theorem adler_no_lock {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) (φ : ℝ) :
    adlerRate Δ K φ ≠ 0 := by
  have hbound : |K * Real.sin φ| ≤ K := by
    rw [abs_mul, abs_of_nonneg hK]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩) hK
  intro hzero
  have heq : Δ = K * Real.sin φ := sub_eq_zero.mp hzero
  exact (not_le_of_gt hweak) (heq ▸ hbound)

/-- Relative angles measured in radians modulo `2π`. -/
abbrev Phase := AddCircle (2 * Real.pi)

private theorem dwellWeight_periodic (Δ K : ℝ) :
    Function.Periodic (fun φ => |adlerRate Δ K φ|⁻¹) (2 * Real.pi) := by
  intro φ
  change |adlerRate Δ K (φ + 2 * Real.pi)|⁻¹ = |adlerRate Δ K φ|⁻¹
  simp only [adlerRate, Real.sin_periodic φ]

/-- Unnormalised time spent per unit angle. Subthreshold hypotheses ensure a nonzero speed. -/
noncomputable def dwellWeight (Δ K : ℝ) : Phase → ℝ := (dwellWeight_periodic Δ K).lift

@[simp]
theorem dwellWeight_coe (Δ K φ : ℝ) : dwellWeight Δ K (φ : Phase) = |adlerRate Δ K φ|⁻¹ :=
  (dwellWeight_periodic Δ K).lift_coe φ

private theorem dwellWeight_pos {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) (φ : Phase) :
    0 < dwellWeight Δ K φ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
  rw [dwellWeight_coe]
  exact inv_pos.mpr (abs_pos.mpr (adler_no_lock hK hweak x))

/-- The ratio of dwell weights at `π/2` and `−π/2` in this order. -/
noncomputable def dwellRatio (Δ K : ℝ) : ℝ :=
  dwellWeight Δ K ((Real.pi / 2 : ℝ) : Phase) /
    dwellWeight Δ K ((-(Real.pi / 2) : ℝ) : Phase)

private theorem dwellRatio_eq {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) :
    dwellRatio Δ K = (Δ + K) / (Δ - K) := by
  simp only [dwellRatio, dwellWeight_coe, adlerRate, Real.sin_neg, Real.sin_pi_div_two,
    mul_one, mul_neg, sub_neg_eq_add, inv_div_inv]
  by_cases hΔ : 0 ≤ Δ
  · rw [abs_of_nonneg hΔ] at hweak
    rw [abs_of_nonneg (by linarith : 0 ≤ Δ + K), abs_of_nonneg (by linarith : 0 ≤ Δ - K)]
  · rw [abs_of_neg (lt_of_not_ge hΔ)] at hweak
    rw [abs_of_nonpos (by linarith : Δ + K ≤ 0), abs_of_nonpos (by linarith : Δ - K ≤ 0),
      neg_div_neg_eq]

private theorem mismatch_sub_ne_zero {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) :
    Δ - K ≠ 0 := by
  simpa only [adlerRate, Real.sin_pi_div_two, mul_one] using
    adler_no_lock hK hweak (Real.pi / 2)

private theorem dwellRatio_eq_one_iff {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) :
    dwellRatio Δ K = 1 ↔ K = 0 := by
  rw [dwellRatio_eq hK hweak, div_eq_one_iff_eq (mismatch_sub_ne_zero hK hweak)]
  constructor <;> intro h <;> linarith

/-- The unnormalised density is positive everywhere, constant exactly at zero coupling, and
distinguishes `π/2` from `−π/2` at positive coupling. -/
theorem adler_dwell_density {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) :
    (∀ φ, 0 < dwellWeight Δ K φ) ∧
      ((∃ c, ∀ φ, dwellWeight Δ K φ = c) ↔ K = 0) ∧
      (0 < K → dwellWeight Δ K ((Real.pi / 2 : ℝ) : Phase) ≠
        dwellWeight Δ K ((-(Real.pi / 2) : ℝ) : Phase)) := by
  have hweight := dwellWeight_pos hK hweak ((-(Real.pi / 2) : ℝ) : Phase)
  have extremes_eq (heq : dwellWeight Δ K ((Real.pi / 2 : ℝ) : Phase) =
      dwellWeight Δ K ((-(Real.pi / 2) : ℝ) : Phase)) : K = 0 :=
    (dwellRatio_eq_one_iff hK hweak).mp ((div_eq_one_iff_eq hweight.ne').mpr heq)
  refine ⟨dwellWeight_pos hK hweak, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc⟩
    exact extremes_eq ((hc _).trans (hc _).symm)
  · rintro rfl
    refine ⟨|Δ|⁻¹, fun φ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
    simp [adlerRate]
  · intro hpos heq
    exact hpos.ne' (extremes_eq heq)

/-- The unordered pairs of distinct parts. -/
abbrev Pair (ι : Type*) := {p : Sym2 ι // ¬ p.IsDiag}

/-- The unordered pair underlying two distinct parts. -/
def Pair.ofNe {ι : Type*} {i j : ι} (hne : i ≠ j) : Pair ι :=
  ⟨s(i, j), mt Sym2.mk_isDiag_iff.mp hne⟩

/-- Adler mismatches in radians per unit time, from frequencies in cycles per unit time. -/
noncomputable def mismatch {m : ℕ} (h : Scale.Hierarchy m) (i j : Fin (m + 1)) : ℝ :=
  2 * Real.pi * (h.frequency i - h.frequency j)

/-- The pairwise Adler model has one symmetric coupling magnitude per unordered pair. The
threshold is checked against the signed mismatch for each orientation. -/
structure PairCouplings {m : ℕ} (h : Scale.Hierarchy m) where
  strength : Pair (Fin (m + 1)) → ℝ
  nonneg : ∀ p, 0 ≤ strength p
  below : ∀ i j (hne : i ≠ j), strength (Pair.ofNe hne) < |mismatch h i j|

/-- The off-diagonal entries record the oriented dwell ratios. The diagonal is set to one. -/
noncomputable def pairRelationMatrix {m : ℕ} {h : Scale.Hierarchy m} (C : PairCouplings h) :
    Clocks.PairData (Fin (m + 1)) ℝ :=
  fun i j => if hne : i ≠ j then
    dwellRatio (mismatch h i j) (C.strength (Pair.ofNe hne))
  else 1

/-- Each off-diagonal relation detects positive coupling, and each pair keeps drifting.
`Scale.Hierarchy.no_return_of_irrational_ratio` supplies the clock obstruction for the
underlying frequency hierarchy. -/
theorem pair_relation_matrix {m : ℕ} {h : Scale.Hierarchy m} (C : PairCouplings h) :
    (∀ i j (hne : i ≠ j),
      let K := C.strength (Pair.ofNe hne)
      (pairRelationMatrix C i j ≠ 1 ↔ 0 < K) ∧ (∀ φ, adlerRate (mismatch h i j) K φ ≠ 0)) ∧
    ((∃ i j, Irrational (h.frequency i / h.frequency j)) → ¬ ∃ T, h.IsCommonPeriod T) := by
  refine ⟨?_, ?_⟩
  · intro i j hne K
    have hK : 0 ≤ K := C.nonneg _
    have hweak : K < |mismatch h i j| := C.below i j hne
    refine ⟨?_, adler_no_lock hK hweak⟩
    rw [pairRelationMatrix, dite_eq_left hne]
    change dwellRatio (mismatch h i j) K ≠ 1 ↔ 0 < K
    rw [ne_eq, dwellRatio_eq_one_iff hK hweak]
    exact hK.lt_iff_ne'.symm
  · rintro ⟨i, j, hirr⟩
    exact (h.no_return_of_irrational_ratio hirr).2

/-- With frequencies fixed, each matrix entry determines its own coupling. In particular,
the matrix retains every unordered pair coordinate of the subthreshold coupling data. -/
theorem pair_relation_matrix_injective {m : ℕ} (h : Scale.Hierarchy m) :
    Function.Injective (pairRelationMatrix (h := h)) := by
  intro C₁ C₂ hmatrix
  have hstrength : C₁.strength = C₂.strength := by
    funext p
    obtain ⟨p, hp⟩ := p
    induction p using Sym2.ind with
    | _ i j =>
      have hne : i ≠ j := mt Sym2.mk_isDiag_iff.mpr hp
      have heq := congrArg (fun R : Clocks.PairData (Fin (m + 1)) ℝ => R i j) hmatrix
      change pairRelationMatrix C₁ i j = pairRelationMatrix C₂ i j at heq
      simp only [pairRelationMatrix, dite_eq_left hne] at heq
      have h₁ := C₁.below i j hne
      have h₂ := C₂.below i j hne
      have hK₁ := C₁.nonneg (Pair.ofNe hne)
      have hK₂ := C₂.nonneg (Pair.ofNe hne)
      rw [dwellRatio_eq hK₁ h₁, dwellRatio_eq hK₂ h₂] at heq
      have hcross := (div_eq_div_iff (mismatch_sub_ne_zero hK₁ h₁)
        (mismatch_sub_ne_zero hK₂ h₂)).mp heq
      have hΔ := abs_pos.mp (hK₁.trans_lt h₁)
      have hmul :
          mismatch h i j * (C₁.strength (Pair.ofNe hne) - C₂.strength (Pair.ofNe hne)) = 0 := by
        nlinarith only [hcross]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hΔ)
  cases C₁
  cases C₂
  cases hstrength
  rfl

/-- Coordinates for all unordered within-level pair relations in the first `L` levels. The
level tag keeps each level's coordinates as the prefix grows. -/
abbrev NestedPair (N : ℕ → ℕ) (L : ℕ) := Σ ℓ : Fin L, Pair (Fin (N ℓ))

/-- The space of real pair coordinates has dimension `∑ ℓ < L, N ℓ * (N ℓ - 1) / 2`,
at least `L` when each level has two or more parts. This is a coordinate count. The
separated-product border rank in `InfiniteWhole.truncations_borderRank_unbounded` concerns a
trilinear law. -/
theorem nested_dimension_unbounded (N : ℕ → ℕ) (hN : ∀ ℓ, 2 ≤ N ℓ) (L : ℕ) :
    Module.finrank ℝ (NestedPair N L → ℝ) = ∑ ℓ : Fin L, N ℓ * (N ℓ - 1) / 2 ∧
      L ≤ Module.finrank ℝ (NestedPair N L → ℝ) := by
  rw [Module.finrank_fintype_fun_eq_card]
  change Fintype.card (Σ ℓ : Fin L, Pair (Fin (N ℓ))) = _ ∧ _
  rw [Fintype.card_sigma]
  simp only [Sym2.card_subtype_not_diag, Fintype.card_fin]
  refine ⟨Finset.sum_congr rfl (fun ℓ _ => Nat.choose_two_right (N ℓ)), ?_⟩
  calc
    L = ∑ _ : Fin L, (1 : ℕ) := by simp
    _ ≤ ∑ ℓ : Fin L, (N ℓ).choose 2 := Finset.sum_le_sum fun ℓ _ => Nat.choose_pos (hN ℓ)

end Unification.WeakEntrainment

set_option format.width 140

#print axioms Unification.WeakEntrainment.adler_no_lock
#print axioms Unification.WeakEntrainment.adler_dwell_density
#print axioms Unification.WeakEntrainment.pair_relation_matrix
#print axioms Unification.WeakEntrainment.pair_relation_matrix_injective
#print axioms Unification.WeakEntrainment.nested_dimension_unbounded
