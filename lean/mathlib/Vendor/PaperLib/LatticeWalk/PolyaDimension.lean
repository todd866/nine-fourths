/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Google DeepMind `formal-papers` (`PaperLib`):
`PaperLib/Probability/RandomWalk/PolyaDimension.lean` and
`PaperLib/Probability/RandomWalk/LatticeWalk/LocalCLT.lean`.
Modifications: removed Lean 4 `module`/`public` syntax, derived Pólya's exact `d ≤ 2` vs `3 ≤ d`
Green-series and recurrence/transience dichotomy directly from the ported Local CLT
(`Vendor.PaperLib.LatticeWalk.LocalCLT.exists_latticeWalk_local_clt_bound`) without `TauCeti`,
and prefixed namespaces under `Vendor.PaperLib`.
-/
import Vendor.PaperLib.LatticeWalk.LocalCLT
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Pólya's Dimension Theorem and Even-Step Local-CLT Return Bounds on `ℤᵈ`

From Lawler's discrete-time local central limit theorem on `ℤᵈ`
(`Vendor.PaperLib.ProbabilityTheory.exists_latticeWalk_local_clt_bound`), this module derives:

1. Exact two-sided local-CLT bounds for the even-step origin return probability
   `latticeWalkProb d (2 * n) x x`:
   `c₁ * n ^ (-(d / 2)) ≤ latticeWalkProb d (2 * n) x x ≤ c₂ * n ^ (-(d / 2))` eventually
   with explicit constants `c₁, c₂ > 0`.
2. Asymptotic equivalence `latticeWalkProb d (2 * n) x x ~ (A_d / 2^(d/2)) * n ^ (-(d / 2))`.
3. Summability and Green-series dichotomy:
   `Summable (fun m => latticeWalkProb d m x x) ↔ 3 ≤ d`,
   `∑' m, ENNReal.ofReal (latticeWalkProb d m x x) = ⊤ ↔ d ≤ 2`,
   `∑' m, ENNReal.ofReal (latticeWalkProb d m x x) < ⊤ ↔ 3 ≤ d`.
4. Pólya's recurrence/transience dichotomy:
   `latticeWalk_isRecurrent_iff : IsRecurrent d x ↔ d ≤ 2`,
   `latticeWalk_isTransient_iff : IsTransient d x ↔ 3 ≤ d`.
-/

noncomputable section

open Filter Topology
open scoped Asymptotics ENNReal

namespace Vendor.PaperLib.ProbabilityTheory

/-- Green-series recurrence predicate for the simple symmetric random walk on `ℤᵈ`:
the expected total number of visits `∑' m, p_m(x, x)` to `x` is infinite. -/
def IsRecurrent (d : ℕ) (x : Fin d → ℤ) : Prop :=
  ∑' m : ℕ, ENNReal.ofReal (latticeWalkProb d m x x) = ⊤

/-- Green-series transience predicate for the simple symmetric random walk on `ℤᵈ`:
the expected total number of visits `∑' m, p_m(x, x)` to `x` is finite. -/
def IsTransient (d : ℕ) (x : Fin d → ℤ) : Prop :=
  ¬ IsRecurrent d x

/-- Even-step local-CLT leading constant `A_d / 2^(d/2) = 2 * (d / (4 π))^(d/2)`
for `latticeWalkProb d (2 * n) x x ~ latticeEvenReturnConst d * n ^ (-(d / 2))`. -/
def latticeEvenReturnConst (d : ℕ) : ℝ :=
  latticeLocalCLTConst d / (2 : ℝ) ^ ((d : ℝ) / 2)

theorem latticeEvenReturnConst_pos (d : ℕ) [NeZero d] : 0 < latticeEvenReturnConst d := by
  unfold latticeEvenReturnConst
  exact div_pos (latticeLocalCLTConst_pos d) (Real.rpow_pos_of_pos two_pos _)

/-- **Explicit error bound for the even-step return probability** at `x : Fin d → ℤ`,
obtained directly by specializing `exists_latticeWalk_local_clt_bound` to `n ↦ 2 * n` and `y = x`. -/
theorem exists_latticeWalk_even_return_bound (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |latticeWalkProb d (2 * n) x x -
          latticeEvenReturnConst d * (n : ℝ) ^ (-((d : ℝ) / 2))| ≤
        C * (n : ℝ) ^ (-((d : ℝ) / 2) - 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_latticeWalk_local_clt_bound d
  refine ⟨C₀ / (2 : ℝ) ^ ((d : ℝ) / 2 + 1), div_pos hC₀ (Real.rpow_pos_of_pos two_pos _),
    fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have heven : Even (2 * n + Combinatorics.Grid.intL1Dist x x) := by
    simp only [Combinatorics.Grid.intL1Dist_self, add_zero]
    exact even_two_mul n
  have h := hbound (n := 2 * n) (by omega) x x heven
  simp only [sub_self, latticeNormSq_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at h
  have h2n_pow1 : ((2 * n : ℕ) : ℝ) ^ ((d : ℝ) / 2) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hn_pos.le]
  have h2n_pow2 : ((2 * n : ℕ) : ℝ) ^ ((d : ℝ) / 2 + 1) =
      (2 : ℝ) ^ ((d : ℝ) / 2 + 1) * (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hn_pos.le]
  have hmain : latticeLocalCLTConst d / ((2 * n : ℕ) : ℝ) ^ ((d : ℝ) / 2) =
      latticeEvenReturnConst d * (n : ℝ) ^ (-((d : ℝ) / 2)) := by
    rw [h2n_pow1, latticeEvenReturnConst, Real.rpow_neg hn_pos.le]
    ring
  have herr : C₀ / ((2 * n : ℕ) : ℝ) ^ ((d : ℝ) / 2 + 1) =
      (C₀ / (2 : ℝ) ^ ((d : ℝ) / 2 + 1)) * (n : ℝ) ^ (-((d : ℝ) / 2) - 1) := by
    rw [h2n_pow2, show -((d : ℝ) / 2) - 1 = -((d : ℝ) / 2 + 1) by ring,
      Real.rpow_neg hn_pos.le]
    ring
  rwa [hmain, herr] at h

/-- **Eventual two-sided local-CLT bounds for the simple random walk return probability:**
for every `d ≥ 1` (`[NeZero d]`) and `x : Fin d → ℤ`, with explicit constants
`c₁ = latticeEvenReturnConst d / 2 > 0` and `c₂ = 3 * latticeEvenReturnConst d / 2 > 0`,
eventually `c₁ * n ^ (-(d / 2)) ≤ latticeWalkProb d (2 * n) x x ≤ c₂ * n ^ (-(d / 2))`. -/
theorem latticeWalkProb_two_mul_self_bounds (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∀ᶠ n : ℕ in atTop,
      (latticeEvenReturnConst d / 2) * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤
          latticeWalkProb d (2 * n) x x ∧
        latticeWalkProb d (2 * n) x x ≤
          (3 * latticeEvenReturnConst d / 2) * (n : ℝ) ^ (-((d : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_latticeWalk_even_return_bound d x
  set A := latticeEvenReturnConst d
  have hA : 0 < A := latticeEvenReturnConst_pos d
  let N₀ : ℕ := max 1 (⌈2 * C / A⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : 0 < (n : ℝ) ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos hn_pos _
  have hstep := hbound n hn1
  have hsplit : (n : ℝ) ^ (-((d : ℝ) / 2) - 1) = (n : ℝ) ^ (-((d : ℝ) / 2)) / (n : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
  rw [hsplit] at hstep
  have hCn : C / (n : ℝ) ≤ A / 2 := by
    have hgt : 2 * C / A < (n : ℝ) := by
      have h1 : ⌈2 * C / A⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : (⌈2 * C / A⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (2 * C / A)]
    have hmul : 2 * C < A * (n : ℝ) := by
      have := (div_lt_iff₀ hA).mp hgt
      linarith
    rw [div_le_iff₀ hn_pos]
    linarith
  have hCpow : C * ((n : ℝ) ^ (-((d : ℝ) / 2)) / (n : ℝ)) ≤
      (A / 2) * (n : ℝ) ^ (-((d : ℝ) / 2)) := by
    have hrew : C * ((n : ℝ) ^ (-((d : ℝ) / 2)) / (n : ℝ)) =
        (C / (n : ℝ)) * (n : ℝ) ^ (-((d : ℝ) / 2)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hCn hpow_pos.le
  have habs := abs_le.mp (hstep.trans hCpow)
  constructor <;> linarith

/-- Exact asymptotic equivalence `latticeWalkProb d (2 * n) x x ~ latticeEvenReturnConst d * n^(-d/2)`. -/
theorem latticeWalkProb_two_mul_self_isEquivalent (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (fun n : ℕ ↦ latticeWalkProb d (2 * n) x x) ~[atTop]
      fun n : ℕ ↦ latticeEvenReturnConst d * (n : ℝ) ^ (-((d : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_latticeWalk_even_return_bound d x
  set A := latticeEvenReturnConst d
  have hA : 0 < A := latticeEvenReturnConst_pos d
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun n : ℕ ↦ (C / A) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun n : ℕ ↦
        latticeWalkProb d (2 * n) x x / (A * (n : ℝ) ^ (-((d : ℝ) / 2))) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpow_pos : 0 < (n : ℝ) ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos hn_pos _
      have hden_pos : 0 < A * (n : ℝ) ^ (-((d : ℝ) / 2)) := mul_pos hA hpow_pos
      have hstep := hbound n hn
      rw [Real.norm_eq_abs, show latticeWalkProb d (2 * n) x x /
          (A * (n : ℝ) ^ (-((d : ℝ) / 2))) - 1 =
          (latticeWalkProb d (2 * n) x x - A * (n : ℝ) ^ (-((d : ℝ) / 2))) /
          (A * (n : ℝ) ^ (-((d : ℝ) / 2))) by field_simp [hden_pos.ne'],
        abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have hsplit : (n : ℝ) ^ (-((d : ℝ) / 2) - 1) = (n : ℝ) ^ (-((d : ℝ) / 2)) / (n : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
      rw [hsplit] at hstep
      refine hstep.trans_eq ?_
      field_simp [hA.ne', hn_pos.ne']
    have h1 : Tendsto (fun n : ℕ ↦
        latticeWalkProb d (2 * n) x x / (A * (n : ℝ) ^ (-((d : ℝ) / 2)))) atTop (𝓝 1) := by
      simpa using hzero.add_const (1 : ℝ)
    exact h1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact (mul_pos hA (Real.rpow_pos_of_pos hn_pos _)).ne'

/-- Summability of the even-step return probabilities holds if and only if `3 ≤ d`. -/
theorem latticeWalk_summable_even_self_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    Summable (fun n : ℕ ↦ latticeWalkProb d (2 * n) x x) ↔ 3 ≤ d := by
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hA : 0 < latticeEvenReturnConst d := latticeEvenReturnConst_pos d
  have hbounds := latticeWalkProb_two_mul_self_bounds d x
  have hp_iff : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-((d : ℝ) / 2))) ↔ 3 ≤ d := by
    have hcast : ∀ n : ℕ, (n : ℝ) ^ (-((d : ℝ) / 2)) = ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ := fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    simp_rw [hcast]
    rw [Real.summable_nat_rpow_inv]
    constructor
    · intro h
      have : (2 : ℝ) < (d : ℝ) := by linarith
      have : 2 < d := by exact_mod_cast this
      omega
    · intro h
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
      linarith
  rw [← hp_iff]
  constructor
  · intro hsum
    have hsmul : Summable (fun n : ℕ ↦ (2 / latticeEvenReturnConst d) *
        latticeWalkProb d (2 * n) x x) := hsum.mul_left _
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (2 / latticeEvenReturnConst d) *
        latticeWalkProb d (2 * n) x x) hsmul ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbounds] with n ⟨hlo, _⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have h1 := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 / latticeEvenReturnConst d by positivity)
    have h2 : (2 / latticeEvenReturnConst d) *
        ((latticeEvenReturnConst d / 2) * (n : ℝ) ^ (-((d : ℝ) / 2))) =
        (n : ℝ) ^ (-((d : ℝ) / 2)) := by
      field_simp [hA.ne']
    linarith
  · intro hsum
    have hsmul : Summable (fun n : ℕ ↦ (3 * latticeEvenReturnConst d / 2) *
        (n : ℝ) ^ (-((d : ℝ) / 2))) := hsum.mul_left _
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ (3 * latticeEvenReturnConst d / 2) *
        (n : ℝ) ^ (-((d : ℝ) / 2))) hsmul ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbounds] with n ⟨_, hhi⟩
    rw [Real.norm_of_nonneg (latticeWalkProb_nonneg d (2 * n) x x)]
    exact hhi

/-- Summability of all-step return probabilities is equivalent to summability of even-step
return probabilities (since odd-step return probabilities vanish identically). -/
theorem latticeWalk_summable_self_iff_even (d : ℕ) (x : Fin d → ℤ) :
    Summable (fun m : ℕ ↦ latticeWalkProb d m x x) ↔
      Summable (fun n : ℕ ↦ latticeWalkProb d (2 * n) x x) := by
  constructor
  · intro h
    exact h.comp_injective (fun a b hab ↦ by omega)
  · intro h
    rw [summable_iff_vanishing_norm] at h ⊢
    intro ε hε
    obtain ⟨s, hs⟩ := h ε hε
    refine ⟨s.image (2 * ·), fun t ht ↦ ?_⟩
    have hodd_zero : ∀ m ∈ t, m % 2 = 1 → latticeWalkProb d m x x = 0 := fun m _ hm ↦ by
      have hdecomp : m = 2 * (m / 2) + 1 := by omega
      rw [hdecomp]
      exact latticeWalkProb_odd_self d (m / 2) x
    have hsum_eq : ∑ m ∈ t, latticeWalkProb d m x x =
        ∑ n ∈ (t.filter (fun m ↦ m % 2 = 0)).image (· / 2), latticeWalkProb d (2 * n) x x := by
      rw [← Finset.sum_filter_add_sum_filter_not t (fun m ↦ m % 2 = 0)]
      have hzero : ∑ m ∈ t.filter (fun m ↦ ¬ m % 2 = 0), latticeWalkProb d m x x = 0 :=
        Finset.sum_eq_zero fun m hm ↦ hodd_zero m (Finset.mem_filter.mp hm).1 (by
          have := (Finset.mem_filter.mp hm).2; omega)
      rw [hzero, add_zero]
      symm
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hme : m % 2 = 0 := (Finset.mem_filter.mp hm).2
        rw [show 2 * (m / 2) = m by omega]
      · intro a ha b hb hab
        have hae := (Finset.mem_filter.mp ha).2
        have hbe := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
    rw [hsum_eq]
    refine hs _ ?_
    rw [Finset.disjoint_left]
    intro n hn hn_s
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    have hme : m % 2 = 0 := (Finset.mem_filter.mp hm).2
    have hm_t : m ∈ t := (Finset.mem_filter.mp hm).1
    have hm_img : m ∈ s.image (2 * ·) :=
      Finset.mem_image.mpr ⟨m / 2, hn_s, by omega⟩
    exact Finset.disjoint_left.mp ht.symm hm_img hm_t

/-- Summability of the full return-probability series holds if and only if `3 ≤ d`. -/
theorem latticeWalk_summable_self_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    Summable (fun m : ℕ ↦ latticeWalkProb d m x x) ↔ 3 ≤ d :=
  (latticeWalk_summable_self_iff_even d x).trans (latticeWalk_summable_even_self_iff d x)

/-- Green-series convergence characterization for `latticeWalkProb d`:
the diagonal Green series at `x` is finite if and only if `3 ≤ d`. -/
theorem latticeWalk_tsum_pow_apply_self_lt_top_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∑' m : ℕ, ENNReal.ofReal (latticeWalkProb d m x x) < ⊤ ↔ 3 ≤ d := by
  rw [lt_top_iff_ne_top, ← latticeWalk_summable_self_iff d x]
  constructor
  · intro hne
    have hsum := ENNReal.summable_toReal hne
    exact hsum.congr fun m ↦ ENNReal.toReal_ofReal (latticeWalkProb_nonneg d m x x)
  · intro hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ latticeWalkProb_nonneg d m x x) hsum]
    exact ENNReal.ofReal_ne_top

/-- Green-series divergence characterization for `latticeWalkProb d`:
the diagonal Green series at `x` is infinite if and only if `d ≤ 2`. -/
theorem latticeWalk_tsum_pow_apply_self_eq_top_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    ∑' m : ℕ, ENNReal.ofReal (latticeWalkProb d m x x) = ⊤ ↔ d ≤ 2 := by
  have h := latticeWalk_tsum_pow_apply_self_lt_top_iff d x
  rw [lt_top_iff_ne_top] at h
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  constructor
  · intro htop
    by_contra hgt
    exact (h.mpr (by omega)) htop
  · intro hle
    by_contra hne
    have := h.mp hne
    omega

/-- **Pólya's Dimension Theorem (recurrence characterization)**: the simple random walk on `ℤᵈ`
is recurrent at `x : Fin d → ℤ` if and only if `d ≤ 2`. -/
@[simp]
theorem latticeWalk_isRecurrent_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    IsRecurrent d x ↔ d ≤ 2 :=
  latticeWalk_tsum_pow_apply_self_eq_top_iff d x

/-- **Pólya's Dimension Theorem (transience characterization)**: the simple random walk on `ℤᵈ`
is transient at `x : Fin d → ℤ` if and only if `3 ≤ d`. -/
@[simp]
theorem latticeWalk_isTransient_iff (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    IsTransient d x ↔ 3 ≤ d := by
  unfold IsTransient
  rw [latticeWalk_isRecurrent_iff]
  omega

/-- Planar simple symmetric walk is recurrent at the origin `0 : Fin 2 → ℤ`. -/
theorem latticeWalk_two_isRecurrent_zero : IsRecurrent 2 0 :=
  (latticeWalk_isRecurrent_iff 2 0).mpr le_rfl

/-- Spatial simple symmetric walk is transient at the origin `0 : Fin 3 → ℤ`. -/
theorem latticeWalk_three_isTransient_zero : IsTransient 3 0 :=
  (latticeWalk_isTransient_iff 3 0).mpr le_rfl

end Vendor.PaperLib.ProbabilityTheory
