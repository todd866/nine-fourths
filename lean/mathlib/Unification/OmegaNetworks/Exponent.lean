-- SPDX-License-Identifier: Apache-2.0
-- Adapted to use separated rank and restriction of scalars.
import Unification.OmegaNetworks.BlockRecursion

/-!
# Equality of the circuit and separated exponents

A strict rank saving at one side gives a circuit bound by block recursion.
In the other direction, mixed derivatives give a decomposition over a
rational function field. Specializing its coefficients to a finite extension
lets us apply the base-field exponent bound without paying for a uniform
extension degree.
-/

namespace Unification.OmegaNetworks.Circuit

open OmegaUpper OmegaLowerInternal Whole Filter
open Vendor.PaperLib.PiTensorProduct

variable {F : Type*} [Field F] {n r : ℕ} {s : ℝ}

/-- Coefficient equations use the output position in row-column order.
The coordinate tensor uses the opposite order on its third leg. -/
theorem rankLE_iff_separatedRank_le : RankLE F n r ↔ separatedRank F n ≤ r := by
  rw [← triRank_matMulTensor_eq_separatedRank, triRank_le_iff]
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨a, b, fun i z => c i z.swap, fun x y z => ?_⟩
    rw [h]
    simp only [matMulTensor, Prod.fst_swap, Prod.snd_swap]
    exact if_congr (by simp only [eq_comm, and_left_comm, and_comm]) rfl rfl
  · rintro ⟨a, b, c, h⟩
    refine ⟨a, b, fun i z => c i z.swap, fun x y z => ?_⟩
    rw [← h]
    simp only [matMulTensor, Prod.fst_swap, Prod.snd_swap]
    exact if_congr (by simp only [eq_comm, and_left_comm, and_comm]) rfl rfl

/-- One square decomposition strictly below the threshold suffices, and
every strict exponent saving is witnessed at some side at least two. -/
theorem separatedOmega_lt_iff_rank :
    separatedOmega F < s ↔ ∃ n r : ℕ, 2 ≤ n ∧ RankLE F n r ∧ (r : ℝ) < (n : ℝ) ^ s := by
  constructor
  · intro h
    rw [← matMulExp_eq_separatedOmega] at h
    obtain ⟨⟨n, hn⟩, hlog⟩ : ∃ q : {q : ℕ // 2 ≤ q},
        Real.logb (q.val : ℝ) (triRank F (matMulTensor F q.val q.val q.val) : ℝ) < s := by
      by_contra! hall
      exact h.not_ge (le_ciInf hall)
    rw [triRank_matMulTensor_eq_separatedRank] at hlog
    refine ⟨n, separatedRank F n, hn, rankLE_iff_separatedRank_le.mpr le_rfl, ?_⟩
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    exact (Real.logb_lt_iff_lt_rpow hn'
      (by exact_mod_cast (show 0 < n by omega).trans_le (separated_side_le_rank F n))).mp hlog
  · rintro ⟨n, r, hn, hr, hs⟩
    apply (Real.rpow_lt_rpow_left_iff (by exact_mod_cast hn : 1 < (n : ℝ))).mp
    exact ((rpow_separatedOmega_le_separatedRank F (by omega : 1 ≤ n)).trans
      (Nat.cast_le.mpr (rankLE_iff_separatedRank_le.mp hr))).trans_lt hs

universe u

private theorem finiteExtensionRank {K : Type u} [Field K] [Algebra F K] (h : RankLE K n r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L), RankLE L n r := by
  obtain ⟨a, b, c, eq⟩ := h
  let entries (f : Fin r → Pos n → K) := Set.range (Function.uncurry f)
  let S := entries a ∪ entries b ∪ entries c
  have hS : S.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let A := Algebra.adjoin F S
  have : Algebra.FiniteType F A := Algebra.FiniteType.adjoin_of_finite hS
  let u (i : Fin r) (x : Pos n) : A :=
    ⟨a i x, Algebra.subset_adjoin (show a i x ∈ S from .inl (.inl ⟨(i, x), rfl⟩))⟩
  let v (i : Fin r) (x : Pos n) : A :=
    ⟨b i x, Algebra.subset_adjoin (show b i x ∈ S from .inl (.inr ⟨(i, x), rfl⟩))⟩
  let w (i : Fin r) (x : Pos n) : A :=
    ⟨c i x, Algebra.subset_adjoin (show c i x ∈ S from .inr ⟨(i, x), rfl⟩)⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  let f := Ideal.Quotient.mk m
  refine ⟨A ⧸ m, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing F _,
    fun i x => f (u i x), fun i y => f (v i y), fun i z => f (w i z), fun x y z => ?_⟩
  have hA : ∑ i, u i x * v i y * w i z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 := by
    apply (show Function.Injective A.val from Subtype.val_injective)
    simp only [map_sum, map_mul, apply_ite A.val, map_one, map_zero]
    exact eq x y z
  simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using congrArg f hA

/-- A circuit bound gives a separated exponent bound, even though the
decomposition obtained by differentiation uses rational functions. -/
theorem separatedOmega_le_of_admissible (h : Admissible F s) : separatedOmega F ≤ s := by
  by_contra! hlt
  let ε := (separatedOmega F - s) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨C, _, hC⟩ := h ε hε
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop (2 * C))).exists
  obtain ⟨m, hm, hcost⟩ := hC n (by omega)
  obtain ⟨L, _, _, _, hr⟩ := finiteExtensionRank (F := F) (bilinearize hm)
  apply (separatedOmega_le_of_finite_extension F L).not_gt
  refine separatedOmega_lt_iff_rank.mpr ⟨n, 2 * m, hn, hr, ?_⟩
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    ((2 * m : ℕ) : ℝ) ≤ 2 * C * (n : ℝ) ^ (s + ε) := by push_cast; linarith
    _ < (n : ℝ) ^ ε * (n : ℝ) ^ (s + ε) := mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add hn₀, show ε + (s + ε) = separatedOmega F by unfold ε; ring]

private theorem admissible_of_saving (h : separatedOmega F < s) : Admissible F s := by
  obtain ⟨n, r, hn, hr, hs⟩ := separatedOmega_lt_iff_rank.mp h
  refine admissible_of_rank hn hr ?_ hs.le
  have harea : (n : ℝ) ^ (2 : ℝ) ≤ (r : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (two_le_separatedOmega F)).trans ((rpow_separatedOmega_le_separatedRank F (n := n)
        (by omega)).trans (Nat.cast_le.mpr (rankLE_iff_separatedRank_le.mp hr)))
  rw [Real.rpow_two, sq] at harea
  exact_mod_cast harea

/-- Over every field the rational circuit exponent equals the separated exponent. -/
theorem omega_eq_separatedOmega (F : Type*) [Field F] : omega F = separatedOmega F := by
  have hl : ∀ t ∈ {s | Admissible F s}, separatedOmega F ≤ t :=
    fun _ h => separatedOmega_le_of_admissible h
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact csInf_le ⟨_, hl⟩ (admissible_of_saving (lt_add_of_pos_right _ hε) :
      Admissible F (separatedOmega F + ε))
  · exact le_csInf ⟨_, admissible_of_saving (lt_add_one (separatedOmega F))⟩ hl

end Unification.OmegaNetworks.Circuit
