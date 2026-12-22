import Vendor.PaperLib.Pass.Round
import Vendor.PaperLib.PiTensorProduct.MatrixMultiplication
import Whole.ZeitlinHardness
import Unification.RootNineFourths

/-!
# Constructive Upper Bound `ω ≤ 9/4` in Our Spine (Rafael Pass, arXiv:2610.28627)

This module turns the **upper half** of `Unification.RootNineFourths.ExternalOmegaNineFourths`
into an unconditional theorem in `lean/mathlib`, depending only on the standard Lean foundations
(`[propext, Classical.choice, Quot.sound]`), with no proof shortcuts and no `@[megatheorem]`
postulates.

## Architecture and Bridges

1. **Exact rank equivalence (`Section 1`):**
   Bridges three independent tensor/bilinear-rank formulations of `n × n` matrix multiplication:
   - `Vendor.PaperLib.Cslib.Tensor.Rank r (Tensor.mm n n n)` (Pass 2026 / `cslib-frontier`),
   - `Vendor.PaperLib.PiTensorProduct.HasTriRankAtMost K r (matMulTensor K n n n)` and `triRank`
     (DeepMind `PaperLib`),
   - `Whole.Separated K (Whole.matMul n K) (Fin r)` and `Whole.separatedRank K n` (our spine).
   We prove exact equivalences and the exact natural-number identity
   `triRank K (matMulTensor K n n n) = Whole.separatedRank K n`.

2. **Exact exponent equivalence (`Section 2`):**
   Defines our spine's admissible bilinear-rank exponent predicate `AdmissibleRankExponent K τ`
   (`∀ ε > 0, ∃ C > 0, ∀ n ≥ 1, separatedRank K n ≤ C * n ^ (τ + ε)`) and exponent
   `separatedOmega K := sInf {τ | AdmissibleRankExponent K τ}`, and proves the exact equality
   `Vendor.PaperLib.PiTensorProduct.matMulExp F = separatedOmega F` over every field `F`, along
   with `2 ≤ separatedOmega F ≤ 3` and `(n : ℝ) ^ separatedOmega F ≤ separatedRank F n`.

3. **Pass's theorem `ω ≤ 9/4` (`Section 3`):**
   From `Vendor.PaperLib.Cslib.Tensor.exists_rank_mm_lt_rpow` (Rafael Pass, arXiv:2610.28627,
   Theorem 1.1 / Corollary 4.4 via polynomial packings, amplification, separation, rounds, and
   Bini conversion), proves unconditionally over every field `F` of characteristic zero (in
   particular `ℝ` and `ℚ`):
   - `matMulExp_le_nine_fourths : matMulExp F ≤ 9 / 4`,
   - `separatedOmega_le_nine_fourths : separatedOmega F ≤ 9 / 4`,
   - `admissibleRankExponent_nine_fourths : AdmissibleRankExponent F (9 / 4)`,
   - `separatedRank_le_nine_fourths_add`: for every `ε > 0`,
     `∃ C > 0, ∀ n ≥ 1, (Whole.separatedRank F n : ℝ) ≤ C * (n : ℝ) ^ (9/4 + ε)`.

4. **Interaction with `ExternalOmegaNineFourths` and Euler–Zeitlin (`Section 4`):**
   - **Important distinction:** `Unification.RootNineFourths.ExternalOmegaNineFourths` supplies
     the **lower** bound `c * n^(9/4) ≤ Whole.separatedRank ℝ n`. This module takes it as an
     explicit argument. `Unification.OmegaNetworks.omegaNineFourths`, downstream of this module,
     constructs it with no hypothesis (from `OmegaNetworks.primeFieldLower`). With this module's
     upper bound the library proves `separatedOmega ℝ = 9 / 4`
     (`OmegaNetworks.separatedOmega_real`; see `docs/OMEGA_LOWER_STATUS.md`). Pass's theorem
     proves the **upper** bound `ω ≤ 9/4`.
   - `limit_omega_le_nine_fourths`: any real limit `ω` of `log (separatedRank ℝ n) / log n`
     satisfies `ω ≤ 9 / 4` unconditionally.
   - `externalOmegaNineFourths_implies_omega_eq_nine_fourths`: combining
     `ExternalOmegaNineFourths` with our proved Pass upper bound pins down **exact equality**
     `separatedOmega ℝ = 9 / 4`, `matMulExp ℝ = 9 / 4`, AND proves the full asymptotic limit
     `Tendsto (fun n => log (separatedRank ℝ n) / log n) atTop (𝓝 (9 / 4))` (directly feeding
     `Whole.zeitlin_exponent` and `Unification.RootNineFourths.nat_re_exponent_eq_nine_fourths_mul`).
   - `zeitlin_upper_nine_fourths_add`: unconditional `O(N^(9/4 + ε))` upper bound on the
     Euler–Zeitlin field's `quadraticCount` via `Whole.zeitlin_upper_power`.
-/

namespace Unification.OmegaUpper

open Filter Topology
open Vendor.PaperLib.Cslib
open Vendor.PaperLib.PiTensorProduct
open Whole

noncomputable section

/-! ## Section 1: Exact Bridge Between `Tensor.Rank`, `triRank`, and `Whole.separatedRank` -/

/-- Exact equivalence between `Cslib.Tensor.Rank r (Tensor.mm n n n)` (Pass / `cslib-frontier`)
and `PaperLib.PiTensorProduct.HasTriRankAtMost K r (matMulTensor K n n n)`. -/
theorem tensorRank_mm_iff_hasTriRankAtMost (K : Type*) [CommSemiring K] (n r : ℕ) :
    Tensor.Rank (R := K) r (Tensor.mm n n n) ↔
      HasTriRankAtMost K r (matMulTensor K n n n) := by
  rw [hasTriRankAtMost_iff]
  constructor
  · rintro ⟨α, β, γ, h⟩
    refine ⟨fun t a ↦ α t a, fun t b ↦ β t b, fun t c ↦ γ (c.2, c.1) t, fun a b c ↦ ?_⟩
    have hpt := congrFun (congrFun (congrFun h a) b) (c.2, c.1)
    rw [Tensor.restrict_unit] at hpt
    have hval : matMulTensor K n n n (a, b, c) =
        (Tensor.mm n n n : Tensor K _ _ _) a b (c.2, c.1) := by
      rcases a with ⟨i, j⟩
      rcases b with ⟨j', k⟩
      rcases c with ⟨k', i'⟩
      simp only [matMulTensor_apply, Tensor.mm_apply]
      exact if_congr (by constructor <;> rintro ⟨h1, h2, h3⟩; exact ⟨h3.symm, h1, h2⟩; exact ⟨h2, h3, h1.symm⟩) rfl rfl
    rw [hval, ← hpt]
  · rintro ⟨u, v, w, h⟩
    refine ⟨Matrix.of fun t a ↦ u t a, Matrix.of fun t b ↦ v t b,
      Matrix.of fun c t ↦ w t (c.2, c.1), ?_⟩
    funext a b c
    rw [Tensor.restrict_unit]
    have hpt := h a b (c.2, c.1)
    have hval : (Tensor.mm n n n : Tensor K _ _ _) a b c =
        matMulTensor K n n n (a, b, (c.2, c.1)) := by
      rcases a with ⟨i, j⟩
      rcases b with ⟨j', k⟩
      rcases c with ⟨i', k'⟩
      simp only [matMulTensor_apply, Tensor.mm_apply]
      exact if_congr (by constructor <;> rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, h1.symm⟩; exact ⟨h3.symm, h1, h2⟩) rfl rfl
    rw [hval, hpt]
    rfl

/-- Exact equivalence between `PaperLib.PiTensorProduct.HasTriRankAtMost K r (matMulTensor K n n n)`
and our spine's `Whole.Separated K (Whole.matMul n K) (Fin r)`. -/
theorem hasTriRankAtMost_matMulTensor_iff_separated (K : Type*) [CommRing K] (n r : ℕ) :
    HasTriRankAtMost K r (matMulTensor K n n n) ↔
      Whole.Separated K (Whole.matMul n K) (Fin r) :=
  hasTriRankAtMost_matMulTensor_iff_exists_bilinear_decomp K n n n r

/-- Exact equivalence between Pass's `Tensor.Rank r (Tensor.mm n n n)` and our spine's
`Whole.Separated K (Whole.matMul n K) (Fin r)`. -/
theorem tensorRank_mm_iff_separated (K : Type*) [CommRing K] (n r : ℕ) :
    Tensor.Rank (R := K) r (Tensor.mm n n n) ↔
      Whole.Separated K (Whole.matMul n K) (Fin r) :=
  (tensorRank_mm_iff_hasTriRankAtMost K n r).trans
    (hasTriRankAtMost_matMulTensor_iff_separated K n r)

/-- Exact identity between PaperLib's coordinate tensor rank `triRank K (matMulTensor K n n n)`
and our spine's `Whole.separatedRank K n`. -/
theorem triRank_matMulTensor_eq_separatedRank (K : Type*) [CommRing K] (n : ℕ) :
    triRank K (matMulTensor K n n n) = Whole.separatedRank K n := by
  apply le_antisymm
  · obtain ⟨ι, hι, hcard, hsep⟩ := Nat.sInf_mem ⟨_, Whole.separatedRank_nonempty K n⟩
    let : Fintype ι := hι
    change Fintype.card ι = Whole.separatedRank K n at hcard
    have hsepFin : Whole.Separated K (Whole.matMul n K) (Fin (Whole.separatedRank K n)) :=
      Whole.separated_reindex K (Fintype.equivFinOfCardEq hcard) hsep
    exact (triRank_le_iff K).mpr
      ((hasTriRankAtMost_matMulTensor_iff_separated K n _).mpr hsepFin)
  · have hhas : HasTriRankAtMost K (triRank K (matMulTensor K n n n)) (matMulTensor K n n n) :=
      (triRank_le_iff K).mp le_rfl
    have hsep := (hasTriRankAtMost_matMulTensor_iff_separated K n _).mp hhas
    exact Nat.sInf_le ⟨Fin (triRank K (matMulTensor K n n n)), inferInstance,
      Fintype.card_fin _, hsep⟩

/-- Exact equivalence between Pass's `Tensor.Rank r (Tensor.mm n n n)` and
`Whole.separatedRank K n ≤ r`. -/
theorem tensorRank_mm_iff_separatedRank_le (K : Type*) [CommRing K] (n r : ℕ) :
    Tensor.Rank (R := K) r (Tensor.mm n n n) ↔ Whole.separatedRank K n ≤ r := by
  rw [tensorRank_mm_iff_hasTriRankAtMost, ← triRank_le_iff K,
    triRank_matMulTensor_eq_separatedRank]

/-! ## Section 2: Exact Exponent Bridge (`matMulExp F = separatedOmega F`) -/

/-- A real `τ` is an admissible bilinear-rank exponent for `Whole.separatedRank K` when for every
`ε > 0`, there is a constant `C > 0` such that `Whole.separatedRank K n ≤ C * n ^ (τ + ε)` for
every `n ≥ 1`. This is the `Whole.separatedRank` counterpart of Pass's `AdmissibleExponent`. -/
def AdmissibleRankExponent (K : Type*) [CommRing K] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (Whole.separatedRank K n : ℝ) ≤ C * (n : ℝ) ^ (τ + ε)

/-- Our spine's matrix-multiplication exponent `ω(K)`, defined as the infimum of admissible
exponents for `Whole.separatedRank K`. -/
def separatedOmega (K : Type*) [CommRing K] : ℝ :=
  sInf {τ : ℝ | AdmissibleRankExponent K τ}

/-- Upper-bound counterpart to `Unification.RootNineFourths.ExternalOmegaNineFourths`:
`9 / 4` is an admissible bilinear-rank exponent for `Whole.separatedRank K`. -/
abbrev UpperOmegaNineFourths (K : Type*) [CommRing K] : Prop :=
  AdmissibleRankExponent K ((9 : ℝ) / 4)

/-- Block-recursion upper bound: a single `v × v` bilinear algorithm (`v ≥ 2`) with rank
`≤ v ^ ω₀` (`0 ≤ ω₀`) yields the uniform upper bound
`(Whole.separatedRank F n : ℝ) ≤ v ^ ω₀ * n ^ ω₀` for every `n ≥ 1`. -/
theorem separatedRank_le_of_base_bound (F : Type*) [Field F] {v : ℕ} (hv : 2 ≤ v)
    {ω₀ : ℝ} (hω₀ : 0 ≤ ω₀)
    (hbase : (Whole.separatedRank F v : ℝ) ≤ (v : ℝ) ^ ω₀) :
    ∀ n : ℕ, 1 ≤ n → (Whole.separatedRank F n : ℝ) ≤ (v : ℝ) ^ ω₀ * (n : ℝ) ^ ω₀ := by
  intro n hn
  have hv1 : 1 < v := by omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hexm : ∃ m : ℕ, n ≤ v ^ m := ⟨n, Nat.le_of_lt (Nat.lt_pow_self hv1)⟩
  classical
  let m := Nat.find hexm
  have hm : n ≤ v ^ m := Nat.find_spec hexm
  have hvm_le : ((v ^ m : ℕ) : ℝ) ≤ (v : ℝ) * (n : ℝ) := by
    by_cases hm0 : m = 0
    · rw [hm0, pow_zero, Nat.cast_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      nlinarith
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmprev : v ^ (m - 1) < n :=
        not_le.mp (Nat.find_min hexm (Nat.sub_lt hmpos zero_lt_one))
      have hdecomp : v ^ m = v * v ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hmpos, pow_succ']
      rw [hdecomp, Nat.cast_mul]
      have hprevR : ((v ^ (m - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmprev.le
      exact mul_le_mul_of_nonneg_left hprevR hv_pos.le
  -- Rank bound: `separatedRank F n ≤ separatedRank F (v ^ m) ≤ (separatedRank F v) ^ m`.
  have hrank_v : Tensor.Rank (R := F) (Whole.separatedRank F v) (Tensor.mm v v v) :=
    (tensorRank_mm_iff_separatedRank_le F v _).mpr le_rfl
  have hrank_vm : Tensor.Rank (R := F) ((Whole.separatedRank F v) ^ m)
      (Tensor.mm (v ^ m) (v ^ m) (v ^ m)) :=
    Tensor.Rank.of_isRestriction (Tensor.isRestriction_mm_pow_tpow v m) (hrank_v.tpow m)
  have hrank_n : Tensor.Rank (R := F) ((Whole.separatedRank F v) ^ m) (Tensor.mm n n n) :=
    Tensor.Rank.of_isRestriction (Tensor.isRestriction_mm_of_le hm) hrank_vm
  have hsep_le : Whole.separatedRank F n ≤ (Whole.separatedRank F v) ^ m :=
    (tensorRank_mm_iff_separatedRank_le F n _).mp hrank_n
  calc (Whole.separatedRank F n : ℝ)
      ≤ ((Whole.separatedRank F v : ℝ)) ^ m := by exact_mod_cast hsep_le
    _ ≤ ((v : ℝ) ^ ω₀) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase m
    _ = ((v ^ m : ℕ) : ℝ) ^ ω₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hv_pos.le, Nat.cast_pow,
          ← Real.rpow_natCast (v : ℝ) m, ← Real.rpow_mul hv_pos.le, mul_comm]
    _ ≤ ((v : ℝ) * (n : ℝ)) ^ ω₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) hvm_le hω₀
    _ = (v : ℝ) ^ ω₀ * (n : ℝ) ^ ω₀ := Real.mul_rpow hv_pos.le (Nat.cast_nonneg n)

/-- Lower bound `(n : ℝ) ^ matMulExp F ≤ (Whole.separatedRank F n : ℝ)` for every `n ≥ 1`. -/
theorem rpow_matMulExp_le_separatedRank (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ matMulExp F ≤ (Whole.separatedRank F n : ℝ) := by
  rw [← triRank_matMulTensor_eq_separatedRank]
  exact rpow_matMulExp_le_triRank F hn

/-- Exact characterization of `AdmissibleRankExponent F τ`:
`τ` is an admissible bilinear-rank exponent for `Whole.separatedRank F` if and only if
`PaperLib`'s `matMulExp F ≤ τ`. -/
theorem admissibleRankExponent_iff_matMulExp_le (F : Type*) [Field F] (τ : ℝ) :
    AdmissibleRankExponent F τ ↔ matMulExp F ≤ τ := by
  constructor
  · intro hadm
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨C, hC, hbound⟩ := hadm (ε / 2) (half_pos hε)
    by_contra hlt
    push Not at hlt
    have hgap : 0 < matMulExp F - (τ + ε / 2) := by linarith
    -- For sufficiently large `n`, `C < n ^ (matMulExp F - (τ + ε / 2))`, contradicting `hbound`.
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (matMulExp F - (τ + ε / 2))) atTop atTop :=
      (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
    have hev := (tendsto_atTop.mp htend (C + 1)).and (eventually_ge_atTop 1)
    obtain ⟨n, hgt, hn1⟩ := hev.exists
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlo := rpow_matMulExp_le_separatedRank F hn1
    have hhi := hbound n hn1
    have hle : (n : ℝ) ^ matMulExp F ≤ C * (n : ℝ) ^ (τ + ε / 2) := hlo.trans hhi
    have hpow_pos : 0 < (n : ℝ) ^ (τ + ε / 2) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : (n : ℝ) ^ (matMulExp F - (τ + ε / 2)) ≤ C := by
      rw [Real.rpow_sub hn_pos, div_le_iff₀ hpow_pos]
      exact hle
    linarith
  · intro hle ε hε
    have hlt : matMulExp F < τ + ε := by linarith
    -- By definition of `matMulExp F = ⨅ q ≥ 2, logb q (triRank F ⟨q, q, q⟩)`,
    -- there exists `q ≥ 2` with `logb q (triRank F ⟨q, q, q⟩) < τ + ε`.
    have hbdd : BddBelow (Set.range fun q : {q : ℕ // 2 ≤ q} ↦
        Real.logb (q.1 : ℝ) (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ)) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨q, rfl⟩
      have hq1 : (1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 1 < q.1)
      have hsq : q.1 ^ 2 ≤ triRank F (matMulTensor F q.1 q.1 q.1) :=
        sq_le_triRank_matMulTensor F q.1
      have h4 : 4 ≤ q.1 ^ 2 := by have := q.2; nlinarith
      have hpos : (0 : ℝ) < (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4.trans hsq)
      exact (Real.le_logb_iff_rpow_le hq1 hpos).mpr (by exact_mod_cast hsq)
    have hex : ∃ q : {q : ℕ // 2 ≤ q},
        Real.logb (q.1 : ℝ) (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ) < τ + ε := by
      by_contra hall
      push Not at hall
      have hge : τ + ε ≤ matMulExp F := le_ciInf hall
      linarith
    obtain ⟨⟨v, hv⟩, hlog_lt⟩ := hex
    have hv1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
    have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
    have hsq : v ^ 2 ≤ triRank F (matMulTensor F v v v) := sq_le_triRank_matMulTensor F v
    have h4 : 4 ≤ v ^ 2 := by nlinarith
    have hrk_pos : (0 : ℝ) < (triRank F (matMulTensor F v v v) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4.trans hsq)
    have htri_lt : (triRank F (matMulTensor F v v v) : ℝ) < (v : ℝ) ^ (τ + ε) :=
      (Real.logb_lt_iff_lt_rpow hv1 hrk_pos).mp hlog_lt
    rw [triRank_matMulTensor_eq_separatedRank] at htri_lt
    have hτε_nonneg : 0 ≤ τ + ε := by
      have h2 := two_le_matMulExp F
      linarith
    refine ⟨(v : ℝ) ^ (τ + ε), Real.rpow_pos_of_pos hv_pos _, ?_⟩
    exact separatedRank_le_of_base_bound F hv hτε_nonneg htri_lt.le

/-- **Exact bridge theorem (`matMulExp F = separatedOmega F`):**
PaperLib's coordinate-tensor exponent `matMulExp F` and our spine's `Whole.separatedRank`-based
exponent `separatedOmega F` are literally equal over every field `F`. -/
theorem matMulExp_eq_separatedOmega (F : Type*) [Field F] :
    matMulExp F = separatedOmega F := by
  unfold separatedOmega
  have hset : {τ : ℝ | AdmissibleRankExponent F τ} = Set.Ici (matMulExp F) := by
    ext τ
    exact admissibleRankExponent_iff_matMulExp_le F τ
  rw [hset, csInf_Ici]

theorem two_le_separatedOmega (F : Type*) [Field F] : 2 ≤ separatedOmega F := by
  rw [← matMulExp_eq_separatedOmega]
  exact two_le_matMulExp F

theorem separatedOmega_le_three (F : Type*) [Field F] : separatedOmega F ≤ 3 := by
  rw [← matMulExp_eq_separatedOmega]
  exact matMulExp_le_three F

theorem rpow_separatedOmega_le_separatedRank (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ separatedOmega F ≤ (Whole.separatedRank F n : ℝ) := by
  rw [← matMulExp_eq_separatedOmega]
  exact rpow_matMulExp_le_separatedRank F hn

/-! ## Section 3: Pass's Constructive Upper Bound `ω ≤ 9/4` Becomes a Theorem -/

/-- **Pass (arXiv:2610.28627) upper bound on PaperLib's `matMulExp`:**
over every field `F` of characteristic zero, `matMulExp F ≤ 9 / 4`. -/
theorem matMulExp_le_nine_fourths (F : Type*) [Field F] [CharZero F] :
    matMulExp F ≤ (9 : ℝ) / 4 := by
  refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
  obtain ⟨v, r, hv, hrv, hrank⟩ :=
    Tensor.exists_rank_mm_lt_rpow (K := F) (τ := (9 : ℝ) / 4 + γ) (by linarith)
  have htri_le : triRank F (matMulTensor F v v v) ≤ r := by
    rw [triRank_matMulTensor_eq_separatedRank]
    exact (tensorRank_mm_iff_separatedRank_le F v r).mp hrank
  have hv1 : (1 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 1 < v)
  have hsq : v ^ 2 ≤ triRank F (matMulTensor F v v v) := sq_le_triRank_matMulTensor F v
  have h4 : 4 ≤ v ^ 2 := by nlinarith
  have hrk_pos : (0 : ℝ) < (triRank F (matMulTensor F v v v) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4.trans hsq)
  have htri_lt : (triRank F (matMulTensor F v v v) : ℝ) < (v : ℝ) ^ ((9 : ℝ) / 4 + γ) :=
    lt_of_le_of_lt (by exact_mod_cast htri_le) hrv
  have hlog_lt : Real.logb (v : ℝ) (triRank F (matMulTensor F v v v) : ℝ) < (9 : ℝ) / 4 + γ :=
    (Real.logb_lt_iff_lt_rpow hv1 hrk_pos).mpr htri_lt
  have hbdd : BddBelow (Set.range fun q : {q : ℕ // 2 ≤ q} ↦
      Real.logb (q.1 : ℝ) (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hq1 : (1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (by omega : 1 < q.1)
    have hsq' : q.1 ^ 2 ≤ triRank F (matMulTensor F q.1 q.1 q.1) :=
      sq_le_triRank_matMulTensor F q.1
    have h4' : 4 ≤ q.1 ^ 2 := by have := q.2; nlinarith
    have hpos' : (0 : ℝ) < (triRank F (matMulTensor F q.1 q.1 q.1) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < 4) (h4'.trans hsq')
    exact (Real.le_logb_iff_rpow_le hq1 hpos').mpr (by exact_mod_cast hsq')
  have hci : matMulExp F ≤ Real.logb (v : ℝ) (triRank F (matMulTensor F v v v) : ℝ) :=
    ciInf_le hbdd ⟨v, hv⟩
  exact hci.trans hlog_lt.le

/-- **Upper half of `ExternalOmegaNineFourths` as a THEOREM (`separatedOmega ≤ 9/4`):**
over every field `F` of characteristic zero (in particular `ℝ` and `ℚ`), our spine's
matrix-multiplication exponent satisfies `separatedOmega F ≤ 9 / 4`. -/
theorem separatedOmega_le_nine_fourths (F : Type*) [Field F] [CharZero F] :
    separatedOmega F ≤ (9 : ℝ) / 4 := by
  rw [← matMulExp_eq_separatedOmega]
  exact matMulExp_le_nine_fourths F

/-- **`9 / 4` is an admissible bilinear-rank exponent** (`UpperOmegaNineFourths F`):
for every `ε > 0`, `∃ C > 0, ∀ n ≥ 1, Whole.separatedRank F n ≤ C * n ^ (9/4 + ε)`. -/
theorem admissibleRankExponent_nine_fourths (F : Type*) [Field F] [CharZero F] :
    UpperOmegaNineFourths F :=
  (admissibleRankExponent_iff_matMulExp_le F ((9 : ℝ) / 4)).mpr (matMulExp_le_nine_fourths F)

/-- Explicit `O(n ^ (9/4 + ε))` upper bound on `Whole.separatedRank ℝ n` for every `ε > 0`. -/
theorem separatedRank_real_le_nine_fourths_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Whole.separatedRank ℝ n : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) :=
  admissibleRankExponent_nine_fourths ℝ ε hε

/-- Complete unconditional bracket on the real matrix-multiplication exponent:
`2 ≤ separatedOmega ℝ ≤ 9 / 4`. -/
theorem separatedOmega_real_bounds :
    2 ≤ separatedOmega ℝ ∧ separatedOmega ℝ ≤ (9 : ℝ) / 4 :=
  ⟨two_le_separatedOmega ℝ, separatedOmega_le_nine_fourths ℝ⟩

/-! ## Section 4: Interaction with `ExternalOmegaNineFourths` and Euler–Zeitlin -/

/-- Any real asymptotic limit `ω` of `log (Whole.separatedRank ℝ n) / log n` (as assumed in
`Whole.zeitlin_exponent` and `Unification.RootNineFourths.nat_re_exponent_eq_nine_fourths_mul`)
necessarily satisfies `ω ≤ 9 / 4`. -/
theorem limit_omega_le_nine_fourths {ω : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ω)) :
    ω ≤ (9 : ℝ) / 4 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, hC, hbound⟩ := separatedRank_real_le_nine_fourths_add hε
  have hlogInf : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ ↦ Real.log C / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogInf
  have hrhs : Tendsto (fun n : ℕ ↦ (9 : ℝ) / 4 + ε + Real.log C / Real.log (n : ℝ))
      atTop (𝓝 ((9 : ℝ) / 4 + ε)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (9 : ℝ) / 4 + ε)).add hsmall
  refine le_of_tendsto_of_tendsto hlim hrhs ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hrk_pos : (0 : ℝ) < (Whole.separatedRank ℝ n : ℝ) := by
    have hside := Whole.separated_side_le_rank ℝ n
    exact_mod_cast (by omega : 0 < Whole.separatedRank ℝ n)
  have hle := hbound n hn1
  have hlog_le := Real.log_le_log hrk_pos hle
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
    Real.log_rpow hn_pos] at hlog_le
  have hdiv : Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ) ≤
      (Real.log C + ((9 : ℝ) / 4 + ε) * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hlog_pos.le
  refine hdiv.trans_eq ?_
  field_simp [hlog_pos.ne']
  ring

/-- **Pinning `ω = 9 / 4` from the lower half `ExternalOmegaNineFourths` alone:**
Combining the lower bound `ω_lo : Unification.RootNineFourths.ExternalOmegaNineFourths`
(`c * n ^ (9/4) ≤ Whole.separatedRank ℝ n` for `n ≥ n₀`; taken here as an argument, and
constructed with no hypothesis as `Unification.OmegaNetworks.omegaNineFourths`) with our proved
Pass upper bound (`separatedOmega_le_nine_fourths`) establishes:
1. `separatedOmega ℝ = 9 / 4`,
2. `matMulExp ℝ = 9 / 4`, and
3. the exact asymptotic limit
   `Tendsto (fun n : ℕ => Real.log (Whole.separatedRank ℝ n) / Real.log n) atTop (𝓝 (9 / 4))`
   (matching the exact hypothesis of `Whole.zeitlin_exponent` and
   `Unification.RootNineFourths.nat_re_exponent_eq_nine_fourths_mul`). -/
theorem externalOmegaNineFourths_implies_omega_eq_nine_fourths
    (hlo : Unification.RootNineFourths.ExternalOmegaNineFourths) :
    separatedOmega ℝ = (9 : ℝ) / 4 ∧
    matMulExp ℝ = (9 : ℝ) / 4 ∧
    Tendsto (fun n : ℕ ↦ Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((9 : ℝ) / 4)) := by
  have hlogInf : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ a : ℝ, Tendsto (fun n : ℕ ↦ a / Real.log (n : ℝ)) atTop (𝓝 0) :=
    fun a ↦ tendsto_const_nhds.div_atTop hlogInf
  -- First prove the full asymptotic limit `log (separatedRank ℝ n) / log n → 9/4`.
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((9 : ℝ) / 4)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨C, hC, hbound⟩ := separatedRank_real_le_nine_fourths_add (ε := ε / 2) (half_pos hε)
    have hsm_lo := (Metric.tendsto_atTop.mp (hsmall (Real.log hlo.c))) (ε / 2) (half_pos hε)
    have hsm_hi := (Metric.tendsto_atTop.mp (hsmall (Real.log C))) (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := hsm_lo
    obtain ⟨N₂, hN₂⟩ := hsm_hi
    refine ⟨max (max N₁ N₂) (max hlo.n₀ 2), fun n hn ↦ ?_⟩
    have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnn₀ : hlo.n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn1 : 1 ≤ n := by omega
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hrk_pos : (0 : ℝ) < (Whole.separatedRank ℝ n : ℝ) := by
      have hside := Whole.separated_side_le_rank ℝ n
      exact_mod_cast (by omega : 0 < Whole.separatedRank ℝ n)
    -- Lower bound: `9/4 + log c / log n ≤ log (separatedRank ℝ n) / log n`.
    have hlow_ineq : (9 : ℝ) / 4 + Real.log hlo.c / Real.log (n : ℝ) ≤
        Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ) := by
      have h1 := hlo.rankLower n hnn₀
      have h2 := Real.log_le_log (mul_pos hlo.hc (Real.rpow_pos_of_pos hn_pos _)) h1
      rw [Real.log_mul hlo.hc.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos] at h2
      have h3 := div_le_div_of_nonneg_right h2 hlog_pos.le
      have h4 : (Real.log hlo.c + (9 : ℝ) / 4 * Real.log (n : ℝ)) / Real.log (n : ℝ) =
          (9 : ℝ) / 4 + Real.log hlo.c / Real.log (n : ℝ) := by
        field_simp [hlog_pos.ne']; ring
      linarith
    -- Upper bound: `log (separatedRank ℝ n) / log n ≤ 9/4 + ε/2 + log C / log n`.
    have hhi_ineq : Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ) ≤
        (9 : ℝ) / 4 + ε / 2 + Real.log C / Real.log (n : ℝ) := by
      have h1 := hbound n hn1
      have h2 := Real.log_le_log hrk_pos h1
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos] at h2
      have h3 := div_le_div_of_nonneg_right h2 hlog_pos.le
      have h4 : (Real.log C + ((9 : ℝ) / 4 + ε / 2) * Real.log (n : ℝ)) / Real.log (n : ℝ) =
          (9 : ℝ) / 4 + ε / 2 + Real.log C / Real.log (n : ℝ) := by
        field_simp [hlog_pos.ne']; ring
      linarith
    have hd1 : |Real.log hlo.c / Real.log (n : ℝ)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hN₁ n hnN₁
    have hd2 : |Real.log C / Real.log (n : ℝ)| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hN₂ n hnN₂
    have h1' := abs_lt.mp hd1
    have h2' := abs_lt.mp hd2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Derive `9/4 ≤ separatedOmega ℝ`, hence equality with `separatedOmega_le_nine_fourths`.
  have hge : (9 : ℝ) / 4 ≤ separatedOmega ℝ := by
    rw [← matMulExp_eq_separatedOmega]
    by_contra hlt
    push Not at hlt
    have hδ : 0 < ((9 : ℝ) / 4 - matMulExp ℝ) / 2 := by linarith
    obtain ⟨C, hC, hbound⟩ :=
      (admissibleRankExponent_iff_matMulExp_le ℝ (matMulExp ℝ)).mpr le_rfl
        (((9 : ℝ) / 4 - matMulExp ℝ) / 2) hδ
    have hupper : ∀ᶠ n : ℕ in atTop,
        Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log (n : ℝ) ≤
          matMulExp ℝ + ((9 : ℝ) / 4 - matMulExp ℝ) / 2 + Real.log C / Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hrk_pos : (0 : ℝ) < (Whole.separatedRank ℝ n : ℝ) := by
        have hside := Whole.separated_side_le_rank ℝ n
        exact_mod_cast (by omega : 0 < Whole.separatedRank ℝ n)
      have h2 := Real.log_le_log hrk_pos (hbound n (by omega))
      rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_rpow hn_pos] at h2
      have h3 := div_le_div_of_nonneg_right h2 hlog_pos.le
      refine h3.trans_eq ?_
      field_simp [hlog_pos.ne']
      ring
    have hrhs_lim : Tendsto
        (fun n : ℕ ↦ matMulExp ℝ + ((9 : ℝ) / 4 - matMulExp ℝ) / 2 + Real.log C / Real.log (n : ℝ))
        atTop (𝓝 (matMulExp ℝ + ((9 : ℝ) / 4 - matMulExp ℝ) / 2)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := matMulExp ℝ + ((9 : ℝ) / 4 - matMulExp ℝ) / 2)).add
          (hsmall (Real.log C))
    have hle := le_of_tendsto_of_tendsto hlim hrhs_lim hupper
    linarith
  have heq : separatedOmega ℝ = (9 : ℝ) / 4 :=
    le_antisymm (separatedOmega_le_nine_fourths ℝ) hge
  exact ⟨heq, (matMulExp_eq_separatedOmega ℝ).trans heq, hlim⟩

/-- **Unconditional Euler–Zeitlin upper bound (`O(N^(9/4 + ε))`):**
feeding `separatedRank_real_le_nine_fourths_add` into `Whole.zeitlin_upper_power` yields an
unconditional `O(N^(9/4 + ε))` upper bound on the multiplicative cost `quadraticCount` of any
family `Q` bounded by `2 * separatedRank ℝ N` (such as the Euler–Zeitlin field). -/
theorem zeitlin_upper_nine_fourths_add {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (Q : ℕ → V → W) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      Whole.quadraticCount ℝ (Q N) ≤ 2 * Whole.separatedRank ℝ N →
      ((Whole.quadraticCount ℝ (Q N) : ℕ) : ℝ) ≤ 2 * C * (N : ℝ) ^ ((9 : ℝ) / 4 + ε) := by
  obtain ⟨C, hC, hbound⟩ := separatedRank_real_le_nine_fourths_add hε
  exact ⟨C, hC, fun {N} hN hup ↦ Whole.zeitlin_upper_power Q C ((9 : ℝ) / 4 + ε) hbound hN hup⟩

end

end Unification.OmegaUpper

-- Axiom audit for ported Pass/PaperLib theorems and every new theorem in Unification.OmegaUpper
#print axioms Vendor.PaperLib.Cslib.Tensor.exists_rank_mm_lt_rpow
#print axioms Vendor.PaperLib.PiTensorProduct.two_le_matMulExp
#print axioms Vendor.PaperLib.PiTensorProduct.matMulExp_le_three
#print axioms Unification.OmegaUpper.tensorRank_mm_iff_hasTriRankAtMost
#print axioms Unification.OmegaUpper.hasTriRankAtMost_matMulTensor_iff_separated
#print axioms Unification.OmegaUpper.tensorRank_mm_iff_separated
#print axioms Unification.OmegaUpper.triRank_matMulTensor_eq_separatedRank
#print axioms Unification.OmegaUpper.tensorRank_mm_iff_separatedRank_le
#print axioms Unification.OmegaUpper.separatedRank_le_of_base_bound
#print axioms Unification.OmegaUpper.rpow_matMulExp_le_separatedRank
#print axioms Unification.OmegaUpper.admissibleRankExponent_iff_matMulExp_le
#print axioms Unification.OmegaUpper.matMulExp_eq_separatedOmega
#print axioms Unification.OmegaUpper.two_le_separatedOmega
#print axioms Unification.OmegaUpper.separatedOmega_le_three
#print axioms Unification.OmegaUpper.rpow_separatedOmega_le_separatedRank
#print axioms Unification.OmegaUpper.matMulExp_le_nine_fourths
#print axioms Unification.OmegaUpper.separatedOmega_le_nine_fourths
#print axioms Unification.OmegaUpper.admissibleRankExponent_nine_fourths
#print axioms Unification.OmegaUpper.separatedRank_real_le_nine_fourths_add
#print axioms Unification.OmegaUpper.separatedOmega_real_bounds
#print axioms Unification.OmegaUpper.limit_omega_le_nine_fourths
#print axioms Unification.OmegaUpper.externalOmegaNineFourths_implies_omega_eq_nine_fourths
#print axioms Unification.OmegaUpper.zeitlin_upper_nine_fourths_add
