import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Dequantization
import Unification.MeshBridge
import Unification.ResetFromCollisions
import Unification.Turbulence

/-!
# Bridge Between the OpenAI `ω = 9/4` Tripod Polar Core and Our `9/4` Spine

This module formalizes the exact algebraic core of OpenAI's matrix-multiplication exponent proof
(*The matrix multiplication exponent is nine fourths*, 2026, `https://github.com/openai/math`)
and connects it rigorously — with zero external imports from `openai-math` — to our existing spine:
`Unification.MeshBridge`, `Unification.Dequantization`, `Unification.ResetFromCollisions`,
`Unification.Turbulence`, and `Unification.OmegaUpper`.

## Main Results

1. **Section 1 — Tripod Polar Core (`dStar`, `wireLoad`, `rectBenchmark`, `rectExponent`):**
   - `dStar x y z = x + y + z - (x * y * z) / (x * y + y * z + z * x)` is the harmonic-subtracted
     3-arm tripod shared-label floor (`D_*(a) = ∑ a_i - (∑ a_i⁻¹)⁻¹`).
   - `dStar_ge_eight_ninths`: AM–HM gives `8/9 * (x + y + z) ≤ dStar x y z` for `x, y, z > 0`.
   - `square_load_le_nine_fourths_dStar` & `square_load_eq_nine_fourths_dStar_iff`:
     `wireLoad 1 1 1 x y z ≤ (9/4) * dStar x y z`, with equality iff `x = y = z`; at unit scale
     `dStar x y z = 1`, equality pins `x = y = z = 3/8` and wire lengths `x + y = 3/4`
     (`symmetric_contact_point`).
   - `polar_bound_ordered` & `polar_attained_active`: for `0 < c ≤ min a b`,
     `wireLoad a b c x y z ≤ rectBenchmark a b c * dStar x y z`, attained on the active cone
     `(a + b) * c > a * b`, where `rectBenchmark a b c = (a * b + a * c + b * c)^2 / (4 * a * b * c)`.
   - `rectExponent_square` (`rectExponent 1 1 1 = 9/4`) and `rectExponent_dual_iff`
     (`rectExponent 1 1 t = 2 ↔ t ≤ 1/2`, exact dual exponent `α = 1/2`).

2. **Section 2 — Exact Separation from `3/4`-Compressed Cubic Work (`MeshBridge`, `ResetFromCollisions`):**
   - `rectBenchmark_sub_three_fourths_sum`: on the active cone,
     `rectBenchmark a b c - (3/4) * (a + b + c) = (a^2*(b-c)^2 + b^2*(c-a)^2 + c^2*(a-b)^2)/(8*a*b*c)`.
   - `rectBenchmark_eq_three_fourths_sum_iff`: equality holds iff `a = b = c`.
   - `rectExponent_one_one_strictly_beats_three_fourths`: for `1/2 < t < 1`,
     `max 2 ((3/4) * (2 + t)) < rectExponent 1 1 t` (explicitly `49/24 > 2` at `t = 2/3`).
   - `triple_nine_fourths_coincidence`: all four `9/4` exponents meet at `(1, 1, 1)`, `d = 3`, `β = 2`.
   - `omega_nine_fourths_3D_mesh_packing`: plugging `ω = rectExponent 1 1 1 = 9/4` into
     `MeshBridge.packing_omega_work` in `d = 3` gives `V = n^(27/16)` and `T = n^(9/16)`, strictly
     below Gentleman's `n^(2/3)` and Stout's `n^(3/4)`.

3. **Section 3 — Order-`k` Divergence (`k`-Cycle vs. `k`-Clique vs. `3k/(k+1)`):**
   - `kCycleRatio_eq_cubic_packing_iff`: `2k^2 / (k^2 - 1) = 3k / (k + 1) ↔ k = 3` (for `k ≥ 2`).
   - `kCycleRatio_eq_kCliqueRatio_iff`: `2k^2 / (k^2 - 1) = k^2 / (k + 1) ↔ k = 3` (for `k ≥ 2`).
   - `kCliqueRatio_lt_bipartition_flattening`: for every integer `k ≥ 4`,
     `k^2 / (k + 1) < ⌊k^2 / 4⌋`, showing that `k^2 / (k + 1)` falls strictly below the trivial
     bipartition flattening rank of the `k`-clique.

4. **Section 4 — Exact Boltzmann / Maslov Price-Semiring Bridge (`Dequantization`):**
   - `spectralDirectSumPrice_eq_lse`: OpenAI's scale-`D` direct-sum price `D * log (∑ exp (p_j / D))`
     is literally `Unification.Dequantization.lse D p`, obeys `lse_bounds` (the `D * log n`
     ordinary-sum bound), agrees on pairs with addition in `Dequantization.BoltzmannSemiring D hD`
     (which is `ZeroSumFree`), and dequantises to `finMax` as `D → 0+`.
-/

namespace Unification.OmegaBridge

open Finset Filter Set Topology
open Unification.Dequantization
open Unification.MeshBridge
open Unification.ResetFromCollisions
open Unification.Turbulence

noncomputable section

/-! ## Section 1: Tripod Polar Core of OpenAI's `ω = 9/4` Proof -/

section TripodPolarCore

/-- The harmonic-subtracted 3-arm tripod shared-label lower bound
`D_*(x, y, z) = x + y + z - (x⁻¹ + y⁻¹ + z⁻¹)⁻¹ = x + y + z - xyz / (xy + yz + zx)`. -/
def dStar (x y z : ℝ) : ℝ :=
  x + y + z - x * y * z / (x * y + y * z + z * x)

/-- Total wire price of a rectangular matrix multiplication tensor of log-dimensions `(a, b, c)`
on a 3-arm metric tripod with arm lengths `(x, y, z)` (wire lengths `x+y`, `x+z`, `y+z`):
`a*(x+y) + b*(x+z) + c*(y+z) = x*(a+b) + y*(a+c) + z*(b+c)`. -/
def wireLoad (a b c x y z : ℝ) : ℝ :=
  x * (a + b) + y * (a + c) + z * (b + c)

/-- Rectangular matrix-multiplication exponent benchmark on the cone `c ≤ min a b`. -/
def rectBenchmark (a b c : ℝ) : ℝ :=
  a + b + (max ((a + b) * c - a * b) 0) ^ 2 / (4 * a * b * c)

/-- Symmetric rectangular matrix-multiplication exponent `U(a, b, c)` for `a, b, c ≥ 0`. -/
def rectExponent (a b c : ℝ) : ℝ :=
  if c ≤ min a b then rectBenchmark a b c
  else if a ≤ b then rectBenchmark b c a
  else rectBenchmark c a b

/-- Weighted Cauchy–Schwarz lower bound for the harmonic term of `dStar`. -/
private theorem harmonic_le_weighted_sq {x y z s t u : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : s + t + u = 1) :
    x * y * z / (x * y + y * z + z * x) ≤ x * s ^ 2 + y * t ^ 2 + z * u ^ 2 := by
  rcases eq_or_lt_of_le (by positivity : 0 ≤ x * y + y * z + z * x) with h | h
  · rw [← h, div_zero]
    positivity
  · apply (div_le_iff₀ h).2
    have hsq : 0 ≤ z * (x * s - y * t) ^ 2 + y * (x * s - z * u) ^ 2 + x * (y * t - z * u) ^ 2 := by
      positivity
    calc
      x * y * z = x * y * z * (s + t + u) ^ 2 := by rw [hs]; ring
      _ ≤ (x * s ^ 2 + y * t ^ 2 + z * u ^ 2) * (x * y + y * z + z * x) := by linarith only [hsq]

/-- For positive tripod arms, `dStar x y z > 0`. -/
theorem dStar_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < dStar x y z := by
  have h := harmonic_le_weighted_sq hx.le hy.le hz.le (show (1 : ℝ) + 0 + 0 = 1 by norm_num)
  unfold dStar
  linarith

/-- **3-arm AM–HM tripod inequality** (`contact.tex`, eq. `eq:arm-perimeter`):
for all `x, y, z > 0`, `8/9 * (x + y + z) ≤ dStar x y z`. -/
theorem dStar_ge_eight_ninths {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (8 : ℝ) / 9 * (x + y + z) ≤ dStar x y z := by
  have hden : 0 < x * y + y * z + z * x := by positivity
  have hamhm : 9 * (x * y * z) ≤ (x + y + z) * (x * y + y * z + z * x) := by
    have hsq : 0 ≤ z * (x - y) ^ 2 + y * (x - z) ^ 2 + x * (y - z) ^ 2 := by positivity
    linarith only [hsq]
  have hdiv : x * y * z / (x * y + y * z + z * x) ≤ (x + y + z) / 9 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 9)]
    linarith
  unfold dStar
  linarith

/-- **Square tripod perimeter bound (`ω ≤ 9/4` core):**
for all positive tripod arms `x, y, z`, `wireLoad 1 1 1 x y z ≤ (9/4) * dStar x y z`. -/
theorem square_load_le_nine_fourths_dStar {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    wireLoad 1 1 1 x y z ≤ (9 : ℝ) / 4 * dStar x y z := by
  have h := dStar_ge_eight_ninths hx hy hz
  unfold wireLoad
  linarith

/-- **Equality characterization for the square tripod bound:**
for positive arms `x, y, z`, `wireLoad 1 1 1 x y z = (9/4) * dStar x y z` iff `x = y ∧ y = z`. -/
theorem square_load_eq_nine_fourths_dStar_iff {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    wireLoad 1 1 1 x y z = (9 : ℝ) / 4 * dStar x y z ↔ x = y ∧ y = z := by
  have hden : 0 < x * y + y * z + z * x := by positivity
  constructor
  · intro heq
    unfold wireLoad dStar at heq
    have hratio : x * y * z / (x * y + y * z + z * x) = (x + y + z) / 9 := by linarith
    have hcross : 9 * (x * y * z) = (x + y + z) * (x * y + y * z + z * x) := by
      have h1 := (div_eq_div_iff hden.ne' (by norm_num : (9 : ℝ) ≠ 0)).mp hratio
      linarith
    have hsumsq : z * (x - y) ^ 2 + y * (x - z) ^ 2 + x * (y - z) ^ 2 = 0 := by
      linarith only [hcross]
    have h1 : 0 ≤ z * (x - y) ^ 2 := by positivity
    have h2 : 0 ≤ y * (x - z) ^ 2 := by positivity
    have h3 : 0 ≤ x * (y - z) ^ 2 := by positivity
    have hz0 : z * (x - y) ^ 2 = 0 := by linarith
    have hx0 : x * (y - z) ^ 2 = 0 := by linarith
    have hxy : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left hz.ne'))
    have hyz : y = z := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx0).resolve_left hx.ne'))
    exact ⟨hxy, hyz⟩
  · rintro ⟨rfl, rfl⟩
    unfold wireLoad dStar
    field_simp [hx.ne']
    ring

/-- **Extremal scale-1 spectral contact point** (Corollary `cor:extremal-price`, `contact.tex:705–720`):
at scale `dStar x y z = 1`, achieving `wireLoad 1 1 1 x y z = 9/4` uniquely pins all three arm
lengths to `3/8` and all three wire lengths to `3/4`. -/
theorem symmetric_contact_point {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : dStar x y z = 1) (hl : wireLoad 1 1 1 x y z = 9 / 4) :
    x = 3 / 8 ∧ y = 3 / 8 ∧ z = 3 / 8 ∧ x + y = 3 / 4 ∧ y + z = 3 / 4 ∧ z + x = 3 / 4 := by
  have heq : wireLoad 1 1 1 x y z = 9 / 4 * dStar x y z := by rw [hd, mul_one, hl]
  obtain ⟨rfl, rfl⟩ := (square_load_eq_nine_fourths_dStar_iff hx hy hz).mp heq
  unfold wireLoad at hl
  have hxval : x = 3 / 8 := by linarith
  refine ⟨hxval, hxval, hxval, by linarith, by linarith, by linarith⟩

/-- In the active cone `(a + b) * c > a * b`, `rectBenchmark a b c = (ab + ac + bc)^2 / (4abc)`. -/
theorem rectBenchmark_active_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hact : a * b < (a + b) * c) :
    rectBenchmark a b c = (a * b + a * c + b * c) ^ 2 / (4 * a * b * c) := by
  unfold rectBenchmark
  rw [max_eq_left (sub_nonneg.mpr hact.le)]
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

/-- Three-weight certificate for the rectangular polar inequality (`Rectangle/Rows.lean:173–182`). -/
private theorem polar_certificate {a b c x y z s t u v : ℝ}
    (hv : 0 ≤ v) (hs : s + t + u = 1)
    (h₁ : a + b ≤ v * (1 - s ^ 2)) (h₂ : a + c ≤ v * (1 - t ^ 2))
    (h₃ : b + c ≤ v * (1 - u ^ 2)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    wireLoad a b c x y z ≤ v * dStar x y z := by
  calc
    wireLoad a b c x y z
        ≤ x * (v * (1 - s ^ 2)) + y * (v * (1 - t ^ 2)) + z * (v * (1 - u ^ 2)) := by
          unfold wireLoad; gcongr
    _ = v * (x + y + z - (x * s ^ 2 + y * t ^ 2 + z * u ^ 2)) := by ring
    _ ≤ v * dStar x y z := by
          unfold dStar
          exact mul_le_mul_of_nonneg_left
            (sub_le_sub_left (harmonic_le_weighted_sq hx hy hz hs) _) hv

/-- **Full rectangular polar upper bound** (`Rectangle/Rows.lean:196–230`):
for `0 < c ≤ min a b` and any nonnegative tripod arms `x, y, z`,
`wireLoad a b c x y z ≤ rectBenchmark a b c * dStar x y z`. -/
theorem polar_bound_ordered {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    wireLoad a b c x y z ≤ rectBenchmark a b c * dStar x y z := by
  by_cases h : (a + b) * c ≤ a * b
  · have hbm : rectBenchmark a b c = a + b := by
      simp [rectBenchmark, max_eq_right (sub_nonpos.mpr h)]
    rw [hbm]
    refine polar_certificate (s := 0) (t := b / (a + b)) (u := a / (a + b))
      (by positivity) ?_ (by simp) ?_ ?_ hx hy hz
    · field_simp; ring
    · field_simp; nlinarith only [h]
    · field_simp; nlinarith only [h]
  · have hact : a * b < (a + b) * c := lt_of_not_ge h
    rw [rectBenchmark_active_eq ha hb hc hact]
    let K := a * b + a * c + b * c
    have hK : 0 < K := by positivity
    let v := K ^ 2 / (4 * a * b * c)
    let s := 1 - 2 * a * b / K
    let t := 1 - 2 * a * c / K
    let u := 1 - 2 * b * c / K
    have hsum : s + t + u = 1 := by unfold s t u K; field_simp; ring
    have h₁ : a + b = v * (1 - s ^ 2) := by unfold v s K; field_simp; ring
    have h₂ : a + c = v * (1 - t ^ 2) := by unfold v t K; field_simp; ring
    have h₃ : b + c = v * (1 - u ^ 2) := by unfold v u K; field_simp; ring
    exact polar_certificate (by positivity) hsum h₁.le h₂.le h₃.le hx hy hz

/-- **Attainment of the polar bound on the active cone:**
when `0 < c ≤ min a b` and `a * b < (a + b) * c`, there exist positive tripod arms `(x, y, z)`
achieving exact equality `wireLoad a b c x y z = rectBenchmark a b c * dStar x y z`. -/
theorem polar_attained_active {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b)
    (hact : a * b < (a + b) * c) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      wireLoad a b c x y z = rectBenchmark a b c * dStar x y z := by
  let K := a * b + a * c + b * c
  have hK : 0 < K := by positivity
  let s := 1 - 2 * a * b / K
  let t := 1 - 2 * a * c / K
  let u := 1 - 2 * b * c / K
  have hs : 0 < s := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; linarith))
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; nlinarith))
  have hu : 0 < u := sub_pos.mpr ((div_lt_one hK).2 (by unfold K; nlinarith))
  have hsum : s + t + u = 1 := by unfold s t u K; field_simp; ring
  refine ⟨s⁻¹, t⁻¹, u⁻¹, inv_pos.mpr hs, inv_pos.mpr ht, inv_pos.mpr hu, ?_⟩
  rw [rectBenchmark_active_eq ha hb hc hact]
  let v := K ^ 2 / (4 * a * b * c)
  have h₁ : a + b = v * (1 - s ^ 2) := by unfold v s K; field_simp; ring
  have h₂ : a + c = v * (1 - t ^ 2) := by unfold v t K; field_simp; ring
  have h₃ : b + c = v * (1 - u ^ 2) := by unfold v u K; field_simp; ring
  have hharm : s⁻¹ * t⁻¹ * u⁻¹ / (s⁻¹ * t⁻¹ + t⁻¹ * u⁻¹ + u⁻¹ * s⁻¹) = 1 := by
    field_simp [hs.ne', ht.ne', hu.ne']
    linarith
  change wireLoad a b c s⁻¹ t⁻¹ u⁻¹ = v * dStar s⁻¹ t⁻¹ u⁻¹
  rw [wireLoad, h₁, h₂, h₃, dStar, hharm]
  have hcancel : ∀ p : ℝ, 0 < p → p⁻¹ * (v * (1 - p ^ 2)) = v * (p⁻¹ - p) := fun p hp => by
    field_simp [hp.ne']
  rw [hcancel s hs, hcancel t ht, hcancel u hu, ← hsum]
  ring

/-- At the symmetric square `(1, 1, 1)`, `rectExponent 1 1 1 = 9 / 4`. -/
theorem rectExponent_square : rectExponent 1 1 1 = (9 : ℝ) / 4 := by
  unfold rectExponent rectBenchmark
  norm_num

/-- For square outputs `(1, 1, t)` with `0 ≤ t ≤ 1`, `rectExponent 1 1 t` equals `2`
if and only if `t ≤ 1 / 2` (exact dual exponent `α = 1 / 2`). -/
theorem rectExponent_dual_iff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rectExponent 1 1 t = 2 ↔ t ≤ 1 / 2 := by
  have hmin : t ≤ min (1 : ℝ) 1 := by simpa using ht1
  rw [rectExponent, ite_eq_left hmin, rectBenchmark]
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · norm_num
  · constructor
    · intro heq
      have hzero : (max ((1 + 1) * t - 1 * 1) 0) ^ 2 / (4 * 1 * 1 * t) = 0 := by linarith
      have hsq : (max ((1 + 1) * t - 1 * 1) 0) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
      have hmax : max ((1 + 1) * t - 1 * 1) 0 = 0 := sq_eq_zero_iff.mp hsq
      have hle : (1 + 1) * t - 1 * 1 ≤ 0 := max_eq_right_iff.mp hmax
      linarith
    · intro hle
      have hsub : (1 + 1) * t - 1 * 1 ≤ 0 := by linarith
      rw [max_eq_right hsub]
      norm_num

end TripodPolarCore

/-! ## Section 2: Exact Separation from `3/4`-Compressed Cubic Work and `MeshBridge` -/

section SeparationFromPacking

/-- **Exact quadratic surplus over `3/4`-compressed cubic work:**
on the active cone `(a + b) * c > a * b`, `rectBenchmark a b c` exceeds `(3/4) * (a + b + c)` by
`(a^2*(b-c)^2 + b^2*(c-a)^2 + c^2*(a-b)^2) / (8*a*b*c)`. -/
theorem rectBenchmark_sub_three_fourths_sum {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hact : a * b < (a + b) * c) :
    rectBenchmark a b c - (3 : ℝ) / 4 * (a + b + c) =
      (a ^ 2 * (b - c) ^ 2 + b ^ 2 * (c - a) ^ 2 + c ^ 2 * (a - b) ^ 2) / (8 * a * b * c) := by
  rw [rectBenchmark_active_eq ha hb hc hact]
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

/-- `rectBenchmark a b c ≥ (3/4) * (a + b + c)` on the active cone. -/
theorem rectBenchmark_ge_three_fourths_sum {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hact : a * b < (a + b) * c) :
    (3 : ℝ) / 4 * (a + b + c) ≤ rectBenchmark a b c := by
  have h := rectBenchmark_sub_three_fourths_sum ha hb hc hact
  have hnonneg :
      0 ≤ (a ^ 2 * (b - c) ^ 2 + b ^ 2 * (c - a) ^ 2 + c ^ 2 * (a - b) ^ 2) / (8 * a * b * c) := by
    positivity
  linarith

/-- On the active cone, `rectBenchmark a b c` coincides with `(3/4) * (a + b + c)`
**if and only if** the product is square (`a = b ∧ b = c`). -/
theorem rectBenchmark_eq_three_fourths_sum_iff {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hact : a * b < (a + b) * c) :
    rectBenchmark a b c = (3 : ℝ) / 4 * (a + b + c) ↔ a = b ∧ b = c := by
  constructor
  · intro heq
    have h := rectBenchmark_sub_three_fourths_sum ha hb hc hact
    rw [heq, sub_self] at h
    have hnum : a ^ 2 * (b - c) ^ 2 + b ^ 2 * (c - a) ^ 2 + c ^ 2 * (a - b) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h.symm).resolve_right (by positivity)
    have h1 : 0 ≤ a ^ 2 * (b - c) ^ 2 := by positivity
    have h2 : 0 ≤ b ^ 2 * (c - a) ^ 2 := by positivity
    have h3 : 0 ≤ c ^ 2 * (a - b) ^ 2 := by positivity
    have hbc0 : a ^ 2 * (b - c) ^ 2 = 0 := by linarith
    have hab0 : c ^ 2 * (a - b) ^ 2 = 0 := by linarith
    have hbc : b = c :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hbc0).resolve_left (pow_pos ha 2).ne'))
    have hab : a = b :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hab0).resolve_left (pow_pos hc 2).ne'))
    exact ⟨hab, hbc⟩
  · rintro ⟨rfl, rfl⟩
    have h := rectBenchmark_sub_three_fourths_sum ha ha ha hact
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_div] at h
    linarith

/-- For every `t ∈ (1/2, 1)`, OpenAI's rectangular exponent `rectExponent 1 1 t` lies strictly
above the flat `3/4`-compressed cubic-work envelope `max 2 ((3/4) * (2 + t))`. -/
theorem rectExponent_one_one_strictly_beats_three_fourths {t : ℝ}
    (htlo : 1 / 2 < t) (hthi : t < 1) :
    max 2 ((3 : ℝ) / 4 * (2 + t)) < rectExponent 1 1 t := by
  have hmin : t ≤ min (1 : ℝ) 1 := by simpa using hthi.le
  rw [rectExponent, ite_eq_left hmin]
  have hact : (1 : ℝ) * 1 < (1 + 1) * t := by linarith
  have htpos : 0 < t := by linarith
  apply max_lt
  · unfold rectBenchmark
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (1 + 1) * t - 1 * 1)]
    have hpos : 0 < ((1 + 1) * t - 1 * 1) ^ 2 / (4 * 1 * 1 * t) := by
      apply div_pos
      · exact sq_pos_of_pos (by linarith)
      · positivity
    linarith
  · have h := rectBenchmark_sub_three_fourths_sum zero_lt_one zero_lt_one htpos hact
    have hpos :
        0 < ((1 : ℝ) ^ 2 * (1 - t) ^ 2 + 1 ^ 2 * (t - 1) ^ 2 + t ^ 2 * (1 - 1) ^ 2) /
          (8 * 1 * 1 * t) := by
      apply div_pos
      · have h1 : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      · positivity
    linarith

/-- Explicit witness at `t = 2/3`: the linear `3/4` envelope is `2`, while
`rectExponent 1 1 (2/3) = 49 / 24 > 2`. -/
theorem rectExponent_two_thirds_witness :
    max 2 ((3 : ℝ) / 4 * (2 + 2 / 3)) = 2 ∧ rectExponent 1 1 (2 / 3) = 49 / 24 := by
  constructor
  · norm_num
  · unfold rectExponent rectBenchmark
    norm_num

/-- **Pointwise Coincidence of All Four `9/4` Exponents:**
at the symmetric square `(1, 1, 1)`, spatial dimension `d = 3`, and finite-variance reset
steepness `β = 2`, OpenAI's tripod exponent, Stout's `3`-space cubic packing exponent,
`ResetFromCollisions.cellCountExp 3 2`, and `Turbulence.cellExp 3 1` all equal `9/4`. -/
theorem triple_nine_fourths_coincidence :
    rectExponent 1 1 1 = (9 : ℝ) / 4 ∧
    (3 * (3 : ℝ)) / ((3 : ℝ) + 1) = (9 : ℝ) / 4 ∧
    ResetFromCollisions.cellCountExp 3 2 = (9 : ℝ) / 4 ∧
    ((Turbulence.cellExp 3 1 : ℚ) : ℝ) = (9 : ℝ) / 4 := by
  refine ⟨rectExponent_square, by norm_num, ?_, ?_⟩
  · unfold ResetFromCollisions.cellCountExp ResetFromCollisions.cutoffExp
    norm_num
  · unfold Turbulence.cellExp Turbulence.sideExp
    norm_num

/-- **Packing Incompatibility (`MeshBridge`):**
feeding `ω = rectExponent 1 1 1 = 9/4` into `MeshBridge.packing_omega_work` in `d = 3` space
saturates at `V = n^(27/16)` and `T = n^(9/16)`, strictly below Gentleman's communication
exponent `2/3` and Stout's no-cancellation exponent `3/4`. -/
theorem omega_nine_fourths_3D_mesh_packing {n V T : ℝ}
    (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) :
    (SaturatesPacking 3 (n ^ rectExponent 1 1 1) V T ↔
      V = n ^ ((27 : ℝ) / 16) ∧ T = n ^ ((9 : ℝ) / 16)) ∧
    ((9 : ℝ) / 16 < 2 / 3 ∧ (2 : ℝ) / 3 < 3 / 4) := by
  rw [rectExponent_square]
  have h := (packing_omega_work (d := 3) (ω := (9 : ℝ) / 4) (by norm_num) hn hV hT).2.2
  have hVexp : ((9 : ℝ) / 4 * (3 : ℝ)) / ((3 : ℝ) + 1) = 27 / 16 := by norm_num
  have hTexp : ((9 : ℝ) / 4) / ((3 : ℝ) + 1) = 9 / 16 := by norm_num
  rw [hVexp, hTexp] at h
  exact ⟨h, by norm_num⟩

end SeparationFromPacking

/-! ## Section 3: Order-`k` Divergence (`k`-Cycle vs. `k`-Clique vs. Packing) -/

section OrderKDivergence

/-- Hypothetical `k`-arm unit-star harmonic-subtracted rate `k - 1 / k`. -/
def kStarDStar (k : ℝ) : ℝ :=
  k - 1 / k

/-- Perimeter-to-`kStarDStar` ratio for a `k`-cycle of `k` wires of length `2` (naive work `n^k`). -/
def kCycleRatio (k : ℝ) : ℝ :=
  (2 * k) / kStarDStar k

/-- Perimeter-to-`kStarDStar` ratio for a `k`-clique of `k*(k-1)/2` wires of length `2`
(naive work `n^(k(k-1)/2)`). -/
def kCliqueRatio (k : ℝ) : ℝ :=
  (k * (k - 1)) / kStarDStar k

theorem kCycleRatio_eq {k : ℝ} (hk : 2 ≤ k) :
    kCycleRatio k = 2 * k ^ 2 / (k ^ 2 - 1) := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k ^ 2 - 1 ≠ 0 := by nlinarith
  unfold kCycleRatio kStarDStar
  field_simp [hk0, hk1]

theorem kCliqueRatio_eq {k : ℝ} (hk : 2 ≤ k) :
    kCliqueRatio k = k ^ 2 / (k + 1) := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have hkp : k + 1 ≠ 0 := by linarith
  have hk2 : k ^ 2 - 1 ≠ 0 := by nlinarith
  unfold kCliqueRatio kStarDStar
  have hsub : k - 1 / k = (k - 1) * (k + 1) / k := by
    field_simp [hk0]; ring
  rw [hsub]
  field_simp [hk0, hk1, hkp]

/-- For `k ≥ 2`, the `k`-cycle harmonic-star ratio `2k^2 / (k^2 - 1)` coincides with
Stout's `k`-dimensional cubic packing exponent `3k / (k + 1)` **if and only if `k = 3`**. -/
theorem kCycleRatio_eq_cubic_packing_iff {k : ℝ} (hk : 2 ≤ k) :
    kCycleRatio k = (3 * k) / (k + 1) ↔ k = 3 := by
  rw [kCycleRatio_eq hk]
  have hk1 : k ^ 2 - 1 ≠ 0 := by nlinarith
  have hkp : k + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hk1 hkp]
  constructor
  · intro h
    have hfac : k * (k + 1) * (3 - k) = 0 := by linarith
    have hkpos : 0 < k * (k + 1) := by nlinarith
    have h3 : 3 - k = 0 := (mul_eq_zero.mp hfac).resolve_left hkpos.ne'
    linarith
  · rintro rfl
    norm_num

/-- For `k ≥ 2`, the `k`-cycle ratio `2k^2 / (k^2 - 1)` coincides with `k^2 / (k + 1)`
**if and only if `k = 3`** (where both equal `9/4`). -/
theorem kCycleRatio_eq_kCliqueRatio_iff {k : ℝ} (hk : 2 ≤ k) :
    kCycleRatio k = kCliqueRatio k ↔ k = 3 := by
  rw [kCycleRatio_eq hk, kCliqueRatio_eq hk]
  have hk1 : k ^ 2 - 1 ≠ 0 := by nlinarith
  have hkp : k + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hk1 hkp]
  constructor
  · intro h
    have hfac : k ^ 2 * (k + 1) * (3 - k) = 0 := by linarith
    have hpos : 0 < k ^ 2 * (k + 1) := by positivity
    have h3 : 3 - k = 0 := (mul_eq_zero.mp hfac).resolve_left hpos.ne'
    linarith
  · rintro rfl
    norm_num

/-- **Obstruction for `k`-cliques at `k ≥ 4`:**
for every integer `k ≥ 4`, the algebraic ratio `k^2 / (k + 1)` is strictly smaller than the
trivial balanced-bipartition flattening rank exponent `⌊k^2 / 4⌋` (e.g. `16/5 < 4` at `k = 4`). -/
theorem kCliqueRatio_lt_bipartition_flattening {k : ℕ} (hk : 4 ≤ k) :
    kCliqueRatio (k : ℝ) < ((k * k / 4 : ℕ) : ℝ) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [kCliqueRatio_eq hkR]
  have hkp : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [div_lt_iff₀ hkp]
  have hnat : k * k ≤ 4 * (k * k / 4) + 3 := by omega
  have hnatR : (k : ℝ) ^ 2 ≤ 4 * ((k * k / 4 : ℕ) : ℝ) + 3 := by
    have h' : ((k * k : ℕ) : ℝ) ≤ ((4 * (k * k / 4) + 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h'
    nlinarith
  nlinarith

end OrderKDivergence

/-! ## Section 4: Exact Boltzmann / Maslov Price-Semiring Bridge (`Dequantization`) -/

section PriceSemiringBridge

/-- OpenAI's scale-`D` direct-sum price rule (`prices.tex:29`, `eq:prices-axioms`):
`p(⨁_j T_j) = D * log (∑_j exp (p(T_j) / D))`. -/
def spectralDirectSumPrice {n : ℕ} (D : ℝ) (p : Fin n → ℝ) : ℝ :=
  D * Real.log (∑ j : Fin n, Real.exp (p j / D))

/-- **Exact identity with `Unification.Dequantization.lse`:**
OpenAI's direct-sum price at scale `D` is literally the temperature-`D` log-sum-exp function. -/
theorem spectralDirectSumPrice_eq_lse {n : ℕ} (D : ℝ) (p : Fin n → ℝ) :
    spectralDirectSumPrice D p = Dequantization.lse D p :=
  rfl

/-- For two summands, OpenAI's direct-sum price is literally binary `Dequantization.lseAdd D`
(the addition of `Dequantization.BoltzmannSemiring D hD`, which is `ZeroSumFree`). -/
theorem spectralDirectSumPrice_two_eq_lseAdd (D x y : ℝ) :
    spectralDirectSumPrice D ![x, y] = Dequantization.lseAdd D x y :=
  Dequantization.lse_two_eq_lseAdd D x y

/-- **Ordinary-sum price sandwich (`prices.tex:58, 201`, `valued.tex:55, 252`):**
for `n ≥ 1` and scale `D > 0`,
`max_j p_j ≤ spectralDirectSumPrice D p ≤ max_j p_j + D * log n`. -/
theorem spectralDirectSumPrice_bounds {n : ℕ} (hn : 1 ≤ n) {D : ℝ} (hD : 0 < D) (p : Fin n → ℝ) :
    Dequantization.finMax hn p ≤ spectralDirectSumPrice D p ∧
      spectralDirectSumPrice D p ≤ Dequantization.finMax hn p + D * Real.log n :=
  Dequantization.lse_bounds hn hD p

/-- **Zero-scale tropical / Maslov limit:**
as the price scale `D → 0+`, OpenAI's direct-sum price dequantises to `max_j p_j`. -/
theorem tendsto_spectralDirectSumPrice_tropical {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℝ) :
    Tendsto (fun D : ℝ => spectralDirectSumPrice D p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Dequantization.finMax hn p)) :=
  Dequantization.tendsto_lse_finMax hn p

/-- The spectral price carrier `BoltzmannSemiring D hD` (at any positive scale `D > 0`) is
`ZeroSumFree` (no cancellation at the invariant/price level, even when the underlying tensors live
over a field with subtraction). -/
theorem spectralPrice_carrier_zeroSumFree {D : ℝ} (hD : 0 < D) :
    Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring D hD) :=
  Dequantization.zeroSumFree_boltzmannSemiring hD

end PriceSemiringBridge

end

end Unification.OmegaBridge

-- Standard-three axioms audit for every theorem in Unification.OmegaBridge
#print axioms Unification.OmegaBridge.dStar_pos
#print axioms Unification.OmegaBridge.dStar_ge_eight_ninths
#print axioms Unification.OmegaBridge.square_load_le_nine_fourths_dStar
#print axioms Unification.OmegaBridge.square_load_eq_nine_fourths_dStar_iff
#print axioms Unification.OmegaBridge.symmetric_contact_point
#print axioms Unification.OmegaBridge.rectBenchmark_active_eq
#print axioms Unification.OmegaBridge.polar_bound_ordered
#print axioms Unification.OmegaBridge.polar_attained_active
#print axioms Unification.OmegaBridge.rectExponent_square
#print axioms Unification.OmegaBridge.rectExponent_dual_iff
#print axioms Unification.OmegaBridge.rectBenchmark_sub_three_fourths_sum
#print axioms Unification.OmegaBridge.rectBenchmark_ge_three_fourths_sum
#print axioms Unification.OmegaBridge.rectBenchmark_eq_three_fourths_sum_iff
#print axioms Unification.OmegaBridge.rectExponent_one_one_strictly_beats_three_fourths
#print axioms Unification.OmegaBridge.rectExponent_two_thirds_witness
#print axioms Unification.OmegaBridge.triple_nine_fourths_coincidence
#print axioms Unification.OmegaBridge.omega_nine_fourths_3D_mesh_packing
#print axioms Unification.OmegaBridge.kCycleRatio_eq
#print axioms Unification.OmegaBridge.kCliqueRatio_eq
#print axioms Unification.OmegaBridge.kCycleRatio_eq_cubic_packing_iff
#print axioms Unification.OmegaBridge.kCycleRatio_eq_kCliqueRatio_iff
#print axioms Unification.OmegaBridge.kCliqueRatio_lt_bipartition_flattening
#print axioms Unification.OmegaBridge.spectralDirectSumPrice_eq_lse
#print axioms Unification.OmegaBridge.spectralDirectSumPrice_two_eq_lseAdd
#print axioms Unification.OmegaBridge.spectralDirectSumPrice_bounds
#print axioms Unification.OmegaBridge.tendsto_spectralDirectSumPrice_tropical
#print axioms Unification.OmegaBridge.spectralPrice_carrier_zeroSumFree
