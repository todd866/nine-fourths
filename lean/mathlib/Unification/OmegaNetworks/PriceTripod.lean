-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMotion
import Unification.OmegaNetworks.PriceArms
import Unification.OmegaNetworks.PriceSparse

open Unification.OmegaNetworks.Circuit

section
/-!
# Private products below the harmonic threshold

The rectangular upper bound at inner width one half suffices.
Approaching that width from below leaves room for the power and
sparsification overheads without a strict dual improvement.
-/

namespace Unification.OmegaNetworks.Compression.Prices.Motion

private theorem threshold_rank (F : Type) [Field F] {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ s j r : ℕ, n ≤ s ∧ (s : ℝ) ^ (1 / 2 : ℝ) ≤ j ∧
      (r : ℝ) ≤ (s : ℝ) ^ (2 + δ) ∧ Rectangle.RankLE F s s j r := by
  have h := Rectangle.upper_of_diagonal (Rectangle.support F) (Rectangle.diagonal F)
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num [Rectangle.U, Rectangle.benchmark] at h
  obtain ⟨m, r, hm, hr, hs⟩ :=
    (Rectangle.exponent_lt_iff_rank zero_le_one zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (h.trans_lt (lt_add_of_pos_right 2 hδ))
  rw [Rectangle.side_one] at hr
  refine ⟨m ^ n, (Rectangle.side m (1 / 2)) ^ n, r ^ n, (Nat.lt_pow_self (by omega : 1 < m)).le,
    Nat.ceil_le.mp (Rectangle.side_pow (le_rfl : Rectangle.side m (1 / 2) ≤ _) n), ?_, hr.pow n⟩
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hs.le _

theorem weak_private (F : Type) [Field F] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∃ s j r p : ℕ, n ≤ s ∧ 0 < r ∧ 0 < p ∧
      (s : ℝ) ^ (1 / 2 - ε) * p ≤ j ∧ (r : ℝ) ≤ (s : ℝ) ^ (2 - δ) ∧ j ≤ s ^ 3 ∧ Decodes F s j r p := by
  obtain ⟨δ, hd, h⟩ := private_at_rate (x := 1 / 2 - ε) (sparseApprox F) hε
    (fun δ hδ n => by rw [sub_add_cancel]; exact threshold_rank F hδ n)
  refine ⟨δ, hd, fun n => ?_⟩
  obtain ⟨s, j, r, p, hs, hr, hp, he, hb, hj, hdec⟩ := h (max 1 n)
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (le_max_left 1 n).trans hs
  refine ⟨s, j, r, p, (le_max_right _ _).trans hs, hr, hp, ?_, hb, hj, hdec⟩
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hs' (le_add_of_nonneg_right hd.le))
    (Nat.cast_nonneg _)).trans he

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# Contact on three fixed rays

Apply the one-sided short-sum bound at the two moving sites. Its two
labels have identical wire distances. The universal harmonic lower
bound on one of them therefore gives an upper bound on the other.
Crucially the latter only uses the three stationary disk centers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Spectral

variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]

def indices (i : Fin 4) : Fin 3 → Fin 4 := ![i, 0, 1]

theorem label_eq (A : Atlas F X) (x : Fin 4 → X) (i : Fin 4) :
    A.price x (label F i 2) = A.price (x ∘ indices i) 2 := by
  rw [A.place]
  have h : Tensor.place (indices i) (2 : Tensor F (Fin 3)) = label F i 2 := by
    rw [← (show Tensor.shared F (Finset.univ : Finset (Fin 3)) 2 = 2 from Tensor.shared_all F 2),
      Tensor.place_shared, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp [indices, label]
  simp only [Function.comp_apply, h]

private theorem lower (A : Atlas F X) (x : Fin 3 → X) {a h : ℝ} (hh : 0 < h) (ha : h ≤ a)
    (h₁ : dist (x 0) (x 1) = a) (h₂ : dist (x 0) (x 2) = a) (h₃ : dist (x 1) (x 2) = h) :
    a + h / 4 ≤ A.price x 2 := by
  let d := A.price x 2
  obtain ⟨D, hD⟩ := A.valid x
  let u := a - h / 2
  let v := h / 2
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  obtain ⟨hd, hp⟩ := Rectangle.prices_of_ordinary (x := u) (y := v) (z := v) hD
    (by rw [A.wire, h₁]; unfold u v; ring) (by rw [A.wire, h₂]; unfold u v; ring)
    (by rw [A.wire, h₃]; unfold v; ring) (by positivity)
  have hb := Rectangle.diagonal F _ _ _ hp
  change 0 < d at hd
  change Rectangle.dStar (u / d) (v / d) (v / d) ≤ 1 at hb
  have he : Rectangle.dStar (u / d) (v / d) (v / d) = (u + 2 * v - u * v / (2 * u + v)) / d := by
    unfold Rectangle.dStar
    field_simp
    ring
  rw [he, div_le_one hd] at hb
  have hc : u * v / (2 * u + v) ≤ v / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg v]
  have hh : a + h / 4 = u + 2 * v - v / 2 := by unfold u v; ring
  rw [hh]
  exact (sub_le_sub_left hc _).trans hb

namespace K0.Leaves

variable (M : Leaves F E X) (B : Branches E)

def tripodMarks (a b : ℚ) : Fin 3 → X :=
  fun i => M.pt (B.pos (indices 2 i)) (if i = 0 then a else b)

theorem three_rays (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l h : ℚ, l ∈ Set.Ioc 0 (1 / 2) → h ∈ Set.Ioc 0 (2 * l) →
      7 * (h : ℝ) < 2 * l * δ → B.X M.tree l ≤ 3 / 2 + ε →
      M.A.price (M.tripodMarks B (2 * l - h / 2) (h / 2)) 2 ≤ 2 * (l : ℝ) + (1 / 4 + 3 * ε) * h := by
  obtain ⟨δ, hδ, hpriv⟩ := weak_private F ε hε
  refine ⟨δ, hδ, fun l h hl hh hgap hx => ?_⟩
  obtain ⟨z, h₀, h₁, h₂, hu⟩ := B.collision_point M.tree hl hh
  let a := 2 * l - h / 2
  let b := h / 2
  have ha : 0 ≤ a := by unfold a; linarith [hl.1, hh.2]
  have hb : 0 ≤ b := by unfold b; linarith [hh.1]
  have ha' : a ≤ 1 := by unfold a; linarith [hl.2, hh.1]
  have hb' : b ≤ 1 := by unfold b; linarith [hl.2, hh.2]
  let x : Fin 4 → X := ![M.pt (B.pos 0) b, M.pt (B.pos 1) b, M.pt (B.pos 2) a, M.pt z a]
  have he : (fun i => M.pt (B.pts z i) (Branches.depth 2 l (2 * l - h) i)) = x := by
    funext i
    fin_cases i <;> simp [Branches.pts, Branches.depth, x, a, b] <;> congr 1 <;> ring
  change M.A.price _ 2 ≤ _ at hu
  rw [he] at hu
  have cross (t w : K0 E) (hw : val E (t - w) = 0) : dist (M.pt t b) (M.pt w a) = 2 * (l : ℝ) := by
    rw [M.metric t w hb' ha', gap_branch hb ha hw]
    simp [a, b]
  have h₀₂ : dist (x 0) (x 2) = 2 * (l : ℝ) := cross _ _ (B.separate 0 2 (by decide))
  have h₁₂ : dist (x 1) (x 2) = 2 * (l : ℝ) := cross _ _ (B.separate 1 2 (by decide))
  have h₀₃ : dist (x 0) (x 3) = 2 * (l : ℝ) := cross _ _ h₀
  have h₁₃ : dist (x 1) (x 3) = 2 * (l : ℝ) := cross _ _ h₁
  have h₀₁ : dist (x 0) (x 1) = (h : ℝ) := by
    change dist (M.pt _ b) (M.pt _ b) = _
    rw [M.metric _ _ hb' hb', gap_branch hb hb (B.separate 0 1 (by decide))]
    congr 1
    unfold b; ring
  have h₂₃ : dist (x 2) (x 3) = (h : ℝ) := by
    change dist (M.pt _ a) (M.pt _ a) = _
    have hc : 2 * l - h ≤ a := by unfold a; linarith [hh.1]
    rw [M.metric _ _ ha' ha', gap_branch hc hc h₂]
    congr 1
    unfold a; ring
  have hp : (0 : ℝ) < h := Rat.cast_pos.mpr hh.1
  have hle : (h : ℝ) ≤ 2 * l := by exact_mod_cast hh.2
  have lo (i : Fin 4) (h₀ : dist (x 0) (x i) = 2 * (l : ℝ))
      (h₁ : dist (x 1) (x i) = 2 * (l : ℝ)) :
      2 * (l : ℝ) + h / 4 ≤ M.A.price x (label F i 2) := by
    rw [label_eq]
    exact lower _ _ hp hle ((dist_comm _ _).trans h₀) ((dist_comm _ _).trans h₁) h₀₁
  have ha₂ := lo 2 h₀₂ h₁₂
  have ha₃ := lo 3 h₀₃ h₁₃
  obtain ⟨D, hD⟩ := M.A.valid x
  have hr := one_rate hpriv hD ((M.A.wire x _ _).trans h₀₂) ((M.A.wire x _ _).trans h₀₁)
    ((M.A.wire x _ _).trans h₂₃) (hp.le.trans hle) hp.le hgap (by linarith only [ha₂, ha₃, hp])
  rw [label_eq M.A x 2, show x ∘ indices 2 = M.tripodMarks B a b by
    funext i; fin_cases i <;> rfl] at hr
  change M.A.price (M.tripodMarks B a b) 2 ≤ _
  linarith only [hu, hr, ha₃, mul_le_mul_of_nonneg_left hx hp.le]

end K0.Leaves
end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-!
# A common limit for all three rays

Approximate real radii by rational ones before taking the limit.
Integer radii are represented exactly, so the collision bounds survive
at each of the integer lengths used to approach the reciprocal face.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0.Leaves

open Filter
open scoped Topology

variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]
variable (M : Leaves F E X) (B : Branches E)

def zoom (n : ℕ) : ℚ := n + 1

theorem zoom_pos (n : ℕ) : 0 < zoom n := by unfold zoom; positivity

theorem zoom_pos' (n : ℕ) : (0 : ℝ) < zoom n := Rat.cast_pos.mpr (zoom_pos n)

private def approx (r : ℝ) (n : ℕ) : ℚ := ⌊(zoom n : ℝ) * r⌋₊ / zoom n

private theorem approx_nat (i n : ℕ) : approx (i : ℝ) n = i := by
  unfold approx
  rw [show (zoom n : ℝ) * i = ((n + 1) * i : ℕ) by simp [zoom], Nat.floor_natCast]
  push_cast
  exact mul_div_cancel_left₀ _ (zoom_pos n).ne'

private theorem approx_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => (approx r n : ℝ)) atTop (𝓝 r) := by
  have hl : Tendsto (fun n => r - 1 / (zoom n : ℝ)) atTop (𝓝 r) := by
    simpa [zoom] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · have h := Nat.lt_floor_add_one ((zoom n : ℝ) * r)
    simp only [approx, Rat.cast_div, Rat.cast_natCast]
    rw [le_div_iff₀ (zoom_pos' n), sub_mul, div_mul_cancel₀ _ (zoom_pos' n).ne']
    linarith
  · simp only [approx, Rat.cast_div, Rat.cast_natCast]
    rw [div_le_iff₀ (zoom_pos' n), mul_comm r]
    exact Nat.floor_le (mul_nonneg (zoom_pos' n).le hr)

private theorem approx_fits (x : Rectangle.Twig) :
    ∀ᶠ n in atTop, approx x.radius n / zoom n ∈ Set.Icc 0 1 := by
  have h : Tendsto (fun n => (zoom n : ℝ)) atTop atTop := by
    simpa [zoom] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  filter_upwards [h.eventually_ge_atTop (x.radius + 1),
    (approx_limit x.radius_nonneg).eventually_le_const (lt_add_one _)] with n hn hh
  have hf := zoom_pos n
  exact ⟨by unfold approx; positivity, (div_le_one hf).mpr (Rat.cast_le.mp (hh.trans hn))⟩

def toRay (n : ℕ) (x : Rectangle.Twig) :=
  M.pt (B.pos (indices 2 x.arm)) (approx x.radius n / zoom n)

private theorem ray_limit (a b : Rectangle.Twig) :
    Tendsto (fun n => (zoom n : ℝ) * dist (M.toRay B n a) (M.toRay B n b)) atTop (𝓝 (dist a b)) := by
  have ha := approx_limit a.radius_nonneg
  have hb := approx_limit b.radius_nonneg
  rw [Rectangle.Twig.dist_eq]
  by_cases h : a.arm = b.arm
  · rw [ite_eq_left h]
    refine (ha.sub hb).abs.congr' ?_
    filter_upwards [approx_fits a, approx_fits b] with n hn hm
    unfold toRay
    rw [h, M.metric _ _ hn.2 hm.2]
    have eq (z : K0 E) (t s : ℚ) (ht : t ≤ 1) (hs : s ≤ 1) : diskGap z z t s = |t - s| := by
      rcases le_total t s with h|h
      · rw [gap_same _ h ht, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      · rw [gap_symm, gap_same _ h hs, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [eq _ _ _ hn.2 hm.2, ← sub_div, abs_div, abs_of_pos (zoom_pos n)]
    push_cast
    rw [mul_div_cancel₀ _ (zoom_pos' n).ne']
  · rw [ite_eq_right h]
    refine (ha.add hb).congr' ?_
    filter_upwards [approx_fits a, approx_fits b] with n hn hm
    have hi : Function.Injective (indices 2) := by decide
    unfold toRay
    rw [M.metric _ _ hn.2 hm.2, gap_branch hn.1 hm.1 (B.separate _ _ (hi.ne h)),
      mul_zero, sub_zero, ← add_div]
    push_cast
    rw [mul_div_cancel₀ _ (zoom_pos' n).ne']

theorem ray_integer (i n : ℕ) :
    M.toRay B n ∘ Rectangle.Twig.mark ![(i : ℝ), 1, 1] =
      M.tripodMarks B (i / zoom n) (1 / zoom n) := by
  have he : approx 1 n = 1 := by simpa using approx_nat 1 n
  funext j
  fin_cases j <;> simp [toRay, tripodMarks, Rectangle.Twig.mark, Rectangle.Twig.radius,
    approx_nat, he]

/-- The same atlas works for every integer length. -/
theorem ray_atlas : ∃ A : Atlas F Rectangle.Twig, Rectangle.Twig.Homogeneous A ∧
    ∀ (i : ℕ) (v : ℝ),
      (∀ᶠ n in atTop, (zoom n : ℝ) * M.A.price (M.tripodMarks B (i / zoom n) (1 / zoom n)) 2 ≤ v) →
      Rectangle.Twig.label A ![(i : ℝ), 1, 1] ≤ v := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨A, hA⟩ := Atlas.scaled_limit l (fun _ => X) (fun _ => M.A) (M.toRay B)
    (fun n => zoom n) (fun n => (zoom_pos' n).le) (fun a b => (M.ray_limit B a b).mono_left hl)
  obtain ⟨Q, hQ, hQA⟩ := Rectangle.Twig.tangent A
  refine ⟨Q, hQ, fun i v h => (hQA _ _).trans (le_of_tendsto (hA _ _) ?_)⟩
  filter_upwards [h.filter_mono hl] with n hn
  rw [← M.ray_integer B] at hn
  exact hn

end Unification.OmegaNetworks.Compression.Prices.Motion.K0.Leaves
end

/-!
# A moving family forces contact at infinity

For each large integer `i`, shrink collision placements with fixed
ratio of radii `i : 1 : 1`. The short-output estimate bounds the
three-terminal diagonal at all these ratios on one homogeneous
tripod. This gives a zero of the defect on the reciprocal face.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0.Leaves

open Filter
open scoped Topology
variable {F E X : Type} [Field F] [Field E] [PseudoMetricSpace X]
variable (M : Leaves F E X) (B : Branches E)

private theorem estimate (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (zoom n : ℝ) * M.A.price (M.tripodMarks B (i / zoom n) (1 / zoom n)) 2 ≤ i + 3 / 2 + 6 * ε := by
  obtain ⟨δ, hδ, ht⟩ := M.three_rays B ε hε
  obtain ⟨L, hL, hg⟩ := B.small_X M.tree hε
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (14 / δ)] with i hi hi'
  have hi'' : (14 : ℝ) < (i + 1) * δ := by
    rw [div_lt_iff₀ hδ] at hi'
    linarith only [hi', hδ]
  let scale := ((i : ℚ) + 1) / (2 * L)
  obtain ⟨k, hk⟩ := exists_nat_ge scale
  filter_upwards [eventually_ge_atTop k] with n hn
  let l := ((i : ℚ) + 1) / (2 * zoom n)
  let h := 2 / zoom n
  have hz := zoom_pos n
  have hz' := zoom_pos' n
  have he : l ≤ L := by
    have hkn : (k : ℚ) ≤ zoom n := by unfold zoom; exact_mod_cast (show k ≤ n + 1 by omega)
    have hs : (i : ℚ) + 1 ≤ zoom n * (2 * L) :=
      (div_le_iff₀ (mul_pos (by norm_num) hL.1)).mp (hk.trans hkn)
    unfold l
    rw [div_le_iff₀ (by positivity)]
    linarith only [hs]
  have hl : l ∈ Set.Ioc 0 (1 / 2) := ⟨by unfold l; positivity, he.trans hL.2⟩
  have hh : h ∈ Set.Ioc 0 (2 * l) := by
    have hq : (1 : ℚ) ≤ i := by exact_mod_cast hi
    refine ⟨by unfold h; positivity, ?_⟩
    unfold l h
    field_simp
    linarith
  have hm : B.X M.tree l ≤ 3 / 2 + ε :=
    (B.monotone_X M.tree ⟨hl.1, by linarith [hl.2]⟩ ⟨hL.1, by linarith [hL.2]⟩ he).trans hg
  have hgap : 7 * (h : ℝ) < 2 * l * δ := by
    unfold h l
    push_cast
    field_simp
    linarith only [hi'']
  have hc := ht l h hl hh hgap hm
  rw [show 2 * l - h / 2 = (i : ℚ) / zoom n by unfold h l; ring,
    show h / 2 = 1 / zoom n by unfold h; ring] at hc
  refine (mul_le_mul_of_nonneg_left hc hz'.le).trans_eq ?_
  unfold h l
  push_cast
  field_simp
  ring

private theorem zero_of_integer {D : Rectangle.Minimum.Vec → ℝ} (h : Rectangle.StarTripod F D)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, D ![(n : ℝ), 1, 1] ≤ n + 3 / 2 + ε) :
    Rectangle.Face.limit D 1 1 = 0 := by
  have ht := Rectangle.Face.tends h zero_lt_one zero_lt_one
  have hp : 0 ≤ Rectangle.Face.limit D 1 1 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.toTripod.regular.nonneg _ (Rectangle.Face.positive hr zero_lt_one zero_lt_one)
  apply le_antisymm _ hp
  have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 0] with n hn
      change 0 < (n : ℝ)⁻¹
      positivity
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto (ht.comp hr) ?_
  filter_upwards [hu ε hε] with n hn
  change Rectangle.defect D ![(n : ℝ)⁻¹, 1, 1] ≤ _
  have he : (![(n : ℝ)⁻¹, 1, 1] : Rectangle.Minimum.Vec)⁻¹ = ![(n : ℝ), 1, 1] := by
    ext i
    fin_cases i <;> simp
  rw [Rectangle.defect, he]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, inv_inv, zero_add]
  have h₀ : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have h₁ : ((n : ℝ)⁻¹ + 1 + 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  linarith only [hn, h₁]

theorem tripod [Infinite E] (M : Leaves F E X) :
    ∃ A : Atlas F Rectangle.Twig, Rectangle.Twig.Homogeneous A ∧
      Rectangle.Face.limit (Rectangle.Twig.label A) 1 1 = 0 := by
  let B := Classical.arbitrary (Branches E)
  obtain ⟨A, hA, h⟩ := M.ray_atlas B
  refine ⟨A, hA, zero_of_integer hA.star (fun ε hε => ?_)⟩
  filter_upwards [M.estimate B (ε / 6) (by positivity)] with n hn
  exact (h n _ hn).trans_eq (by ring)

end Unification.OmegaNetworks.Compression.Prices.Motion.K0.Leaves
end
