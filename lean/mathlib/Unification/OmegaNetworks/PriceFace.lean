-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMinimum
import Unification.OmegaNetworks.PriceDiscrete
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Monotone

namespace Unification.OmegaNetworks.Circuit.Rectangle

/-- The discrete bound follows by extension to the algebraic closure. -/
theorem discrete_bound (F : Type) [Field F] : DiscreteBound F := by
  intro A B C hA hB hC
  rw [← exponent_extension F (AlgebraicClosure F) (by positivity) (by positivity) (by positivity)]
  exact (closed_laws ⟨coeff_discrete character_bound, Profile.coeff_binary⟩ (AlgebraicClosure F)).discrete A B C hA hB hC

end Unification.OmegaNetworks.Circuit.Rectangle

section
/-!
# The diagonal inequality from integer rectangular bounds

The homogeneous quadratic inequalities extend from positive integer
weights to positive real weights by a common rescaling and a limit.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Filter

variable {F : Type} [Field F] {x y z a b c : ℝ}

private theorem real_weights (h : DiscreteBound F) (hp : Prices F x y z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 * ((x + y) * a * b + (x + z) * a * c + (y + z) * b * c) ≤ (a + b + c) ^ 2 := by
  have ha' := tendsto_nat_ceil_mul_div_atTop ha.le
  have hb' := tendsto_nat_ceil_mul_div_atTop hb.le
  have hc' := tendsto_nat_ceil_mul_div_atTop hc.le
  have h₁ := (ha'.const_mul (x + y)).mul hb'
  have h₂ := (ha'.const_mul (x + z)).mul hc'
  have h₃ := (hb'.const_mul (y + z)).mul hc'
  apply le_of_tendsto_of_tendsto (((h₁.add h₂).add h₃).const_mul 4) (((ha'.add hb').add hc').pow 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hd := h ⌈a * t⌉₊ ⌈b * t⌉₊ ⌈c * t⌉₊ (by positivity) (by positivity) (by positivity)
  have hl := ((support F).bound (by positivity) (by positivity) (by positivity) hp).trans hd
  unfold load at hl
  generalize ⌈a * t⌉₊ = A, ⌈b * t⌉₊ = B, ⌈c * t⌉₊ = C at hl ⊢
  field_simp
  linarith only [hl]

theorem diagonal_of_discrete (h : DiscreteBound F) : DiagonalBound (Prices F) := by
  intro x y z hp
  obtain ⟨hx, hy, hz⟩ := hp.nonneg
  by_cases hb : x = 0 ∨ y = 0 ∨ z = 0
  · obtain ⟨f, hf, hxy, hxz, hyz⟩ := hp
    rcases hb with rfl | rfl | rfl
    · simpa [dStar, hyz] using (dist_bounds hf 1 2).2
    · simpa [dStar, hxz] using (dist_bounds hf 0 2).2
    · simpa [dStar, hxy] using (dist_bounds hf 0 1).2
  push Not at hb
  have hx' := hx.lt_of_ne' hb.1
  have hy' := hy.lt_of_ne' hb.2.1
  have hz' := hz.lt_of_ne' hb.2.2
  have hd := real_weights h hp (by positivity : 0 < x * (y + z))
    (by positivity : 0 < y * (x + z)) (by positivity : 0 < z * (x + y))
  let p := x * y + y * z + z * x
  have hpos : 0 < p := by unfold p; positivity
  have he : (x + y) * (x + z) * (y + z) ≤ p := by
    apply le_of_mul_le_mul_right _ hpos
    unfold p
    linarith only [hd]
  unfold dStar
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  unfold p at he
  linarith only [he]

end Unification.OmegaNetworks.Circuit.Rectangle
end

namespace Unification.OmegaNetworks.Circuit.Rectangle
theorem diagonal (F : Type) [Field F] : DiagonalBound (Prices F) :=
  diagonal_of_discrete (discrete_bound F)
end Unification.OmegaNetworks.Circuit.Rectangle

/-!
# Positive spectral contact on a homogeneous tripod

Lengths on the three arms determine three wire distances. The common-label
rate is homogeneous and convex along each arm, with transport cost at
most one per unit distance. In reciprocal coordinates its excess over
the harmonic benchmark satisfies the regularity hypotheses of the
strong minimum principle.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Minimum Set

/-- The properties of common-label rates on a homogeneous spectral tripod
used for propagation. -/
structure Tripod (F : Type) [Field F] (D : Vec → ℝ) : Prop where
  pos : ∀ a, Positive a → 0 < D a
  prices : ∀ a, Positive a → Prices F (a 0 / D a) (a 1 / D a) (a 2 / D a)
  scale : ∀ a, Positive a → ∀ s : ℝ, 0 < s → D (s • a) = s * D a
  convex : ∀ a, Positive a → ∀ i, ConvexOn ℝ (Ioi 0) (fun t => D (Function.update a i t))
  transport : ∀ a, Positive a → ∀ i, MonotoneOn (fun t => D (Function.update a i t) + t) (Ioi 0)

def defect (D : Vec → ℝ) (v : Vec) : ℝ :=
  D v⁻¹ - ∑ i, (v i)⁻¹ + (∑ i, v i)⁻¹

variable {F : Type} [Field F] {D : Vec → ℝ} {v a : Vec}

private theorem inv_positive (hv : Positive v) : Positive v⁻¹ := fun i => inv_pos.mpr (hv i)

private theorem total_pos (hv : Positive v) : 0 < ∑ i, v i :=
  Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

theorem defect_inv (D : Vec → ℝ) (ha : Positive a) :
    defect D a⁻¹ = D a - dStar (a 0) (a 1) (a 2) := by
  have hx := ha 0
  have hy := ha 1
  have hz := ha 2
  simp only [defect, dStar, Fin.sum_univ_three, Pi.inv_apply, inv_inv]
  field_simp
  ring

private theorem Tripod.lower (h : Tripod F D) (ha : Positive a) :
    dStar (a 0) (a 1) (a 2) ≤ D a := by
  have hD := h.pos _ ha
  have hx := ha 0
  have hy := ha 1
  have hz := ha 2
  have he : dStar (a 0 / D a) (a 1 / D a) (a 2 / D a) =
      dStar (a 0) (a 1) (a 2) / D a := by
    unfold dStar
    field_simp
  have hd := diagonal F _ _ _ (h.prices _ ha)
  rwa [he, div_le_one hD] at hd

private theorem Tripod.defect_scale (h : Tripod F D) (hv : Positive v) {s : ℝ} (hs : 0 < s) :
    defect D (s • v) = defect D v / s := by
  have he : (s • v)⁻¹ = s⁻¹ • v⁻¹ := by ext; simp [mul_comm]
  rw [defect, he, h.scale _ (inv_positive hv) _ (inv_pos.mpr hs), defect]
  simp only [Pi.smul_apply, smul_eq_mul, mul_inv_rev, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem ray_defect (D : Vec → ℝ) (v : Vec) (i : Fin 3) :
    ray (defect D) v i = fun t =>
      D (Function.update v⁻¹ i (1 / (v i + t))) - 1 / (v i + t) + 1 / ((∑ j, v j) + t) -
        ∑ j ∈ Finset.univ.erase i, (v j)⁻¹ := by
  funext t
  have he : (move v i t)⁻¹ = Function.update v⁻¹ i (1 / (v i + t)) := by
    ext j
    by_cases h : j = i <;> simp [move, h]
  have hs (f : ℝ → ℝ) : ∑ j, f (move v i t j) = f (v i + t) + ∑ j ∈ Finset.univ.erase i, f (v j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [move, Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have ht : (∑ j, move v i t j) = (∑ j, v j) + t := by
    have := hs (fun x => x)
    rw [← Finset.add_sum_erase _ v (Finset.mem_univ i)]
    linarith
  rw [ray, defect, he, ht, hs (fun x => x⁻¹)]
  ring

theorem Tripod.regular (h : Tripod F D) : Regular (defect D) := by
  refine ⟨?_, fun v hv s hs => h.defect_scale hv hs, ?_, ?_⟩
  · intro v hv
    have hi := inv_positive hv
    have he := defect_inv D hi
    rw [inv_inv] at he
    rw [he]
    exact sub_nonneg.mpr (h.lower hi)
  · intro v hv i
    rw [ray_defect]
    have hf := (h.convex _ (inv_positive hv) i).continuousOn isOpen_Ioi
    have hinv {a : ℝ} (ha : 0 < a) : ContinuousOn (fun t : ℝ => 1 / (a + t)) (Ici 0) :=
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        (fun _ ht => (add_pos_of_pos_of_nonneg ha ht).ne')
    exact (((hf.comp (hinv (hv i)) (fun t ht => one_div_pos.mpr
      (add_pos_of_pos_of_nonneg (hv i) ht))).sub (hinv (hv i))).add
        (hinv (total_pos hv))).sub continuousOn_const
  · intro v hv
    let C := ∑ i, 2 / (v i) ^ 3
    have hn (i) : 0 ≤ 2 / (v i) ^ 3 := div_nonneg (by norm_num) (pow_nonneg (hv i).le _)
    refine ⟨C, Finset.sum_nonneg fun i _ => hn i, ?_⟩
    intro w hw i
    have hw' : Positive w := fun j => (hv j).trans_le (hw.1 j)
    have hC : 2 / (w i) ^ 3 ≤ C := calc
      _ ≤ 2 / (v i) ^ 3 := by have := hv i; gcongr; exact hw.1 i
      _ ≤ _ := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    rw [ray_defect]
    exact reciprocal_semiconvex (h.convex _ (inv_positive hw') i)
      (h.transport _ (inv_positive hw') i) (hw' i) (total_pos hw') hC

/-- At one contact there is no defect. The directional comparison then
forces the full positive polar boundary into the spectrum. -/
theorem Tripod.boundary (h : Tripod F D) (hc : Comparison (defect D))
    (ha : Positive a) (he : D a = dStar (a 0) (a 1) (a 2)) (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Prices F (x / dStar x y z) (y / dStar x y z) (z / dStar x y z) := by
  let b : Vec := ![x, y, z]
  have hb : Positive b := by intro i; fin_cases i <;> assumption
  have hh := vanishes h.regular hc (inv_positive ha) (by rw [defect_inv D ha, he, sub_self])
    (inv_positive hb)
  rw [defect_inv D hb, sub_eq_zero] at hh
  have hp := h.prices _ hb
  rw [hh] at hp
  exact hp

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-!
# Approaching a reciprocal face

The star bound and convexity along an unbounded arm make the
diagonal rate minus the length nonincreasing along that arm.
In reciprocal coordinates this gives a limit at the open face.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle
open Minimum Set Filter
open scoped Topology

/-- A tripod whose common-label rate satisfies the star spanning-tree bound. -/
structure StarTripod (F : Type) [Field F] (D : Vec → ℝ) : Prop extends Tripod F D where
  star : ∀ a, Positive a → D a ≤ ∑ i, a i

variable {F : Type} [Field F] {D : Vec → ℝ} {v : Vec}

private theorem growth_linear {f : ℝ → ℝ} (h : ConvexOn ℝ (Ioi 0) f)
    {L : ℝ} (hL : ∀ x, 0 < x → f x ≤ x + L) : AntitoneOn (fun x => f x - x) (Ioi 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab
  · rfl
  by_contra! hbad
  let c := (f b - f a) / (b - a)
  have hc : 1 < c := (lt_div_iff₀ (sub_pos.mpr hab)).2 (by linarith)
  obtain ⟨t, ht⟩ := exists_gt (max b ((c * b + L - f b) / (c - 1)))
  obtain ⟨ht₁, ht₂⟩ := max_lt_iff.mp ht
  have ht : 0 < t := hb.trans ht₁
  have ht' := h.slope_mono_adjacent ha ht hab ht₁
  change c ≤ (f t - f b) / (t - b) at ht'
  rw [le_div_iff₀ (sub_pos.mpr ht₁)] at ht'
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at ht₂
  linarith only [ht', ht₂, hL t ht]

theorem StarTripod.anti (h : StarTripod F D) (hv : Positive v) (i : Fin 3) :
    AntitoneOn (fun t => D (Function.update v i t) - t) (Ioi 0) := by
  apply growth_linear (h.convex _ hv i) (L := ∑ j ∈ Finset.univ \ {i}, v j)
  intro x hx
  have hp : Positive (Function.update v i x) := by
    intro j
    by_cases he : j = i
    · simpa [he] using hx
    · simpa [he] using hv j
  have ht := h.star _ hp
  rwa [Finset.sum_update_of_mem (Finset.mem_univ i)] at ht

theorem StarTripod.cap (h : StarTripod F D) (hv : Positive v) :
    defect D v ≤ (∑ i, v i)⁻¹ := by
  have he := h.star v⁻¹ (fun i => inv_pos.mpr (hv i))
  unfold defect
  simp only [Pi.inv_apply] at he
  linarith

namespace Face

theorem positive {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : Positive ![x, y, z] := by
  intro i; fin_cases i <;> assumption

private theorem update_inv (x y z : ℝ) :
    (![x, y, z] : Vec)⁻¹ = Function.update ![1, y⁻¹, z⁻¹] 0 x⁻¹ := by
  ext i; fin_cases i <;> simp

variable (h : StarTripod F D) {x y z : ℝ}
include h

theorem monotone (hy : 0 < y) (hz : 0 < z) :
    MonotoneOn (fun x => defect D ![x, y, z] - (x + y + z)⁻¹) (Ioi 0) := by
  intro a ha b hb hab
  have he := h.anti (positive zero_lt_one (inv_pos.mpr hy) (inv_pos.mpr hz)) 0
    (show 0 < b⁻¹ from inv_pos.mpr hb) (show 0 < a⁻¹ from inv_pos.mpr ha) (inv_anti₀ ha hab)
  change D (Function.update ![1, y⁻¹, z⁻¹] 0 a⁻¹) - a⁻¹ ≤
    D (Function.update ![1, y⁻¹, z⁻¹] 0 b⁻¹) - b⁻¹ at he
  simp only [defect, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, update_inv]
  linarith

def limit (D : Vec → ℝ) (y z : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun x => defect D ![x, y, z]

theorem tends (hy : 0 < y) (hz : 0 < z) :
    Tendsto (fun x => defect D ![x, y, z]) (𝓝[>] 0) (𝓝 (limit D y z)) := by
  let f x := defect D ![x, y, z] - (x + y + z)⁻¹
  have hb : BddBelow (f '' Ioi 0) := by
    refine ⟨-(y + z)⁻¹, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hd := h.toTripod.regular.nonneg _ (positive hx hy hz)
    have hi : (x + y + z)⁻¹ ≤ (y + z)⁻¹ := inv_anti₀ (by positivity) (by linarith [show 0 < x from hx])
    unfold f; linarith
  have ht := (monotone h hy hz).tendsto_nhdsGT hb
  have hi : ContinuousAt (fun x : ℝ => (x + y + z)⁻¹) 0 := by fun_prop (disch := positivity)
  apply tendsto_nhds_limUnder
  refine ⟨sInf (f '' Ioi 0) + (0 + y + z)⁻¹, ?_⟩
  simpa only [sub_add_cancel] using ht.add hi.continuousWithinAt

end Face
end Unification.OmegaNetworks.Circuit.Rectangle
end

section
/-! # Uniform estimates tangential to a reciprocal face -/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Minimum Set

variable {F : Type} [Field F] {D : Vec → ℝ} {v : Vec}

private theorem inv_step {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : s ≤ t) :
    0 ≤ 1 / (a + s) - 1 / (a + t) ∧ 1 / (a + s) - 1 / (a + t) ≤ (t - s) / a ^ 2 := by
  have h₁ : 0 < a + s := by linarith
  have h₂ : 0 < a + t := by linarith
  rw [show 1 / (a + s) - 1 / (a + t) = (t - s) / ((a + s) * (a + t)) by field_simp; ring]
  have h : a ^ 2 ≤ (a + s) * (a + t) := by rw [pow_two]; gcongr <;> linarith
  exact ⟨div_nonneg (sub_nonneg.mpr ht) (by positivity),
    div_le_div_of_nonneg_left (sub_nonneg.mpr ht) (by positivity) h⟩

theorem StarTripod.step (h : StarTripod F D) (hv : Positive v) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ray (defect D) v i s - ray (defect D) v i t ≤ (t - s) / (∑ j, v j) ^ 2 ∧
    ray (defect D) v i t - ray (defect D) v i s ≤ 2 * ((t - s) / (v i) ^ 2) := by
  have h₁ : 0 < v i := hv i
  have h₂ : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hv j) Finset.univ_nonempty
  have hi : Positive v⁻¹ := fun j => inv_pos.mpr (hv j)
  have ht' := hs.trans ht
  have hs₀ : 1 / (v i + s) ∈ Ioi (0 : ℝ) := by apply mem_Ioi.mpr; positivity
  have ht₀ : 1 / (v i + t) ∈ Ioi (0 : ℝ) := by apply mem_Ioi.mpr; positivity
  obtain ⟨hi₁, hi₂⟩ := inv_step h₁ hs ht
  obtain ⟨hv₁, hv₂⟩ := inv_step h₂ hs ht
  have hinc := h.transport _ hi i ht₀ hs₀ (sub_nonneg.mp hi₁)
  have hdec := h.anti hi i ht₀ hs₀ (sub_nonneg.mp hi₁)
  rw [ray_defect]
  dsimp only at hinc hdec ⊢
  constructor <;> linarith

theorem StarTripod.ray_bound (h : StarTripod F D) (hv : Positive v) (i : Fin 3)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |ray (defect D) v i t - ray (defect D) v i s| ≤ (2 / (v i) ^ 2) * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this ht hs (le_of_not_ge hst)
  have hi : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ i)
  obtain ⟨h₁, h₂⟩ := h.step hv i hs hst
  have hp := hv i
  have he : (t - s) / (∑ j, v j) ^ 2 ≤ (t - s) / (v i) ^ 2 := by gcongr
  have he' : 0 ≤ (t - s) / (v i) ^ 2 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_le_iff]
  simp only [div_eq_mul_inv] at he he' h₁ h₂ ⊢
  constructor <;> linarith

theorem StarTripod.tail (h : StarTripod F D) (hv : Positive v) (i : Fin 3)
    {t : ℝ} (ht : 0 < t) : ray (defect D) v i t ≤ 1 / t := by
  have hp := hv.move i ht.le
  refine (h.cap hp).trans ?_
  rw [one_div]
  apply inv_anti₀ ht
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i))
  simp [move, (hv i).le]

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-!
# The positive face as a three-coordinate defect

Splitting one tangential coordinate into two equal-role coordinates
allows the interior strong minimum principle to be used unchanged.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Face
open Minimum Set Filter
open scoped Topology

def atDepth (t : ℝ) (v : Vec) : Vec := ![t, v 0, v 1 + v 2]

def lifted (D : Vec → ℝ) (v : Vec) : ℝ := limit D (v 0) (v 1 + v 2)

def tangent (i : Fin 3) : Fin 3 := if i = 0 then 1 else 2

variable {v w : Vec} {t : ℝ}

theorem depth_positive (hv : Positive v) (ht : 0 < t) : Positive (atDepth t v) :=
  positive ht (hv 0) (add_pos (hv 1) (hv 2))

theorem tangent_le (hv : Positive v) (t : ℝ) (i : Fin 3) : v i ≤ atDepth t v (tangent i) := by
  fin_cases i <;> simp [tangent, atDepth, (hv 1).le, (hv 2).le]

theorem along (r : ℝ) (v : Vec) (i : Fin 3) (t : ℝ) :
    move (atDepth r v) (tangent i) t = atDepth r (move v i t) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [atDepth, move, tangent, add_comm, add_left_comm, add_assoc]

variable {F : Type} [Field F] {D : Vec → ℝ} (h : StarTripod F D)
include h

theorem lifted_limit (hv : Positive v) :
    Tendsto (fun r => defect D (atDepth r v)) (𝓝[>] 0) (𝓝 (lifted D v)) :=
  tends h (hv 0) (add_pos (hv 1) (hv 2))

theorem ray_limit (hv : Positive v) (i : Fin 3) (ht : 0 ≤ t) :
    Tendsto (fun r => ray (defect D) (atDepth r v) (tangent i) t) (𝓝[>] 0)
      (𝓝 (ray (lifted D) v i t)) := by
  simpa only [ray, along] using lifted_limit h (hv.move i ht)

private theorem lifted_scale (hv : Positive v) {s : ℝ} (hs : 0 < s) :
    lifted D (s • v) = lifted D v / s := by
  have hv' : Positive (s • v) := fun i => mul_pos hs (hv i)
  have he (r : ℝ) : atDepth (s * r) (s • v) = s • atDepth r v := by
    ext i; fin_cases i <;> simp [atDepth, mul_add]
  have ht : Tendsto (fun r : ℝ => s * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)).const_mul s
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hs hr
  refine tendsto_nhds_unique ((lifted_limit h hv').comp ht) ?_
  refine ((lifted_limit h hv).div_const s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, he, h.toTripod.regular.homogeneous _ (depth_positive hv hr) _ hs]

theorem ray_bound (hv : Positive v) (i : Fin 3) {r s t : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |ray (defect D) (atDepth r v) (tangent i) t - ray (defect D) (atDepth r v) (tangent i) s| ≤
      2 / (v i) ^ 2 * |t - s| := by
  apply (h.ray_bound (depth_positive hv hr) (tangent i) hs ht).trans
  have hp := hv i
  gcongr
  exact tangent_le hv r i

private theorem ray_continuous (hv : Positive v) (i : Fin 3) :
    ContinuousOn (ray (lifted D) v i) (Ici 0) := by
  let C : NNReal := ⟨2 / (v i) ^ 2, by positivity⟩
  apply LipschitzOnWith.continuousOn (K := C)
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  simp only [Real.dist_eq]
  apply le_of_tendsto ((ray_limit h hv i ht).sub (ray_limit h hv i hs)).abs
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ray_bound h hv i hr hs ht

private theorem ray_convex (hv : Positive v) (i : Fin 3) {C : ℝ} (hC : 2 / (v i) ^ 3 ≤ C) :
    Semiconvex (ray (lifted D) v i) C := by
  have hc (r : ℝ) (hr : 0 < r) : Semiconvex (ray (defect D) (atDepth r v) (tangent i)) C := by
    have hp := depth_positive hv hr
    have hi : Positive (atDepth r v)⁻¹ := fun j => inv_pos.mpr (hp j)
    have hsum : 0 < ∑ j, atDepth r v j := Finset.sum_pos (fun j _ => hp j) Finset.univ_nonempty
    rw [ray_defect]
    apply reciprocal_semiconvex (h.convex _ hi (tangent i))
      (h.transport _ hi (tangent i)) (hp _) hsum
    apply le_trans _ hC
    have he := hv i
    gcongr
    exact tangent_le hv r i
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hf (t) (ht : 0 ≤ t) := (ray_limit h hv i ht).add_const (C * t ^ 2)
  apply le_of_tendsto_of_tendsto (hf _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))
    (((hf x hx).const_mul a).add ((hf y hy).const_mul b))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hc r hr).2 hx hy ha hb hab

theorem regular : Regular (lifted D) := by
  refine ⟨?_, fun _ hv _ hs => lifted_scale h hv hs, fun _ hv => ray_continuous h hv, ?_⟩
  · intro v hv
    apply ge_of_tendsto (lifted_limit h hv)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.toTripod.regular.nonneg _ (depth_positive hv hr)
  · intro v hv
    let C := ∑ i, 2 / (v i) ^ 3
    have hp i : 0 ≤ 2 / (v i) ^ 3 := div_nonneg (by norm_num) (pow_nonneg (hv i).le _)
    refine ⟨C, Finset.sum_nonneg (fun i _ => hp i), ?_⟩
    intro w hw i
    apply ray_convex h (fun j => (hv j).trans_le (hw.1 j)) i
    apply le_trans _ (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i))
    have h' := hv i
    gcongr
    exact hw.1 i

end Unification.OmegaNetworks.Circuit.Rectangle.Face
end

section
/-! # Passing the directional integral comparison to a face -/

namespace Unification.OmegaNetworks.Circuit.Rectangle.Face
open Minimum Set Filter
open scoped Topology

/-- The constant stays bounded as the first reciprocal length tends to
zero while the other two range over a compact positive box. -/
def Uniform (D : Vec → ℝ) : Prop :=
  ∀ v, Positive v → ∃ E : ℝ, 0 ≤ E ∧ ∀ w, Positive w → w ≤ (2 : ℝ) • v →
    v 1 ≤ w 1 → v 2 ≤ w 2 → ∀ i j, ∀ ζ : ℝ, 0 < ζ →
    ∀ᶠ T : ℝ in atTop, J D w i T - J D w j T ≤ E * D w + ζ

variable {F : Type} [Field F] {D : Vec → ℝ}

theorem Uniform.interior (h : Uniform D) : Comparison D := by
  intro v hv
  obtain ⟨E, hE, hc⟩ := h v hv
  exact ⟨E, hE, fun w hw => hc w (fun i => (hv i).trans_le (hw.1 i)) hw.2 (hw.1 1) (hw.1 2)⟩

theorem comparison (h : StarTripod F D) (hc : Uniform (defect D)) :
    Comparison (lifted D) := by
  intro v hv
  obtain ⟨E, hE, he⟩ := hc (atDepth 1 v) (depth_positive hv zero_lt_one)
  refine ⟨E, hE, ?_⟩
  intro w hw i j ζ hζ
  have hw' : Positive w := fun i => (hv i).trans_le (hw.1 i)
  let f (i : Fin 3) (r : ℝ) := ray (defect D) (atDepth r w) (tangent i)
  have hp r (hr : r ∈ Ioc (0 : ℝ) 1) := depth_positive hw' hr.1
  let C := 2 / (w i) ^ 2 + 2 / (w j) ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hnear (r) (hr : r ∈ Ioc (0 : ℝ) 1) (t : ℝ) (ht : 0 < t) :
      -(C * t) ≤ f i r t - f j r t := by
    have h₁ := ray_bound h hw' i hr.1 le_rfl ht.le
    have h₂ := ray_bound h hw' j hr.1 le_rfl ht.le
    simp only [sub_zero, abs_of_pos ht, ray_zero, abs_le] at h₁ h₂
    unfold C f
    linarith only [h₁.1, h₂.2]
  have hr := h.toTripod.regular
  have hcon i r (hp : Positive (atDepth r w)) := hr.continuous _ hp (tangent i)
  have hnon i r (hp : Positive (atDepth r w)) t (ht : 0 ≤ t) : 0 ≤ f i r t :=
    hr.nonneg _ (hp.move _ ht)
  apply compare_limit (f := f i) (g := f j) hC
    (fun r h' => ⟨hcon _ _ (hp r h'), hcon _ _ (hp r h')⟩)
    (fun r h' t ht => ⟨hnon _ _ (hp r h') t ht, hnon _ _ (hp r h') t ht⟩)
    (fun r h' t ht => ⟨h.tail (hp r h') _ ht, h.tail (hp r h') _ ht⟩) hnear
    (fun t ht => ⟨ray_limit h hw' i ht.le, ray_limit h hw' j ht.le⟩)
    ((lifted_limit h hw').const_mul E) ?_ hζ
  intro r h'
  have hu : atDepth r w ≤ (2 : ℝ) • atDepth 1 v := by
    have he (k : Fin 3) : w k ≤ 2 * v k := hw.2 k
    intro k
    fin_cases k <;> simp [atDepth] <;> linarith [h'.2, he 0, he 1, he 2]
  exact he _ (hp r h') hu (hw.1 0) (add_le_add (hw.1 1) (hw.1 2)) (tangent i) (tangent j)

end Unification.OmegaNetworks.Circuit.Rectangle.Face
end

section
/-!
# Spectral contact at infinity

The localized rate estimate gives a zero at one point of a reciprocal
face. The strong minimum principle first propagates it tangentially;
normal comparison then gives a finite contact on the tripod.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle
open Minimum Face Set Filter
open scoped Topology

variable {F : Type} [Field F] {D : Vec → ℝ}

private theorem StarTripod.face_zero (h : StarTripod F D)
    (hc : Uniform (defect D)) (hz : limit D 1 1 = 0) :
    ∃ v, Positive v ∧ defect D v = 0 := by
  have hl (y : ℝ) (hy : 0 < y) : Tendsto (fun r => defect D ![r, y, 1]) (𝓝[>] 0) (𝓝 0) := by
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have he := vanishes (regular h) (comparison h hc) (positive zero_lt_one hhalf hhalf)
      (by norm_num [lifted, Matrix.cons_val_two, hz]) (positive hy hhalf hhalf)
    norm_num [lifted, Matrix.cons_val_two] at he
    have hh := tends h hy zero_lt_one
    rwa [he] at hh
  have h₀ (r t : ℝ) : ray (defect D) ![r, 1, 1] 0 t = defect D ![r + t, 1, 1] := by
    unfold ray
    congr 1
    ext i; fin_cases i <;> simp [move]
  have h₁ (r t : ℝ) : ray (defect D) ![r, 1, 1] 1 t = defect D ![r, 1 + t, 1] := by
    unfold ray
    congr 1
    ext i; fin_cases i <;> simp [move]
  obtain ⟨E, _, he⟩ := hc _ (positive zero_lt_one zero_lt_one zero_lt_one)
  apply Minimum.face_zero h.toTripod.regular (E := E) (by norm_num : (0 : ℝ) ≤ 2) hl
  · intro r hr t ht
    have hh := (h.step (positive hr.1 zero_lt_one zero_lt_one) 0 le_rfl ht).1
    rw [ray_zero, h₀, Fin.sum_univ_three] at hh
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero] at hh
    have hd : t / (r + 1 + 1) ^ 2 ≤ t := div_le_self ht (by nlinarith [hr.1])
    linarith
  · intro r hr t ht
    have hh := (h.step (positive hr.1 zero_lt_one zero_lt_one) 1 le_rfl ht).2
    rw [ray_zero, h₁] at hh
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, one_pow, div_one] at hh
    linarith
  · intro r hr t ht
    rw [← h₁]
    exact h.tail (positive hr.1 zero_lt_one zero_lt_one) 1 ht
  · intro r hr
    refine he _ (positive hr.1 zero_lt_one zero_lt_one) ?_ le_rfl le_rfl 0 1
    intro i
    fin_cases i <;> simp; linarith [hr.2]

/-- A zero at infinity on a homogeneous tripod realizes the entire
positive polar boundary in the space of spectral prices. -/
theorem StarTripod.boundary_of_limit (h : StarTripod F D) (hc : Uniform (defect D))
    (hz : limit D 1 1 = 0) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz' : 0 < z) :
    Prices F (x / dStar x y z) (y / dStar x y z) (z / dStar x y z) := by
  obtain ⟨v, hv, hz⟩ := h.face_zero hc hz
  have ha : Positive v⁻¹ := fun i => inv_pos.mpr (hv i)
  have he := defect_inv D ha
  rw [inv_inv, hz, eq_comm, sub_eq_zero] at he
  exact h.toTripod.boundary hc.interior ha he x y z hx hy hz'

theorem StarTripod.square_lower (h : StarTripod F D) (hc : Uniform (defect D))
    (hz : limit D 1 1 = 0) : 9 / 4 ≤ Circuit.omega F := by
  have hp := h.boundary_of_limit hc hz 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have hl := (support F).bound zero_le_one zero_le_one zero_le_one hp
  norm_num [load, dStar, square] at hl
  exact hl

end Unification.OmegaNetworks.Circuit.Rectangle
end
