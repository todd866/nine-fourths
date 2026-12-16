-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceHull
import Mathlib.Topology.Instances.Real.Lemmas

section
/-!
# A supporting slope for the displacement profile

Minimize the distance to the fixed set plus a small linear tilt. This
gives a supporting line of strictly negative slope at the chosen
radius without differentiating the distance to the moving fixed set.
-/

namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Filter Set
open scoped Topology

/-- Convexity at rational triples is enough for decreasing profiles. -/
def RationalSecants (R : ℝ → ℝ) : Prop :=
  ∀ a b c : ℚ, 0 < a → a < b → b < c →
    ((c : ℝ) - a) * R b ≤ ((c : ℝ) - b) * R a + ((b : ℝ) - a) * R c

theorem RationalSecants.real {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (c - a) * R b ≤ (c - b) * R a + (b - a) * R c := by
  obtain ⟨x, _, hx, lx⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  obtain ⟨y, _, hy, ly⟩ := Real.exists_seq_rat_strictMono_tendsto b
  obtain ⟨z, _, hz, lz⟩ := Real.exists_seq_rat_strictAnti_tendsto c
  apply le_of_tendsto_of_tendsto ((lz.sub lx).mul_const (R b))
    (((lz.sub ly).mul_const (R a)).add ((ly.sub lx).mul_const (R c)))
  filter_upwards [lx.eventually_lt ly hab] with n hxy
  have hyz := (hy n).trans (hbc.trans (hz n))
  have hx0 := ha.trans (hx n)
  have hy0 := hx0.trans hxy
  have hc0 := (ha.trans hab).trans hbc
  have huv := h (x n) (y n) (z n) (by exact_mod_cast hx0)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  have h₁ := hm hy0 (ha.trans hab) (hy n).le
  have h₂ := hm ha hx0 (hx n).le
  have h₃ := hm hc0 (hc0.trans (hz n)) (hz n).le
  exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hxy.trans hyz).le)).trans
    (huv.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hyz.le))
      (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hxy.le))))

/-- Uniform two-sided little-o estimate at the onset of displacement. -/
def Kink (R : ℝ → ℝ) (r k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
    |R (r + h) - k * max (-h) 0| ≤ ε * |h|

private theorem kink_of_support {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a r c : ℝ} (ha : 0 < a) (har : a < r) (hc : 0 < c)
    (hs : ∀ x ∈ Ico a r, c * (r - x) ≤ R x) (hz : ∀ x, r ≤ x → R x = 0) :
    ∃ k, 0 < k ∧ Kink R r k := by
  let q (x : ℝ) := R x / (r - x)
  let S := q '' Ico a r
  have hn : S.Nonempty := ⟨_, a, ⟨le_rfl, har⟩, rfl⟩
  have hb : c ∈ lowerBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr (hs x hx)
  let k := sInf S
  refine ⟨k, hc.trans_le (le_csInf hn hb), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := exists_lt_of_csInf_lt hn (show k < k + ε by linarith)
  refine ⟨r - x, sub_pos.mpr hx.2, fun v hv => ?_⟩
  rcases lt_or_ge v 0 with hv' | hv'
  · have hl : x < r + v := by linarith [(abs_lt.mp hv).1]
    have hu : r + v < r := by linarith
    have hlow := csInf_le (show BddBelow S from ⟨c, hb⟩)
      (show q (r + v) ∈ S from ⟨r + v, ⟨hx.1.trans hl.le, hu⟩, rfl⟩)
    have hhi : q (r + v) ≤ q x := by
      apply (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hx.2)).mpr
      have hd := h.real hm (ha.trans_le hx.1) hl hu
      rw [hz r le_rfl] at hd
      linarith only [hd]
    have lo := (le_div_iff₀ (sub_pos.mpr hu)).mp hlow
    have hi := (div_le_iff₀ (sub_pos.mpr hu)).mp (hhi.trans he.le)
    rw [abs_of_neg hv', max_eq_left (neg_nonneg.mpr hv'.le), abs_of_nonneg (by linarith)]
    linarith
  · rw [hz _ (by linarith), max_eq_right (neg_nonpos.mpr hv'), mul_zero, sub_zero, abs_zero]
    positivity

/-- Each radius t selects a profile R t vanishing from that radius on.
Its earlier values bound the change in the projection distance f. -/
theorem first_displacement {R : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hf : f b < f a)
    (hs : ∀ t ∈ Icc a b, RationalSecants (R t))
    (hm : ∀ t ∈ Icc a b, AntitoneOn (R t) (Ioi 0))
    (hz : ∀ t ∈ Icc a b, ∀ x, t ≤ x → R t x = 0)
    (hM : ∀ t ∈ Icc a b, R t (a / 2) ≤ M)
    (hp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      f t ≤ f s ∧ f s - f t ≤ R t s) :
    ∃ r ∈ Ioc a b, ∃ k : ℝ, 0 < k ∧ Kink (R r) r k := by
  let L := (|M| + 1) / (a / 2)
  have hL : 0 < L := by unfold L; positivity
  have bound {s t : ℝ} (hs' : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      f s - f t ≤ L * (t - s) := by
    rcases hst.eq_or_lt with rfl | hst
    · simp
    have H := (hs t ht).real (hm t ht) (half_pos ha) (by linarith [hs'.1]) hst
    rw [hz t ht t le_rfl, mul_zero, add_zero] at H
    obtain ⟨h₁, h₂⟩ := hp s hs' t ht hst.le
    have h₃ := mul_le_mul (show a / 2 ≤ t - a / 2 by linarith [ht.1]) h₂
      (sub_nonneg.mpr h₁) (show 0 ≤ t - a / 2 by linarith [ht.1])
    have h₄ := mul_le_mul_of_nonneg_left ((hM t ht).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (sub_nonneg.mpr hst.le)
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ha)]
    linarith only [H, h₃, h₄]
  have cont : ContinuousOn f (Icc a b) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε / L, div_pos hε hL, fun s hs' hst => ?_⟩
    rw [Real.dist_eq, lt_div_iff₀ hL] at hst
    rw [Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hst
      rw [abs_of_nonneg (sub_nonneg.mpr (hp s hs' t ht h).1)]
      linarith only [bound hs' ht h, hst]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
      rw [abs_of_nonpos (sub_nonpos.mpr (hp t ht s hs' h).1)]
      linarith only [bound ht hs' h, hst]
  let c := (f a - f b) / (2 * (b - a))
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have he : c * (2 * (b - a)) = f a - f b := div_mul_cancel₀ _ (by linarith)
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (show ContinuousOn (fun t => f t + c * t) _ from cont.add (continuousOn_const.mul continuousOn_id))
  have har : a < r := by
    rcases hr.1.eq_or_lt with rfl | h
    · have h : f a + c * a ≤ f b + c * b := hr' ⟨hab.le, le_rfl⟩
      linarith
    · exact h
  refine ⟨r, ⟨har, hr.2⟩, kink_of_support (hs r hr) (hm r hr) ha har hc ?_ (hz r hr)⟩
  intro x hx
  have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le.trans hr.2⟩
  have hl : f r + c * r ≤ f x + c * x := hr' hx'
  linarith only [hl, (hp x hx' r hr hx.2.le).2]

end Unification.OmegaNetworks.Compression.Prices.Motion
end

/-! # The rational disk tree and its leaf metric -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0
variable {E : Type*} [Field E]

@[simp] theorem t_neg (r : ℚ) : (t (-r) : K0 E) = (t r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← t_add, neg_add_cancel, t_zero]

abbrev Depth := {l : ℚ // l ≤ 1}

abbrev diskPoint (E : Type*) [Field E] := K0 E × Depth

def leaf (z : K0 E) : diskPoint E := (z, ⟨1, le_rfl⟩)

def diskGap (x y : K0 E) (a b : ℚ) : ℚ :=
  a + b - 2 * min (min a b) ((val E (x - y)).untopD 1)

def diskDist (x y : diskPoint E) : ℚ := diskGap x.1 y.1 x.2.val y.2.val

@[simp] theorem diskDist_self (x : diskPoint E) : diskDist x x = 0 := by
  simp [diskDist, diskGap, min_eq_left x.2.property, two_mul]

theorem leaf_dist {x y : K0 E} {r : ℚ} (h : val E (x - y) = ↑r) :
    diskDist (leaf x) (leaf y) = 2 * max (1 - r) 0 := by
  simp only [diskDist, diskGap, leaf, min_self, h, WithTop.untopD_coe]
  rcases le_total 1 r with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-! # Changes of coefficients and dilation of valuations -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0
variable {E L : Type*} [Field E] [Field L]

private def restrictSeries (f : HahnSeries ℚ E →+* HahnSeries ℚ L)
    (h : ∀ r a, f (HahnSeries.single r a) ∈ seriesField L) : K0 E →+* K0 L :=
  (f.comp (seriesField E).subtype).codRestrict (seriesField L) fun x => by
    have H : seriesField E ≤ (seriesField L).comap f :=
      Subfield.closure_le.mpr (by rintro _ ⟨r, a, rfl⟩; exact h r a)
    exact H x.property

private def expand (d : ℚ) (hd : 0 < d) : HahnSeries ℚ E →+* HahnSeries ℚ E :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft d) (fun _ _ => mul_left_cancel₀ hd.ne')
    (fun _ _ => mul_le_mul_iff_right₀ hd)

private theorem expand_single (d : ℚ) (hd : 0 < d) (r : ℚ) (a : E) :
    expand d hd (HahnSeries.single r a) = HahnSeries.single (d * r) a :=
  HahnSeries.embDomain_single

def dilate (d : ℚ) (hd : 0 < d) : K0 E →+* K0 E :=
  restrictSeries (expand d hd) fun r a => by
    rw [expand_single]
    exact Subfield.subset_closure ⟨d * r, a, rfl⟩

@[simp] theorem dilate_C (d : ℚ) (hd : 0 < d) (a : E) : dilate d hd (C a) = C a := by
  apply Subtype.ext
  change expand d hd (HahnSeries.single 0 a) = HahnSeries.single 0 a
  rw [expand_single, mul_zero]

@[simp] theorem dilate_t (d : ℚ) (hd : 0 < d) (r : ℚ) :
    dilate d hd (t r : K0 E) = t (d * r) :=
  Subtype.ext (expand_single d hd r 1)

theorem val_dilate (d : ℚ) (hd : 0 < d) (x : K0 E) :
    val E (dilate d hd x) = WithTop.map (fun r => d * r) (val E x) := by
  rw [val_def, val_def]
  exact HahnSeries.orderTop_embDomain

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-!
# Label rates on a tree of disks

A star compares an arbitrary center value with some values at the
ends. No particular choice of a transcendental parameter is needed.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

open Spectral

variable {E : Type*} [Field E]

abbrev Four (α : Type*) := Fin 4 → α

def diskAffine (a b : Four (K0 E)) (u : K0 E) : Four (K0 E) := fun i => a i + b i * u

structure MotionTree (F : Type) [Field F] (E : Type*) [Field E] where
  rate : Four (K0 E) → Four ℚ → ℝ
  realized (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) :
    ∃ D : ℝ, ∃ P ∈ Tensor.ordinary F (Fin 4) D, P 2 = rate x l ∧
      ∀ i j, P (Tensor.wire F i j 2) = (diskGap (x i) (x j) (l i) (l j) : ℝ)
  chord (x y z : Four (K0 E)) (l m k : Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hm : ∀ i, m i ≤ 1) (hk : ∀ i, k i ≤ 1)
    (θ : ℚ) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (left : ∀ i, diskGap (x i) (z i) (l i) (k i) = θ * diskGap (x i) (y i) (l i) (m i))
    (right : ∀ i, diskGap (z i) (y i) (k i) (m i) = (1 - θ) * diskGap (x i) (y i) (l i) (m i)) :
    rate z k ≤ (1 - (θ : ℝ)) * rate x l + θ * rate y m
  star {n : ℕ} (a b : Four (K0 E)) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (harmonic : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : Option (Fin n) → K0 E, (∀ j, 0 ≤ val E (u j)) ∧
      0 ≤ ∑ j, (rate (diskAffine a b (armEnd c r (u j) j)) (k j) -
        rate (diskAffine a b v) l) / (r j : ℝ)

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-! Bounds on the diagonal cost from paths of three wires. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

open Spectral Finset

variable {F : Type} [Field F] {E : Type*} [Field E]

private theorem path_cost {D : ℝ} {P : Tensor F (Fin 4) → ℝ}
    (h : P ∈ Tensor.ordinary F (Fin 4) D) (a b c d : Fin 4)
    (ha : ({a, b, c, d} : Finset (Fin 4)) = univ) :
    P 2 ≤ P (Tensor.wire F a b 2) + P (Tensor.wire F b c 2) + P (Tensor.wire F c d 2) := by
  let W (a b : Fin 4) := Tensor.wire F a b 2
  have h₁ := Tensor.shared_join F (U := {a, b}) (V := {b, c, d}) (c := b) (by simp) (by simp) 2
  have h₂ := Tensor.shared_join F (U := {b, c}) (V := {c, d}) (c := c) (by simp) (by simp) 2
  rw [show ({a, b} : Finset (Fin 4)) ∪ {b, c, d} = univ by rw [← ha]; ext; simp; tauto, Tensor.shared_all] at h₁
  rw [show ({b, c} : Finset (Fin 4)) ∪ {c, d} = {b, c, d} by simp] at h₂
  have h₃ : (2 : Tensor F (Fin 4)) ≤ W a b * (W b c * W c d) :=
    h₁.trans (Tensor.mul_le_mul_left _ _ _ h₂)
  obtain ⟨s, hs, f, hf, rfl⟩ := h
  have hpos (i j : Fin 4) : 0 < f (W i j) := by
    rw [show f (W i j) = _ from Tensor.price_wire f hf _ _ (by decide : 0 < 2)]
    positivity
  have he := Real.log_le_log (show 0 < f 2 by rw [map_ofNat]; norm_num) (hf h₃)
  rw [f.map_mul, f.map_mul, Real.log_mul (hpos _ _).ne' (mul_ne_zero (hpos _ _).ne' (hpos _ _).ne'),
    Real.log_mul (hpos _ _).ne' (hpos _ _).ne'] at he
  have he' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))) hs.1
  simpa only [Tensor.values, W, add_div, mul_add, add_assoc] using he'

namespace MotionTree
variable (H : MotionTree F E)

theorem path (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1)
    (a b c d : Fin 4) (ha : ({a, b, c, d} : Finset (Fin 4)) = univ) :
    H.rate x l ≤ (diskGap (x a) (x b) (l a) (l b) + diskGap (x b) (x c) (l b) (l c) +
      diskGap (x c) (x d) (l c) (l d) : ℚ) := by
  obtain ⟨D, P, hP, he, hw⟩ := H.realized x l hl
  simpa only [he, hw, Rat.cast_add] using path_cost hP a b c d ha

theorem nonneg (x : Four (K0 E)) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) : 0 ≤ H.rate x l := by
  obtain ⟨D, P, ⟨d, hd, f, hf, rfl⟩, he, _⟩ := H.realized x l hl
  rw [← he]
  exact Tensor.values_nonneg hd.1 hf _

end MotionTree

theorem gap_bound {x y : K0 E} {a b r : ℚ} (ha : r ≤ a) (hb : r ≤ b)
    (hr : r ≤ 1) (h : (r : WithTop ℚ) ≤ val E (x - y)) : diskGap x y a b ≤ a + b - 2 * r := by
  have hm : r ≤ (val E (x - y)).untopD 1 := by
    generalize val E (x - y) = t at *
    cases t <;> simp_all
  unfold diskGap
  linarith only [le_min (le_min ha hb) hm]

theorem gap_of_le {x y : K0 E} {a b : ℚ} (ha : a ≤ b)
    (h : (a : WithTop ℚ) ≤ val E (x - y)) (ha' : a ≤ 1) : diskGap x y a b = b - a := by
  have hu := gap_bound le_rfl ha ha' h
  unfold diskGap at *
  linarith [min_le_left (min a b) ((val E (x - y)).untopD 1), min_le_left a b]

theorem gap_symm (x y : K0 E) (a b : ℚ) : diskGap x y a b = diskGap y x b a := by
  rw [diskGap, diskGap, add_comm, min_comm a b, AddValuation.map_sub_swap]

theorem gap_same (x : K0 E) {a b : ℚ} (hab : a ≤ b) (ha : a ≤ 1) :
    diskGap x x a b = b - a := gap_of_le hab (by simp) ha

theorem gap_branch {x y : K0 E} {a b r : ℚ} (ha : r ≤ a) (hb : r ≤ b)
    (h : val E (x - y) = ↑r) : diskGap x y a b = a + b - 2 * r := by
  rw [diskGap, h, WithTop.untopD_coe, min_eq_right (le_min ha hb)]

theorem MotionTree.same (H : MotionTree F E) (x y : Four (K0 E)) (l : Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hh : ∀ i, (l i : WithTop ℚ) ≤ val E (x i - y i)) :
    H.rate x l ≤ H.rate y l := by
  have h i : diskGap (x i) (y i) (l i) (l i) = 0 := by rw [gap_of_le le_rfl (hh i) (hl i), sub_self]
  have h' i : diskGap (x i) (x i) (l i) (l i) = 0 := by rw [gap_same _ le_rfl (hl i), sub_self]
  simpa using H.chord x y x l l l hl hl hl 1 zero_le_one le_rfl (by simp [h, h']) (by simp [h])

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-!
# First displacement in a decreasing filtration of isometric actions

Orbit centers bound the change in distance to the fixed set.
The unique nearest fixed point inherits all symmetries of that set
fixing the original mark.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Routing Set
variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X]

def displacement (H : Subgroup G) (x : X) : ℝ := ⨆ g : H, dist x ((g : G) • x)

def fixed (H : Subgroup G) : Set X := {x | ∀ g ∈ H, g • x = x}

variable {H : Subgroup G} {x : X}

theorem displacement_le {r : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ r) :
    displacement H x ≤ r := ciSup_le fun g => h g g.property

theorem le_displacement {M : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ M) {g : G} (hg : g ∈ H) :
    dist x (g • x) ≤ displacement H x := by
  have hb : BddAbove (range fun g : H => dist x ((g : G) • x)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i i.property
  exact le_ciSup hb ⟨g, hg⟩

theorem displacement_eq {g : G} (hg : g ∈ H) (h : ∀ a ∈ H, dist x (a • x) ≤ dist x (g • x)) :
    displacement H x = dist x (g • x) :=
  le_antisymm (displacement_le h) (le_displacement h hg)

theorem displacement_fixed (h : x ∈ fixed H) : displacement H x = 0 := by
  unfold displacement
  have hz (g : H) : dist x ((g : G) • x) = 0 := by rw [h _ g.property, dist_self]
  simp only [hz, ciSup_const]

variable [CompleteSpace X] [IsIsometricSMul G X] (C : Comparison X)

private theorem nearby (C : Comparison X) {M : ℝ} (h : ∀ g ∈ H, dist x (g • x) ≤ M) :
    ∃ y ∈ fixed H, dist x y ≤ displacement H x := by
  have h₀ := dist_nonneg.trans (le_displacement h H.one_mem)
  obtain ⟨y, hy, hd⟩ := C.orbit H x (displacement H x ^ 2)
    (fun _ hg => pow_le_pow_left₀ dist_nonneg (le_displacement h hg) 2)
  exact ⟨y, hy, (sq_le_sq₀ dist_nonneg h₀).mp (by linarith [sq_nonneg (dist x y)])⟩

private theorem project (C : Comparison X) (H : Subgroup G)
    (x : X) (hn : (fixed H : Set X).Nonempty) :
    ∃ y ∈ fixed H, ∀ z ∈ fixed H, dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have closed : IsClosed (fixed H : Set X) := by
    unfold fixed
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq
      (isometry_smul X g).continuous continuous_id
  let Y := ↥(fixed H : Set X)
  have : CompleteSpace Y := closed.completeSpace_coe
  let F (_ : Unit) (z : Y) := dist x z.val ^ 2
  obtain ⟨z, hz⟩ := hn
  obtain ⟨o, a, ha, ho⟩ := Routing.minimize F (fun _ => by unfold F; fun_prop)
    (fun _ _ => sq_nonneg _) ⟨dist x z ^ 2, ⟨z, hz⟩, fun _ => le_rfl⟩ (by
      intro p q t ht hu
      let u : Fraction := ⟨t, ht, hu⟩
      let m := C.seg u p.val q.val
      have hm := C.along u p.val q.val
      have stable : m ∈ fixed H := by
        intro g hg
        apply Along.unique _ hm
        intro v
        have hd (a b : X) : dist a (g⁻¹ • b) = dist (g • a) b := by
          rw [← dist_smul g, smul_inv_smul]
        simpa only [hd, p.property g hg, q.property g hg] using hm (g⁻¹ • v)
      refine ⟨⟨m, stable⟩, fun _ => ?_⟩
      change dist x m ^ 2 ≤ (1 - t) * dist x p.val ^ 2 + t * dist x q.val ^ 2 -
        t * (1 - t) * dist p.val q.val ^ 2
      simpa only [dist_comm _ x] using hm x)
  exact ⟨o.val, o.property, fun y hy =>
    (add_le_add_left (ha ()) _).trans (ho ⟨y, hy⟩ (dist x y ^ 2) fun _ => le_rfl)⟩

/-- The center at the critical radius is fixed by every symmetry fixing
the base mark and mapping the fixed set into itself. -/
theorem motion_scale (C : Comparison X) (H : ℝ → Subgroup G)
    (hm : AntitoneOn H (Ioi 0)) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (hs : ∀ x : X, RationalSecants (fun r => displacement (H r) x))
    (o : X) (hmoved : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (H a))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ displacement (H b) o < ε) :
    ∃ (r : ℝ) (A : X) (k : ℝ), 0 < r ∧ 0 < k ∧ A ∈ fixed (H r) ∧
      (∀ φ : X → X, Isometry φ → φ o = o → MapsTo φ (fixed (H r)) (fixed (H r)) → φ A = A) ∧
      Kink (fun s => displacement (H s) A) r k := by
  have bound (x : X) (r : ℝ) : ∀ g ∈ H r, dist x (g • x) ≤ M := fun _ _ => hM _ _
  have ne (r : ℝ) : (fixed (H r) : Set X).Nonempty := by
    obtain ⟨x, hx, _⟩ := nearby C (bound o r)
    exact ⟨x, hx⟩
  choose A hA hproj using fun r => project C (H r) o (ne r)
  let f (r : ℝ) := dist o (A r)
  have hmin (r : ℝ) (y : X) (hy : y ∈ fixed (H r)) : f r ≤ dist o y :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hproj r y hy))
  have sub {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : (fixed (H s) : Set X) ⊆ fixed (H t) :=
    fun _ hx g hg => hx g (hm hs (hs.trans_le hst) hst hg)
  have anti {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : f t ≤ f s :=
    hmin t (A s) (sub hs hst (hA s))
  obtain ⟨a, ha, hn⟩ := hmoved
  have hfa : 0 < f a := dist_pos.mpr (fun he => hn (he.symm ▸ hA a))
  obtain ⟨b, hb, hb'⟩ := hsmall _ hfa
  obtain ⟨z, hz, hz'⟩ := nearby C (bound o b)
  have hf := ((hmin b z hz).trans hz').trans_lt hb'
  have hab : a < b := lt_of_not_ge fun h => hf.not_ge (anti hb h)
  obtain ⟨r, hr, k, hk, he⟩ := first_displacement ha hab hf
    (fun t _ => hs (A t))
    (fun t _ x hx y hy hxy => displacement_le fun g hg =>
      le_displacement (bound _ x) (hm hx hy hxy hg))
    (fun t ht x htx => displacement_fixed (sub (ha.trans_le ht.1) htx (hA t)))
    (fun t _ => displacement_le (bound _ (a / 2))) (by
      intro s hs t _ hst
      obtain ⟨y, hy, he⟩ := nearby C (bound (A t) s)
      refine ⟨anti (ha.trans_le hs.1) hst, ?_⟩
      exact sub_le_iff_le_add'.mpr ((hmin s y hy).trans
        ((dist_triangle o (A t) y).trans (add_le_add le_rfl he))))
  refine ⟨r, A r, k, ha.trans hr.1, hk, hA r, ?_, he⟩
  intro φ hi hφ hm
  have hd := hproj r (φ (A r)) (hm (hA r))
  rw [show dist o (φ (A r)) = dist o (A r) by rw [← hφ, hi.dist_eq, hφ]] at hd
  exact (dist_eq_zero.mp (by nlinarith : dist (A r) (φ (A r)) = 0)).symm

end Unification.OmegaNetworks.Compression.Prices.Motion
end

section
/-! # Zooming into the onset of displacement along rational radii -/

namespace Unification.OmegaNetworks.Compression.Prices.Motion

open Filter
open scoped Topology

variable {R : ℝ → ℝ} {r k : ℝ}

theorem Kink.slope (h : Kink R r k) {v z : ℕ → ℝ} {w : ℝ}
    (hv : ∀ n, 0 < v n) (hv0 : Tendsto v atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => R (r + v n * z n) / v n) atTop (𝓝 (k * max (-w) 0)) := by
  have hu : Tendsto (fun n => k * max (-z n) 0) atTop (𝓝 (k * max (-w) 0)) :=
    (hz.neg.max tendsto_const_nhds).const_mul k
  have ht : Tendsto (fun n => v n * z n) atTop (𝓝 0) := by simpa using hv0.mul hz
  let M := |w| + 1
  have hM : 0 < M := by unfold M; positivity
  have he : Tendsto (fun n => R (r + v n * z n) / v n - k * max (-z n) 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := h (ε / M) (div_pos hε hM)
    filter_upwards [ht.abs.eventually_lt_const (by simpa using hδ),
      hz.abs.eventually_lt_const (show |w| < M by unfold M; linarith)] with n hn hn'
    have hd := H _ hn
    have e : max (-(v n * z n)) 0 = v n * max (-z n) 0 := by
      rw [mul_max_of_nonneg _ _ (hv n).le, mul_neg, mul_zero]
    have a : R (r + v n * z n) / v n - k * max (-z n) 0 =
        (R (r + v n * z n) - k * max (-(v n * z n)) 0) / v n := by
      rw [e, sub_div, mul_left_comm k, mul_div_cancel_left₀ _ (hv n).ne']
    rw [Real.dist_eq, sub_zero, a, abs_div, abs_of_pos (hv n), div_lt_iff₀ (hv n)]
    refine hd.trans_lt ?_
    rw [abs_mul, abs_of_pos (hv n), mul_comm (v n), ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (hv n)
    exact (mul_lt_mul_of_pos_left hn' (div_pos hε hM)).trans_eq (div_mul_cancel₀ _ hM.ne')
  simpa only [zero_add, sub_add_cancel] using he.add hu

/-- A single choice of rational dilation and origin works for all slopes. -/
theorem Kink.zoom (h : Kink R r k) (hk : 0 < k) :
    ∃ e t : ℕ → ℚ, (∀ n, 0 < e n) ∧ Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) ∧ ∀ u : ℚ,
        Tendsto (fun n => (2 / (k * e n)) * R ↑(t n + e n * u)) atTop
          (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
  obtain ⟨e, _, he, he'⟩ := Real.exists_seq_rat_strictAnti_tendsto 0
  choose t hl hu using fun n => exists_rat_btwn (show r - e n < r - e n + (e n : ℝ) ^ 2
    from lt_add_of_pos_right _ (sq_pos_of_pos (he n)))
  let s (n : ℕ) := ((t n : ℝ) - (r - e n)) / e n
  have hs : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (sub_nonneg.mpr (hl n).le) (he n).le) ?_ he'
    intro n
    exact (div_le_iff₀ (he n)).mpr (by linarith [hu n])
  have heq (n : ℕ) : (t n : ℝ) = r + e n * (s n - 1) := by
    have h' : s n * e n = (t n : ℝ) - (r - e n) := div_mul_cancel₀ _ (he n).ne'
    linarith
  have ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r) := by
    simp only [heq]
    simpa using (he'.mul (hs.sub_const 1)).const_add r
  refine ⟨e, t, fun n => by exact_mod_cast he n, he', ht, fun u => ?_⟩
  have H := (h.slope he he' ((hs.sub_const 1).add_const (u : ℝ))).const_mul (2 / k)
  have ea (n : ℕ) : 2 / (k * e n) * R ↑(t n + e n * u) =
      (2 / k) * (R (r + ↑(e n) * (s n - 1 + (u : ℝ))) / e n) := by
    rw [Rat.cast_add, Rat.cast_mul, heq, mul_add, add_assoc]
    ring
  have ek : (2 / k) * (k * max (-(0 - 1 + (u : ℝ))) 0) = 2 * max (1 - (u : ℝ)) 0 := by
    rw [show -(0 - 1 + (u : ℝ)) = 1 - (u : ℝ) by ring, ← mul_assoc, div_mul_cancel₀ _ hk.ne']
  simp only [ea]
  rwa [ek] at H

end Unification.OmegaNetworks.Compression.Prices.Motion
end

section
/-!
# Distances of individual leaves

Use two inner arms and one outer arm, all of the same length.
Move the inward radius to the corner of the limiting profile.
The cost of the perturbation on the second inner arm then vanishes.
-/

namespace Unification.OmegaNetworks.Compression.Prices.Motion
open Filter
open scoped Topology

/-- A scalar squeeze for the distance at a nongeneric parameter. -/
theorem zoom_leaf {R : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    {e t : ℕ → ℚ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (he : ∀ n, 0 < e n)
    (he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 r))
    (hlim : ∀ u : ℚ, Tendsto (fun n => f n * R ↑(t n + e n * u)) atTop
      (𝓝 (2 * max (1 - (u : ℝ)) 0)))
    (u : ℚ) (d : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ R ↑(t n + e n * u) ∧
      ∀ s : ℚ, 0 < s → s < t n + e n * u →
        3 * R ↑(t n + e n * u) ≤ 2 * R ↑(t n + e n * u + s) + R ↑(t n + e n * u - s) + d n) :
    Tendsto (fun n => f n * d n) atTop (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
  have hu : ∀ᶠ n in atTop, f n * d n ≤ f n * R ↑(t n + e n * u) :=
    hd.mono fun n hn => mul_le_mul_of_nonneg_left hn.2.1 (hf n)
  rcases le_or_gt 1 u with hge | hlt
  · have h : (1 : ℝ) ≤ u := by exact_mod_cast hge
    have hl := hlim u
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero] at hl ⊢
    exact squeeze_zero' (hd.mono fun n hn => mul_nonneg (hf n) hn.1) hu hl
  let v := 2 * u - 1
  let w (a : ℚ) (n : ℕ) := f n * R ↑(t n + e n * a)
  have hlow : Tendsto (fun n => 3 * w u n - 2 * w 1 n - w v n) atTop
      (𝓝 (2 * max (1 - (u : ℝ)) 0)) := by
    have h := (((hlim u).const_mul 3).sub ((hlim 1).const_mul 2)).sub (hlim v)
    have hv : (v : ℝ) = 2 * u - 1 := by simp [v]
    have hh : (u : ℝ) < 1 := by exact_mod_cast hlt
    convert h using 1
    rw [hv, Rat.cast_one, sub_self, max_self, max_eq_left (by linarith : 0 ≤ 1 - (u : ℝ)),
      max_eq_left (by linarith : 0 ≤ 1 - (2 * (u : ℝ) - 1))]
    congr 1
    ring
  have hrad : Tendsto (fun n => ((t n + e n * v : ℚ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Rat.cast_add, Rat.cast_mul, zero_mul, add_zero] using ht.add (he0.mul_const (v : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (hlim u) ?_ hu
  filter_upwards [hd, hrad.eventually_const_lt hr] with n hn hv
  let s := e n * (1 - u)
  have h₁ : t n + e n * u + s = t n + e n * 1 := by unfold s; ring
  have h₂ : t n + e n * u - s = t n + e n * v := by unfold s v; ring
  have hpos : 0 < t n + e n * v := by exact_mod_cast hv
  have h := hn.2.2 s (mul_pos (he n) (sub_pos.mpr hlt)) (sub_pos.mp (h₂.symm ▸ hpos))
  rw [h₁, h₂] at h
  unfold w
  linarith only [mul_le_mul_of_nonneg_left h (hf n)]

end Unification.OmegaNetworks.Compression.Prices.Motion
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

open Filter
open scoped Topology

variable {E : Type*} [Field E]

@[simp] theorem shift_idx (g : G E) : shift (idx g) = g :=
  idx_injective (idx_shift (idx_pos g))

@[simp] theorem shift_zero : shift (0 : K0 E) = 1 := shift_idx 1

theorem shift_add {x y : K0 E} (hx : 0 < val E x) (hy : 0 < val E y) :
    shift (x + y) = shift x * shift y := by
  apply idx_injective
  simp [idx_shift ((val E).map_lt_add hx hy), hx, hy]

def level (E : Type*) [Field E] (r : ℝ) : Subgroup (G E) where
  carrier := {g | ∃ q : ℚ, r ≤ q ∧ ↑q ≤ val E (idx g)}
  one_mem' := by
    obtain ⟨q, hq⟩ := exists_rat_gt r
    exact ⟨q, hq.le, by simp⟩
  inv_mem' := by
    rintro g ⟨q, hq, hm⟩
    exact ⟨q, hq, by simpa using hm⟩
  mul_mem' := by
    rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    refine ⟨min p q, by rw [Rat.cast_min]; exact le_min hp hq, ?_⟩
    exact (val E).map_le_add ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans ha)
      ((WithTop.coe_le_coe.mpr (min_le_right _ _)).trans hb)

theorem level_anti : Antitone (level E) := by
  rintro s t h g ⟨q, hq, hg⟩
  exact ⟨q, h.trans hq, hg⟩

theorem mem_level (q : ℚ) (g : G E) : g ∈ level E q ↔ ↑q ≤ val E (idx g) := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact (WithTop.coe_le_coe.mpr (Rat.cast_le.mp hr)).trans h
  · exact fun h => ⟨q, le_rfl, h⟩

def zoom (e t₀ : ℚ) (he : 0 < e) (z : K0 E) : K0 E := t t₀ * dilate e he z

theorem val_zoom (e t₀ : ℚ) (he : 0 < e) {z : K0 E} {s : ℚ} (hz : val E z = ↑s) :
    val E (zoom e t₀ he z) = ↑(t₀ + e * s) := by
  simp [zoom, val_dilate, hz]

theorem zoom_pos {r : ℝ} (hr : 0 < r) {e t₀ : ℕ → ℚ} (he : ∀ n, 0 < e n)
    (he0 : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (t₀ n : ℝ)) atTop (𝓝 r)) (z : K0 E) :
    ∀ᶠ n in atTop, 0 < val E (zoom (e n) (t₀ n) (he n) z) := by
  by_cases h : z = 0
  · simp [zoom, h]
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr h)
  have H : Tendsto (fun n => ((t₀ n + e n * s : ℚ) : ℝ)) atTop (𝓝 r) := by
    simpa only [Rat.cast_add, Rat.cast_mul, zero_mul, add_zero] using ht.add (he0.mul_const (s : ℝ))
  filter_upwards [H.eventually_const_lt hr] with n hn
  rw [val_zoom _ _ _ hs.symm]
  exact_mod_cast hn

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-!
# Wire tests imply radial estimates

Specialization permits using any integral parameter on the left.
There is no need to choose the same generic parameter in every test.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

variable {E X : Type*} [Field E] [MetricSpace X] [MulAction (G E) X]

def cost (A : X) (z : K0 E) : ℝ := dist A (shift z • A)
def profile (E : Type*) [Field E] [MulAction (G E) X] (A : X) (q : ℝ) : ℝ :=
  displacement (level E q) A

/-- The one-inner-arm and equal-length two-inner-arm distance tests. -/
structure RadialStars (E X : Type*) [Field E] [MetricSpace X] [MulAction (G E) X] : Prop where
  secant : ∀ (A : X) (a b c : ℚ), 0 < a → a < b → b < c → ∀ w : K0 E, 0 ≤ val E w →
    ∃ u : K0 E, 0 ≤ val E u ∧
      ((c : ℝ) - a) * cost A (t b * w) ≤ ((c : ℝ) - b) * cost A (t a * u) + ((b : ℝ) - a) * cost A (t c * u)
  branch : ∀ (A : X) (q s : ℚ), 0 < s → s < q → ∀ w v : K0 E, 0 ≤ val E w → val E v = 0 →
    ∃ u : K0 E, 0 ≤ val E u ∧ 3 * cost A (t q * w) ≤ cost A (t (q + s) * u) +
      cost A (t q * (v + t s * u)) + cost A (t (q - s) * u)

theorem scaled_le (q : ℚ) {z : K0 E} (hz : 0 ≤ val E z) :
    ↑q ≤ val E (t q * z) := by
  rw [AddValuation.map_mul, val_t]
  exact le_add_of_nonneg_right hz

theorem scaled_pos {q : ℚ} (hq : 0 < q) {z : K0 E} (hz : 0 ≤ val E z) :
    0 < val E (t q * z) :=
  (WithTop.coe_pos.mpr hq).trans_le (scaled_le q hz)

theorem unscale (q : ℚ) (z : K0 E) : t q * (t (-q) * z) = z := by
  rw [← mul_assoc, ← t_add, add_neg_cancel, t_zero, one_mul]

theorem le_unscale {q : ℚ} {z : K0 E} (hz : ↑q ≤ val E z) :
    0 ≤ val E (t (-q) * z) := by
  rw [AddValuation.map_mul, val_t]
  have h := add_le_add_right hz ((-q : ℚ) : WithTop ℚ)
  rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero] at h
  exact h

theorem profile_le {A : X} {q : ℚ} {L : ℝ}
    (h : ∀ u : K0 E, 0 ≤ val E u → cost A (t q * u) ≤ L) : profile E A q ≤ L := by
  apply displacement_le
  intro g hg
  have h' := h _ (le_unscale ((mem_level q g).mp hg))
  simpa only [unscale, cost, shift_idx] using h'

theorem cost_le {A : X} {q : ℚ} (hq : 0 < q) {z : K0 E} (hz : ↑q ≤ val E z)
    {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M) : cost A z ≤ profile E A q := by
  apply le_displacement (fun _ _ => hM _ _)
  rw [mem_level, idx_shift ((WithTop.coe_pos.mpr hq).trans_le hz)]
  exact hz

theorem RadialStars.secants (h : RadialStars E X) {M : ℝ}
    (hM : ∀ x y : X, dist x y ≤ M) (A : X) : RationalSecants (profile E A) := by
  intro a b c ha hab hbc
  have h₁ : (a : ℝ) < b := Rat.cast_lt.mpr hab
  have h₂ : (b : ℝ) < c := Rat.cast_lt.mpr hbc
  rw [mul_comm, ← le_div_iff₀ (sub_pos.mpr (h₁.trans h₂))]
  apply profile_le
  intro w hw
  obtain ⟨u, hu, hs⟩ := h.secant A a b c ha hab hbc w hw
  rw [le_div_iff₀ (sub_pos.mpr (h₁.trans h₂)), mul_comm]
  exact hs.trans (add_le_add
    (mul_le_mul_of_nonneg_left (cost_le ha (scaled_le a hu) hM) (sub_nonneg.mpr h₂.le))
    (mul_le_mul_of_nonneg_left (cost_le (ha.trans (hab.trans hbc)) (scaled_le c hu) hM)
      (sub_nonneg.mpr h₁.le)))

variable [IsIsometricSMul (G E) X]

theorem cost_add (A : X) {a b : K0 E} (ha : 0 < val E a) (hb : 0 < val E b) :
    cost A (a + b) ≤ cost A a + cost A b := by
  unfold cost
  rw [shift_add ha hb, mul_smul]
  simpa only [dist_smul] using dist_triangle A (shift a • A) (shift a • shift b • A)

theorem RadialStars.star (h : RadialStars E X) {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M)
    (A : X) {q s : ℚ} (hs : 0 < s) (hsq : s < q) {z : K0 E} (hz : val E z = ↑q) :
    3 * profile E A q ≤ 2 * profile E A ↑(q + s) + profile E A ↑(q - s) + cost A z := by
  have hq := hs.trans hsq
  let v := t (-q) * z
  have hv : val E v = 0 := by
    unfold v
    rw [AddValuation.map_mul, val_t, hz, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  rw [mul_comm 3, ← le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  apply profile_le
  intro w hw
  obtain ⟨u, hu, h'⟩ := h.branch A q s hs hsq w v hw hv
  have heq : t q * (v + t s * u) = z + t (q + s) * u := by
    rw [mul_add, t_add, mul_assoc, show t q * v = z from unscale q z]
  rw [heq] at h'
  have he := cost_add A (hz.symm ▸ WithTop.coe_pos.mpr hq) (scaled_pos (add_pos hq hs) hu)
  have hi := cost_le (A := A) (add_pos hq hs) (scaled_le (q + s) hu) hM
  have ho := cost_le (A := A) (sub_pos.mpr hsq) (scaled_le (q - s) hu) hM
  linarith only [h', he, hi, ho]

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-! # Realizing the leaf distances as limits of translated points -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

open Filter
open scoped Topology

structure Dilation where
  e : ℕ → ℚ
  origin : ℕ → ℚ
  r : ℝ
  factor : ℕ → ℝ
  pos : ∀ n, 0 < e n
  pos_r : 0 < r
  pos_factor : ∀ n, 0 < factor n
  he : Tendsto (fun n => (e n : ℝ)) atTop (𝓝 0)
  ht : Tendsto (fun n => (origin n : ℝ)) atTop (𝓝 r)

variable {E X : Type*} [Field E]

def Dilation.index (D : Dilation) (n : ℕ) (z : K0 E) : K0 E :=
  zoom (D.e n) (D.origin n) (D.pos n) z

@[simp] theorem Dilation.index_sub (D : Dilation) (n : ℕ) (z w : K0 E) :
    D.index n (z - w) = D.index n z - D.index n w := by simp [index, zoom, mul_sub]

theorem Dilation.positive (D : Dilation) (z : K0 E) :
    ∀ᶠ n in atTop, 0 < val E (D.index n z) := zoom_pos D.pos_r D.pos D.he D.ht z

variable [MetricSpace X] [MulAction (G E) X] [IsIsometricSMul (G E) X]

def Dilation.point (D : Dilation) (A : X) (n : ℕ) (z : K0 E) : X := shift (D.index n z) • A

theorem RadialStars.leaves [CompleteSpace X] (h : RadialStars E X) (C : Routing.Comparison X)
    {M : ℝ} (hM : ∀ x y : X, dist x y ≤ M) (o : X)
    (hm : ∃ a : ℝ, 0 < a ∧ o ∉ fixed (level E a))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ b, 0 < b ∧ profile E o b < ε) :
    ∃ (A : X) (D : Dilation),
      (∀ φ : X → X, Isometry φ → φ o = o →
        Set.MapsTo φ (fixed (level E D.r)) (fixed (level E D.r)) → φ A = A) ∧
      ∀ z w : K0 E, Tendsto (fun n => D.factor n * dist (D.point A n z) (D.point A n w))
        atTop (𝓝 (diskDist (leaf z) (leaf w) : ℝ)) := by
  obtain ⟨r, A, k, hr, hk, _, hfix, hh⟩ :=
    motion_scale C (level E) (level_anti.antitoneOn _) hM (h.secants hM) o hm hs
  obtain ⟨e, t₀, he, he0, ht, hlim⟩ := hh.zoom hk
  let D : Dilation := ⟨e, t₀, r, fun n => 2 / (k * e n), he, hr,
    fun n => div_pos (by norm_num) (mul_pos hk (Rat.cast_pos.mpr (he n))), he0, ht⟩
  refine ⟨A, D, hfix, fun z w => ?_⟩
  by_cases hz : z = w
  · subst w
    simp
  obtain ⟨s, hv⟩ := WithTop.ne_top_iff_exists.mp ((val E).ne_top_iff.mpr (sub_ne_zero.mpr hz))
  rw [leaf_dist hv.symm, Rat.cast_mul, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    Rat.cast_one, Rat.cast_ofNat]
  refine zoom_leaf (R := profile E A) hr (fun n => (D.pos_factor n).le) he he0 ht hlim s _ ?_
  filter_upwards [D.positive z, D.positive w, D.positive (z - w)] with n hn hm hd
  have hval : val E (D.index n (z - w)) = ↑(t₀ n + e n * s) := val_zoom _ _ _ hv.symm
  have hq : 0 < t₀ n + e n * s := WithTop.coe_pos.mp (hval ▸ hd)
  have hshift : shift (D.index n z) = shift (D.index n w) * shift (D.index n (z - w)) := by
    rw [← shift_add hm hd, D.index_sub, add_sub_cancel]
  unfold Dilation.point
  rw [hshift, mul_smul, dist_smul, dist_comm]
  exact ⟨dist_nonneg, cost_le hq hval.ge hM, fun _ ha hb => h.star hM A ha hb hval⟩

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end
