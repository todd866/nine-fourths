-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceLeaves

/-! The generic rate and comparisons along a single arm. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

variable {F : Type} [Field F] {E : Type*} [Field E]

structure Branches (E : Type*) [Field E] where
  pos : Four (K0 E)
  integral : ∀ i, 0 ≤ val E (pos i)
  separate : ∀ i j, i ≠ j → val E (pos i - pos j) = 0

instance [Infinite E] : Nonempty (Branches E) := by
  let e := Infinite.natEmbedding E
  refine ⟨fun i => C (e i.val), fun i => ?_, fun i j h => ?_⟩
  · by_cases h : e i.val = 0 <;> simp [h]
  · rw [← map_sub, val_C (sub_ne_zero.mpr (e.injective.ne (Fin.val_injective.ne h)))]

namespace Branches

variable (B : Branches E) (H : MotionTree F E)

def pts (z : K0 E) : Four (K0 E) := fun i => if i = 3 then z else B.pos i

def rate (z : K0 E) (l : Four ℚ) := H.rate (B.pts z) l

theorem rate_nonneg (z : K0 E) (l : Four ℚ) (hl : ∀ i, l i ≤ 1) :
    0 ≤ B.rate H z l := H.nonneg _ _ hl

theorem bound {z : K0 E} (h : 0 ≤ val E z) {l : ℚ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    B.rate H z (fun _ => l) ≤ 6 * (l : ℝ) := by
  have hi (i) : 0 ≤ val E (B.pts z i) := by unfold pts; split <;> first | exact h | exact B.integral _
  have hb (i j) : diskGap (B.pts z i) (B.pts z j) l l ≤ 2 * l := by
    have he := gap_bound hl hl zero_le_one
      ((le_min (hi i) (hi j)).trans ((val E).map_sub _ _))
    linarith
  refine (H.path _ _ (fun _ => hl') 0 1 2 3 (by decide)).trans ?_
  exact_mod_cast (show diskGap (B.pts z 0) (B.pts z 1) l l +
    diskGap (B.pts z 1) (B.pts z 2) l l + diskGap (B.pts z 2) (B.pts z 3) l l ≤ 6 * l by
    linarith only [hb 0 1, hb 1 2, hb 2 3])

def generic (l : ℚ) := sSup {r | ∃ z, 0 ≤ val E z ∧ B.rate H z (fun _ => l) = r}

theorem generic_le {l : ℚ} {D : ℝ} (h : ∀ z, 0 ≤ val E z → B.rate H z (fun _ => l) ≤ D) :
    B.generic H l ≤ D :=
  csSup_le ⟨_, 0, by simp, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem le_generic {l : ℚ} (hl : 0 ≤ l) (hl' : l ≤ 1) {z : K0 E} (hz : 0 ≤ val E z) :
    B.rate H z (fun _ => l) ≤ B.generic H l :=
  le_csSup ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact B.bound H hz hl hl'⟩ ⟨z, hz, rfl⟩

def X (l : ℚ) := B.generic H l / (2 * (l : ℝ))

theorem generic_eq {l : ℚ} (hl : 0 < l) : B.generic H l = 2 * (l : ℝ) * B.X H l := by
  unfold X
  rw [mul_div_cancel₀ _ (by positivity)]

private theorem radial {l L : ℚ} (hl : 0 < l) (h : l ≤ L) (hL : L ≤ 1)
    {z : K0 E} (hz : 0 ≤ val E z) :
    B.rate H z (fun _ => l) ≤ (l : ℝ) / L * B.rate H z (fun _ => L) := by
  have hp := hl.trans_le h
  have hch := H.chord (B.pts z) (B.pts z) (B.pts z) (fun _ => 0) (fun _ => L) (fun _ => l)
    (fun _ => zero_le_one) (fun _ => hL) (fun _ => h.trans hL) (l / L) (by positivity)
    ((div_le_one hp).mpr h) (fun i => by
      rw [gap_same _ hl.le zero_le_one, gap_same _ hp.le zero_le_one, sub_zero, sub_zero,
        div_mul_cancel₀ _ hp.ne']) (fun i => by
      rw [gap_same _ h (h.trans hL), gap_same _ hp.le zero_le_one, sub_zero, sub_mul, one_mul,
        div_mul_cancel₀ _ hp.ne'])
  have hzero : H.rate (B.pts z) (fun _ => 0) = 0 := le_antisymm
    (by simpa [rate] using B.bound H hz (l := 0) le_rfl zero_le_one) (H.nonneg _ _ fun _ => zero_le_one)
  simpa only [hzero, mul_zero, zero_add, Rat.cast_div, rate] using hch

theorem monotone_X : MonotoneOn (B.X H) (Set.Ioc 0 1) := by
  intro l hl L hL h
  have hbound : B.generic H l ≤ (l : ℝ) / L * B.generic H L := by
    refine B.generic_le H fun z hz => (B.radial H hl.1 h hL.2 hz).trans ?_
    exact mul_le_mul_of_nonneg_left (B.le_generic H hL.1.le hL.2 hz)
      (div_nonneg (Rat.cast_nonneg.mpr hl.1.le) (Rat.cast_nonneg.mpr hL.1.le))
  rw [B.generic_eq H hl.1, B.generic_eq H hL.1] at hbound
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL.1
  have he : (l : ℝ) / L * (2 * L * B.X H L) = 2 * l * B.X H L := by field_simp
  rw [he] at hbound
  exact le_of_mul_le_mul_left hbound (mul_pos (by norm_num) (Rat.cast_pos.mpr hl.1))

theorem star {n : ℕ} (a b : K0 E) (c : Fin n → K0 E)
    (hc : ∀ j, 0 ≤ val E (c j)) (hd : ∀ i j, i ≠ j → val E (c i - c j) = 0)
    (r : Option (Fin n) → ℚ) (hr : ∀ j, 0 < r j)
    (l : Four ℚ) (k : Option (Fin n) → Four ℚ)
    (hl : ∀ i, l i ≤ 1) (hk : ∀ j i, k j i ≤ 1)
    (harmonic : ∀ i, ∑ j, (k j i - l i) / r j = 0) (v : K0 E) (hv : 0 ≤ val E v) :
    ∃ u : Option (Fin n) → K0 E, (∀ j, 0 ≤ val E (u j)) ∧
      0 ≤ ∑ j, (B.rate H (a + b * armEnd c r (u j) j) (k j) - B.rate H (a + b * v) l) / (r j : ℝ) := by
  let w : Four (K0 E) := fun i => if i = 3 then b else 0
  have he (u : K0 E) : diskAffine (B.pts a) w u = B.pts (a + b * u) := by
    funext i
    by_cases hi : i = 3 <;> simp [hi, diskAffine, pts, w]
  simpa only [he, rate] using H.star (B.pts a) w c hc hd r hr l k hl hk harmonic v hv

theorem ray {a : K0 E} {r t₁ t₂ : ℚ} (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (l k m : Four ℚ) (hl : ∀ i, l i ≤ 1) (hk : ∀ i, k i ≤ 1) (hm : ∀ i, m i ≤ 1)
    (harmonic : ∀ i, (k i - l i) * t₂ + (m i - l i) * t₁ = 0)
    {v : K0 E} (hv : 0 ≤ val E v) :
    ∃ u w : K0 E, 0 ≤ val E u ∧ 0 ≤ val E w ∧
      ((t₁ : ℝ) + t₂) * B.rate H (a + t r * v) l ≤
        t₂ * B.rate H (a + t (r + t₁) * u) k + t₁ * B.rate H (a + t (r - t₂) * w) m := by
  let s : Option (Fin 1) → ℚ := fun j => j.elim t₂ (fun _ => t₁)
  let d : Option (Fin 1) → Four ℚ := fun j => j.elim m (fun _ => k)
  have he i : ∑ j, (d j i - l i) / s j = 0 := by
    simp only [Fintype.sum_option, Fin.sum_univ_one, s, d, Option.elim_none, Option.elim_some]
    field_simp
    linarith only [harmonic i]
  obtain ⟨u, hu, hw⟩ := B.star H a (t r) (fun _ : Fin 1 => 0) (by simp)
    (fun i j h => (h (Subsingleton.elim _ _)).elim) s (by rintro (_|j) <;> assumption) l d hl
    (by rintro (_|j) <;> assumption) he v hv
  refine ⟨u (some 0), u none, hu _, hu _, ?_⟩
  simp only [Fintype.sum_option, Fin.sum_univ_one, s, d, Option.elim_none, Option.elim_some, armEnd,
    zero_add, ← mul_assoc, ← t_add, ← sub_eq_add_neg] at hw
  have h₁' : (0 : ℝ) < t₁ := Rat.cast_pos.mpr h₁
  have h₂' : (0 : ℝ) < t₂ := Rat.cast_pos.mpr h₂
  field_simp at hw
  linarith only [hw]

end Branches
end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

/-! The three collision arms and their two-pair endpoints. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0.Branches

open Spectral
variable {F : Type} [Field F] {E : Type*} [Field E] (B : Branches E) (H : MotionTree F E)

def depth (j : Fin 4) (l r : ℚ) : Four ℚ :=
  fun i => if i = j ∨ i = 3 then l + r / 2 else l - r / 2

theorem depth_le (j : Fin 4) {l r : ℚ} (hu : l ≤ 1 / 2) (h : r ∈ Set.Icc 0 (2 * l)) :
    ∀ i, depth j l r i ≤ 1 := by
  intro i
  unfold depth
  split <;> linarith [h.1, h.2]

theorem merged (j : Fin 4) (hj : j ≠ 3) {l : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2))
    (u : K0 E) (hu : 0 ≤ val E u) :
    B.rate H (B.pos j + t (2 * l) * u) (depth j l (2 * l)) ≤ 2 * (l : ℝ) := by
  obtain ⟨a, b, ha, hb, ha', hb', he⟩ :
      ∃ a b : Fin 4, a ≠ j ∧ b ≠ j ∧ a ≠ 3 ∧ b ≠ 3 ∧ ({a, b, j, 3} : Finset (Fin 4)) = Finset.univ := by
    fin_cases j
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact (hj rfl).elim
  let z := B.pos j + t (2 * l) * u
  have hL : 2 * l ≤ 1 := by linarith [hl.2]
  have hpos : 0 ≤ 2 * l := by linarith [hl.1]
  have hab : diskGap (B.pos a) (B.pos b) 0 0 = 0 := by
    rw [gap_of_le le_rfl ((le_min (B.integral a) (B.integral b)).trans ((val E).map_sub _ _))
      zero_le_one, sub_self]
  have hbj : diskGap (B.pos b) (B.pos j) 0 (2 * l) = 2 * l := by
    rw [gap_of_le hpos (by simp [B.separate b j hb]) zero_le_one, sub_zero]
  have hjz : diskGap (B.pos j) z (2 * l) (2 * l) = 0 := by
    rw [gap_symm, gap_of_le le_rfl (by simpa [z] using scaled_le (2 * l) hu) hL, sub_self]
  have hp := H.path (B.pts z) (depth j l (2 * l)) (depth_le j hl.2 ⟨hpos, le_rfl⟩) a b j 3 he
  simpa [pts, depth, ha, hb, ha', hb', hj, ← two_mul, hab, hbj, hjz, rate] using hp

private theorem displacement (i j : Fin 4) (hij : i ≠ j) {r : ℚ} (hr : 0 < r) :
    val E (B.pos i - (B.pos j + t r)) = 0 := by
  rw [show B.pos i - (B.pos j + t r) = (B.pos i - B.pos j) + (-t r) by ring]
  have h : val E (B.pos i - B.pos j) < val E (-t r) := by
    rw [B.separate i j hij, AddValuation.map_neg, val_t]
    exact WithTop.coe_pos.mpr hr
  rw [AddValuation.map_add_of_distinct_val _ h.ne, min_eq_left h.le, B.separate i j hij]

theorem collision_point {l h : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2)) (hh : h ∈ Set.Ioc 0 (2 * l)) :
    ∃ z : K0 E, val E (B.pos 0 - z) = 0 ∧ val E (B.pos 1 - z) = 0 ∧ val E (B.pos 2 - z) = ↑(2 * l - h) ∧
      B.rate H z (depth 2 l (2 * l - h)) ≤ 2 * (l : ℝ) + h * (B.X H l - 1) := by
  let r := 2 * l - h
  have hr : 0 ≤ r := sub_nonneg.mpr hh.2
  have hu : r ≤ 2 * l := sub_le_self _ hh.1.le
  let k := depth 2 l r
  have hk : ∀ i, k i ≤ 1 := depth_le _ hl.2 ⟨hr, hu⟩
  have hl' : l ≤ 1 := by linarith [hl.2]
  change ∃ z, _ ∧ _ ∧ val E (B.pos 2 - z) = ↑r ∧ B.rate H z k ≤ _
  rcases hr.eq_or_lt with he | he
  · have hk₀ : k = fun _ => l := by ext; simp [k, depth, ← he]
    refine ⟨B.pos 3, B.separate _ _ (by decide), B.separate _ _ (by decide), by simp [← he, B.separate 2 3 (by decide)], ?_⟩
    rw [hk₀, show h = 2 * l by unfold r at he; linarith]
    have H' := B.le_generic H hl.1.le hl' (B.integral 3)
    rw [B.generic_eq H hl.1] at H'
    push_cast
    linarith only [H']
  · refine ⟨B.pos 2 + t r, B.displacement 0 2 (by decide) he, B.displacement 1 2 (by decide) he, by simp, ?_⟩
    obtain ⟨u, w, hu', hw, e⟩ := B.ray H (a := B.pos 2) (r := r) hh.1 he k (depth 2 l (2 * l))
      (fun _ => l) hk (depth_le _ hl.2 ⟨by linarith [hl.1], le_rfl⟩) (fun _ => hl')
      (fun i => by unfold k depth; split <;> unfold r <;> ring) (v := 1) (by simp)
    rw [show r + h = 2 * l by unfold r; ring, sub_self, t_zero, one_mul, mul_one] at e
    have h₁ := B.merged H 2 (by decide) hl u hu'
    have h₂ := B.le_generic H hl.1.le hl' ((le_min (B.integral 2) hw).trans ((val E).map_add _ _))
    rw [B.generic_eq H hl.1] at h₂
    have hi := e.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (Rat.cast_nonneg.mpr hr))
      (mul_le_mul_of_nonneg_left h₂ (Rat.cast_nonneg.mpr hh.1.le)))
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * l by exact_mod_cast (show 0 < 2 * l by linarith [hl.1]))
    rw [show (r : ℝ) = 2 * l - h by simp [r]] at hi
    linarith only [hi]

end Unification.OmegaNetworks.Compression.Prices.Motion.K0.Branches
end

/-! A shrinking outer arm is controlled by a larger generic placement. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0.Branches

variable {F : Type} [Field F] {E : Type*} [Field E] (B : Branches E) (H : MotionTree F E)

def outer (l r : ℚ) : Four ℚ := fun i => if i = 3 then l - 2 * r else l

def Y (l : ℚ) := B.rate H 0 (outer l l) / (2 * (l : ℝ))

theorem outer_le {l r : ℚ} (hl : l ≤ 1) (hr : 0 ≤ r) : ∀ i, outer l r i ≤ 1 := by
  intro i
  unfold outer
  split <;> linarith

theorem outer_bound {l : ℚ} (hl : l ∈ Set.Ioc 0 1) :
    B.rate H 0 (outer l l) ≤ 6 * (l : ℝ) := by
  have hh (i j : Fin 4) : diskGap (B.pos i) (B.pos j) l l ≤ 2 * l := by
    have e := gap_bound hl.1.le hl.1.le zero_le_one
      ((le_min (B.integral i) (B.integral j)).trans ((val E).map_sub _ _))
    linarith
  have h : diskGap (B.pos 2) 0 l (-l) ≤ 2 * l := by
    have hv : ((-l : ℚ) : WithTop ℚ) ≤ val E (B.pos 2 - 0) := by
      rw [sub_zero]
      exact (WithTop.coe_le_coe.mpr (neg_nonpos.mpr hl.1.le)).trans (B.integral _)
    have := gap_bound (by linarith [hl.1] : -l ≤ l) le_rfl (by linarith [hl.1]) hv
    linarith
  have hp := H.path (B.pts 0) (outer l l) (outer_le hl.2 hl.1.le) 0 1 2 3 (by decide)
  change B.rate H 0 (outer l l) ≤
    (diskGap (B.pos 0) (B.pos 1) l l + diskGap (B.pos 1) (B.pos 2) l l +
      diskGap (B.pos 2) 0 l (l - 2 * l) : ℚ) at hp
  rw [show l - 2 * l = -l by ring] at hp
  exact hp.trans (by exact_mod_cast (show _ ≤ 6 * l by linarith only [hh 0 1, hh 1 2, h]))

theorem outer_merge {l : ℚ} (hl : l ∈ Set.Ioc 0 1) (u : K0 E) (hu : 0 ≤ val E u) :
    B.rate H (t (-l) * u) (outer l l) ≤ B.rate H 0 (outer l l) := by
  apply H.same _ _ _ (outer_le hl.2 hl.1.le)
  intro i
  by_cases hi : i = 3
  · simpa only [pts, outer, ite_eq_left hi, sub_zero, show l - 2 * l = -l by ring] using scaled_le (-l) hu
  · simp [pts, hi]

private theorem outer_radial {l L : ℚ} (hl : 0 < l) (h : l < L) (hL : L ≤ 1) :
    B.rate H 0 (outer l l) ≤ (l : ℝ) / L * B.rate H (t (-l)) (outer L l) := by
  have hp := hl.trans h
  have hl' := h.le.trans hL
  have h₁ (i : Fin 4) : diskGap (B.pts 0 i) (B.pts 0 i) 0 (outer l l i) = l := by
    by_cases hi : i = 3
    · rw [outer, ite_eq_left hi, gap_symm, gap_same _ (by linarith) (by linarith)]
      ring
    · rw [outer, ite_eq_right hi, gap_same _ hl.le zero_le_one, sub_zero]
  have hv : val E (0 - t (-l)) = ↑(-l) := by rw [zero_sub, AddValuation.map_neg, val_t]
  have h₂ (i : Fin 4) : diskGap (B.pts 0 i) (B.pts (t (-l)) i) 0 (outer L l i) = L := by
    by_cases hi : i = 3
    · simp only [pts, outer, ite_eq_left hi]
      rw [gap_branch (by linarith) (by linarith) hv]
      ring
    · simp only [pts, outer, ite_eq_right hi, gap_same _ hp.le zero_le_one, sub_zero]
  have h₃ (i : Fin 4) :
      diskGap (B.pts 0 i) (B.pts (t (-l)) i) (outer l l i) (outer L l i) = L - l := by
    by_cases hi : i = 3
    · simp only [pts, outer, ite_eq_left hi]
      rw [gap_branch (by linarith) (by linarith) hv]
      ring
    · simp only [pts, outer, ite_eq_right hi, gap_same _ h.le hl']
  have hch := H.chord (B.pts 0) (B.pts (t (-l))) (B.pts 0) (fun _ => 0) (outer L l) (outer l l)
    (fun _ => zero_le_one) (outer_le hL hl.le) (outer_le hl' hl.le) (l / L)
    (by positivity) ((div_le_one hp).mpr h.le)
    (fun i => by rw [h₁, h₂, div_mul_cancel₀ _ hp.ne'])
    (fun i => by rw [h₃, h₂, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne'])
  have he : H.rate (B.pts 0) (fun _ => 0) = 0 := le_antisymm
    (by simpa [rate] using B.bound H (z := 0) (by simp) (l := 0) le_rfl zero_le_one)
    (H.nonneg _ _ fun _ => zero_le_one)
  simpa only [he, mul_zero, zero_add, Rat.cast_div, rate] using hch

theorem negative_limit {L : ℚ} (hL : L ∈ Set.Ioc 0 1) (δ : ℝ) (hd : 0 < δ) :
    ∃ r : ℚ, 0 < r ∧ ∀ l ∈ Set.Ioc 0 r, B.Y H l ≤ B.X H L + δ := by
  have hpos : (0 : ℝ) < L := Rat.cast_pos.mpr hL.1
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min hpos (by positivity : (0 : ℝ) < L * δ / 3))
  refine ⟨r, Rat.cast_pos.mp hr, fun l hl => ?_⟩
  have he := (Rat.cast_le.mpr hl.2 : (l : ℝ) ≤ r).trans_lt hr'
  have h : l < L := Rat.cast_lt.mp (he.trans_le (min_le_left _ _))
  have hs : (l : ℝ) < L * δ / 3 := he.trans_le (min_le_right _ _)
  have hp : (0 : ℝ) < l := Rat.cast_pos.mpr hl.1
  obtain ⟨u, v, hu, hv, hb⟩ := B.ray H (a := 0) (r := -l) hl.1 (sub_pos.mpr h)
    (outer L l) (fun _ => L) (outer L L) (outer_le hL.2 hl.1.le) (fun _ => hL.2)
    (outer_le hL.2 hL.1.le) (fun i => by unfold outer; split <;> ring) (v := 1) (by simp)
  simp only [zero_add, mul_one, neg_add_cancel, t_zero, one_mul, show -l - (L - l) = -L by ring,
    Rat.cast_sub, add_sub_cancel] at hb
  have hi := B.le_generic H hL.1.le hL.2 hu
  have hj := (B.outer_merge H hL v hv).trans (B.outer_bound H hL)
  have hx : 0 ≤ B.generic H L := (B.rate_nonneg H _ _ (fun _ => hL.2)).trans hi
  have hu' := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr (Rat.cast_le.mpr h.le : (l : ℝ) ≤ L))
  have hv' := mul_le_mul_of_nonneg_left hj hp.le
  have hm : B.rate H (t (-l)) (outer L l) ≤ B.generic H L + 6 * l := by
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [hb, hu', hv', mul_nonneg hp.le hx]
  have hb' := (B.outer_radial H hl.1 h hL.2).trans
    (mul_le_mul_of_nonneg_left hm (div_nonneg hp.le hpos.le))
  rw [B.generic_eq H hL.1] at hb'
  unfold Y
  rw [div_le_iff₀ (by positivity)]
  refine hb'.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hs.le hp.le]

end Unification.OmegaNetworks.Compression.Prices.Motion.K0.Branches
end

/-! Applying the submean test on the collision, unused, and outer arms. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

variable {F : Type} [Field F] {E : Type*} [Field E]

namespace Branches

variable (B : Branches E) (H : MotionTree F E)

private def lengths (l : ℚ) : Option (Fin 4) → ℚ
  | none => l
  | some j => if j = 3 then l else 2 * l

private def depths (l : ℚ) : Option (Fin 4) → Four ℚ
  | none => outer l l
  | some j => if j = 3 then fun _ => 3 * l / 2 else depth j l (2 * l)

private theorem weights {l : ℚ} (hl : 0 < l) (i : Fin 4) :
    ∑ j, (depths l j i - l) / lengths l j = 0 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [depths, lengths, depth, outer] <;> field_simp <;> ring

private theorem scalar_star {l a b c d e f : ℝ} (hl : 0 < l)
    (h : 0 ≤ (b - a) / l + ((c - a) / (2 * l) + (d - a) / (2 * l) + (e - a) / (2 * l) + (f - a) / l)) :
    7 * a ≤ 2 * b + c + d + e + 2 * f := by
  field_simp at h
  linarith only [h]

theorem five_arms {l : ℚ} (hl : l ∈ Set.Ioc 0 (1 / 2)) :
    7 * B.X H l ≤ 3 + 2 * B.Y H l + 3 * B.X H (3 * l / 2) := by
  have hl' : l ∈ Set.Ioc 0 1 := ⟨hl.1, by linarith [hl.2]⟩
  have hL : 3 * l / 2 ∈ Set.Ioc 0 1 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hp : (0 : ℝ) < l := Rat.cast_pos.mpr hl.1
  have hr : ∀ j, 0 < lengths l j := by
    rintro (_|j)
    · exact hl.1
    · simp only [lengths]
      split <;> linarith [hl.1]
  have hk : ∀ j i, depths l j i ≤ 1 := by
    rintro (_|j) i
    · exact outer_le hl'.2 hl.1.le _
    · simp only [depths]
      split
      · exact hL.2
      · exact depth_le _ hl.2 ⟨by linarith [hl.1], le_rfl⟩ _
  have h : B.generic H l ≤ (2 * B.rate H 0 (outer l l) + 6 * l + 2 * B.generic H (3 * l / 2)) / 7 := by
    apply B.generic_le H
    intro v hv
    obtain ⟨u, hu, he⟩ := B.star H 0 1 B.pos B.integral B.separate (lengths l) hr
      (fun _ => l) (depths l) (fun _ => hl'.2) hk (weights hl.1) v hv
    simp only [Fintype.sum_option, Fin.sum_univ_four, one_mul, zero_add,
      armEnd, lengths, depths, Fin.reduceEq, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat] at he
    have h₀ := B.merged H 0 (by decide) hl _ (hu (some 0))
    have h₁ := B.merged H 1 (by decide) hl _ (hu (some 1))
    have h₂ := B.merged H 2 (by decide) hl _ (hu (some 2))
    have h₃ := B.le_generic H hL.1.le hL.2
      ((le_min (B.integral 3) (scaled_pos hl.1 (hu (some 3))).le).trans ((val E).map_add _ _))
    have h₄ := B.outer_merge H hl' _ (hu none)
    linarith only [scalar_star hp he, h₀, h₁, h₂, h₃, h₄]
  rw [B.generic_eq H hl.1, B.generic_eq H hL.1,
    show B.rate H 0 (outer l l) = 2 * (l : ℝ) * B.Y H l by unfold Y; rw [mul_div_cancel₀ _ (by positivity)]] at h
  push_cast at h
  exact le_of_mul_le_mul_left (by linarith only [h]) hp

/-- The common label near the branch point has normalized price at most
three halves in the limit. An infimum avoids any derivative assumptions. -/
theorem small_X {ε : ℝ} (hε : 0 < ε) :
    ∃ l ∈ Set.Ioc 0 (1 / 2 : ℚ), B.X H l ≤ 3 / 2 + ε := by
  by_contra! lower
  let S := B.X H '' Set.Ioc 0 (1 / 2 : ℚ)
  have hs : S.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hb : 3 / 2 + ε ∈ lowerBounds S := by
    rintro _ ⟨l, hl, rfl⟩
    exact (lower l hl).le
  have he := le_csInf hs hb
  obtain ⟨_, ⟨t, ht, rfl⟩, hsmall⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S + ε / 4 by linarith)
  have ht' : t ∈ Set.Ioc 0 (1 : ℚ) := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨r, hr, hr'⟩ := B.negative_limit H ht' (ε / 4) (by positivity)
  let l := min (t / 3) r
  have hl : 0 < l := lt_min (by linarith [ht.1]) hr
  have hu : l ≤ t / 3 := min_le_left _ _
  have hlt : l ∈ Set.Ioc 0 (1 / 2 : ℚ) := ⟨hl, by linarith [ht.2]⟩
  have hi : sInf S ≤ B.X H l := csInf_le ⟨_, hb⟩ ⟨l, hlt, rfl⟩
  have hy := hr' l ⟨hl, min_le_right _ _⟩
  have hx := B.monotone_X H (show 3 * l / 2 ∈ Set.Ioc 0 (1 : ℚ) by constructor <;> linarith [ht.2]) ht'
    (show 3 * l / 2 ≤ t by linarith)
  linarith only [B.five_arms H hlt, hy, hx, hi, he, hsmall, hε]

end Branches

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end
