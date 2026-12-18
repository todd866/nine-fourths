-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMinimum
import Unification.OmegaNetworks.PriceHull
import Unification.OmegaNetworks.PriceClasses
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Order.Archimedean.Real.Basic

section
/-!
# Dilation and the two one-coordinate slopes

Vary one width forward and the other backward by reciprocal factors.
Homogeneity gives the exact difference of the two log-prices. Taking
the limit in rational lower bounds on the increments needs no
differentiability of the two-width profile.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Filter
open scoped Topology

private theorem log_growth {x y p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h : r ≤ Real.exp (y / p) - Real.exp (x / p)) :
    p * r / (Real.exp (x / p) + r) ≤ y - x ∧ p * r / Real.exp (y / p) ≤ y - x := by
  let a := Real.exp (x / p)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < a + r := by positivity
  have hc : a + r ≤ Real.exp (y / p) := by unfold a; linarith
  have hd := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', show Real.log a = x / p from Real.log_exp _] at hd
  have he := Real.log_le_log hb hc
  rw [Real.log_exp] at he
  have heq : a / (a + r) - 1 = -r / (a + r) := by field_simp; ring
  rw [heq, neg_div] at hd
  have hlo : p * r / (a + r) ≤ y - x := by
    rw [mul_div_assoc, mul_comm, ← le_div_iff₀ hp, sub_div]
    linarith
  exact ⟨hlo, (div_le_div_of_nonneg_left (by positivity) hb hc).trans hlo⟩

theorem pair_growth (P : ℝ → ℝ → ℝ) {x y a b L M D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hM : 0 < M) (hD : 0 ≤ D)
    (hscale : ∀ u : ℝ, 1 < u → P x (u * y) = P (x / u) y + D * Real.log u)
    (h₁ : ∀ t, y ≤ t → L * (t - y) ≤ Real.exp (P x t / a) - Real.exp (P x y / a))
    (h₂ : ∀ s, 0 < s → s ≤ x → M * (x - s) ≤ Real.exp (P x y / b) - Real.exp (P s y / b)) :
    a * y * (L / Real.exp (P x y / a)) + b * x * (M / Real.exp (P x y / b)) ≤ D := by
  let F (t : ℝ) := a * y * L / (Real.exp (P x y / a) + L * t * y) +
    b * x * M / ((1 + t) * Real.exp (P x y / b))
  have hbound (t : ℝ) (ht : 0 < t) : F t ≤ D := by
    have hu : 1 < 1 + t := by linarith
    have hx' : x / (1 + t) ≤ x := div_le_self hx.le hu.le
    have hy' : y ≤ (1 + t) * y := le_mul_of_one_le_left hy.le hu.le
    have hl := (log_growth ha (mul_nonneg hL.le (sub_nonneg.mpr hy')) (h₁ _ hy')).1
    have hr := (log_growth hb (mul_nonneg hM.le (sub_nonneg.mpr hx'))
      (h₂ _ (by positivity) hx')).2
    rw [show L * ((1 + t) * y - y) = L * t * y by ring, hscale (1 + t) hu] at hl
    have hh : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t)]
    apply le_of_mul_le_mul_right _ ht
    calc
      F t * t = a * (L * t * y) / (Real.exp (P x y / a) + L * t * y) +
          b * (M * (x - x / (1 + t))) / Real.exp (P x y / b) := by
        unfold F
        rw [show x - x / (1 + t) = x * t / (1 + t) by field_simp; ring]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ D * Real.log (1 + t) := by linarith only [hl, hr]
      _ ≤ D * t := mul_le_mul_of_nonneg_left hh hD
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := positivity)
  have hh : F 0 ≤ D := le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0))
    (Filter.Eventually.mono self_mem_nhdsWithin hbound)
  simpa [F, mul_div_assoc] using hh

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-!
# A continuum profile from integer dilations

Approximate each ray from below by a common rescaling of a lattice
point. Integer dilation makes every such lower bound valid eventually.
Slightly enlarging the target widths bounds arbitrary approximations
from above.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

structure Scaling (M : (ι → ℕ) → ℝ) : Prop where
  nonneg : ∀ L, 0 ≤ M L
  mono : Monotone M
  bound : ∀ L, M L ≤ ∑ i, (L i : ℝ)
  dilate : ∀ (k : ℕ) L, (k : ℝ) * M L ≤ M (fun i => k * L i)

private def candidates (M : (ι → ℕ) → ℝ) (t : ι → ℝ) : Set ℝ :=
  {v | ∃ L : ι → ℕ, ∃ c : ℝ, 0 < c ∧ (∀ i, c * L i < t i) ∧ v = c * M L}

def scale (M : (ι → ℕ) → ℝ) (t : ι → ℝ) := sSup (candidates M t)

namespace Scaling

variable {M : (ι → ℕ) → ℝ} (h : Scaling M) {t u : ι → ℝ} {c : ℝ}

omit [Fintype ι] in
private theorem inhabited (ht : ∀ i, 0 < t i) : (candidates M t).Nonempty :=
  ⟨1 * M 0, 0, 1, zero_lt_one, by simpa using ht, rfl⟩

include h

private theorem upper : ∑ i, t i ∈ upperBounds (candidates M t) := by
  rintro _ ⟨L, c, hc, hL, rfl⟩
  calc
    _ ≤ c * ∑ i, (L i : ℝ) := mul_le_mul_of_nonneg_left (h.bound L) hc.le
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => (hL i).le)

theorem scale_bound (ht : ∀ i, 0 < t i) : scale M t ≤ ∑ i, t i :=
  csSup_le (inhabited ht) h.upper

theorem le_scale {L : ι → ℕ} (hc : 0 < c) (hL : ∀ i, c * L i < t i) : c * M L ≤ scale M t :=
  le_csSup ⟨_, h.upper⟩ ⟨L, c, hc, hL, rfl⟩

theorem scale_pos (ht : ∀ i, 0 < t i) {L : ι → ℕ} (hL : 0 < M L) : 0 < scale M t := by
  have he : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c * L i < t i := by
    apply eventually_all.mpr
    intro i
    have hd : Tendsto (fun c : ℝ => c * L i) (𝓝[>] 0) (𝓝 0) := by
      have h₀ : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h₀.mul_const (L i : ℝ)
    exact hd.eventually_lt_const (ht i)
  obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
  exact (mul_pos hc' hL).trans_le (h.le_scale hc' hc)

theorem scale_smul (ht : ∀ i, 0 < t i) (hc : 0 < c) : scale M (c • t) = c * scale M t := by
  have hu : ∀ i, 0 < (c • t) i := fun i => mul_pos hc (ht i)
  apply le_antisymm
  · apply csSup_le (inhabited hu)
    rintro _ ⟨L, a, ha, hL, rfl⟩
    have he : ∀ i, (a / c) * L i < t i := by
      intro i
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm (t i)]
      exact hL i
    have hh := h.le_scale (div_pos ha hc) he
    rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (scale M t)] at hh
  · rw [mul_comm, ← le_div_iff₀ hc]
    apply csSup_le (inhabited ht)
    rintro _ ⟨L, a, ha, hL, rfl⟩
    rw [le_div_iff₀ hc, mul_comm _ c, ← mul_assoc]
    apply h.le_scale (mul_pos hc ha)
    intro i
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (hL i) hc

private theorem enlarge (ht : ∀ i, 0 < t i) {b : ℝ} (hb : scale M t < b) :
    ∃ u : ι → ℝ, (∀ i, t i < u i) ∧ scale M u < b := by
  have he : ∀ᶠ c in 𝓝[>] (1 : ℝ), c * scale M t < b :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).eventually_lt_const (by simpa using hb)
  obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨c • t, fun i => lt_mul_of_one_lt_left (ht i) hc', ?_⟩
  rwa [h.scale_smul ht (zero_lt_one.trans hc')]

theorem limit (ht : ∀ i, 0 < t i) {α : Type*} {l : Filter α} {N : α → ℝ}
    (hN : Tendsto N l atTop) {L : α → ι → ℕ}
    (hL : ∀ i, Tendsto (fun n => (L n i : ℝ) / N n) l (𝓝 (t i))) :
    Tendsto (fun n => M (L n) / N n) l (𝓝 (scale M t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨W, c, hc, hW, rfl⟩, ha'⟩ := exists_lt_of_lt_csSup (inhabited ht) ha
    let k n := ⌈c * N n⌉₊
    have hk : Tendsto (fun n => (k n : ℝ) / N n) l (𝓝 c) :=
      (tendsto_nat_ceil_mul_div_atTop hc.le).comp hN
    have he : ∀ᶠ n in l, ∀ i, (k n : ℝ) / N n * W i < L n i / N n :=
      eventually_all.mpr (fun i => (hk.mul_const _).eventually_lt (hL i) (hW i))
    filter_upwards [hN.eventually_gt_atTop 0, he] with n hn he
    have hw : (fun i => k n * W i) ≤ L n := by
      intro i
      specialize he i
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn] at he
      exact_mod_cast he.le
    refine ha'.trans_le ((le_div_iff₀ hn).mpr ?_)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (h.nonneg W)).trans
      ((h.dilate _ _).trans (h.mono hw))
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := h.enlarge ht hb
    have he := eventually_all.mpr (fun i => (hL i).eventually_lt_const (hu i))
    filter_upwards [hN.eventually_gt_atTop 0, he] with n hn he
    refine lt_of_le_of_lt ?_ hu'
    rw [div_eq_inv_mul]
    apply h.le_scale (inv_pos.mpr hn)
    simpa only [← div_eq_inv_mul] using he

end Scaling
end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-!
# Common slope of two coupled rows

Taking the supremum of a two-width quotient gives the common limiting
slope. A single tripling beyond the widths under test bounds that
quotient by every earlier secant, even at unequal widths.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Set

structure Curve (f g : ℝ → ℝ) (a : ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  concave : ConcaveOn ℝ (Ioi 0) f
  trip : ∀ x, 0 < x → 2 * f x + g x ≤ f (3 * x + a)

variable {f g : ℝ → ℝ} {a L x y z s t N : ℝ}

private theorem Curve.advance (h : Curve f g a) (ha : 0 < a) (hs : 0 < s) (ht : s < t)
    (hN : t ≤ N) (hL : L * (2 * N + a) = f N + g N) : L * (t - s) ≤ f t - f s := by
  have hN' : 0 < N := (hs.trans ht).trans_le hN
  have hz : N < 3 * N + a := by linarith
  have lo : L ≤ (f (3 * N + a) - f N) / (3 * N + a - N) :=
    (le_div_iff₀ (sub_pos.mpr hz)).2 (by linarith [h.trip N hN'])
  apply (le_div_iff₀ (sub_pos.mpr ht)).mp
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact lo.trans (h.concave.slope_anti_adjacent hs (hs.trans (ht.trans hz)) ht hz)
  · exact lo.trans ((h.concave.slope_anti_adjacent (hs.trans ht) (hN'.trans hz) hN hz).trans
      (h.concave.slope_anti_adjacent hs hN' ht hN))

private def ratios (f g : ℝ → ℝ) (a : ℝ) : Set ℝ :=
  {v | ∃ y z : ℝ, 0 < y ∧ 0 < z ∧ v = (f y + g z) / (y + z + a)}

def common (f g : ℝ → ℝ) (a : ℝ) := sSup (ratios f g a)

theorem common_comm (f g : ℝ → ℝ) (a : ℝ) : common f g a = common g f a := by
  unfold common
  congr 1
  ext v
  constructor <;> rintro ⟨y, z, hy, hz, rfl⟩ <;> exact ⟨z, y, hz, hy, by ring⟩

private theorem upper (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hs : 0 < s) (ht : s < t) : (f t - f s) / (t - s) ∈ upperBounds (ratios f g a) := by
  rintro _ ⟨y, z, hy, hz, rfl⟩
  let N := t + y + z
  have hN : 0 < N := by unfold N; linarith
  let L := (f N + g N) / (2 * N + a)
  have he : L * (2 * N + a) = f N + g N := div_mul_cancel₀ _ (by positivity)
  have h₁ := hf.advance ha hy (by unfold N; linarith : y < N) le_rfl he
  have h₂ := hg.advance ha hz (by unfold N; linarith : z < N) le_rfl (he.trans (add_comm _ _))
  have h₃ := hf.advance ha hs ht (by unfold N; linarith : t ≤ N) he
  refine le_trans ?_ ((le_div_iff₀ (sub_pos.mpr ht)).mpr h₃)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h₁, h₂, he])

theorem common_bound (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hy : 0 < y) (hz : 0 < z) : f y + g z ≤ common f g a * (y + z + a) := by
  apply (div_le_iff₀ (by positivity)).mp
  exact le_csSup ⟨_, upper ha hf hg zero_lt_one (by norm_num : (1 : ℝ) < 2)⟩ ⟨y, z, hy, hz, rfl⟩

theorem common_pos (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) : 0 < common f g a :=
  pos_of_mul_pos_left ((add_pos (hf.pos 1 zero_lt_one) (hg.pos 1 zero_lt_one)).trans_le
    (common_bound ha hf hg zero_lt_one zero_lt_one)) (by positivity)

theorem common_step (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hs : 0 < s) (ht : s ≤ t) : common f g a * (t - s) ≤ f t - f s := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  apply (le_div_iff₀ (sub_pos.mpr ht)).mp
  exact csSup_le ⟨_, 1, 1, zero_lt_one, zero_lt_one, rfl⟩ (upper ha hf hg hs ht)

theorem common_lower (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) (hx : 0 < x) :
    common f g a * x ≤ f x := by
  by_contra! he
  let L := common f g a
  have hL := common_pos ha hf hg
  let s := x - f x / L
  have hs : 0 < s := sub_pos.mpr ((div_lt_iff₀ hL).2 (by linarith))
  have hs' : s ≤ x := sub_le_self _ (div_nonneg (hf.pos _ hx).le hL.le)
  have h := common_step ha hf hg hs hs'
  have hh : L * (x - s) = f x := by unfold s; rw [sub_sub_cancel, mul_div_cancel₀ _ hL.ne']
  rw [hh] at h
  linarith [hf.pos _ hs]

theorem common_upper (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) (hx : 0 < x) :
    f x ≤ common f g a * (x + a) := by
  have he := common_lower ha hg hf hx
  rw [common_comm g f] at he
  linarith only [he, common_bound ha hf hg hx hx]

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

section
/-!
# Matching intercepts at the three critical width pairs

Write each log-price as its first intercept plus a normalized
displacement. The two displacements in each row sum to at most
zero. Across an edge the two displacements sum to at least minus
the scaled defect. A displacement exceeding twice this error would
force the three intercepts to increase strictly around a cycle.
-/

namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Minimum

variable {u c d : Vec} {p : Fin 3 → Fin 3 → ℝ} {ε Δ : ℝ}

private theorem third (i j : Fin 3) (h : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- Price at a critical width pair, shared between its two orders. -/
structure Critical (u c d : Vec) (p : Fin 3 → Fin 3 → ℝ) (Δ : ℝ) : Prop where
  symm : ∀ i j, p i j = p j i
  row : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j + p i k ≤ 2 * c i
  edge : ∀ i j, i ≠ j →
    d i * u j * Real.exp ((c i - p i j) / d i) + d j * u i * Real.exp ((c j - p j i) / d j) ≤
      d i * u j + d j * u i + Δ

private theorem linearize {d u c p : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    d * u + u * (c - p) ≤ d * u * Real.exp ((c - p) / d) := by
  calc
    _ = d * u * ((c - p) / d + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hd.le hu)

private theorem cycle_bound {w : Fin 3 → Fin 3 → ℝ} {c : Vec} {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ i j, i ≠ j → -B ≤ w i j + w j i)
    (hr : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → w i j + w i k ≤ 0)
    (hc : ∀ i j, 0 < w i j → w j i < 0 → c i < c j)
    (i j : Fin 3) (h : i ≠ j) : w i j ≤ 2 * B := by
  by_contra! hh
  obtain ⟨k, hik, hjk⟩ := third i j h
  have h₁ := hr i j k h hik hjk
  have h₂ := he i k hik
  have h₃ := hr k i j hik.symm hjk.symm h
  have h₄ := he k j hjk.symm
  have h₅ := hr j k i hjk h.symm hik.symm
  have e₁ := hc i j (by linarith) (by linarith)
  have e₂ := hc j k (by linarith) (by linarith)
  have e₃ := hc k i (by linarith) (by linarith)
  exact (e₁.trans (e₂.trans e₃)).false

/-- Uniform error at a critical pair. No upper bound on the arm
lengths or distances is needed. -/
theorem Critical.error (h : Critical u c d p Δ) (hd : Positive d) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) (hlo : ∀ i, ε ≤ u i) (hhi : ∀ i, u i ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    -3 * (Δ / ε ^ 2) ≤ p i j - c i ∧ p i j - c i ≤ 2 * (Δ / ε ^ 2) := by
  let w i j := (p i j - c i) / u i
  let B := Δ / ε ^ 2
  have hu i := hε.trans_le (hlo i)
  have hB : 0 ≤ B := by unfold B; positivity
  have heq i j : w i j * u i = p i j - c i := div_mul_cancel₀ _ (hu i).ne'
  have he i j (hij : i ≠ j) : -B ≤ w i j + w j i := by
    have hi := linearize (c := c i) (p := p i j) (hd i) (hu j).le
    have hj := linearize (c := c j) (p := p j i) (hd j) (hu i).le
    have hlow : -Δ ≤ (w i j + w j i) * (u i * u j) := by
      rw [show (w i j + w j i) * (u i * u j) = (w i j * u i) * u j + (w j i * u j) * u i by ring,
        heq, heq]
      linarith only [hi, hj, h.edge i j hij]
    apply le_of_mul_le_mul_right _ (mul_pos (hu i) (hu j))
    refine le_trans ?_ hlow
    have he : ε ^ 2 ≤ u i * u j := by rw [pow_two]; exact mul_le_mul (hlo i) (hlo j) hε.le (hu i).le
    have := mul_le_mul_of_nonneg_left he hB
    rw [show B * ε ^ 2 = Δ from div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hr i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : w i j + w i k ≤ 0 := by
    unfold w
    rw [← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.row i j k hij hik hjk]) (hu i).le
  have hc i j (hi : 0 < w i j) (hj : w j i < 0) : c i < c j := by
    have h₁ := mul_pos hi (hu i)
    have h₂ := mul_neg_of_neg_of_pos hj (hu j)
    rw [heq] at h₁ h₂
    linarith [h.symm i j]
  have h₁ := cycle_bound hB he hr hc i j hij
  have h₂ : -3 * B ≤ w i j := by linarith [cycle_bound hB he hr hc j i hij.symm, he i j hij]
  rw [← heq]
  have h₃ := mul_le_of_le_one_right hB (hhi i)
  constructor
  · exact (by linarith : -3 * B ≤ -3 * B * u i).trans (mul_le_mul_of_nonneg_right h₂ (hu i).le)
  · exact (mul_le_mul_of_nonneg_right h₁ (hu i).le).trans (by linarith : 2 * B * u i ≤ 2 * B)

theorem Critical.intercepts (h : Critical u c d p Δ) (hd : Positive d) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) (hlo : ∀ i, ε ≤ u i) (hhi : ∀ i, u i ≤ 1) (i j : Fin 3) :
    c i - c j ≤ 5 * (Δ / ε ^ 2) := by
  by_cases he : i = j
  · subst j; rw [sub_self]; positivity
  linarith only [(h.error hd hΔ hε hlo hhi he).1, (h.error hd hΔ hε hlo hhi (Ne.symm he)).2,
    h.symm i j]

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-! # Critical estimates from polynomial width profiles -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Minimum

abbrev PairPrices := Fin 3 → Fin 3 → ℝ → ℝ → ℝ

def row (P : PairPrices) (d u : Vec) (i j : Fin 3) (t : ℝ) : ℝ :=
  Real.exp (P i j (u i) t / d i)

structure Family (P : PairPrices) (d u : Vec) (D : ℝ) : Prop where
  symm : ∀ i j x y, P i j x y = P j i y x
  scale : ∀ i j, i ≠ j → ∀ s x y : ℝ, 0 < s → 0 < x → 0 < y →
    P i j (s * x) (s * y) = P i j x y + D * Real.log s
  curve : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Curve (row P d u i j) (row P d u i k) (u i)

/-- Common slope at first width `u i`. -/
def rate (P : PairPrices) (d u : Vec) (i : Fin 3) : ℝ :=
  common (row P d u i (i + 1)) (row P d u i (i + 2)) (u i)

def intercept (P : PairPrices) (d u : Vec) (i : Fin 3) : ℝ :=
  d i * Real.log (rate P d u i)

variable {P : PairPrices} {d u : Vec} {D Δ : ℝ} {i j k : Fin 3}

theorem rate_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rate P d u i = common (row P d u i j) (row P d u i k) (u i) := by
  have he : (i + 1 = j ∧ i + 2 = k) ∨ (i + 1 = k ∧ i + 2 = j) := by omega
  unfold rate
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, common_comm]

theorem Family.rate_pos (h : Family P d u D) (hu : Positive u) (i : Fin 3) :
    0 < rate P d u i :=
  common_pos (hu i) (h.curve i (i + 1) (i + 2) (by omega) (by omega) (by omega))
    (h.curve i (i + 2) (i + 1) (by omega) (by omega) (by omega))

theorem other (_hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_cases he : i + 1 = j
  · exact ⟨i + 2, by omega, by omega⟩
  · exact ⟨i + 1, by omega, Ne.symm he⟩

theorem Family.step (h : Family P d u D) (hu : Positive u) (hij : i ≠ j)
    {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    rate P d u i * (y - x) ≤ row P d u i j y - row P d u i j x := by
  obtain ⟨k, hik, hjk⟩ := other hij
  rw [rate_eq hij hik hjk]
  exact common_step (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm) hx hy

private theorem log_pair {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.exp (x / u) + Real.exp (y / u) ≤ 2 * v) : x + y ≤ 2 * (u * Real.log v) := by
  have he (z : ℝ) : z / u - Real.log v + 1 ≤ Real.exp (z / u) / v := by
    simpa [Real.exp_sub, Real.exp_log hv] using Real.add_one_le_exp (z / u - Real.log v)
  have hh := add_le_add (he x) (he y)
  rw [← add_div (Real.exp _)] at hh
  have hv' := (div_le_iff₀ hv).mpr h
  have he' : (x + y) / u ≤ 2 * Real.log v := by rw [add_div]; linarith only [hh, hv']
  linarith only [(div_le_iff₀ hu).mp he']

theorem Family.critical (h : Family P d u D) (hu : Positive u) (hd : Positive d)
    (hD : 0 ≤ D) (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i + u j + u k = 2)
    (hg : ∀ i j, i ≠ j → D = d i * u j + d j * u i + Δ) :
    Critical u (intercept P d u) d (fun i j => P i j (u i) (u j)) Δ := by
  refine ⟨fun i j => h.symm _ _ _ _, ?_, ?_⟩
  · intro i j k hij hik hjk
    apply log_pair (hd i) (h.rate_pos hu i)
    have hb := common_bound (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm)
      (hu j) (hu k)
    rw [← rate_eq hij hik hjk, hs j k i hjk hij.symm hik.symm, mul_comm] at hb
    exact hb
  · intro i j hij
    have he (i j : Fin 3) :
        Real.exp ((intercept P d u i - P i j (u i) (u j)) / d i) =
          rate P d u i / Real.exp (P i j (u i) (u j) / d i) := by
      rw [intercept, sub_div, mul_div_cancel_left₀ _ (hd i).ne', Real.exp_sub,
        Real.exp_log (h.rate_pos hu i)]
    rw [he, he, h.symm j i, ← hg i j hij]
    apply pair_growth (P i j) (hu i) (hu j) (hd i) (hd j)
      (h.rate_pos hu i) (h.rate_pos hu j) hD
    · intro t ht
      have he := h.scale i j hij t (u i / t) (u j) (by linarith)
        (div_pos (hu i) (by linarith)) (hu j)
      rwa [mul_div_cancel₀ _ (by linarith : t ≠ 0)] at he
    · intro t ht
      exact h.step hu hij (hu j) ht
    · intro t ht ht'
      have hs := h.step hu hij.symm ht ht'
      simpa only [row, h.symm j i] using hs

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end

/-! # Global two-input envelope and a sector estimate near contact -/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle.Profile
open Minimum

variable {P : PairPrices} {d u : Vec} {D : ℝ} (h : Family P d u D)
  (hu : Positive u) (hd : Positive d) {i j k : Fin 3}

def ratio (P : PairPrices) (d u : Vec) (i j : Fin 3) (y : ℝ) : ℝ :=
  row P d u i j y / rate P d u i

def model (P : PairPrices) (d u : Vec) (D : ℝ) (i : Fin 3) (x y : ℝ) : ℝ :=
  intercept P d u i + (D - d i) * Real.log (x / u i) + d i * Real.log y

include h hu in
theorem Family.ratio_pos (i j) (y : ℝ) : 0 < ratio P d u i j y :=
  div_pos (Real.exp_pos _) (h.rate_pos hu i)

include h hu hd in
theorem Family.ratio_eq (i j) (y : ℝ) :
    ratio P d u i j y = Real.exp ((P i j (u i) y - intercept P d u i) / d i) := by
  rw [intercept, sub_div, mul_div_cancel_left₀ _ (hd i).ne', Real.exp_sub,
    Real.exp_log (h.rate_pos hu i)]
  rfl

include h hu in
theorem Family.ratio_bounds (hij : i ≠ j) {y : ℝ} (hy : 0 < y) :
    y ≤ ratio P d u i j y ∧ ratio P d u i j y ≤ y + u i := by
  obtain ⟨k, hik, hjk⟩ := other hij
  unfold ratio
  rw [le_div_iff₀ (h.rate_pos hu i), div_le_iff₀ (h.rate_pos hu i), rate_eq hij hik hjk]
  have h₁ := h.curve i j k hij hik hjk
  have h₂ := h.curve i k j hik hij hjk.symm
  exact ⟨by rw [mul_comm]; exact common_lower (hu i) h₁ h₂ hy,
    by rw [mul_comm]; exact common_upper (hu i) h₁ h₂ hy⟩

include h hu hd in
theorem Family.price_eq (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    P i j x y = model P d u D i x ((x / u i) * ratio P d u i j (y / (x / u i))) := by
  let t := x / u i
  have ht : 0 < t := div_pos hx (hu i)
  have he := h.scale i j hij t (u i) (y / t) ht (hu i) (div_pos hy ht)
  rw [show t * u i = x from div_mul_cancel₀ _ (hu i).ne', mul_div_cancel₀ _ ht.ne'] at he
  rw [he, model, Real.log_mul ht.ne' (h.ratio_pos hu i j _).ne',
    h.ratio_eq hu hd, Real.log_exp, mul_add, mul_div_cancel₀ _ (hd i).ne']
  unfold t
  ring

private theorem model_mono (hp : 0 ≤ d i) {x s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    model P d u D i x s ≤ model P d u D i x t := by
  unfold model
  gcongr

include h hu hd in
theorem Family.envelope (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    model P d u D i x y ≤ P i j x y ∧ P i j x y ≤ model P d u D i x (y + x) := by
  rw [h.price_eq hu hd hij hx hy]
  let t := x / u i
  have ht : 0 < t := div_pos hx (hu i)
  obtain ⟨hl, hr⟩ := h.ratio_bounds hu hij (div_pos hy ht)
  have he : t * (y / t) = y := mul_div_cancel₀ _ ht.ne'
  have he' : t * u i = x := div_mul_cancel₀ _ (hu i).ne'
  have hlo := mul_le_mul_of_nonneg_left hl ht.le
  have hhi := mul_le_mul_of_nonneg_left hr ht.le
  rw [he] at hlo
  rw [mul_add, he, he'] at hhi
  exact ⟨model_mono (hd i).le hy hlo, model_mono (hd i).le (hy.trans_le hlo) hhi⟩

end Unification.OmegaNetworks.Circuit.Rectangle.Profile
end
