-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PricePeaks

/-!
# Uniqueness at the minimum radius under squared-distance comparison

If wire distances satisfy the comparison inequality, two feasible
sites at minimum radius have distance zero. This identifies joint
assignments and makes the price at a maximizing translation independent
of the choice of assignment.
-/

namespace Unification.OmegaNetworks.Compression.Spectral.Tensor
variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

/-- Two sharp distance bounds for a geodesic position at parameter t. -/
def Between (f : Tensor K S →+* ℝ) (a x b : S) (t : ℝ) : Prop :=
  dist f a x = t * dist f a b ∧ dist f x b = (1 - t) * dist f a b

theorem between_of_le (f : Tensor K S →+* ℝ) (hf : Monotone f) {a x b : S} {t : ℝ}
    (ha : dist f a x ≤ t * dist f a b) (hb : dist f x b ≤ (1 - t) * dist f a b) :
    Between f a x b t := by
  have h := dist_triangle f hf a x b
  constructor <;> linarith

end Unification.OmegaNetworks.Compression.Spectral.Tensor

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing
open Spectral Tensor

abbrev Fraction := ↥(Set.Icc (0 : ℝ) 1)

def SpectralComparison (K : Type) [Field K] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : Tensor K S →+* ℝ),
    Monotone f → ∀ (a m b : S) (u : Fraction), Between f a m b u →
      ∀ z : S, Tensor.dist f m z ^ 2 ≤ (1 - u.val) * Tensor.dist f a z ^ 2 +
        u.val * Tensor.dist f b z ^ 2 - u.val * (1 - u.val) * Tensor.dist f a b ^ 2

end Unification.OmegaNetworks.Compression.Routing
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Assignment
open ITensor Spectral Routing

variable {F K S U V W : Type} [Field F] [Field K] [Algebra F K] {O : Subring K}
  [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {f : ITensor O S →+* ℝ}

variable (hO : constants F K ≤ O)

private def fold (g : Assignment f U) (a : U) : Assignment g.val Unit where
  val := g.val.comp (group (Sum.elim id (fun _ : Unit => Sum.inr a)) (fun b => ⟨.inl b, rfl⟩))
  mono := g.mono.comp (group_mono _ _)
  old B := congrArg g.val (group_pad _ _ (fun _ => rfl) B)

private theorem fold_apply (g : Assignment f U) (a : U) (B : ITensor O (S ⊕ Unit)) :
    (fold g a).val (place (Sum.map Sum.inl id) B) = (g.atSite a).val B := by
  let e : (S ⊕ U) ⊕ Unit → S ⊕ U := Sum.elim id (fun _ => Sum.inr a)
  change g.val (place e (place (Sum.map Sum.inl id) B)) = _
  rw [← place_comp, show e ∘ Sum.map Sum.inl id = Sum.map id (fun _ => a) by funext i; cases i <;> rfl]
  rfl

/-- All evaluated tensors interpolate from above. Radii satisfy the
squared-distance comparison with its strict convexity term. -/
theorem segment (hc : SpectralComparison F) (g : Assignment f U) (o : S) (a b : U) (t : Fraction) :
    ∃ p : Assignment f Unit,
      (∀ B, p.val B ≤ (g.atSite a).val B ^ (1 - t.val) * (g.atSite b).val B ^ t.val) ∧
      radius hO o p ^ 2 ≤ (1 - t.val) * radius hO o (g.atSite a) ^ 2 + t.val * radius hO o (g.atSite b) ^ 2 -
        t.val * (1 - t.val) * dist hO g (.inr a) (.inr b) ^ 2 := by
  let A := fold g a
  let B := fold g b
  obtain ⟨p, hp, ep, hu⟩ := (extensionData g.val g.mono).interpolate B.val A.val B.mono A.mono
    B.old A.old t.2.1 t.2.2
  let k : Assignment g.val Unit := ⟨p, hp, ep⟩
  have hdist (i j : S ⊕ U) : dist hO k (.inl i) (.inl j) = dist hO g i j := by
    unfold dist Tensor.dist
    change Real.log (p (wire hO (.inl i) (.inl j) 2)) / _ = _
    rw [← place_wire hO Sum.inl, place_inl, ep]
    rfl
  have ev (i : S ⊕ U) (c : U) :
      (fold g c).val (wire hO (.inl i) (.inr ()) 2) = g.val (wire hO i (.inr c) 2) := by
    change g.val (place _ (wire hO _ _ _)) = _
    rw [place_wire]
    rfl
  have hd (i : S ⊕ U) : dist hO k (.inl i) (.inr ()) ≤
      (1 - t.val) * dist hO g i (.inr a) + t.val * dist hO g i (.inr b) := by
    have h := hu (wire hO (.inl i) (.inr ()) 2)
    change k.val _ ≤ (fold g b).val _ ^ _ * (fold g a).val _ ^ _ at h
    rw [ev, ev, price_wire, price_wire, price_wire] at h
    have hz : 0 < (2 : ℝ) := by norm_num
    rw [← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le, ← Real.rpow_add hz] at h
    linarith only [(Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h]
  have hm : Tensor.Between (k.point hO) (.inl (.inr a)) (.inr ()) (.inl (.inr b)) t := by
    apply Tensor.between_of_le _ (k.point_mono hO)
    · change dist hO k _ _ ≤ _ * dist hO k _ _
      simpa [hdist, dist_self] using hd (.inr a)
    · rw [Tensor.dist_comm _ (Sum.inr ())]
      change dist hO k _ _ ≤ _ * dist hO k _ _
      have e : dist hO g (.inr b) (.inr a) = dist hO g (.inr a) (.inr b) := Tensor.dist_comm _ _ _
      simpa [hdist, dist_self, e] using hd (.inr b)
  let P := (g.chain k).pull Sum.inr
  refine ⟨P, ?_, ?_⟩
  · intro X
    rw [show P.val X = k.val _ from g.chain_right k X]
    exact (hu _).trans_eq (by rw [mul_comm, fold_apply, fold_apply])
  · have hx : radius hO o P = dist hO k (.inl (.inl o)) (.inr ()) := by
      unfold radius dist Tensor.dist
      change Real.log (P.val (wire hO (.inl o) (.inr ()) 2)) / _ = _
      rw [show P.val _ = k.val _ from g.chain_right k _, place_wire]
      rfl
    have h := hc _ _ (k.point_mono hO) _ _ _ _ hm (.inl (.inl o))
    simp only [Tensor.dist_comm _ _ (Sum.inl (Sum.inl o))] at h
    rw [hx, radius_atSite, radius_atSite, ← hdist, ← hdist, ← hdist]
    exact h

end Unification.OmegaNetworks.Compression.Valued.Assignment
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Assignment
open ITensor Spectral Routing

variable {F K S U V : Type} [Field F] [Field K] [Algebra F K] {O : Subring K}
  [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
  [Fintype V] [DecidableEq V] {f : ITensor O S →+* ℝ}

variable (hO : constants F K ≤ O) (o : S) {I : Type*}

theorem mix_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ c) (k : b ≤ c)
    (t : Fraction) : a ^ (1 - t.val) * b ^ t.val ≤ c := by
  have hc := ha.trans h
  have ht := sub_nonneg.mpr t.2.2
  calc
    _ ≤ c ^ (1 - t.val) * c ^ t.val :=
      mul_le_mul (Real.rpow_le_rpow ha h ht) (Real.rpow_le_rpow hb k t.2.1)
        (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _)
    _ = c := by rw [← Real.rpow_add_of_nonneg hc ht t.2.1, sub_add_cancel, Real.rpow_one]

theorem pin_unique (hc : SpectralComparison F) (g : Assignment f U)
    {A : I → ITensor O (S ⊕ Unit)} {p : I → ℝ} {r : ℝ}
    (hlo : ∀ h : Assignment f Unit, h.Supports A p → r ≤ radius hO o h)
    {x y : U} (hx : (g.atSite x).Supports (pinned hO o A) (bounds p r))
    (hy : (g.atSite y).Supports (pinned hO o A) (bounds p r)) :
    dist hO g (.inr x) (.inr y) = 0 := by
  obtain ⟨hx, hr⟩ := (pinned_iff _ _ _ _ _ _).mp hx
  obtain ⟨hy, hr'⟩ := (pinned_iff _ _ _ _ _ _).mp hy
  let t : Fraction := ⟨1 / 2, by norm_num⟩
  obtain ⟨k, hk, hd⟩ := segment hO hc g o x y t
  have hb := hlo k fun i => (hk _).trans (mix_le ((g.atSite x).nonneg _) ((g.atSite y).nonneg _)
    (hx i) (hy i) t)
  rw [le_antisymm hr (hlo _ hx), le_antisymm hr' (hlo _ hy)] at hd
  have hz : 0 ≤ r := (dist_nonneg hO (g.atSite x) _ _).trans hr
  have hw := pow_le_pow_left₀ hz hb 2
  dsimp only [t] at hd
  nlinarith only [hd, hw]

theorem pins_equal (hc : SpectralComparison F) {g h : Assignment f U}
    {A : U → I → ITensor O (S ⊕ Unit)} {p : I → ℝ} {r : ℝ}
    (hlo : ∀ i (h : Assignment f Unit), h.Supports (A i) p → r ≤ radius hO o h)
    (hg : ∀ i, (g.atSite i).Supports (pinned hO o (A i)) (bounds p r))
    (hh : ∀ i, (h.atSite i).Supports (pinned hO o (A i)) (bounds p r)) : g = h := by
  have cmp (g h : Assignment f U)
      (hg : ∀ i, (g.atSite i).Supports (pinned hO o (A i)) (bounds p r))
      (hh : ∀ i, (h.atSite i).Supports (pinned hO o (A i)) (bounds p r)) :
      ∀ B, g.val B ≤ h.val B := by
    obtain ⟨k, hl, hr⟩ := g.combine h
    have e : k.pull Sum.inl = k.pull Sum.inr := by
      apply pull_eq hO
      intro i
      apply pin_unique hO o hc k (hlo i)
      · rw [← k.pull_atSite Sum.inl, ext hl]
        exact hg i
      · rw [← k.pull_atSite Sum.inr]
        exact fun j => (hr _).trans (hh i j)
    rw [← ext hl, e]
    exact hr
  exact ext fun B => le_antisymm (cmp g h hg hh B) (cmp h g hh hg B)

end Unification.OmegaNetworks.Compression.Valued.Assignment
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral ITensor Prices Motion K0 Assignment Filter Routing

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (H : Problem F E S I) (hc : SpectralComparison F)
include hc

theorem joint_unique {z : U → K0 E} (hz : ∀ i, H.minimal (z i))
    {g k : Assignment H.f U} (hg : H.Joint z g) (hk : H.Joint z k) : g = k :=
  pins_equal H.inc H.o hc hz hg hk

variable [Fintype I] [Countable F] [Uncountable E]

theorem price_eq (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) {x : K0 E} (hx : x ∈ RingOf E)
    (hp : H.Peak z x) (g : Assignment H.f U) (hg : H.Joint (translate z x) g) :
    H.price z = g.point H.inc := by
  obtain ⟨h, hh, hb⟩ := H.price_controls z hz hx
  rw [H.joint_unique hc hp.1 hh hg] at hb
  obtain ⟨y, hy, hyp, hm⟩ := H.model_peak z hz
  obtain ⟨k, hk, he⟩ := H.controls hp g hg hy
  rw [H.joint_unique hc hyp.1 hk hm] at he
  exact RingHom.ext fun A => le_antisymm (he A) (hb A)

theorem price_pull [Fintype V] [DecidableEq V]
    (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) (e : V → U) (A : Tensor F (S ⊕ V)) :
    H.price (z ∘ e) A = H.price z (Tensor.place (Sum.map id e) A) := by
  have := cocountable_neBot E
  have hy (i) : (z ∘ e) i ∈ RingOf E := hz _
  obtain ⟨c, h₁, h₂⟩ := ((H.generic_peak z hz).and (H.generic_peak _ hy)).exists
  obtain ⟨g, hg, _⟩ := H.price_controls z hz (C_mem c)
  rw [H.price_eq hc z hz _ h₁ g hg, H.price_eq hc (z ∘ e) hy _ h₂ (g.pull e) (H.joint_pull hg e)]
  · exact congrArg g.val (place_fromBase H.inc _ A)
  all_goals exact C_mem _

theorem price_shift (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) {x : K0 E} (hx : x ∈ RingOf E) :
    H.price (translate z x) = H.price z := by
  have hh i : translate z x i ∈ RingOf E := (RingOf E).add_mem (hz i) hx
  obtain ⟨c, hmem, hp, hg⟩ := H.model_peak z hz
  have he (y : K0 E) : translate (translate z x) y = translate z (x + y) := by
    funext i; exact add_assoc _ _ _
  have he' : translate (translate z x) (c - x) = translate z c := by rw [he, add_sub_cancel]
  refine H.price_eq hc _ hh ((RingOf E).sub_mem hmem hx) ?_ _ (by rw [he']; exact hg)
  unfold Peak
  rw [he']
  exact ⟨hp.1, fun w y hy => by rw [he]; exact hp.2 w _ ((RingOf E).add_mem hx hy)⟩

end Unification.OmegaNetworks.Compression.Valued.Problem
end
