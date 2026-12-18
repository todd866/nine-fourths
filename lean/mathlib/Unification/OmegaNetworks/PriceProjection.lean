-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceReservations
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open Unification.OmegaNetworks.Compression.Rounds

section
/-! # Uniform exponent savings on the spectrum -/

open scoped NNReal
open Set

namespace Unification.OmegaNetworks.Compression.Spectrum

private theorem amplify {x y z : ℝ≥0} (h : x < y) (hz : 0 < z) :
    ∃ m : ℕ, x ^ m * z < y ^ m := by
  have hy : 0 < y := zero_le.trans_lt h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hz) ((div_lt_one hy).mpr h)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hy m) hz, one_mul] at hm
  exact ⟨m, hm⟩

private theorem extend_gain {x y z : ℝ≥0} {m n : ℕ} (h : x < y)
    (hm : x ^ m * z < y ^ m) (hmn : m ≤ n) : x ^ n * z < y ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, pow_add, mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.le k) zero_le).trans_lt
    (mul_lt_mul_of_pos_right hm (pow_pos (zero_le.trans_lt h) k))

/-- The supplier may depend on the point. A finite subcover lets us pay
for any prescribed number of discarded copies with a common exponent. -/
theorem uniform_margin {S I : Type*} [CommSemiring S] [PartialOrder S]
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d) (L : ℕ) :
    ∃ n p : ℕ, 0 < n ∧ p + L < d * n ∧ ∀ g : S →+* ℝ≥0, Monotone g →
      ∃ i, g D ^ n < g (W i) ^ p := by
  classical
  let V (j : I × ℕ) := {v : S → ℝ≥0 | v D < v (W j.1) ^ d ∧
    v D ^ j.2 * v (W j.1) ^ (L + 1) < (v (W j.1) ^ d) ^ j.2}
  have hopen (j : I × ℕ) : IsOpen (V j) := by
    unfold V
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hcover : points S ⊆ ⋃ j, V j := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := hgap g hg
    have hw : 1 ≤ g (W i) := by simpa only [map_one] using hg (hW i)
    obtain ⟨m, hm⟩ := amplify hi (pow_pos (zero_lt_one.trans_le hw) (L + 1))
    exact mem_iUnion.mpr ⟨(i, m), hi, hm⟩
  obtain ⟨U, hU⟩ := (compact_points hbound).elim_finite_subcover V hopen hcover
  let n := U.sup Prod.snd + L + 1
  have hn : L + 1 ≤ n := by unfold n; omega
  have hdn := hn.trans (Nat.le_mul_of_pos_left n hd)
  refine ⟨n, d * n - (L + 1), by omega, by omega, ?_⟩
  intro g hg
  obtain ⟨⟨i, m⟩, hj, hi, hm⟩ := mem_iUnion₂.mp (hU ⟨g, hg, rfl⟩)
  have hmn : m ≤ U.sup Prod.snd := Finset.le_sup (f := Prod.snd) hj
  have h := extend_gain hi hm (show m ≤ n by unfold n; omega)
  refine ⟨i, lt_of_mul_lt_mul_right (a := g (W i) ^ (L + 1)) ?_ zero_le⟩
  rw [pow_sub_mul_pow _ hdn, pow_mul]
  exact h

end Unification.OmegaNetworks.Compression.Spectrum
end

section
/-!
# Tensor powers with a finite menu of supply profiles

Round the multiplicity of each supply upwards after dividing by the
power. The product of all supplies dominates two, so a fixed extra
allocation per supply can pay for all selector words.
-/

open scoped NNReal
open Finset

namespace Unification.OmegaNetworks.Compression.Spectrum

variable {S I : Type*} [CommSemiring S] [PartialOrder S] [Fintype I]

private theorem profile_bound [AddLeftMono S] [MulLeftMono S]
    (hzero : ∀ a : S, 0 ≤ a) (W : I → S) (hW : ∀ i, (1 : S) ≤ W i)
    (hconn : (2 : S) ≤ ∏ i, W i) (p : ℕ) :
    ∃ H : Finset (I → ℕ), (∀ h ∈ H, ∑ i, h i ≤ p + Fintype.card I * (Fintype.card I + 1)) ∧
      ∀ z : ℕ, 0 < z → (∑ i, W i ^ p) ^ z ≤ ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  classical
  let k := Fintype.card I
  let B := p + k * (k + 1)
  let H := (Fintype.piFinset (fun _ : I => range (B + 1))).filter
    (fun h => (∀ i, k ≤ h i) ∧ ∑ i, h i ≤ B)
  refine ⟨H, fun _ hh => (mem_filter.mp hh).2.2, fun z hz => ?_⟩
  let A := ∑ h ∈ H, ∏ i, W i ^ ((h i - k) * z)
  have term (f : Fin z → I) : (∏ j, W (f j) ^ p) ≤ A := by
    let count (i : I) := (univ.filter (fun j => f j = i)).card
    have hc : ∑ i, count i = z := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
    let h (i : I) := p * count i / z + (k + 1)
    have hform (i : I) : h i = k + (p * count i / z + 1) :=
      Nat.add_left_comm _ _ _
    have hs : ∑ i, h i ≤ B := by
      have hh : ∑ i, p * count i / z ≤ p := by
        apply Nat.le_of_mul_le_mul_right _ hz
        rw [sum_mul]
        calc
          _ ≤ ∑ i, p * count i := sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
          _ = _ := by rw [← mul_sum, hc]
      simpa only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_add]
        using Nat.add_le_add_right hh (k * (k + 1))
    have hh : h ∈ H := by
      have hk (i : I) : k ≤ h i := by rw [hform]; exact Nat.le_add_right _ _
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hk, hs⟩
      intro i
      exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hs))
    calc
      _ = ∏ i, W i ^ (p * count i) := by
        rw [← prod_fiberwise' univ f (fun i => W i ^ p)]
        simp only [prod_const, pow_mul, count]
      _ ≤ ∏ i, W i ^ ((h i - k) * z) := by
        apply prod_le_prod
        intro i _
        apply pow_le_pow_right' (hW i)
        rw [hform, Nat.add_sub_cancel_left, mul_comm _ z]
        exact (Nat.lt_mul_div_succ _ hz).le
      _ ≤ A := single_le_sum (f := fun h => ∏ i, W i ^ ((h i - k) * z))
        (fun _ _ => hzero _) hh
  have hk : (k : S) ≤ (∏ i, W i) ^ k := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := k)).le
    calc
      (k : S) ≤ (k : S) + (t : S) := by simpa using add_le_add_right (hzero (t : S)) (k : S)
      _ = (2 : S) ^ k := by rw [← Nat.cast_add, ← ht, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := pow_le_pow_left' hconn k
  calc
    _ = ∑ f : Fin z → I, ∏ j, W (f j) ^ p := Fintype.sum_pow _ _
    _ ≤ ∑ _f : Fin z → I, A := sum_le_sum fun f _ => term f
    _ = (k : S) ^ z * A := by simp [k, nsmul_eq_mul]
    _ ≤ ((∏ i, W i) ^ k) ^ z * A := mul_le_mul_left (pow_le_pow_left' hk z) A
    _ = _ := by
      unfold A
      rw [← pow_mul, ← prod_pow, mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le ((mem_filter.mp hh).2.1 i)]

/-- A strict spectral advantage yields exact comparisons with a common
budget and a finite list of profiles independent of the tensor power. -/
theorem powered_gadget [Nontrivial S] [Nonempty I]
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d)
    (hconn : (2 : S) ≤ ∏ i, W i) :
    ∃ (b C : ℕ) (H : Finset (I → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < d * b) ∧
      ∀ z : ℕ, 0 < z → D ^ (b * z) ≤ (C : S) * ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  let : AddLeftMono S := ⟨fun c a b h => by simpa only [add_comm] using hadd a b c h⟩
  let : MulLeftMono S := ⟨fun c a b h => hmul a b c h⟩
  obtain ⟨b, p, hb, hp, hprice⟩ :=
    uniform_margin hbound D W d hd hW hgap (Fintype.card I * (Fintype.card I + 1))
  have hy : (∑ i, W i ^ p) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have h : (1 : S) ≤ W i ^ p := by simpa using pow_le_pow_left' (hW i) p
    exact ne_of_gt ((lt_of_le_of_ne (hzero 1) zero_ne_one).trans_le
      (h.trans (single_le_sum (f := fun i => W i ^ p) (fun _ _ => hzero _) (mem_univ i))))
  obtain ⟨C, hC⟩ := strictComparison hadd hmul (x := D ^ b) hzero hunit hbound hy (by
    intro g hg
    obtain ⟨i, hi⟩ := hprice g hg
    simp only [map_pow, map_sum]
    exact hi.trans_le (single_le_sum (f := fun i => g (W i) ^ p) (fun _ _ => zero_le) (mem_univ i)))
  obtain ⟨H, hs, he⟩ := profile_bound hzero W hW hconn p
  refine ⟨b, C, H, hb, fun h hh => (hs h hh).trans_lt hp, fun z hz => ?_⟩
  rw [pow_mul]
  exact (hC z).trans (hmul _ _ _ (he z hz))

end Unification.OmegaNetworks.Compression.Spectrum
end

section
/-! # A strict comparison at six sites -/

open scoped NNReal

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable (K : Type) [Field K]

/-- The sites are A, B, C, D, M, N in that order. -/
def sixPair : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (2, 4), (3, 5), (1, 2), (1, 5), (2, 5), (3, 4)]

def sixDemand : Tensor K (Fin 6) := wire K 0 1 2 * wire K 2 3 2

def sixSupply (i : Fin 8) : Tensor K (Fin 6) :=
  wire K (sixPair i).1 (sixPair i).2 2

private def edge (i : Fin 8) : Finset (Fin 6) := {(sixPair i).1, (sixPair i).2}

private theorem six_connected : (2 : Tensor K (Fin 6)) ≤ ∏ i, sixSupply K i := by
  let covered (U : Finset (Fin 8)) := shared K (U.biUnion edge) 2 ≤ ∏ i ∈ U, sixSupply K i
  have extend {U : Finset (Fin 8)} (h : covered U) (i : Fin 8) (s : Fin 6)
      (hi : i ∉ U) (hs : s ∈ edge i) (ht : s ∈ U.biUnion edge) : covered (insert i U) := by
    unfold covered
    rw [Finset.biUnion_insert, Finset.prod_insert hi]
    exact (shared_join K hs ht 2).trans (mul_le_mul_left _ _ _ h)
  have h0 : covered {0} := by simp [covered, edge, sixSupply, wire]
  have h1 := extend h0 1 0 (by decide) (by decide) (by decide)
  have h2 := extend h1 4 2 (by decide) (by decide) (by decide)
  have h3 := extend h2 5 1 (by decide) (by decide) (by decide)
  have h4 := extend h3 3 5 (by decide) (by decide) (by decide)
  unfold covered at h4
  rw [show ({3, 5, 4, 1, 0} : Finset (Fin 8)).biUnion edge = Finset.univ by decide,
    shared_all, Nat.cast_ofNat] at h4
  let : MulLeftMono (Tensor K (Fin 6)) := ⟨fun c a b h => mul_le_mul_left a b c h⟩
  exact h4.trans (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun _ _ _ => one_le_wire K _ _ (by decide)))

/-- Equality would put M and N at the midpoint of CD and then both
C and M at the midpoint of AB. All eight supply lengths would vanish. -/
private theorem six_gap (f : Tensor K (Fin 6) →+* ℝ) (hf : Monotone f) :
    ∃ i, f (sixDemand K) < f (sixSupply K i) ^ 4 := by
  by_contra! bad
  let d := dist f
  let l := (d 0 1 + d 2 3) / 4
  have edge_le (i : Fin 8) : d (sixPair i).1 (sixPair i).2 ≤ l := by
    have h := bad i
    simp only [sixDemand, sixSupply, f.map_mul, price_wire f hf _ _ (n := 2) (by decide),
      Nat.cast_ofNat, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
    unfold l d
    linarith
  have tri : ∀ a b c, d a c ≤ d a b + d b c := dist_triangle f hf
  have sym : ∀ a b, d a b = d b a := dist_comm f
  have ac : d 0 2 ≤ l := edge_le 0
  have am : d 0 4 ≤ l := edge_le 1
  have cm : d 2 4 ≤ l := edge_le 2
  have nd : d 5 3 ≤ l := (sym 5 3).le.trans (edge_le 3)
  have cb : d 2 1 ≤ l := (sym 2 1).le.trans (edge_le 4)
  have nb : d 5 1 ≤ l := (sym 5 1).le.trans (edge_le 5)
  have cn : d 2 5 ≤ l := edge_le 6
  have md : d 4 3 ≤ l := (sym 4 3).le.trans (edge_le 7)
  have ab : d 0 1 = 2 * l := by
    have : 4 * l = d 0 1 + d 2 3 := by unfold l; ring
    linarith [tri 0 2 1, tri 2 4 3]
  have cd : d 2 3 = 2 * l := by unfold l at ab ⊢; linarith
  have mid {a b c x} (hab : d a b = 2 * l) (h₁ : d a c ≤ l) (h₂ : d c b ≤ l)
      (h₃ : d a x ≤ l) (h₄ : d x b ≤ l) : d c x = 0 := by
    have h (z : Fin 6) (ha : d a z ≤ l) (hb : d z b ≤ l) :
        d a z = d a b / 2 ∧ d z b = d a b / 2 := by
      constructor <;> linarith [tri a z b]
    exact unique_midpoint f hf (h c h₁ h₂).1 (h c h₁ h₂).2 (h x h₃ h₄).1 (h x h₃ h₄).2
  have mn := mid cd cm md cn nd
  have mb : d 4 1 ≤ l := by linarith [tri 4 5 1]
  have h := mid ab ac cb am mb
  have hl : l = 0 := by linarith [tri 2 4 3]
  have hu (i : Fin 8) : f (sixSupply K i) = 1 := by
    have he := le_antisymm ((edge_le i).trans_eq hl) (dist_nonneg f hf _ _)
    unfold d at he
    rw [sixSupply, price_wire f hf _ _ (by decide), he, Real.rpow_zero]
  have := hf (six_connected K)
  simp only [map_ofNat, map_prod, hu, Finset.prod_const_one] at this
  norm_num at this

/-- Two demands can be supplied with strictly fewer than four wires
per block, up to a bounded direct sum independent of the power. -/
theorem six_site :
    ∃ (b C : ℕ) (H : Finset (Fin 8 → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < 4 * b) ∧
      ∀ z : ℕ, 0 < z → sixDemand K ^ (b * z) ≤
        (C : Tensor K (Fin 6)) * ∑ h ∈ H, ∏ i, sixSupply K i ^ (h i * z) := by
  refine Spectrum.powered_gadget add_le_add_right mul_le_mul_left zero_le one_le exists_bound
    _ _ _ (by decide) (fun _ => one_le_wire K _ _ (by decide)) ?_ (six_connected K)
  intro g hg
  obtain ⟨i, hi⟩ := six_gap K (NNReal.toRealHom.comp g) (fun a b h => hg h)
  exact ⟨i, NNReal.coe_lt_coe.mp hi⟩

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end
end

/-!
# Exact six-site and cube packets

The selector set is independent of the common bundle width `z`. Within
a summand, a permitted pair receives a whole number of width-`z` bundles.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable (K : Type) [Field K]

private theorem expand_profile {S I J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype I] [Fintype J] (A : I → S × S) (hA : ∀ i, (A i).1 ≠ (A i).2)
    (B : J → S × S) (w C : ℕ) (H : Finset (J → ℕ)) (z : ℕ)
    (h : (∏ i, wire K (A i).1 (A i).2 2) ^ w ≤
      (C : Tensor K S) * ∑ q ∈ H, ∏ j, wire K (B j).1 (B j).2 2 ^ (q j * z)) :
    Packet K (fun e : I × Fin w => A e.1)
      (fun i : Fin C × ↥H => fun e : Σ j : J, Fin (i.2.1 j * z) => B e.1) := by
  classical
  apply packet_of_restriction _ (fun e => hA e.1)
  simp only [Fintype.prod_prod_type, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow, Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_coe_sort H (fun q => ∏ j, wire K (B j).1 (B j).2 2 ^ (q j * z))]
  exact h

def sixDemandPair : Fin 2 → Fin 6 × Fin 6 := ![(0, 1), (2, 3)]

theorem six_packets :
    ∃ (b C : ℕ) (H : Finset (Fin 8 → ℕ)), 0 < b ∧
      (∀ h ∈ H, ∑ i, h i < 4 * b) ∧ ∀ z : ℕ, 0 < z →
        Packet K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
          (fun i : Fin C × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1) := by
  obtain ⟨b, C, H, hb, hcost, h⟩ := six_site K
  refine ⟨b, C, H, hb, hcost, fun z hz => ?_⟩
  apply expand_profile K sixDemandPair (by decide) sixPair
  rw [Fin.prod_univ_two]
  exact h z hz

end Unification.OmegaNetworks.Compression.Spectral.Tensor

/-!
# Placing bundles on permutation layers

A layer is a permutation of the terminals. To complete a matching we
allow a zero demand between a slack row and a slack column. The matching
condition follows by counting either saturated rows or saturated columns.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

private theorem saturated (a : X → X → ℕ) (n : ℕ) (hn : 0 < n)
    (cols : ∀ j, ∑ i, a i j ≤ n) (s t : Finset X)
    (full : ∀ i ∈ s, ∑ j, a i j = n)
    (supp : ∀ i ∈ s, ∀ j ∉ t, a i j = 0) : s.card ≤ t.card := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    s.card * n = ∑ i ∈ s, ∑ j ∈ t, a i j := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi =>
        ((sum_subset (subset_univ t) (fun j _ hj => supp i hi j hj)).trans (full i hi)).symm
    _ ≤ ∑ j ∈ t, n := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => (sum_le_sum_of_subset (subset_univ s)).trans (cols j)
    _ = t.card * n := by simp

private theorem match_full (a : X → X → ℕ) (n : ℕ) (hn : 0 < n)
    (rows : ∀ i, ∑ j, a i j ≤ n) (cols : ∀ j, ∑ i, a i j ≤ n) :
    ∃ σ : Equiv.Perm X, ∀ i,
      0 < a i (σ i) ∨ (∑ j, a i j) < n ∧ (∑ k, a k (σ i)) < n := by
  let f (i : X) := univ.filter fun j => 0 < a i j ∨ (∑ k, a i k) < n ∧ (∑ k, a k j) < n
  have hall (s : Finset X) : s.card ≤ (s.biUnion f).card := by
    let t := s.biUnion f
    have no_edge i (hi : i ∈ s) j (hj : j ∉ t) :
        a i j = 0 ∧ ((∑ k, a i k) < n → (∑ k, a k j) = n) := by
      have h : j ∉ f i := fun e => hj (mem_biUnion.mpr ⟨i, hi, e⟩)
      simp only [f, mem_filter, mem_univ, true_and] at h
      have := cols j
      omega
    change s.card ≤ t.card
    by_cases full : ∀ i ∈ s, ∑ j, a i j = n
    · exact saturated a n hn cols s t full (fun i hi j hj => (no_edge i hi j hj).1)
    · push Not at full
      obtain ⟨i, hi, hdef⟩ := full
      have hb := saturated (fun j k => a k j) n hn rows tᶜ sᶜ
        (fun j hj => (no_edge i hi j (mem_compl.mp hj)).2 (lt_of_le_of_ne (rows i) hdef))
        (fun j hj k hk => (no_edge k (by simpa using hk) j (mem_compl.mp hj)).1)
      rw [card_compl, card_compl] at hb
      have := card_le_univ s
      have := card_le_univ t
      omega
  obtain ⟨g, hg, hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' f).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg),
    fun i => (mem_filter.mp (hs i)).2⟩

/-- A nonnegative integral demand matrix with row and column sums at most
`n` is dominated entrywise by a sum of `n` permutation matrices. -/
theorem permutation_layers (a : X → X → ℕ) (n : ℕ)
    (rows : ∀ i, ∑ j, a i j ≤ n) (cols : ∀ j, ∑ i, a i j ≤ n) :
    ∃ σ : Fin n → Equiv.Perm X, ∀ i j, a i j ≤ ∑ t, if σ t i = j then 1 else 0 := by
  induction n generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h := (single_le_sum (fun k _ => Nat.zero_le (a i k)) (mem_univ j)).trans (rows i)
    exact h.trans (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := match_full a (n + 1) (by omega) rows cols
    let b (i j : X) := a i j - if τ i = j then 1 else 0
    have cut (f g : X → ℕ) (x : X) (cap : ∑ i, f i ≤ n + 1)
        (hfg : ∀ i, g i ≤ f i) (dec : g x = f x - 1)
        (tight : 0 < f x ∨ ∑ i, f i < n + 1) : (∑ i, g i) ≤ n := by
      rcases tight with hx | hs
      · have := sum_lt_sum (fun i (_ : i ∈ univ) => hfg i)
          ⟨x, mem_univ x, by omega⟩
        omega
      · exact (sum_le_sum (fun i _ => hfg i)).trans (Nat.le_of_lt_succ hs)
    have hr i : ∑ j, b i j ≤ n :=
      cut (a i) (b i) (τ i) (rows i) (fun _ => Nat.sub_le _ _) (by simp [b])
        ((hτ i).imp_right And.left)
    have hc j : ∑ i, b i j ≤ n := by
      refine cut (fun i => a i j) (fun i => b i j) (τ.symm j) (cols j)
        (fun _ => Nat.sub_le _ _) (by simp [b]) ?_
      simpa only [Equiv.apply_symm_apply] using (hτ (τ.symm j)).imp_right And.right
    obtain ⟨σ, hσ⟩ := ih b hr hc
    refine ⟨Fin.cons τ σ, ?_⟩
    intro i j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hi := hσ i j
    unfold b at hi
    omega

/-- Place each requested unit on a layer and port carrying its ordered
pair of terminals. Different pairs cannot collide at a terminal, since
each layer routes a permutation. -/
theorem rotor_placement (a : X → X → ℕ) (U w : ℕ) (hw : 0 < w)
    (rows : ∀ i, ∑ j, a i j ≤ U) (cols : ∀ j, ∑ i, a i j ≤ U) :
    ∃ σ : Fin (U / w + Fintype.card X) → Equiv.Perm X, ∀ i j,
      Nonempty (Fin (a i j) ↪ {t // σ t i = j} × Fin w) := by
  have round (f : X → ℕ) (hf : ∑ i, f i ≤ U) :
      (∑ i, (f i / w + 1)) ≤ U / w + Fintype.card X := by
    rw [sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
    apply Nat.add_le_add_right
    rw [Nat.le_div_iff_mul_le hw, sum_mul]
    exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (f i) w)).trans hf
  obtain ⟨σ, hs⟩ := permutation_layers (fun i j => a i j / w + 1) _
    (fun i => round _ (rows i)) (fun j => round _ (cols j))
  refine ⟨σ, fun i j => Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
  calc
    _ ≤ (a i j / w + 1) * w := by
      rw [add_mul, one_mul]
      exact (Nat.lt_div_mul_add hw).le
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa only [sum_boole, Nat.cast_id] using hs i j)

/-- Capacity in scalar bits, with `Y` terminals, unit size `u` and
budget `b = F B`. The rounding overhead costs at most one budget. -/
theorem rotor_cost (U Y w : ℕ) (u b : ℝ) (hu : 0 ≤ u)
    (hU : (U : ℝ) * Y * u ≤ 9 * b) (hw : (Y : ℝ) ^ 2 * w * u ≤ b) :
    ((U / w + Y : ℕ) : ℝ) * Y * w * u ≤ 10 * b := by
  have hr : ((U / w : ℕ) : ℝ) * w ≤ U := by exact_mod_cast Nat.div_mul_le_self U w
  have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg Y)) hu
  rw [Nat.cast_add]
  linarith

end Unification.OmegaNetworks.Compression.Packing
end

/-! # Common support after relocating the ends of a contact -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {X : Type} (N : X → Finset X)

def cube (p : X) : Finset X :=
  (N p).biUnion fun q => (N q).biUnion N

theorem mem_cube (p q : X) :
    q ∈ cube N p ↔ ∃ x ∈ N p, ∃ y ∈ N x, q ∈ N y := by
  simp only [cube, mem_biUnion]

theorem cube_symm (sym : ∀ x y, y ∈ N x → x ∈ N y) (p q : X) (hq : q ∈ cube N p) :
    p ∈ cube N q := by
  obtain ⟨x, hx, y, hy, hz⟩ := (mem_cube _ _ _).mp hq
  exact (mem_cube _ _ _).mpr ⟨y, sym _ _ hz, x, sym _ _ hy, sym _ _ hx⟩

theorem cube_mono {C : X → Finset X} (sub : ∀ x, C x ⊆ N x) (p : X) :
    cube C p ⊆ cube N p := by
  intro q hq
  obtain ⟨x, hx, y, hy, hz⟩ := (mem_cube _ _ _).mp hq
  exact (mem_cube _ _ _).mpr ⟨x, sub _ hx, y, sub _ hy, sub _ hz⟩

theorem cube_card {D : ℕ} (bound : ∀ p, (N p).card ≤ D) (p : X) :
    (cube N p).card ≤ D ^ 3 := by
  have step (T : X → Finset X) (L : ℕ) (ht : ∀ p, (T p).card ≤ L) (p : X) :
      ((N p).biUnion T).card ≤ D * L := calc
    _ ≤ ∑ x ∈ N p, (T x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ N p, L := sum_le_sum fun x _ => ht x
    _ ≤ D * L := by simpa using Nat.mul_le_mul_right L (bound p)
  simpa [cube, pow_succ, mul_assoc] using step _ _ (step N D bound) p

namespace Grouping
variable {V E : Type} [Fintype V] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
  (hedge : ∀ e, dst e ∈ C (src e))

include cs sub hedge

theorem contact_core (col : Bool) {v w : V} (hw : w ∈ C v) (x : Cell h) :
    g.route m col w x ∈ cube (near C Δ) (g.route m col v x) :=
  (mem_cube _ _ _).mpr ⟨_, near_symm cs _ _ _ (g.route_near m cs sub hedge col v x),
    _, g.here_core cs sub hw x, g.route_near m cs sub hedge col w x⟩

theorem contact_full (ns : ∀ v w, w ∈ N v → v ∈ N w) (le : Δ ≤ D)
    (col : Bool) {v w : V} (hw : w ∈ N v) (x : Cell h) :
    g.route m col w x ∈ cube (near N D) (g.route m col v x) :=
  (mem_cube _ _ _).mpr
    ⟨_, near_mono sub le _ (near_symm cs _ _ _ (g.route_near m cs sub hedge col v x)),
     _, g.here_full ns le hw x, near_mono sub le _ (g.route_near m cs sub hedge col w x)⟩

end Grouping
end Unification.OmegaNetworks.Compression.Packing
end

/-! # Placing the six parties of each matched pair on the contracted host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Grouping

open Spectral.Tensor

variable {V E : Type} [Fintype V] {N C : V → Finset V} {Δ D h k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

/-- The last two parties charge their incidences to the indicated old endpoint. -/
def rep (col : Bool) (e : m.items) : Fin 6 → V × Cell h :=
  let a := (src (m.mate e), ix (m.mate e))
  let b := (dst (m.mate e), ix (m.mate e))
  let c := (src e.val, ix e.val)
  let d := (dst e.val, ix e.val)
  ![a, b, c, d, if col then d else a, if col then b else d]

def party (col : Bool) (e : m.items) (i : Fin 6) : Site V h :=
  g.route m col (g.rep m col e i).1 (g.rep m col e i).2

private theorem join_source (col : Bool) (e : m.items) :
    g.party m col e 2 = if col then g.party m col e 1 else g.party m col e 0 := by
  have hx := (m.spec e).1
  change g.route m col (src e.val) (ix e.val) =
    if col then g.route m col (dst (m.mate e)) (ix (m.mate e))
    else g.route m col (src (m.mate e)) (ix (m.mate e))
  rw [g.route_thin, g.route_thick m _ _ _ hx, g.route_thick m _ _ _ hx]

/-- Each profile class is internal on its designated side. -/
theorem party_closed (e : m.items) (t : Fin 8) :
    let c := decide (4 ≤ t.val)
    g.party m c e (sixPair t).1 = g.party m c e (sixPair t).2 := by
  have r : g.party m false e 2 = g.party m false e 0 := g.join_source m false e
  have c : g.party m true e 2 = g.party m true e 1 := g.join_source m true e
  fin_cases t
  · exact r.symm
  · rfl
  · exact r
  · rfl
  · exact c.symm
  · rfl
  · exact c
  · rfl

/-- Every replacement wire is internal in at least one layout. -/
theorem party_internal (e : m.items) (t : Fin 8) :
    g.party m false e (sixPair t).1 = g.party m false e (sixPair t).2 ∨
    g.party m true e (sixPair t).1 = g.party m true e (sixPair t).2 := by
  have h := g.party_closed m e t
  cases hc : decide (4 ≤ t.val)
  · exact .inl (hc ▸ h)
  · exact .inr (hc ▸ h)

/-- All six parties lie among three sites on a path of length at most three. -/
theorem party_near (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (col : Bool) (e : m.items) (i j : Fin 6) :
    g.party m col e j ∈ cube (near C Δ) (g.party m col e i) := by
  let a := g.here (src (m.mate e)) (ix (m.mate e))
  let b := g.here (dst (m.mate e)) (ix (m.mate e))
  let d := g.here (dst e.val) (ix e.val)
  let y := g.route m col (dst e.val) (ix e.val)
  have ab : b ∈ near C Δ a := g.here_core cs sub (hedge _) _
  have ad : d ∈ near C Δ a := by
    have ha : a = g.here (src e.val) (ix e.val) := congrArg g.site (m.spec e).2.1
    rw [ha]
    exact g.here_core cs sub (hedge _) _
  have dy : y ∈ near C Δ d := g.route_near m cs sub hedge _ _ _
  have anchor (i : Fin 6) : ∃ z, (z = a ∨ z = d) ∧ g.party m col e i ∈ near C Δ z := by
    have h₀ : g.party m col e 0 ∈ near C Δ a := by
      change g.route m col _ (ix (m.mate e)) ∈ _
      rw [g.route_thick m _ _ _ (m.spec e).1]
      exact near_self _ _ _
    have h₁ : g.party m col e 1 ∈ near C Δ a := by
      change g.route m col _ (ix (m.mate e)) ∈ _
      rw [g.route_thick m _ _ _ (m.spec e).1]
      exact ab
    have h₂ : g.party m col e 2 ∈ near C Δ a := by
      rw [g.join_source]; split_ifs <;> assumption
    have h₃ : g.party m col e 3 ∈ near C Δ d := dy
    fin_cases i
    · exact ⟨a, .inl rfl, h₀⟩
    · exact ⟨a, .inl rfl, h₁⟩
    · exact ⟨a, .inl rfl, h₂⟩
    · exact ⟨d, .inr rfl, h₃⟩
    · cases col
      · exact ⟨a, .inl rfl, h₀⟩
      · exact ⟨d, .inr rfl, h₃⟩
    · cases col
      · exact ⟨d, .inr rfl, h₃⟩
      · exact ⟨a, .inl rfl, h₁⟩
  obtain ⟨x, hx, hi⟩ := anchor i
  obtain ⟨z, hz, hj⟩ := anchor j
  refine (mem_cube _ _ _).mpr ⟨x, near_symm cs _ _ _ hi, z, ?_, hj⟩
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
  · exact near_self _ _ _
  · exact ad
  · exact near_symm cs _ _ _ ad
  · exact near_self _ _ _

end Unification.OmegaNetworks.Compression.Packing.Grouping
end

/-! # Splitting the original unit wires into matched pairs and untouched wires -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset Spectral.Tensor
open scoped Classical

variable {V E P : Type} {h : ℕ} {ix : E → Cell h}

namespace Matching
variable {src dst : E → P} (m : Matching src dst ix)

def pairEdge : m.items × Fin 2 ↪ E where
  toFun p := if p.2 = 0 then m.mate p.1 else p.1.val
  inj' := by
    rintro ⟨x, i⟩ ⟨y, j⟩ he
    have disjoint (a b : m.items) : m.mate a ≠ b.val := fun h =>
      m.thin _ _ b.property (h ▸ (m.spec a).1)
    fin_cases i <;> fin_cases j
    · exact Prod.ext (m.mate.injective he) rfl
    · exact (disjoint _ _ he).elim
    · exact (disjoint _ _ he.symm).elim
    · exact Prod.ext (Subtype.ext he) rfl

abbrev unpaired := {e // e ∉ Set.range m.pairEdge}

def partition [Fintype E] : (m.items × Fin 2) ⊕ m.unpaired ≃ E :=
  (m.pairEdge.toEquivRange.sumCongr (.refl _)).trans (Equiv.Set.sumCompl _)

abbrev replaced (b : ℕ) (f : m.items → Fin 8 → ℕ) :=
  (Σ e : m.items, Σ j : Fin 8, Fin (f e j)) ⊕ (m.unpaired × Fin b)

variable [Fintype E]

theorem card_items : Fintype.card m.items = m.count := Fintype.card_subtype _

theorem card_partition : 2 * m.count + Fintype.card m.unpaired = Fintype.card E := by
  simpa [Fintype.card_sum, Fintype.card_prod, m.card_items, Nat.mul_comm] using
    Fintype.card_congr m.partition

end Matching

namespace Grouping

variable [Fintype V] {N C : V → Finset V} {Δ D k : ℕ}
  {B : ℝ} {l : V → Cell h → ℝ} (g : Grouping N C Δ D k B l)
  {src dst : E → V} (m : Matching (g.ends src ix) (g.ends dst ix) ix)

theorem rep_demand (col : Bool) (e : m.items) (j : Fin 2) :
    Prod.map (g.rep m col e) (g.rep m col e) (sixDemandPair j) =
      ((src (m.pairEdge (e, j)), ix (m.pairEdge (e, j))),
       (dst (m.pairEdge (e, j)), ix (m.pairEdge (e, j)))) := by
  fin_cases j <;> rfl

variable {b : ℕ} {f : m.items → Fin 8 → ℕ}

/-- Endpoints before removing loops. A replacement edge has width
one `b`-th of an original unit. -/
def contact (col : Bool) : m.replaced b f → Site V h × Site V h
  | .inl ⟨e, j, _⟩ => Prod.map (g.party m col e) (g.party m col e) (sixPair j)
  | .inr (e, _) => (g.route m col (src e.val) (ix e.val), g.route m col (dst e.val) (ix e.val))

theorem contact_mem (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (col : Bool) (s : m.replaced b f) :
    (g.contact m col s).2 ∈ cube (near C Δ) (g.contact m col s).1 := by
  rcases s with ⟨e, j, t⟩ | ⟨e, t⟩
  · exact g.party_near m cs sub hedge col e _ _
  · exact g.contact_core m cs sub hedge col (hedge _) _

end Grouping
end Unification.OmegaNetworks.Compression.Packing
end

/-! # Treating a group index as an extra host coordinate -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V : Type} {h : ℕ}

def inGroup (a : ℕ) (N : V → Finset V) (p : V × Cell a) := N p.1 ×ˢ {p.2}

@[simp] theorem mem_inGroup (a : ℕ) (N : V → Finset V) (p q : V × Cell a) :
    q ∈ inGroup a N p ↔ q.1 ∈ N p.1 ∧ q.2 = p.2 := by simp only [inGroup, mem_product, mem_singleton]

def splitCell (a : ℕ) (ha : a ≤ h) : Cell h ≃ Cell a × Cell (h - a) :=
  Equiv.ofBijective (fun x => (ancestor ha x, suffix a x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by rw [Fintype.card_prod, card_cell, card_cell, card_cell, ← pow_add,
      Nat.add_sub_of_le ha]⟩
    intro x y e
    obtain ⟨hp, hs⟩ := Prod.mk.inj e
    funext i
    by_cases hi : i.val < a
    · exact congrFun hp ⟨i, hi⟩
    · have he := congrFun hs ⟨i.val - a, by have := i.isLt; omega⟩
      simpa [suffix, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using he)

def splitAddr (V : Type) (a : ℕ) (ha : a ≤ h) :
    V × Cell h ≃ (V × Cell a) × Cell (h - a) :=
  ((Equiv.refl V).prodCongr (splitCell a ha)).trans (Equiv.prodAssoc _ _ _).symm

namespace HostNet

variable {F T : Type} {x y : Wire} {u : ℕ} {L : Fringe x y T}
  (G : HostNet F L h u) (a : ℕ) (ha : a ≤ h)

def regroup : HostNet F L (h - a) u where
  diagram := G.diagram
  V := G.V × Cell a
  E := G.E
  src e := (G.src e, ancestor ha (G.ix e))
  dst e := (G.dst e, ancestor ha (G.ix e))
  ix e := suffix a (G.ix e)
  units := {
    place := splitAddr G.V a ha ∘ G.units.place
    bits := G.units.bits
    left e := congrArg (splitAddr G.V a ha) (G.units.left e)
    right e := congrArg (splitAddr G.V a ha) (G.units.right e) }
  park := splitAddr G.V a ha ∘ G.park
  past := G.past ∘ (splitAddr G.V a ha).symm
  frozen v := G.frozen v.1
  N := inGroup a G.N
  C := inGroup a G.C
  ns v z he := by rw [mem_inGroup] at he ⊢; exact ⟨G.ns _ _ he.1, he.2.symm⟩
  cs v z he := by rw [mem_inGroup] at he ⊢; exact ⟨G.cs _ _ he.1, he.2.symm⟩
  sub v z he := by rw [mem_inGroup] at he ⊢; exact ⟨G.sub _ he.1, he.2⟩
  kept := G.kept
  core := G.core
  edge e := (mem_inGroup _ _ _ _).mpr ⟨G.edge e, rfl⟩
  tether q := by
    obtain ⟨hp, hi, hz⟩ := G.tether q
    exact ⟨hp, congrArg (suffix a) hi, (mem_inGroup _ _ _ _).mpr
      ⟨hz, congrArg (ancestor ha) hi.symm⟩⟩

@[simp] theorem regroup_X : (G.regroup a ha).X = G.X := rfl

@[simp] theorem regroup_mass : (G.regroup a ha).mass = G.mass :=
  (splitAddr G.V a ha).symm.sum_comp G.past

@[simp] theorem regroup_rate : (G.regroup a ha).rate = G.rate := by
  rw [rate, rate, regroup_mass]

variable [Fintype T]

theorem regroup_load (p : G.V × Cell h) :
    (G.regroup a ha).load (splitAddr G.V a ha p).1 (splitAddr G.V a ha p).2 =
      G.load p.1 p.2 := by
  let e := splitAddr G.V a ha
  have ex : (exterior G.diagram (e ∘ G.units.place) (e p) : ℝ) = G.tetherLoad p := by
    rw [exterior_comp]
    simp [push, tetherLoad]
  have ed : degree (fun i => Prod.map e e (G.pair i)) (e p) = degree G.pair p := by
    rw [degree_map]
    simp
  have ep : push (e ∘ G.park) L.charge (e p) = push G.park L.charge p := by
    simp [push]
    congr! 2
  change (exterior G.diagram (e ∘ G.units.place) (e p) : ℝ) +
    degree (fun i => Prod.map e e (G.pair i)) (e p) * (u : ℝ) +
    L.scale * push (e ∘ G.park) L.charge (e p) +
    (G.regroup a ha).rate * G.past (e.symm (e p)) = _
  rw [ex, ed, ep, regroup_rate, Equiv.symm_apply_apply]
  rfl

theorem regroup_bounded {Δ D : ℕ} {B : ℝ} (h : G.Bounded Δ D B) :
    (G.regroup a ha).Bounded Δ D B := by
  refine ⟨fun p => ?_, fun p => ?_, fun v x => ?_⟩
  · change (inGroup a G.C p).card ≤ _
    simpa [inGroup] using h.1 p.1
  · change (inGroup a G.N p).card ≤ _
    simpa [inGroup] using h.2.1 p.1
  · obtain ⟨p, hp⟩ := (splitAddr G.V a ha).surjective (v, x)
    have ht := (G.regroup_load a ha p).le.trans (h.2.2 _ _)
    rwa [hp] at ht

end HostNet
end Unification.OmegaNetworks.Compression.Packing
end

/-! # Projecting simultaneous contractions onto a common host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing
open Finset
open scoped Classical

variable {V : Type} {a h : ℕ}

def splitSite : Site (V × Cell a) h ≃ Site V h × Cell a where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V]

theorem split_near (N : V → Finset V) (D : ℕ) {p q : Site (V × Cell a) h}
    (he : q ∈ near (inGroup a N) D p) :
    (splitSite p).2 = (splitSite q).2 ∧ (splitSite q).1 ∈ near N D (splitSite p).1 := by
  rcases (mem_near _ _ _ _).mp he with rfl | ⟨hn, hx, h₁, h₂⟩
  · exact ⟨rfl, near_self _ _ _⟩
  obtain ⟨hn, hi⟩ := (mem_inGroup _ _ _ _).mp hn
  exact ⟨hi.symm, (mem_near _ _ _ _).mpr (.inr ⟨hn, hx, h₁, h₂⟩)⟩

private theorem split_cube (N : V → Finset V) (D : ℕ) {p q : Site (V × Cell a) h}
    (he : q ∈ cube (near (inGroup a N) D) p) :
    (splitSite p).2 = (splitSite q).2 ∧ (splitSite q).1 ∈ cube (near N D) (splitSite p).1 := by
  obtain ⟨x, hx, y, hy, hz⟩ := (mem_cube _ _ _).mp he
  obtain ⟨ix, hx⟩ := split_near N D hx
  obtain ⟨iy, hy⟩ := split_near N D hy
  obtain ⟨iz, hz⟩ := split_near N D hz
  exact ⟨ix.trans (iy.trans iz), (mem_cube _ _ _).mpr ⟨_, hx, _, hy, hz⟩⟩

theorem cube_near_card (N : V → Finset V) (D : ℕ) (hD : 0 < D)
    (deg : ∀ v, (N v).card ≤ D) (p : Site V h) :
    (cube (near N D) p).card ≤ (4 * D) ^ 900 := by
  rw [show (900 : ℕ) = 300 * 3 by decide, pow_mul]
  exact cube_card _ (near_card N D hD deg) p

namespace HostNet

variable {F T : Type} {x y : Wire} {u : ℕ} {L : Fringe x y T}

/-- Separate group labels from the slots of the common host. -/
structure Projection (G : HostNet F L h u) (Δ D a : ℕ) where
  W : Type
  [fw : Fintype W]
  place : Site G.V h ≃ W × Cell a
  N : W → Finset W
  C : W → Finset W
  ns : ∀ v z, z ∈ N v → v ∈ N z
  cs : ∀ v z, z ∈ C v → v ∈ C z
  sub : ∀ v, C v ⊆ N v
  frozen : W → Prop
  keep : ∀ p, frozen (place p).1 ↔ G.frozen p.1
  core : ∀ p q, q ∈ cube (near G.C Δ) p → (place p).2 = (place q).2 ∧ (place q).1 ∈ C (place p).1
  full : ∀ p q, q ∈ cube (near G.N D) p → (place p).2 = (place q).2 ∧ (place q).1 ∈ N (place p).1

attribute [instance] Projection.fw

def project (G : HostNet F L h u) (a : ℕ) (ha : a ≤ h) (Δ D : ℕ) (hle : Δ ≤ D) :
    (G.regroup a ha).Projection Δ D a where
  W := Site G.V (h - a)
  place := splitSite
  N := cube (near G.N D)
  C := cube (near G.C Δ)
  ns := cube_symm _ (near_symm G.ns _)
  cs := cube_symm _ (near_symm G.cs _)
  sub := cube_mono _ (near_mono G.sub hle)
  frozen p := G.frozen p.1
  keep _ := Iff.rfl
  core _ _ := split_cube G.C Δ
  full _ _ := split_cube G.N D

end HostNet
end Unification.OmegaNetworks.Compression.Packing
end

/-!
# Sums of networks sharing a fringe

The budget `n` bounds the selector length in bits. Composition with
selector-dependent choices uses a dependent sum, so each term keeps its
multiplicity even when some of the resulting networks coincide.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet

open Finset

variable {F T : Type} {x y : Wire} {h u a z b w : ℕ} {L : Fringe x y T}

def seats (G : HostNet F L h u) := Fintype.card G.V * 2 ^ h

theorem seats_le (G : HostNet F L h u) (Q : HostNet F L a z)
    (ha : a ≤ h) {K : ℕ} (hs : Fintype.card Q.V ≤ K * 2 ^ (h - a) * Fintype.card G.V) :
    Q.seats ≤ K * G.seats := by
  unfold seats
  refine (Nat.mul_le_mul_right _ hs).trans_eq ?_
  have he : 2 ^ (h - a) * 2 ^ a = (2 : ℕ) ^ h := by rw [← pow_add, Nat.sub_add_cancel ha]
  rw [← he]
  ring

variable [Field F] {G : HostNet F L h u}

def Expands (G : HostNet F L h u) (n : ℕ) (P : HostNet F L a z → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (q : I → HostNet F L a z), Fintype.card I ≤ 2 ^ n ∧
    (∀ x y, ∑ i, (q i).diagram.eval x y = G.diagram.eval x y) ∧ ∀ i, G.Preserves (q i) ∧ P (q i)

variable {P P' : HostNet F L a z → Prop} {Q : HostNet F L b w → Prop} {n m : ℕ}

theorem Expands.single (q : HostNet F L a z) (he : ∀ x y, q.diagram.eval x y = G.diagram.eval x y)
    (hp : G.Preserves q) (hq : P q) : G.Expands n P :=
  ⟨Unit, inferInstance, fun _ => q, Nat.one_le_pow _ _ (by decide),
    fun x y => by simpa using he x y, fun _ => ⟨hp, hq⟩⟩

theorem Expands.mono (h₁ : G.Expands n P) (hn : n ≤ m) (h₂ : ∀ q, P q → P' q) :
    G.Expands m P' := by
  obtain ⟨I, _, q, hi, he, h⟩ := h₁
  exact ⟨I, inferInstance, q, hi.trans (Nat.pow_le_pow_right (by decide) hn), he,
    fun i => ⟨(h i).1, h₂ _ (h i).2⟩⟩

theorem Expands.bind (hf : G.Expands n P) (hg : ∀ q, P q → q.Expands m Q) :
    G.Expands (n + m) Q := by
  obtain ⟨I, _, q, hi, he, hp⟩ := hf
  choose J hJ t ht he' hp' using fun i => hg (q i) (hp i).2
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i, inferInstance, fun p => t p.1 p.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma, pow_add]
    refine le_trans (sum_le_sum (s := univ) fun i _ => ht i) ?_
    simpa only [sum_const, card_univ, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (2 ^ m) hi
  · intro x y
    rw [Fintype.sum_sigma]
    simp only [he', he]
  · exact fun p => ⟨(hp p.1).1.trans (hp' p.1 p.2).1, (hp' p.1 p.2).2⟩

variable [Fintype T]

omit [Field F] in
theorem Bounded.mono {G : HostNet F L h u} {Δ Δ' D D' : ℕ} {B B' : ℝ}
    (hg : G.Bounded Δ D B) (hΔ : Δ ≤ Δ') (hD : D ≤ D') (hB : B ≤ B') :
    G.Bounded Δ' D' B' :=
  ⟨fun v => (hg.1 v).trans hΔ, fun v => (hg.2.1 v).trans hD,
    fun v i => (hg.2.2 v i).trans hB⟩

end Unification.OmegaNetworks.Compression.Packing.HostNet
end

/-!
# Tether ends through a sequence of core contractions

The set of possible source positions of a tether depends only on core
degrees, even when the full host has much larger degree. Counting
destinations also pays the ratio of block counts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.HostNet

open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h a b u z w : ℕ}
  (G : HostNet F L h u) (Q : HostNet F L a z) (R : HostNet F L b w)

def tip (t : slots x ⊕ slots y) := (G.units.place (portEnd G.diagram t)).1

def reach (v : G.V) : Finset Q.V :=
  (univ.filter fun t => G.tip t = v).image Q.tip

theorem mem_reach {v : G.V} {q : Q.V} :
    q ∈ G.reach Q v ↔ ∃ t, G.tip t = v ∧ Q.tip t = q := by simp [reach]

theorem reach_self (t : slots x ⊕ slots y) : Q.tip t ∈ G.reach Q (G.tip t) :=
  (mem_reach _ _).mpr ⟨t, rfl, rfl⟩

private theorem chain {K K' : ℕ} (hg : ∀ p, (G.reach Q p).card ≤ K)
    (hq : ∀ p, (Q.reach R p).card ≤ K') (v : G.V) : (G.reach R v).card ≤ K * K' := by
  have sub : G.reach R v ⊆ (G.reach Q v).biUnion (Q.reach R) := by
    intro t ht
    obtain ⟨i, rfl, rfl⟩ := (mem_reach _ _).mp ht
    exact mem_biUnion.mpr ⟨Q.tip i, reach_self _ _ i, reach_self _ _ i⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun t _ => hq t)).trans ?_
  simpa only [sum_const, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right K' (hg v)

def Tracks (K : ℕ) : Prop :=
  (∀ v, (Q.reach G v).card ≤ K) ∧ (∀ v, (G.reach Q v).card ≤ K * 2 ^ (h - a))

variable {G Q R} {K H : ℕ}

theorem Tracks.mono (p : G.Tracks Q K) (h : K ≤ H) : G.Tracks Q H :=
  ⟨fun v => (p.1 v).trans h, fun v => (p.2 v).trans (Nat.mul_le_mul_right _ h)⟩

theorem Tracks.trans (p : G.Tracks Q K) (q : Q.Tracks R H) (ha : a ≤ h) (hb : b ≤ a) :
    G.Tracks R (H * K) := by
  refine ⟨chain R Q G q.1 p.1, fun v => (chain G Q R p.2 q.2 v).trans_eq ?_⟩
  rw [show h - b = (h - a) + (a - b) by omega, pow_add]
  ring

/-- Individual stations can move to a neighbor's slots. -/
theorem tracks_of_slots {A : Type} [Fintype A] (f : Q.V ≃ G.V × A) (N : G.V → Finset G.V)
    (hN : ∀ u v, v ∈ N u → u ∈ N v) (hsize : ∀ v, (N v).card ≤ K)
    (hpos : 0 < H) (seats : Fintype.card Q.V ≤ H * 2 ^ (h - a) * Fintype.card G.V)
    (loc : ∀ t, (f (Q.tip t)).1 ∈ N (G.tip t)) : G.Tracks Q (K * H) := by
  constructor
  · intro q
    refine (card_le_card (t := N (f q).1) ?_).trans ((hsize _).trans (Nat.le_mul_of_pos_right _ hpos))
    intro v hv
    obtain ⟨t, rfl, rfl⟩ := (mem_reach _ _).mp hv
    exact hN _ _ (loc t)
  intro v
  have bound : Fintype.card A ≤ H * 2 ^ (h - a) := by
    rw [Fintype.card_congr f, Fintype.card_prod, mul_comm (Fintype.card G.V)] at seats
    exact Nat.le_of_mul_le_mul_right seats (Fintype.card_pos_iff.mpr ⟨v⟩)
  have sub : (G.reach Q v).image f ⊆ (N v) ×ˢ univ := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
    obtain ⟨t, rfl, rfl⟩ := (mem_reach _ _).mp hz
    exact mem_product.mpr ⟨loc t, mem_univ _⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ f.injective, card_product, card_univ] at hc
  rw [mul_assoc]
  exact hc.trans (Nat.mul_le_mul (hsize _) bound)

end Unification.OmegaNetworks.Compression.Packing.HostNet
end
