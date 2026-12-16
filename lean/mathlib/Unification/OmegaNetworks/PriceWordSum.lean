-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSorting

section
/-!
# Histograms and occurrence ranks for fixed alphabets

Run one prefix counter per symbol. At each position select the counter
for its own symbol. The alphabet and its bit encoding enter only the
constant in the bound.
-/

namespace Unification.OmegaNetworks.Compression.Control
open Install

def letters {I A : Type} {n : ℕ} (D : (I → Bool) → A) (x : Fin n × I → Bool) (i : Fin n) : A :=
  D (fun j => x (i, j))

def ranks {I A : Type} [DecidableEq A] (D : (I → Bool) → A) (h : ℕ)
    (x : Fin (2 ^ h) × I → Bool) (ij : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1))) : Bool :=
  bits (word (h + 1)) (Lookup.bits (h + 1) (Sum.elim
    (fun z => histogram (letters D x) z none) (rank (letters D x)) ij.1)) ij.2

def rankCost (I A : Type) [Fintype I] [Fintype A] :=
  7 * Fintype.card I + 2 ^ (Nat.clog 2 (Fintype.card A)) *
    (4 * Fintype.card I + localCost (Fintype.card I) + 1002) +
    localCost (1 + Fintype.card A + Fintype.card I) * (Fintype.card A + 1)

theorem predicate_bnet (F I : Type) [Field F] [Fintype I] (P : (I → Bool) → Bool) (n : ℕ) :
    BNet F (letters (n := n) P) (n * Fintype.card I + localCost (Fintype.card I) * n) := by
  classical
  have h : Depends (letters (n := n) P) (Fintype.card I) := by
    intro i
    refine ⟨Finset.univ.image (i, ·), Finset.card_image_le, fun x y h => ?_⟩
    exact congrArg P (funext fun j => h (i, j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simpa using h.bnet F

variable {I A : Type} {h t : ℕ}

private abbrev Source (I : Type) (h t : ℕ) :=
  (Fin (2 ^ h) × I) ⊕ (Fin (2 ^ t) × Option (Fin (2 ^ h)) × slots (word (h + 1)))

private def pick (D : (I → Bool) → A) (e : A ↪ Fin (2 ^ t)) (x : Source I h t → Bool)
    (ij : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1))) : Bool :=
  match ij.1 with
  | .inl z => x (.inr (e z, none, ij.2))
  | .inr i => x (.inr (e (letters D (x ∘ Sum.inl) i), some i, ij.2))

private theorem pick_depends [Fintype I] [Fintype A] (D : (I → Bool) → A) (e : A ↪ Fin (2 ^ t)) :
    Depends (pick (h := h) D e) (1 + Fintype.card A + Fintype.card I) := by
  classical
  rintro ⟨z | i, k⟩
  · exact ⟨{.inr (e z, none, k)}, by simp; omega, fun x y h => h _ (by simp)⟩
  · let s : Finset (Source I h t) := Finset.univ.image (fun z => Sum.inr (e z, some i, k))
    let r : Finset (Source I h t) := Finset.univ.image (fun j => Sum.inl (i, j))
    refine ⟨s ∪ r, ?_, fun x y H => ?_⟩
    · have hs : s.card ≤ Fintype.card A := Finset.card_image_le
      have hr : r.card ≤ Fintype.card I := Finset.card_image_le
      exact (Finset.card_union_le s r).trans (by omega)
    · have he : letters D (x ∘ Sum.inl) i = letters D (y ∘ Sum.inl) i :=
        congrArg D (funext fun j => H (.inl (i, j))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
      simp only [pick, he]
      exact H _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

private theorem cost_bound (N R T I A L M : ℕ) (hN : 0 < N) (hR : 0 < R) :
    5 * (N * I) + N * I + T * (3 * (N * I) + (N * I + L * N + 1000 * N * R)) +
      (N * I + T * ((N + 1) * R) + M * ((A + N) * R)) ≤
      (7 * I + T * (4 * I + L + 1002) + M * (A + 1)) * N * R := by
  have h : A + N ≤ (A + 1) * N := by nlinarith
  calc
    _ ≤ 5 * (N * I * R) + N * I * R + T * (3 * (N * I * R) + (N * I * R + L * N * R + 1000 * N * R)) +
        (N * I * R + T * ((2 * N) * R) + M * (((A + 1) * N) * R)) := by
      have hi := Nat.le_mul_of_pos_right (N * I) hR
      have hl := Nat.le_mul_of_pos_right (L * N) hR
      gcongr
      omega
    _ = _ := by ring

theorem ranks_bnet (F I A : Type) [Field F] [Fintype I] [Fintype A] [DecidableEq A]
    (D : (I → Bool) → A) (h : ℕ) :
    BNet F (ranks D h) (rankCost I A * 2 ^ h * (h + 1)) := by
  let t := Nat.clog 2 (Fintype.card A)
  have he : Fintype.card A ≤ Fintype.card (Fin (2 ^ t)) := by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le he)
  let P (z : Fin (2 ^ t)) (x : I → Bool) := decide (e (D x) = z)
  have hc := BNet.share t _ (fun z => (predicate_bnet F I (P z) (2 ^ h)).comp (prefix_bnet F h))
  have hh := ((BNet.id F (Fin (2 ^ h) × I)).pair hc).comp ((pick_depends (h := h) D e).bnet F)
  have ht := hh.mono (n := rankCost I A * 2 ^ h * (h + 1)) (by
    simp only [Source, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      card_slots, wd_word, rankCost, show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h]
    exact cost_bound (2 ^ h) (h + 1) (2 ^ t) _ _ _ _ (by positivity) (by omega))
  convert ht using 1
  funext x p
  have hz (z : A) (j : Option (Fin (2 ^ h))) :
      histogram (letters (P (e z)) x) true j = histogram (letters D x) z j := by
    unfold histogram
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [letters, P, decide_eq_true_eq, e.injective.eq_iff]
  rcases p with ⟨z | i, k⟩
  · change _ = bits (word (h + 1)) (Lookup.bits _ (histogram (letters (P (e z)) x) true none)) k
    rw [hz]; rfl
  · change _ = bits (word (h + 1))
      (Lookup.bits _ (histogram (letters (P (e (letters D x i))) x) true (some i))) k
    rw [hz]; rfl

end Unification.OmegaNetworks.Compression.Control
end

section
/-! # Comparing an encoded count to fixed thresholds -/

namespace Unification.OmegaNetworks.Compression.Control
open Install

variable (F : Type) [Field F]

private theorem threshold_test (h n : ℕ) :
    DNet F (word h) .bit (fun x => decide (Lookup.value h x ≤ n)) (1000 * (h + 1)) := by
  by_cases hn : n + 1 < 2 ^ h
  · have k := ((DNet.id F (word h)).par (Lookup.const_net F (word h) (Lookup.bits h (n + 1)))).pre
      (.unit' _)
    have t := k.comp (Coloring.lt_net F h)
    simpa only [Lookup.value_bits hn, Nat.lt_succ_iff] using t.mono (n := 1000 * (h + 1))
      (by simp; omega)
  · have e (x) : Lookup.value h x ≤ n := by have := value_lt h x; omega
    have t := (DNet.discard F (word h)).comp (Lookup.const_net F .bit true)
    simpa only [e, decide_true] using t.mono (n := 1000 * (h + 1)) (by simp [wd])

theorem threshold_one (h n : ℕ) :
    BNet F (fun (x : slots (word h) → Bool) (_ : Unit) => decide ((decode h x).val ≤ n))
      (1000 * (h + 1)) := by
  apply BNet.of_layout (a := word h) (b := .bit) (.refl _) (.refl _)
  convert threshold_test F h n using 1
  funext x
  change decide (Lookup.value h ((bits (word h)).symm (bits (word h) x)) ≤ n) = _
  rw [Equiv.symm_apply_apply]

theorem threshold_bnet (h : ℕ) :
    BNet F (fun (x : slots (word h) → Bool) (i : Fin (2 ^ h)) => decide ((decode h x).val ≤ i.val))
      (2000 * 2 ^ h * (h + 1)) := by
  have t := BNet.share h _ fun i => threshold_one F h i.val
  apply (t.rename (.refl _) (Equiv.prodUnique _ Unit)).mono
  rw [card_slots, wd_word]
  ring_nf
  omega

end Unification.OmegaNetworks.Compression.Control
end

section
/-! # Rounding repetition counts for a scalable substitution -/

namespace Unification.OmegaNetworks.Compression.Routing
open Finset

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Round each count up to a whole block, charging one extra block per
letter. Put the unused budget on the distinguished letter. -/
def rounded (a₀ : A) (m z : ℕ) (t : A → ℕ) (a : A) : ℕ :=
  t a / z + 1 + if a = a₀ then m - ∑ j, t j / z else 0

theorem rounded_mem (a₀ : A) {m z : ℕ} (hz : 0 < z)
    {t : A → ℕ} (ht : t ∈ histograms A (m * z)) :
    rounded a₀ m z t ∈ histograms A (m + Fintype.card A) := by
  have hs : ∑ a, t a / z ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hz
    rw [sum_mul, ← mem_histograms.mp ht]
    exact sum_le_sum fun a _ => Nat.div_mul_le_self _ _
  apply mem_histograms.mpr
  simp only [rounded, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    mul_one, sum_ite_eq', mem_univ, ite_true]
  omega

theorem rounded_covers (a₀ : A) (m : ℕ) {z : ℕ} (hz : 0 < z) (t : A → ℕ) (a : A) :
    t a ≤ rounded a₀ m z t a * z := by
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ _ hz).le.trans (Nat.mul_le_mul_left z (Nat.le_add_right _ _))

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Local coefficients of a rounded substitution

Occurrences of each letter use consecutive addresses. All addresses
left over after rounding contract to the scalar one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.WordSum

open Finset Control

variable {K S X Y A : Type} [Field K] [Fintype A] [DecidableEq A] {n : ℕ}

def profile (a₀ : A) (m z : ℕ) (w : Fin n → A) : A → ℕ :=
  rounded a₀ m z (fun a => histogram w a none)

theorem profile_mem (a₀ : A) {m z : ℕ} (hn : n = m * z) (hz : 0 < z) (w : Fin n → A) :
    profile a₀ m z w ∈ histograms A (m + Fintype.card A) := by
  apply rounded_mem a₀ hz
  rw [mem_histograms, ← hn]
  simpa only [histogram_none, card_univ, Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := w) (by simp)).symm

abbrev Address (z : ℕ) (t : A → ℕ) := Σ a : A, Fin (t a * z)

variable [Inhabited Y]

/-- Values on out-of-range addresses only matter for rejected profiles. -/
def factor (L : A → S → X → Y → K) (U : A → S → Y → K)
    (z : ℕ) (w : Fin n → A) (t : A → ℕ) (s : S) (x : Fin n → X) (y : Address z t → Y) : K :=
  (∏ i, L (w i) s (x i) (if h : rank w i < t (w i) * z then y ⟨w i, ⟨rank w i, h⟩⟩ else default)) *
    ∏ u : Address z t, if histogram w u.1 none ≤ u.2.val then U u.1 s (y u) else 1

variable [Fintype S] [DecidableEq S] [Fintype Y]
  (P : A → (S → Y) → K) (L : A → S → X → Y → K) (U : A → S → Y → K)
  (hU : ∀ a, ∑ y, (∏ s, U a s (y s)) * P a y = 1)

include hU in
private theorem contract (w : Fin n → A) {z : ℕ} (t : A → ℕ)
    (ht : ∀ a, histogram w a none ≤ t a * z) (x : Fin n → S → X) :
    (∑ y : Address z t → S → Y,
      (∏ s, factor L U z w t s (fun i => x i s) (fun u => y u s)) * ∏ u, P u.1 (y u)) =
      ∏ i, ∑ y, (∏ s, L (w i) s (x i s) (y s)) * P (w i) y := by
  classical
  have ok (i) := (rank_lt w i).trans_le (ht (w i))
  let send (i : Fin n) : Address z t := ⟨w i, ⟨rank w i, ok i⟩⟩
  have inj : Function.Injective send := fun i j h =>
    rank_injective w (congrArg (fun u : Address z t => (u.1, u.2.val)) h)
  let unused (u : Address z t) := histogram w u.1 none ≤ u.2.val
  have used (i) : ¬ unused (send i) := (rank_lt w i).not_ge
  have spare {u} (hu : u ∉ univ.image send) : unused u := by
    by_contra h
    obtain ⟨i, hi, hr⟩ := (rank_range w u.1 u.2.val).mpr (lt_of_not_ge h)
    refine hu (mem_image.mpr ⟨i, mem_univ _, Sigma.ext hi ?_⟩)
    exact (Fin.heq_ext_iff (congrArg (fun a => t a * z) hi)).mpr hr
  let row (s : S) (u : Address z t) (v : Y) :=
    (∏ i, if send i = u then L (w i) s (x i s) v else 1) *
      if unused u then U u.1 s v else 1
  have split (s) (y : Address z t → Y) :
      factor L U z w t s (fun i => x i s) y = ∏ u, row s u (y u) := by
    unfold row
    rw [prod_mul_distrib, prod_comm]
    simp only [factor, dite_eq_left (ok _), prod_ite_eq, mem_univ, ite_true]
    rfl
  let weight (u : Address z t) (v : S → Y) := (∏ s, row s u (v s)) * P u.1 v
  have factors (y : Address z t → S → Y) :
      (∏ s, factor L U z w t s (fun i => x i s) (fun u => y u s)) * (∏ u, P u.1 (y u)) =
        ∏ u, weight u (y u) := by
    simp_rw [split]
    rw [prod_comm, ← prod_mul_distrib]
  simp_rw [factors]
  rw [← Fintype.prod_sum weight]
  have empty (u) (_ : u ∈ univ) (hu : u ∉ univ.image send) : ∑ y, weight u y = 1 := by
    have hne (i) : send i ≠ u := fun he => hu (mem_image.mpr ⟨i, mem_univ _, he⟩)
    simpa only [weight, row, hne, ite_false, prod_const_one, spare hu, ite_true, one_mul] using hU u.1
  rw [← prod_subset (subset_univ _) empty, prod_image inj.injOn]
  apply prod_congr rfl
  intro i _
  simp only [weight, row, inj.eq_iff, prod_ite_eq', mem_univ, ite_true, used, ite_false, mul_one]
  rfl

include hU in
/-- Separate the outer histogram from the selector word. Exactly one
histogram contributes per word. The identity does not divide by a
multiplicity and holds in positive characteristic. -/
theorem expand (T : (S → X) → K)
    (hT : ∀ x, T x = ∑ a, ∑ y, (∏ s, L a s (x s) (y s)) * P a y)
    (a₀ : A) {m z : ℕ} (hn : n = m * z) (hz : 0 < z) (x : Fin n → S → X) :
    (∏ i, T (x i)) =
      ∑ t : ↥(histograms A (m + Fintype.card A)), ∑ w : Fin n → A,
        if profile a₀ m z w = t.val then
          ∑ y : Address z t.val → S → Y,
            (∏ s, factor L U z w t.val s (fun i => x i s) (fun u => y u s)) *
              ∏ u, P u.1 (y u)
        else 0 := by
  classical
  rw [sum_comm]
  simp_rw [hT]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  let t : ↥(histograms A (m + Fintype.card A)) := ⟨profile a₀ m z w, profile_mem a₀ hn hz w⟩
  rw [Fintype.sum_eq_single t]
  · rw [ite_eq_left (show profile a₀ m z w = t.val from rfl)]
    exact (contract P L U hU w t.val (rounded_covers a₀ m hz _) x).symm
  · intro u hu
    exact ite_eq_right (fun he => hu (Subtype.ext he.symm))

end Unification.OmegaNetworks.Compression.Routing.WordSum
end

/-!
# Checking a rounded profile

The total count fixes the distinguished letter. Every other count can
be checked in a separate table on just one logarithmic-width counter.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.WordSum

open Control Install Finset

variable {K A R : Type} [Field K] [Fintype A] [DecidableEq A] [Fintype R]
  (a₀ : A) (D : (R → Bool) → A)

private theorem profile_eq {m z n : ℕ} (hn : n = m * z) (hz : 0 < z)
    (t : ↥(histograms A (m + Fintype.card A))) (w : Fin n → A) :
    profile a₀ m z w = t.val ↔ ∀ a ≠ a₀, histogram w a none / z + 1 = t.val a := by
  have e (a : A) (ha : a ≠ a₀) : profile a₀ m z w a = histogram w a none / z + 1 := by
    simp [profile, rounded, ha]
  constructor
  · exact fun he a ha => (e a ha).symm.trans (congrFun he a)
  · intro h
    have h' (a : A) (ha : a ≠ a₀) : profile a₀ m z w a = t.val a := (e a ha).trans (h a ha)
    funext a
    by_cases ha : a ≠ a₀
    · exact h' a ha
    have : a = a₀ := not_ne_iff.mp ha
    subst a
    have hs := (mem_histograms.mp (profile_mem a₀ hn hz w)).trans (mem_histograms.mp t.property).symm
    rw [← sum_erase_add univ _ (mem_univ a₀), ← sum_erase_add univ _ (mem_univ a₀),
      sum_congr rfl (fun i hi => h' i (mem_erase.mp hi).1)] at hs
    exact add_left_cancel hs

/-- Tests on all counters cost linear times logarithmic in the number
of positions, for each fixed alphabet and encoding. -/
theorem check_net : ∃ B : ℕ, ∀ h m z : ℕ, 2 ^ h = m * z → 0 < z →
    ∀ t : ↥(histograms A (m + Fintype.card A)),
      Weight K (fun x : Fin (2 ^ h) × R → Bool =>
        if profile a₀ m z (letters D x) = t.val then 1 else 0) (B * 2 ^ h * (h + 1)) := by
  let B := rankCost R A + Fintype.card A + 20
  refine ⟨Fintype.card R + Fintype.card A * (5 * Fintype.card R + B), fun h m z hn hz t => ?_⟩
  let test (a : A) (x : Fin (2 ^ h) × R → Bool) :=
    if a ≠ a₀ → histogram (letters D x) a none / z + 1 = t.val a then (1 : K) else 0
  have one (a : A) : Weight K (test a) (B * 2 ^ h * (h + 1)) := by
    let q (x : slots (word (h + 1)) → Bool) :=
      if a ≠ a₀ → (decode (h + 1) x).val / z + 1 = t.val a then (1 : K) else 0
    let select (i : slots (word (h + 1))) : (A ⊕ Fin (2 ^ h)) × slots (word (h + 1)) := (.inl a, i)
    have H := (ranks_bnet K R A D h).weight ((Weight.dense K _ q).pull select)
    have he : (fun x => q (x ∘ select)) ∘ ranks D h = test a := by
      funext x
      have hc : histogram (letters D x) a none < 2 ^ (h + 1) :=
        (histogram_le _ _ _).trans_lt (by exact pow_lt_pow_right₀ (by decide) (by omega))
      change q (bits (word (h + 1)) (Lookup.bits (h + 1) (histogram (letters D x) a none))) = _
      simp [q, test, decode, index, Lookup.value_bits hc]
    rw [he] at H
    apply H.mono
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_slots, wd_word, B,
      show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h, pow_succ]
    have hp : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
    nlinarith only [Nat.mul_le_mul_right (Fintype.card A * (h + 1)) hp,
      Nat.mul_le_mul_right (h + 1) hp, Nat.zero_le (2 ^ h * h)]
  have hv : (fun x => ∏ a, test a x) =
      (fun x => if profile a₀ m z (letters D x) = t.val then (1 : K) else 0) := by
    funext x
    simp only [profile_eq a₀ hn hz]
    by_cases hp : ∀ a ≠ a₀, histogram (letters D x) a none / z + 1 = t.val a
    · rw [ite_eq_left hp]
      exact prod_eq_one fun a _ => ite_eq_left (hp a)
    · rw [ite_eq_right hp]
      obtain ⟨a, ha⟩ := not_forall.mp hp
      exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  rw [← hv]
  apply (Weight.finite_product test one).mono
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

end Unification.OmegaNetworks.Compression.Routing.WordSum
end

/-! # Access to the supply bits selected by a word -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.WordSum

open Install Control

abbrev Row (h : ℕ) := Fin (2 ^ h)

variable {A R B C K : Type}

abbrev Input (R B C : Type) (h z : ℕ) (t : A → ℕ) :=
  (Row h × (R ⊕ B)) ⊕ (Address z t × C)

abbrev Work (R B C : Type) (h z : ℕ) (t : A → ℕ) :=
  Input R B C h z t ⊕ ((A ⊕ Row h) × slots (word (h + 1)))

def scale (h : ℕ) := 2 ^ h * (h + 1) ^ 3

theorem rows_le (h : ℕ) : 2 ^ h ≤ scale h := Nat.le_mul_of_pos_right _ (by positivity)

theorem rows_succ_le (h : ℕ) : 2 ^ (h + 1) ≤ 2 * scale h := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (rows_le h)

private theorem row_bits (h : ℕ) : 2 ^ h * (h + 1) ≤ scale h := by
  unfold scale
  ring_nf
  omega

variable [Field K] [Fintype A] [DecidableEq A] [Fintype R] [Fintype B] [Fintype C]
  {h z : ℕ} {t : A → ℕ}

omit [DecidableEq A] in
theorem work_size :
    ∃ M : ℕ, ∀ (h z : ℕ) (t : A → ℕ), (∀ a, t a * z ≤ 2 ^ (h + 1)) →
      Fintype.card (Work R B C h z t) ≤ M * scale h := by
  refine ⟨Fintype.card R + Fintype.card B + 2 * Fintype.card A * Fintype.card C +
    (Fintype.card A + 1), fun h z t ht => ?_⟩
  have ha : Fintype.card (Address z t) ≤ Fintype.card A * (2 * scale h) := by
    rw [Fintype.card_sigma]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (ht a).trans (rows_succ_le h))
  have hi : Fintype.card A + 2 ^ h ≤ (Fintype.card A + 1) * 2 ^ h := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
  simp only [Work, Input, Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word,
    show Fintype.card (slots .bit) = 1 from rfl, Nat.add_comm 1 h]
  calc
    _ ≤ scale h * (Fintype.card R + Fintype.card B) +
        (Fintype.card A * (2 * scale h)) * Fintype.card C +
        ((Fintype.card A + 1) * 2 ^ h) * (h + 1) := by gcongr; exact rows_le h
    _ ≤ _ := by
      have := Nat.mul_le_mul_left (Fintype.card A + 1) (row_bits h)
      ring_nf at this ⊢
      omega

def prepare (D : (R → Bool) → A) (v : Input R B C h z t → Bool) : Work R B C h z t → Bool :=
  Sum.elim v (ranks D h (fun ij => v (.inl (ij.1, .inl ij.2))))

theorem prepare_net (D : (R → Bool) → A) {M : ℕ} (hm : Fintype.card (Work R B C h z t) ≤ M * scale h) :
    BNet K (prepare (B := B) (C := C) (h := h) (z := z) (t := t) D)
      ((7 * M + 2 * Fintype.card R + rankCost R A) * scale h) := by
  let sel (p : Row h × R) : Input R B C h z t := .inl (p.1, .inl p.2)
  apply ((BNet.id K _).pair ((ranks_bnet K R A D h).pull sel)).mono
  have hc : Fintype.card (Input R B C h z t) ≤ M * scale h :=
    (Fintype.card_le_of_injective Sum.inl Sum.inl_injective).trans hm
  rw [Fintype.card_prod, Fintype.card_fin]
  have := Nat.mul_le_mul_right (Fintype.card R) (rows_le h)
  have hk := Nat.mul_le_mul_left (rankCost R A) (row_bits h)
  ring_nf at this hk hc ⊢
  omega

def load (v : Work R B C h z t → Bool) (a : A) (j : ℕ) (c : C) : Bool :=
  if hj : j < t a * z then v (.inl (.inr (⟨a, ⟨j, hj⟩⟩, c))) else false

def number (v : Work R B C h z t → Bool) (i : A ⊕ Row h) : ℕ :=
  (decode (h + 1) (fun j => v (.inr (i, j)))).val

omit [Fintype R] [Fintype B] [Fintype C] [Fintype A] in
theorem number_prepare (D : (R → Bool) → A) (v : Input R B C h z t → Bool) (i : A ⊕ Row h) :
    number (prepare D v) i =
      let w := fun j => D (fun k => v (.inl (j, .inl k)))
      Sum.elim (fun a => histogram w a none) (rank w) i := by
  let w := fun j => D (fun k => v (.inl (j, .inl k)))
  let n := Sum.elim (fun a => histogram w a none) (rank w) i
  have hn : n ≤ 2 ^ h := by
    cases i <;> exact histogram_le w _ _
  have hr : n < 2 ^ (h + 1) := by
    rw [pow_succ]
    have : 0 < 2 ^ h := by positivity
    omega
  change ((decode (h + 1)) ((decode (h + 1)).symm ⟨n, hr⟩)).val = n
  rw [Equiv.apply_symm_apply]

def up (i : Row h) : Row (h + 1) := ⟨i, by rw [pow_succ]; have := i.isLt; omega⟩

private def down (i : Row (h + 1)) : Row h := if hi : i.val < 2 ^ h then ⟨i, hi⟩ else 0

private abbrev Buffer (h : ℕ) := Row (h + 1) ⊕ (Row (h + 1) × slots (word (h + 1)))

private def buf (a : A) (c : C) (v : Work R B C h z t → Bool) : Buffer h → Bool
  | .inl j => load v a j c
  | .inr p => v (.inr (.inr (down p.1), p.2))

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
private theorem buf_depends (a : A) (c : C) :
    Depends (buf (R := R) (B := B) (h := h) (z := z) (t := t) a c) 1 := by
  classical
  intro k
  cases k with
  | inl i =>
    by_cases he : i.val < t a * z
    · refine ⟨{.inl (.inr (⟨a, ⟨i, he⟩⟩, c))}, by simp, fun x y hxy => ?_⟩
      simp only [buf, load, he, dite_true]
      exact hxy _ (by simp)
    · exact ⟨∅, by simp, fun x y _ => by simp [buf, load, he]⟩
  | inr p => exact ⟨{.inr (.inr (down p.1), p.2)}, by simp, fun x y hxy => hxy _ (by simp)⟩

/-- Run one batched read for each possible letter and payload bit. -/
def fetchColumn (ac : A × C) (v : Work R B C h z t → Bool) : Row (h + 1) → Bool :=
  read (h + 1) (buf ac.1 ac.2 v)

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
theorem fetchColumn_up (a : A) (c : C) (v : Work R B C h z t → Bool) (i : Row h) :
    fetchColumn (a, c) v (up i) = load v a (number v (.inr i)) c := by
  have hd : down (up i) = i := by simp [up, down, i.isLt]
  simp only [fetchColumn, Control.read, buf, hd, number]

omit [DecidableEq A] in
theorem column_net {M : ℕ} (hm : Fintype.card (Work R B C h z t) ≤ M * scale h) (ac : A × C) :
    BNet K (fetchColumn (R := R) (B := B) (h := h) (z := z) (t := t) ac)
      ((M + 4 * localCost 1 + 160000) * scale h) := by
  apply (((buf_depends ac.1 ac.2).bnet K).comp (read_net K (h + 1))).mono
  have hb : Fintype.card (Buffer h) ≤ 4 * scale h := by
    unfold Buffer
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    unfold scale
    ring_nf
    omega
  have hr : 10000 * 2 ^ (h + 1) * (h + 1 + 1) ^ 3 ≤ 160000 * scale h := by
    unfold scale
    ring_nf
    omega
  have hb' := Nat.mul_le_mul_left (localCost 1) hb
  ring_nf at hm hb' hr ⊢
  omega

end Unification.OmegaNetworks.Compression.Routing.WordSum
end

/-!
# Trivalent implementation of a local rounded-word factor

All bit alphabets are fixed. Query every payload column in parallel,
then select the letter and apply its kernel in a fixed-arity table.
Unused supplies are handled by thresholds on the per-letter counts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing.WordSum

open Install Control

variable {K A R B C S : Type} [Field K] [Fintype A] [DecidableEq A]
  [Fintype R] [Fintype B] [Fintype C] {h z : ℕ} {t : A → ℕ}

private def active (L : A → (B → Bool) → (C → Bool) → K) (D : (R → Bool) → A)
    (v : Work R B C h z t → Bool) :=
  ∏ i : Row h,
    let a := D (fun r => v (.inl (.inl (i, .inl r))))
    L a (fun b => v (.inl (.inl (i, .inr b)))) (load v a (number v (.inr i)))

omit [DecidableEq A] in
private theorem active_net (D : (R → Bool) → A) (M : ℕ) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), Fintype.card (Work R B C h z t) ≤ M * scale h →
      ∀ L : A → (B → Bool) → (C → Bool) → K,
        Weight K (active (h := h) (z := z) (t := t) L D) (N * scale h) := by
  let J := A × C
  let Q := (R ⊕ B) ⊕ J
  let n := M + 4 * localCost 1 + 160000
  let q := 8 * 2 ^ Fintype.card Q
  refine ⟨8 * M + Fintype.card J * (5 * M + n + 2) + 2 * Fintype.card Q + q,
    fun h z t hm L => ?_⟩
  let W := Work R B C h z t
  let cols := BNet.finite_share _ (fun j : J => column_net (K := K) hm j)
  let e (ij : Row h × Q) : W ⊕ (J × Row (h + 1)) :=
    Sum.elim (fun k => .inl (.inl (.inl (ij.1, k)))) (fun k => .inr (k, up ij.1)) ij.2
  let table (v : Q → Bool) :=
    let a := D (fun r => v (.inl (.inl r)))
    L a (fun b => v (.inl (.inr b))) (fun c => v (.inr (a, c)))
  have net := ((BNet.id K W).pair cols).weight (((Weight.dense K Q table).prod h).pull e)
  convert net.mono (n := (8 * M + Fintype.card J * (5 * M + n + 2) +
    2 * Fintype.card Q + q) * scale h) ?_ using 1
  · funext v
    simp only [active, Function.comp_def, table, e, Sum.elim_inl, Sum.elim_inr, id_eq, fetchColumn_up]
  · change 5 * Fintype.card W + Fintype.card W +
      (Fintype.card W + Fintype.card J * (5 * Fintype.card W + n * scale h)) +
      (Fintype.card (W ⊕ (J × Row (h + 1))) + 2 * Fintype.card (Row h × Q) + 2 ^ h * q) ≤ _
    have hc : Fintype.card (W ⊕ (J × Row (h + 1))) =
        Fintype.card W + Fintype.card J * 2 ^ (h + 1) := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hc, show Fintype.card (Row h × Q) = 2 ^ h * Fintype.card Q by
      rw [Fintype.card_prod, Fintype.card_fin]]
    change Fintype.card W ≤ _ at hm
    have h₁ := Nat.mul_le_mul_left (Fintype.card J) hm
    have h₂ := Nat.mul_le_mul_left (Fintype.card J) (rows_succ_le h)
    have h₃ := Nat.mul_le_mul_right (Fintype.card Q) (rows_le h)
    have h₄ := Nat.mul_le_mul_right q (rows_le h)
    ring_nf at hm h₁ h₂ h₃ h₄ ⊢
    omega

private def extra (a : A) (U : (C → Bool) → K) (v : Work R B C h z t → Bool) :=
  ∏ j : Row (h + 1), if j.val < t a * z then
    if number v (.inl a) ≤ j.val then U (load v a j.val) else 1 else 1

private def flags (a : A) (v : Work R B C h z t ⊕ Row (h + 1) → Bool)
    (p : Row (h + 1) × (Unit ⊕ C)) : Bool :=
  if hj : p.1.val < t a * z then
    Sum.elim (fun _ => v (.inr p.1)) (fun c => v (.inl (.inl (.inr (⟨a, ⟨p.1.val, hj⟩⟩, c))))) p.2
  else false

omit [DecidableEq A] [Fintype A] [Fintype R] [Fintype B] [Fintype C] in
private theorem flags_depends (a : A) :
    Depends (flags (R := R) (B := B) (C := C) (h := h) (z := z) (t := t) a) 1 := by
  classical
  rintro ⟨j, k⟩
  by_cases hj : j.val < t a * z
  · cases k with
    | inl u =>
      refine ⟨{.inr j}, by simp, fun x y he => ?_⟩
      simp only [flags, hj, dite_true, Sum.elim_inl]
      exact he _ (by simp)
    | inr c =>
      refine ⟨{.inl (.inl (.inr (⟨a, ⟨j.val, hj⟩⟩, c)))}, by simp, fun x y he => ?_⟩
      simp only [flags, hj, dite_true, Sum.elim_inr]
      exact he _ (by simp)
  · exact ⟨∅, by simp, fun x y _ => by simp [flags, hj]⟩

omit [DecidableEq A] in
private theorem extra_net (M : ℕ) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), Fintype.card (Work R B C h z t) ≤ M * scale h →
      ∀ (a : A) (U : (C → Bool) → K),
        Weight K (extra (R := R) (B := B) (h := h) (z := z) (t := t) a U) (N * scale h) := by
  let q := 8 * 2 ^ Fintype.card (Unit ⊕ C)
  refine ⟨8 * M + 8004 + 2 * (localCost 1 * Fintype.card (Unit ⊕ C) + q), fun h z t hm a U => ?_⟩
  let W := Work R B C h z t
  let e (k : slots (word (h + 1))) : W := .inr (.inl a, k)
  let table (v : Unit ⊕ C → Bool) := if v (.inl ()) then U (v ∘ Sum.inr) else 1
  have ht := (BNet.id K W).pair ((threshold_bnet K (h + 1)).pull e)
  have net := (ht.comp ((flags_depends a).bnet K)).weight ((Weight.dense K _ table).prod (h + 1))
  convert net.mono (n := (8 * M + 8004 + 2 * (localCost 1 * Fintype.card (Unit ⊕ C) + q)) *
    scale h) ?_ using 1
  · funext v
    unfold extra
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j.val < t a * z
    · have hl : load v a j.val = fun c => v (.inl (.inr (⟨a, ⟨j.val, hj⟩⟩, c))) := by
        funext c
        simp [load, hj]
      simp [table, flags, e, number, Function.comp_def, hj, hl]
    · simp [table, flags, hj]
  · change 5 * Fintype.card W + Fintype.card W + (Fintype.card W +
        2 * Fintype.card (slots (word (h + 1))) + 2000 * 2 ^ (h + 1) * (h + 1 + 1)) +
      (Fintype.card (W ⊕ Row (h + 1)) + localCost 1 * Fintype.card (Row (h + 1) × (Unit ⊕ C))) +
      2 ^ (h + 1) * q ≤ _
    rw [card_slots, wd_word,
      show Fintype.card (W ⊕ Row (h + 1)) = Fintype.card W + 2 ^ (h + 1) by
        rw [Fintype.card_sum, Fintype.card_fin],
      show Fintype.card (Row (h + 1) × (Unit ⊕ C)) = 2 ^ (h + 1) * Fintype.card (Unit ⊕ C) by
        rw [Fintype.card_prod, Fintype.card_fin]]
    change Fintype.card W ≤ _ at hm
    have hh : h + 1 ≤ scale h := by
      have hp := Nat.lt_two_pow_self (n := h)
      exact Nat.le_trans hp (rows_le h)
    have ht : 2000 * 2 ^ (h + 1) * (h + 1 + 1) ≤ 8000 * scale h := by
      unfold scale
      ring_nf
      omega
    have hk := Nat.mul_le_mul_right (1 + localCost 1 * Fintype.card (Unit ⊕ C) + q) (rows_succ_le h)
    ring_nf at hh ht hk hm ⊢
    omega

private theorem prod_prefix {m n : ℕ} (hm : m ≤ n) (f : ℕ → K) :
    (∏ i : Fin n, if i.val < m then f i.val else 1) = ∏ i : Fin m, f i.val := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Fin.prod_univ_add]
  simp

omit [Fintype R] [Fintype B] [Fintype C] in
private theorem factor_eq (L : A → S → (B → Bool) → (C → Bool) → K) (U : A → S → (C → Bool) → K)
    (D : (R → Bool) → A) (ht : ∀ a, t a * z ≤ 2 ^ (h + 1)) (s : S)
    (v : Input R B C h z t → Bool) :
    factor L U z (fun i => D (fun k => v (.inl (i, .inl k)))) t s
      (fun i b => v (.inl (i, .inr b))) (fun j c => v (.inr (j, c))) =
      active (fun a => L a s) D (prepare D v) * ∏ a, extra a (U a s) (prepare D v) := by
  have hload (a : A) (j : ℕ) : load (prepare D v) a j =
      if hj : j < t a * z then (fun c => v (.inr (⟨a, ⟨j, hj⟩⟩, c))) else default := by
    funext c
    by_cases hj : j < t a * z <;> simp [load, prepare, hj]
  unfold factor
  apply congrArg₂ (· * ·)
  · simp only [active, number_prepare, Sum.elim_inr, hload]
    rfl
  · rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro a _
    unfold extra
    rw [prod_prefix (ht a) (fun j => if number (prepare D v) (.inl a) ≤ j then
      U a s (load (prepare D v) a j) else 1)]
    apply Finset.prod_congr rfl
    intro j _
    simp only [number_prepare, Sum.elim_inl, hload, dite_eq_left j.isLt]

/-- The constant is independent of the site, histogram, power and
batch length. Invalid addresses read the all-false word. -/
theorem factor_net (L : A → S → (B → Bool) → (C → Bool) → K) (U : A → S → (C → Bool) → K)
    (D : (R → Bool) → A) :
    ∃ N : ℕ, ∀ h z (t : A → ℕ), (∀ a, t a * z ≤ 2 ^ (h + 1)) → ∀ s,
      Weight K (fun v : Input R B C h z t → Bool =>
        factor L U z (fun i => D (fun k => v (.inl (i, .inl k)))) t s
          (fun i b => v (.inl (i, .inr b))) (fun j c => v (.inr (j, c))))
        (N * 2 ^ h * (h + 1) ^ 3) := by
  obtain ⟨M, hM⟩ := work_size (A := A) (R := R) (B := B) (C := C)
  obtain ⟨N, hN⟩ := active_net (K := K) (B := B) (C := C) D M
  obtain ⟨P, hP⟩ := extra_net (K := K) (A := A) (R := R) (B := B) (C := C) M
  let cost := 13 * M + 2 * Fintype.card R + rankCost R A + N + Fintype.card A * (5 * M + P)
  refine ⟨cost, fun h z t ht s => ?_⟩
  have hm := hM h z t ht
  have ha := hN h z t hm (fun a => L a s)
  have he := Weight.finite_product _ (fun a => hP h z t hm a (U a s))
  have net := (prepare_net (K := K) D hm).weight (ha.mul he)
  rw [mul_assoc]
  change Weight K _ (cost * scale h)
  convert net.mono (n := cost * scale h) ?_ using 1
  · exact funext (factor_eq L U D ht s)
  · have := Nat.mul_le_mul_left (Fintype.card A) hm
    unfold cost
    ring_nf at hm this ⊢
    omega

end Unification.OmegaNetworks.Compression.Routing.WordSum
end
