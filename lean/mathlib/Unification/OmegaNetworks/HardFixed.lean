-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardParameters
import Unification.OmegaNetworks.HardSumOut
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Logic.Equiv.Fintype

section
/-! # Rounding repetition counts for a scalable substitution -/

namespace Unification.OmegaNetworks.Routing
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

end Unification.OmegaNetworks.Routing
end

/-!
# Local coefficients of a rounded substitution

Occurrences of each letter use consecutive addresses. All addresses
left over after rounding contract to the scalar one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.WordSum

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

end Unification.OmegaNetworks.Routing.WordSum
end

/-!
# Checking a rounded profile

The total count fixes the distinguished letter. Every other count can
be checked in a separate table on just one logarithmic-width counter.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.WordSum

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

end Unification.OmegaNetworks.Routing.WordSum
end

/-! # Exact coverage at arbitrary scale with a fixed selector set -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Proposal

open Spectral Stock Finset

variable {K S B I E J : Type} [Field K] [Fintype S] [Fintype B] [DecidableEq S]
  [DecidableEq B] [Nonempty S] [Fintype I] [Fintype E] [Fintype J]
  [DecidableEq I] [DecidableEq E] [DecidableEq J] {T : J → Tensor K S} {H : ℝ}

/-- After fixing the number of blocks, every positive tensor power
uses the same selector alphabet of rounded histograms. -/
theorem flex_covers (q : Proposal T H) (g : J → I ⊕ E) (u : Finset J) (m : ℕ)
    (hd : ∀ j ∈ q.demand, ∃ i, g j = .inl i) (hu : (2 : Tensor K S) ≤ ∏ j ∈ u, T j)
    (n : S → B) (U : I ⊕ E → Tensor K B) (he : ∀ j, Tensor.place n (T j) = U (g j))
    (hT : ∀ j, 1 ≤ T j) (hm : 0 < m) (z : ℕ) (hz : 0 < z) :
    (q.flex g u m).Covers (fun i => U (.inl i) ^ z) (fun e => U (.inr e) ^ z) := by
  classical
  let : MulLeftMono (Tensor K S) := ⟨fun c a b h => Tensor.mul_le_mul_left _ _ _ h⟩
  let V j := bundle T (q.orders j)
  have hV (j) : 1 ≤ V j := by
    apply one_le_prod
    intro i _
    have h := pow_le_pow_left' (hT i) (q.orders j i)
    rw [one_pow] at h
    exact h
  let l := m + Fintype.card q.move.letter
  have round (t) (ht : t ∈ histograms q.move.letter (m * z)) :
      ∃ h ∈ histograms q.move.letter l, bundle V t ≤ (bundle V h) ^ z := by
    have hpos : 0 < ∑ i, t i := by rw [mem_histograms.mp ht]; exact Nat.mul_pos hm hz
    obtain ⟨a, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine ⟨rounded a m z t, rounded_mem a hz ht, ?_⟩
    rw [bundle, bundle, ← prod_pow]
    exact prod_le_prod fun i _ => by
      rw [← pow_mul]
      exact pow_le_pow_right' (hV i) (rounded_covers a m hz t i)
  have cmp := q.batch_scaled u hu m l z (Nat.le_add_right _ _) round
  refine q.place_trade g u m l hd (fun j => T j ^ z) n (fun j => U j ^ z) ?_ ?_
  · intro j
    have aux (k : ℕ) : Tensor.place n (T j ^ k) = U (g j) ^ k := by
      induction k with
      | zero => simp [Tensor.place_one]
      | succ k ih => rw [pow_succ, Tensor.place_mul, ih, he, pow_succ]
    exact aux z
  · have hp (t) : bundle (fun j => T j ^ z) t = (bundle T t) ^ z := by
      rw [bundle, bundle, ← prod_pow]
      exact prod_congr rfl (fun i _ => pow_right_comm _ _ _)
    simpa only [hp] using cmp

end Unification.OmegaNetworks.Routing.Proposal
end

/-!
# A fixed local decision at every center

A price vector restricted to a shape determines whether it acts and
what it does. Acting at every enabled center avoids testing a global
average or computing a packing in the protocol.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral
open scoped Classical

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (a : Atlas N A M ρ)

namespace Atlas

def Enabled (s : Shape N) (p : s.2.Goods A → ℝ) : Prop :=
  ∃ q ∈ a.menu s, q.demand ⊆ s.2.demands A ∧ q.demand.Nonempty ∧ q.Works a.margin p

def select (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) : s.Move A :=
  Classical.choose h

theorem selected (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) :
    let q := a.select s p h
    q ∈ a.menu s ∧ q.demand ⊆ s.2.demands A ∧ q.demand.Nonempty ∧ q.Works a.margin p :=
  Classical.choose_spec h

/-- The extra supply for rounding each symbol costs at most half the saving. -/
def Room (m : ℕ) : Prop :=
  ∀ s q, q ∈ a.menu s → Fintype.card q.move.letter ≤ m ∧
    ∀ p : s.2.Goods A → ℝ, p ≤ (fun _ => (M : ℝ)) →
      (Fintype.card q.move.letter : ℝ) * q.move.block * (∑ j ∈ q.demand, p j) ≤ m * (a.margin / 2)

theorem room : ∃ m₀ : ℕ, ∀ m ≥ m₀, a.Room m := by
  obtain ⟨C, hC⟩ := a.bound (fun _ q => Fintype.card q.move.letter)
  obtain ⟨D, hD⟩ := a.bound (fun _ q => Fintype.card q.move.letter * q.move.block * q.demand.card * M)
  obtain ⟨t, ht⟩ := exists_nat_gt ((D : ℝ) / (a.margin / 2))
  refine ⟨max C t, fun m hm s q hq => ⟨(hC _ _ hq).trans ((le_max_left _ _).trans hm), ?_⟩⟩
  intro p hp
  calc
    _ ≤ (Fintype.card q.move.letter : ℝ) * q.move.block * (q.demand.card * M) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using Finset.sum_le_sum (s := q.demand) fun i _ => hp i
    _ ≤ (D : ℝ) := by rw [← mul_assoc]; exact_mod_cast hD _ _ hq
    _ ≤ _ := (div_le_iff₀ (half_pos a.positive)).mp (ht.le.trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hm)))

end Atlas

namespace Market

variable (b : Market I N) (p : b.Request A → ℝ)

def active : Finset I := Finset.univ.filter fun i => a.Enabled (b.code i) (b.rates A p ∘ b.assign A i)

def moveAt (i : b.active a p) : (b.code i).Move A :=
  a.select (b.code i) (b.rates A p ∘ b.assign A i) (Finset.mem_filter.mp i.property).2

omit [DecidableEq I] in
theorem moving (i : b.active a p) :
    let q := b.moveAt a p i
    q ∈ a.menu (b.code i) ∧ q.demand ⊆ (b.shape i).demands A ∧ q.demand.Nonempty ∧
      q.Works a.margin (b.rates A p ∘ b.assign A i) :=
  a.selected _ _ _

def localMove (m : ℕ) (i : b.active a p) : Intervention (b.Request A) b.Edge :=
  (b.moveAt a p i).flex (b.assign A i) ((b.shape i).links A) m

def policy (m : ℕ) : Intervention (b.Request A) b.Edge :=
  Intervention.parallel (b.localMove a p m)

theorem local_overlap [Nonempty S] (m : ℕ) :
    Intervention.Overlap (b.localMove a p m) N := by
  intro x
  let J := b.active a p
  let U := Finset.univ.filter fun j : J => b.home A x ∈ b.support j
  have h : U.map (Function.Embedding.subtype _) ⊆
      Finset.univ.filter (fun j => b.home A x ∈ b.support j) := by
    rintro _ hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  refine ⟨U, ?_, fun j he => ?_⟩
  · simpa only [Finset.card_map] using (Finset.card_le_card h).trans (b.count_support _)
  · obtain ⟨k, hk⟩ := (b.moveAt a p j).flex_support _ _ _ he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.home_mem A j k x hk⟩

omit [DecidableEq I] in
theorem demand_slot (i : b.active a p) :
    ∀ j ∈ (b.moveAt a p i).demand, ∃ l, b.assign A i j = .inl l := by
  intro j hj
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ((b.moving a p i).2.1 hj)
  exact ⟨_, rfl⟩

theorem local_efficient (m : ℕ) (hm : a.Room m) (hM : 1 ≤ M)
    (hp : ∀ i, p i ≤ M) (i : b.active a p) :
    (b.localMove a p m i).Efficient p (a.margin / 2) (2 * a.capacity) m := by
  let E := b.shape i
  let g := b.assign A i
  let q := b.moveAt a p i
  have hs := b.moving a p i
  have hu : ∀ j ∈ E.links A, ∃ l, g j = .inr l := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨_, rfl⟩
  obtain ⟨hb, ho⟩ := a.small _ q hs.1
  obtain ⟨hm₁, hm₂⟩ := hm _ q hs.1
  refine q.flex_efficient g (E.links A) m (b.assign_injective A i) (b.demand_slot a p i) hu
    (by simp [BallShape.links, E]) a.positive.le hs.2.2.2 hb ho hm₁ (hm₂ _ ?_)
  intro j
  change b.rates A p (g j) ≤ _
  cases g j with
  | inl x => exact hp x
  | inr x => exact Nat.one_le_cast.mpr hM

end Market
end Unification.OmegaNetworks.Routing
end

/-!
# A local schedule independent of the payload width
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral
open scoped Classical BigOperators

variable {K I S : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  {A : Finset (Tensor K S)} {N M : ℕ} {ρ : ℝ} (b : Market I N) (a : Atlas N A M ρ)

namespace Market

theorem policy_covers [Nonempty S] (p : b.Request A → ℝ) (ha : 0 ∉ A)
    (m : ℕ) (hm : 0 < m) (z : ℕ) (hz : 0 < z) :
    (b.policy a p m).Covers (fun i => b.tensor A (.inl i) ^ z) (fun e => b.tensor A (.inr e) ^ z) := by
  apply Intervention.parallel_covers
  intro i
  let _ : Nonempty (b.Site i) := ⟨(b.shape i).src⟩
  exact (b.moveAt a p i).flex_covers _ _ _ (b.demand_slot a p i)
    ((b.shape i).broadcast A) (b.name i) (b.tensor A) (b.place_tensor A i)
    (fun j => Tensor.one_le _ ((b.shape i).nonzero A ha j)) hm z hz

omit [DecidableEq I] in
theorem active_count [Nonempty I] (hM : 1 ≤ M) (d : ℕ) (hf : b.Frequent A ρ d)
    (p : b.Request A → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 (M : ℝ)) (hd : ∀ i, |p (.inl i)| ≤ d)
    (h : 1201 * (b.payload A).card < ∑ i ∈ b.payload A, p i) :
    ρ * (b.payload A).card ≤ Fintype.card (b.active a p) := by
  have h' : 1201 < (𝔼 i, p (.inl i)) := by
    rw [Fintype.expect_eq_sum_div_card, lt_div_iff₀ (by positivity)]
    rw [card_payload, payload, Finset.sum_map] at h
    exact h
  obtain ⟨J, hJ, hj⟩ := hf p hd h'
  have sub : J ⊆ b.active a p := by
    intro i hi
    let g := b.assign A i
    have hb (j) : b.rates A p (g j) ∈ Set.Icc 0 (M : ℝ) := by
      cases g j with
      | inl x => exact hp x
      | inr x => exact ⟨zero_le_one, Nat.one_le_cast.mpr hM⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (a.detect (b.code i) (b.rates A p ∘ g)
      ⟨fun j => (hb j).1, fun j => (hb j).2⟩).resolve_left (hj _ hi)⟩
  rw [card_payload, Fintype.card_coe]
  exact hJ.le.trans (Nat.cast_le.mpr (Finset.card_le_card sub))

def decision (μ d m : ℕ) (z : b.Request A → ℕ) : Intervention (b.Request A) b.Edge :=
  b.policy a (fun i => price μ (b.cap A d M i) (z i)) m

end Market

theorem Atlas.schedule [Nonempty S] (hM : 1 ≤ M) (hρ : 0 < ρ) :
    ∃ h μ W : ℕ, a.Room (2 ^ h) ∧ 0 < μ ∧ 4 ≤ W ∧
      ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (b : Market I N) (d : ℕ), d ≤ M →
        b.Frequent A ρ d →
          Runs (b.payload A) (b.cap A d M) (b.decision a μ d (2 ^ h)) (1203 * Fintype.card I * W) W 0 0 := by
  let C := max M (1 + N ^ Fintype.card S * A.card)
  obtain ⟨m₀, hm₀⟩ := a.room
  obtain ⟨h, μ, W, hm, hμ, hw, hr⟩ := Routing.schedule N (2 * a.capacity) C m₀
    (half_pos a.positive) hρ (show (0 : ℝ) ≤ 1201 by norm_num)
  have room := hm₀ _ hm
  refine ⟨h, μ, W, room, hμ, hw, fun I _ _ _ b d hd hf => ?_⟩
  have hb (i) : 0 ≤ b.cap A d M i ∧ b.cap A d M i ≤ M := by
    cases i with
    | inl x => exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hd⟩
    | inr x => exact ⟨Nat.cast_nonneg _, le_rfl⟩
  rw [show (1203 : ℝ) = 1201 + 2 by norm_num, ← b.card_payload A]
  apply hr
  · rw [b.card_payload, mul_comm]
    exact (b.card_request A).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · exact fun i => ⟨(hb i).1, (hb i).2.trans (Nat.cast_le.mpr (le_max_left _ _))⟩
  · intro z
    let p i := price μ (b.cap A d M i) (z i)
    have hp (i) : p i ∈ Set.Icc 0 (M : ℝ) :=
      ⟨price_nonneg (Nat.cast_pos.mpr hμ) (hb i).1 (Nat.cast_nonneg _), price_le.trans (hb i).2⟩
    have hv (i) : |p (.inl i)| ≤ d := by
      rw [abs_of_nonneg (hp _).1]
      exact price_le
    exact ⟨b.active a p, inferInstance, inferInstance, b.localMove a p (2 ^ h),
      b.active_count a hM d hf p hp hv, b.local_overlap a p (2 ^ h),
      b.local_efficient a p (2 ^ h) room hM (fun i => (hp i).2), rfl⟩

end Unification.OmegaNetworks.Routing
end

/-! # Access to the supply bits selected by a word -/

noncomputable section
namespace Unification.OmegaNetworks.Routing.WordSum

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

end Unification.OmegaNetworks.Routing.WordSum
end

/-!
# Trivalent implementation of a local rounded-word factor

All bit alphabets are fixed. Query every payload column in parallel,
then select the letter and apply its kernel in a fixed-arity table.
Unused supplies are handled by thresholds on the per-letter counts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.WordSum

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

end Unification.OmegaNetworks.Routing.WordSum
end

/-!
# Near-linear controllers on packed addresses

An input permutation and each output permutation are extended by
the identity outside the label set. Circuits may depend on the
height and the fixed address format. Their cost exponent is uniform.
-/

noncomputable section
namespace Unification.OmegaNetworks.Coloring

open scoped Classical
open Equiv

variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

abbrev Family (X : J → Type) := ∀ j, Equiv.Perm (X j) → Equiv.Perm (X j)

abbrev pack {T : Type} {h : ℕ} (i : T ↪ B h) (g : Equiv.Perm T) : (Perm h).obj :=
  ⇑(Equiv.Perm.viaEmbeddingHom i g)

def Efficient (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) (g : Family X) : Prop :=
  ∃ c : ℕ, ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
    ∀ p, f (pack (e j) p) = pack (e j) (g j p)

private theorem perm_width (h : ℕ) : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

theorem efficient_fixed (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j))
    (g : ∀ j, Equiv.Perm (X j)) : Efficient F e (fun j _ => g j) :=
  ⟨2, fun j => ⟨_, Cheap.const F (perm_width _) (perm_width _) (pack (e j) (g j)), fun _ => rfl⟩⟩

theorem efficient_target (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) :
    Efficient F e (fun _ p => p) :=
  ⟨2, fun _ => ⟨_, Cheap.id F (perm_width _), fun _ => rfl⟩⟩

variable {g g' : Family X}

theorem Efficient.mul (hg : Efficient F e g) (hg' : Efficient F e g') : Efficient F e (g * g') := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨d, hd⟩ := hg'
  refine ⟨max (max c d + 1) 8 + 1, fun j => ?_⟩
  obtain ⟨u, hu, he⟩ := hc j
  obtain ⟨v, hv, hf⟩ := hd j
  refine ⟨_, (hu.pair hv).comp (Cheap.lookup F (h j) (h j) (.addr (h j)) le_rfl (by simp)), ?_⟩
  intro p
  simp only [Function.comp_apply, he, hf, Pi.mul_apply, pack, map_mul]
  rfl

private def clean {T : Type} {n : ℕ} (i : T ↪ B n) (x : (Perm n).obj) (a : B n) :=
  if a ∈ Set.range i then x a else a

private theorem cheap_clean {T : Type} {n : ℕ} (i : T ↪ B n) :
    Cheap F n n (Perm n) (Perm n) (clean i) 2 := by
  have he (x : (Perm n).pins → Bool) (a : B n) (b : slots (word n)) :
      ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) x (a, b) =
        if a ∈ Set.range i then x (a, b) else (Format.addr n).code a b := by
    change (Format.addr n).code (clean i ((Perm n).code.symm x) a) b = _
    unfold clean
    split
    · exact congrFun ((Perm n).code.apply_symm_apply x) (a, b)
    · rfl
  have hc : Install.Depends ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) 1 := by
    rintro ⟨a, b⟩
    refine ⟨{(a, b)}, by simp, fun x y h => ?_⟩
    rw [he, he, h (a, b) (Finset.mem_singleton_self _)]
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm n).width + (Perm n).width + ((Perm n).width + 34 * (Perm n).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  calc
    _ = 2 ^ n * (37 * n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem efficient_of_on
    {c : ℕ} (hh : ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
      ∀ p a, f (pack (e j) p) (e j a) = e j (g j p a)) : Efficient F e g := by
  refine ⟨max c 2 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hh j
  refine ⟨_, hf.comp (cheap_clean (e j)), fun p => ?_⟩
  funext a
  change clean (e j) _ a = (g j p).viaEmbedding (e j) a
  unfold clean
  split
  · rename_i ha
    obtain ⟨b, rfl⟩ := ha
    rw [Equiv.Perm.viaEmbedding_apply]
    exact he _ _
  · exact (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ‹_›).symm

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

/-- A single output circuit for all valid inputs induces three
permutation families, each with a uniform polynomial overhead. -/
theorem Efficient.factor {C A D : J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (s : ∀ j, X j ≃ C j × (A j × D j)) {c : ℕ} (H : Factors F c) (hg : Efficient F e g)
    (hf : ∀ j p x, (s j (g j p x)).1 = (s j x).1) :
    ∃ u v w : Family X, Efficient F e u ∧ Efficient F e v ∧ Efficient F e w ∧ g = u * v * w ∧
      (∀ j p x, (s j (u j p x)).1 = (s j x).1 ∧ (s j (u j p x)).2.1 = (s j x).2.1) ∧
      (∀ j p x, (s j (v j p x)).1 = (s j x).1 ∧ (s j (v j p x)).2.2 = (s j x).2.2) ∧
      (∀ j p x, (s j (w j p x)).1 = (s j x).1 ∧ (s j (w j p x)).2.1 = (s j x).2.1) := by
  have (j : J) : Finite (C j) := Finite.of_surjective (fun x => (s j x).1) (by
    intro a
    exact ⟨(s j).symm (a, (s j (Classical.arbitrary _)).2), by simp⟩)
  let (j : J) : Fintype (C j) := Fintype.ofFinite _
  choose f hc he using fun j => H (h j) _ _ _ _ (s j) (e j)
  obtain ⟨d, hd⟩ := hg
  choose f' hc' he' using hd
  have hy (j) (p : Equiv.Perm (X j)) (x : X j) :
      f' j (pack (e j) p) (e j x) = e j (g j p x) := by
    rw [he']
    exact Equiv.Perm.viaEmbedding_apply _ _ _
  choose u v w heq hu hv hw hu' hv' hw' using
    fun j p => he j (g j p) (hf j p) _ (hy j p)
  have hb (j) := (hc' j).comp (hc j)
  refine ⟨u, v, w, ?_, ?_, ?_, funext (fun j => funext (heq j)), hu, hv, hw⟩
  · exact efficient_of_on (fun j => ⟨_, (hb j).fst, hu' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.fst, hv' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.snd, hw' j⟩)

end Unification.OmegaNetworks.Coloring

/-! # Extending a listed function by fixed points -/

namespace Unification.OmegaNetworks.Routing
open Coloring

def lowerHalf (h : ℕ) : B h ↪ B (h + 1) := Fin.castLEEmb (by rw [pow_succ]; omega)

def inflate (h : ℕ) (x : (Perm h).obj) (a : B (h + 1)) : B (h + 1) :=
  if ha : a.val < 2 ^ h then lowerHalf h (x ⟨a, ha⟩) else a

end Unification.OmegaNetworks.Routing

/-!
# The permutation group for finite detection

A world chooses one input permutation at each height. Evaluation at
these inputs is a group homomorphism. The choice of a controller
depends on the height but is independent of the input.
-/

noncomputable section
namespace Unification.OmegaNetworks.Coloring

open scoped Classical
variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

theorem Efficient.inv {g : Family X} (hg : Efficient F e g) : Efficient F e g⁻¹ := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨max c 100 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hc j
  obtain ⟨v, hv, hi⟩ := cheap_inverse F (h j)
  refine ⟨_, hf.comp hv, fun p => ?_⟩
  simp only [Function.comp_apply, he, pack, Pi.inv_apply, map_inv]
  exact hi _

variable (F e)

def controllers : Subgroup (Family X) where
  carrier := {g | Efficient F e g}
  one_mem' := efficient_fixed F e 1
  mul_mem' := Efficient.mul
  inv_mem' := Efficient.inv

def target : controllers F e := ⟨fun _ p => p, efficient_target F e⟩

def read (t : ∀ j, Equiv.Perm (X j)) : controllers F e →* (∀ j, Equiv.Perm (X j)) where
  toFun g j := g.val j (t j)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- At a fixed height and a given input the group acts directly on the
labels. The distinguished target acts by that input permutation. -/
def run (j : J) (p : Equiv.Perm (X j)) : controllers F e →* Equiv.Perm (X j) where
  toFun g := g.val j p
  map_one' := rfl
  map_mul' _ _ := rfl

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

def system {c : ℕ} (H : Factors F c) : Routing.PermSystem X (controllers F e) where
  World := ∀ j, Equiv.Perm (X j)
  read := read F e
  fixed g := ⟨fun j _ => g j, efficient_fixed F e g⟩
  read_fixed _ _ := rfl
  factor s g hg := by
    have hf (j : J) (p : Equiv.Perm (X j)) (x : X j) :
        (s j (g.val j p x)).1 = (s j x).1 := by
      let t := Function.update (fun j => (1 : Equiv.Perm (X j))) j p
      have he := hg t j x
      change (s j (g.val j (t j) x)).1 = _ at he
      simpa [t] using he
    obtain ⟨u, v, w, hu, hv, hw, he, hu', hv', hw'⟩ := Efficient.factor s H g.property hf
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, Subtype.ext he,
      fun t j => hu' j (t j), fun t j => hv' j (t j), fun t j => hw' j (t j)⟩

end Unification.OmegaNetworks.Coloring
end

/-!
# Efficient hops and local price tests for tagged routing

A member of the fixed hop menu computes its permutation from the
input permutation by a controller of near-linear size. Its groups
are fixed before the input is given.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Spectral Coloring
open scoped Pointwise BigOperators Classical

structure Routes (F : Type) [Field F] (m : ℕ) where
  labels : ℕ → Type
  [finiteLabels : ∀ h, Fintype (labels h)]
  [inhabitedLabels : ∀ h, Nonempty (labels h)]
  size : ∀ h, 2 ^ h ≤ Fintype.card (labels h) ∧ Fintype.card (labels h) < 2 ^ (h + 1)
  embed : ∀ h, labels h ↪ Coloring.B (h + 1)
  base : ∀ h, Coloring.B h ↪ labels h
  initial : ∀ h i, (embed h (base h i)).val = i.val
  Plane : Type
  moves : Plane → Subgroup (controllers F embed)
  params : Parameters F moves (Coloring.target F embed)⁻¹
  overhead : ℕ
  groups : ∀ g ∈ params.core, ∀ h : ℕ, ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (f : labels h ≃ A × B), Fintype.card B ≤ 2 ^ (h / m + overhead) ∧
      ∀ σ i, (f (g.val h σ i)).1 = (f i).1

attribute [instance] Routes.finiteLabels Routes.inhabitedLabels

variable {F : Type} [Field F] {m : ℕ}

abbrev Routes.onLabels (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (T.labels h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  MulAction.compHom _ ((Equiv.Perm.viaEmbeddingHom (T.embed h)).comp (Coloring.run F T.embed h σ))

abbrev Routes.action (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (Coloring.B h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  T.onLabels h (σ.viaEmbedding (T.base h))

end Unification.OmegaNetworks.Routing
end

/-!
# Computing the finite menu of routes

Pad a listed permutation by fixed points. For a fixed number of
controllers, parallel evaluation has near-linear size in the input.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Coloring
open scoped Classical

private def extendWord : (h : ℕ) → Val (word h) → Val (word (h + 1))
  | 0, _ => (false, ())
  | h + 1, x => (x.1, extendWord h x.2)

private theorem extend_value (h : ℕ) (x : Val (word h)) :
    Lookup.value (h + 1) (extendWord h x) = Lookup.value h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change _ + 2 * Lookup.value (h + 1) (extendWord h x.2) = _
    rw [ih]
    rfl

private theorem extend_bits (h : ℕ) (j : slots (word (h + 1))) :
    (∃ i : slots (word h), ∀ x, bits (word (h + 1)) (extendWord h x) j = bits (word h) x i) ∨
      ∀ x, bits (word (h + 1)) (extendWord h x) j = false := by
  induction h with
  | zero =>
    right
    cases j with
    | inl => exact fun _ => rfl
    | inr a => exact a.elim
  | succ h ih =>
    cases j with
    | inl a => exact .inl ⟨.inl a, fun _ => rfl⟩
    | inr j =>
      rcases ih j with ⟨i, hi⟩ | hi
      · exact .inl ⟨.inr i, fun x => hi x.2⟩
      · exact .inr (fun x => hi x.2)

private theorem lower_code (h : ℕ) (k : B h) :
    (Format.addr (h + 1)).code (lowerHalf h k) =
      bits (word (h + 1)) (extendWord h ((Control.index h).symm k)) := by
  apply (Control.decode (h + 1)).injective
  rw [show (Format.addr (h + 1)).code = (Control.decode (h + 1)).symm from rfl,
    Equiv.apply_symm_apply, Control.decode, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  change k.val = Lookup.value _ (extendWord _ _)
  rw [extend_value]
  exact (Lookup.value_bits k.isLt).symm

private theorem cheap_inflate (F : Type) [Field F] (h : ℕ) :
    Cheap F (h + 1) (h + 1) (Perm h) (Perm (h + 1)) (inflate h) 2 := by
  let f := (Perm (h + 1)).code ∘ inflate h ∘ (Perm h).code.symm
  have hc : Install.Depends f 1 := by
    rintro ⟨a, b⟩
    have he (x) : f x (a, b) = (Format.addr (h + 1)).code (inflate h ((Perm h).code.symm x) a) b := rfl
    by_cases ha : a.val < 2 ^ h
    · let k : B h := ⟨a.val, ha⟩
      have he' (x) : f x (a, b) =
          bits (word (h + 1)) (extendWord h ((Control.index h).symm (((Perm h).code.symm x) k))) b := by
        rw [he, inflate, dite_eq_left ha, lower_code]
      rcases extend_bits h b with ⟨i, hi⟩ | hi
      · have hh (x) : f x (a, b) = x (k, i) := by
          rw [he', hi]
          exact congrFun ((Perm h).code.apply_symm_apply x) (k, i)
        refine ⟨{(k, i)}, by simp, fun x y hxy => ?_⟩
        rw [hh, hh, hxy _ (Finset.mem_singleton_self _)]
      · exact ⟨∅, by simp, fun _ _ _ => by rw [he', he', hi, hi]⟩
    · exact ⟨∅, by simp, fun _ _ _ => by rw [he, he, inflate, inflate, dite_eq_right ha, dite_eq_right ha]⟩
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm h).width + (Perm (h + 1)).width + ((Perm h).width + 34 * (Perm (h + 1)).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (h + 1)]
  have hh : 2 ^ h * h ≤ 2 ^ (h + 1) * (h + 1) := by gcongr <;> omega
  calc
    _ ≤ 37 * (2 ^ (h + 1) * (h + 1)) := by nlinarith only [hh]
    _ = 2 ^ (h + 1) * (37 * (h + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

variable {F : Type} [Field F] {m : ℕ} (T : Routes F m)

theorem Routes.embed_base (h : ℕ) (i : B h) : T.embed h (T.base h i) = lowerHalf h i :=
  Fin.ext (T.initial _ _)

theorem Routes.pack_eq (h : ℕ) (π : Equiv.Perm (B h)) :
    pack (T.embed h) (π.viaEmbedding (T.base h)) = inflate h π := by
  funext a
  change (π.viaEmbedding (T.base h)).viaEmbedding (T.embed h) a = inflate h π a
  unfold inflate
  split
  · rename_i ha
    let i : B h := ⟨a, ha⟩
    have eq : a = T.embed h (T.base h i) := (Fin.ext (T.initial h i)).symm
    change _ = lowerHalf h (π i)
    rw [eq, Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, T.embed_base]
  · rename_i ha
    by_cases he : a ∈ Set.range (T.embed h)
    · obtain ⟨b, rfl⟩ := he
      have hb : b ∉ Set.range (T.base h) := by
        rintro ⟨i, rfl⟩
        exact ha ((T.initial h i).trans_lt i.isLt)
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hb]
    · exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he

theorem Routes.target_action (h : ℕ) (π : Equiv.Perm (B h)) (i : B (h + 1)) :
    (T.action h π).smul (Coloring.target F T.embed) i = inflate h π i :=
  congrFun (T.pack_eq h π) i

theorem Routes.controllers_net (t : ℕ) (f : B t → controllers F T.embed) :
    ∃ c : ℕ, ∀ h : ℕ, 2 ^ t ≤ h + 1 →
      ∃ v, Cheap F (h + 1) (h + 1) (Perm h) (.vec t (Perm (h + 1))) v c ∧
        ∀ π : Equiv.Perm (B h), ∀ i j, v π i j = (T.action h π).smul (f i) j := by
  have he (i : B t) : Efficient F T.embed (f i).val := (f i).property
  choose c hc using he
  let C := Finset.univ.sup c
  refine ⟨max 2 (C + 2) + 1, fun h ht => ?_⟩
  choose u hu hu' using fun i => hc i h
  have hall (i : B t) : Cheap F (h + 1) (h + 1) (Perm (h + 1)) (Perm (h + 1)) (u i) C :=
    (hu i).mono (Finset.le_sup (Finset.mem_univ i))
  refine ⟨_, (cheap_inflate F h).comp (Cheap.share u hall ht), ?_⟩
  intro π i j
  change u i (inflate h π) j = _
  rw [← T.pack_eq, hu']
  rfl

end Unification.OmegaNetworks.Routing
end

section
/-!
# Independent samples for affine partitions

A dependent tuple and one extra vector fit injectively into a coefficient
tuple and a vector tuple. Store a nonzero relation, then shift the tuple so
that evaluating this relation recovers the extra vector.
-/

namespace Unification.OmegaNetworks.Routing

open scoped Classical

theorem half_independent (k V I : Type) [Field k] [Fintype k]
    [AddCommGroup V] [Module k V] [Fintype V] [Fintype I] [DecidableEq I]
    (h : Fintype.card I < Module.finrank k V) :
    Fintype.card (I → V) ≤
      2 * (Finset.univ.filter (fun x : I → V => LinearIndependent k x)).card := by
  let D := {x : I → V // ¬ LinearIndependent k x}
  choose c hc hn using fun x : D => Fintype.not_linearIndependent_iff.mp x.2
  have correction (a : I → k) (ha : ∃ i, a i ≠ 0) (v : V) :
      ∃ y : I → V, ∑ i, a i • y i = v := by
    obtain ⟨j, hj⟩ := ha
    refine ⟨fun i => if i = j then (a j)⁻¹ • v else 0, ?_⟩
    simp [smul_ite, hj]
  choose! t ht using correction
  let f (p : D × V) : (I → k) × (I → V) :=
    (c p.1, p.1.val + t (c p.1) p.2)
  have recover (p : D × V) : ∑ i, (f p).1 i • (f p).2 i = p.2 := by
    simp only [f, Pi.add_apply, smul_add, Finset.sum_add_distrib, hc, ht _ (hn p.1), zero_add]
  have hinj : Function.Injective f := by
    rintro ⟨x, u⟩ ⟨y, v⟩ he
    have huv : u = v := by
      have hu := recover (x, u)
      rw [he, recover] at hu
      exact hu.symm
    subst v
    have hxy : c x = c y := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    simp only [f, hxy] at hs
    exact Prod.ext (Subtype.ext (add_right_cancel hs)) rfl
  have hb := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod, Fintype.card_prod] at hb
  have hd : 2 * Fintype.card (I → k) ≤ Fintype.card V := by
    rw [Fintype.card_fun, Module.card_eq_pow_finrank (K := k) (V := V)]
    calc
      _ ≤ Fintype.card k * Fintype.card k ^ Fintype.card I :=
        Nat.mul_le_mul_right _ Fintype.one_lt_card
      _ = Fintype.card k ^ (Fintype.card I + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos h
  have hbad : 2 * Fintype.card D ≤ Fintype.card (I → V) := by
    apply Nat.le_of_mul_le_mul_right (c := Fintype.card (I → k)) _ Fintype.card_pos
    calc
      _ = Fintype.card D * (2 * Fintype.card (I → k)) := by ac_rfl
      _ ≤ Fintype.card D * Fintype.card V := Nat.mul_le_mul_left _ hd
      _ ≤ _ := hb.trans_eq (Nat.mul_comm _ _)
  rw [show Fintype.card D = _ from Fintype.card_subtype_compl _, Fintype.card_subtype] at hbad
  omega

end Unification.OmegaNetworks.Routing
end

/-!
# Replicating each request at the centers that can use it
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N : ℕ} (b : Market I N) (A : Finset (Tensor K S))

namespace Shape

abbrev Req (s : Shape N) := BallShape.Requests (Fin s.1.val) A

def prices (s : Shape N) (μ d M : ℕ) (x : s.Req A → ℕ) : s.2.Goods A → ℝ
  | .inl none => price μ d (x none)
  | .inl (some a) => price μ M (x (some a))
  | .inr _ => 1

end Shape

namespace Market

def localStock (z : b.Request A → ℕ) (i : I) : (b.code i).Req A → ℕ := z ∘ b.request A i

def neighbors (i : I) := (b.support i).biUnion fun x => univ.filter fun j => x ∈ b.support j

theorem count_neighbors (i : I) : (b.neighbors i).card ≤ N * N := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ b.support i, N := sum_le_sum fun x _ => b.count_support x
    _ ≤ N * N := by simpa using Nat.mul_le_mul_right N (b.card_support i)

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_surj (x : b.Request A) : ∃ i t, b.request A i t = x := by
  rcases x with i | ⟨⟨_, ⟨i, v⟩, rfl⟩, j⟩
  · exact ⟨i, none, rfl⟩
  · exact ⟨i, some (v, j), rfl⟩

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem localStock_injective : Function.Injective (b.localStock A) := by
  intro z w h
  funext x
  obtain ⟨i, t, rfl⟩ := b.request_surj A x
  exact congrFun (congrFun h i) t

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem localStock_rates (z : b.Request A → ℕ) (μ d M : ℕ) (i : I) :
    b.rates A (fun x => price μ (b.cap A d M x) (z x)) ∘ b.assign A i =
      (b.code i).prices A μ d M (b.localStock A z i) := by
  funext x
  rcases x with (_ | ⟨v, j⟩) | e <;> rfl

omit [DecidableEq S] in
theorem overlap_neighbor [Nonempty S] (i j : I) (x : (b.code i).Req A) (y : (b.code j).Req A)
    (he : b.request A i x = b.request A j y) : j ∈ b.neighbors i :=
  mem_biUnion.mpr ⟨b.home A (b.request A i x), b.home_mem A i (.inl x) _ rfl,
    mem_filter.mpr ⟨mem_univ _, he.symm ▸ b.home_mem A j (.inl y) _ rfl⟩⟩

omit [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_eq (i j : I) (x : (b.code i).Req A) (y : (b.code j).Req A) :
    b.request A i x = b.request A j y ↔
      match x, y with
      | none, none => i = j
      | some (a, k), some (c, l) => k = l ∧ ∀ s, b.name i (a s) = b.name j (c s)
      | _, _ => False := by
  cases x <;> cases y <;> simp [request, Prod.ext_iff, Subtype.ext_iff, funext_iff, and_comm]

end Market
end Unification.OmegaNetworks.Routing
end

/-!
# Unique finite descriptions of the outcomes of a policy round

Only active centers have an outcome. At each center the local prices
determine the active menu entry. Its histogram, or a unique inactive
marker, records the branch without adding multiplicity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} (a : Atlas N A M ρ)

namespace Atlas

abbrev Branch (s : Shape N) (m : ℕ) (q : a.menu s) :=
  ↥(histograms q.val.move.letter (m + Fintype.card q.val.move.letter))

abbrev Record (s : Shape N) (m : ℕ) := Option (Σ q : a.menu s, a.Branch s m q)

def entry (s : Shape N) (p : s.2.Goods A → ℝ) (h : a.Enabled s p) : a.menu s :=
  ⟨a.select s p h, (a.selected s p h).1⟩

def Valid (s : Shape N) (m : ℕ) (p : s.2.Goods A → ℝ) (r : a.Record s m) : Prop :=
  if h : a.Enabled s p then ∃ j, r = some ⟨a.entry s p h, j⟩ else r = none

def changeAt (s : Shape N) (m : ℕ) (r : a.Record s m) (put : Bool) (j : s.2.Goods A) : ℕ :=
  match r with
  | none => 0
  | some ⟨q, h⟩ =>
    if put then q.val.output (s.2.links A) (m + Fintype.card q.val.move.letter) h.val j
    else Stock.copies q.val.demand (q.val.move.block * m) j

end Atlas

namespace Market
variable (b : Market I N) (p : b.Request A → ℝ) (m : ℕ)

def live (i : b.active a p) : a.menu (b.code i) :=
  a.entry _ (b.rates A p ∘ b.assign A i) (mem_filter.mp i.property).2

def record (j : (b.policy a p m).choice) (i : I) : a.Record (b.code i) m :=
  if h : i ∈ b.active a p then some ⟨b.live a p ⟨i, h⟩, j ⟨i, h⟩⟩ else none

theorem record_active (j : (b.policy a p m).choice) (i : b.active a p) :
    b.record a p m j i = some ⟨b.live a p i, j i⟩ := dite_eq_left i.property

theorem record_valid (j : (b.policy a p m).choice) (i : I) :
    a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (b.record a p m j i) := by
  by_cases he : a.Enabled (b.code i) (b.rates A p ∘ b.assign A i)
  · let u : b.active a p := ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    rw [Atlas.Valid, dite_eq_left he]
    exact ⟨j u, b.record_active a p m j u⟩
  · rw [Atlas.Valid, dite_eq_right he]
    have hi : i ∉ b.active a p := fun h => he (mem_filter.mp h).2
    exact dite_eq_right hi

theorem record_injective : Function.Injective (b.record a p m) := by
  intro u v h
  funext i
  have he := congrFun h i.val
  rw [record_active, record_active] at he
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2

theorem exists_record (r : ∀ i, a.Record (b.code i) m)
    (h : ∀ i, a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (r i)) :
    ∃! j, b.record a p m j = r := by
  have each (i : b.active a p) : ∃ j : (b.localMove a p m i).choice, r i = some ⟨b.live a p i, j⟩ := by
    have he := h i.val
    rw [Atlas.Valid, dite_eq_left (mem_filter.mp i.property).2] at he
    exact he
  choose j hj using each
  have he : b.record a p m j = r := by
    funext i
    by_cases hi : i ∈ b.active a p
    · exact (b.record_active a p m j ⟨i, hi⟩).trans (hj ⟨i, hi⟩).symm
    · have hv := h i
      have hn : ¬ a.Enabled (b.code i) (b.rates A p ∘ b.assign A i) :=
        fun hh => hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
      rw [Atlas.Valid, dite_eq_right hn] at hv
      exact (dite_eq_right hi).trans hv.symm
  exact ⟨j, he, fun _ h => b.record_injective a p m (h.trans he.symm)⟩

end Market
end Unification.OmegaNetworks.Routing
end

/-!
# Updating a replicated stock from local records

Only the request coincidences between neighboring centers are used.
The order or naming of the global requests is immaterial.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Market
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (b : Market I N) (a : Atlas N A M ρ) (p : b.Request A → ℝ) (m : ℕ)

def sent (j : I) (r : a.Record (b.code j) m) (put : Bool) (x : b.Request A) :=
  ∑ y ∈ univ.filter (fun y => b.request A j y = x), a.changeAt (b.code j) m r put (.inl y)

omit [Fintype I] in
private theorem sent_collect (j : I) (r : a.Record (b.code j) m) (put : Bool) (x : b.Request A) :
    b.sent a m j r put x =
      Stock.collect (b.assign A j) (a.changeAt (b.code j) m r put) (.inl x) := by
  simp only [sent, Stock.collect, sum_filter]
  rw [Fintype.sum_sum_type]
  simp [assign]

theorem sent_active (j : b.active a p) (u : (b.policy a p m).choice) (put : Bool) (x : b.Request A) :
    b.sent a m j (b.record a p m u j) put x =
      if put then (b.localMove a p m j).put (u j) x else (b.localMove a p m j).take x := by
  rw [sent_collect, record_active]
  cases put <;> simp only [Bool.false_eq_true, ↓reduceIte, localMove,
    Proposal.flex, Proposal.trade, Function.comp_apply] <;> congr

theorem sent_inactive (j : I) (u : (b.policy a p m).choice) (put : Bool) (x : b.Request A)
    (hj : j ∉ b.active a p) : b.sent a m j (b.record a p m u j) put x = 0 := by
  rw [show b.record a p m u j = none from dite_eq_right hj]
  exact sum_eq_zero fun _ _ => rfl

variable [Nonempty S]

def incoming (r : ∀ i, a.Record (b.code i) m) (put : Bool) (i : I) (x : (b.code i).Req A) :=
  ∑ j ∈ b.neighbors i, b.sent a m j (r j) put (b.request A i x)

theorem incoming_eq (u : (b.policy a p m).choice) (put : Bool) (i : I) (x : (b.code i).Req A) :
    b.incoming a m (b.record a p m u) put i x =
      if put then (b.policy a p m).put u (b.request A i x)
      else (b.policy a p m).take (b.request A i x) := by
  let f j := b.sent a m j (b.record a p m u j) put (b.request A i x)
  change (∑ j ∈ b.neighbors i, f j) = _
  calc
    _ = ∑ j, f j := sum_subset (subset_univ _) fun j _ hj =>
      sum_eq_zero fun y hy => (hj (b.overlap_neighbor A i j x y (mem_filter.mp hy).2.symm)).elim
    _ = ∑ j ∈ b.active a p, f j :=
      (sum_subset (subset_univ _) fun j _ hj => b.sent_inactive a p m j u put _ hj).symm
    _ = ∑ j : b.active a p, f j := (sum_coe_sort _ _).symm
    _ = _ := by
      simp only [f, sent_active]
      cases put <;> rfl

def localNext (r : ∀ i, a.Record (b.code i) m) (i : I)
    (v : (b.code i).Req A → ℕ) (x : (b.code i).Req A) : ℕ :=
  v x - b.incoming a m r false i x + b.incoming a m r true i x + if x = none then 1 else 0

theorem localNext_eq (u : (b.policy a p m).choice) (z : b.Request A → ℕ) (i : I) :
    b.localNext a m (b.record a p m u) i (b.localStock A z i) =
      b.localStock A ((b.policy a p m).next z u + Stock.copies (b.payload A) 1) i := by
  funext x
  simp only [localNext, incoming_eq, Bool.false_eq_true, ↓reduceIte,
    localStock, Function.comp_apply, Pi.add_apply, Intervention.next]
  congr 1
  rcases x with _ | ⟨v, j⟩ <;> simp [Stock.copies, payload, request]

end Unification.OmegaNetworks.Routing.Market
end

/-!
# Checking one policy round with no spurious outcomes
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing.Market
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (b : Market I N) (a : Atlas N A M ρ) (μ d m : ℕ)

abbrev stockPrice (z : b.Request A → ℕ) (x : b.Request A) := price μ (b.cap A d M x) (z x)

def Checks (v : (i : I) → (b.code i).Req A → ℕ)
    (r : ∀ i, a.Record (b.code i) m) (w : (i : I) → (b.code i).Req A → ℕ) : Prop :=
  ∀ i, a.Valid (b.code i) m ((b.code i).prices A μ d M (v i)) (r i) ∧
    w i = b.localNext a m r i (v i)

def after (z : b.Request A → ℕ) (u : (b.decision a μ d m z).choice) : b.Request A → ℕ :=
  (b.decision a μ d m z).next z u + Stock.copies (b.payload A) 1

theorem checks_iff (z : b.Request A → ℕ) (r : ∀ i, a.Record (b.code i) m)
    (w : (i : I) → (b.code i).Req A → ℕ) :
    b.Checks a μ d m (b.localStock A z) r w ↔
      ∃! u : (b.decision a μ d m z).choice,
        b.record a (b.stockPrice (M := M) μ d z) m u = r ∧ w = b.localStock A (b.after a μ d m z u) := by
  let p := b.stockPrice (M := M) μ d z
  have he (i) : b.rates A p ∘ b.assign A i =
      (b.code i).prices A μ d M (b.localStock A z i) := b.localStock_rates A z μ d M i
  constructor
  · intro h
    have hv (i) : a.Valid (b.code i) m (b.rates A p ∘ b.assign A i) (r i) := by
      rw [he]
      exact (h i).1
    obtain ⟨u, hu, hh⟩ := b.exists_record a p m r hv
    refine ⟨u, ⟨hu, funext fun i => ?_⟩, fun j hj => hh j hj.1⟩
    rw [(h i).2, ← hu]
    exact b.localNext_eq a p m u z i
  · rintro ⟨u, ⟨rfl, rfl⟩, _⟩ i
    rw [← he]
    exact ⟨b.record_valid a p m u i, (b.localNext_eq a p m u z i).symm⟩

/-- Each update introduces only boundedly many units of each type,
including the one newly injected payload bit. -/
theorem after_bound (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (z : b.Request A → ℕ) (u : (b.decision a μ d m z).choice) (i : b.Request A) :
    b.after a μ d m z u i ≤ z i + N * (2 * a.capacity * m) + 1 := by
  let p := b.stockPrice (M := M) μ d z
  have hp (i) : p i ≤ M := by
    refine price_le.trans ?_
    cases i with
    | inl x => exact Nat.cast_le.mpr hd
    | inr x => exact le_rfl
  have he := b.local_efficient a p m room hm hp
  have h := (Intervention.parallel_bounds _ (b.local_overlap a p m) he i).2.2 u
  have hb : Stock.copies (b.payload A) 1 i ≤ 1 := by unfold Stock.copies; split <;> simp
  exact Nat.add_le_add (Nat.add_le_add (Nat.sub_le _ _) h) hb

end Unification.OmegaNetworks.Routing.Market
end

/-!
# An action-independent alphabet for one round

Only neighbor addresses and coincidence masks depend on the number
of centers. The local trade and its replay use a fixed finite table.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

abbrev Key (N : ℕ) (A : Finset (Tensor K S)) := Σ s : Shape N, s.Req A

namespace Market

variable (b : Market I N) (A : Finset (Tensor K S))

structure Ports (t : ℕ) where
  addr : Fin (2 ^ t) → I → I
  use : I → Finset (Fin (2 ^ t))
  image : ∀ i, (use i).image (fun j => addr j i) = b.neighbors i
  distinct : ∀ i, Set.InjOn (fun j => addr j i) (use i)

def mask {t : ℕ} (g : b.Ports t) (i : I) (j : Fin (2 ^ t))
    (x y : Key N A) : Bool :=
  decide (j ∈ g.use i ∧ ∃ u v, x = ⟨b.code i, u⟩ ∧ y = ⟨b.code (g.addr j i), v⟩ ∧
    b.request A i u = b.request A (g.addr j i) v)

theorem mask_test {t : ℕ} (g : b.Ports t) (i : I) (j : Fin (2 ^ t))
    (x : (b.code i).Req A) (y : (b.code (g.addr j i)).Req A) :
    b.mask A g i j ⟨_, x⟩ ⟨_, y⟩ = true ↔
      j ∈ g.use i ∧ b.request A i x = b.request A (g.addr j i) y := by
  rw [mask, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, x', y', hx, hy, he⟩
    rw [eq_of_heq (Sigma.mk.inj hx).2, eq_of_heq (Sigma.mk.inj hy).2]
    exact ⟨hu, he⟩
  · exact fun h => ⟨h.1, x, y, rfl, rfl, h.2⟩

end Market

namespace Atlas
variable (a : Atlas N A M ρ) (m t R : ℕ)

abbrev Cell (s : Shape N) :=
  (s.Req A → Fin (R + 1)) × a.Record s m × (s.Req A → Fin (R + 1))

abbrev Packet := (Σ s : Shape N, a.Cell m R s) × (Fin (2 ^ t) → Key N A → Key N A → Bool)

instance : Fintype (a.Packet m t R) := by
  let _ : Fintype (Shape N) := Fintype.ofFinite _
  have _ (s : Shape N) : Finite (a.Record s m) := inferInstance
  have _ (s : Shape N) : Finite (a.Cell m R s) := inferInstance
  have _ : Finite (Key N A) := inferInstance
  exact Fintype.ofFinite _

def received (x : a.Packet m t R) (y : Fin (2 ^ t) → a.Packet m t R)
    (put : Bool) (u : x.1.1.Req A) : ℕ :=
  ∑ j, ∑ v ∈ univ.filter (fun v => x.2 j ⟨_, u⟩ ⟨(y j).1.1, v⟩ = true),
    a.changeAt (y j).1.1 m (y j).1.2.2.1 put (.inl v)

def test (μ d : ℕ) (x : a.Packet m t R) (y : Fin (2 ^ t) → a.Packet m t R) : Prop :=
  a.Valid x.1.1 m (x.1.1.prices A μ d M fun u => (x.1.2.1 u).val) x.1.2.2.1 ∧
    ∀ u, (x.1.2.2.2 u).val =
      (x.1.2.1 u).val - a.received m t R x y false u + a.received m t R x y true u +
        if u = none then 1 else 0

end Atlas
namespace Market

variable (b : Market I N) (a : Atlas N A M ρ) {m t R : ℕ} (g : b.Ports t)
  (c : (i : I) → a.Cell m R (b.code i))

def packet (i : I) : a.Packet m t R := (⟨b.code i, c i⟩, b.mask A g i)

theorem received_eq (put : Bool) (i : I) (u : (b.code i).Req A) :
    a.received m t R (b.packet a g c i) (fun j => b.packet a g c (g.addr j i)) put u =
      b.incoming a m (fun j => (c j).2.1) put i u := by
  rw [incoming, ← g.image i, sum_image (g.distinct i)]
  change (∑ j, ∑ v ∈ univ.filter (fun v => b.mask A g i j ⟨_, u⟩ ⟨b.code (g.addr j i), v⟩ = true),
    a.changeAt (b.code (g.addr j i)) m (c (g.addr j i)).2.1 put (.inl v)) = _
  simp only [mask_test]
  rw [← sum_subset (subset_univ (g.use i)) (fun j _ hj => by simp [hj])]
  refine sum_congr rfl fun j hj => ?_
  simp only [hj, true_and, sent, eq_comm]

theorem checked (μ d : ℕ) :
    (∀ i, a.test m t R μ d (b.packet a g c i) (fun j => b.packet a g c (g.addr j i))) ↔
    b.Checks a μ d m (fun i x => ((c i).1 x).val) (fun i => (c i).2.1)
      (fun i x => ((c i).2.2 x).val) := by
  simp only [Atlas.test, Checks, funext_iff, localNext]
  refine forall_congr' fun i => and_congr Iff.rfl (forall_congr' fun u => ?_)
  erw [received_eq, received_eq]
  rfl

end Market
end Unification.OmegaNetworks.Routing
end

/-!
# Packing the fixed groups for a hop

Round the common group size up to a power of two. This wastes at
most a factor of two, and allows the smaller groups to be packed
whole into dyadic groups of the prescribed capacity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Routing

open Coloring
open scoped Classical

private theorem dyadic_round (n : ℕ) (hn : 0 < n) : 2 ^ (Nat.clog 2 n) ≤ n * 2 := by
  cases he : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)).le

private theorem group_chart (A D : Type) [Fintype A] [Fintype D] [Nonempty D] (h b : ℕ)
    (hb : b ≤ h) (hd : Fintype.card D ≤ 2 ^ b) (ha : Fintype.card A * Fintype.card D ≤ 2 ^ (h + 1)) :
    ∃ f : A × D ↪ B (h + 2 - b) × B b, ∀ i j : A × D, i.1 = j.1 → (f i).1 = (f j).1 := by
  let t := Nat.clog 2 (Fintype.card D)
  have ht : t ≤ b := Nat.clog_le_of_le_pow hd
  have hd' : Fintype.card A * 2 ^ t ≤ 2 ^ (h + 2) := calc
    _ ≤ Fintype.card A * (Fintype.card D * 2) :=
      Nat.mul_le_mul_left _ (dyadic_round _ Fintype.card_pos)
    _ ≤ 2 ^ (h + 1) * 2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ha
    _ = _ := (pow_succ _ _).symm
  obtain ⟨a⟩ : Nonempty (A ↪ B (h + 2 - b) × B (b - t)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
    rwa [← pow_add, show h + 2 - b + (b - t) + t = h + 2 by omega]
  obtain ⟨d⟩ : Nonempty (D ↪ B t) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _
  let f : B (b - t) × B t ≃ B b := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel ht])
  let g := (a.prodMap d).trans ((Equiv.prodAssoc _ _ _).toEmbedding.trans
    ((Equiv.refl _).prodCongr f).toEmbedding)
  exact ⟨g, fun _ _ he => congrArg (fun i => (a i).1) he⟩

/-- One packing works at the given height for all input permutations.
The group index is unchanged by the selected controller. -/
theorem Routes.grouping {F : Type} [Field F] {m : ℕ} (T : Routes F m)
    {g : controllers F T.embed} (hg : g ∈ T.params.core) (h b : ℕ)
    (hb : h / m + T.overhead ≤ b) (hb' : b ≤ h) :
    ∃ f : B (h + 1) ↪ B (h + 2 - b) × B b, ∀ σ i, (f ((T.action h σ).smul g i)).1 = (f i).1 := by
  obtain ⟨A, D, _, _, s, hd, hs⟩ := T.groups g hg h
  have : Nonempty D := ⟨(s (Classical.arbitrary _)).2⟩
  have ha : Fintype.card A * Fintype.card D ≤ 2 ^ (h + 1) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr s]
    exact (T.size h).2.le
  obtain ⟨u, hu⟩ := group_chart A D h b hb' (hd.trans (Nat.pow_le_pow_right (by decide) hb)) ha
  obtain ⟨v⟩ : Nonempty (B (h + 1) ↪ B (h + 2 - b) × B b) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair ((T.embed h).trans v) (s.toEmbedding.trans u)
    ((T.embed h).trans v).injective (s.toEmbedding.trans u).injective
  let f := v.trans p.toEmbedding
  have he (i : T.labels h) : f (T.embed h i) = u (s i) := hp i
  refine ⟨f, fun σ i => ?_⟩
  let q := g.val h (σ.viaEmbedding (T.base h))
  change (f (q.viaEmbedding (T.embed h) i)).1 = _
  by_cases hi : i ∈ Set.range (T.embed h)
  · obtain ⟨j, rfl⟩ := hi
    rw [Equiv.Perm.viaEmbedding_apply, he, he]
    exact hu _ _ (hs _ _)
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hi]

/-- Ports using the same generator retain a common group across each
hop. A group has at most the slot multiplicity times the site capacity. -/
theorem Routes.portGroup {F : Type} [Field F] {m : ℕ} (T : Routes F m)
    (h b p : ℕ) (hb : h / m + T.overhead ≤ b) (hb' : b ≤ h) (f : B p → T.params.core) :
    ∃ group : B (h + 1) × B p → ℕ,
      (∀ i, (Finset.univ.filter (fun k => group k = i)).card ≤ 2 ^ (b + p)) ∧
      ∀ σ x y i j, f i = f j → (T.action h σ).smul (f i).val x = y →
        group (x, i) = group (y, j) := by
  choose d hd using fun g : T.params.core => T.grouping g.property h b hb hb'
  let group := fun k : B (h + 1) × B p => (d (f k.2) k.1).1.val
  refine ⟨group, ?_, ?_⟩
  · intro i
    let g := fun k : B (h + 1) × B p => ((d (f k.2) k.1).2, k.2)
    have he : (Finset.univ.filter (fun k => group k = i)).card ≤
        (Finset.univ : Finset (B b × B p)).card := by
      refine Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨x, j⟩ hx ⟨y, l⟩ hy hxy
      obtain ⟨he, rfl⟩ := Prod.mk.inj hxy
      have hh := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      exact Prod.ext ((d (f j)).injective (Prod.ext (Fin.ext hh) he)) rfl
    simpa [pow_add] using he
  · intro σ x y i j he hh
    subst y
    change (d (f i) x).1.val = (d (f j) ((T.action h σ).smul (f i).val x)).1.val
    rw [← he, hd]

end Unification.OmegaNetworks.Routing
end
