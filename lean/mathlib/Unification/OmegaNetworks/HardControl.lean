-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Lookup
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

section
/-!
# Deterministic networks on finite sets of named bits

The names prescribe a layout only. Changing that layout is a free
permutation of the exterior wires.
-/

namespace Unification.OmegaNetworks.Install

def Depends {I J : Type} (f : (I → Bool) → (J → Bool)) (R : ℕ) : Prop :=
  ∀ i : J, ∃ S : Finset I, S.card ≤ R ∧ ∀ x y, (∀ j ∈ S, x j = y j) → f x i = f y i

def BNet (F : Type) [Field F] {I J : Type} (f : (I → Bool) → (J → Bool)) (m : ℕ) : Prop :=
  ∀ (a b : Wire) (i : I ≃ slots a) (j : J ≃ slots b),
    DNet F a b (fun x => (bits b).symm (f (bits a x ∘ i) ∘ j.symm)) m

namespace BNet

variable {F I J K : Type} [Field F] {f : (I → Bool) → (J → Bool)} {m n : ℕ}

theorem mono (h : BNet F f m) (le : m ≤ n) : BNet F f n :=
  fun a b i j => (h a b i j).mono le

private noncomputable def names (I : Type) [Fintype I] : I ≃ slots (word (Fintype.card I)) :=
  Fintype.equivOfCardEq (by simp)

theorem comp [Fintype J] {g : (J → Bool) → (K → Bool)} (h : BNet F f m) (k : BNet F g n) :
    BNet F (g ∘ f) (m + n) := by
  intro a c i l
  let b := word (Fintype.card J)
  let j : J ≃ slots b := names J
  simpa only [Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    (h a b i j).comp (k b c j l)

theorem of_layout {a b : Wire} (i : I ≃ slots a) (j : J ≃ slots b)
    (h : DNet F a b (fun x => (bits b).symm (f (bits a x ∘ i) ∘ j.symm)) m) :
    BNet F f m := by
  intro c d k l
  have hp := (h.pre (rewire_reindex (i.symm.trans k))).post (rewire_reindex (l.symm.trans j))
  simpa [reindex, Function.comp_def] using hp

theorem parallel [Fintype I] [Fintype J] [Fintype K] {L : Type} [Fintype L]
    {g : (K → Bool) → (L → Bool)} (h : BNet F f m) (k : BNet F g n) :
    BNet F (fun x => Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))) (m + n) := by
  let a := word (Fintype.card I)
  let b := word (Fintype.card J)
  let c := word (Fintype.card K)
  let d := word (Fintype.card L)
  apply of_layout (a := .pair a c) (b := .pair b d)
    ((names I).sumCongr (names K)) ((names J).sumCongr (names L))
  exact (h a b (names I) (names J)).par (k c d (names K) (names L))

theorem id (F I : Type) [Field F] [Fintype I] :
    BNet F (_root_.id : (I → Bool) → _) (Fintype.card I) := by
  intro a b i j
  rw [Fintype.card_congr i, card_slots]
  exact (DNet.id F a).post (rewire_reindex (j.symm.trans i))

end BNet
end Unification.OmegaNetworks.Install
end

section
/-!
# Bounded dependence gives a linear circuit

First copy and permute the needed wires. Each output bit can then be
computed independently on its own bounded input bundle.
-/

namespace Unification.OmegaNetworks.Install

variable {F : Type} [Field F] {a b c : Wire}

def project (f : slots b → slots a) (x : Val a) : Val b :=
  (bits b).symm (bits a x ∘ f)

@[simp] theorem bits_project (f : slots b → slots a) (x : Val a) (i : slots b) :
    bits b (project f x) i = bits a x (f i) :=
  congrFun ((bits b).apply_symm_apply _) i

private theorem split {U V : Type} (b : Wire) (f : slots b → U ⊕ V) :
    ∃ (l r : Wire) (e : slots b ≃ slots l ⊕ slots r)
      (u : slots l → U) (v : slots r → V), ∀ j, f j = Sum.map u v (e j) := by
  induction b with
  | unit => exact ⟨.unit, .unit, (Equiv.sumEmpty Empty Empty).symm,
      Empty.elim, Empty.elim, fun j => j.elim⟩
  | bit =>
    rcases h : f () with x | y
    · exact ⟨.bit, .unit, (Equiv.sumEmpty Unit Empty).symm,
        fun _ => x, Empty.elim, fun _ => h⟩
    · exact ⟨.unit, .bit, (Equiv.emptySum Empty Unit).symm,
        Empty.elim, fun _ => y, fun _ => h⟩
  | pair a b ha hb =>
    obtain ⟨l, r, e, u, v, h⟩ := ha (f ∘ Sum.inl)
    obtain ⟨l', r', e', u', v', h'⟩ := hb (f ∘ Sum.inr)
    refine ⟨.pair l l', .pair r r', (e.sumCongr e').trans (Equiv.sumSumSumComm _ _ _ _),
      Sum.elim u u', Sum.elim v v', ?_⟩
    rintro (j | j)
    · specialize h j
      cases he : e j <;> simp_all
    · specialize h' j
      cases he : e' j <;> simp_all

private theorem broadcast (F : Type) [Field F] (n : ℕ) :
    DNet F .bit (word n) (fun x => (bits (word n)).symm (fun _ => x)) (1 + 2 * n) := by
  induction n with
  | zero => exact DNet.discard F .bit
  | succ n ih =>
    exact ((DNet.id F .bit).pair ih).mono (by simp [wd]; omega)

theorem project_net (F : Type) [Field F] (f : slots b → slots a) :
    DNet F a b (project f) (wd a + 2 * wd b) := by
  induction a generalizing b with
  | unit =>
    let e : slots b ≃ slots .unit :=
      ⟨f, Empty.elim, fun i => (f i).elim, fun i => i.elim⟩
    exact ((DNet.id F .unit).post (rewire_reindex e)).mono (Nat.zero_le _)
  | bit =>
    let e : slots b ≃ slots (word (wd b)) := Fintype.equivOfCardEq (by simp)
    have h := (broadcast F (wd b)).post (rewire_reindex e)
    convert h using 1 <;> try rfl
    funext x
    apply (bits b).injective
    funext j
    simp [bits_project, bits_reindex]
    rfl
  | pair a c ha hc =>
    obtain ⟨l, r, e, u, v, h⟩ := split b f
    have hp := ((ha u).par (hc v)).post (rewire_reindex (a := .pair l r) e)
    have hw : wd b = wd l + wd r := by simpa using Fintype.card_congr e
    convert hp.mono (n := wd (.pair a c) + 2 * wd b) (by simp [wd, hw]; omega) using 1
    funext x
    apply (bits b).injective
    funext j
    simp only [bits_project, bits_reindex, h j]
    cases e j with
    | inl i => exact (bits_project u x.1 i).symm
    | inr i => exact (bits_project v x.2 i).symm

private theorem assemble {I : Type} (F : Type) [Field F] (R : ℕ)
    (b : Wire) (f : (I → Bool) → slots b → Bool) (h : Depends f R) :
    ∃ (u : Wire) (p : slots u → I) (g : Val u → Val b),
      wd u ≤ R * wd b ∧ DNet F u b g (8 * 2 ^ (R + 1) * wd b) ∧
      ∀ x, bits b (g ((bits u).symm (x ∘ p))) = f x := by
  classical
  induction b with
  | unit =>
    refine ⟨.unit, Empty.elim, id, ?_, ?_, fun x => funext fun j => j.elim⟩
    · exact Nat.zero_le _
    · exact (DNet.id F .unit).mono (Nat.zero_le _)
  | bit =>
    obtain ⟨S, hs, he⟩ := h ()
    let u := word S.card
    let e : slots u ≃ S := @Fintype.equivOfCardEq (slots u) S (slotsFintype u) _
      ((card_slots u).trans ((wd_word _).trans (Fintype.card_coe S).symm))
    let g (v : Val u) := f (fun i => if hi : i ∈ S then bits u v (e.symm ⟨i, hi⟩) else false) ()
    refine ⟨u, fun j => ↑(e j), g, by simpa [wd, u], ?_, ?_⟩
    · obtain ⟨v, hv, hm⟩ := Net.dense u .bit (fun x y => if g x = y then (1 : F) else 0)
      refine ⟨v, hm.trans ?_, hv⟩
      simp only [u, wd_word, wd, mul_one]
      gcongr
    · intro x
      funext j
      apply he
      intro i hi
      simp [hi]
  | pair b c hb hc =>
    obtain ⟨u, p, g, hu, hg, he⟩ := hb (fun x i => f x (.inl i)) (fun i => h (.inl i))
    obtain ⟨v, r, l, hv, hl, hd⟩ := hc (fun x i => f x (.inr i)) (fun i => h (.inr i))
    refine ⟨.pair u v, Sum.elim p r, _, ?_, (hg.par hl).mono ?_, ?_⟩
    · simpa only [wd, mul_add] using Nat.add_le_add hu hv
    · simp [wd, mul_add]
    · intro x
      funext j
      rcases j with j | j
      · exact congrFun (he x) j
      · exact congrFun (hd x) j

def localCost (R : ℕ) := 2 * R + 8 * 2 ^ (R + 1)

theorem Depends.bnet {I J : Type} [Fintype I] [Fintype J] {R : ℕ}
    {f : (I → Bool) → J → Bool} (h : Depends f R) (F : Type) [Field F] :
    BNet F f (Fintype.card I + localCost R * Fintype.card J) := by
  intro a b i j
  obtain ⟨u, p, g, hu, hg, he⟩ := assemble F R b (fun x => f x ∘ j.symm) (fun z => h (j.symm z))
  have hn := (project_net F (i ∘ p)).comp hg
  have hcost : wd a + 2 * wd u + 8 * 2 ^ (R + 1) * wd b ≤
      Fintype.card I + localCost R * Fintype.card J := by
    rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots,
      localCost, add_mul, mul_assoc 2 R]
    omega
  convert hn.mono hcost using 1
  funext x
  apply (bits b).injective
  rw [Equiv.apply_symm_apply]
  exact (he (bits a x ∘ i)).symm

end Unification.OmegaNetworks.Install
end

section
/-! # Parallel computation on named bundles -/

namespace Unification.OmegaNetworks.Install.BNet

variable {F I J K L : Type} [Field F] {f : (I → Bool) → (J → Bool)} {m n : ℕ}

theorem rename (h : BNet F f m) (e : I ≃ K) (d : J ≃ L) :
    BNet F (fun x => f (x ∘ e) ∘ d.symm) m := fun a b i j => h a b (e.trans i) (d.trans j)

theorem pull [Fintype I] [Fintype K] (h : BNet F f m) (e : I → K) :
    BNet F (fun x => f (x ∘ e)) (Fintype.card K + 2 * Fintype.card I + m) := by
  have hp : BNet F (fun x => x ∘ e) (Fintype.card K + 2 * Fintype.card I) := by
    intro a b i j
    rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots]
    exact project_net F (i ∘ e ∘ j.symm)
  exact hp.comp h

theorem pair [Fintype I] [Fintype J] [Fintype K] {g : (I → Bool) → (K → Bool)}
    (h : BNet F f m) (k : BNet F g n) :
    BNet F (fun x => Sum.elim (f x) (g x)) (5 * Fintype.card I + m + n) := by
  have t := (h.parallel k).pull (Sum.elim _root_.id _root_.id)
  exact t.mono (by rw [Fintype.card_sum]; omega)

theorem family [Fintype I] [Fintype J] (t : ℕ)
    (f : Fin (2 ^ t) → (I → Bool) → (J → Bool)) (h : ∀ i, BNet F (f i) m) :
    BNet F (fun (x : Fin (2 ^ t) × I → Bool) (p : Fin (2 ^ t) × J) =>
      f p.1 (fun j => x (p.1, j)) p.2) (2 ^ t * m) := by
  induction t with
  | zero =>
    have k := (h 0).rename (Equiv.uniqueProd I (Fin 1)).symm (Equiv.uniqueProd J (Fin 1)).symm
    convert k using 1
    · funext x ⟨i, j⟩
      rw [Fin.eq_zero i]
      rfl
    · simp
  | succ t ih =>
    generalize he : 2 ^ (t + 1) = r at *
    rw [pow_succ, mul_two] at he
    subst r
    let e (M : Type) := (Equiv.sumProdDistrib (Fin (2 ^ t)) (Fin (2 ^ t)) M).symm.trans
      (finSumFinEquiv.prodCongr (.refl M))
    have l := ih (fun i => f (Fin.castAdd _ i)) fun i => h _
    have r := ih (fun i => f (Fin.natAdd _ i)) fun i => h _
    rw [add_mul]
    convert (l.parallel r).rename (e I) (e J) using 1
    funext x y
    obtain ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩ := (e J).surjective y <;>
      simp only [Function.comp_apply, Equiv.symm_apply_apply] <;> rfl

theorem share [Fintype I] [Fintype J] (t : ℕ)
    (f : Fin (2 ^ t) → (I → Bool) → (J → Bool)) (h : ∀ i, BNet F (f i) m) :
    BNet F (fun x (p : Fin (2 ^ t) × J) => f p.1 x p.2)
      (2 ^ t * (3 * Fintype.card I + m)) := by
  apply ((family t f h).pull Prod.snd).mono
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_right (Fintype.card I) (Nat.one_le_pow t 2 (by decide))]

private theorem any_word (F : Type) [Field F] (n : ℕ) :
    DNet F (word n) .bit (fun x => decide (∃ j, bits (word n) x j = true)) (2 * n + 1) := by
  induction n with
  | zero => exact .table _ _ _ _ (by decide)
  | succ n ih =>
    have gate := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 || x.2) (by decide)
    convert ((DNet.id F .bit).par ih).comp gate using 1
    · funext x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨j | j, hj⟩
        · exact .inl hj
        · exact .inr ⟨j, hj⟩
      · rintro (hj | ⟨j, hj⟩)
        · exact ⟨.inl (), hj⟩
        · exact ⟨.inr j, hj⟩
    · simp [wd]; omega

theorem any (F I : Type) [Field F] [Fintype I] :
    BNet F (fun (x : I → Bool) (_ : Unit) => decide (∃ i, x i = true)) (2 * Fintype.card I + 1) := by
  let n := Fintype.card I
  let i : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  apply of_layout (a := word n) (b := .bit) i (.refl Unit)
  convert any_word F n using 1
  funext x
  change decide (∃ j, bits (word n) x (i j) = true) = _
  simp only [decide_eq_decide]
  exact ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨j, hj⟩ => ⟨i.symm j, by simpa⟩⟩

end Unification.OmegaNetworks.Install.BNet
end

section
/-!
# Scalar weights on named exterior bits

Deterministic preprocessing selects exactly one assignment in a contraction.
Disjoint copies of a weight multiply, with no extra vertices.
-/

namespace Unification.OmegaNetworks.Install

def Weight (F : Type) [Field F] {I : Type} (f : (I → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : I ≃ slots a), ∃ v ≤ m, Net F a .unit (fun x _ => f (bits a x ∘ i)) v

variable {F I J : Type} [Field F] {m n : ℕ}

theorem BNet.weight [Fintype J] {f : (I → Bool) → J → Bool} {g : (J → Bool) → F}
    (h : BNet F f m) (k : Weight F g n) : Weight F (g ∘ f) (m + n) := by
  intro a i
  let b := word (Fintype.card J)
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h a b i j
  obtain ⟨w, hw, k⟩ := k b j
  refine ⟨v + w, Nat.add_le_add hv hw, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h.comp k

namespace Weight

variable {f : (I → Bool) → F}

theorem mono (h : Weight F f m) (le : m ≤ n) : Weight F f n := by
  intro a i
  obtain ⟨v, hv, h⟩ := h a i
  exact ⟨v, hv.trans le, h⟩

theorem of_layout {a : Wire} (i : I ≃ slots a)
    (h : ∃ v ≤ m, Net F a .unit (fun x _ => f (bits a x ∘ i)) v) : Weight F f m := by
  intro b j
  obtain ⟨v, hv, h⟩ := h
  refine ⟨v, hv, ?_⟩
  simpa [Function.comp_def] using h.pre (rewire_reindex (i.symm.trans j))

theorem rename (h : Weight F f m) (e : I ≃ J) : Weight F (fun x => f (x ∘ e)) m :=
  fun a i => h a (e.trans i)

private theorem twice [Fintype I] (h : Weight F f m) :
    Weight F (fun x => f (x ∘ Sum.inl) * f (x ∘ Sum.inr)) (m + m) := by
  let a := word (Fintype.card I)
  let i : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h a i
  apply of_layout (a := .pair a a) (i.sumCongr i)
  exact ⟨v + v, Nat.add_le_add hv hv, (h.par h).post (.unit' _)⟩

theorem prod [Fintype I] (h : Weight F f m) (w : ℕ) :
    Weight F (fun x : Fin (2 ^ w) × I → Bool => ∏ i : Fin (2 ^ w), f (fun j => x (i, j)))
      (2 ^ w * m) := by
  induction w with
  | zero =>
    rw [pow_zero, one_mul]
    simpa [Function.comp_def] using h.rename (Equiv.uniqueProd I (Fin 1)).symm
  | succ w ih =>
    rw [pow_succ, mul_two, add_mul]
    let e := (Equiv.sumProdDistrib (Fin (2 ^ w)) (Fin (2 ^ w)) I).symm.trans
      (finSumFinEquiv.prodCongr (.refl I))
    convert ih.twice.rename e using 1
    funext x
    rw [Fin.prod_univ_add]
    rfl

end Weight
end Unification.OmegaNetworks.Install
end

/-! # Little-endian binary addresses -/

namespace Unification.OmegaNetworks.Control

theorem value_lt (h : ℕ) (x : Val (word h)) : Lookup.value h x < 2 ^ h := by
  induction h with
  | zero => simp [Lookup.value]
  | succ h ih =>
    obtain ⟨b, y⟩ := x
    have := ih y
    cases b <;> simp [Lookup.value, pow_succ] <;> omega

theorem value_injective (h : ℕ) : Function.Injective (Lookup.value h) := by
  induction h with
  | zero => exact fun _ _ _ => rfl
  | succ h ih =>
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    cases i <;> cases j <;> simp [Lookup.value] at he <;> first | omega | exact Prod.ext rfl (ih he)

def index (w : ℕ) : Val (word w) ≃ Fin (2 ^ w) where
  toFun k := ⟨Lookup.value w k, value_lt w k⟩
  invFun k := Lookup.bits w k
  left_inv k := value_injective w (Lookup.value_bits (value_lt w k))
  right_inv k := Fin.ext (Lookup.value_bits k.isLt)

def decode (w : ℕ) : (slots (word w) → Bool) ≃ Fin (2 ^ w) :=
  (bits (word w)).symm.trans (index w)

def read (w : ℕ) (x : Fin (2 ^ w) ⊕ (Fin (2 ^ w) × slots (word w)) → Bool) (i : Fin (2 ^ w)) : Bool :=
  x (.inl (decode w (fun j => x (.inr (i, j)))))

end Unification.OmegaNetworks.Control

section
/-! # Occurrence ranks in a finite sequence -/

namespace Unification.OmegaNetworks.Control
open Finset

variable {n : ℕ} {A : Type} [DecidableEq A]

/-- Count occurrences at earlier positions, or in the whole sequence for `none`. -/
def histogram (x : Fin n → A) (z : A) (j : Option (Fin n)) : ℕ :=
  (univ.filter fun i => x i = z ∧ ∀ k, j = some k → i < k).card

def rank (x : Fin n → A) (i : Fin n) : ℕ := histogram x (x i) (some i)

variable (x : Fin n → A)

theorem histogram_some (z : A) (j : Fin n) :
    histogram x z (some j) = (univ.filter fun i => x i = z ∧ i < j).card := by
  simp [histogram]

theorem histogram_none (z : A) :
    histogram x z none = (univ.filter fun i => x i = z).card := by
  simp [histogram]

theorem histogram_le (z : A) (j : Option (Fin n)) : histogram x z j ≤ n := by
  unfold histogram
  exact (card_filter_le ..).trans_eq (card_fin n)

theorem rank_lt (i : Fin n) : rank x i < histogram x (x i) none := by
  rw [rank, histogram_some, histogram_none]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
  · intro he
    have := congrArg (i ∈ ·) he
    simp at this

theorem rank_mono {i j : Fin n} (he : x i = x j) (h : i < j) : rank x i < rank x j := by
  rw [rank, rank, histogram_some, histogram_some, he]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨_, hz, hi⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_univ _, hz, hi.trans h⟩
  · intro hh
    have := congrArg (i ∈ ·) hh
    simp [h, he] at this

theorem rank_injective : Function.Injective (fun i => (x i, rank x i)) := by
  intro i j he
  obtain ⟨hz, hr⟩ := Prod.mk.inj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((rank_mono x hz hij).ne hr).elim
  · exact hij
  · exact ((rank_mono x hz.symm hij).ne hr.symm).elim

theorem rank_range (z : A) (r : ℕ) :
    (∃ i, x i = z ∧ rank x i = r) ↔ r < histogram x z none := by
  let S := univ.filter (fun i => x i = z)
  have hi : Set.InjOn (rank x) ↑S := by
    intro i h₁ j h₂ h
    exact rank_injective x (Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
  have he : S.image (rank x) = range (histogram x z none) := by
    apply eq_of_subset_of_card_le
    · rintro k hk
      obtain ⟨i, hz, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((mem_filter.mp hz).2 ▸ rank_lt x i)
    · rw [card_range, card_image_of_injOn hi, histogram_none]
  simpa [S] using congrArg (r ∈ ·) he

end Unification.OmegaNetworks.Control
end

section
/-!
# Binary prefix counts

At each bit, keep the old count and send the updated one to the next
position. Only that counter is connected between two blocks.
-/

namespace Unification.OmegaNetworks.Control

private def run (t : ℕ) :
    (h : ℕ) → Val (.pair (word t) (tree h .bit)) → Val (.pair (tree h (word t)) (word t))
  | 0, x => (x.1, if x.2 then Lookup.inc t x.1 else x.1)
  | h + 1, x =>
    let l := run t h (x.1, x.2.1)
    let r := run t h (l.2, x.2.2)
    ((l.1, r.1), r.2)

private theorem run_net (F : Type) [Field F] (t h : ℕ) :
    DNet F (.pair (word t) (tree h .bit)) (.pair (tree h (word t)) (word t))
      (run t h) (2 ^ h * (200 * (1 + t))) := by
  induction h with
  | zero =>
    have a := DNet.fst F (word t) .bit
    have b := DNet.snd F (word t) .bit
    have next := (((a.comp (Lookup.inc_net F t)).pair a).pair b).comp (selectWord F t)
    exact (a.pair next).mono (by simp only [pow_zero, one_mul, wd_word, wd]; omega)
  | succ h ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ((ih.plug ih).pre (.assoc' _ _ _)).post (.assoc' _ _ _)

private def counts (t k : ℕ) : List Bool → List (Val (word t))
  | [] => []
  | b::bs => Lookup.bits t k :: counts t (k + b.toNat) bs

private theorem counts_append (t k : ℕ) (xs ys : List Bool) :
    counts t k (xs ++ ys) = counts t k xs ++ counts t (k + xs.count true) ys := by
  induction xs generalizing k with
  | nil => simp [counts]
  | cons b xs ih => cases b <;> simp [counts, ih, Nat.add_left_comm, Nat.add_comm]

private theorem run_eq (t h k : ℕ) (x : Val (tree h .bit)) :
    flatten h (run t h (Lookup.bits t k, x)).1 = counts t k (flatten h x) ∧
    (run t h (Lookup.bits t k, x)).2 = Lookup.bits t (k + (flatten h x).count true) := by
  induction h generalizing k with
  | zero =>
    cases x <;> simp [flatten, counts, run, Lookup.bits, Function.iterate_succ_apply']
  | succ h ih =>
    simp only [run, flatten, counts_append, List.count_append, (ih _ x.1).1, (ih _ x.1).2,
      (ih _ x.2).1, (ih _ x.2).2, Nat.add_assoc, and_self]

private theorem histogram_succ {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) :
    histogram x true (some i.succ) = (x 0).toNat + histogram (fun j => x j.succ) true (some i) := by
  rw [histogram_some, histogram_some, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases x 0 <;> simp

private theorem counts_ofFn {n : ℕ} (x : Fin n → Bool) (t k : ℕ) :
    counts t k (List.ofFn x) =
      List.ofFn (fun i => Lookup.bits t (k + histogram x true (some i))) ∧
    (List.ofFn x).count true = histogram x true none := by
  induction n generalizing k with
  | zero => simp [counts, histogram_none]
  | succ n ih =>
    obtain ⟨h, he⟩ := ih (fun i => x i.succ) (k + (x 0).toNat)
    have hz : histogram x true (some 0) = 0 := by simp [histogram_some]
    constructor
    · rw [List.ofFn_succ, List.ofFn_succ, counts, h]
      simp only [hz, Nat.add_zero, histogram_succ, Nat.add_assoc]
    · rw [List.ofFn_succ, List.count_cons, he, histogram_none, histogram_none,
        Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      cases x 0 <;> simp [add_comm]

def bitPrefix (h : ℕ) (x : Val (tree h .bit)) :
    Val (.pair (tree h (word (h + 1))) (word (h + 1))) :=
  run (h + 1) h (Lookup.zero _, x)

theorem prefix_net (F : Type) [Field F] (h : ℕ) :
    DNet F (tree h .bit) (.pair (tree h (word (h + 1))) (word (h + 1)))
      (bitPrefix h) (500 * 2 ^ h * (h + 1)) := by
  have init := ((Lookup.const_net F (word (h + 1)) (Lookup.zero _)).par (DNet.id F (tree h .bit))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  apply (init.comp (run_net F (h + 1) h)).mono
  simp only [wd_tree, wd, wd_word]
  have hh := Nat.one_le_pow h 2 (by decide)
  nlinarith [Nat.mul_le_mul_right h hh]

theorem prefix_eq (h : ℕ) (x : Val (tree h .bit)) (r : Fin (2 ^ h) → Bool)
    (he : List.ofFn r = flatten h x) :
    flatten h (bitPrefix h x).1 = List.ofFn (fun i => Lookup.bits (h + 1) (histogram r true (some i))) ∧
    (bitPrefix h x).2 = Lookup.bits (h + 1) (histogram r true none) := by
  have hh := run_eq (h + 1) h 0 x
  obtain ⟨ha, hb⟩ := counts_ofFn r (h + 1) 0
  rw [← he, ha, hb] at hh
  simpa only [Nat.zero_add, bitPrefix, Lookup.bits, Function.iterate_zero_apply] using hh

theorem equal_net (F : Type) [Field F] (a : Wire) (z : Val a) :
    DNet F a .bit (fun y => decide (y = z)) (10 * wd a + 1) := by
  obtain ⟨e, he, hi⟩ := Rewire.exists_of_width (wd_word (wd a)).symm
  have h := ((DNet.id F a).par (Lookup.const_net F a z)).pre (.unit' _)
  have cmp := h.comp ((Lookup.eq_net F (wd a)).pre (he.par he))
  simpa only [hi.eq_iff] using cmp.mono (n := 10 * wd a + 1) (by omega)

theorem histogram_net (F : Type) [Field F] (a : Wire) (h : ℕ) (z : Val a) :
    ∃ f, DNet F (tree h a) (.pair (tree h (word (h + 1))) (word (h + 1)))
      f (2 ^ h * (wd a * 20 + 1000 * (h + 1))) ∧
      ∀ (x : Val (tree h a)) (r : Fin (2 ^ h) → Val a), List.ofFn r = flatten h x →
        flatten h (f x).1 = List.ofFn (fun i => Lookup.bits (h + 1) (histogram r z (some i))) ∧
        (f x).2 = Lookup.bits (h + 1) (histogram r z none) := by
  have hn := (Tagged.mapRows_net (equal_net F a z) h).comp (prefix_net F h)
  refine ⟨_, hn.mono (by ring_nf; omega), fun x r he => ?_⟩
  have hh := prefix_eq h (Tagged.mapRows (b := .bit) (fun y => decide (y = z)) h x)
    (fun i => decide (r i = z)) (by rw [Tagged.flatten_mapRows, ← he, List.map_ofFn]; rfl)
  simpa only [histogram, decide_eq_true_eq] using hh

def bitLayout {h : ℕ} (L : Layout .bit (tree h .bit) (Fin (2 ^ h))) :
    Fin (2 ^ h) ≃ slots (tree h .bit) :=
  (Equiv.prodUnique _ Unit).symm.trans L.positions

private def outputs {a : Wire} {h : ℕ} (L : Layout a (tree h a) (Fin (2 ^ h))) :
    Option (Fin (2 ^ h)) × slots a ≃ slots (.pair (tree h a) a) :=
  ((Equiv.optionEquivSumPUnit _).prodCongr (.refl _)).trans
    ((Equiv.sumProdDistrib _ Unit _).trans (L.positions.sumCongr (Equiv.uniqueProd _ Unit)))

theorem prefix_bnet (F : Type) [Field F] (h : ℕ) :
    Install.BNet F (fun (x : Fin (2 ^ h) → Bool) (p : Option (Fin (2 ^ h)) × slots (word (h + 1))) =>
      bits (word (h + 1)) (Lookup.bits (h + 1) (histogram x true p.1)) p.2)
      (1000 * 2 ^ h * (h + 1)) := by
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  obtain ⟨P, hP⟩ := Layout.exists_tree (word (h + 1)) h
  apply Install.BNet.of_layout (bitLayout L) (outputs P)
  convert (prefix_net F h).mono (n := 1000 * 2 ^ h * (h + 1)) (by gcongr; decide) using 1
  funext x
  apply (bits _).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨hs, hn⟩ := prefix_eq h x (L.read x) (hL _)
  have hs' := List.ofFn_injective ((hP _).trans hs)
  funext z
  obtain ⟨⟨i, k⟩, rfl⟩ := (outputs P).surjective z
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change bits (word (h + 1)) (Lookup.bits (h + 1) (histogram (L.read x) true i)) k = _
  cases i with
  | none => rw [← hn]; rfl
  | some i =>
    have hp := congrFun hs' i
    rw [← hp, Layout.read, Equiv.apply_symm_apply]
    rfl

end Unification.OmegaNetworks.Control
end

section
/-!
# Selecting positions by occurrence rank

Dividing a little-endian count by a power of two discards leading wires.
A comparison with a constant selects the required bucket.
-/

namespace Unification.OmegaNetworks.Control

private theorem value_test (F : Type) [Field F] (t j : ℕ) :
    DNet F (word t) .bit (fun x => decide (Lookup.value t x = j)) (10 * t + 1) := by
  by_cases h : j < 2 ^ t
  · have e (x) : Lookup.value t x = j ↔ x = Lookup.bits t j := by
      rw [← (value_injective t).eq_iff, Lookup.value_bits h]
    simpa only [e, wd_word] using equal_net F (word t) (Lookup.bits t j)
  · have e (x) : Lookup.value t x ≠ j := (value_lt t x).trans_le (le_of_not_gt h) |>.ne
    have hs := (DNet.discard F (word t)).comp (Lookup.const_net F .bit false)
    simpa only [e, decide_false] using hs.mono (n := 10 * t + 1) (by simp [wd]; omega)

theorem quotient_test (F : Type) [Field F] (t q j : ℕ) :
    DNet F (word t) .bit (fun x => decide (Lookup.value t x / 2 ^ q = j)) (10 * t + 1) := by
  induction t generalizing q with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ t ih =>
    cases q with
    | zero => simpa only [pow_zero, Nat.div_one] using value_test F (t + 1) j
    | succ q =>
      have hs := ((DNet.discard F .bit).par (ih q)).post ((Rewire.swap _ _).comp (.unit _))
      convert hs.mono (n := 10 * (t + 1) + 1) (by simp only [wd]; omega) using 1
      funext x
      have he : Lookup.value (t + 1) x / 2 = Lookup.value t x.2 := by
        obtain ⟨b, x⟩ := x
        cases b <;> simp [Lookup.value]
        omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, he]

theorem flatten_zip {a b c : Wire} (f : Val a → Val b → Val c)
    (h : ℕ) (x : Val (tree h a)) (y : Val (tree h b)) :
    flatten h (Tagged.zipRows f h x y) = List.zipWith f (flatten h x) (flatten h y) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [flatten, Tagged.zipRows, ih]
    rw [List.zipWith_append (by simp [Tagged.length_flatten])]

theorem zip_ofFn {A B C : Type} {n : ℕ} (f : A → B → C) (x : Fin n → A) (y : Fin n → B) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

theorem bucket_bnet (F : Type) [Field F] (h q j : ℕ) :
    Install.BNet F (fun (x : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) =>
      x i && decide (histogram x true (some i) / 2 ^ q = j)) (1000 * 2 ^ h * (h + 1)) := by
  let test (b : Bool) (v : Val (word (h + 1))) := b && decide (Lookup.value _ v / 2 ^ q = j)
  have ht := ((DNet.id F .bit).par (quotient_test F (h + 1) q j)).comp
    (DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide))
  have hp := (prefix_net F h).comp (DNet.fst F _ _)
  have hs := ((DNet.id F (tree h .bit)).pair hp).comp
    (Tagged.zipRows_net (a := .bit) (b := word (h + 1)) (c := .bit) (f := test) ht h)
  have hc := hs.mono (n := 1000 * 2 ^ h * (h + 1)) (by
    simp only [wd, wd_tree, wd_word]
    have := Nat.one_le_pow h 2 (by decide)
    nlinarith [Nat.mul_le_mul_right h this])
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  apply Install.BNet.of_layout (bitLayout L) (bitLayout L)
  convert hc using 1
  funext x
  have hx := (prefix_eq h x (L.read x) (hL _)).1
  apply L.injective
  apply List.ofFn_injective
  rw [hL (Tagged.zipRows ..), flatten_zip, hx, ← hL x, zip_ofFn]
  congr 1
  funext i
  have hv : histogram (L.read x) true (some i) < 2 ^ (h + 1) :=
    (histogram_le ..).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  simp only [test, Lookup.value_bits hv]
  change bits (tree h .bit) ((bits (tree h .bit)).symm _) (bitLayout L i) = _
  rw [Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end Unification.OmegaNetworks.Control
end

section
/-!
# Checking agreement on repeated addresses

Sort by address and then by bit. Complement the bit on every row and
test whether the list is still sorted. This holds exactly when all
rows with the same address agree.
-/

namespace Unification.OmegaNetworks.Control

abbrev entry (h : ℕ) := Wire.pair (word h) .bit

def Agree {h : ℕ} (xs : List (Val (entry h))) : Prop :=
  ∀ i ∈ xs, ∀ j ∈ xs, i.1 = j.1 → i.2 = j.2

private local instance order (h : ℕ) : LinearOrder (Val (entry h)) :=
  @Prod.Lex.instLinearOrder _ _ (wordOrder h) inferInstance

private local instance (h : ℕ) : LT (Val (entry h)) := (order h).toLT
private local instance (h : ℕ) : LE (Val (entry h)) := (order h).toLE
private local instance (h : ℕ) : Min (Val (entry h)) := (order h).toMin
private local instance (h : ℕ) : Max (Val (entry h)) := (order h).toMax
private local instance (h : ℕ) : Preorder (Val (entry h)) := (order h).toPreorder

private def flip (h : ℕ) (i : Val (entry h)) : Val (entry h) := (i.1, !i.2)

private theorem le_iff {h : ℕ} (i j : Val (entry h)) :
    i ≤ j ↔ i.1 < j.1 ∨ i.1 = j.1 ∧ i.2 ≤ j.2 :=
  Prod.Lex.toLex_le_toLex

private theorem both {h : ℕ} (i j : Val (entry h)) (ho : i ≤ j) :
    flip h i ≤ flip h j ↔ (i.1 = j.1 → i.2 = j.2) := by
  rw [le_iff] at ho ⊢
  rcases ho with ho | ⟨he, hb⟩
  · simp [flip, ho, ho.ne]
  · simp only [flip, he, lt_self_iff_false, true_and, false_or, true_implies]
    cases x : i.2 <;> cases y : j.2 <;> simp [x, y] at *
    exact (by decide : ¬(true ≤ false)) hb

private theorem agree_iff {h : ℕ} (xs : List (Val (entry h))) (hs : xs.Pairwise (· ≤ ·)) :
    (xs.map (flip h)).Pairwise (· ≤ ·) ↔ Agree xs := by
  rw [List.pairwise_map]
  constructor
  · intro ht
    have hp := (hs.and ht).imp (fun e => (both _ _ e.1).mp e.2)
    intro i hi j hj he
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hj
    rcases lt_trichotomy a b with h | rfl | h
    · exact List.pairwise_iff_getElem.mp hp a b ha hb h he
    · rfl
    · exact (List.pairwise_iff_getElem.mp hp b a hb ha h he.symm).symm
  · intro ht
    exact hs.imp_of_mem fun hi hj h => (both _ _ h).mpr (ht _ hi _ hj)

variable (F : Type) [Field F] (h : ℕ)

private theorem compare_net : DNet F (.pair (entry h) (entry h)) .bit
    (fun x => decide (x.1 < x.2)) (250 * (h + 1)) := by
  have bit := DNet.table F (.pair .bit .bit) .bit (fun x => decide (x.1 < x.2)) (by decide)
  exact (Tagged.lex_compare (compare_lt F h) bit).mono (by simp only [wd_word]; omega)

private theorem exchange : DNet F (.pair (entry h) (entry h)) (.pair (entry h) (entry h))
    (fun x => (min x.1 x.2, max x.1 x.2)) (500 * (h + 1)) := by
  let a := entry h
  have rev := Rewire.swap (word h) .bit
  have sel := ((selectWord F (h + 1)).pre ((rev.par rev).par (.id .bit))).post (.swap _ _)
  have cmp := (DNet.id F (.pair a a)).pair (compare_net F h)
  have net := cmp.comp (sel.pair (sel.pre ((Rewire.swap a a).par (.id .bit))))
  convert net.mono (n := 500 * (h + 1)) (by simp only [a, wd, wd_word]; omega) using 1
  funext ⟨x, y⟩
  by_cases ho : x < y
  · simp [ho, min_eq_left ho.le, max_eq_right ho.le]
  · simp [ho, min_eq_right (le_of_not_gt ho), max_eq_left (le_of_not_gt ho)]

theorem agree_net (w : ℕ) :
    ∃ f, DNet F (tree w (entry h)) .bit f (800 * 2 ^ w * (w + 1) ^ 2 * (h + 1)) ∧
      ∀ x, f x = true ↔ Agree (flatten w x) := by
  have flip_net : DNet F (entry h) (entry h) (flip h) (wd (word h) + 1) :=
    (DNet.id F (word h)).par (DNet.table F .bit .bit Bool.not (by decide))
  have sort := sortTree_net (exchange F h) w
  have net := (sort.comp (Tagged.mapRows_net flip_net w)).comp (Tagged.check_order (compare_net F h) w)
  refine ⟨_, net.mono ?_, fun x => ?_⟩
  · simp only [wd, wd_word]
    ring_nf
    omega
  · simp only [decide_eq_true_eq, Tagged.flatten_mapRows, agree_iff _ (sortTree_sorted w x)]
    simp only [Agree, (sortTree_perm w x).mem_iff]

end Unification.OmegaNetworks.Control
end

section
/-!
# Simultaneous reads from an array of bits

Pair each data bit with its fixed address and each proposed output bit
with its requested address. Consistency on the combined list uniquely
determines every output, even when the same address is requested often.
-/

namespace Unification.OmegaNetworks.Control
open Tagged

def fetch (h : ℕ) (data : Val (tree h .bit)) (addr : Val (word h)) : Bool :=
  (flatten h data)[Lookup.value h addr]'(by rw [length_flatten]; exact value_lt h addr)

def batchRead (h : ℕ) (x : Val (.pair (tree h .bit) (tree h (word h)))) : Val (tree h .bit) :=
  mapRows (a := word h) (b := .bit) (fetch h x.1) h x.2

private def pairs (h w : ℕ) :=
  zipRows (a := word h) (b := .bit) (c := entry h) Prod.mk w

private theorem entries (h w : ℕ) (f : Val (word h) → Bool)
    (a : Val (tree w (word h))) (b : Val (tree w .bit)) :
    (∀ p ∈ flatten w (pairs h w a b), f p.1 = p.2) ↔
      mapRows (b := .bit) f w a = b := by
  induction w with
  | zero => simp [flatten, pairs, mapRows, zipRows]
  | succ w ih =>
    change (∀ p ∈ flatten w (pairs h w a.1 b.1) ++ flatten w (pairs h w a.2 b.2),
      f p.1 = p.2) ↔ _
    rw [List.forall_mem_append, ih, ih]
    simp only [mapRows, Prod.ext_iff]

private theorem entry_mem (h w : ℕ) (a : Val (tree w (word h))) (b : Val (tree w .bit))
    (i : Val (word h)) (hi : i ∈ flatten w a) :
    ∃ y, (i, y) ∈ flatten w (pairs h w a b) := by
  induction w with
  | zero =>
    rw [List.mem_singleton.mp hi]
    exact ⟨b, List.mem_singleton_self _⟩
  | succ w ih =>
    rcases List.mem_append.mp hi with hl | hr
    · obtain ⟨y, hy⟩ := ih a.1 b.1 hl
      exact ⟨y, List.mem_append_left _ hy⟩
    · obtain ⟨y, hy⟩ := ih a.2 b.2 hr
      exact ⟨y, List.mem_append_right _ hy⟩

private theorem dictionary (h : ℕ) :
    ∃ keys : Val (tree h (word h)), (∀ i, i ∈ flatten h keys) ∧
      ∀ b : Val (tree h .bit), mapRows (b := .bit) (fetch h b) h keys = b := by
  let code (i : Fin (2 ^ h)) := Lookup.bits h i
  obtain ⟨keys, hk⟩ := Lookup.as_tree (a := word h) h (List.ofFn code) List.length_ofFn
  refine ⟨keys, ?_, fun b => flatten_inj h ?_⟩
  · intro i
    rw [hk, List.mem_ofFn]
    exact ⟨⟨Lookup.value h i, value_lt h i⟩, value_injective h (Lookup.value_bits (value_lt h i))⟩
  · rw [flatten_mapRows, hk]
    have hb := length_flatten h b
    apply List.ext_getElem (by simp [hb])
    intro i hi hj
    simp [code, fetch, Lookup.value_bits (show i < 2 ^ h by rw [← hb]; exact hj)]

private theorem read_iff (h : ℕ) (keys : Val (tree h (word h))) (ha : ∀ i, i ∈ flatten h keys)
    (hk : ∀ b : Val (tree h .bit), mapRows (b := .bit) (fetch h b) h keys = b)
    (b : Val (tree h .bit)) (a : Val (tree h (word h))) (y : Val (tree h .bit)) :
    Agree (flatten h (pairs h h keys b) ++ flatten h (pairs h h a y)) ↔
      batchRead h (b, a) = y := by
  have hl := (entries h h (fetch h b) keys b).mpr (hk b)
  unfold batchRead
  rw [← entries]
  constructor
  · intro he i hi
    obtain ⟨c, hc⟩ := entry_mem h h keys b i.1 (ha _)
    exact (hl _ hc).trans (he _ (List.mem_append_left _ hc) _ (List.mem_append_right _ hi) rfl)
  · intro hr i hi j hj he
    have all := List.forall_mem_append.mpr ⟨hl, hr⟩
    exact (all i hi).symm.trans (he ▸ all j hj)

theorem batch_read_net (F : Type) [Field F] (h : ℕ) :
    DNet F (.pair (tree h .bit) (tree h (word h))) (tree h .bit)
      (batchRead h) (10000 * 2 ^ h * (h + 1) ^ 3) := by
  obtain ⟨keys, ha, hk⟩ := dictionary h
  obtain ⟨f, checker, ok⟩ := agree_net F h (h + 1)
  have zip := zipRows_net (a := word h) (b := .bit) (c := entry h) (f := Prod.mk)
    (DNet.id F (entry h)) h
  have left := (((literal_net F _ keys).par (DNet.id F (tree h .bit))).pre
    ((Rewire.unit' _).comp (.swap _ _))).comp zip
  obtain ⟨v, hv, net⟩ := ((left.par zip).pre (.assoc _ _ _)).comp checker
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  refine ⟨v + 1 + wd (tree h .bit), ?_, Net.curry ?_⟩
  · simp only [wd_tree, wd_word, wd, pow_succ] at hv ⊢
    have hp := Nat.one_le_pow h 2 (by decide)
    ring_nf at hv ⊢
    omega
  · convert net.comp pin using 1
    funext ⟨⟨b, a⟩, y⟩ u
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have he := ok (pairs h h keys b, pairs h h a y)
    exact if_congr (he.trans (read_iff h keys ha hk b a y)).symm rfl rfl

end Unification.OmegaNetworks.Control
end

section
/-! # Reading an array in any exterior bit layout -/

namespace Unification.OmegaNetworks.Control

private theorem read_eq {a : Wire} {w : ℕ} (L : Layout a (tree w a) (Fin (2 ^ w)))
    (hL : ∀ x, List.ofFn (L.read x) = flatten w x) (x : Val (tree w a)) (i : Fin (2 ^ w)) :
    L.read x i = (flatten w x)[i.val]'(by rw [Tagged.length_flatten]; exact i.isLt) := by
  simp [← hL]

theorem read_net (F : Type) [Field F] (w : ℕ) :
    Install.BNet F (read w) (10000 * 2 ^ w * (w + 1) ^ 3) := by
  obtain ⟨D, hD⟩ := Layout.exists_tree .bit w
  obtain ⟨A, hA⟩ := Layout.exists_tree (word w) w
  let b : Fin (2 ^ w) ≃ slots (tree w .bit) :=
    (Equiv.prodUnique _ Unit).symm.trans D.positions
  let a := b.sumCongr A.positions
  apply Install.BNet.of_layout (a := .pair (tree w .bit) (tree w (word w))) (b := tree w .bit) a b
  convert batch_read_net F w using 1
  funext x
  apply D.injective
  funext i
  have deref (data : Val (tree w .bit)) (k : Val (word w)) :
      fetch w data k = D.read data (index w k) :=
    (read_eq D hD data (index w k)).symm
  have hmap : D.read (batchRead w x) i = fetch w x.1 (A.read x.2 i) := by
    simp only [read_eq D hD, read_eq A hA, batchRead, Tagged.flatten_mapRows, List.getElem_map]
  rw [hmap, deref]
  change (bits (tree w .bit)) ((bits (tree w .bit)).symm _) (b i) = _
  rw [Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

end Unification.OmegaNetworks.Control
end
