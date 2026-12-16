-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardHold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

section
/-! # Uniform polynomial bounds with a variable base -/

namespace Unification.OmegaNetworks.BatchDescent.Phase

structure Poly {I : Type*} (s f : I → ℕ) : Prop where
  two : ∀ i, 2 ≤ s i
  bound : ∃ k : ℕ, ∀ i, f i ≤ s i ^ k

namespace Poly
variable {I : Type*} {s t f g : I → ℕ}

theorem const (h : ∀ i, 2 ≤ s i) (n : ℕ) : Poly s (fun _ => n) :=
  ⟨h, n, fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (h i) n)⟩

theorem of_le (h : ∀ i, 2 ≤ s i) (hf : ∀ i, f i ≤ s i) : Poly s f :=
  ⟨h, 1, by simpa using hf⟩

theorem mono (h : Poly s f) (hg : ∀ i, g i ≤ f i) : Poly s g :=
  let ⟨k, hk⟩ := h.bound
  ⟨h.two, k, fun i => (hg i).trans (hk i)⟩

theorem grow (h : Poly s f) (ht : ∀ i, s i ≤ t i) : Poly t f :=
  let ⟨k, hk⟩ := h.bound
  ⟨fun i => (h.two i).trans (ht i), k, fun i => (hk i).trans (Nat.pow_le_pow_left (ht i) k)⟩

theorem pow_sum {n : ℕ} (h : 2 ≤ n) (i j : ℕ) : n ^ i + n ^ j ≤ n ^ (max i j + 1) := by
  have hi := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_left i j)
  have hj := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_right i j)
  rw [pow_succ]
  exact (Nat.add_le_add hi hj).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)

theorem add (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i + g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, max j k + 1, fun i => (Nat.add_le_add (hj i) (hk i)).trans (pow_sum (h.two i) ..)⟩

theorem mul (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i * g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, j + k, fun i => (Nat.mul_le_mul (hj i) (hk i)).trans_eq (pow_add ..).symm⟩

theorem pow (h : Poly s f) (n : ℕ) : Poly s (fun i => f i ^ n) :=
  let ⟨j, hj⟩ := h.bound
  ⟨h.two, j * n, fun i => (Nat.pow_le_pow_left (hj i) n).trans_eq (pow_mul ..).symm⟩

theorem of_exp (h : Poly s (fun i => 2 ^ f i)) : Poly s f :=
  h.mono (fun _ => Nat.lt_two_pow_self.le)

theorem exp_add (h : Poly s (fun i => 2 ^ f i)) (h' : Poly s (fun i => 2 ^ g i)) :
    Poly s (fun i => 2 ^ (f i + g i)) := by
  simpa only [pow_add] using h.mul h'

theorem clog (h : Poly s f) : Poly s (fun i => Nat.clog 2 (f i)) :=
  h.mono (fun _ => (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le)

theorem exp_clog (h : Poly s f) : Poly s (fun i => 2 ^ Nat.clog 2 (f i)) := by
  refine ((h.add (const h.two 1)).mul (const h.two 2)).mono fun i => ?_
  cases he : Nat.clog 2 (f i) with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have ht : ¬ f i ≤ 2 ^ k := fun hn => by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (by omega)

end Poly
end Unification.OmegaNetworks.BatchDescent.Phase
end

/-! # Circuits for counting marked candidates -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail.Compact

open Finset Install Classical
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] {a b M : ℕ}

private theorem countTest (p : ℕ → Prop) (hM : 2 ≤ M) (hJ : Fintype.card J ≤ M ^ 2) :
    BNet F (fun (x : J → Bool) (_ : Unit) => decide (p (univ.filter (fun j => x j = true)).card))
      (M ^ 25) := by
  let w := Nat.log 2 (M ^ 2) + 1
  have hp : M ^ 2 < 2 ^ w := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 2 ^ w ≤ 2 * M ^ 2 := by
    unfold w
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have hw := (Nat.lt_two_pow_self (n := w)).trans_le ht
  clear_value w
  let f (x : slots (word w) → Bool) (_ : Unit) := decide (p (Control.decode w x).val)
  have hdep : Depends f w := by
    intro i
    exact ⟨univ, by simp, fun x y h => congrArg (fun t => f t i) (funext fun j => h j (mem_univ _))⟩
  have h := BNet.comp (Processor.Register.weighted F w (fun _ : J => 1)) (hdep.bnet F)
  have hs : 20000 * (1 + Fintype.card J) * (1 + w) + (w + localCost w) ≤ M ^ 25 := by
    have hl : localCost w ≤ 40 * M ^ 2 := by unfold localCost; rw [pow_succ]; omega
    have hz : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 20000 * (2 * M ^ 2) * (2 * M ^ 2) + 42 * M ^ 2 := by gcongr <;> omega
      _ ≤ 80042 * M ^ 4 := by nlinarith only [hz]
      _ ≤ _ := by
        rw [show M ^ 25 = M ^ 21 * M ^ 4 from pow_add M 21 4]
        exact Nat.mul_le_mul_right _ ((by decide : 80042 ≤ 2 ^ 21).trans (Nat.pow_le_pow_left hM _))
  simp only [card_slots, wd_word, Fintype.card_unit, mul_one] at h
  convert h.mono hs using 1
  funext x t
  have hc : (univ.filter (fun j => x j = true)).card < 2 ^ w :=
    ((card_filter_le _ _).trans hJ).trans_lt hp
  simp only [f, Function.comp_apply, Processor.digits, Equiv.apply_symm_apply,
    Fin.val_ofNat, sum_boole, Nat.cast_id, Nat.mod_eq_of_lt hc]

def bound (M k : ℕ) := M ^ (25 + 6 * k)

def Gate (F : Type) [Field F] (M k : ℕ) (p : (I → Bool) → Prop) :=
  BNet F (fun x (_ : Unit) => decide (p x)) (bound M k)

namespace Gate

variable {p q : (I → Bool) → Prop} (hM : 2 ≤ M) (hI : Fintype.card I ≤ M ^ 2)

omit [Fintype I] in
theorem congr (h : Gate F M a p) (he : ∀ x, p x ↔ q x) : Gate F M a q := by
  simpa only [Gate, he] using h

include hM in
omit [Fintype I] in
theorem mono (h : Gate F M a p) (hab : a ≤ b) : Gate F M b p :=
  BNet.mono h (Nat.pow_le_pow_right (by omega) (by omega))

include hM in
private theorem slack (k : ℕ) {t u : ℕ} (ht : t ≤ M ^ 2) (hu : u ≤ M ^ 2) :
    t + u * (2 * t + bound M k) + bound M 0 ≤ bound M (k + 1) := by
  let v := bound M k
  have ht' : t ≤ v := ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : bound M 0 ≤ v := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ v + M ^ 2 * (2 * v + v) + v := by gcongr
    _ = (2 + 3 * M ^ 2) * v := by ring
    _ ≤ M ^ 6 * v := by
      apply Nat.mul_le_mul_right
      have h4 : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM 4
      have h2 : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
      nlinarith only [h4, h2]
    _ = _ := by unfold v bound; rw [← pow_add]; congr 1; omega

include hM hI in
theorem atom (p : Bool → Bool → Prop) (i j : I) :
    Gate F M 0 (fun x => p (x i) (x j)) := by
  have hp : Depends (fun (x : I → Bool) (_ : Unit) => decide (p (x i) (x j))) 2 :=
    fun _ => ⟨{i, j}, card_le_two, fun x y h => by dsimp only; rw [h i (by simp), h j (by simp)]⟩
  apply (hp.bnet F).mono
  rw [Fintype.card_unit, mul_one]
  have he : M ^ 2 + localCost 2 ≤ M ^ 23 * M ^ 2 := by
    have h₁ : 100 ≤ M ^ 23 := (by decide : 100 ≤ 2 ^ 23).trans (Nat.pow_le_pow_left hM _)
    have h₂ : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
    change M ^ 2 + 68 ≤ _
    nlinarith only [h₁, h₂]
  exact (Nat.add_le_add_right hI _).trans (he.trans_eq (pow_add M 23 2).symm)

include hM hI in
theorem collect (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) :
    BNet F (fun x j => decide (P j x)) (bound M (a + 1)) := by
  have ht := (BNet.collect _ h).rename (.refl I) (Equiv.prodUnique _ Unit)
  exact ht.mono ((Nat.le_add_right ..).trans (slack hM a hI hJ))

include hM hI in
theorem count (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) (f : ℕ → Prop) :
    Gate F M (a + 1) (fun x => f (univ.filter (fun j => P j x)).card) := by
  have ht := (BNet.collect _ h).rename (.refl I) (Equiv.prodUnique _ Unit)
  have k := (ht.comp (countTest f hM hJ)).mono (slack hM a hI hJ)
  change BNet F (fun x (_ : Unit) => decide (f (univ.filter (fun j => decide (P j x) = true)).card)) _ at k
  simpa only [Gate, decide_eq_true_eq] using k

include hM hI in
theorem every (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ∀ j, P j x) := by
  apply (count hM hI hJ P h (· = Fintype.card J)).congr
  intro x
  rw [← card_univ, card_filter_eq_iff]
  simp

include hM hI in
theorem any (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ∃ j, P j x) := by
  apply (count hM hI hJ P h (0 < ·)).congr
  intro x
  simp [card_pos, filter_nonempty_iff]

include hM hI in
theorem absent (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ¬∃ j, P j x) := by
  apply (count hM hI hJ P h (· = 0)).congr
  intro x
  simp [card_eq_zero, filter_eq_empty_iff]

include hM hI in
theorem both (h : Gate F M a p) (k : Gate F M a q) :
    Gate F M (a + 1) (fun x => p x ∧ q x) := by
  let P (b : Bool) := if b then q else p
  have t : ∀ b, Gate F M a (P b) := by rintro (_|_); exact h; exact k
  exact (every hM hI (by simpa using hM.trans (Nat.le_pow (by decide : 0 < 2))) P t).congr
    (fun _ => by simp [P])

end Gate
end Unification.OmegaNetworks.BatchDescent.Trail.Compact
end

/-!
# Compacting marked names

The first marked occurrence of each name is its representative.
Its channel number is the count of earlier representatives.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail.Compact

open Finset Classical
abbrev Input (K : Type) (e : ℕ) := K × Option (Fin e)
abbrev Output (K : Type) (d e : ℕ) := (Fin d × Fin e) ⊕ (K × Fin d)

variable {K : Type} [Fintype K] {d e : ℕ}

def name (x : Input K e → Bool) (k : K) (j : Fin e) := x (k, some j)

def names (x : Input K e → Bool) :=
  (univ.filter (fun k => x (k, none) = true)).image (name x)

private def pos (k : K) := (Fintype.equivFin K k).val

private def lead (x : Input K e → Bool) (k : K) : Prop :=
  x (k, none) = true ∧ ¬∃ j, (pos j < pos k ∧ x (j, none) = true) ∧ name x j = name x k

private def before (x : Input K e → Bool) (k : K) :=
  univ.filter (fun j => pos j < pos k ∧ lead x j)

private def atRank (x : Input K e → Bool) (k : K) (i : Fin d) : Prop :=
  lead x k ∧ (before x k).card = i.val

def run (d : ℕ) (x : Input K e → Bool) : Output K d e → Bool
  | .inl (i, j) => decide (∃ k, atRank x k i ∧ name x k j = true)
  | .inr (k, i) => decide (∃ t, atRank x t i ∧ name x t = name x k)

variable (x : Input K e → Bool)

private theorem pos_injective : Function.Injective (pos (K := K)) :=
  Fin.val_injective.comp (Fintype.equivFin K).injective

private theorem lead_exists (k : K) (hk : x (k, none) = true) :
    ∃ j, lead x j ∧ name x j = name x k := by
  let s := univ.filter (fun j => x (j, none) = true ∧ name x j = name x k)
  obtain ⟨j, hj, hle⟩ := exists_min_image s pos ⟨k, by simp [s, hk]⟩
  obtain ⟨hu, he⟩ := (mem_filter.mp hj).2
  refine ⟨j, ⟨hu, ?_⟩, he⟩
  rintro ⟨t, ⟨ht, hv⟩, h⟩
  exact ht.not_ge (hle t (mem_filter.mpr ⟨mem_univ _, hv, h.trans he⟩))

private theorem lead_unique {k j : K} (hk : lead x k) (hj : lead x j)
    (he : name x k = name x j) : k = j := by
  apply pos_injective
  exact le_antisymm (le_of_not_gt (fun h => hk.2 ⟨j, ⟨h, hj.1⟩, he.symm⟩))
    (le_of_not_gt (fun h => hj.2 ⟨k, ⟨h, hk.1⟩, he⟩))

private theorem rank_lt {k : K} (s : Finset K)
    (hm : k ∈ s) (hu : before x k ⊆ s) : (before x k).card < s.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu, by
    intro he
    rw [← he] at hm
    exact (mem_filter.mp hm).2.1.false⟩)

private theorem rank_bound {k : K} (hk : lead x k) : (before x k).card < (names x).card := by
  let s := univ.filter (lead x)
  have h := rank_lt x (k := k) s (by simp [s, hk]) (fun _ hj => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hj).2.2⟩)
  apply h.trans_le
  apply card_le_card_of_injOn (name x)
  · exact fun j hj => mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩, rfl⟩
  · exact fun _ hj _ ht => lead_unique x (mem_filter.mp hj).2 (mem_filter.mp ht).2

private theorem rank_unique {k j : K} {i : Fin d} (hk : atRank x k i) (hj : atRank x j i) :
    k = j := by
  have lt {u v : K} (hu : lead x u) (hv : pos u < pos v) :
      (before x u).card < (before x v).card := by
    refine rank_lt x (k := u) _ (mem_filter.mpr ⟨mem_univ _, hv, hu⟩) ?_
    intro t ht
    obtain ⟨h, h'⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, h.trans hv, h'⟩
  rcases lt_trichotomy (pos k) (pos j) with h | h | h
  · exact ((lt hk.1 h).ne (hk.2.trans hj.2.symm)).elim
  · exact pos_injective h
  · exact ((lt hj.1 h).ne (hj.2.trans hk.2.symm)).elim

/-- Under the distinct-name bound the long names and the one-hot fields
use the same channel assignment at every active occurrence. -/
theorem correct (hd : 0 < d) (x : Input K e → Bool) (hx : (names x).card ≤ d) :
    ∃ f : (Fin e → Bool) → Fin d, ∀ k, x (k, none) = true →
      (∀ j, run d x (.inl (f (name x k), j)) = name x k j) ∧
      (∀ i, run d x (.inr (k, i)) = decide (i = f (name x k))) := by
  have pick (v : Fin e → Bool) : ∃ i : Fin d, ∀ k, lead x k → name x k = v → atRank x k i := by
    by_cases h : ∃ k, lead x k ∧ name x k = v
    · obtain ⟨k, hk, he⟩ := h
      refine ⟨⟨_, (rank_bound x hk).trans_le hx⟩, fun j hj hj' => ?_⟩
      rw [lead_unique x hj hk (hj'.trans he.symm)]
      exact ⟨hk, rfl⟩
    · exact ⟨⟨0, hd⟩, fun k hk he => (h ⟨k, hk, he⟩).elim⟩
  choose f hf using pick
  refine ⟨f, fun k hk => ?_⟩
  obtain ⟨t, ht, he⟩ := lead_exists x k hk
  have h := hf _ t ht he
  constructor
  · intro j
    apply Bool.eq_iff_iff.mpr
    simp only [run, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hj⟩
      rwa [rank_unique x hq h, he] at hj
    · exact fun hj => ⟨t, h, he.symm ▸ hj⟩
  · intro i
    simp only [run, decide_eq_decide]
    exact ⟨fun ⟨q, hq, hq'⟩ => Fin.ext (hq.2.symm.trans (hf _ q hq.1 hq').2), fun e => ⟨t, e ▸ h, he⟩⟩

/-- The network is defined even on inputs with more names than channels. -/
theorem net (F K : Type) [Field F] [Fintype K] (d e : ℕ) :
    Install.BNet F (run (K := K) (e := e) d) ((Fintype.card K + d + e + 2) ^ 100) := by
  let M := Fintype.card K + d + e + 2
  let I := Input K e
  have hm : 2 ≤ M := by omega
  have hi : Fintype.card I ≤ M ^ 2 := by
    simp only [I, Input, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hk : Fintype.card K ≤ M ^ 2 :=
    (by omega : Fintype.card K ≤ M).trans (Nat.le_pow (by decide))
  have he : Fintype.card (Fin e) ≤ M ^ 2 := by
    rw [Fintype.card_fin]
    exact (by omega : e ≤ M).trans (Nat.le_pow (by decide))
  have hatom := Gate.atom (F := F) hm hi
  have used (k : K) : Gate F M 0 (fun x : I → Bool => x (k, none) = true) :=
    hatom (fun t _ => t = true) (k, none) (k, none)
  have same (j k : K) : Gate F M 1 (fun x : I → Bool => name x j = name x k) := by
    apply (Gate.every hm hi he _ (fun t => hatom Eq (j, some t) (k, some t))).congr
    exact fun x => funext_iff.symm
  have leads (k : K) : Gate F M 4 (fun x : I → Bool => lead x k) := by
    have prev (j : K) := hatom (fun t _ => pos j < pos k ∧ t = true) (j, none) (j, none)
    have both (j : K) := Gate.both hm hi ((prev j).mono hm (by decide : 0 ≤ 1)) (same j k)
    exact Gate.both hm hi ((used k).mono hm (by decide : 0 ≤ 3)) (Gate.absent hm hi hk _ both)
  have rank (k : K) (i : Fin d) : Gate F M 7 (fun x : I → Bool => atRank x k i) := by
    have prev (j : K) := hatom (fun _ _ => pos j < pos k) (j, none) (j, none)
    have both (j : K) := Gate.both hm hi ((prev j).mono hm (by decide : 0 ≤ 4)) (leads j)
    have hcnt := Gate.count hm hi hk _ both (· = i.val)
    apply Gate.both hm hi ((leads k).mono hm (by decide : 4 ≤ 6))
    apply hcnt.congr
    intro x
    simp only [before]
    congr! 4
  have output (j : Output K d e) : Gate F M 9 (fun x : I → Bool => run d x j = true) := by
    rcases j with ⟨i, t⟩ | ⟨k, i⟩
    · have bit (k : K) := hatom (fun a _ => a = true) (k, some t) (k, some t)
      have both (k : K) := Gate.both hm hi (rank k i) ((bit k).mono hm (by decide : 0 ≤ 7))
      exact (Gate.any hm hi hk _ both).congr (fun _ => by simp only [run, decide_eq_true_eq]; rfl)
    · have both (t : K) := Gate.both hm hi (rank t i) ((same t k).mono hm (by decide : 1 ≤ 7))
      exact (Gate.any hm hi hk _ both).congr (fun _ => by simp only [run, decide_eq_true_eq])
  have ho : Fintype.card (Output K d e) ≤ M ^ 2 := by
    simp only [Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm d, ← Nat.add_mul, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have H := Gate.collect hm hi ho _ output
  have heq : (fun x j => @decide (run d x j = true) (propDecidable _)) =
      run (K := K) (e := e) d := by funext x j; simp
  rw [heq] at H
  exact H.mono (Nat.pow_le_pow_right (by omega) (by decide))

end Unification.OmegaNetworks.BatchDescent.Trail.Compact
end

/-!
# Following original exterior stacks

A span carries a local channel and the original stack key. The
long global name of the channel is shared by every block at its host.
This record contains no values of the exterior input bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail

open Assembly Coloring Packing Classical
variable {F : Type} {x y : Wire} {h u d e : ℕ}

abbrev Short (h d : ℕ) := Fin d ⊕ Fin h

def tag (c : Fin d) (s : Cell h) : Short h d → Bool :=
  Sum.elim (fun j => decide (j = c)) (Fintype.equivOfCardEq
    (show Fintype.card (Cell h) = Fintype.card (Fin h → Bool) by simp [Cell]) s)

theorem tag_injective {c c' : Fin d} {s s' : Cell h} (ht : tag c s = tag c' s') :
    c = c' ∧ s = s' := by
  have h₁ := congrFun ht (.inl c)
  have h₂ := congrArg (fun f => f ∘ Sum.inr) ht
  refine ⟨by simpa [tag] using h₁.symm, ?_⟩
  exact (Fintype.equivOfCardEq
    (show Fintype.card (Cell h) = Fintype.card (Fin h → Bool) by simp [Cell])).injective h₂

structure Record (S : Scheme F) (h d e : ℕ) where
  short : S.Span → Short h d → Bool
  long : B S.m → Fin d → Fin e → Bool

abbrev format (S : Scheme F) (h d e : ℕ) : Format where
  obj := Record S h d e
  pins := (S.Span × Short h d) ⊕ (B S.m × Fin d × Fin e)
  code :=
    { toFun := fun t => Sum.elim (fun v => t.short v.1 v.2) (fun v => t.long v.1 v.2.1 v.2.2)
      invFun := fun x => ⟨fun a b => x (.inl (a, b)), fun a b c => x (.inr (a, b, c))⟩
      left_inv := fun _ => rfl
      right_inv := by intro f; funext i; cases i <;> rfl }

variable [Field F] {S : Scheme F} {r : S.format.obj}
  {G : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))} (p : S.Presentation r G)
  (name : Stack.Outer x y ↪ (Fin e → Bool)) (data : Record S h d e)

def Marked (lane : B S.m → Stack.Outer x y → Fin d) : Prop :=
  ∀ (i : Stack.Outer x y) (s : Cell h), ∃ a : S.Span,
    S.width r a = u ∧ data.short a = tag (lane a.1.1 i) s ∧
    data.long a.1.1 (lane a.1.1 i) = name i ∧ ∀ t : Fin u,
      let v := (p.boundary (Stack.bit h u x y ((s, t), i))).val
      v.1 = a ∧ v.2.val = t.val

def Tracks : Prop := ∃ lane, Marked p name data lane

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-!
# Tracking the incoming exterior spans at a new host

A host receives a bounded bank of old names. Each occupied exterior
span points into that bank and selects one old span. Pointwise
preservation of offsets and widths implies preservation of entire
stacks, by injectivity of the two boundary maps.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring Packing Classical
variable {F : Type} {S U : Scheme F} {k : ℕ}

abbrev Stub (S : Scheme F) := B S.h × B S.k × B S.e

def locate (i : B S.m) (q : Stub S) : S.Span := ((i, q.1, q.2.1), q.2.2)
def stub (x : S.Span) : Stub S := (x.1.2.1, x.1.2.2, x.2)

structure Move (S U : Scheme F) (k : ℕ) where
  nav : B U.m → B k → B S.m
  read : U.Span → Option (B k × Stub S)

namespace Move
variable (M : Move S U k)

def previous (q : U.Span) := (M.read q).map (fun p => locate (M.nav q.1.1 p.1) p.2)

variable [Field F] {x y : Wire} {G G' : Diagram F x y} {r : S.format.obj} {R : U.format.obj}
  (p : S.Presentation r G) (q : U.Presentation R G')

structure Agrees : Prop where
  mapped : ∀ j,
    let a := (p.boundary j).val
    let b := (q.boundary j).val
    M.previous b.1 = some a.1 ∧ U.width R b.1 = S.width r a.1 ∧ b.2.val = a.2.val
  active : ∀ w, (M.read w).isSome → ∃ j, (q.boundary j).val.1 = w

variable {M p q}

theorem Agrees.same (h : M.Agrees p q) {a b : slots x ⊕ slots y}
    (hs : (p.boundary a).val.1 = (p.boundary b).val.1) :
    (q.boundary a).val.1 = (q.boundary b).val.1 := by
  let n := (p.boundary b).val.2.val
  have hn : n < U.width R (q.boundary a).val.1 := by
    rw [(h.mapped a).2.1, hs]
    exact (p.boundary b).val.2.isLt
  let t : U.exposed R := ⟨⟨_, ⟨n, hn⟩⟩, (q.boundary a).property⟩
  obtain ⟨c, hc⟩ := q.boundary.surjective t
  have hc' : (q.boundary c).val.1 = (q.boundary a).val.1 := congrArg (fun x => x.val.1) hc
  have he : (p.boundary c).val.1 = (p.boundary b).val.1 := by
    apply Eq.trans _ hs
    apply Option.some.inj
    rw [← (h.mapped c).1, ← (h.mapped a).1, hc']
  have hd : (p.boundary c).val.2.val = (p.boundary b).val.2.val := by
    rw [← (h.mapped c).2.2, hc]
  have : c = b := p.boundary.injective (Subtype.ext (Sigma.ext he
    ((Fin.heq_ext_iff (congrArg (S.width r) he)).mpr hd)))
  exact this ▸ hc'.symm

end Move
end Unification.OmegaNetworks.BatchDescent.Trail
end

/-!
# Candidate origin marks

An incoming channel consists of a local hop and a channel at the
corresponding previous host. Only channels used by an actual span
contribute to the bound on the number of distinct source names.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring Packing Classical

abbrev Candidate (k d : ℕ) := B k × Fin d
abbrev Bits (J K : Type) (h e : ℕ) := (J × (K ⊕ Fin h)) ⊕ (K × Fin e)
abbrev Local {F : Type} (S : Scheme F) (h d e : ℕ) := Bits (Stub S) (Fin d) h e

variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

def Record.row (a : Record S h d e) (v : B S.m) : Local S h d e → Bool :=
  Sum.elim (fun i => a.short (locate v i.1) i.2) (fun t => a.long v t.1 t.2)

/-- Translate a short lane number to a pair of hop and lane number. -/
def mark (p : B k) (x : Short h d → Bool) : Candidate k d ⊕ Fin h → Bool
  | .inl (j, i) => if j = p then x (.inl i) else false
  | .inr t => x (.inr t)

def flagged (c : Candidate k d) (s : Cell h) : Candidate k d ⊕ Fin h → Bool
  | .inl j => decide (j = c)
  | .inr t => tag c.2 s (.inr t)

theorem mark_tag (p : B k) (c : Fin d) (s : Cell h) :
    mark p (tag c s) = flagged (p, c) s := by
  funext q
  rcases q with ⟨j, i⟩ | t
  · by_cases he : j = p <;> simp [mark, tag, flagged, he]
  · rfl

def Move.marked (M : Move S U k) (a : Record S h d e) (q : U.Span) :=
  (M.read q).elim (fun _ => false) (fun t =>
    mark t.1 (a.short (locate (M.nav q.1.1 t.1) t.2)))

def Move.incoming (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    Bits (Stub U) (Candidate k d) h e → Bool :=
  Sum.elim (fun t => M.marked a (locate v t.1) t.2)
    (fun t => a.long (M.nav v t.1.1) t.1.2 t.2)

variable [Field F] {x y : Wire} {u : ℕ}
  {G H : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))}
  {r : S.format.obj} {R : U.format.obj} {p : S.Presentation r G} {q : U.Presentation R H}
  {name : Stack.Outer x y ↪ (Fin e → Bool)} {a : Record S h d e} {M : Move S U k}

/-- One original stack becomes one entire span with exactly one incoming
mark. The name may occur through different hops for other stacks. -/
theorem Tracks.incoming (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u)
    (i : Stack.Outer x y) (s : Cell h) :
    ∃ v c, U.width R v = u ∧ M.marked a v = flagged c s ∧
      a.long (M.nav v.1.1 c.1) c.2 = name i ∧ ∀ t : Fin u,
        let b := (q.boundary (Stack.bit h u x y ((s, t), i))).val
        b.1 = v ∧ b.2.val = t.val := by
  obtain ⟨lane, ht⟩ := hT
  obtain ⟨o, hw, ho, he, hb⟩ := ht i s
  let bit (t : Fin u) := Stack.bit h u x y ((s, t), i)
  let j : Fin u := ⟨0, hu⟩
  let v := (q.boundary (bit j)).val.1
  have h₀ := hM.mapped (bit j)
  have hv : M.previous v = some o := h₀.1.trans (congrArg some (hb j).1)
  obtain ⟨⟨w, t⟩, hr, hs⟩ := Option.map_eq_some_iff.mp hv
  have hloc : locate (M.nav v.1.1 w) t = o := hs
  have hname : M.nav v.1.1 w = o.1.1 := congrArg (fun z => z.1.1) hloc
  refine ⟨v, (w, lane o.1.1 i), h₀.2.1.trans ?_, ?_, ?_, fun t => ?_⟩
  · rw [(hb j).1, hw]
  · simp only [Move.marked, hr, Option.elim_some, hloc, ho, mark_tag]
  · exact hname ▸ he
  · exact ⟨hM.same ((hb t).1.trans (hb j).1.symm), ((hM.mapped _).2.2).trans (hb t).2⟩

end Unification.OmegaNetworks.BatchDescent.Trail
end

section
/-! # A short return hop and predecessor-span address -/

namespace Unification.OmegaNetworks.BatchDescent.Trail
open Coloring Assembly

variable {F : Type}

abbrev pointer (S : Scheme F) (k : ℕ) :=
  Format.pair .bit (.pair (.addr k) (.pair (.addr S.h) (.pair (.addr S.k) (.addr S.e))))

def point {k : ℕ} (S : Scheme F) : Option (B k × Stub S) → (pointer S k).obj
  | none => (false, 0, 0, 0, 0)
  | some p => (true, p)

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # Padding short predecessor pointers to batch-read addresses -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail

open Assembly Coloring Classical
variable {F : Type} (S U : Scheme F) (k : ℕ)

def addressWidth := 1 + max (k + S.h + S.k + S.e) (U.h + U.k + U.e)

private def pointerSlot : (pointer S k).pins ↪ slots (word (addressWidth S U k)) :=
  choice (Function.Embedding.nonempty_of_card_le (by
    change (pointer S k).width ≤ Fintype.card (slots (word (addressWidth S U k)))
    rw [card_slots, wd_word]
    simp only [pointer, Format.width_pair, Format.width_addr, addressWidth]
    change 1 + (k + (S.h + (S.k + S.e))) ≤ _
    omega))

def projection : slots (word (addressWidth S U k)) → (pointer S k).pins ⊕ Bool :=
  Function.extend (pointerSlot S U k) Sum.inl (fun _ => .inr false)

def addresses : Option (B k × Stub S) ↪ B (addressWidth S U k) where
  toFun p := Control.decode _ (Sum.elim ((pointer S k).code (point S p)) id ∘ projection S U k)
  inj' := by
    intro x y he
    have h := (Control.decode _).injective he
    have hx : point S x = point S y := by
      apply (pointer S k).code.injective
      funext j
      have hh := congrFun h (pointerSlot S U k j)
      simpa only [Function.comp_apply, projection, (pointerSlot S U k).injective.extend_apply,
        Sum.elim_inl] using hh
    cases x <;> cases y <;> simp [point] at hx ⊢
    exact hx

abbrev Controls := Stub U × slots (word (addressWidth S U k))

variable {S U k}

def Move.control (M : Move S U k) (v : B U.m) (q : Controls S U k) : Bool :=
  (Control.decode _).symm (addresses S U k (M.read (locate v q.1))) q.2

theorem Move.control_eq (M : Move S U k) (v : B U.m) (q : Controls S U k) :
    M.control v q = Sum.elim ((pointer S k).code (point S (M.read (locate v q.1)))) id
      (projection S U k q.2) :=
  congrFun ((Control.decode _).symm_apply_apply _) q.2

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # Long and short fields of an exterior-tracking step -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

abbrev rowFormat (S : Scheme F) (h d e : ℕ) : Format :=
  ⟨Local S h d e → Bool, Local S h d e, .refl _⟩

abbrev localCommands (S U : Scheme F) (k : ℕ) : Format :=
  .vec U.h (.vec U.k (.vec U.e (pointer S k)))

abbrev controls (S U : Scheme F) (k : ℕ) := (localCommands S U k).vec U.m

abbrev receipts (S U : Scheme F) (k h d e : ℕ) :=
  Format.vec U.m (.vec k (rowFormat S h d e))

def Move.commands (M : Move S U k) : (controls S U k).obj :=
  fun a b c d => point S (M.read ((a, b, c), d))

def Move.received (M : Move S U k) (data : Record S h d e) : (receipts S U k h d e).obj :=
  fun a b => data.row (M.nav a b)

theorem width_row (S : Scheme F) (h d e : ℕ) :
    (rowFormat S h d e).width = 2 ^ (S.h + S.k + S.e) * (d + h) + d * e := by
  simp [rowFormat, Format.width, Local, Bits, Stub, pow_add, mul_assoc]

theorem width_format (S : Scheme F) (h d e : ℕ) :
    (format S h d e).width = 2 ^ S.m * (rowFormat S h d e).width := by
  simp only [format, rowFormat, Format.width, Local, Bits, Stub, Short, Scheme.Span, Scheme.Vtx,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem width_controls (S U : Scheme F) (k : ℕ) :
    (controls S U k).width = 2 ^ U.m * 2 ^ (U.h + U.k + U.e) * (1 + k + S.h + S.k + S.e) := by
  simp only [controls, localCommands, pointer, Format.width_vec, Format.width_pair,
    Format.width_addr, pow_add]
  rw [Format.width_bit]
  ring

end Unification.OmegaNetworks.BatchDescent.Trail
end

section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Coloring Assembly

def hop (k : ℕ) : Option (B k) → B (k + 1)
  | some i => ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩
  | none => ⟨2 ^ k, by have := Nat.two_pow_pos k; rw [pow_succ]; omega⟩

def subroundNav {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : B (S.d + 1)) : B S.m :=
  if hj : j.val < 2 ^ S.d then (r (parent i)).1 ⟨j.val, hj⟩ else parent i

theorem nav_hop {F : Type} {S U : Scheme F} (parent : B U.m → B S.m) (r : S.format.obj)
    (i : B U.m) (j : Option (B S.d)) :
    subroundNav (U := U) parent r i (hop S.d j) = j.elim (parent i) (r (parent i)).1 := by
  cases j <;> simp [subroundNav, hop]

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-!
# Looking up a batch of incoming markers

Each bit of a translated marker is either constant or an old marker
bit. Read the resulting columns at the predecessor pointers, then
append the long names, which require no indirect reads.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail

open Assembly Coloring Classical Install
variable {F : Type} (S U : Scheme F) (k h d e : ℕ)

abbrev ReadInput := (B k × Local S h d e) ⊕ Controls S U k
private abbrev Flag := Candidate k d ⊕ Fin h
private abbrev Column (w : ℕ) := B w ⊕ B w × slots (word w)

private theorem stub_card : Fintype.card (Stub S) = 2 ^ (S.h + S.k + S.e) := by
  simp [Stub, B, pow_add, mul_assoc]

private theorem target_le : Fintype.card (Stub U) ≤ 2 ^ addressWidth S U k := by
  rw [stub_card]
  exact Nat.pow_le_pow_right (by decide) (by unfold addressWidth; omega)

private def target : Stub U ↪ B (addressWidth S U k) :=
  choice (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact target_le S U k))

private def tap (q : Flag k h d) : Option (B k × Stub S) → ReadInput S U k h d e ⊕ Bool
  | none => .inr false
  | some (j, i) => match q with
    | .inl (p, b) => if p = j then .inl (.inl (j, .inl (i, .inl b))) else .inr false
    | .inr b => .inl (.inl (j, .inl (i, .inr b)))

private def collect : Flag k h d × Column (addressWidth S U k) → ReadInput S U k h d e ⊕ Bool
  | (j, .inl i) => tap S U k h d e j (Function.invFun (addresses S U k) i)
  | (_, .inr (i, b)) => .inl (.inr (Function.invFun (target S U k) i, b))

private def select (q : Stub U × Flag k h d) := (q.2, target S U k q.1)

private def longTap (q : Candidate k d × Fin e) : ReadInput S U k h d e :=
  .inl (q.1.1, .inr (q.1.2, q.2))

private def incoming (x : ReadInput S U k h d e → Bool) : Bits (Stub U) (Candidate k d) h e → Bool :=
  Sum.elim (fun q => Control.read (addressWidth S U k)
    (fun j => Sum.elim x id (collect S U k h d e (q.2, j))) (target S U k q.1))
    (x ∘ longTap S U k h d e)

private theorem incoming_eq (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    incoming S U k h d e (Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v)) =
      M.incoming a v := by
  funext t
  rcases t with ⟨i, j⟩|⟨⟨p, i⟩, z⟩
  · have hi := Function.leftInverse_invFun (target S U k).injective i
    have ha (p) := Function.leftInverse_invFun (addresses S U k).injective p
    simp only [incoming, Sum.elim_inl, Control.read, collect, hi, Sum.elim_inr, Move.control,
      Equiv.apply_symm_apply, ha, Move.incoming, Move.marked]
    cases hp : M.read (locate v i) with
    | none => rfl
    | some q =>
      rcases j with ⟨p, b⟩|b
      · by_cases h : p = q.1 <;> simp [tap, mark, h, Record.row, locate]
      · rfl
  · rfl

private theorem total {x f o l w n m : ℕ} (hw : w + 1 ≤ m) (hm : 100 ≤ m)
    (hc : 2 ^ w ≤ n) (hx : x ≤ 4 * n * m ^ 2) (hf : f ≤ m ^ 2) (ho : o ≤ n) (hl : l ≤ n * m ^ 2) :
    5 * x + (x + 34 * (f * (2 ^ w + 2 ^ w * w)) + f * (10000 * 2 ^ w * (w + 1) ^ 3) +
      (f * 2 ^ w + 2 * (o * f) + o * f)) + (x + 2 * l + l) ≤ n * m ^ 8 := by
  have hw' : w ≤ m := by omega
  have hpow (j : ℕ) (hj : j ≤ 5) : m ^ j ≤ m ^ 5 := Nat.pow_le_pow_right (by omega) hj
  calc
    _ ≤ 5 * (4 * n * m ^ 2) + (4 * n * m ^ 2 + 34 * (m ^ 2 * (n + n * m)) + m ^ 2 * (10000 * n * m ^ 3) +
       (m ^ 2 * n + 2 * (n * m ^ 2) + n * m ^ 2)) + (4 * n * m ^ 2 + 2 * (n * m ^ 2) + n * m ^ 2) := by gcongr
    _ = n * (69 * m ^ 2 + 34 * m ^ 3 + 10000 * m ^ 5) := by ring
    _ ≤ n * (10103 * m ^ 5) := Nat.mul_le_mul_left _ (by have := hpow 2 (by decide); have := hpow 3 (by decide); omega)
    _ ≤ _ := by
      have h : 10103 ≤ m ^ 3 := (by decide : 10103 ≤ 100 ^ 3) |>.trans (Nat.pow_le_pow_left hm _)
      rw [show m ^ 8 = m ^ 3 * m ^ 5 by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

variable (F : Type) [Field F]

theorem incoming_net (S U : Scheme F) (k h d e : ℕ) :
    let w := addressWidth S U k
    ∃ f : (ReadInput S U k h d e → Bool) → Bits (Stub U) (Candidate k d) h e → Bool,
      BNet F f ((2 ^ w + e) * (100 + w + 2 ^ k + h + d) ^ 8) ∧
      ∀ (M : Move S U k) (a : Record S h d e) (v : B U.m),
        f (Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v)) = M.incoming a v := by
  intro w
  refine ⟨incoming S U k h d e, ?_, incoming_eq S U k h d e⟩
  have prep := (tap_depends (collect S U k h d e)).bnet F
  have read := (Control.read_net F w).copies (Flag k h d)
  have out := (BNet.id F (Stub U × Flag k h d)).pull (select S U k h d)
  have long := (BNet.id F (Candidate k d × Fin e)).pull (longTap S U k h d e)
  apply (((prep.comp read).comp out).pair long).mono
  let n := 2 ^ w + e
  let m := 100 + w + 2 ^ k + h + d
  have hkpos : 0 < 2 ^ k := by positivity
  have hwpos : 0 < 2 ^ w := by positivity
  have hc : 2 ^ w ≤ n := by omega
  have hm : 100 ≤ m := by omega
  have hk : 2 ^ k * d + h ≤ m ^ 2 := by
    calc
      _ ≤ (2 ^ k + h) * (d + 1) := by rw [mul_add, add_mul, mul_one]; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have ho := (target_le S U k).trans hc
  have hs : 2 ^ k * Fintype.card (Stub S) ≤ n := by
    rw [stub_card, ← pow_add]
    apply le_trans _ hc
    exact Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hl : Fintype.card (Candidate k d × Fin e) ≤ n * m ^ 2 := by
    simp only [Candidate, B, Fintype.card_prod, Fintype.card_fin]
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hf : Fintype.card (Flag k h d) ≤ m ^ 2 := by simpa [Flag, Candidate, B] using hk
  have hx : Fintype.card (ReadInput S U k h d e) ≤ 4 * n * m ^ 2 := by
    have hz := Nat.le_pow (a := m) (by decide : 0 < 2)
    have hb : d + h ≤ m ^ 2 := by omega
    have hw : w ≤ m ^ 2 := by omega
    calc
      _ = (2 ^ k * Fintype.card (Stub S)) * (d + h) + Fintype.card (Candidate k d × Fin e) +
          Fintype.card (Stub U) * w := by
        simp only [ReadInput, Local, Bits, Controls, Candidate, Fintype.card_sum, Fintype.card_prod,
          B, Fintype.card_fin, card_slots, wd_word, w]
        ring
      _ ≤ n * m ^ 2 + n * m ^ 2 + n * m ^ 2 := by gcongr
      _ ≤ _ := by ring_nf; omega
  have H := total (by omega : w + 1 ≤ m) hm hc hx hf ho hl
  simpa only [Column, B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    card_slots, wd_word, show localCost 1 = 34 by decide, n, m, w] using H

end Unification.OmegaNetworks.BatchDescent.Trail
end

section
/-! # Cost of updating long names and short marks separately -/

namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} (S U : Scheme F) (k h d d' e : ℕ)

def cost :=
  let w := addressWidth S U k
  let m := 100 + w + 2 ^ k * (d + 1) + h + d + d'
  2 ^ U.m * (2 ^ w * m ^ 10 + (m + e) ^ 104)

private theorem overhead (m e n : ℕ) (hm : 100 ≤ m) :
    160 * (n * m ^ 8 + (m + e) ^ 102) ≤ n * m ^ 10 + (m + e) ^ 104 := by
  have h (x j : ℕ) (hx : 100 ≤ x) : 160 * x ^ j ≤ x ^ (j + 2) := by
    rw [pow_add, mul_comm (x ^ j)]
    exact Nat.mul_le_mul_right _ ((by decide : 160 ≤ 100 ^ 2) |>.trans (Nat.pow_le_pow_left hx 2))
  rw [mul_add, mul_left_comm 160 n]
  exact Nat.add_le_add (Nat.mul_le_mul_left n (h m 8 hm)) (h (m + e) 102 (by omega))

private theorem mixed (m e n : ℕ) (hm : 100 ≤ m) :
    (n + e) * m ^ 8 ≤ n * m ^ 8 + (m + e) ^ 102 := by
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ (m + e) * (m + e) ^ 8 := by gcongr <;> omega
    _ = (m + e) ^ 9 := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem execute_bound :
    let w := addressWidth S U k
    let readCost := (2 ^ w + e) * (100 + w + 2 ^ k + h + d) ^ 8
    let x := 100 + Fintype.card (Candidate k d) + d' + h
    let updateCost := Fintype.card (Stub U) * x ^ 8 + (x + e) ^ 102
    ((receipts S U k h d e).pair (controls S U k)).width +
      34 * (2 ^ U.m * Fintype.card (ReadInput S U k h d e)) +
      2 ^ U.m * (readCost + updateCost) + 3 * (format U h d' e).width ≤ cost S U k h d d' e := by
  intro w readCost x updateCost
  let m := 100 + w + 2 ^ k * (d + 1) + h + d + d'
  let T := 2 ^ w * m ^ 8 + (m + e) ^ 102
  have hm : 100 + w + 2 ^ k + 2 ^ k * d + h + d + d' = m := by unfold m; ring
  have hp : 1 ≤ 2 ^ k := by exact Nat.one_le_pow _ _ (by decide)
  have hm' : 100 ≤ m := by omega
  have ho : 2 ^ (U.h + U.k + U.e) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hi : 2 ^ k * 2 ^ (S.h + S.k + S.e) ≤ 2 ^ w := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold w addressWidth; omega)
  have hmix : (2 ^ w + e) * m ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.le_pow (by decide : 0 < 8))).trans (mixed m e (2 ^ w) hm')
  have hr : readCost ≤ T := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)).trans (mixed m e (2 ^ w) hm')
  have hc : updateCost ≤ T := by
    have h₁ : Fintype.card (Stub U) ≤ 2 ^ w := by simpa [Stub, B, pow_add, mul_assoc] using ho
    have h₂ : x ≤ m := by
      simp only [x, Candidate, B, Fintype.card_prod, Fintype.card_fin]
      omega
    unfold updateCost T
    gcongr
  have ha : 2 ^ k * (rowFormat S h d e).width ≤ T := by
    rw [width_row]
    calc
      _ = (2 ^ k * 2 ^ (S.h + S.k + S.e)) * (d + h) + e * (2 ^ k * d) := by ring
      _ ≤ 2 ^ w * m + e * m := Nat.add_le_add (Nat.mul_le_mul hi (by omega)) (Nat.mul_le_mul_left _ (by omega))
      _ ≤ T := by rw [← add_mul]; exact hmix
  have hb : 2 ^ (U.h + U.k + U.e) * w ≤ T :=
    (Nat.mul_le_mul (ho.trans (Nat.le_add_right _ _)) (by omega)).trans hmix
  have hin : Fintype.card (ReadInput S U k h d e) ≤ 2 * T := by
    rw [Fintype.card_sum, Fintype.card_prod (B k), Fintype.card_fin,
      Fintype.card_prod (Stub U), card_slots, wd_word,
      show Fintype.card (Stub U) = 2 ^ (U.h + U.k + U.e) by simp [Stub, B, pow_add, mul_assoc], two_mul]
    exact Nat.add_le_add ha hb
  have hfeed : ((receipts S U k h d e).pair (controls S U k)).width ≤ 2 ^ U.m * (2 * T) := by
    rw [Format.width_pair, width_controls, Format.width_vec, Format.width_vec, mul_assoc, ← mul_add, two_mul]
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add ha ((Nat.mul_le_mul_left _ (by unfold w addressWidth; omega)).trans hb)
  have hout : (format U h d' e).width ≤ 2 ^ U.m * T := by
    rw [width_format, width_row, mul_comm d']
    apply Nat.mul_le_mul_left
    refine le_trans ?_ hmix
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ho (by omega)) (Nat.mul_le_mul_left _ (by omega))
  calc
    _ ≤ 2 ^ U.m * (2 * T) + 34 * (2 ^ U.m * (2 * T)) + 2 ^ U.m * (T + T) + 3 * (2 ^ U.m * T) := by gcongr
    _ ≤ 2 ^ U.m * (160 * T) := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (overhead m e _ hm')

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # Relabeling incoming spans by a compact table of distinct names -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Assembly Coloring Packing Classical Finset

variable {F J K : Type} [Fintype J] [Fintype K] {S U : Scheme F} {k h d e : ℕ}

def pool (x : Bits J K h e → Bool) : Compact.Input K e → Bool
  | (c, none) => decide (∃ j, x (.inl (j, .inl c)) = true)
  | (c, some i) => x (.inr (c, i))

def rename (x : Bits J K h e → Bool) (y : Compact.Output K d e → Bool) :
    Bits J (Fin d) h e → Bool
  | .inl (j, .inl i) => decide (∃ c, x (.inl (j, .inl c)) = true ∧ y (.inr (c, i)) = true)
  | .inl (j, .inr t) => x (.inl (j, .inr t))
  | .inr (i, s) => y (.inl (i, s))

def update (d : ℕ) (x : Bits J K h e → Bool) := rename x (Compact.run d (pool x))

def fromRows (x : B S.m → Local S h d e → Bool) : Record S h d e where
  short j t := x j.1.1 (.inl (stub j, t))
  long j c p := x j (.inr (c, p))

def Move.update (M : Move S U k) (d' : ℕ) (a : Record S h d e) : Record U h d' e :=
  fromRows (fun v => Trail.update d' (M.incoming a v))

variable [Field F] {x y : Wire} {u : ℕ}
  {G H : Diagram F (copies x (2 ^ h * u)) (copies y (2 ^ h * u))}
  {r : S.format.obj} {R : U.format.obj} {p : S.Presentation r G} {q : U.Presentation R H}
  {name : Stack.Outer x y ↪ (Fin e → Bool)} {a : Record S h d e} {M : Move S U k}

def origins (q : U.Presentation R H) (v : B U.m) :=
  univ.filter (fun j : Stack.Outer x y => ∃ s t, (q.boundary (Stack.bit h u x y ((s, t), j))).val.1.1.1 = v)

private theorem names_subset (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u) (v : B U.m) :
    Compact.names (pool (M.incoming a v)) ⊆ (origins q v).image name := by
  rintro _ hname
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hname
  obtain ⟨j, hj⟩ := of_decide_eq_true (mem_filter.mp hc).2
  change M.marked a (locate v j) (.inl c) = true at hj
  have has : (M.read (locate v j)).isSome := by
    cases hp : M.read (locate v j) with
    | none => simp [Move.marked, hp] at hj
    | some v => rfl
  obtain ⟨t, ht⟩ := hM.active _ has
  obtain ⟨⟨⟨s, t⟩, i⟩, rfl⟩ := (Stack.bit h u x y).surjective t
  obtain ⟨v', c', _, hm, he, hb⟩ := hT.incoming hM hu i s
  have hv := (hb t).1.symm.trans ht
  rw [hv] at hm he
  rw [hm] at hj
  have : c = c' := of_decide_eq_true hj
  subst c'
  refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, s, t, ?_⟩, he.symm⟩
  exact congrArg (fun v => v.1.1) ht

/-- The name width is paid once per channel, independently of how
many exterior spans and blocks use it. -/
theorem Tracks.update (hT : Tracks p name a) (hM : M.Agrees p q) (hu : 0 < u)
    {d' : ℕ} (hd : 0 < d') (cap : ∀ v, (origins q v).card ≤ d') :
    Tracks q name (M.update d' a) := by
  let b v := M.incoming a v
  have hc (v) : (Compact.names (pool (b v))).card ≤ d' :=
    (card_le_card (names_subset hT hM hu v)).trans (card_image_le.trans (cap v))
  choose f hf using fun v => Compact.correct hd (pool (b v)) (hc v)
  refine ⟨fun z i => f z (name i), fun i s => ?_⟩
  obtain ⟨v, c, hw, hv, he, hb⟩ := hT.incoming hM hu i s
  let z := v.1.1
  have ht (t) : b z (.inl (stub v, t)) = flagged c s t := congrFun hv t
  have hp : pool (b z) (c, none) = true :=
    decide_eq_true ⟨stub v, by rw [ht]; simp [flagged]⟩
  have hn : Compact.name (pool (b z)) c = name i := he
  obtain ⟨hl, hs⟩ := hf z c hp
  rw [hn] at hl hs
  refine ⟨v, hw, ?_, funext hl, hb⟩
  funext t
  change Trail.update d' (b z) (.inl (stub v, t)) = tag (f z (name i)) s t
  cases t with
  | inl t =>
    simp only [Trail.update, rename, ht, flagged, decide_eq_true_eq, exists_eq_left, hs, tag, Sum.elim_inl]
  | inr t => exact ht (.inr t)

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # Routing channel flags without repeating the long names per block -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail
open Classical Install

variable {F I J K : Type} [Field F] [Fintype I] [Fintype J] [Fintype K]

private theorem any_gate (p : (I → Bool) → J × K → Bool) (hp : Depends p 2) :
    BNet F (fun x j => decide (∃ k, p x (j, k) = true))
      (Fintype.card I + Fintype.card J * (70 * Fintype.card K + 1)) := by
  have h := (hp.bnet F).comp ((BNet.any F K).copies J)
  apply (h.rename (.refl _) (Equiv.prodUnique J Unit)).mono
  rw [Fintype.card_prod, show localCost 2 = 68 by decide]
  exact le_of_eq (by ring)

private theorem join_gate {p : (I → Bool) → K → Bool} {m : ℕ} (hp : BNet F p m)
    (e : J → I ⊕ K) :
    BNet F (fun x => Sum.elim x (p x) ∘ e)
      (7 * Fintype.card I + Fintype.card K + 3 * Fintype.card J + m) := by
  have h := ((BNet.id F I).pair hp).comp ((BNet.id F J).pull e)
  apply h.mono
  rw [Fintype.card_sum]
  omega

variable {h e d : ℕ}

def poolCost (J K : Type) [Fintype J] [Fintype K] (h e : ℕ) :=
  8 * Fintype.card (Bits J K h e)+ 3 * Fintype.card (Compact.Input K e) +
    Fintype.card K * (70 * Fintype.card J + 2)

theorem pool_net : BNet F (pool (J := J) (K := K) (h := h) (e := e)) (poolCost J K h e) := by
  let p (x : Bits J K h e → Bool) (k : K × J) := x (.inl (k.2, .inl k.1))
  have hd : Depends p 2 := by
    intro k
    exact ⟨{.inl (k.2, .inl k.1)}, by simp, fun _ _ H => H _ (by simp)⟩
  let f : Compact.Input K e → Bits J K h e ⊕ K
    | (k, none) => .inr k
    | (k, some j) => .inl (.inr (k, j))
  have hb := join_gate (any_gate (F := F) p hd) f
  convert hb using 1
  · funext x j
    rcases j with ⟨k, _|t⟩ <;> rfl
  · unfold poolCost
    ring

abbrev Join (J K : Type) (h d e : ℕ) := Bits J K h e ⊕ Compact.Output K d e

def renameCost (J K : Type) [Fintype J] [Fintype K] (h d e : ℕ) :=
  8 * Fintype.card (Join J K h d e) + 3 * Fintype.card (Bits J (Fin d) h e) +
    Fintype.card (J × Fin d) * (70 * Fintype.card K + 2)

theorem rename_net :
    BNet F (fun x : Join J K h d e → Bool => rename (x ∘ Sum.inl) (x ∘ Sum.inr))
      (renameCost J K h d e) := by
  let p (x : Join J K h d e → Bool) (k : (J × Fin d) × K) :=
    x (.inl (.inl (k.1.1, .inl k.2))) && x (.inr (.inr (k.2, k.1.2)))
  have hd : Depends p 2 := by
    intro k
    let a : Join J K h d e := .inl (.inl (k.1.1, .inl k.2))
    let b : Join J K h d e := .inr (.inr (k.2, k.1.2))
    exact ⟨{a, b}, Finset.card_le_two, fun _ _ H => congrArg₂ Bool.and (H a (by simp)) (H b (by simp))⟩
  let f : Bits J (Fin d) h e → Join J K h d e ⊕ (J × Fin d)
    | .inl (j, .inl t) => .inr (j, t)
    | .inl (j, .inr t) => .inl (.inl (.inl (j, .inr t)))
    | .inr p => .inl (.inr (.inl p))
  have hb := join_gate (any_gate (F := F) p hd) f
  convert hb using 1
  · funext x t
    rcases t with ⟨j, i|i⟩|⟨k, u⟩
    · simp only [rename, Function.comp_apply, f, Sum.elim_inr, p, Bool.and_eq_true]
    · rfl
    · rfl
  · unfold renameCost
    ring

end Unification.OmegaNetworks.BatchDescent.Trail
end

section
/-! # Cost of updating long channel names and short span tags -/

namespace Unification.OmegaNetworks.BatchDescent.Trail

open Install

private theorem update_bound (J K : Type) [Fintype J] [Fintype K] (h d e : ℕ) :
    5 * Fintype.card (Bits J K h e) + Fintype.card (Bits J K h e) +
      (poolCost J K h e + (Fintype.card K + d + e + 2) ^ 100) + renameCost J K h d e ≤
      Fintype.card J * (100 + Fintype.card K + d + h) ^ 8 +
        (100 + Fintype.card K + d + h + e) ^ 102 := by
  let k := Fintype.card K
  let T := 100 + k + d + h
  let U := T + e
  let per := 22 * (k + h) + 70 * k + 3 * (d + h) + d * (70 * k + 2)
  let common := 22 * k * e + 3 * k * (e + 1) + 2 * k + 8 * (d * e + k * d) + 3 * d * e
  have hp : per ≤ 200 * T ^ 2 := by unfold per T; ring_nf; omega
  have he : common ≤ 200 * U ^ 2 := by unfold common U T; ring_nf; omega
  have aux (m : ℕ) (hm : 100 ≤ m) : 200 * m ^ 2 ≤ m ^ 4 := by
    rw [show m ^ 4 = m ^ 2 * m ^ 2 from pow_add m 2 2]
    exact Nat.mul_le_mul_right _ ((by decide : 200 ≤ 100 ^ 2).trans (Nat.pow_le_pow_left hm _))
  have hp' : per ≤ T ^ 8 :=
    (hp.trans (aux T (by omega))).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have he' : common ≤ U ^ 100 :=
    (he.trans (aux U (by omega))).trans (Nat.pow_le_pow_right (by omega) (by decide))
  calc
    _ = Fintype.card J * per + (common + (k + d + e + 2) ^ 100) := by
      simp only [poolCost, renameCost, Join, Bits, Compact.Input, Compact.Output,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      unfold per common k
      generalize (Fintype.card K + d + e + 2) ^ 100 = c
      ring
    _ ≤ Fintype.card J * T ^ 8 + (U ^ 100 + U ^ 100) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hp')
        (Nat.add_le_add he' (Nat.pow_le_pow_left (by omega) _))
    _ ≤ _ := by
      apply Nat.add_le_add_left
      change U ^ 100 + U ^ 100 ≤ U ^ 102
      rw [← mul_two, show U ^ 102 = U ^ 100 * U ^ 2 from pow_add U 100 2]
      exact Nat.mul_le_mul_left _ ((by omega : 2 ≤ U).trans (Nat.le_pow (by decide)))

theorem update_net (F J K : Type) [Field F] [Fintype J] [Fintype K] (h d e : ℕ) :
    BNet F (Trail.update (J := J) (K := K) (h := h) (e := e) d)
      (Fintype.card J * (100 + Fintype.card K + d + h) ^ 8 +
        (100 + Fintype.card K + d + h + e) ^ 102) := by
  have hc := (pool_net (J := J) (h := h)).comp (Compact.net F K d e)
  exact (((BNet.id F _).pair hc).comp rename_net).mono (update_bound J K h d e)

end Unification.OmegaNetworks.BatchDescent.Trail
end

/-! # Executing a trail update simultaneously at all hosts -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Trail

open Assembly Coloring Install Classical
variable {F : Type} (S U : Scheme F) (k h d e : ℕ)

abbrev feed := (receipts S U k h d e).pair (controls S U k)
private abbrev inputRow : Format := ⟨ReadInput S U k h d e → Bool, _, .refl _⟩

private def wires : B U.m × ReadInput S U k h d e → (feed S U k h d e).pins ⊕ Bool
  | (v, .inl a) => .inl (.inl (v, a))
  | (v, .inr (a, b)) => Sum.map (fun j => .inr (v, a.1, a.2.1, a.2.2, j)) id (projection S U k b)

private def prepare (x : (feed S U k h d e).obj) (v : B U.m) (i : ReadInput S U k h d e) :=
  Sum.elim ((feed S U k h d e).code x) id (wires S U k h d e (v, i))

private theorem prepare_eq (M : Move S U k) (a : Record S h d e) (v : B U.m) :
    prepare S U k h d e (M.received a, M.commands) v =
      Sum.elim (fun p => a.row (M.nav v p.1) p.2) (M.control v) := by
  funext i
  rcases i with ⟨j, b⟩ | ⟨⟨j, p, q⟩, b⟩
  · rfl
  · simp only [prepare, wires, Sum.elim_inr, Move.control_eq]
    cases projection S U k b <;> rfl

private theorem prepare_net [Field F] :
    Circuit F (feed S U k h d e) (.vec U.m (inputRow S U k h d e)) (prepare S U k h d e)
      ((feed S U k h d e).width + 34 * (2 ^ U.m * Fintype.card (ReadInput S U k h d e))) := by
  have ht := (tap_depends (wires S U k h d e)).bnet F
  unfold Circuit
  convert ht using 1
  · funext x ⟨v, i⟩
    change Sum.elim ((feed S U k h d e).code ((feed S U k h d e).code.symm x)) id _ = _
    rw [Equiv.apply_symm_apply]
    rfl
  · rw [Fintype.card_prod (B U.m), Fintype.card_fin, show localCost 1 = 34 by decide]

private theorem fromRows_net [Field F] :
    Circuit F (.vec U.m (rowFormat U h d e)) (format U h d e) fromRows
      (3 * (format U h d e).width) := by
  let p : (format U h d e).pins → B U.m × Local U h d e
    | .inl (j, b) => (j.1.1, .inl (stub j, b))
    | .inr (v, j, b) => (v, .inr (j, b))
  have q := Circuit.project (F := F) (A := .vec U.m (rowFormat U h d e))
    (D := format U h d e) (f := fromRows) p (by rintro x (j | j) <;> rfl)
  apply q.mono
  rw [width_format, Format.width_vec]
  omega

theorem execute_net (F : Type) [Field F] (S U : Scheme F) (k h d d' e : ℕ) :
    ∃ f, Circuit F (feed S U k h d e) (format U h d' e) f (cost S U k h d d' e) ∧
      ∀ (M : Move S U k) (a : Record S h d e), f (M.received a, M.commands) = M.update d' a := by
  obtain ⟨r, hr, he⟩ := incoming_net F S U k h d e
  have up := update_net F (Stub U) (Candidate k d) h d' e
  have step := Circuit.map (F := F) (A := inputRow S U k h d e) (D := rowFormat U h d' e)
    (fun _ : B U.m => Trail.update d' ∘ r) (fun _ => hr.comp up)
  have net := ((prepare_net S U k h d e).comp step).comp (fromRows_net U h d' e)
  refine ⟨_, net.mono (execute_bound S U k h d d' e), fun M a => ?_⟩
  unfold Move.update
  apply congrArg fromRows
  funext i
  exact congrArg (Trail.update d') ((congrArg r (prepare_eq S U k h d e M a i)).trans (he M a i))

end Unification.OmegaNetworks.BatchDescent.Trail
end

section
/-! # Locality of dyadic marks -/

namespace Unification.OmegaNetworks.Assembly.Group
open Packing

variable {V U : Type} (E : V → Finset V) (d : V → V → ℕ)

/-- The index records the accumulated change of depth. -/
inductive Walk (v : V) : ℕ → V → Prop
  | root : Walk v 0 v
  | edge {i a b} : Walk v i a → b ∈ E a → Walk v (i + 2 * d a b) b

variable (A : U → Finset U) (c : U → U → ℕ) (p : U → V) (v : U) (h : ℕ)

/-- Slots may repeat a host. Edges that can only act above the height
budget need not be stored. -/
structure Window : Prop where
  edge : ∀ i j, j ∈ A i → p j ∈ E (p i) ∧ c i j = d (p i) (p j)
  full : ∀ i j k, Walk E d (p v) k (p i) → j ∈ E (p i) → k + 2 * d (p i) j < h →
    ∃ t ∈ A i, p t = j

variable {E d A c p v h} {M : V → (i : ℕ) → Cell i → Prop}

private theorem shift {x y : V} {i k : ℕ} (he : y ∈ E x) (hk : k = d x y)
    (j : Cell (i + 2 * k)) (hj : Spread E d M y _ j) :
    Spread E d M x i (ancestor (by omega) j) := by
  subst k
  exact .move he j hj

variable (w : Window E d A c p v h)
include w

private theorem push {u i z} (m : Spread A c (fun a => M (p a)) u i z) :
    Spread E d M (p u) i z := by
  induction m with
  | start m => exact .start m
  | @move x y i e z _ ih =>
    obtain ⟨he, hd⟩ := w.edge _ _ e
    exact shift he hd z ih

private theorem pull (hb : ∀ t i z, M t i z → i < h) {x i z} (m : Spread E d M x i z) :
    ∀ {a k}, p a = x → Walk E d (p v) k x → k ≤ i → Spread A c (fun a => M (p a)) a i z := by
  induction m with
  | start m => rintro a k rfl _ _; exact .start m
  | @move x y i e z hm ih =>
    rintro a k rfl hpath hk
    obtain ⟨b, he, hy⟩ := w.full a y k hpath e (lt_of_le_of_lt (Nat.add_le_add_right hk _) (hm.depth hb))
    have hs := ih hy (hpath.edge e) (Nat.add_le_add_right hk _)
    have hd : d (p a) y = c a b := by rw [← hy, (w.edge a b he).2]
    exact shift he hd z hs

theorem Window.spread (hb : ∀ t i z, M t i z → i < h) :
    Spread A c (fun a => M (p a)) v = Spread E d M (p v) := by
  funext i z
  exact propext ⟨push w, fun m => pull w hb m rfl .root (Nat.zero_le _)⟩

end Unification.OmegaNetworks.Assembly.Group
end

section
/-! # Bounded records for local grouping decisions -/

namespace Unification.OmegaNetworks.Assembly.Group
open Coloring

/-- Live bit, the two neighbor masks, then loads of all group members
at the visible hosts. Position zero is the center. -/
abbrev Patch (q h b : ℕ) := Format.pair .bit (.pair
  (.vec q (.vec q (.pair .bit .bit))) (.vec q (.vec h (.addr b))))

abbrev Labels (h : ℕ) := Format.vec h (.addr (h + 1))

/-- Split counts and all candidate labelings. -/
abbrev Summary (h : ℕ) := Format.pair (.vec h (.addr h)) (.vec h (Labels h))

theorem width_patch (q h b : ℕ) : (Patch q h b).width = 1 + 2 ^ q * (2 ^ q * 2 + 2 ^ h * b) := by
  simp [Patch, mul_add]

theorem width_summary (h : ℕ) : (Summary h).width = 2 ^ h * (h + 2 ^ h * (h + 1)) := by
  simp only [Summary, Labels, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
  rw [Format.width_addr (h + 1), mul_add, mul_add]

end Unification.OmegaNetworks.Assembly.Group
end

/-!
# Electing the common mixer and recovering dyadic leaf labels

Only local load and incidence records index the table of candidates.
The common mixer is elected by summing the split counts over live hosts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group
open Coloring Finset Packing
open scoped Classical

variable {V : Type} {q h b m : ℕ}

def graph (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).1

def core (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).2

def load (f : B b → ℝ) (x : (Patch q h b).obj) (i : B q) (u : Cell h) :=
  f (x.2.2 i (cellIndex h u))

def atLeaf (M : (i : ℕ) → Cell i → Prop) (x : Cell h) : B (h + 1) :=
  intervalCode h ⟨⟨leafDepth M x, Nat.lt_succ_of_le (leafDepth_le M x)⟩,
    ancestor (leafDepth_le M x) x⟩

def summarize (Δ D : ℕ) (f : B b → ℝ) (x : (Patch q h b).obj) : (Summary h).obj :=
  let E := graph x
  let d := delay (core x) Δ D
  let l := load f x
  (fun t => if x.1 then ⟨splits E d l t 0, splits_le E d l t 0⟩ else 0,
   fun t i => atLeaf (marks E d l t 0) (menu h t ((cellIndex h).symm i)))

def winner (x : B m → (Summary h).obj) : B h :=
  elect ⊥ (fun t i => (x i).1 t)

def decideAll (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) :
    B m → (Labels h).obj :=
  let y := summarize Δ D f ∘ x
  fun i => (y i).2 (winner y)

variable (E : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
  (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) (host : V ↪ B m)

structure Represents : Prop where
  live : ∀ i, (x i).1 = true ↔ i ∈ Set.range host
  patch : ∀ v, ∃ p : B q → V, p 0 = v ∧
    Window E d (graph (x (host v))) (delay (core (x (host v))) Δ D) p 0 h ∧
    load f (x (host v)) = l ∘ p

variable {E d l Δ D f x host}
  (H : Represents E d l Δ D f x host) (hb : ∀ v u, l v u ≤ 1)
include H hb

theorem Represents.marks (v : V) (t : B h) :
    Packing.marks (graph (x (host v))) (delay (core (x (host v))) Δ D)
      (load f (x (host v))) t 0 = Packing.marks E d l t v := by
  obtain ⟨p, hp, w, he⟩ := H.patch v
  rw [he]
  let M i := heavy (l i) (menu h t).toEquiv
  have ht := w.spread (M := M) (fun v _ _ z => heavy.lt (hb v) z)
  rw [hp] at ht
  exact ht

theorem Represents.best [Fintype V] : best E d l (winner (summarize Δ D f ∘ x)) := by
  let y := summarize Δ D f ∘ x
  have eq (t : B h) : ∑ i, ((y i).1 t).val = ∑ v, splits E d l t v := by
    rw [← sum_subset (subset_univ (univ.map host))]
    · rw [sum_map]
      apply sum_congr rfl
      intro v _
      have he := (H.live (host v)).mpr ⟨v, rfl⟩
      simp only [y, Function.comp_apply, summarize, he, ↓reduceIte, splits, H.marks hb]
    · intro i _ hi
      have he : (x i).1 ≠ true := fun e => by
        obtain ⟨v, rfl⟩ := (H.live _).mp e
        exact hi (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
      simp [y, summarize, he]
  intro t
  rw [← eq, ← eq]
  exact elect_min (fun t i => (y i).1 t) t

theorem Represents.label (v : V) (u : Cell h) :
    let pick := winner (summarize Δ D f ∘ x)
    decideAll Δ D f x (host v) (cellIndex h u) =
      atLeaf (Packing.marks E d l pick v) (menu h pick u) := by
  simp only [decideAll, Function.comp_apply, summarize, Equiv.symm_apply_apply, H.marks hb]

end Unification.OmegaNetworks.Assembly.Group
end

/-!
# Uniform grouping network

There are two table labels. Their arities are independent of the number
of hosts and the number of groups. The only long-range operation is
the election on columns of short split counts.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group
open Coloring
open scoped Classical

def electionCost (m h : ℕ) :=
  2 ^ h * (2 ^ m * (100 + h) ^ 5 + (100 + (h + (h + m))) ^ 42)

abbrev Query (h : ℕ) := Format.pair (.addr h) (Summary h)

def result (h : ℕ) (x : (Query h).obj) : (Labels h).obj := x.2.2 x.1

variable (F : Type) [Field F]

private theorem query_net (m h : ℕ) :
    Circuit F (.vec m (Summary h)) (.vec m (Query h)) (fun x i => (winner x, x i))
      (16 * (2 ^ m * (h + (Summary h).width)) + electionCost m h) := by
  let R := Format.vec m (Summary h)
  let D := Format.vec h (.vec m (.addr h))
  have pr : Circuit F R D (fun x t i => (x i).1 t) (R.width + 2 * D.width) := by
    apply Circuit.project (A := R) (D := D) (fun i => (i.2.1, .inl (i.1, i.2.2)))
    exact fun _ _ => rfl
  have hd : D.width ≤ R.width := by
    simp only [R, D, Format.width_vec, Format.width_addr]
    rw [width_summary h, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  let A := Format.pair (.addr h) R
  let B := Format.vec m (Query h)
  have post : Circuit F A B (fun y i => (y.1, y.2 i)) (A.width + 2 * B.width) := by
    apply Circuit.project (A := A) (D := B) (fun i => Sum.elim Sum.inl (fun t => Sum.inr (i.1, t)) i.2)
    rintro x ⟨i, t | t⟩ <;> rfl
  have hn := ((pr.comp (election F m h h ⊥)).pair (Circuit.id F R)).comp post
  refine hn.mono ?_
  change 5 * R.width + (R.width + 2 * D.width + electionCost m h) + R.width +
    (A.width + 2 * B.width) ≤ _
  have hpos : h ≤ 2 ^ m * h := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show A.width = h + R.width by simp [A],
    show B.width = 2 ^ m * (h + (Summary h).width) by simp only [B, Query, Format.width_vec,
      Format.width_pair, Format.width_addr]]
  rw [show R.width = 2 ^ m * (Summary h).width from Format.width_vec _ _] at hd ⊢
  rw [mul_add]
  omega

def keys (q h b Δ D : ℕ) (f : B b → ℝ) : Finset (Table F) :=
  {lookup F (Patch q h b) (Summary h) (fun x y => @ite F (summarize Δ D f x = y) (Classical.propDecidable _) 1 0),
   lookup F (Query h) (Labels h) (fun x y => @ite F (result h x = y) (Classical.propDecidable _) 1 0)}

def arity (q h b : ℕ) := (Patch q h b).width + (Summary h).width + h + (Labels h).width

def cost (m q h b : ℕ) := 100 * (2 ^ m * (1 + arity q h b)) + 4 * electionCost m h

variable {q h b Δ D : ℕ} {f : B b → ℝ}

theorem card_keys : (keys F q h b Δ D f).card ≤ 2 := Finset.card_le_two

theorem arity_keys {T : Table F} (ht : T ∈ keys F q h b Δ D f) :
    Processor.arity T ≤ arity q h b := by
  simp only [keys, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    simp only [Processor.arity, lookup, wd_word, arity, Query, Format.width_pair,
      Format.width_addr] <;> omega

theorem compute {u : ℕ} {L : Set (Table F)} (m : ℕ) (hu : 3 ≤ u)
    (hb : arity q h b ≤ u) (hL : (keys F q h b Δ D f : Set _) ⊆ L) :
    Map F u L (.vec m (Patch q h b)) (.vec m (Labels h)) (decideAll Δ D f) (cost m q h b) := by
  have ht : Map F u L (Patch q h b) (Summary h) (summarize Δ D f) (1 + arity q h b) := by
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have hr : Map F u L (Query h) (Labels h) (result h) (1 + arity q h b) := by
    have he : (Query h).width = h + (Summary h).width := by simp only [Query,
      Format.width_pair, Format.width_addr]
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have first := Map.vec (t := m) _ (fun _ => ht)
  have last := Map.vec (t := m) _ (fun _ => hr)
  refine ((first.comp (Map.circuit hu (query_net F m h))).comp last).mono ?_
  unfold cost
  have ha := Nat.mul_le_mul_left (2 ^ m) (show h + (Summary h).width ≤ 1 + arity q h b by
    unfold arity; omega)
  omega

end Unification.OmegaNetworks.Assembly.Group
end

/-! # The computed labels certify a balanced partition -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group

open Coloring Packing

variable {V : Type} [Fintype V] {q h b m k Δ D : ℕ} {E C : V → Finset V}
  {l : V → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ} {x : B m → (Patch q h b).obj} {host : V ↪ B m}

theorem Represents.grouping
    (H : Represents E (delay C Δ D) (relative k B' l) Δ D f x host)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping E C Δ D k B' l, ∀ v i,
      decideAll Δ D f x (host v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have hb (v : V) (i : Cell h) : relative k B' l v i ≤ 1 := by
    apply (div_le_one (mul_pos (by positivity) hB)).mpr
    exact (hl v i).2.trans (le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num)))
  let pick := winner (summarize Δ D f ∘ x)
  let g := groupBy E C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B' hB l hl pick (H.best hb)
  exact ⟨g, fun v i => H.label hb v i⟩

end Unification.OmegaNetworks.Assembly.Group
end

/-!
# Names and neighbors of child hosts

An address consists of a parent host and a dyadic interval. Only
intersecting intervals at nearby depths need neighbor slots. Their
enumeration is fixed by the height and degree, independently of the
parent graph. A third neighborhood gives the post-contraction graph.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Child
open Packing Coloring
open scoped Classical
variable {V : Type} {m h D d : ℕ}

abbrev Interval (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def host (p : V ↪ B m) (h : ℕ) : Site V h ↪ B (m + (h + 1)) :=
  (p.prodMap (intervalCode h)).trans (Match.rowIndex m (h + 1)).symm.toEmbedding

@[simp] theorem host_parts (p : V ↪ B m) (v : Site V h) :
    Match.rowIndex m (h + 1) (host p h v) = (p v.1, intervalCode h v.2) :=
  (Match.rowIndex m (h + 1)).apply_symm_apply _

def close (D : ℕ) (x : Interval h) : Finset (Site Unit h) :=
  near (fun _ => {()}) D ((), x)

private theorem interval_contains (x : Interval h) : ∃ i, Site.contains ((), x) i := by
  let f (i : Fin h) := if e : i.val < x.1 then x.2 ⟨i.val, e⟩ else 0
  refine ⟨f, funext fun i => ?_⟩
  simp [ancestor, f, show i.val < x.1.val from i.isLt]
  rfl

theorem near_iff [Fintype V] (N : V → Finset V) (D : ℕ) (x y : Site V h) :
    y ∈ near N D x ↔ y = x ∨ y.1 ∈ N x.1 ∧ ((), y.2) ∈ close D x.2 := by
  rw [mem_near, close, mem_near]
  constructor
  · rintro (rfl | ⟨ha, hb, hc, hd⟩)
    · exact .inl rfl
    · exact .inr ⟨ha, .inr ⟨by simp, hb, hc, hd⟩⟩
  · rintro (rfl | ⟨ha, he | ⟨_, hb, hc, hd⟩⟩)
    · exact .inl rfl
    · have hj : y.2 = x.2 := congrArg (fun p : Site Unit h => p.2) he
      rcases x with ⟨v, j⟩
      rcases y with ⟨w, k⟩
      change k = j at hj
      subst k
      obtain ⟨i, hi⟩ := interval_contains j
      exact .inr ⟨ha, ⟨i, hi, hi⟩, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · exact .inr ⟨ha, hb, hc, hd⟩

def width (h D : ℕ) := min (h + 1) (Nat.clog 2 ((4 * D) ^ 300))

private theorem close_card (hD : 0 < D) (x : Interval h) :
    (close D x).card ≤ 2 ^ width h D := by
  unfold width
  rcases min_choice (h + 1) (Nat.clog 2 ((4 * D) ^ 300)) with e | e <;> rw [e]
  · refine (Finset.card_le_univ _).trans ?_
    simpa [pow_succ'] using Site.card Unit h
  · exact (near_card _ _ hD (by simp; omega) _).trans (Nat.le_pow_clog (by decide) _)

def seat (h D : ℕ) (x : B (h + 1)) (j : B (width h D)) : Option (B (h + 1)) :=
  if hx : x ∈ Set.range (intervalCode h) then
    let S := close D hx.choose
    if hj : j.val < S.card then some (intervalCode h (S.equivFin.symm ⟨j.val, hj⟩).val.2)
    else none
  else none

private theorem seat_at (x : Interval h) (j : B (width h D)) :
    seat h D (intervalCode h x) j =
      if e : j.val < (close D x).card then
        some (intervalCode h ((close D x).equivFin.symm ⟨j.val, e⟩).val.2) else none := by
  have hx : intervalCode h x ∈ Set.range (intervalCode h) := ⟨x, rfl⟩
  have eq := (intervalCode h).injective hx.choose_spec
  rw [seat, dite_eq_left hx, eq]

theorem hits (hD : 0 < D) (x : Interval h) (y : B (h + 1)) :
    (∃ j, seat h D (intervalCode h x) j = some y) ↔
      ∃ w : Interval h, ((), w) ∈ close D x ∧ intervalCode h w = y := by
  let S := close D x
  constructor
  · rintro ⟨j, hj⟩
    rw [seat_at] at hj
    split at hj
    next h =>
      let p := S.equivFin.symm ⟨j.val, h⟩
      exact ⟨p.val.2, p.property, Option.some.inj hj⟩
    next => contradiction
  · rintro ⟨w, hw, rfl⟩
    let j := S.equivFin ⟨((), w), hw⟩
    refine ⟨Fin.castLE (close_card hD x) j, ?_⟩
    rw [seat_at, dite_eq_left (show (Fin.castLE (close_card hD x) j).val < (close D x).card from j.isLt)]
    change some (intervalCode h (S.equivFin.symm j).val.2) = _
    rw [show S.equivFin.symm j = _ from S.equivFin.symm_apply_apply _]

abbrev Input (m d : ℕ) := Format.vec m (.vec d (.pair .bit (.addr m)))
abbrev nextWidth (h D d : ℕ) := (d + width h D + 1) * 3

def step (h D : ℕ) (x : (Input m d).obj) (i : B (m + (h + 1))) (j : B (d + width h D)) :=
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let r := x p.1 q.1
  if r.1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm (r.2, z)) else i

def neighbors (h D : ℕ) (x : (Input m d).obj) : (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)).obj :=
  Neighborhood.expand 3 (step h D x)

end Unification.OmegaNetworks.Assembly.Child
end

/-! # Exact support of the child host dictionary -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Child
open Packing Coloring Neighborhood
open scoped Classical
variable {V : Type} {m d h D : ℕ} {N : V → Finset V} {p : V ↪ B m} {X : (Input m d).obj}

structure Presents (N : V → Finset V) (p : V ↪ B m) (X : (Input m d).obj) : Prop where
  live : ∀ v u, (∃ i, X (p v) i = (true, u)) ↔ ∃ w ∈ N v, p w = u
  idle : ∀ v ∉ Set.range p, ∀ i, (X v i).1 = false

theorem Presents.step_idle (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (d + width h D)) : step h D X x i = x := by
  let y := Match.rowIndex m (h + 1) x
  by_cases hp : y.1 ∈ Set.range p
  · obtain ⟨v, hv⟩ := hp
    have hi : y.2 ∉ Set.range (intervalCode h) := by
      rintro ⟨k, hk⟩
      refine hx ⟨(v, k), (Match.rowIndex m (h + 1)).injective ?_⟩
      rw [host_parts]
      exact Prod.ext hv hk
    have hs (j) : seat h D y.2 j = none := dite_eq_right hi
    unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, hs, Option.elim_none, ite_self]
  · unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, H.idle _ hp, Bool.false_eq_true,
      ↓reduceIte]

theorem Presents.idle_neighbors (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (nextWidth h D d)) : neighbors h D X x i = x := by
  have go {k y} (hy : Reach (step h D X) k x y) : y = x := by
    induction k with
    | zero => exact Eq.symm hy
    | succ k ih =>
      obtain ⟨z, hz, he⟩ := hy
      have eq : z = x := hz.elim id (fun ⟨j, hj⟩ => hj.symm.trans (H.step_idle hx j))
      exact ih (eq ▸ he)
  exact go (k := 3) (Neighborhood.mem.mp ⟨i, rfl⟩)

variable [Fintype V] (H : Presents N p X) (hD : 0 < D)
include H hD

theorem Presents.step_mem (v : Site V h) (y : B (m + (h + 1))) :
    (y = host p h v ∨ ∃ i, step h D X (host p h v) i = y) ↔
      ∃ u ∈ near N D v, host p h u = y := by
  have idle : ∃ u ∈ near N D v, host p h u = host p h v := ⟨v, near_self .., rfl⟩
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact idle
    let t := Match.rowIndex d (width h D) i
    simp only [step, host_parts]
    change ∃ u ∈ _, host p h u = if (X (p v.1) t.1).1 then
      (seat h D (intervalCode h v.2) t.2).elim _ _ else _
    cases he : X (p v.1) t.1 with
    | mk b z =>
      cases b
      · exact idle
      cases hz : seat h D (intervalCode h v.2) t.2 with
      | none => exact idle
      | some w =>
        obtain ⟨a, ha, rfl⟩ := (H.live v.1 z).mp ⟨t.1, he⟩
        obtain ⟨b, hb, rfl⟩ := (hits hD v.2 w).mp ⟨t.2, hz⟩
        exact ⟨(a, b), (near_iff _ _ _ _).mpr (.inr ⟨ha, hb⟩), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases (near_iff _ _ _ _).mp hu with rfl | ⟨ha, hb⟩
    · exact .inl rfl
    obtain ⟨i, hi⟩ := (H.live _ _).mpr ⟨_, ha, rfl⟩
    obtain ⟨j, hj⟩ := (hits hD _ _).mpr ⟨_, hb, rfl⟩
    refine .inr ⟨(Match.rowIndex d (width h D)).symm (i, j), ?_⟩
    simp only [step, host_parts, Equiv.apply_symm_apply, hi, hj, ↓reduceIte, Option.elim_some]
    rfl

theorem Presents.mem (v : Site V h) (y : B (m + (h + 1))) :
    (∃ i, neighbors h D X (host p h v) i = y) ↔ ∃ u ∈ cube (near N D) v, host p h u = y := by
  unfold neighbors
  rw [Neighborhood.mem]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    obtain ⟨a, hva, rfl⟩ := (H.step_mem hD _ _).mp ha
    obtain ⟨b, hab, rfl⟩ := (H.step_mem hD _ _).mp hb
    obtain ⟨c, hbc, rfl⟩ := (H.step_mem hD _ _).mp hc
    exact ⟨c, (mem_cube ..).mpr ⟨a, hva, b, hab, hbc⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := (mem_cube ..).mp hu
    exact ⟨_, (H.step_mem hD _ _).mpr ⟨a, ha, rfl⟩, _, (H.step_mem hD _ _).mpr ⟨b, hb, rfl⟩,
      _, (H.step_mem hD _ _).mpr ⟨u, he, rfl⟩, rfl⟩

theorem Presents.reciprocal (hs : ∀ v u, u ∈ N v → v ∈ N u)
    (A : Format) (f : B (m + (h + 1)) → A.obj) :
    Fmt.Reciprocal A (fun i => (neighbors h D X i, f i)) := by
  intro x j hj
  by_cases hx : x ∈ Set.range (host p h)
  · obtain ⟨v, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := (H.mem hD v _).mp ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (H.mem hD u _).mpr ⟨v, cube_symm _ (near_symm hs D) _ _ hu, rfl⟩
    rw [he] at hi
    exact ⟨i, hi, fun _ hk => Neighborhood.unique hk hi hj.symm⟩
  · exact (hj (H.idle_neighbors hx j)).elim

omit H hD

def select (test : B d → Bool) : B d :=
  if test 0 then 0 else if h : ∃ i, test i = true then h.choose else 0

theorem select_spec (test : B d → Bool) (h : ∃ i, test i = true) : test (select test) = true := by
  unfold select
  split
  · assumption
  · exact h.choose_spec

def index (g : B m → B d → B m) (x y : B m) : B d :=
  select (fun i => decide (g x i = y))

include H hD in
theorem Presents.nav (x y : Site V h) (hy : y ∈ cube (near N D) x) :
    let g := neighbors h D X
    g (host p h x) (index g (host p h x) (host p h y)) = host p h y := by
  obtain ⟨i, hi⟩ := (H.mem hD x _).mpr ⟨y, hy, rfl⟩
  exact of_decide_eq_true (select_spec (fun i => decide (neighbors h D X (host p h x) i = host p h y)) ⟨i, decide_eq_true hi⟩)

end Unification.OmegaNetworks.Assembly.Child
end

/-! # The grouping record at a host and group index -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group
open Coloring

abbrev Flags (d : ℕ) := Format.vec d (.pair .bit .bit)
abbrev Parcel (d a h b : ℕ) := Format.pair .bit (.pair (Flags d) (.vec a (.vec h (.addr b))))
abbrev Input (m d a h b : ℕ) := Fmt.bank m d (Parcel d a h b)
abbrev Patches (m d a h b : ℕ) := Format.vec (m + a) (Patch ((d + 1) * h) h b)

variable {m d a h b : ℕ} (X : (Input m d a h b).obj)

def hosts := Neighborhood.expand h (fun j => (X j).1)

def links (y z : B m) : Bool × Bool :=
  (decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).1 = true),
   decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).2 = true))

def patches : (Patches m d a h b).obj := fun t =>
  let i := Match.rowIndex m a t
  let p := hosts X i.1
  ((X i.1).2.1, fun j k => links X (p j) (p k), fun j => (X (p j)).2.2.2 i.2)

end Unification.OmegaNetworks.Assembly.Group
end

/-! # Interpreting the live rows of a grouping controller -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Group

open Coloring Packing Neighborhood
open scoped Classical

variable {V : Type} {m d a h b Δ D : ℕ}

def embed (g : V ↪ B m) (a : ℕ) : V × Cell a ↪ B (m + a) :=
  (g.prodMap (cellIndex a).toEmbedding).trans (Match.rowIndex m a).symm.toEmbedding

@[simp] theorem row_embed (g : V ↪ B m) (x : V × Cell a) :
    Match.rowIndex m a (embed g a x) = (g x.1, cellIndex a x.2) :=
  (Match.rowIndex m a).apply_symm_apply _

private theorem pad_reach {q : B m → B d → B m} {x y : B m} {r t : ℕ}
    (hp : Reach q r x y) (h : r ≤ t) : Reach q t x y := by
  induction t, h using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ih.tail (.inl rfl)

private theorem delay_pos (C : V → Finset V) (hΔ : 0 < Δ) (hD : 0 < D) (x y : V) :
    0 < delay C Δ D x y := by
  apply Nat.mul_pos (by decide : 0 < 32)
  apply Nat.clog_pos (by decide)
  split_ifs <;> omega

variable (X : (Input m d a h b).obj) (g : V ↪ B m)
  (E C : V → Finset V) (l : V × Cell a → Cell h → ℝ) (f : B b → ℝ)

/-- The two masks distinguish graph edges and core edges from padding.
The address of every neighbor of a live host is itself live. -/
structure Presents : Prop where
  live : ∀ i, (X i).2.1 = true ↔ i ∈ Set.range g
  closed : ∀ v j, (X (g v)).1 j ∈ Set.range g
  edge : ∀ v y, y ∈ E v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).1 = true
  core : ∀ v y, y ∈ C v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).2 = true
  load : ∀ v i j, f ((X (g v)).2.2.2 (cellIndex a i) (cellIndex h j)) = l (v, i) j

variable {X g E C l f} (H : Presents X g E C l f)
include H

private theorem live_reach {k : ℕ} {x y : B m}
    (hw : Reach (fun i => (X i).1) k x y) (hx : x ∈ Set.range g) : y ∈ Set.range g := by
  induction k generalizing x with
  | zero => exact hw ▸ hx
  | succ k ih =>
    obtain ⟨z, hz, hw⟩ := hw
    refine ih hw ?_
    rcases hz with rfl | ⟨i, rfl⟩
    · exact hx
    · obtain ⟨v, rfl⟩ := hx
      exact H.closed v i

private theorem walk_reach (hΔ : 0 < Δ) (hD : 0 < D) {v y : V × Cell a} {k : ℕ}
    (hw : Walk (inGroup a E) (delay (inGroup a C) Δ D) v k y) :
    Reach (fun i => (X i).1) k (g v.1) (g y.1) := by
  induction hw with
  | root => rfl
  | @edge k p q _ he ih =>
    obtain ⟨j, hj, _⟩ := (H.edge _ _).mp ((mem_inGroup ..).mp he).1
    have := delay_pos (inGroup a C) hΔ hD p q
    exact pad_reach (ih.tail (.inr ⟨j, hj⟩)) (by omega)

theorem Presents.represents (hΔ : 0 < Δ) (hD : 0 < D) :
    Represents (inGroup a E) (delay (inGroup a C) Δ D) l Δ D f (patches X) (embed g a) := by
  constructor
  · intro i
    change (X (Match.rowIndex m a i).1).2.1 = true ↔ _
    rw [H.live]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨(v, (cellIndex a).symm (Match.rowIndex m a i).2), (Match.rowIndex m a).injective ?_⟩
      simp [hv]
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, by rw [row_embed]⟩
  intro v
  have hs (i) : hosts X (g v.1) i ∈ Set.range g :=
    live_reach H (Neighborhood.mem.mp ⟨i, rfl⟩) ⟨v.1, rfl⟩
  choose y hy using hs
  let p i := (y i, v.2)
  have hp : p 0 = v := Prod.ext (g.injective ((hy 0).trans Neighborhood.origin)) rfl
  let q := patches X (embed g a v)
  have ha (i j) : j ∈ graph q i ↔ p j ∈ inGroup a E (p i) := by
    simp only [graph, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.edge _ _).symm
  have hc (i j) : j ∈ Group.core q i ↔ p j ∈ inGroup a C (p i) := by
    simp only [Group.core, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.core _ _).symm
  refine ⟨p, hp, ⟨?_, ?_⟩, ?_⟩
  · intro i j hj
    refine ⟨(ha i j).mp hj, ?_⟩
    change delay (Group.core q) Δ D i j = _
    simp only [delay, hc]
    split <;> rfl
  · intro i j k hw he hk
    have hr := pad_reach (walk_reach H hΔ hD (hw.edge he)) hk.le
    rw [hp] at hr
    obtain ⟨t, ht⟩ := Neighborhood.mem.mpr hr
    have eq : p t = j :=
      Prod.ext (g.injective ((hy t).trans ht)) ((mem_inGroup ..).mp he).2.symm
    exact ⟨t, (ha i t).mpr (eq ▸ he), eq⟩
  · funext i j
    simp only [Group.load, patches, row_embed, ← hy, H.load, Function.comp_apply, p]

end Unification.OmegaNetworks.Assembly.Group
end

/-! # Computing the child contact lists -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Child

open Coloring Install
open scoped Classical

variable {m d h D : ℕ}

/-- The seat of a candidate is fixed by the output index. Each output
bit reads an activity flag and at most one parent-address bit. -/
theorem step_depends :
    Depends ((Neighborhood.Rows (m + (h + 1)) (d + width h D)).code ∘
      step h D ∘ (Input m d).code.symm) 2 := by
  rintro ⟨i, j, b⟩
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let T := Input m d
  let r (x : T.pins → Bool) := T.code.symm x p.1 q.1
  let flag : T.pins := (p.1, q.1, .inl ())
  obtain ⟨k, hk⟩ := Match.append_pin m (h + 1) b
  let bit : T.pins := k.elim (fun z => (p.1, q.1, .inr z)) (fun _ => flag)
  refine ⟨{flag, bit}, Finset.card_le_two, fun x y he => ?_⟩
  have flags (v : T.pins → Bool) : (r v).1 = v flag :=
    congrFun (T.code.apply_symm_apply v) flag
  have parent (v : T.pins → Bool) (z : slots (word m)) :
      (Format.addr m).code (r v).2 z = v (p.1, q.1, .inr z) :=
    congrFun (T.code.apply_symm_apply v) (p.1, q.1, .inr z)
  have selected : (r x).1 = (r y).1 := by rw [flags, flags, he flag (by simp)]
  let out (v : T.pins → Bool) :=
    if (r v).1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm ((r v).2, z))
    else i
  change (Format.addr _).code (out x) b = (Format.addr _).code (out y) b
  unfold out
  rw [selected]
  split
  · cases seat h D p.2 q.2 with
    | none => rfl
    | some z =>
      simp only [Option.elim_some, hk]
      have hbit := he bit (by simp)
      cases k with
      | inl k => simpa only [Sum.elim_inl, parent, bit] using hbit
      | inr k => rfl
  · rfl

variable (F : Type) [Field F]

/-- Construct the one-step graph and then enumerate the third neighborhood. -/
theorem cheap (m d h D : ℕ) :
    Cheap F (m + (h + 1)) (m + (h + 1) + 2 ^ nextWidth h D d)
      (Input m d) (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)) (neighbors h D) 201 := by
  let M := m + (h + 1)
  let n := d + width h D
  let t := M + 2 ^ nextWidth h D d
  have hn : 2 ^ n ≤ 100 + t := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n ≤ nextWidth h D d by unfold n nextWidth; omega)
    unfold t
    omega
  have hd : 2 ^ d ≤ 100 + t :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d _)).trans hn
  have hM : M ≤ 100 + t := (Nat.le_add_right M _).trans (Nat.le_add_left _ _)
  have hm : 1 + m ≤ 100 + t := (show 1 + m ≤ M by unfold M; omega).trans hM
  have hm' : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hi : (Input m d).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr,
      pow_two]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul hd hm)
  have ho : (Neighborhood.Rows M n).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hM)
  have stepCheap : Cheap F M t (Input m d) (Neighborhood.Rows M n) (step h D) 3 := by
    refine ⟨_, step_depends.bnet F, ?_⟩
    change (Input m d).width + (Neighborhood.Rows M n).width +
      ((Input m d).width + 68 * (Neighborhood.Rows M n).width) ≤ _
    calc
      _ ≤ 100 * (2 ^ M * (100 + t) ^ 2) := by omega
      _ ≤ _ := by
        rw [mul_comm 100, pow_succ (100 + t) 2, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)
  exact stepCheap.comp (Neighborhood.cheap F M n 3 (by decide))

end Unification.OmegaNetworks.Assembly.Child
end

/-!
# The graph interface to local concentration

Each index in `Cell h` identifies an independent block. Host positions
name cells and each station belongs to one cell of one block. The input
has positive arities and integral packets of width `R`. The output
reserves individual host slots for the stations and is padded to units
of width `u` before the beats.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Packing Finset
open scoped Classical

structure Input (F : Type) (x y : Wire) (h D T R g : ℕ) (W : ℝ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ adj q.1)
  loopless : ∀ e, diagram.source e ≠ diagram.target e
  positive : ∀ v, 0 < diagram.arity v
  width : ∀ v w, R ∣ Fintype.card {e // diagram.source e = v ∧ diagram.target e = w}
  mobile : diagram.V → Prop
  ext : ∀ q, ¬mobile (portEnd diagram q)
  occupied : (univ.image place).card * D * T ≤ W
  immobile : Fintype.card {v // ¬mobile v} * D * T ≤ W
  count : ∀ p, Fintype.card {v // place v = p} ≤ 100 * D
  mass : ∀ p, push place (fun v => (diagram.arity v : ℝ)) p ≤ 100 * (D : ℝ) * T
  squares : (∑ v, (diagram.arity v : ℝ) ^ 2) ≤ W * T
  /-- Optional local station and host keys for deterministic numbering. -/
  ranks : Option ((diagram.V → ℕ) × (V → ℕ)) := none

attribute [instance] Input.fv

structure LocalTerm (F : Type) (x y : Wire) (h u : ℕ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  freeze : Freeze diagram
  frame : freeze.Frame V h
  one : Function.Injective frame.place
  width : ∀ v w, u ∣ Fintype.card {e // diagram.source e = v ∧ diagram.target e = w}
  charge : diagram.V → ℝ
  cover : ∀ v, diagram.arity v ≤ charge v
  floor : ∀ v, u ≤ charge v

attribute [instance] LocalTerm.fv

variable {F : Type} {x y : Wire} {h D T R g u : ℕ} {W : ℝ}

/-- The graph and arity estimates needed from one summand. Here `D=2^d`
in applications. All implicit constants are bounded by `C`. -/
structure Concentrated (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u)
    (C d ℓ : ℕ) : Prop where
  cells : Fintype.card Q.V ≤ D ^ C * Fintype.card P.V
  coreDegree : ∀ v, (Q.frame.C v).card ≤ C
  fullDegree : ∀ v, (Q.frame.N v).card ≤ D ^ C
  frozenCount : Fintype.card Q.freeze.Fixed * D * T ≤ C * W
  frozenMax : ∀ v : Q.freeze.Fixed, Q.charge v.val ≤ (C : ℝ) * D * T
  frozenSquare : (∑ v : Q.freeze.Fixed, Q.charge v.val ^ 2) ≤ C * W * T
  coreMax : ∀ v : Q.freeze.Core, Q.charge v.val * (D : ℝ) ^ ℓ ≤ T
  coreSum : (∑ v : Q.freeze.Core, Q.charge v.val) ≤ C * W * (1 + (d : ℝ)) ^ 2

/-- The exact expansion and control-index count. Algorithmic locality
of the chosen terms is an additional requirement for realizing the sum. -/
def LocalExpansion [Field F] (P : Input F x y h D T R g W) (u C d ℓ A : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ 2 ^ (A * (1 + Nat.clog 2 (T + 1)) * (univ.image P.place).card) ∧
    (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = P.diagram.eval x y) ∧
    ∀ i, Concentrated P (Q i) C d ℓ

end Unification.OmegaNetworks.Rounds

namespace Unification.OmegaNetworks.Rounds
open Filter

/-- Uniform local concentration uses a fixed finite extension for
planting and polynomially many field points for the motions. -/
def LocalLaw (k : Type) [Field k] (ℓ : ℕ) : Prop :=
  ∀ g : ℕ, 0 < g → ∃ C : ℕ, ∀ᶠ d : ℕ in atTop,
    let D := 2 ^ d
    ∃ (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L),
      ∀ᶠ T : ℕ in atTop, ∃ R : ℕ, 0 < R ∧ R * D ^ 2 ≤ T ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + T) ^ A ≤ Fintype.card K → ∀ u : ℕ, 0 < u → u * D ^ C ≤ T →
          ∀ (x y : Wire) (h : ℕ) (W : ℝ) (P : Input K x y h D T R g W), LocalExpansion P u C d ℓ A

end Unification.OmegaNetworks.Rounds
