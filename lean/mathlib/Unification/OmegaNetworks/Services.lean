-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Columns

section
/-!
# Sorting tables at exceptional widths

A small tagged permutation verifier supplies trivalent sorts. Shorter sorts
with bounded arity give a second realization over a fixed table family.
-/

namespace Unification.OmegaNetworks

variable {F : Type} [Field F]

section
variable {a b : Wire} {u s : ℕ} {L : Set (Table F)}

theorem Wide.mono {k : Val a → Val b → F} (h : Wide F u L a b k s)
    {v : ℕ} {T : Set (Table F)} (hu : u ≤ v) (hL : L ⊆ T) : Wide F v T a b k s := by
  induction h with
  | empty => exact .empty
  | table _ _ _ hw h => exact .table _ _ _ (hw.trans hu) (h.imp_right fun ht => hL ht)
  | par _ _ ih ig => exact ih.par ig
  | comp _ _ ih ig => exact ih.comp ig
  | trace _ ih => exact ih.trace
  | pre _ hr ih => exact ih.pre hr
  | post _ hr ih => exact ih.post hr

theorem Net.includeWide {k : Val a → Val b → F} (h : Net F a b k s) (hu : 3 ≤ u) :
    ∃ t ≤ 4 * s, Wide F u L a b k t := by
  obtain ⟨t, ht, hw⟩ := h.wide
  exact ⟨t, ht, hw.mono hu (Set.empty_subset _)⟩

end

def DWide (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ s ≤ m, Wide F u L a b (fun x y => if f x = y then 1 else 0) s

namespace DWide
variable {u m n : ℕ} {L : Set (Table F)} {a b c d : Wire}
variable {f : Val a → Val b}

theorem of_dnet (hu : 3 ≤ u) (h : DNet F a b f m) : DWide F u L a b f (4 * m) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨v, hv, hv'⟩ := hw.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left _ hs), hv'⟩

theorem mono (h : DWide F u L a b f m) (hv : m ≤ n) : DWide F u L a b f n :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs.trans hv, hw⟩

theorem pre {g : Val b → Val c} (h : DWide F u L b c g m) (k : Rewire a b f) :
    DWide F u L a c (fun x => g (f x)) m :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs, hw.pre k⟩

theorem post {g : Val b → Val c} (h : DWide F u L a b f m) (k : Rewire b c g) :
    DWide F u L a c (fun x => g (f x)) m := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨_, hk, he⟩ := k.inverse
  exact ⟨s, hs, by simpa only [he] using hw.post hk⟩

theorem comp {g : Val b → Val c} (h : DWide F u L a b f m) (k : DWide F u L b c g n) :
    DWide F u L a c (fun x => g (f x)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using hw.comp hv

theorem par {g : Val c → Val d} (h : DWide F u L a b f m) (k : DWide F u L c d g n) :
    DWide F u L (.pair a c) (.pair b d) (fun x => (f x.1, g x.2)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using hw.par hv

theorem many (h : DWide F u L a b f m) (t : ℕ) :
    DWide F u L (copies a t) (copies b t) (mapCopies f t) (t * m) := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _, Wide.empty⟩
  | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * m)]; exact h.par ih

def columnModel (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) : Columns.Model :=
  ⟨DWide F u L, pre, post, comp, mono⟩

end DWide
end Unification.OmegaNetworks
end

namespace Unification.OmegaNetworks.Processor

variable {F : Type} [Field F]

def arity (T : Table F) : ℕ := wd T.1 + wd T.2.1

def Cheap (F : Type) [Field F] (K q : ℕ) : Set (Table F) :=
  {T | ∃ m ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + arity T)) ^ q, Net F T.1 T.2.1 T.2.2 m}

end Unification.OmegaNetworks.Processor

section
/-!
# Sorting services for the diagonal descent

Large sorting tables are permitted only if their entries themselves
have efficient trivalent realizations. Column sorting lifts both kinds
of network while charging each layer for every constituent short sort.
-/

namespace Unification.OmegaNetworks.BatchDescent

variable (F : Type) [Field F]

def Fast (a : Wire) [L : LinearOrder (Val a)] : Prop :=
  DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (10000 * (wd a + 1))

theorem select_net (a : Wire) :
    DNet F (.pair (.pair a a) .bit) a (fun x => if x.2 then x.1.1 else x.1.2) (10 * wd a + 2) := by
  obtain ⟨f, hf, _⟩ := Rewire.exists_of_width (a := a) (b := word (wd a)) (wd_word _).symm
  obtain ⟨g, hg, he⟩ := hf.inverse
  have k := ((selectWord F (wd a)).pre ((hf.par hf).par (.id _))).post hg
  convert k using 1
  funext ⟨⟨x, y⟩, b⟩
  cases b <;> exact (he _ _).mp rfl

variable (a : Wire) [LinearOrder (Val a)]

theorem Fast.exchange (h : Fast F a) :
    DNet F (.pair a a) (.pair a a) (fun x => (min x.1 x.2, max x.1 x.2)) (11000 * (wd a + 1)) := by
  have lo := select_net F a
  have hi := lo.pre ((Rewire.swap a a).par (.id .bit))
  have k := ((DNet.id F (.pair a a)).pair h).comp (lo.pair hi)
  convert k.mono (n := 11000 * (wd a + 1)) (by simp only [wd]; omega) using 1
  funext ⟨x, y⟩
  by_cases hh : x < y
  · simp [hh, min_eq_left hh.le, max_eq_right hh.le]
  · simp [hh, min_eq_right (le_of_not_gt hh), max_eq_left (le_of_not_gt hh)]

def sorter (j : ℕ) : Table F :=
  ⟨tree j a, tree j a, fun x y => if sortTree j x = y then 1 else 0⟩

@[simp] theorem arity_sorter (j : ℕ) : Processor.arity (sorter F a j) = 2 * 2 ^ j * wd a := by
  simp [Processor.arity, sorter, wd_tree]
  ring

theorem sort_cheap (hf : Fast F a) (j : ℕ) (hb : 1 ≤ wd a) :
    sorter F a j ∈ Processor.Cheap F 50000 2 := by
  obtain ⟨m, hm, h⟩ := sortTree_net (Fast.exchange F a hf) j
  refine ⟨m, ?_, h⟩
  simp only [arity_sorter]
  have hj : j ≤ Nat.clog 2 (1 + 2 * 2 ^ j * wd a) := by
    calc
      _ = Nat.clog 2 (2 ^ j) := (Nat.clog_pow 2 j (by decide)).symm
      _ ≤ _ := Nat.clog_mono_right 2 (by have := Nat.le_mul_of_pos_right (2 * 2 ^ j) hb; omega)
  calc
    _ ≤ 2 ^ j * (j + 1) ^ 2 * (50000 * wd a) := hm.trans (by gcongr; omega)
    _ = (2 ^ j * wd a) * 50000 * (1 + j) ^ 2 := by ring
    _ ≤ _ := by gcongr; nlinarith [Nat.zero_le (2 ^ j)]

/-- Lift cheap sorting gates of short length to a whole long sort. -/
theorem sort_wide (hf : Fast F a) (j l D k : ℕ) (hb : 1 ≤ wd a) (hj : 2 ≤ j)
    (harity : 2 * 2 ^ j * wd a ≤ D) (hl : 2 ^ k * (j + l - 2) ≤ 3 ^ k * (j - 2)) :
    DWide F D (Processor.Cheap F 50000 2) (tree (j + l) a) (tree (j + l) a)
      (sortTree (j + l)) (4 ^ k * (2 ^ l * (1 + 2 * 2 ^ j * wd a))) := by
  have h : DWide F D (Processor.Cheap F 50000 2) (tree j a) (tree j a)
      (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    have ha := arity_sorter F a j
    change wd (tree j a) + wd (tree j a) = _ at ha
    rw [← ha]
    exact ⟨_, le_rfl, Wide.table _ _ _ (ha.trans_le harity) (.inr (sort_cheap F a hf j hb))⟩
  exact (DWide.columnModel F D (Processor.Cheap F 50000 2)).sort_lift_iterate hj k hl (h.many (2 ^ l))

theorem sort_trivalent (hf : Fast F a) (w l m k : ℕ) (hw : 2 ≤ w) (hb : wd a ≤ 4 * w)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hl : 2 ^ k * (w + l - 2) ≤ 3 ^ k * (w - 2)) :
    DNet F (tree (w + l) a) (tree (w + l) a)
      (sortTree (w + l)) (4 ^ k * (2 ^ l * (4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1)))) := by
  have h := Tagged.sort_one tag hb hf
  let n := 4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1)
  have many (t : ℕ) : DNet F (copies (tree w a) t) (copies (tree w a) t)
      (mapCopies (sortTree w) t) (t * n) := by
    induction t with
    | zero => exact ⟨0, Nat.zero_le _, Net.empty⟩
    | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * n)]; exact h.par ih
  exact Columns.sort_lift_iterate hw k hl (many (2 ^ l))

end Unification.OmegaNetworks.BatchDescent
end

section
/-!
# Sorting on the exceptional length sequence

One version uses trivalent tables and pays for the exceptional tag
verifier. The other uses cheap sorting tables of bounded arity and has
a constant cost per bit. All exponents below refer to bit lengths.
-/

namespace Unification.OmegaNetworks.BatchDescent
open Filter

variable {F : Type} [Field F]

/-- One cost measured in two models at the same length. -/
def Service (F : Type) [Field F] (w : ℕ) (C : ℝ) (a b : Wire)
    (k : Val a → Val b → F) (budget : ℕ) : Prop :=
  (∃ v, Net F a b k v ∧ (v : ℝ) ≤ C * budget) ∧
    ∃ s ≤ budget, Wide F (2 ^ (w / 2)) (Processor.Cheap F 50000 2) a b k s

theorem arity_cap (w : ℕ) : (2 ^ (w / 2)) ^ 2 ≤ 2 ^ w := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

private theorem row_cap {w : ℕ} (hw : 64 ≤ w) : 8 * w ≤ 2 ^ (w / 4) := by
  have aux (n : ℕ) (hn : 16 ≤ n) : 32 * (n + 1) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => rw [pow_succ]; omega
  have := aux (w / 4) (by omega)
  omega

theorem cheap_arity {w b : ℕ} (hw : 64 ≤ w) (hb : b ≤ 4 * w) :
    2 * 2 ^ (w / 4) * b ≤ 2 ^ (w / 2) := by
  calc
    _ ≤ 2 ^ (w / 4) * (8 * w) := by
      rw [show 2 * 2 ^ (w / 4) * b = 2 ^ (w / 4) * (2 * b) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ (w / 4) * 2 ^ (w / 4) := Nat.mul_le_mul_left _ (row_cap hw)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega

/-- Four to the sixth is an upper bound on the number of layers for
height ratios up to eight. -/
theorem sort_service {a : Wire} [LinearOrder (Val a)] (hf : Fast F a) {w j m : ℕ} {C : ℝ} (hw : 64 ≤ w) (hj : w ≤ j) (hj' : j ≤ 2 * w)
    (hb : 1 ≤ wd a) (hb' : wd a ≤ 4 * w) (hC : 1 ≤ C)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hc : (m : ℝ) ≤ C * (2 : ℝ) ^ w * w) :
    Service F w C (tree j a) (tree j a) (sorter F a j).2.2 (10 ^ 12 * 2 ^ j * w) := by
  have hp (k : ℕ) (hk : k ≤ j) : 2 ^ (j - k) * 2 ^ k = (2 ^ j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  constructor
  · have ht := sort_trivalent F a hf w (j - w) m 2 (by omega) hb' tag (by omega)
    rw [Nat.add_sub_of_le hj] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    refine ⟨v, hv', ?_⟩
    have hp' : (2 : ℝ) ^ (j - w) * 2 ^ w = 2 ^ j := by exact_mod_cast hp w hj
    have hs : (w + 10000 * (wd a + 1) + 1 : ℕ) ≤ C * (50000 * (w : ℝ)) := by
      have : w + 10000 * (wd a + 1) + 1 ≤ 50000 * w := by omega
      exact (show (w + 10000 * (wd a + 1) + 1 : ℕ) ≤ 50000 * (w : ℝ) by exact_mod_cast this).trans
        (le_mul_of_one_le_left (by positivity) hC)
    calc
      _ ≤ (4 : ℝ) ^ 2 * (2 ^ (j - w) * (4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1 : ℕ))) := by exact_mod_cast hv
      _ ≤ 4 ^ 2 * (2 ^ (j - w) * (4 * (C * 2 ^ w * w) + 10000 * 2 ^ w * (C * (50000 * w)))) := by gcongr
      _ = C * (8000000064 * 2 ^ j * w) := by rw [← hp']; ring
      _ ≤ _ := by push_cast; gcongr; norm_num
  · have hle : w / 4 ≤ j := by omega
    have ht := sort_wide F a hf (w / 4) (j - w / 4) (2 ^ (w / 2)) 6 hb (by omega)
      (cheap_arity hw hb') (by omega)
    rw [Nat.add_sub_of_le hle] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    refine ⟨v, hv.trans ?_, hv'⟩
    have hs : 1 + 2 * 2 ^ (w / 4) * wd a ≤ 9 * 2 ^ (w / 4) * w := by
      have : 0 < 2 ^ (w / 4) := by positivity
      nlinarith
    calc
      _ ≤ 4 ^ 6 * (2 ^ (j - w / 4) * (9 * 2 ^ (w / 4) * w)) := by gcongr
      _ = (4 ^ 6 * 9) * 2 ^ j * w := by rw [← hp _ hle]; ring
      _ ≤ _ := by gcongr; norm_num

theorem frequent_tags (bad : ¬ Tagged.Hard F) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ w : ℕ in atTop, ∃ m, Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m ∧
      (m : ℝ) ≤ (w : ℝ) ^ ε * (2 : ℝ) ^ w * w := by
  by_contra! h
  refine bad ⟨ε, hε, ?_⟩
  filter_upwards [h] with w hw m hm
  simpa only [mul_comm, mul_left_comm, mul_assoc] using (hw m hm).le

end Unification.OmegaNetworks.BatchDescent
end

section
/-! # Substituting short or high-arity sorts on the same graph -/

namespace Unification.OmegaNetworks.BatchDescent

variable {F : Type} [Field F] {a b : Wire} {w : ℕ} {C : ℝ}

theorem Service.mono {k : Val a → Val b → F} {m n : ℕ}
    (h : Service F w C a b k m) (hmn : m ≤ n) (hc : 0 ≤ C) : Service F w C a b k n := by
  obtain ⟨⟨v, hv, hcost⟩, s, hs, hw⟩ := h
  exact ⟨⟨v, hv, hcost.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hc)⟩, s, hs.trans hmn, hw⟩

def SortTables (F : Type) [Field F] (w : ℕ) : Set (Table F) :=
  {T | ∃ (j : ℕ) (a : Wire) (_ : LinearOrder (Val a)), Fast F a ∧
    w ≤ j ∧ j ≤ 2 * w ∧ w ≤ wd a ∧ wd a ≤ 4 * w ∧ T = sorter F a j}

/-- Short tables have a pointwise trivalent simulation. Long sorts
use a tag verifier at an exceptional height. -/
def Allowed (F : Type) [Field F] (w : ℕ) : Set (Table F) :=
  SortTables F w ∪ {T | T ∈ Processor.Cheap F 50000 2 ∧
    Processor.arity T ≤ 2 ^ ((Nat.clog 2 w) ^ 3) ∧ Processor.arity T ≤ 2 ^ (w / 2)}

theorem sort_allowed : SortTables F w ⊆ Allowed F w := fun _ h => Or.inl h

end Unification.OmegaNetworks.BatchDescent
end
